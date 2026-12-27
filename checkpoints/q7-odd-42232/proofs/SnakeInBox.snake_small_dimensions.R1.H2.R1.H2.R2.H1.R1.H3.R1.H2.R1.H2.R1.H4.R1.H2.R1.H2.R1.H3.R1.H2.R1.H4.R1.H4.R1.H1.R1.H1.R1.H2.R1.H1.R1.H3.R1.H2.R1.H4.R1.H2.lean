import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (lf 286739) (lf 11215908654132681343016) (lf 14027448521) (lf 3293453)) (node (lf 101715094462613) (lf 11584834534455804051482) (lf 14967070879) (lf 3342667)) (node (lf 35736342749209) (lf 1581121) (lf 131407546245323) (lf 1523770)) (node (lf 8560081976655523119240) (lf 936859236700815496) (lf 1657386792662171696) (lf 8560081976655523119240))) (node (node (lf 1679533) (lf 483379) (lf 6376054855) (lf 3178785)) (node (lf 120407194837147) (lf 4362575917) (lf 17248805025) (lf 3391845)) (node (lf 87650737709102135901454371) (lf 9445602263833815416992) (lf 7584194637) (lf 1917034)) (node (lf 102816082649251) (lf 129206509461699) (lf 9445818464106941382832) (lf 102816082649251))) (node (node (lf 10403094675) (lf 31339772698647) (lf 51133398278171) (lf 3211569)) (node (lf 6241361941) (lf 35738356211759) (lf 7315677221) (lf 3441009)) (node (lf 30239724216359) (lf 13490495683) (lf 62129856897103) (lf 30239724216359)) (node (lf 12684992683) (lf 15906480331) (lf 1720444884026638398) (lf 12684992683))) (node (node (lf 47832447049751) (lf 3825655833) (lf 14832853197) (lf 3359035)) (node (lf 4228112411) (lf 140200686117051) (lf 127558852591782) (lf 3441021)) (node (lf 127005875364007) (lf 118211393151171) (lf 140203907735783) (lf 127005875364007)) (node (lf 7449600047) (lf 7449862223) (lf 3187075) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 132503030849709) (lf 16174948557) (lf 3244303)) (node (lf 828750302635278484) (lf 105015911211163) (lf 17114587343) (lf 3408215)) (node (lf 10805829785) (lf 11806208974138999439392) (lf 130857723322538) (lf 128655746220096)) (node (lf 1400875) (lf 1663051) (lf 141303419363561) (lf 1400875))) (node (node (lf 1433759) (lf 3691405347) (lf 122609976533143) (lf 3211559)) (node (lf 102815008776339) (lf 499741) (lf 140752388325536) (lf 3359079)) (node (lf 93469629776035) (lf 5570601027) (lf 892973) (lf 2080894)) (node (lf 837765199746654370) (lf 1053955576194228418) (lf 203416228479026) (lf 837765199746654370))) (node (node (lf 1677893651) (lf 11437233557518980268054) (lf 12765561280206010400794) (lf 3375413)) (node (lf 12684861595) (lf 69823350956063) (lf 195720318058532) (lf 3391859)) (node (lf 56628540203047) (lf 1630279) (lf 69826438324327) (lf 56628540203047)) (node (lf 15906250925) (lf 15906480325) (lf 141304358756543) (lf 15906250925))) (node (node (lf 100615985504407) (lf 4362543129) (lf 1810637) (lf 3277119)) (node (lf 6375858207) (lf 140200686117039) (lf 132506789404841) (lf 3383707)) (node (lf 1384489) (lf 963883583378350274) (lf 140203907735727) (lf 1384489)) (node (lf 16040468655) (lf 16040730831) (lf 3293443) (lf 16040468655)))) (node (node (node (lf 110512261243017) (lf 106114751766697) (lf 5839151171) (lf 3473683)) (node (lf 1269787) (lf 103366643761306) (lf 122610245099679) (lf 3440987)) (node (lf 12953329821) (lf 141300197728433) (lf 1941613) (lf 126457259802696)) (node (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 141303419347153) (lf 10994520702001000833058))) (node (node (lf 1204243) (lf 1387141674337452068) (lf 122060220711062) (lf 3408169)) (node (lf 837756402579759250) (lf 105565801365660) (lf 843875) (lf 3359083)) (node (lf 335909) (lf 13624729795) (lf 131957302050988) (lf 335909)) (node (lf 3288703019) (lf 5436448837) (lf 25502122044) (lf 3288703019))) (node (node (lf 10268876947) (lf 104465954168998) (lf 122060556427418) (lf 3506485)) (node (lf 14832378013) (lf 69823216705583) (lf 1612349146651181094) (lf 3539315)) (node (lf 100616656707747) (lf 56630687883331) (lf 69826438324271) (lf 100616656707747)) (node (lf 8707709976289488486564) (lf 5436465227) (lf 1153061708313116862) (lf 8707709976289488486564))) (node (node (lf 118209782145171) (lf 106115288719513) (lf 69825364451407) (lf 3522881)) (node (lf 14966595743) (lf 140200551866551) (lf 131957033582760) (lf 3539327)) (node (lf 10920724719606218129416) (lf 44535120453701) (lf 140203773485263) (lf 10920724719606218129416)) (node (lf 12819226791) (lf 14966972615) (lf 3449251) (lf 12819226791)))) (node (node (node (lf 368669) (lf 864788446912544936) (lf 1810629) (lf 3227927)) (node (lf 50031738707987) (lf 4362575931) (lf 140202699579551) (lf 3318163)) (node (lf 2617548835) (lf 9445602264933595545776) (lf 893035) (lf 128658296356966)) (node (lf 129204361732267) (lf 129206509478091) (lf 9445818464107210014928) (lf 129204361732267))) (node (node (lf 5570207763) (lf 1387141674337337364) (lf 23086039064) (lf 3244331)) (node (lf 6241361947) (lf 35738356244535) (lf 7181492323) (lf 3285391)) (node (lf 11544076450) (lf 5167947843) (lf 62129856929895) (lf 11544076450)) (node (lf 4094009381) (lf 7315628109) (lf 69826438225983) (lf 4094009381))) (node (node (lf 47830433718291) (lf 104465886920854) (lf 6241869901) (lf 3424567)) (node (lf 8117414157133615939732) (lf 96111964126363120197550110) (lf 131407277777063) (lf 3219847)) (node (lf 127005875314855) (lf 127007083520195) (lf 132507192090855) (lf 127005875314855)) (node (lf 3154468903) (lf 5302214727) (lf 17249067201) (lf 3154468903))) (node (node (lf 1253401) (lf 105565532897432) (lf 12913148743045081579550) (lf 3211591)) (node (lf 12819095703) (lf 140200551833759) (lf 59930565173291) (lf 128655075131446)) (node (lf 128105521160357) (lf 128106595147973) (lf 8855513644349823500462) (lf 128105521160357)) (node (lf 1450033) (lf 62127843434569) (lf 3178765) (lf 1450033))))) (node (node (node (node (lf 548883) (lf 11216124826914795126824) (lf 132505178595529) (lf 3326221)) (node (lf 88520954912905) (lf 11584825526706189451290) (lf 14967038159) (lf 3178833)) (node (lf 35736342732825) (lf 96716463925156082222497824) (lf 130307900137643) (lf 139650460008506)) (node (lf 8560118005452542083208) (lf 1044945627757707400) (lf 1657386792527724592) (lf 8560118005452542083208))) (node (node (lf 13691617436) (lf 417827) (lf 52232641470535) (lf 3211553)) (node (lf 102814874558611) (lf 532541) (lf 14832771233) (lf 3424613)) (node (lf 11208532131) (lf 1597507) (lf 7584194605) (lf 139653681234026)) (node (lf 129204361715875) (lf 129207314800843) (lf 9445818463007429755056) (lf 129204361715875))) (node (node (lf 10403111059) (lf 93694038668630720082395158) (lf 52232909905947) (lf 3244337)) (node (lf 6241624093) (lf 35738356211743) (lf 195720318304324) (lf 3457393)) (node (lf 56628003282983) (lf 13758931139) (lf 62129856897071) (lf 56628003282983)) (node (lf 15906218155) (lf 14027432133) (lf 1720444884026638398) (lf 15906218155))) (node (node (lf 10256777031044749778962) (lf 35737953558569) (lf 14832853149) (lf 3391803)) (node (lf 6375596059) (lf 106115691372719) (lf 1071984270166769830) (lf 3473789)) (node (lf 819750800968704162) (lf 127007486173379) (lf 132507192058063) (lf 819750800968704162)) (node (lf 11879702699) (lf 14027448523) (lf 3195139) (lf 11879702699)))) (node (node (node (lf 1597603) (lf 106114751783081) (lf 16174948553) (lf 3260687)) (node (lf 828746454143238280) (lf 104466222637226) (lf 17114587295) (lf 3227993)) (node (lf 12953329823) (lf 141300197744801) (lf 1071986469458493610) (lf 131954281152576)) (node (lf 58827831877675) (lf 58829979623499) (lf 132507192074449) (lf 58827831877675))) (node (node (lf 1695903) (lf 4094058533) (lf 14899929286) (lf 3227943)) (node (lf 120407194820755) (lf 106115557187757) (lf 1153043565163184288) (lf 3408231)) (node (lf 1351717) (lf 5033746499) (lf 132507057873101) (lf 1351717)) (node (lf 1053937981860438178) (lf 1679437) (lf 7315628093) (lf 1053937981860438178))) (node (node (lf 1946329107) (lf 11437260579116744491030) (lf 12765570287405265141786) (lf 3391797)) (node (lf 14832345243) (lf 34638576148527) (lf 1892455) (lf 3424627)) (node (lf 10846928735012546469922) (lf 56629748359235) (lf 61030076833871) (lf 10846928735012546469922)) (node (lf 12684992677) (lf 15906611405) (lf 140754603065566) (lf 12684992677))) (node (node (lf 118208171548823) (lf 3825541145) (lf 1810589) (lf 3350935)) (node (lf 10805829787) (lf 140200686117023) (lf 128108608430249) (lf 3408255)) (node (lf 26940786663461) (lf 1035941177416278210) (lf 140203773485287) (lf 26940786663461)) (node (lf 11745452199) (lf 13893198023) (lf 3326211) (lf 11745452199)))) (node (node (node (lf 11275534473) (lf 132503030833321) (lf 5839151123) (lf 3490067)) (node (lf 32437673631771) (lf 104466155389082) (lf 140202699612367) (lf 3490139)) (node (lf 12953329817) (lf 141300197695649) (lf 7584194667) (lf 1638472)) (node (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 141303419314385) (lf 10994736874783114616866))) (node (node (lf 1543675923) (lf 1387141674337452052) (lf 122060220711062) (lf 3457321)) (node (lf 981871590655615122) (lf 103916332482716) (lf 876643) (lf 3391851)) (node (lf 368677) (lf 111063963566275) (lf 130307833036972) (lf 368677)) (node (lf 3020251173) (lf 6241787981) (lf 208914457788476) (lf 3020251173))) (node (node (lf 10537345173) (lf 104465954168982) (lf 120960977551514) (lf 3522869)) (node (lf 12684861589) (lf 69823216705567) (lf 1612345298024710182) (lf 3252619)) (node (lf 127004935774371) (lf 56630687948871) (lf 69826438291535) (lf 127004935774371)) (node (lf 3288719399) (lf 5436465223) (lf 140203706269886) (lf 3288719399))) (node (node (lf 118209782210711) (lf 101717107875993) (lf 69825364451359) (lf 3547567)) (node (lf 10671579287) (lf 140200551866543) (lf 128108541313192) (lf 1245208)) (node (lf 128104447402149) (lf 4899528773) (lf 140203773485231) (lf 128104447402149)) (node (lf 16040452263) (lf 16040714439) (lf 3482023) (lf 16040452263)))) (node (node (node (lf 147339658756124) (lf 1080961229026328744) (lf 1613973) (lf 3195163)) (node (lf 10404224882845128286226) (lf 4094124061) (lf 9371950412022486253726) (lf 3342687)) (node (lf 2885984291) (lf 9445602264933595545760) (lf 7315742765) (lf 131956831289446)) (node (lf 102815948431523) (lf 129206375243971) (lf 9445818464107210014896) (lf 102815948431523))) (node (node (lf 5570256915) (lf 1499191) (lf 1794139) (lf 3309867)) (node (lf 2214830101) (lf 35738356244527) (lf 6913024067) (lf 3342703)) (node (lf 11544101029) (lf 5167980613) (lf 69826572574827) (lf 11544101029)) (node (lf 7315234853) (lf 14027432139) (lf 210015244632158) (lf 7315234853))) (node (node (lf 30238650343447) (lf 1515577) (lf 6241869853) (lf 3522871)) (node (lf 1302559) (lf 106115691405495) (lf 131407143297191) (lf 3375485)) (node (lf 100617059360931) (lf 118211393167559) (lf 140203907735787) (lf 100617059360931)) (node (lf 4228243499) (lf 6375989323) (lf 17248952513) (lf 4228243499))) (node (node (lf 18143619768341) (lf 105565532782744) (lf 14967070935) (lf 3162443)) (node (lf 14966579351) (lf 7084410014100092207262) (lf 13355938164705535475786) (lf 131953610063926)) (node (lf 128105521225897) (lf 128107132035269) (lf 9372026984762097385646) (lf 128105521225897)) (node (lf 62126769446959) (lf 62127843418185) (lf 3195149) (lf 62126769446959))))) (node (node (node (node (lf 141841429446674) (lf 11216124835161333678124) (lf 16174948559) (lf 3162383)) (node (lf 101715094446217) (lf 105016045559963) (lf 17114587351) (lf 3342673)) (node (lf 1297054836638056472) (lf 11806208975238779568176) (lf 131407411765419) (lf 119859653066816)) (node (lf 8560118009301034123400) (lf 1044949476249747592) (lf 141303419363565) (lf 8560118009301034123400))) (node (node (lf 385055) (lf 417811) (lf 52232641470487) (lf 3391779)) (node (lf 120407060603027) (lf 4362575917) (lf 140752388325584) (lf 3457381)) (node (lf 11476967587) (lf 4765294659) (lf 7584194605) (lf 1966192)) (node (lf 129205167055019) (lf 129207314768067) (lf 811091) (lf 129205167055019))) (node (node (lf 84672462880915) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3309873)) (node (lf 10805813403) (lf 69823350956087) (lf 195720318304292) (lf 3482023)) (node (lf 56628540153895) (lf 13758963909) (lf 69826572574799) (lf 56628540153895)) (node (lf 11879686309) (lf 15906513101) (lf 141304358887647) (lf 11879686309))) (node (node (lf 100615582834835) (lf 35737953558553) (lf 14832853197) (lf 3440955)) (node (lf 4228112407) (lf 106115691372703) (lf 130857387475110) (lf 3539325)) (node (lf 1035923583082487970) (lf 127008023044291) (lf 132507192058031) (lf 1035923583082487970)) (node (lf 11879702695) (lf 14027448519) (lf 3219847) (lf 11879702695)))) (node (node (node (lf 13020446866) (lf 132503030849705) (lf 1080978823360118984) (lf 3293455)) (node (lf 828750302635278472) (lf 104466222637210) (lf 122610245099727) (lf 3342681)) (node (lf 106113677893785) (lf 141300197728441) (lf 129758144315562) (lf 1572928)) (node (lf 58827831894059) (lf 58829979639883) (lf 141303419363537) (lf 58827831894059))) (node (node (lf 1695919) (lf 4094107685) (lf 14899929238) (lf 3309863)) (node (lf 120409073901723) (lf 106115557187741) (lf 140752388227232) (lf 3424615)) (node (lf 303139) (lf 13356277955) (lf 132507057873069) (lf 303139)) (node (lf 1053944579064422562) (lf 5167996997) (lf 25502253148) (lf 1053944579064422562))) (node (node (lf 1946361877) (lf 105015777091751) (lf 122610245001371) (lf 3424565)) (node (lf 10805813397) (lf 34638576148511) (lf 61029808365607) (lf 3473779)) (node (lf 10847144907794660253730) (lf 56630151028807) (lf 61030076833839) (lf 10847144907794660253730)) (node (lf 15906218149) (lf 8707854109071898132676) (lf 140754603065534) (lf 15906218149))) (node (node (lf 118209782161559) (lf 11511056563710617518104) (lf 1826911) (lf 3408193)) (node (lf 10805829783) (lf 105015911309487) (lf 132506789159081) (lf 3441023)) (node (lf 10920724719606218145828) (lf 1035945575865442498) (lf 131407411994831) (lf 10920724719606218145828)) (node (lf 12819226795) (lf 14966972619) (lf 3350935) (lf 12819226795)))) (node (node (node (lf 13423018121) (lf 132504104607917) (lf 6107586627) (lf 3227925)) (node (lf 50031738724379) (lf 1548349) (lf 140202699612319) (lf 3178845)) (node (lf 864779649745649816) (lf 141300197630113) (lf 7584194667) (lf 1753174)) (node (lf 10994736881380318609451) (lf 113813212455107) (lf 141303419314353) (lf 10994736881380318609451))) (node (node (lf 1812111379) (lf 1387139474911428628) (lf 5839069209) (lf 3162411)) (node (lf 1286173) (lf 105565801250972) (lf 811075) (lf 3441003)) (node (lf 95119098552483) (lf 1613893) (lf 131957301805228) (lf 95119098552483)) (node (lf 3288703013) (lf 6241755205) (lf 208914457788476) (lf 3288703013))) (node (node (lf 85772108734610) (lf 101167352037526) (lf 122060489179290) (lf 3359031)) (node (lf 14832345237) (lf 69823216672815) (lf 1612349146650951718) (lf 3449251)) (node (lf 100617059377319) (lf 12027664488512367419458) (lf 69826438291503) (lf 100617059377319)) (node (lf 4228259887) (lf 6376005711) (lf 17249067249) (lf 4228259887))) (node (node (lf 963857191877664914) (lf 106115288604825) (lf 69825364418639) (lf 3195205)) (node (lf 12819095707) (lf 140200551866527) (lf 131957033337000) (lf 1376296)) (node (lf 128104984289447) (lf 5436416071) (lf 140203773452495) (lf 128104984289447)) (node (lf 16040583343) (lf 16040845519) (lf 3547567) (lf 16040583343)))) (node (node (node (lf 1417373) (lf 1080969475564880044) (lf 14765555860) (lf 3244315)) (node (lf 10404368998033204142098) (lf 499771) (lf 17248805085) (lf 3514795)) (node (lf 2886000675) (lf 9445602264933595480224) (lf 7315742765) (lf 1884262)) (node (lf 129204227498147) (lf 129207314784459) (lf 8892402629997261095088) (lf 129204227498147))) (node (node (lf 82814444134824463330082835) (lf 34638441930791) (lf 52233044189267) (lf 3326251)) (node (lf 6241394717) (lf 35738356244511) (lf 7181459523) (lf 3375473)) (node (lf 1368103) (lf 1459208065542299714) (lf 62129856929871) (lf 1368103)) (node (lf 11879686315) (lf 13758980293) (lf 210015244632126) (lf 11879686315))) (node (node (lf 47832447000599) (lf 4362543159) (lf 1567303803656044572) (lf 3178809)) (node (lf 4228128799) (lf 106115691405487) (lf 130857454854342) (lf 3391869)) (node (lf 127005338427555) (lf 127007486189767) (lf 132507192090831) (lf 127005338427555)) (node (lf 4228243495) (lf 6375989319) (lf 141304291786944) (lf 4228243495))) (node (node (lf 3825410069) (lf 1531963) (lf 14967070927) (lf 3195211)) (node (lf 14966841503) (lf 9371810785588751483038) (lf 13355938164705535475754) (lf 1490998)) (node (lf 6789194545579406164104) (lf 128106595131529) (lf 1974385) (lf 6789194545579406164104)) (node (lf 62126769446957) (lf 1513254010252525640) (lf 3244301) (lf 62126769446957))))) (node (node (node (node (lf 1335443) (lf 11216124835161333661736) (lf 14027432137) (lf 3211535)) (node (lf 720660063086346376) (lf 103916399583387) (lf 14967038111) (lf 3359063)) (node (lf 106113677910169) (lf 11806208975238779568160) (lf 130857723322570) (lf 126456722931776)) (node (lf 8560118009301034107016) (lf 1044949476249731208) (lf 132507192107217) (lf 8560118009301034107016))) (node (node (lf 148439304618014) (lf 3959873587) (lf 12617996332616565440534) (lf 3522851)) (node (lf 120409073885339) (lf 499757) (lf 122060556337312) (lf 3539301)) (node (lf 11476983971) (lf 5033730115) (lf 893005) (lf 139654083887216)) (node (lf 129205167022243) (lf 981897982156300482) (lf 811059) (lf 129205167022243))) (node (node (lf 1220629) (lf 11437260579666835947542) (lf 12765570287955625000986) (lf 3326257)) (node (lf 10537361557) (lf 69823350956079) (lf 195719646969892) (lf 3359091)) (node (lf 56628540137507) (lf 112163609419970) (lf 69826572574767) (lf 56628540137507)) (node (lf 12685025453) (lf 14832738501) (lf 141304358887615) (lf 12685025453))) (node (node (lf 118207768879251) (lf 4362543145) (lf 14832853149) (lf 3522875)) (node (lf 6375596055) (lf 140200686117047) (lf 132506789404873) (lf 3359103)) (node (lf 1035927981531652258) (lf 127008023109831) (lf 140203907735759) (lf 1035927981531652258)) (node (lf 12819243183) (lf 14966989007) (lf 3227907) (lf 12819243183)))) (node (node (node (lf 40134926082057) (lf 132504104607919) (lf 6107619411) (lf 3326223)) (node (lf 828750302635262088) (lf 855787295844155546) (lf 140202699612375) (lf 3359067)) (node (lf 10805813401) (lf 106115557105825) (lf 130857655943338) (lf 139650862661696)) (node (lf 58827831861283) (lf 58829979607107) (lf 141303419347177) (lf 58827831861283))) (node (node (lf 13825851550) (lf 4094107669) (lf 14430027926) (lf 3375401)) (node (lf 120409073868947) (lf 105565801365676) (lf 140752254009504) (lf 3457383)) (node (lf 3020234789) (lf 13624713411) (lf 131957302051020) (lf 3020234789)) (node (lf 1417261) (lf 6241755211) (lf 25502253116) (lf 1417261))) (node (node (lf 1243008891927830546) (lf 105015642742935) (lf 122060556427466) (lf 3473717)) (node (lf 12684894365) (lf 69823216705591) (lf 1612349146651181126) (lf 3506547)) (node (lf 96218610196643) (lf 56630687899719) (lf 69826438324303) (lf 96218610196643)) (node (lf 15906349229) (lf 1695823) (lf 140754602934462) (lf 15906349229))) (node (node (lf 118208171532435) (lf 106115288719529) (lf 69825364451415) (lf 3440961)) (node (lf 12819112095) (lf 105015911309471) (lf 131957033582792) (lf 3473791)) (node (lf 10920724715757726105608) (lf 1646665) (lf 131407411994799) (lf 10920724715757726105608)) (node (lf 16040452267) (lf 16040714443) (lf 3416479) (lf 16040452267)))) (node (node (node (lf 13423149193) (lf 132504104607913) (lf 6107586579) (lf 3277077)) (node (lf 50031738740763) (lf 4362575931) (lf 140202699579599) (lf 3277149)) (node (lf 1335331) (lf 7121298999747529801888) (lf 62129722712141) (lf 1785946)) (node (lf 102816082665643) (lf 120410416455883) (lf 132506789224625) (lf 102816082665643))) (node (node (lf 3422724115) (lf 1387141673934684180) (lf 23086153752) (lf 3195179)) (node (lf 1946378261) (lf 1564735) (lf 811043) (lf 3457387)) (node (lf 11275640994) (lf 4899512387) (lf 1957999) (lf 11275640994)) (node (lf 7315267629) (lf 7315497029) (lf 2089087) (lf 7315267629))) (node (node (lf 1237015) (lf 855785096552431766) (lf 1810525) (lf 3408183)) (node (lf 14832607389) (lf 69823216672799) (lf 131407277777095) (lf 3187075)) (node (lf 127005338443943) (lf 118210990497987) (lf 110620845065368920025317422) (lf 127005338443943)) (node (lf 7449485359) (lf 7449747535) (lf 141304358904001) (lf 7449485359))) (node (node (lf 963870386419851410) (lf 105565532897448) (lf 69825364418591) (lf 3342661)) (node (lf 14966579355) (lf 140200551833775) (lf 1925227) (lf 102266795671606)) (node (lf 128104984289445) (lf 5436416069) (lf 140203773452463) (lf 128104984289445)) (node (lf 8781505959783715651750) (lf 1712209) (lf 3383707) (lf 8781505959783715651750)))) (node (node (node (lf 1679517) (lf 450611) (lf 1761367) (lf 3277083)) (node (lf 102815008792731) (lf 4094124077) (lf 14966988961) (lf 3375461)) (node (lf 3422871587) (lf 9445602264933327044768) (lf 925805) (lf 131957099724906)) (node (lf 129205167038635) (lf 120410416439491) (lf 9445818464107209818288) (lf 129205167038635))) (node (node (lf 10134659219) (lf 34638441930775) (lf 52233044189211) (lf 3178801)) (node (lf 4093878293) (lf 69823350956091) (lf 7181459491) (lf 3408241)) (node (lf 30239321546787) (lf 112713432342723) (lf 69826572574823) (lf 30239321546787)) (node (lf 11611234469) (lf 14832738507) (lf 210015244501054) (lf 11611234469))) (node (node (lf 47832446984211) (lf 3825655849) (lf 1810651) (lf 3277113)) (node (lf 6375612447) (lf 106115691405471) (lf 130857454854310) (lf 3416479)) (node (lf 127005875298467) (lf 127008023060679) (lf 132507192090799) (lf 127005875298467)) (node (lf 7449468967) (lf 7449731143) (lf 3162371) (lf 7449468967))) (node (node (lf 88520954929301) (lf 11584834534455804051498) (lf 17114587355) (lf 3293515)) (node (lf 1318945) (lf 9371806279240076607646) (lf 13355929156955920744490) (lf 128655343566906)) (node (lf 8560118009301034123428) (lf 1044949476249747652) (lf 1657386792662171728) (lf 8560118009301034123428)) (node (lf 62126769446953) (lf 114912858317001) (lf 3260685) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16b42f8c5f10dc1 0x1cb630380268e57 0x9c2f186d90c0d 0x51c0a4872f800a) (w 0x1cce1cf83328e63 0x16ba39ac35f0855 0x1ce628f87378546 0xe8c39dc493089d)) (q (w 0x1cfe37486548e7b 0x6c2ef86d70bf1 0x177c0024741800a 0x1d0e29c84d08bbf) (w 0x6c2fdc5e50bf5 0x8a303c6070e8b 0x142428781cf0782 0x1d2602e82468e8f))) (q (q (w 0x1142352c5f30d49 0x12642e9474b815e 0x1b14357474d85ea 0x1d460fa802e8e9f) (w 0x1b6c358c6e90d61 0x146439b84fb0ea7 0x146427d47558966 0x144c27e47578966)) (q (w 0x69c28747598966 0x15dc1f9802e8eb7 0x1d461f987508ebb 0x17942f184b50009) (w 0x1d7e25884c48bcb 0x8c23b0c6e90d51 0x13823b1c221053a 0x1b54376476586be)))) (q (q (q (w 0x1da61af842e8ecf 0x18aa330c5f70cc1 0xd34267462b8da6 0x1db637486e68ed7) (w 0x194a3b7c6a50c9d 0x117c22846538bea 0x1dce242842c8ee3 0x5ba3bac46d0859)) (q (w 0x18be32a85f70c5e 0x10b232ac46d0b7d 0x1b7c36e4777890e 0x17ce2f986328ef3) (w 0x16fa319c217063d 0x16ea3bdc5f70dce 0x1dec324477d8a8a 0x1dfe28f875e8ef7))) (q (q (w 0x16f230dc6d90c35 0x16f23c0c5bf07c2 0x1b7c35047678ece 0x1e0e23d842c8d43) (w 0x16ea325c6df0c95 0x7c401743d787ae 0x1e1e2ba85ca8f0b 0x137a3c4c2f10519)) (q (w 0xb6c129478b82b2 0x12c429f84d08f1b 0x1e4625884d28f1f 0x14fc3c9c4b1099d) (w 0x1e5e2f8864c8f2b 0x12142e747998b62 0x1e763b6869e8f37 0x16ea3cfc5530b75))))) (q (q (q (q (w 0xa7414047a18f3a 0x9c2f6860e8f47 0xf5a307c69b0bdb 0x147c2d743d787aa) (w 0x133a3d2c2990d37 0x1ea625c87a7869e 0xb6430586b90cd1 0x1d8434f42d9804e)) (q (w 0x19a637486868c17 0x1b6a343c2c50b7d 0x1eb62d687ab8eda 0x2323d7c35d09b9) (w 0x173a3d8c2750226 0x9bc12847b385ce 0x1ede0ac81848f6b 0x7415747b984de))) (q (q (w 0x1b5c33d42af8562 0x19ee3b784c48563 0x1eee1c7838b0e81 0x11143dec0950132) (w 0x1efe0c5818f088e 0x1cae261872b0d45 0x16b23e0c2a30b61 0x17842ef47c38a32)) (q (w 0x17862fc801a8bbf 0x91a2fcc297060d 0x181c01347c5843e 0x178e36c85e28c0f) (w 0x1f1e12287670cb1 0x91a3e4c5190b5d 0x1f3602e87cb8572 0x130a3e7c5190b65)))) (q (q (q (w 0x152426847d18676 0x17c62f886a28fa7 0x1f220b5c16b0b01 0x152426747d58be2) (w 0x1f6634f84c48faf 0xc1c2fac5f50ce1 0x12cc26246718de2 0x1f7629d85ba8fb7)) (q (w 0x8e23efc537099d 0x1b1c2d447e18262 0xa5c14046c78bee 0x12c40a384d08fc7) (w 0x1f9e36a86ac8fcb 0x1b5432c47e98dda 0x1fae098875e8cb3 0x8c23efc3490fbd))) (q (q (w 0x12e426747ed843e 0x4c411847ef8a72 0x1fce3d585ba8fe3 0x1eac2d847f58b5a) (w 0x1fe637486bc8fef 0x8c2373c57f0dce 0x1b742d647fb8ca6 0x1b6c2d645ef8bde)) (q (w 0x16c22fbc6a90bee 0x1e6411847fd853a 0x1ffe3a984fc8f33 0x133a400c5150b59) (w 0x9a357c6c50d5e 0x144c3ed46098c12 0x1e4e1a787929007 0x1b0a402c2bf0b79)))))) (q (q (q (q (q (w 0x14dc2de46c38d8a 0x20260a984de900f 0x196a405c51f0afd 0x17dc3ca465b8ce6) (w 0x1abc37745f78a3e 0x1a8e36a86a28d5f 0x17be2bf85ef0d7d 0x8c23cac56b0b95)) (q (w 0x182c261480d8442 0xcbc1d4460b899e 0x1dbe3b78230901f 0x1c62302c6d70c09) (w 0x1faa408c4b10966 0x173a3b7c1310ede 0x87c37b48138932 0x12142e546f78442))) (q (q (w 0x8342b485a0902b 0x15a417985cc902f 0x1b2636485a89033 0x206e11382b90489) (w 0x1d9c356481d84c6 0xb5c23b85be8d5b 0x207e0af82588ecf 0x208611382cf0501)) (q (w 0xcf2411c15904a1 0x209626284c9096a 0x14be29780210a61 0xa4c14580c90e8d) (w 0x1d1e3bc86be8a63 0x20a62c088278b5e 0x1682415c4b109a1 0x1aa2416c5db0816)))) (q (q (q (w 0x147c41446a98ff2 0x1ec600887b08ff3 0x1e6a417c48f0ba5 0x11b42dd48318bb2) (w 0x20d60d3828a9067 0x129a41bc5490b75 0x1eac2d74839880e 0x49609281389077)) (q (w 0x91233ac6d90ce9 0x190241ec1d503a6 0x17ee100801b0bf6 0x20b22f1c5e30009) (w 0x15fa41fc21709da 0xf142d04827904e 0x14542d748418b36 0x1b7c36e869a9087))) (q (q (w 0x6c34c86008dbb 0x211606082328c03 0x211e02682a90465 0x141a424c2a90b61) (w 0x1814013484b8732 0x14ac29680228c0b 0x1ace36f86b2909b 0x8c4326c6d50c99)) (q (w 0x2146008808e909f 0x1d2235bc6c50d6d 0x15b428346c584c2 0xdc42bf47498746) (w 0x166c1f485a286e3 0xfd41f385a090a7 0x215e1d1850690ab 0x139242cc113095d))))) (q (q (q (q (w 0x8415a485b86ce 0x203e1de880e90bb 0x1ea2092c1bf0249 0x12c430541bf8a72) (w 0x179e2f380048c17 0x122f4c5e90009 0x17fc00d40058bd6 0x17f62fe801a8bd7)) (q (w 0x9a00dc6030035 0x184401e40278c1a 0xf6309803c8bff 0x482301c6270241) (w 0x1b342d441218c4a 0x184636585a88c1b 0x16a2309c6cf0b51 0x1a7434945a98da2))) (q (q (w 0xf634e803c8c4b 0x180a313c6730ccd 0x1ba434746038ce6 0x198e36f86628ccf) (w 0x1b22090c6df0241 0x1b5430846738dbe 0x18d636b86348c23 0x19f231bc6d90c6d)) (q (w 0x1b4c30a467d8db2 0x186636986188c2b 0x179a345c6d30d15 0x1ae42f545e78da6) (w 0x19fe34c867e8bd7 0x9a2f4c6990bd1 0x19ac31e40278d32 0x191e33586468c7b)))) (q (q (q (w 0x6a002c66b0009 0x4bc3af401b8cd6 0x141c0e1850e825f 0x88413387f08cd7) (w 0x1a4e09887628d1f 0x1a66283866b0a69 0x1a4c34ec7970b5d 0x1a6235cc29d0a3e)) (q (w 0x1422364c32f0686 0x1c412946cb837a 0x1bd435c87008d9b 0x1b461a283808d9f) (w 0x1c7a369c2cf0b7d 0x130a36ac51f0a32 0x146426146d78966 0x1c8a36fc8110db3))) (q (q (w 0x3dc05846e98dae 0x1fc629c84fa8f53 0x1ba637485190e45 0xdb23e9c4b90fa5) (w 0x19ac0d4485f87e2 0x218601683ed0a1e 0x1422431c84d0a0d 0x1392432c1a7109a)) (q (w 0x7cc094486782ba 0x146437c486983de 0x21b60d3853090d7 0x21be1f383f10709) (w 0x125c438c499005d 0x21d6113824490e7 0x1cb2347c2970d1d 0x1dec34748778c36))))))) (q (q (q (q (q (q (w 0x19cc375477b857e 0x21de43b809a90f3 0x17f243dc2210ce5 0x2643a0487d8c2a) (w 0xb4c168860690ff 0x220e37585ba9103 0x1bc2442c2cf048d 0x1efc13f48878bea)) (q (w 0x1782348c6650d22 0x25c39742b18562 0x1f4a3dfc417082a 0x1b41294889828a) (w 0x22360ff83049117 0x12f4447c4150ce5 0x2246036842c897b 0x179a449c2d30b7d))) (q (q (w 0x156426e4895882e 0x22661f6880e912f 0xc7244dc1310991 0x674284489d81e2) (w 0x75c0ef816c913f 0x228e25987209143 0x1dd23ecc6c70fb1 0x91c2df877580ae)) (q (w 0x1792452c6570dd6 0x193434945e5896e 0x22a62a4871c914f 0x8da455c2150b45) (w 0x17c42d748ad8262 0x21f643e804e915f 0x22c622e85eb0d2d 0x2212459c5290b5d)))) (q (q (q (w 0x14a40974885844e 0xb4c168872c825f 0x22de0c48508916b 0x211245cc3b90e89) (w 0x152422c2210536 0x139245dc0c70082 0x3dc22948bd82c2 0xfec28b857e917f)) (q (w 0x22fe45f844e8a2f 0x23061968379068d 0x1a6a461c2bf0b7d 0x1abc3cf48c5853a) (w 0x8ca357c553069a 0x1e5c3fe48c78f2e 0x1b7636e86ea8f2f 0x193411948c98b7e))) (q (q (w 0xcbc1de83469197 0x6dc14f85ae919b 0x5ac3af429f840a 0x16ba0b5c78f0a3e) (w 0x4740c945258a4a 0xa5e14b888c919f 0x16fa446c2670e19 0xa5e15f8297110e)) (q (w 0x812468c4b90ce5 0x234e0b8816f03a6 0xc6a46ac53b0b79 0x16f246bc11304e2) (w 0x236e16888d98a8e 0xba46ec6a50c19 0x238624388df8906 0xa5a401c1311005))))) (q (q (q (q (w 0xfac1b4429784ce 0x183c23c48e38662 0x183e08984a888f3 0x1b3a472c1fb0609) (w 0x189c37246cf84fa 0x1b6c333844491cf 0xa7411088ac91d3 0x5c1b78438915b)) (q (w 0x1a2c4568047011e 0xb4c2dd85450c12 0x96c14e86dd05a2 0xdbe35c826b0de6) (w 0xdbc32986e50d35 0x1bcc08988c9053a 0x1c9414e86b904d6 0x1c9414b870c86df))) (q (q (w 0x1b3c392429786de 0x129c1fb880a86df 0x16e4236871708be 0x1b0c15f870d0226) (w 0x9ac37988c50dc6 0x224438a846f0e4a 0x1bf41b7826b0de6 0x1dc221cc46d059e)) (q (w 0x1b6c33082810122 0xa741108717118a 0x1c52345c72508da 0x1bf4345846f1122) (w 0xdbc135825f0de6 0xa5e14b846d0872 0x64a1b7c11d02d9 0x1bd221cc11b0366)))) (q (q (q (w 0x8542cf468b852e 0x15601f80548d37 0x1b3e0898271011d 0x5a36ec409095d) (w 0x34c257808f0816 0xc7c0e382b301ae 0x1c52456c11304e2 0x235c37948c9886a)) (q (w 0x9ac45348d78dfa 0x2e44678282914f 0x18fc32086350e8a 0x14a40b78171053e) (w 0x1c4c00781310f92 0x1b943fe85af0772 0x192432985f30cc2 0x9ac14e82210c9e))) (q (q (w 0xfc4017416f8d26 0x83c10a80230da2 0x42c2dd85370b3e 0x1294257846d0222) (w 0x1ff42d784570a22 0x102c45386e10dda 0x4c0b785db053a 0xb442be807904d6)) (q (w 0x176c46b816f857e 0x1c3416782b70d16 0x156426f4171857e 0xb46238879e853f) (w 0x1a2a238c8ad0de5 0x9f40b882af02de 0xb3c15b86fd08e2 0x9f40b882af0bb6)))))) (q (q (q (q (q (w 0x12e43a1416f8d16 0x124112823282e3 0x17ce074872c88e3 0x1aa42c0464f87ba) (w 0x147c0ee81d50f1e 0x1d1432746a98a7e 0x6e419d80c30d52 0x130c2d685af0b7a)) (q (w 0x1a8c3bc876d0ebe 0x147c36086bf0d7a 0x15fa327c53f0962 0x14fc28f864f06ea) (w 0x1b0c1b884c28c9f 0x16ec37686ef0d46 0x14fc258851f0c9e 0x190439b820086e3))) (q (q (w 0xed40e980c30e8a 0x16b42d785810372 0x1d7c261878f02d6 0x1a8c3f387790d86) (w 0x147c37686eb0dde 0xff20b5c53f0962 0xff2327c3dd0762 0x1a9437185ad0766)) (q (w 0x1814341864f0986 0x3a4258851f0afe 0xf741b885bd0d52 0xece29f816b0b76) (w 0x193e1da86750679 0x193c33c842106a9 0x1de426185ad064a 0xecc36086bf0d46)))) (q (q (q (w 0x12c428f837107ba 0xc9629f816b0b76 0xf5c342837707f9 0x15fc06181b90036) (w 0x1de4360875f0b5e 0x1aac3f383b50d42 0xc94267860b0bee 0x147c258853f02d6)) (q (w 0xc9615388b282d7 0xd5625b82230c21 0x115406b83bf0045 0x2374261437188a2) (w 0xcf61d6833c8767 0x8c21fec0f10229 0x193426284218b4e 0x99c09885f78d46))) (q (q (w 0x4740c8460b8546 0x3ac25341d983b2 0xa340e082928c9f 0x19d633986568383) (w 0x130a2dac4570b69 0xcb41b646798d46 0x1a1605384528d07 0x1aa615c8675048d)) (q (w 0x1d0e1a883530e5d 0x114a3c7c1330fb5 0x1b1c36d47db87da 0x22b637085ae914f) (w 0x177a34ec69d0465 0xc82459c4b5096e 0xb1412248cf8226 0x23760d2850891af))))) (q (q (q (q (w 0x23ae0aa82e304ad 0x55c476c20b03ed 0x176424585ce91df 0x17642e548f185d6) (w 0x23d6193839091e7 0x16e16b805b048d 0x26a292c2a70a49 0x39c2df409b806a)) (q (w 0x1392073c2d7048e 0x1e0423c48f787d6 0xae42fc44798b7e 0x18412345f984ba) (w 0x23e610f825d0586 0xa4a47dc2a30609 0x53247ec1a505e6 0xf7426748ff8c56))) (q (q (w 0x240e0d282929203 0xc12482c4e909bd 0x241e1508231036a 0x1d02484c4890b95) (w 0x74c182490b8066 0x47c08c8230921b 0x24360ee890c823f 0x129a487c6290295)) (q (w 0x3a416c49118216 0x9c408983169227 0x7fc1518828922b 0x245e08a84ac83ff) (w 0x24662e985890b9d 0x16fa48dc1e70439 0x141a06ec0dd01be 0x16fa06fc44f07ea)))) (q (q (q (w 0xbc42e6491d88de 0xcdc25a84c6923f 0x248e2a485bc9243 0x8e2492c4750f3d) (w 0x962493c2a9009a 0x11cc2df492980e6 0x24b6274878a9257 0x1f72497c5870955)) (q (w 0x3cc03a493188de 0x14a415285ae9267 0x23762b788dc854b 0x8d23b1c7970ec5) (w 0x208a3cbc12d0446 0x17ca49ac26f05b6 0x32405845f387aa 0x24e623785ba926f))) (q (q (w 0x181a49dc3c9068d 0x974122493d83fa 0x1f6c228493f843e 0x102c2ed84ae8fb7) (w 0x3740eb872c9283 0x17324a1c5bd0f02 0x251e2bb894585d2 0x1f424a4c2eb0b9d)) (q (w 0x55c26f47d18a4e 0x12924a6c4e91297 0x1084263494f8816 0x21da210c6a30c9a) (w 0x112c22280e10172 0x21de20a88948897 0x35e1e580d70045 0x236244ac4c10ce5)))))))) (q (q (q (q (q (q (q (w 0x69c28648d983aa 0x254e28984fa92a3 0x19ee098867b0d1d 0xe1a347c2170b35) (w 0x1da341c3850d06 0xfe047808d007e 0x170616a85470b81 0x21e620788791239)) (q (w 0x1ce24aac0af08a5 0x1caa4abc6a50dc6 0x1464262472b8a3e 0x256e057829092b3) (w 0x15fa4aec3a5089d 0x16ba4afc3d507c2 0x9bc41149618532 0x151c16a85bc92c7))) (q (q (w 0x1cdc30586e092cb 0x201e15b88068c17 0x8ca49ec1fb1279 0xcc41b54967843e) (w 0x614091813892d3 0x148c2f04123830e 0x57c09d81288a47 0x25b616485be92d7)) (q (w 0x922362c21f0d89 0x77441542498c5e 0x1ed2317c5550b7a 0x464262496f85ce) (w 0x7541014971896e 0x942184c3070612 0x69c284497382a2 0x25de14e85ae92eb)))) (q (q (q (w 0x9424bcc29d0d39 0x9743f6497b85e2 0x21d24bec2a30fdb 0x56438e497f859e) (w 0x10c49949818dea 0x1ebe3d7802e9267 0xf961c183e5070d 0xcf24b4c3eb12d1)) (q (w 0x9bc475433d864e 0x260e2b584e491d7 0x1f5a4a6c5651299 0xfd443047d78972) (w 0x254e259895290c3 0x8a0b7c16902dd 0x146c3c74985818e 0x1b7e27b86de8a37))) (q (q (w 0xba14bc169052d 0x3e43a8478f83e6 0x26261ad842a930f 0x17324c5c1f50af1) (w 0x15c42e5498d8ae6 0x26324c8c497131f 0x34c15a499385ee 0x14c24cbc19f132b)) (q (w 0x5541284999834a 0x267625884c29337 0x267e2e789870b95 0x16b24d0c0430161) (w 0x9743e549a3914e 0xefe1df83a88f97 0x230a36cc4b30db1 0x143a4d2c9610f56))))) (q (q (q (q (w 0x39421349a78712 0x1d5a072c4770b7e 0x1fcc3e149a98712 0x20143d589609357) (w 0x26b60aa87b48f57 0x127c088884d0b3d 0x26be0de8218893f 0x26c616782270495)) (q (w 0x26ce050846308a1 0x168a037c06f0019 0x159c2e549b589da 0x1114071809a936f) (w 0x17542e5409b8892 0x26e608984ac8893 0x22424ddc5db0d1d 0x11b421549bd8906))) (q (q (w 0x1cb4239845c937f 0x6e42f587450d2e 0x154426287d10186 0x12cc3e485190f86) (w 0x27061b3842a8d2f 0x16462548591094d 0x174a4d0c0f31341 0x2403a49c38aee)) (q (w 0x271e0388258938b 0x8a3b2c4eb0ec9 0x6aa4d9c39d1366 0x6a21d0c00b0742) (w 0x6a6286850703de 0x8a4e4c7e91055 0x174a4e5c46908d6 0x2736179828b03de)))) (q (q (q (w 0x954270898709bd 0x16162c2892e930f 0x1c2e39382c50e15 0x24be2e6878f04b1) (w 0x222a4e7c26908e1 0x324059488b84e6 0xbc4e681ef0526 0x1cc2e9842b07e6)) (q (w 0xfce3b9848500e2 0x256209cc1cb0271 0x24c30449598966 0x119401149cd8bfa) (w 0x29c011446588ce 0xa2c146819f13a3 0x7bc2ae802e93a7 0xba4eac5070a1a))) (q (q (w 0x9424ebc55d0abe 0x14643ff49d985b6 0x181a4edc4b30f92 0xaac01149dd8716) (w 0x164c25449df855a 0x27860d1802e8b27 0x242a4f1c46b1099 0x8cc08f80c10772)) (q (w 0x91c3e08737120e 0x19643bc85f5048a 0x1bb437586f10c9a 0xa8c12e821f0b7a) (w 0x12bc1fe84a4823f 0x250c05e88b887fb 0xc1c39b87c1036e 0x19bc37086ed11f6)))))) (q (q (q (q (q (w 0x12ec08f40bd8546 0x8a08fc2c5099a 0x114422780a7073a 0x16542c781d0836f) (w 0x19be0ac8254899b 0x16720f2c1e50435 0x26ca3e0c55f041a 0xbc42e948b98902)) (q (w 0x242e4398432920f 0x250e2ba8577005d 0x7c066840d094d 0x60c0e2821c819b) (w 0x15d442d421d830a 0xba4d9c15f005e 0x15b401749e586ce 0x1c421949e78ade))) (q (q (w 0x79e0f3859e93d3 0x12ba4f5c98712c5 0x13a44f549ed881a 0xa324f5c15904de) (w 0xd9427249ef85b6 0x9cc00b808693e3 0x27ce1518306810f 0x32494c2f91251)) (q (w 0x24a44e3894313e2 0x27d603989429253 0x141a4fbc3650019 0x158448249f9874a) (w 0x27ee0348256920b 0x242e01783611215 0x9624fec15504ad 0xa7442149ff82aa)))) (q (q (q (w 0x172c17c87509403 0x1e6e03684310f36 0x25dc501c8e70501 0x1d442184a05853a) (w 0x173c2e582f913ea 0x93e12784e4940f 0x26cc4f2800d1216 0x242e17b82f90b8e)) (q (w 0x27d440f89f70865 0x271a40fc90b0ba6 0x242e4f485d309b6 0x242c17b82f913c9) (w 0x207c503490b93d2 0x15dc438481f9216 0xba485c81f092e 0x242c2e689b385ee))) (q (q (w 0x126640f84970932 0x964494842910cd 0x17242e2887102c2 0x10a640f84970932) (w 0x174a0ffc51503fd 0x58a24cc2f90916 0x25443f45c583e2 0x207e035802e8b93)) (q (w 0x114a438c56b0ba5 0xc7a43fc7db101e 0x24a6105890b85c6 0x134236ec5db0db9) (w 0x271e0a1854d8a9a 0x1cb24f4c6b30d55 0x26e2165c2cb059a 0x8415949b98bb6))))) (q (q (q (q (w 0x10c03b49f5803e 0x3cc14949f781e6 0xf2c2834a0781f2 0x282e39882449413) (w 0x9dc0bd817903a1 0x1dc01181150116 0xdf414480a7094e 0xd1c3ed842b0836)) (q (w 0x113c1cb83eb07c6 0xbc4015800b000e 0x12920bcc49305c2 0xa143ed417b86f6) (w 0x11f4227417982f2 0x28363ce84c2850b 0xc2c2ee4a0f8b7e 0x11341f184a5094e))) (q (q (w 0x5e60bc87db050a 0x1292263c6a3098d 0x124c39d83e30baa 0x22a645487208e77) (w 0x1c74491879d0dbd 0x139c508c7290e42 0x113c1cb83a3068e 0x1cec00582b7066a)) (q (w 0x1b64390417982f2 0x5e623e81788e77 0x129a509c4b909a1 0x1e8a50ac4a50616) (w 0x2c43ed4a178442 0x2c0038347003e 0x2c250cc02b02f2 0x13ac4b54a1b818e)))) (q (q (q (w 0x31423e84a692d7 0xac00387db0162 0x5e60bc8a1906f6 0x1a7c3b685bf0e51) (w 0x28662ed859e8fb7 0x7d450ec1ed0a11 0xbcc17a802e943f 0x288e0d081289443)) (q (w 0x11fc2274a2583e2 0x287c0bc880f144f 0x7c058887e9453 0xa40058007068e) (w 0x28ac1bc88669457 0x4440114a2b83ea 0xadc19a8a10945b 0x28a650f8a2b1452))) (q (q (w 0x28ae07e80f508a1 0x1c4c38a84350de5 0x28ac514802e886b 0x1e744ac4a2982f2) (w 0x4ac39487210b7e 0x113c23682b7144a 0x28ac01782f3101e 0x1ba2512ca2902f2)) (q (w 0x1ba6393870f12ae 0x2892393c6d5141e 0x5e4515802f143e 0x255e1e1859e82f3) (w 0x16ba507c16b0e49 0x189c2d44a258daa 0x10450d47a38f46 0x1cee3ed873a9437))))))) (q (q (q (q (q (q (w 0x1f6e32c87c50df9 0x28a637e825d0e19 0x742517c47d005d 0x13b42eb8137055e) (w 0x13942784a318b2a 0x454045824d04e6 0x3d450d82e7094e 0x9342ec82fa849b)) (q (w 0x29401185cb1462 0x340d6837d0086 0xf8c01683eb068e 0x203c1de83ef065e) (w 0x21fc07a8179089e 0x10c03a424d88fe 0x28ce19683689463 0x28d6016880f089d))) (q (q (w 0x28de2738a3309c9 0xcd451b82b71421 0x28d4016847b03e2 0x28ac12682fd03ea) (w 0x28ce1bc8a32946f 0xcd427288110e4d 0x28dc23d802d1466 0x7d40f88a3508da)) (q (w 0x93451582b705fa 0x1c41b0800c83e3 0x1c6216842b005e 0x1cea17ec48d005d) (w 0x28043924727866a 0x2852500c7010e42 0x28bc227880f07c6 0x8a50aca2b05c6)))) (q (q (q (w 0x11b43934a378686 0x7c450a82ff146a 0x7c651582b7049a 0x1cea126c32f0019) (w 0x15242e1472788da 0xcd45138726942b 0x2bc126844f056e 0x7c60f8817910fe)) (q (w 0x1f8a393c02d05f5 0x88414047e38442 0x1a2c3944a278e02 0x884502468b8e02) (w 0xbc1f68954946b 0x1d2c126844e9473 0x1ca4507871c849b 0x28ee50f81f0941f))) (q (q (w 0xba51ec3410019 0xba51fc44f0746 0x7c45158a3f10c2 0x1292430ca3b02f2) (w 0x6dc0cf85090b8e 0x171e0f8886106f6 0x129418585890bb9 0xdec2e38509094e)) (q (w 0x6dc227819f119a 0x1432185c86103e2 0x28f446684530512 0x28ec51c81f102f2) (w 0x5e651588610616 0x115406580f50161 0xc2e395872483e3 0x13922e3c02d05fd))))) (q (q (q (q (w 0x7d40f3486182b2 0x1c74258830a83cf 0x1c940ff870c9477 0xac2e341ff8dea) (w 0x241d281f08b8f 0x1ff63fe870083e3 0x115251ec0f9005d 0xbf439a42898512)) (q (w 0x2906276834685fb 0xc2e39084b30615 0x1c7a0bcc45f02f1 0x1c6238dc71b0a92) (w 0x1c6638d853f0a76 0x11fc2ea845f0949 0x1c7e107859e8e37 0x290e0bc847f1231))) (q (q (w 0x1c0438682bf1421 0xd1c1e3844e9423 0x6b426643c7919a 0x8c0588007026e) (w 0x253c25380c5055e 0xf8c276802b005a 0x11441e3880f077a 0x1b5a0d6c45f089e)) (q (w 0x1bfa1f1c6f910d6 0x117c0bd46d98db2 0x6b60d683c70bb6 0xf8e1f182cf0db1) (w 0xbc36cc16104b1 0xba435c4531342 0x13cc22989a113fe 0x11f4407848110d6)))) (q (q (q (w 0x1b4c3ce86d690d7 0x1c0439086fd0a32 0x11b4522c7290f3b 0xcd41a3801f10d6) (w 0x290c0d6845f02f2 0x291e089894090d7 0x1c7436f85490f41 0xcd4394846d0e42)) (q (w 0x290c0d6886b09ce 0x1e8644f800c835b 0x233427985590a0d 0x1624240817a90d7) (w 0x114425080d8913f 0x6642cf8023014a 0xabc017800d03c6 0xe8c1ce89e10836))) (q (q (w 0x3664eb85070a12 0x28405587a10045 0x1e8424084508f43 0x227c521c8bf073a) (w 0x6b4435837b01b2 0x1ea400381a881b3 0x841de83c708a6 0x36452084ed003e)) (q (w 0x142206cc45f035a 0x1a6c51641a993c2 0xa0a435c5db1282 0xdec435489f853a) (w 0x6b4283839d119a 0x6b60d689d701b2 0x2334435c10b1281 0x117c06c81ad117e)))))) (q (q (q (q (q (w 0x6b61f7880e81b3 0x283638c8a0d0b75 0x208c2ee827307f9 0xf8c39d4a2d92c6) (w 0x1ca42dd86ed0d46 0x55c2728537145a 0x11f423d802f1466 0xcd4227846d0902)) (q (w 0x7c1e184ef119a 0x11ec21543e3868e 0x174c0d6844e8e77 0x1c0b14a2d88fe) (w 0xc4c4d080b104a6 0xb427285dd0222 0x6b40bd84a70056 0xde4278844f101e))) (q (q (w 0x320d6c4f506f6 0x10c0f7801d12d6 0x58436c84e51342 0x3dc23e8a45005e) (w 0x28b443f81ad08da 0xde42788179066a 0x28c20d6c0d909ea 0x554128825904e6)) (q (w 0x1b6620c8a2c86f3 0x1b8427d89770dfd 0x5f409584c70d6a 0x1c39481670e32) (w 0xc4c4d080b104a6 0x129c2ee8315018a 0x2044015802d02f6 0xdec2758389101e)))) (q (q (q (w 0xf1c227845106fa 0x1b6420c86d5066a 0xc4e2f8897682f7 0x13ac4088a0d0e51) (w 0x1b640bd846d07c6 0x5e419a8419035a 0x14220bdc0d90daa 0xc562b981ad8332)) (q (w 0x8a1f1c1a90019 0x3140178419862a 0xdec1ce84a701d6 0x1cf41e3844f08a2) (w 0x283a263c45f08fe 0xbc0cc85090ade 0xe7425380c50046 0x113c228837b0746))) (q (q (w 0x5ec263845f078e 0x7ac272419981b2 0x28cc017856f0a12 0x5ec0cc847b08fa) (w 0x141c0f7850c8333 0x131c0cc8a0e8db3 0x193a06cc0d902f6 0x12041e3845106f6)) (q (w 0x174206cc45f01b2 0x29420c417b8ab6 0x76c0c94199805e 0xa1220cc2830502) (w 0x71c15942858746 0x37e1d180de898f 0x3ac2c4858b0955 0x1bfe24084510f42))))) (q (q (q (q (w 0x962021c0430019 0x12a2040c2510102 0x11ec227471988da 0x25ae034802e8f43) (w 0x94240ec1451039 0x1b642bd4a0d82c2 0x288c017457b8a0e 0x1f563ea86de9447)) (q (w 0x1bea518c1a70525 0x5cc0fb46fb8e16 0x14543ff884282e7 0x1ffe0cd81288e17) (w 0x210e511815d005d 0x22c1fe4a2388fa 0x9dc17e841b00ee 0x17743ff815f02ba))) (q (q (w 0x66c14582ab0396 0xdf41bd83450046 0x29c05780ad09ea 0x1fcc512407790fe) (w 0x7dc14a85370e52 0x210c0d081770516 0x11b40a9847d005e 0x3403b84eb078e)) (q (w 0x21fc05680af145a 0x92203bc0d902f2 0x4c412f800f00ba 0x1bd438986f3043e) (w 0x4ec511405d8e2a 0x255400683470042 0xf1c46688bf09d2 0x1de06c807709ce)))) (q (q (q (w 0x11209dc74b0019 0x2bc51c80fb0836 0x36446e813b001a 0x2554006413b80ee) (w 0xbc056829282ef 0x1d2446e813b034e 0x1de06c817900ee 0x113c22883bd13a1)) (q (w 0x93444c81768277 0x1f54390417781b2 0x9360bc8a2c8493 0xbf62b485d70e3d) (w 0xdf614581a1145d 0x1c3438e85490ea9 0xa2c15587290e42 0x113c09d83890336))) (q (q (w 0x93406c817702f2 0xa54124413b80ee 0x1c8a126c3350337 0x1dc12647238faa) (w 0x22fc0bb817906fa 0x4ee06c813b1132 0xba0a7c14f03ed 0x72c006886d10d2)) (q (w 0xe8c0bc828b0e96 0x67c22880ad089e 0x5de09d80d9036e 0x125405788fd1471) (w 0x1f5607d804486fb 0x143622982870a19 0xa323f9c8bf13a9 0x15ee2bd87ff889a))))))))) (q (q (q (q (q (q (q (q (w 0x34c00687d51471 0xa4c0cf81a50046 0x1f56286844d1462 0x1fca421c1111281) (w 0x4ec06c81790ffe 0x290c51c47f382ee 0xa4c0d28505001a 0x28c23ffc50d089a)) (q (w 0x5dc3ff8951089a 0x1fcc0bc80d90276 0x5dc23f857a889b 0x1dc226817901b2) (w 0x1f5203bc13b01be 0x5dc03b850d077a 0x1de09d80d902f2 0x22fc06f86d9005d))) (q (q (w 0x7bc4ab802281b3 0x1a1c37c40df832e 0x66c145413b8e12 0xcd4279820d01be) (w 0x36422980a702f2 0x7420bbc077065e 0x4dc0cb82090336 0x5dc19f84ed0046)) (q (w 0x2c19a847d005e 0x114c45f80d9014e 0x167a0bbc077065e 0xa2a0cdc3e707ea) (w 0xbc0cd83bd837a 0x82406f81d087cf 0x2c09b8a3707ce 0x17602e86fc81bf)))) (q (q (q (w 0x27dc13b841b0116 0x7dc09e816108f6 0x5c01189df038e 0x11f40178565050e) (w 0x139c274817901be 0xcbc45f8453014e 0xad20e3c17700ee 0x71c01083c30e3e)) (q (w 0x37c23e802f0aca 0x114c45f80a702f2 0x5dc2748077065e 0x5de09886f481bf) (w 0x13340e3c197145d 0x13cc09b833f0046 0x5cc0e842098016 0x11f40178a37032e))) (q (q (w 0x16542c481790412 0x8260aa81f682e7 0x5ce053824d02e5 0x4dc01181c703a1) (w 0x1c3209bc3430016 0x4da0e3c6fd058a 0x5cc2748595014e 0x106c047805c826f)) (q (w 0x7dc09e816104ee 0x11f423d84a1005e 0xa1c00b88bf13be 0x16241a1832f08a6) (w 0x4dc27484e70b2a 0x114c0bc80df02e6 0x1dc19780d9117e 0x1dc1a084ee80bb))))) (q (q (q (q (w 0x1f7437d40df80ba 0xa2a09bc5bf0276 0x5e423e802f032e 0x4ee05383430046) (w 0x16ec09b853710c1 0x16bc37486db0eda 0xcb409d829513be 0xd0c19a846d0daa)) (q (w 0x17406f834109ea 0xcbc06c8453117e 0xba02ec47f00ee 0x11f418e80df841e) (w 0xa6438741378bb6 0xcd450887030e46 0x159445e879c8277 0x1ca4236847d005e))) (q (q (w 0x31409b832d0276 0x114c00489370f52 0x17419788bf01b2 0x4de19a817900ee) (w 0x82c18b826f1489 0x4ee236847d005e 0xcd409d834109e9 0x243d480c5126e)) (q (w 0x177423e89ec8277 0x5cc1bd84ae82e7 0x5e409b813b0bba 0x31400f80d9117e) (w 0x114c02e80090f52 0x17623f8077065e 0x113a06cc593094d 0x17603b832f00ba)))) (q (q (q (w 0x92203bc20f0639 0x17209bc701053a 0x128c18e405d88be 0x5ce151870c8277) (w 0x2b422a41798492 0x1f5c3904197805e 0x1a6c011424d8e3a 0xa1e2f3863884ef)) (q (w 0x81215ac39f005d 0x1192102c6050c7e 0xb7403b432f8382 0xe8c2ae850680ef) (w 0xdee2af8998867f 0xdac215439f943e 0x7041b8828c8787 0x2bc197874a86e3))) (q (q (w 0xf9e1a487ee865f 0x167a20dc7ad0b79 0x124c4db444d8ace 0x13be2328450899b) (w 0xa2a0e3c1c70e51 0xa42286c2ab0386 0xa464ef84530a06 0x22d2281c9df13dd)) (q (w 0x88413f457b8cfa 0x118c4d04593853a 0x133a2cac44f08aa 0x19400646878976) (w 0x115c4d4844e80cb 0x20c20e46d98f86 0x31402e81150702 0x253c06c858f01d6)))))) (q (q (q (q (q (w 0x1ba63b8840b08be 0x1b6635987790db1 0x256237cc0470839 0xb6c14546fb8262) (w 0x1c3e20589b88e07 0x253a38fc349137d 0x1e762ed872388be 0x1ea607580c50229)) (q (w 0x30c1ec82b111e9 0x1f243ab83b50372 0x1a8c4d589590dbe 0x1bac35987790dda) (w 0xf6c47a41b98b76 0xe7423083cc8563 0xee426143cd8a56 0x50c2aa882a87b3))) (q (q (w 0x14ac02e83cc8287 0xb7424f831c879b 0x9da359c55f041e 0xf4c26746df909a) (w 0x1eb6028800c87a7 0x1fbe0d487d5883a 0x314075805d022a 0x25742c785890bb6)) (q (w 0x1dc44a780d9050a 0x1626236811588be 0x6da148c0a70521 0x17c415241b788ca) (w 0xbb4017412f825e 0xd4c26742a585de 0xadc4e943538aa6 0x102c1e689df0b7e)))) (q (q (q (w 0x1fcc0b787008fe7 0xe7c01747f38b7e 0x117c08a82850902 0x1574144850a822b) (w 0xbbc176802f0746 0x21b44fc800c850b 0xbc05683708513 0xcbc144855d0abe)) (q (w 0x4543804285850a 0x1bd42c4870d0ef6 0x454279428989e6 0x11c3268236822b) (w 0x117c3f9841d0dda 0x454380829d0442 0x13cc09885890512 0x1cda08ac05d0dea))) (q (q (w 0xf7448942898be2 0x1bac12689c71246 0xdc6390871d0d56 0x6e42dd87e90499) (w 0x6e638e87210a92 0x1aac12683490dd1 0x1c8438e85490db2 0x1ba621d81b908da)) (q (w 0x1b64355888906e1 0x1c842a484b104fa 0x10ec0dc846d0e3a 0x11b43ce86e886e3) (w 0x13cc21d81150372 0x1fac144870c822b 0x213429584650522 0x144437a871d0a5a))))) (q (q (q (q (w 0xc041b84289822a 0x1bd427982890dd2 0x1c3423288428513 0x21342c48701134a) (w 0x45428884f30a5a 0x11b439142898512 0x13cc21d82890372 0x65a08ac1150b1e)) (q (w 0xa261d2833f073e 0x19e00680670859 0x742148c275119d 0x28fa0cec135033a) (w 0x257437f89d7035a 0x218a0d6c02108be 0x7461d283330fbe 0xcfc017855f0351))) (q (q (w 0xcfe19285e08353 0x15242a786970e21 0x1de4350846d0db2 0x22ec0848a1a86e3) (w 0x36620e845101b2 0x67c4ad819d0019 0x6b629681ac8b13 0x15c212842d0e29)) (q (w 0x28a405e87db0c22 0xaac10f870d038e 0xa1414485890dfa 0x11b40db852d0426) (w 0x6b623681ac8427 0x6a415b85111409 0x157c10681a3029e 0x284052802f001a)))) (q (q (q (w 0x2441ce83a30046 0x1194277895d089e 0x84c3808221035a 0x1c74258846d022a) (w 0x178435187d08143 0x276c27e82a90d6a 0xc92052c51903b2 0x2920a7c51b0be2)) (q (w 0x3a401386050c76 0x1f4c2de83dd03ba 0xdc435586eb049a 0x1524258871304fa) (w 0x296390814f0e3a 0x16f41ee857b0721 0x1adc3b6824d09f6 0x1b8437186db0fce))) (q (q (w 0x4dc4bb833b066e 0x14642a480a50e02 0x1c4c25880a10e42 0x454276843b0e3a) (w 0x29620483cc8143 0x10140be8155005d 0x8c36f80150396 0xc64088810b0226)) (q (w 0x13b405285db063e 0x1c3437e826f042e 0x14c44ef8996826f 0x14dc15b841d13a6) (w 0x68e22f85bb0b7e 0x17446686851099 0x1e844b4842a8353 0x114a0d6c45f08f6))))))) (q (q (q (q (q (q (w 0xe940e880a708ce 0x14c432800c83a3 0x232420e86f300a2 0x1f9c3d381d10a6e) (w 0x12c40d481a30dda 0x1c5422f80a50142 0x13b4389871d035a 0xadc09b4051822a)) (q (w 0x16fc46186d30a6e 0x62414140a58b76 0x22c428880b90a12 0x8843fe832512ee) (w 0x14dc380843b053a 0x1de433187d10f4e 0x1bb437586a30fce 0x1c540288701014a))) (q (q (w 0x28438e84b1035a 0x6e408a84ed0e26 0x32028c43b0142 0x28613789730d9a) (w 0x127a052c47b0e29 0x1b1a08ac20f0abe 0x3f444e41378442 0x14602887288347)) (q (w 0x283a0d4c039009d 0x69c094405180a2 0x6de33581b6835b 0x248a0dcc87b1105) (w 0x19fc32241d18ce2 0x74c2c041dd91ea 0x1d3c36185431056 0x84e23f844883a7)))) (q (q (q (w 0x1754028424d8ab6 0xbcc436800c850b 0xdc613a831e8513 0x17321c8c1110955) (w 0x233406c43cd85ee 0xa1422f8723089e 0x251206cc05108fe 0xadc2e844658ad2)) (q (w 0x6de1d181b688cf 0xbd401782850999 0x246402880d905e6 0x366028847f00a2) (w 0x32075c0eb005d 0x1742142c2f5065e 0x1072197c56905d2 0x117c3b8849f9436))) (q (q (w 0x14c61088316899b 0x6722a4c0f50ba5 0xabc09a812902ea 0x133445c80ab001a) (w 0x1dc4280850500ba 0x4a622f844f12ba 0x10b209ac39d1411 0x3e4046419d903e)) (q (w 0xe8c34c40ef81de 0x133625c87f0855f 0x215a280c10f094d 0x17644a445058ae2) (w 0x15ee2ec87b28abf 0x15e601580290af1 0x174a1ecc3b507b1 0xac393458985ee))))) (q (q (q (q (w 0x6340ee82008b1f 0xfbc22741dd87a2 0xfbc1d4466b9316 0x7ec2a187f88ce3) (w 0xca401d82868d0b 0x9fc308811b0872 0x1bf411382b90502 0x12644d985d2850f)) (q (w 0x258415c8a028933 0x1c3234bc2270532 0xa1a366c69711e6 0xbac01742878532) (w 0xa1c38686d985d2 0x1a8c330877f03a6 0x1b8437186db0932 0x4d42d68a3b055e))) (q (q (w 0x13dc38e84b108ae 0x174c392851f0e02 0xbc174870c826b 0x24407a86fd0d2e) (w 0x4d439e84510932 0x147c38080510ba6 0x281209ac0d90e4a 0x1415e8093044a)) (q (w 0x23d4340801b0bda 0x13341d8832707a2 0x1b0c35b818f0afe 0x924385868503fa) (w 0x258414c87f90dc6 0x144c38e85390962 0x10ec38680058e42 0x36439281350e02)))) (q (q (q (w 0x1d640da81dc8127 0x1a8c35b877f099a 0x20041d886e10dc6 0x144c2c0857f0616) (w 0x4d639287210a72 0x24e02888f30125 0x24c06c812909e1 0x1c9421d870d000a)) (q (w 0xba002c0d90e02 0x1442b885730abe 0x4d2094c0050126 0x1c8439288010e8e) (w 0x176433585ce826b 0xc04094813508ae 0x13c40b48093000a 0x1c7406c80510876))) (q (q (w 0x1d4c4b040058e02 0x36628f85ee8127 0x4a61ce8461089d 0x14d209ac3bb0819) (w 0x97c35c41d38796 0x7f636d85b283bb 0x2f2124c8cb0179 0x19d440e42878c22)) (q (w 0x229c39c42af844e 0x89c13287cc8617 0xec625c88a684cb 0xeee11981370c91) (w 0x35a01ac0350831 0xb41d040d7839e 0xac61d682b08743 0x1e6a197c5d7065d)))))) (q (q (q (q (q (w 0x9bc49443d1890a 0x7c60f8895c89e3 0x1d2a289c221113d 0x15cc144437d86fa) (w 0x157e10f87ca8513 0xfca2f7c22112f1 0x21c04443f385e2 0x4562508114810f)) (q (w 0xde2066c0d50199 0x14140cc40d58052 0x18402f8a0a8333 0x2ac0cc4379848e) (w 0xaf615e87e28333 0x2632250c6b70c19 0x1bac461450585d2 0x47e08f88d68cd7))) (q (q (w 0xa1a340c27313f9 0xa1e10f82c504ba 0x69414483a50a1d 0xe940cb42898ae6) (w 0x28c40148495050a 0x2bc47e4197815a 0xbd40cb42858512 0xa2617a85ce832f)) (q (w 0x87c12e811f050d 0x12561a88686823f 0x16c2343c1c10355 0x7a40c246b9918e) (w 0x1b7e12e87c483d3 0x1142374c2ed1335 0xba1dfc455077e 0x5540c2445580e6)))) (q (q (q (w 0xb741bd46ff841a 0x1c4617085ce86f7 0x13ea06ec0dd060d 0x20ec2df472793d2) (w 0x1fe03f84a68e8f 0x13723bdc9df0635 0x13721f7c3ef07d6 0x1cca270c4e10f1e)) (q (w 0x1d4426f473386c6 0xcca3a8c4e10f0a 0x7c42e479b86c6 0x67c29685088f3b) (w 0x7ac0f784de8f43 0x1a1e34382928f4f 0x1f161f883f509b9 0x270a3e5c7f70b75))) (q (q (w 0x15dc43347cd85e6 0x15de005802f06d2 0x252a3e9c56f0a1d 0x124c3c347db8ade) (w 0x1f7e466850e8f0f 0x7a6017878f03d1 0x124e2498571036d 0x138a3f1c93304b1)) (q (w 0x7c4d047e982ae 0xefe2ca83a9077e 0xba28cc5190e41 0x1dc422780ad07de) (w 0x165623f87cd08be 0x23da224c5610891 0x342bb81530aea 0x113c3a580ad056a))))) (q (q (q (q (w 0x11fc3e6845f0ee2 0xba15ac59509ea 0x158410945778e66 0x77437e4213856a) (w 0xba0eec6f50e02 0xad63c385cf01ea 0x16562288029093d 0xbec0ac88f7005d)) (q (w 0x114422785d301ea 0x1c34049895285f7 0x14dc39087250e02 0x165415a85d905f6) (w 0x11441c488cd0daa 0x13d423f8213089e 0x24e23f844908be 0xfbc22880f50ea1))) (q (q (w 0x4d42534213889e 0x174c2ea857501d6 0x113c10985cf1386 0x24c23f845f0ee2) (w 0xda43c289828127 0x1cf44ae887101ea 0x24c22f847f0ee2 0xefc510882e8127)) (q (w 0x3cc1b383650eba 0x123c3c187710e76 0x1d3401741358126 0x15ac24787cd036e) (w 0x1dc407c849e836f 0x7c41e3845f0f06 0x24c2478871036e 0xbdc3404093826a)))) (q (q (q (w 0xc6c263831e826b 0x7c600a8180836f 0x12a2109c5790a91 0x10142e5856901d6) (w 0x145439381be81d7 0x1c6a15ac4b90a72 0xad439285d501d6 0x1c4c390871d0e2a)) (q (w 0x113c1c487710126 0x1c42075c47f08be 0x1cec07542b58bb2 0x24c22f844f12d2) (w 0x1444285409388fe 0x124c0cb802e81d7 0x1b3217dc093050a 0x1c9417d87010a3e))) (q (q (w 0x126437e87710122 0x24c22f873d08fe 0x117c39e802f0ae6 0x10343b8864f0126) (w 0x24c094845f0e7a 0x15cc2e8412988fe 0x93409442fb85d2 0x18f433b40938126)) (q (w 0x9363e6802e8253 0xefe27d87531449 0x11fc3e68397005d 0x129c0418380872f) (w 0xe5c1d4840106ba 0x22ec22787cd0aee 0x2b4049845f083a 0xefa041c47f0ee2)))))))) (q (q (q (q (q (q (q (w 0x1c9438e81730a72 0x20c15a88110e42 0x11fc22783890daa 0x2141c1408388be) (w 0xad6040825309b2 0x1bdc0b98a290d39 0x101c3388359056a 0x84c07a84a70ba6)) (q (w 0x286c4d0810911e2 0x11c06388bb0106 0x24c36a8771083a 0x20e23f845f089e) (w 0x12942ec83ef02f1 0xcd4407805d0802 0x11fc227852f0106 0x27fa02ec09308be))) (q (q (w 0xe941f1408385ee 0x7c00e86990a6a 0xa414280b0818f 0x7760ee87248163) (w 0x1c0438e83131339 0xad6392851f050b 0x1e143a888c109c9 0xe0600886828627)) (q (w 0x6660cc831509dd 0xa42b980c70161 0x21412981dc8163 0x141b683830022) (w 0x3d407988710ee6 0x107445d802f032e 0x117c39e895d0162 0x17423f87710126)))) (q (q (q (w 0x28ac43882b4800b 0x1419a802f032e 0x1dc422f873d0162 0xa12002c05d08fe) (w 0x6642e985110626 0x107401783350ae6 0x141be80410156 0x113c1ce87710e7a)) (q (w 0x1602e847f08be 0x962020c20d0411 0x142a02ec2f702b6 0x17543914085837a) (w 0x16049800508fe 0xaca049c4eb0fd1 0xc7c4ef81cf019e 0x52441540ab8632))) (q (q (w 0x31e09381628163 0x2c207ac5d702f5 0xcc41b440b18a86 0x5ee2b483cc82b7) (w 0x173a0cbc10706e1 0x15cc2c4419985e2 0x14b4365859a83bb 0x83629d89528413)) (q (w 0x2f2142c5ef0e01 0x267c21542b38cb2 0x12b217bc773056b 0x22c2189c3e907ea) (w 0xaa433985fd10ee 0x1f0c3e483d90456 0x4b428d87790966 0x14218ac6a112b2))))) (q (q (q (q (w 0x5c43904051800a 0x21421b4c7250e3a 0xa8c124410d821a 0xd2c1a6872e8493) (w 0x4c428f85f68697 0xdb62908522869b 0x7060e089950519 0x9fa1b8c4850949)) (q (w 0x17dc456437d831a 0x16b42f8889a8707 0x138407d842e872f 0x20e21d4c42b0f8a) (w 0x101c36843bf88d2 0x97410f8248878f 0xf43284249858a 0x102c2768384807b))) (q (q (w 0x154c1ee84d487c7 0xbac40943dd8f3e 0x263a1f4c991005e 0x10621fac02f0912) (w 0x9d431944018132 0x16ec0f085be8893 0x8c405f887c83c3 0x2fe09680010f2e)) (q (w 0x22121f1c01107c5 0x1094442447f8eea 0x10963b6873f0da6 0x1db439f847f0da5) (w 0x11ac039891688ff 0xdc61b88773090a 0x251a0dec1bd0435 0x1f2c394421b8bb2)))) (q (q (q (w 0x10ce4708432891f 0x124e2b28563005d 0x12660ac84e9053d 0x127e4ef82df0639) (w 0x131e29584090b31 0x1356274821702fd 0xba277c53b0e49 0x3ec01f44f585be)) (q (w 0x13863e284e08a2b 0xea2076c0ed094d 0x121c48843a986ca 0x27842b781f68a37) (w 0xdfa0aec02f02ba 0x7a20fbc3590682 0x223a0f4c21d0052 0x176c1c8421d8976))) (q (q (w 0x1434065802286b3 0xbb448140cb851a 0x12ee137878c8723 0x142428783c1074d) (w 0x14862b6885a8a1b 0x21d2291c0d70b09 0x1d122a1c2270cea 0x15fa19cc5e30672)) (q (w 0x16b21e9c54107a6 0x9cc4fd454191d2 0x1224245802e8a93 0x23c4244802e8917) (w 0x83c48544898f66 0xef40f282508ac7 0x35c06541e5862e 0xba418f40cb8796)))))) (q (q (q (q (q (w 0x12221dec20f04a3 0x176c190417b82f6 0x11cc15845658226 0x64431d867f004e) (w 0xb3c50a42b187b6 0xbae175831c87b7 0x2772022c0450019 0x54c3b24577871a)) (q (w 0x15c42b9802e8af3 0x125e24b89b68ae7 0x1ce4151834d0dc1 0x22bc264434d84ce) (w 0x20dc38f87d68b0b 0x2f4151884e8b13 0x87c09887d88547 0x17be09882a28b2b))) (q (q (w 0x111405b83270e81 0x87c2f740b7888e 0xacc49f426384c6 0xc9e04b86068567) (w 0x39c0a183dd0409 0x195c35586eb02da 0x141a0a2c1450c62 0x5b646686c91276)) (q (w 0xc6406881c90045 0x1eba068c3cb0636 0xc6e3ed802f0ada 0xbe64c982f907e9) (w 0x21cc144c289005d 0x17644c984888797 0xfd62b8802e87bb 0x2ca03ac00700e9)))) (q (q (q (w 0x240594007800e 0xc6018800c8013 0x32057c0af0019 0x28c00640a98152) (w 0x28e00283f2801b 0xf4a059c0f70425 0x97415942138962 0xf4e07d89e68567)) (q (w 0x178c30482cb06f9 0x164a165c2270bce 0x289a1bec97711ce 0xce21f9c0e301d2) (w 0x179426284c3025a 0x1116316814c8673 0x16f2244c48b0b9d 0x18122b8c547058e))) (q (q (w 0xc7a1f0c3e103ae 0xbda2e7c11304e2 0x11d43be42f7890a 0x17c608889a08bdf) (w 0x5644b1826f130d 0x44c2ed84488c0f 0x1dfc11585ae8893 0x12c435087790ce6)) (q (w 0x18b6239896c8457 0x8d4319c3350df1 0x154c3b5463d9136 0x1e7c2a989008c9f) (w 0xdb409984c88ca3 0x42c175436d8bc2 0x10c079800885d7 0x10c07980068087))))) (q (q (q (q (w 0x3ce24585d08087 0x174617182e5005d 0x1382338c9cb0839 0x1386217842b00d6) (w 0x113233ac2151395 0x100c1c2444d8bae 0x100e0398776870b 0x206433fc48b0b95)) (q (w 0x101422646818baa 0x102c279859a889b 0x183a2b4c2fd0ad2 0x1a6c4e546839396) (w 0x1b2e22d88488d93 0x176c10b840b1369 0x22e3d6808a8d9b 0x1dcc24285d50569))) (q (q (w 0x37616480dc856b 0x77e26981df099d 0x1b4643989890339 0xf362e583cd0915) (w 0x17342e582f30915 0x7d60fa8a3c85e7 0x1672144c48b0511 0x1e2a2cec7a7135e)) (q (w 0x401a471189d6 0x22ec0e04001809e 0x17644a38488806b 0x224447588de8913) (w 0x1eda38dc06d0806 0x14c20e471f89d6 0xb2408089f28e47 0x1cce152828a8e4f)))) (q (q (q (w 0x127a39dc46f0f95 0x1674284473d8216 0x155416386ac8b3b 0x34c01141438286) (w 0x25ac12940d38396 0x100c01741cb941a 0x1ab6036825902c2 0x1423a5c29b0831)) (q (w 0x35c0f3475189d2 0x176c0898565063e 0xed42d941e7841e 0x13a434743b5876e) (w 0x1d4e2888976876f 0x23c44eb85050cfd 0x1d9631c84188ebb 0x14623bac7791189))) (q (q (w 0x1724141477d89ee 0x21dc08d85128507 0x13e4141477f8882 0xc9a141c663097a) (w 0x164c50b818d012a 0x4541de418d8cc6 0x156c2ea80f501e6 0xba6174867e81eb)) (q (w 0x102c2b482750869 0x3cc07a82fd041e 0x156c17484891062 0x164a07ac7210baa) (w 0x198c37e82b9116e 0xba617485cc85fb 0x2ae18c89f50155 0x1438b840f0e29))))))) (q (q (q (q (q (q (w 0x1c1a17bc5d505ee 0x156c2b0870911a2 0x287c27c8708864f 0xef628882b70b26) (w 0xa0e25f851d0505 0x19cc24583bd0b99 0x1de44bb82f7064e 0xef611086630baa)) (q (w 0x6241de846704fd 0xc9c14187090a12 0x198c11087050ce6 0xee428885d5000a) (w 0x1de414e85b112ee 0xf3417e428385ee 0x25dc28885d50ab6 0x25dc28c82830ef2))) (q (q (w 0x1df407a42838ef2 0x1de44bb85110506 0xa0e2ec83e881eb 0x176417488f107e9) (w 0x17642b582e885ef 0x176417d828285fb 0x141417b4283890a 0x147c39242f78bb2)) (q (w 0x3d63bc80f512ee 0x225217dc4390b25 0x25dc33182210efe 0xc9e3bc829d0b62) (w 0x180430b863b0001 0x198c11083250bd6 0x16c406089770772 0xa7411b8779053a)))) (q (q (q (w 0x25dc28c84f70c96 0xcfa000c2210ef2 0x19cc00080491166 0x16c406089770772) (w 0x88414e82370ef2 0xc942f540018c96 0x16c44bb83b90c2e 0x13a19fc779053a)) (q (w 0x401c833f00fa 0x1de42d880c1101a 0x192c110829d046e 0x168442a85228003) (w 0x1bfa03ec40510a6 0x42c366802f002a 0x85c2e8831f0156 0x44c03e85648157))) (q (q (w 0x16642ae851880fb 0x176c3bc89770a22 0x1d2428c40c1880a 0x1bd2028c51100a2) (w 0x275c098859f042e 0x116c440818d0e42 0xee40dd80510e2e 0xa744bb85b10a22)) (q (w 0xf3c01580010ef2 0x1462ed84050182 0x2060c75102ed 0x116c3e741778262) (w 0x172431c85fd0832 0x12c433987d110ee 0x1c74099812d043a 0x1bd427684e90e26))))) (q (q (q (q (w 0x884060871702ee 0x198c3bc86a1053a 0x105404e40c18002 0x130430f85e70ce6) (w 0x36c29385eb0bfa 0x1b3400a81810f1e 0x176c09585110d1e 0x2920bbc6f5042e)) (q (w 0x12d433987710822 0x55c0f840a58bce 0xf6c29b871d105a 0x10e432c86ed0b86) (w 0x941f9805b005e 0x187431c809d01b6 0x9f422c8717014a 0x24437a82170256))) (q (q (w 0x46c0d981770b66 0x1bf441082cf0b26 0x1bcc42384710cc6 0x402880c10c96) (w 0x2963bc829d0442 0x179c22084b50ce5 0x16cc05285fd1162 0x164c08d81b302ee)) (q (w 0x1de437e8821059e 0x30402880010cc6 0xa741108471108e 0x2aa052c6f30c96) (w 0x292055c5db04de 0x1bd405586fd04c2 0x1bcc060805104fa 0x1dd439280010262)))) (q (q (q (w 0x9407082fa80a3 0x1f2420c803b013a 0x17ac30f86630442 0x16c41dc86010c76) (w 0x1de44bb81bb053a 0xadc0db403b8002 0xa0412d85db0226 0x9f405a80b9108a)) (q (w 0x198c325829d0442 0x19ca04ec7750e4a 0x130413682330352 0x192c11082cf0262) (w 0x197c30b80790602 0x6ec028809d0bd6 0x25dc14e85b10772 0x19ca052c0010ef2))) (q (q (w 0x88426083270076 0xee400081bb0bfa 0x1de44bb829d0b62 0x27405285930236) (w 0x198c3bc829d0b62 0xea028c0510002 0x2e426086730882 0xafc2c98a170236)) (q (w 0x433182210e1a 0x1444bb829d0b62 0xcd420e40018ef2 0x3d400087288077) (w 0x128c4eb8a1880a3 0x2364100409d8216 0x2ae4f384e4814b 0x139421583d3085d)))))) (q (q (q (q (q (w 0x4f414f40c186ca 0x36006802281c3 0x3e43418211032d 0x44c3d8803f01f6) (w 0xa2207ac01104ea 0x175434088190ace 0xbac06b84aa8237 0x85c2b3802f0216)) (q (w 0x205c245883f0d9a 0x1b720bbc4ed0816 0x1014017418d88d2 0x101442a84a4832f) (w 0x168408581968353 0x4e20cbc5db063a 0xc440c2818702a6 0x27c1cd80228367))) (q (q (w 0x6de0d3819f0152 0x6ee275835f09c1 0xba0f8c4850e69 0x68c256421d865e) (w 0x26e40f388e08347 0x78c0de41e78816 0x175c24b821c837b 0x41c0358088843b)) (q (w 0x44c0f389408113 0x79e275831a820f 0x1bf2144c4ed06fd 0x1c0438686f5055e) (w 0x264c17c80f2853f 0xa7c38e40f38ab6 0x2f432c811e853f 0x97c37e411f84ba)))) (q (q (q (w 0x1bdc363425d8dea 0x1b409a8872855f 0xbae2778720826b 0x152061c0c31161) (w 0x1cb2066c42d019a 0x1f8c3c442f98cfa 0xbe41c942fb85e2 0xdac005816685f3)) (q (w 0x52a0b3c02b0052 0x7a20a5c6090c56 0x27242de41e9802a 0xc6e2a2872c8623) (w 0x1014204873d005d 0x14a40a243279432 0x97c118876f0c96 0xe1a118c131043e))) (q (q (w 0x61212fc34507fe 0x22a0c1c183038a 0xd040c1815100ca 0x9cc12f802307ca) (w 0xd741c2408b8022 0x9cc0328254830b 0x14c13a810c838b 0x97e2f48444821b)) (q (w 0x1cb2197c0c90085 0x14e4385433f8c6e 0x1c84392871d0972 0x31e0f580c686bb) (w 0x5062a381410f8d 0x1cb20a8c1510359 0xa320d6c62d03c2 0x62c3a0436b8152))))) (q (q (q (q (w 0x27ba0c5c38f0716 0x1a4046437f8122 0x26bc2cf43858212 0xcc12343878a12) (w 0x56e1f7815a8067 0x742159c2c50565 0x2f20e8c1010592 0x85c148438b8c9a)) (q (w 0xe6e01386448727 0xf2a1dcc485120d 0x1a421dec4971032 0x2dc11c43cb8c22) (w 0x89432684210cce 0x77c0a542398446 0x3b21e9c4b10f22 0x5cc1ae40ed81f6))) (q (q (w 0xf9631f820287b7 0x243a1f4c32f0515 0x4643a185e311f2 0x125425884d1099e) (w 0xfbe4b8814c8233 0x8a64b882290489 0x1cb21f9c8ff0c11 0x85c2b242c38586)) (q (w 0xffe11685ae87eb 0x15d4017442f898a 0x1764174821b11e2 0x93e12784328437) (w 0x13d2174c5270e89 0xe84006443385ba 0x67c0db802f0732 0x6de283800d834a)))) (q (q (q (w 0xa4a0e5c2710395 0x1a197c733065e 0x252410e40078192 0x1194439421d8bae) (w 0x258a10ec5d7043a 0x56429083998ba2 0x110605d82328743 0xca222c2250bcd)) (q (w 0x149c2f04033806e 0x6b616881ac806f 0x109a168c84b0045 0x1714147437586ea) (w 0xcfc0c840c7818e 0x12c445387a48323 0x11960028716851f 0x1aa2233c0510cd5))) (q (q (w 0x1ef43904227844e 0x15841e644718e02 0x6941768040879b 0x12262f686ba8083) (w 0x174a24ac48b10e1 0x6dc28444978916 0xa2c0038292836f 0x10a251ca07000f)) (q (w 0x7634381ab003a 0x2ca021c1ff0e41 0x49c00382930236 0x1a1c00e83e8800f) (w 0x2ce4ed8720803b 0x247c49781ef065d 0xa401682f1000a 0x107419a8178824f)))))))))) (q (q (q (q (q (w 0x9ec00487ad093a 0xa2c149830d0192 0x20c0f981eb120e 0x14014812700ba) (w 0x26178825304b2 0x289202ec7e706d1 0x46c02e86e102e6 0x96409e81650976)) (q (w 0x14003800905e2 0x122a003c2f104b2 0x1c178825902c2 0x14dc2ec80428013) (w 0x46c00489070332 0xbc412c800702b2 0xcbc0f783b8800f 0x1400382f1005a))) (q (q (w 0x62408d83da8013 0xbc4016832f0bb2 0x10e0938005000e 0x1e9a02ec0810069) (w 0x1e741a3835d09d6 0x271417d827b052a 0x25ec0c480290236 0x7ac2ec805d083a)) (q (w 0x7bc4838009093a 0x1c178802d065e 0x10a004c127000a 0x24032832d117a) (w 0x7ac0d0805d083a 0x7bc48385d9093a 0x1c178802d065e 0x1c2a004c127000a)))) (q (q (q (w 0x1c9424b81730a6e 0xa4245857a8053 0x62408d87211146 0x1c004801d0946) (w 0x3ca003c00505e2 0x17543ae40098baa 0x156c2ea8908803b 0x109c23685ca8053)) (q (w 0x1a2435587910482 0x103c1a784b10ce6 0x1c5c37b87150e26 0x2482021c6fd000a) (w 0x17631a85df0872 0x178408281b10605 0xa0404a805d0c42 0x1a7c33287d104fe))) (q (q (w 0x51c030805f0cda 0x19cc36386110292 0xa642588543044e 0x1c4c3868701081e) (w 0x10c37e86f70e2a 0x1438b843500f2 0xe02021c81509ee 0x994379805d89da)) (q (w 0x12c4339829f0cae 0x1c543868701081e 0x10c20586fd0dee 0x1c5c26580291442) (w 0x175440a8009000a 0xa615b801d0ab6 0x260c3e983310a19 0x3f4245878503da))))) (q (q (w 0x1c72002c0050f2a 0x242c780050052 0x46c2ad85d5003a 0x162ad85d50b9a) (w 0x1372004c4b50b91 0x9d400a402982b6 0x437540438302 0x9cc12a40018da6)) (w 0x2244470815500da 0x60c48d88228103 0x4427581590e3e 0x1b6036866e8107))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69825297080375),(2,17114734827),(3,140203437547703),(4,29924271685189497438617627),(6,8670884048183659610267),(13,224855228514332),(14,140203907702977),(19,222656339492894),(20,8781695141207252492488),(24,13020446739),(25,11437260579666835709971),(26,864795594610376853),(27,213312571015196),(29,14765162565),(30,93392545056452468608761875),(31,64684320570944889677881480),(32,72846562340409222574235817),(33,574464631640673654163245416612),(34,873787398487720084),(40,3416123),(42,85772108750997),(45,93696436745360302324047897),(46,596756620066324459212292563097),(50,873798943896707223),(51,999917327796682905),(54,8523364137141049565337),(55,968380583385489559),(56,8191322743263917785246),(58,963859941059395735),(59,77380144655277889911382176),(62,633898146454968083595446845593),(63,8191345275004540608661),(64,118209782292633),(65,594281041739521186713465856153),(66,8781713157803979710637),(67,7379521876186828554388),(68,7932969247588931018900),(69,70125335395019149645414553),(73,8781690621113876734121),(77,7018411948854286449054533474811925),(78,72846488553451620104798369),(80,7932973756138441334953),(81,140202162479287),(82,945878073062303178507988336680),(84,873801142920011931),(85,1058472919313989790),(87,986394983572717723),(88,1612350795918270511),(89,128650242916394),(91,470966416113736319603704212603372017197074),(94,1891581666846556216),(95,93090092267654720180740120),(96,1058472920455078054),(97,418884248469479468),(99,56826413423918640950165658),(101,1067474620675244219),(102,72543740499633660528623765),(104,77379997207428838781845688),(105,112162870960277),(106,7896062248093947863195),(107,15906611389),(108,62129789698128),(110,115464222261397151128420383),(111,1085480772847411358),(112,1085496718383702055),(114,115465033918148490453106719),(115,115463853326510728799469599),(117,1071985917487825005),(118,120960239001751),(119,860288694569083016),(122,77379148567129455058034841),(131,8892299027961760645273),(134,905329639316234393),(138,8892389112048935887009),(140,59489240630730059022941754867193258002),(141,17114734779),(143,4685936910568184594487),(144,126034132481866612198375459),(145,8560118009301235474568),(146,1400997),(148,2662699),(151,56629211275305),(154,9408843898518557237401),(155,227055728476219),(156,12684927138),(157,77379406857575284547748016),(160,314470924420539200057605742633),(161,572013781887344681),(162,566250962322759599344496967418058132234276),(165,23576045938032805247467550),(167,876589),(168,8670811988390464225443),(174,71032915225967506482290846),(179,8486403103245489987743),(181,8523751527),(182,1080994768224846021),(183,69823216705577),(184,1612350796187099174),(185,1572925),(187,9445881516148911513769),(188,128658297061444),(189,1153061708514205879),(194,8892375605649040023688),(197,264946674236744958718366679058),(198,132504910045344),(200,23576193511987594215571486),(203,596759038581978912332809896110),(205,9445818463006825767088),(206,999917328602087577),(209,77378927170169024342655135),(212,9445818460807601184944),(214,118488824206719757052502081),(217,636371306413488170488376402056),(219,8781713157802972954779),(220,4685968444563615531067),(221,1040449724912836761),(222,131953275003048),(223,13208377722364716834889),(224,864795594610393237),(226,7158160952250988773529),(227,139650863120447),(229,8523323609692675432601),(232,314469112544483327303854841881),(233,131957301944492),(236,1342104577746755623),(238,1148547112495407279),(239,1612345298024710191),(240,210015244501039),(242,4868256207162478308274349630881952),(243,1058472919515340958),(244,39881687943909194224034557935846998168),(248,140203236450505),(250,131405465510039),(251,1044962121103253699),(254,226506643832892),(258,33852800929542432855785502),(260,9445818464107142906029),(262,1630372891680661578),(265,13578415989046484197455),(269,17114652865),(270,140203907539137),(276,107605835413450544845873187),(277,1878063174269067346),(280,38387527307342937254715433),(284,4694869026381144719121080584959349384471216164),(292,69823350890516),(294,9408879931165410549918),(295,71939609631215274062962862),(296,77380661164109754017374368),(302,12215189561),(303,30830043577578349324943378),(305,571992890965155881),(315,633898146676459625116834734236),(321,140203504885953),(322,102261829599252),(323,572011034249273399),(324,8892267502764704694441),(327,4169428076504317124658),(328,9445602263833278488729),(331,131949918642217),(337,4685765762786624159780),(338,113262516986039),(343,1860088912900014162),(344,2576101250941131395784070798860322),(345,69823350890534),(346,17114734807),(350,1414166021081915418),(353,14462598670297579577390),(357,52174369245524134358627785199549923346),(360,8781713157804315213980),(364,23576414949485369715179550),(372,216061350084636),(373,131957099847791),(377,140754603065531),(379,17114685633),(380,32039412254177979615526942),(381,77076917053675704140742808),(382,140203505017025),(388,6491123774564741343056225133461536),(389,508960639466086450),(392,572017632728301606),(393,140753529069728),(394,3416171),(397,14462819373070820950046),(402,3113005),(403,633898146676459616869356535982),(412,14500744182779632386066),(414,178125917454405),(415,164382223220766),(421,31132533399492327435911186),(422,7583834153),(425,13208440770560141221967),(426,28253503523),(428,8892330563605519409309),(430,1080992568864899114),(436,1612420623699329062),(437,7158192487895150117023),(438,14316276744793463750684),(439,89462576903015238763577379),(440,77380661263202141032865944),(442,103366625956794904827469846),(444,6287802019077125185725624383627314),(445,1085496715766096047),(446,59377789132842),(447,869298094726373403),(449,59377654890532),(450,828762947421675656),(451,5192893617573557370556499038159016),(453,1391682108208431160),(456,1058448729051619482),(457,9445818439364976648345),(459,59379802472489),(460,1040444776573755561),(461,167680758104094),(463,1085497268340482223),(464,8671010164367865340073),(468,127558852731075),(472,1715930288813129778),(473,486442641329258546),(474,208912377225276),(475,77380144857966264375058601),(477,29621708116834920140521492),(478,1153061708514386107),(479,122059549647008),(481,8486502191234996043970),(483,112713432350856),(485,17780412352524943700969345087399485490),(486,1153061708514517175),(488,1153061706769293465),(489,886396200846194710691126198302),(491,210015244394575),(492,195719647174733),(494,140203504705719),(496,1751961284318208030),(497,1085478024403820697),(498,14315177831297999798312),(499,1612398075589779559),(503,107605245117662175701565479),(505,30830486299436118354182174),(506,8892199941622528811161),(510,9445723872019407405208),(511,208914457501733),(512,52178243255090629814032643203130474515),(513,14429905055),(524,6369414459848786694579663816376346),(525,572017633064091710),(528,1896052830545313828),(530,124826276740063985788190775),(532,140203236450487),(535,1711563578719092793),(537,113262651236539),(538,14362935448),(544,11363464596172407316509),(546,218257487716386),(548,1085473625820438681),(549,57491017589530227767376192838092308498),(550,9408924974858332807344),(554,968387181864665239),(562,2089050),(563,69825297129531),(568,70729023046120027403337755),(572,115457101651563058035015710),(575,15237978948626922537015),(580,201765618565150),(581,17114587310),(583,1143974784800620604),(585,132507192058014),(586,1148547113099444398),(587,140203706007726),(588,1085496718316200105),(591,77378779596215884910428319),(592,199567937781810),(605,869297544702009494),(611,9445818464107142906061),(614,13355951675504417628234),(618,72846303896839356083912868),(632,9445602261084432310432),(640,999920077515235481),(641,918840439406518426),(649,172627285327898),(650,552185941841850547494351724680),(651,13577312605488443662409),(652,1917037),(653,990910129481719967),(656,1058472920455176358),(658,25502294061),(663,16108069098),(664,58337681405931763935813792),(672,3984920108869878431818),(676,7010586999661312336025),(678,13208350698567593484326),(687,1396151622572630038),(689,77380144655275690619691168),(690,8892199941622528868505),(696,1720444884227727407),(697,140203773485214),(699,32342123319908009335046172),(700,1040449724912836771),(706,59378191794212),(708,14094924879186719760487),(712,1085497817224151200),(713,172627486793770),(714,486442641329152041),(718,4888650045274046785122025443164328),(724,237501088940082),(730,208922041221180),(736,14093884491595489140783),(739,1144028117624897718),(740,27505866598602031528951835),(743,9445602264933259935897),(744,113262651236535),(751,213859441066002),(752,213310356422684),(753,216058464321554),(754,26374594578),(755,218257487577106),(759,1720444884227907663),(760,869296993469685911),(761,1765463286167887918),(762,3547457),(763,1896074820777869348),(764,1441187618846335008),(765,22971951976621062603735068),(766,217708402933788),(767,128149162370373057381564435),(768,222656205258780),(769,130869835760325128897200163),(770,213860246470686),(771,1044962120096473257),(772,217708537167902),(773,7248289833),(774,233103042428978),(775,1153043565163061401),(776,231453774987314),(777,235302065684530),(778,3252501),(780,3252503),(781,3219739),(786,3514715),(787,3547451),(789,3252519),(791,1720571878760570927),(793,14764515349),(795,3219755),(798,881506403376354894156268904484),(803,3350833),(806,3449141),(807,13208440770560141156425),(808,14094924830806597451855),(809,3547445),(810,210021687222334),(812,3449143),(813,3547447),(816,3383611),(819,3383643),(820,3383639),(824,13154746516),(825,229254751731762),(826,132505983787185),(828,231454446207044),(829,486442640188334121),(833,1153043563350950041),(834,508963387104264239),(837,139654084378792),(841,169328750559273),(843,486424497843789850),(844,1080994768224878794),(845,77380144857966262831554733),(846,486421748863352852),(848,3416421),(849,3449189),(850,3481957),(854,8523364149236147347609),(855,4685936919366223913033),(856,3383659),(857,633898146565720605632010608815),(859,3481963),(860,414364154825424916),(865,3481969),(866,1396163717401862169),(867,227055728476210),(868,77380144857966263704092865),(869,25502113821),(870,1085497266058829993),(871,869295343665315976),(872,1148536115969769625),(874,16108044397),(875,195720318378052),(876,140201558548671),(879,1396151622773956630),(883,1724940787072729168),(884,842274297670394025),(892,14765555733),(893,23891632169),(897,869298094726373546),(903,1085489569477435545),(904,1071983718397567145),(908,140752253616223),(909,968380035039043737),(913,120959433679001),(915,11806488200064675340313),(917,62128984391748),(918,215509513912350),(919,2877989338365145890834),(920,31132717844420014532444178),(922,127008492937417),(923,25502253121),(924,25502294081),(925,4685968441264879362108),(927,3383607),(930,216059135492124),(931,572016532612694076),(933,6369414459848749760555820544925722),(934,1148548761293119647),(935,3481959),(937,25503309883),(938,60480320782401),(939,199018987479114),(940,1630365194897940522),(941,1071985917487964323),(943,195720318345252),(944,3383655),(945,50581494759460),(946,8032611661429480801512135193804826),(947,1720444882482815007),(948,127008023060630),(949,13208364209366475857993),(950,3383679),(951,3984960623671989649449),(953,17114521750),(955,14429708438),(956,3416445),(957,77378779596217534916264096),(960,210015244378174),(966,869297544769233046),(967,131405465313438),(968,196819494158374),(969,1612349146651091017),(972,414364154825424932),(973,1040445326933655747),(974,13758890173),(975,1720444883556876367),(976,1085498367852109997),(977,3615931167705336791066),(980,105563922063512),(981,572017633063870523),(982,106663500783765),(984,905329639316201622),(986,869299193969451174),(988,70126220802705891154796680),(989,32342123319906909152313362),(991,27506124907062259125338139),(992,72846488553457668425375913),(993,25502244956),(1000,195719647043657),(1001,1058472919582498986),(1002,990899683181478041),(1004,486442641329111076),(1005,1058473471284469929),(1006,1720444884228071518),(1007,1071985917353828522),(1008,1387141674337378324),(1010,1612349146650828835),(1011,3449191),(1013,195720318345257),(1014,1387144423384997924),(1015,4827797864400149657990382807662745),(1018,572017633064108124),(1021,1950091627758764068),(1022,25502892124),(1025,195720653922345),(1026,1720444884026400827),(1027,210022761488511),(1028,1071984270166532259),(1029,202317723713616),(1035,77380661380308926557708457),(1037,11437274092115052650534),(1041,1040435979876753577),(1042,13135541006139197554724),(1043,508967238280806460),(1044,508967238280642608),(1046,8892402627796157341872),(1048,140202162528446),(1049,210021687222382),(1050,1058450378654703779),(1051,1720444883825385566),(1054,11437233557518980358191),(1055,1085498365570457769),(1056,9445818464106941358256),(1058,1387159816480686109),(1062,132507057873052),(1065,9445818463007429746864),(1068,1153042464846127257),(1071,1035950524204638402),(1073,1085498367852232860),(1074,8892402629444485013660),(1077,1085488469965807775),(1079,1044957722989633672),(1083,218259165700130),(1084,4685914397519326462002),(1088,38386272807148185243189276),(1091,3137857),(1093,968378385771602073),(1094,12885368873),(1096,122060220588185),(1097,1720444882952609823),(1099,1085496718383702214),(1101,195720318058537),(1104,10920972421984172711972),(1105,1917027),(1106,125736217911864370571698226),(1108,128658296529007),(1109,77380144848956864553558189),(1112,418884248469340188),(1113,26106159122),(1114,1765480878152605755),(1117,10403119253),(1122,25502294075),(1126,13624737989),(1129,6166585413865649138679527527186440),(1130,1720444884228071486),(1132,1720444884227596335),(1133,1720444884227678255),(1134,1062978720179380399),(1136,14967038126),(1137,117661368910023),(1138,96718234826099057001693231),(1142,71938207566063035659657382),(1143,71939609532131683140452521),(1149,1441187619047669808),(1150,1148547110146531482),(1154,1148550411634155686),(1158,11806208974138999431207),(1162,7121298999747462693017),(1166,1720444882751512638),(1168,195717969240100),(1169,1720444883825385534),(1170,1720444883556819023),(1171,1387139473971847193),(1173,1720444882751307807),(1174,1085498367583641769),(1176,14093884491596361850967),(1178,1040437629345521833),(1180,1720444884026613847),(1182,34155032438498081972142108),(1184,1085488469965807776),(1185,140203773452446),(1190,132506654728361),(1191,1153054010657964233),(1192,1062978718233223331),(1196,23891632164),(1199,1657386792527847503),(1202,1720444884227645487),(1203,1387141674337493012),(1204,126457461932231),(1207,1148524020133863590),(1210,1071986469458370723),(1211,25502253115),(1213,1148520721666203814),(1214,169329153204260),(1215,11437553315291949621286),(1216,100616521957416),(1217,1148547113099509926),(1218,112161730027669),(1220,122060220784841),(1228,1071985916682657967),(1230,195720318345284),(1233,486442642000461874),(1235,130857655681099),(1238,869299193969500329),(1240,11437553315291882373142),(1244,1085489569947197593),(1245,8892402629997260972201),(1246,118211393020057),(1248,127008492937423),(1253,1810604),(1254,119686534176229797346508827),(1255,1387144423384752147),(1259,132507192090782),(1260,869297544769233062),(1263,112163139592379),(1264,1058459173606678686),(1265,132507057873117),(1266,1040449724778659998),(1267,131407411994782),(1269,1085494516742807721),(1271,869298094726373530),(1272,1071983719337189542),(1273,1441187619047669792),(1274,13758865594),(1280,208923317321914),(1283,102815747006615),(1286,1040435979876753583),(1287,17047617766),(1289,1612349146919657510),(1292,8892402629995650359472),(1294,1071986469458403503),(1296,140201558532283),(1299,1414232541736960026),(1300,12886392889),(1306,59377789132826),(1315,1085488469965807769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3204ac4931259 0x9cc036400d834e 0x3262eb817a80db 0x5da068c0d701a1) (w 0x13ac30340f38bae 0x56e2738184824f 0x26b20b0c5d10395 0x2384038416585c6)) (q (w 0x5ee134872682ef 0x79203ec5db00f9 0xc340d9418184e2 0x50616a81408307) (w 0x8c208fc2c5023d 0xe7438b418582d6 0x6861d287168333 0x1c5a0d5c48d0e2d))) (q (q (w 0x117c38b41b18746 0x72e23087168367 0x1c5a0f2c4630e2d 0x11f438b41eb88f6) (w 0x7ce240871683df 0x1c5a0ffc4910e2d 0x29c38b40ad815a 0x2be0578716814f)) (q (w 0x1c5a113c4510e2d 0x114c38b4231889e 0x95621d83a68483 0x270212cc43b0935) (w 0x25d40db42658906 0x9d61e88370836f 0x2fa0c0c2db0301 0x29410340bf8446)))) (q (q (q (w 0x81e0d98230814b 0xeea13fc8e11121 0x152c3b542818442 0x24342a642938972) (w 0x1d3412642998972 0x1252126c48504ca 0x24b437a429f8fb6 0x259a162ca29111a)) (q (w 0x1bca171c6fd1452 0x6ac017430384d6 0xe2411841ab83fe 0x1c0400386fc83ff) (w 0x76c0c8430d843e 0x85c02184d48323 0x4d609a88908087 0x12aa0edc2610de5))) (q (q (w 0x4ea130c40503de 0x176c42985a30866 0xcb642c84348277 0x7960e581e50045) (w 0x94a197c3650665 0x12a2198ca0d08aa 0x202a046c08d0a2a 0x1be411b433386ee)) (q (w 0x6c40f7823086e3 0xc5c4ef870083df 0xa421c0c2b7059e 0x10321cec211039e) (w 0x14c429a43a3878a 0x12a42538183080e 0x14c40e943a589d6 0x3bc07d83a501ae))))) (q (q (q (q (w 0x4408987b1007e 0x1de421740ef8376 0x3bc50743a58d42 0x3be12e8a2904b6) (w 0x14bc14181d30119 0x4408985d9073a 0x974514825b01de 0x3be17b852e811b)) (q (w 0x28a21d3c21b0e39 0xeac17c40ef81de 0xe243b686990ece 0x14dc2a38545096a) (w 0x1fd44d185410db6 0x103c27b87250b5a 0x4cc2c242f988de 0x109c2f08373054e))) (q (q (w 0x17bc2e0823f0c0a 0x1db4334891d0ece 0x160a1b9c46f081e 0xccc2a385fb06ee) (w 0xc942d7822d0992 0xdcc34f86db0d7a 0x1c9417c845908b6 0xcec0614333843e)) (q (w 0x16b42d7822d0992 0xc9634f86db064a 0x6bc15381d306e1 0x14442d686e10c9a) (w 0x1cbc02585e086e3 0x8dc25b804b8c0a 0x1b84351864d098a 0x18142f082a90b5e)))) (q (q (q (w 0x6422e837086e7 0xcd419d833706e6 0x181434a87130a22 0x1afc1fd858286e3) (w 0xaa435080a50e8a 0xdc42c284c9054e 0x18fc39687130a22 0xdc639285ef0c0a)) (q (w 0x17c12585b906e9 0x1cba125c5a50bca 0x92c30884110826 0x1b8c41486c30b06) (w 0x16bc0a680a50dc2 0xdc4116812d0266 0x1824396863f0c56 0x1d9c2f789650c0a))) (q (q (w 0xc943b6873f0cd2 0x1444297816b0666 0x1c54389821f0e4a 0x9740b486fd011a) (w 0x28a407787290602 0x151437385ee829b 0x17c397424b87f2 0xcfc0c9406180c2)) (q (w 0x25943c080e306aa 0xdf437587470dc2 0x14414e88c5146a 0xc5c1c084330e02) (w 0x6bc0108211039e 0x27843e940218a22 0xbc197841d0f5a 0x14d428d83c10792)))))) (q (q (q (q (q (w 0x9941d1802103a6 0x82c21983168043 0x16bc0178701052a 0x115c371851b118a) (w 0x1694261872b0d4a 0xadc0ae87ac8423 0x82c0ab85bf0182 0x129c20e802f08da)) (q (w 0x57613281130a36 0xecc13283a30421 0x28a412d8113141e 0x87c392851104ba) (w 0x534077808d0dfa 0x13dc01087248423 0x28a412d80218226 0x1ca404686fd04ba))) (q (q (w 0x132218bc14d01de 0x1a8c192c77907fe 0xc92197c6ed0dd6 0xc5c38e43258d42) (w 0x84610885a50962 0x57405281af03a5 0x191c35f86eb0b06 0x16941d1868d074a)) (q (w 0x96c0108265086e 0x1e428881690602 0xddc507841f0e4a 0x1c4c37e8211066a) (w 0x234077814d0e52 0x862978a2904ba 0x61a046c1db0df9 0x442768123039a)))) (q (q (q (w 0x10740f687de81df 0x161c029801d05fe 0x8c29989df01fa 0x176c0c68683095e) (w 0x15941ce80d70226 0x85c07785db0892 0x974046802104b6 0x20cc253401d9452)) (q (w 0x23840ce40218eda 0x110c2f2861081df 0x38c39684790132 0x3d40c1853081c7) (w 0x3ec07c83bf0046 0x8f42de403f807e 0x151c18d40f99426 0xbc4ef836a81f7))) (q (q (w 0x6c40d081990866 0x3f646e89750a0e 0x19e47083a900cd 0x19c206cc0d90e49) (w 0xdb411b8335008e 0x640d782a7036a 0x18142c086450402 0x1a8c32686c3004e)) (q (w 0x1b8437182d505ae 0xfec28f85ad0836 0x28a418080d907f2 0x1bf410f825d02d2) (w 0x6639487130e4a 0x8629280210db5 0x16f405282d70735 0x20a436d876d12ca))))) (q (q (q (q (w 0x17cc2de40278b5e 0xcba06cc9650b76 0xaa43a280d906ee 0xfe41fd8021004e) (w 0x147c22b871307ee 0x8fc2ff85e68043 0x16f406185fd087e 0xcec2d284b70b76)) (q (w 0xc941d2876d1242 0x1afc35e86c30d46 0x8b415382a90d82 0x84413857f045e) (w 0x9740b483010a3e 0x1c4c39286fd043e 0x23451481130e52 0x54c03340198032))) (q (q (w 0x141c3ed802909be 0xe040c4837c8043 0x6640ba85090e02 0x238c19984e501fa) (w 0x141c180825b0e2a 0x5a438987250a3e 0xa646e80ee804f 0x1bac3a380e30dc1)) (q (w 0x14414e88c5146a 0x9940148701059e 0x147c0108027083e 0x14fc2a385450e3a) (w 0x44c00c853705d6 0x23412e8a290e52 0x1c9437e821f003a 0x4dc20b82ca8033)))) (q (q (q (w 0xcdc2e48a35059a 0x53c29e87d1025a 0x1c8445189590dae 0x119437e8a2905fa) (w 0x1a8c389829d0032 0x25dc36d86610dc2 0x8638087250a3e 0x53c0c784711469)) (q (w 0x1c8405982b70eae 0x44c2ec82f7063e 0x96c010882903f2 0x64232808d1452) (w 0x25dc37186b7053a 0x8638087250a3e 0x1efc39782cd1469 0xabc0968337082e))) (q (q (w 0x84c258875f133a 0x1a8c010871d0162 0x147c4bb86e10db6 0x119438987250dfa) (w 0x14435f86ab0032 0x5241a540218e02 0x9e3f284d1099e 0x20c438e81bf0e29)) (q (w 0x1aac033c2e10436 0x1c4c39088a3074a 0x147c00c80211452 0x6451482f70e4a) (w 0x860d884328033 0x44089803f0f61 0x283c08681bb09d6 0x974514825b0b6e))))))) (q (q (q (q (q (q (w 0x94201fc019011a 0x176407a86d10416 0x974514825b0226 0xfc3948019011a) (w 0x23412d81068033 0x3e201fca290032 0x12e41d286ab0dd6 0x1c7428c87210dfa)) (q (w 0x1dda058c7291152 0x26ec03e849303ea 0x1f627482170892 0x974514825b0162) (w 0x2c600c801d011a 0xb542aa81490621 0x38e0d0850681b3 0x34c0b3858b02fd))) (q (q (w 0x22421889b913ea 0x15740fa848705be 0x11241fa821713ae 0x105c04c87a28113) (w 0x1cc403189b081a7 0x95430483230c32 0x624013850b0aaa 0x195c5138593012e)) (q (w 0x1c0402886ab0c9e 0x26c430c806281eb 0xba031c7310c12 0x1e403180db143a) (w 0x9a031c415083e 0x184403180250aaa 0x1e406980f50cca 0x195c15b841f043e)))) (q (q (q (w 0x1c0402886ab0c9e 0xf0a012c7130962 0x277c01280e303d6 0x22450c8409080a) (w 0x1c741fa8449052a 0x96c39480b100fa 0x85c37e801d011a 0xfc12e8a290032)) (q (w 0x965148019043a 0x85c22686d90891 0x1ca42378000804f 0x7437e8019004e) (w 0x1c54514825d011a 0x6344ef4027804a 0x6412d811307ea 0x1c04514825d011a))) (q (q (w 0x9842194027804e 0xfe2ed81cb13ea 0x1ca429b87190b85 0x14437582b70bb6) (w 0x112401f89df0e02 0xfd4089802708ca 0x6412d825d011a 0x7cc3f740639452)) (q (w 0x22a407183470952 0x18c1db871d0f26 0x176c39480250e2a 0x171c00e86cd0e26) (w 0x277c38080510d56 0x9c2328449007e 0x97404683f50226 0x6cc514801904b6))))) (q (q (q (q (w 0x21940574019804e 0x5200ec0a701c6 0x960be817f09da 0x21943ad801f04a9) (w 0x6c4118400b8016 0x26f415286ac803f 0x18e236894e807f 0x146427d818b09f9)) (q (w 0xb04161407d89ee 0x236081893c8113 0x2be52386750b9d 0x63410a89850a05) (w 0xb6c08985cf0d9e 0x34e089818c8163 0x1c7206dc8bb0839 0x23207ac8a90f26))) (q (q (w 0x23618283070202 0x20a07cc1910eb1 0x2b44eb408384e6 0x664120801d803a) (w 0xc195844a81fb 0x112c2a784fa8007 0x99c4c0897a8203 0x9e232825b004e)) (q (w 0x17f2081c90d04bd 0x21dc2e486390e96 0xaec47241078442 0x48e33d86f4821b) (w 0x111204bc0970579 0xa6c22041498446 0x3a407c414d8442 0x1f7446a853b12be)))) (q (q (q (w 0x53e244855681f3 0xba0a9c1f3005d 0xd9c127415d8722 0x59e17682a50ada) (w 0x1cd20bac1911245 0x24e1af809311c2 0x223437980830de9 0x5fe38682691452)) (q (w 0x1bd20c1c1eb0855 0x9a444686f30102 0xbb413f40818e1a 0xe3c39741879116) (w 0x2b40f982268317 0x4cc15087ec831b 0x676205805c8323 0x4860a381950241))) (q (q (w 0x3320d8c4a109f9 0x7fa066c2650e6a 0x6d63ee820d08da 0xba0ddc5e50985) (w 0x6ac00f8227015a 0x2b6219831c803f 0x6ae08582e5063d 0x1804007864511a5)) (q (w 0x6fe04e831c801f 0x74e10b84e90f71 0x4441ac826102a5 0x824107802303ca) (w 0x139c205882d098e 0x2b20a9c5db0ab2 0x7ac39a40ad855a 0x7964f586f483b7)))))) (q (q (q (q (q (w 0x15220f6c1eb0859 0x56404a892d100e 0x71c131870c83e7 0x23820fac6fd0e52) (w 0x102c4a784af022a 0x89c2ed87a883ff 0x7ac205894f094e 0x29c426801c8417)) (q (w 0xa9c0998382803b 0x836110830c814f 0x3440d581a90f1d 0x20fc10b826f0f6a) (w 0x83e2ed82db0d9a 0x5543c788e11311 0x176c13781ab004a 0x9fa0aac217107e))) (q (q (w 0x8462ed81130ac6 0x56404a82e50a91 0x1cba0e9c1d3002a 0xf5c405422d825a) (w 0x17da117c72d01f6 0x8ba11ec2a70266 0x1b1a11fc57101ba 0x1a127c8a3041a)) (q (w 0x37c416425187ba 0x21ac009849302b6 0x16720adc4e7148e 0x9762ac840b09ce) (w 0x144428c85591375 0x444056425f89d2 0x1bc24940ad880a 0xf7c0a742618ed2)))) (q (q (q (w 0x102c45589ca829f 0x98e2ed84e702b6 0x99e2ed86b311c1 0x176c089807701dd) (w 0x15e4130809280ef 0x24e274840b03ee 0x2794470806f0859 0x156444b87db1012)) (q (w 0x65a077c4e90752 0x62442088ef13be 0x85c3ab84ff0a6e 0x10720fbc4b30bb6) (w 0x1024088834700aa 0x129430784a906ca 0x1e0411483f280ab 0x862114c2cf12fe))) (q (q (w 0x1424104859b03c6 0x6cc0c6809483c7 0x1bc0d38a06812b 0x1f6c470802f085a) (w 0x67c338406f8752 0xa428488e1019a 0xba014c26511ba 0x10cc4cc80cb0a36)) (q (w 0x9940b680290746 0x32e470842a8053 0x1392066c18d03cd 0x6cc06641a791c6) (w 0x79c17a829e819b 0x9cc17d41e789d6 0x68a0acc15912f6 0x7242d084930216))))) (q (q (q (q (w 0x56c13189cb039e 0x66a085c4e70816 0x272c2e8852d042a 0x56e3878a47015e) (w 0x66e20586c903fd 0x66c04e849f13ad 0x272c234852d042a 0x22d432a409d83fe)) (q (w 0x104c0d985e3129e 0x7a0cdc40f0822 0x37a00fc1b306f6 0x275c2cc859b080a) (w 0xe7c0bb40df8bb6 0x21ac4eb41a392ea 0x278c36641c9907e 0x13c20e7c5db03fe))) (q (q (w 0x45621588e1022a 0x4ac09280eb0ebd 0x1c6c08a802512d2 0x3ae0e7821704de) (w 0x7fe1c980d313bd 0x7fa065c1650195 0x99c2c841ff8bb6 0x21342358111055a)) (q (w 0x41e20a81068413 0x23f2130c9d70081 0x3f206ac2f101aa 0x48207ec1cb0a56) (w 0x180443b863b025a 0x48610f84b10bfa 0x3f400e89df0519 0x3f4010824081fb)))) (q (q (q (w 0x1042794021803a 0x824201817701be 0x275c4ba85db013a 0x722020c2090806) (w 0xba207ec6cd13c6 0x4f44bf41c98a52 0x10cc1b541cb8dfa 0x139429089f113ca)) (q (w 0x1842063c9ef018e 0x4b419b88770292 0x1f4426284c30bfa 0x59422a42418d46) (w 0x69447641658976 0x55e0ab856f05ba 0x9120d2c9eb0df9 0x151c07d83ef05ae))) (q (q (w 0x160441e8200848b 0x20da100c641048a 0x87438a42458562 0x1efc3b2421d881e) (w 0x9fe11089a310ee 0x12a411385f10859 0x176c0d981eb003e 0x2204495872c803f)) (q (w 0x1aac37586510c5e 0x181214dc4b100a2 0xa7e375805b0ca2 0x1834339865b0e9e) (w 0x16c39642a18b52 0x10f432b86eb0f3e 0x7fc37982a10242 0x87c06c81850dea)))))))) (q (q (q (q (q (q (q (w 0xa6c38080410dfa 0x16ac22d81c90bc2 0x149c29484f70602 0x1c74258851f0e4a) (w 0x1844330810680b7 0x1d8c37086db025a 0xa6e38087fd0442 0x48432b86ab053d)) (q (w 0x36410f84b10542 0x85409d41218bc2 0x7fc307868309e6 0xa5413381210de6) (w 0x1c7427b86cb0b62 0x1bf42ed809d04fa 0x249c05f409d8082 0x181439785e1025a))) (q (q (w 0x194420b841501ce 0x19643f386110eda 0x27437086db0c9a 0x10437e821f01b2) (w 0x1c74258805b0536 0x149c294851109ee 0x16e28f8725003e 0x72423988a10e59)) (q (w 0x116c2df85bd0f02 0x1d8c0b786310dd6 0x12a204ec13100a2 0xc9c06389cb061e) (w 0x2c0db87a111c2 0x274380800b91ba 0x99407785590dea 0x1c942ed801f00b6)))) (q (q (q (w 0x41a02dc5110a3e 0x1844330827f07b2 0x18bc099812d0d46 0xe0c37086db0ca2) (w 0xa744bb86ab0dd6 0x2fe258822100a2 0x34c30789df04cd 0x3bc37a40c78bb6)) (q (w 0x2fc1c1871d0262 0x1bca05fc4f7053a 0x116422d80c70242 0x31e38084f708ae) (w 0x131407386510459 0x1a8c32c87e70eda 0x1b8436d8417082a 0x36406385ad1346))) (q (q (w 0x10425886fd043e 0x2fc38080a70e3a 0x3bc2ac800a8083 0x1c04104804104ca) (w 0x16c2ed801f017e 0x107403f80da8017 0x89c0cc88cd081a 0x7ac10381db03da)) (q (w 0x1bf200fc2650366 0x23141d086db08fe 0x1c9439487010d16 0x10ac26b80288083) (w 0x55c03788e109d6 0x279c4cc402984ca 0x180a037c40302ee 0x16543538877027e))))) (q (q (q (q (w 0x1fe10f8131098a 0x30426c899902c5 0x1fc45980310752 0x17842fe863b032a) (w 0x13dc22c845b0c02 0xc6037827d003e 0x186c3a283ad0135 0x8d407385a5045e)) (q (w 0x1db433384c51136 0x1a8c32686590d86 0x16b437086e30db6 0x87c0a080310552) (w 0xa5441a806f0dfa 0xa437a81310706 0x7c020827d0866 0x2c3928a0f04ca))) (q (q (w 0x2e394805b014e 0x1bac35585890e39 0x7b200fc721062a 0x7ac0ed818300aa) (w 0x1bd2014c5db0366 0x1b6c098847f034a 0xc614e89770706 0x15dc12086b503ed)) (q (w 0x13434e404189d2 0x39c16a80410552 0x1c4c37e821f114a 0x7fc04989eb0de6) (w 0xc543758657014e 0xc438084330052 0x1164007404184ca 0x1b8c03b87c30de6)))) (q (q (q (w 0xe0c35282950552 0x42c09886fb0e26 0xc438080410dea 0x176c00f82650052) (w 0x29c45183010afa 0x1c8418a86310a32 0x4c41548382801f 0x18fc28b80a50e8a)) (q (w 0x17cc39a86050e26 0x11b41ea80e903aa 0x1f7446a85811016 0x3c3928a0f05d6) (w 0x29c18a86bf0dd6 0x1ca400585190e42 0xb4c397400b8602 0x289c2088413023a))) (q (q (w 0x192433086c70a26 0x88445888450172 0x1ae2007c701053a 0x10241a3800f0df2) (w 0x14dc26980e31432 0x1b343898793069e 0x149c2948511042e 0x12c41a9829d0442)) (q (w 0x14435586eb0c5e 0xa60d980210e02 0x3c363842309a5 0x5bc3b186490b7e) (w 0xa437a81310d26 0x1aac37583530c5e 0x84380822100a2 0x149c29484b10366)))))) (q (q (q (q (q (w 0x21e42a98880801f 0xa6c11081b908b6 0x103c23784b10e02 0x7fc36684348053) (w 0x4c1e382768063 0x291c42f811113ae 0x253c205894110d6 0x2c421a40138bb6)) (q (w 0xc8c00980170083 0x1fec2d440138bb6 0x61437e80130292 0x17f401886f50262) (w 0xc0422b85ab08b6 0x14a4288871d0962 0x15638a840f0a4e 0x272c10a82ab037d))) (q (q (w 0x2dc3f0405b8bb6 0x1b6c32684210cce 0x17f415486cb0dc2 0xb6c02d80130292) (w 0x87c11182250dfa 0x4c438a840f08de 0xdfc22340138dea 0x1e6431286fd052a)) (q (w 0x4c3098673028a 0x15401886f50262 0x3c237840f0052 0xc0428885290a4e) (w 0x12c42be84f70e2a 0x273420c400f8e3a 0x1c4c19d85e70c72 0x66c26184110826)))) (q (q (q (w 0x4b435186110cc2 0x1b8436d83530c5e 0x25dc35586eb0706 0x12c41108051053a) (w 0x6cc0104013814e 0xc8413786fc8043 0x2d408882ad0242 0x85c01886f3109a)) (q (w 0x1c0401080a703fe 0x176c38e800f0026 0x392014c71509ee 0x18bc0a482d906a2) (w 0x1b1c2fe891d124a 0xaa43b687610cd2 0x1fac2ca83830d3e 0xc0401486f50262))) (q (q (w 0x8420780a70962 0x1c7400780130e02 0xa638a84f70bb6 0x150437083ad0cf1) (w 0x103c01484590b5a 0x4c380802108de 0x1c5438e84b1001e 0x164a007c5db09ee)) (q (w 0x1a4c0b786490cc2 0x97c28486f50312 0x10a009c5590a22 0x1bd427489eb0396) (w 0x4c1c1812b0262 0x1c04028829d0cae 0x102009c1530042 0x165c19640218bb6))))) (q (q (q (q (w 0x238c010816309c6 0x25d428383271396 0x27438088dd0f42 0x97c13186f5002e) (w 0xa62ac85db0a22 0x1d1c37e816f03c9 0x2132000c29d0002 0x13a41db85a1015a)) (q (w 0xc62ac85db042e 0x7843b3814f084d 0x11bc3b686691272 0x192431e4041881e) (w 0x22cc02f80410d3e 0xe0c15480a70bc2 0x103c2ca821f0262 0x116419d83968083))) (q (q (w 0x1c4c01086fd0082 0xc437a810b002e 0x438087a11396 0x1564009846f0052) (w 0x15f42ed800f0996 0x8a2007c4f70e2a 0x7bc1cc401381ce 0x18dc20040218366)) (q (w 0x247430888b50bca 0x4c37e8021081e 0x19842f788db025a 0x195c37583830d46) (w 0xa7414b86e10db6 0x1a2c11088c500a2 0x283c27b87150e02 0x1c9428f80a702d6)))) (q (q (q (w 0x4e394800b001e 0x279c01784331331 0x860d9818d03de 0xa649c876701f5) (w 0x1a8c32c86c30401 0x18a401486ed0dde 0xbe422c845b0e8a 0x5a449a86fd043e)) (q (w 0x147c053816b0602 0xc07240318e4a 0x17bc48e81e1045e 0x1db433486670d7e) (w 0x524262869f0d42 0x103c237851f0b4e 0x12401e82348007 0xc3ec88b300b2))) (q (q (w 0x29c3a285e10bfa 0x147c1c182a9081e 0x8c04f89e68007 0x1bcc00183ab0d32) (w 0x67c0de800d122a 0xb6c4f7828b0122 0x4c41c1829504fa 0x1c9428f80310dea)) (q (w 0x92c16b804a8007 0x19644128235048e 0x1bb402f86a30c9a 0x6c01488b30cee) (w 0x12d422c87450bc2 0x5042ca82f9096e 0xaa400186fd043e 0xc437a81310706))))))) (q (q (q (q (q (q (w 0x29c0098021081e 0x3c3928a0f0a3e 0xe00587150e52 0x3d441b80630e25) (w 0x1bf2006c7210e3a 0x253c37a842503a6 0x1b6c23681310c22 0x25dc00083830dc2)) (q (w 0x3e2ed8221053a 0x70c15b88ef032d 0x1bf429986c513be 0x27ac1db86f31082) (w 0x176c0ff821709d2 0x8141b7872e8027 0x16543b384110826 0x153c0c487030dfa))) (q (q (w 0xebc27d84ff0aa2 0x1ac437187c30186 0xe0c34f86a5052a 0x4c37a81310df6) (w 0x3c380818d0926 0x228c18081b3001a 0x195c3188519014e 0x1c8418a86eb0d56)) (q (w 0x112a006c5db0afa 0x88c11286670f76 0xe0c3ec869f0552 0x4c37a81310df6) (w 0x22a42a780010e02 0x247449c81e10a6e 0x228c006846f081e 0x1bac32b8519014e)))) (q (q (q (w 0x6d2000c721062a 0x294401869f0d62 0x11dc46c86050c7e 0x1f742f785810366) (w 0x439282eb1262 0x29c18a86bf0dd6 0x1c5400185190e42 0x618087290016)) (q (w 0xc640d580750271 0x17442e7802504ae 0x282001c21704de 0x32c16d816506c2) (w 0x34c138877a8017 0xf92006c2db0226 0xf840eb81310266 0x23ec2de82a301ba))) (q (q (w 0xafc33686eb0b7e 0xda007c22100a2 0x19b43bc85af0d96 0x177c321820311f6) (w 0x15c0f6841510ee 0xe432c81330dbe 0x47c05e82a3028e 0x87c06c82b30492)) (q (w 0x1ca437e81c703ea 0x82c4b440138e1a 0x7ac0c188910462 0xfac3ad401b8366) (w 0x2384038802f0856 0x8620189d704c2 0x4b4375838d02e9 0xc540e887550166))))) (q (q (q (q (w 0x1c8445480a70706 0x61c37980210a32 0x3c380801b0e3a 0x275c0d1401b8afa) (w 0x1bd430585110a32 0x1c0400984030036 0x1c340b9857d001e 0x4e38e87290002)) (q (w 0x63400e81ef02b9 0x1bac14c82448037 0x2cc096866d0d56 0x29c1c183150eaa) (w 0x146439088a902f2 0x7638e81730e1a 0x17200dc1b30035 0x102c1f1894f07e2))) (q (q (w 0x43c1f688628043 0xbc20284af094a 0x3dc0e0402593ae 0x1a408480870952) (w 0x984012402985de 0x1d1a010c0210052 0x275c15b85990a22 0x31406780f1051a)) (q (w 0x13b44a783fd095e 0x5cc01084350816 0x8638a801b08de 0x14b40cf85370a11) (w 0x8422b89cb091e 0x6c394846f02e6 0x21410c40218e2a 0x9642cf802d07da)))) (q (q (q (w 0x253c257810913ae 0x275c0f140258816 0x6c01284f30052 0xe444eb8386804b) (w 0xff425780c501e2 0x9421a840b129e 0x8437a860b0a22 0x3c3808013003a)) (q (w 0x1c3439481730afa 0x8e436d40258002 0xb62d887990dc2 0x149c01684570049) (w 0x1bd4098860b025e 0x103c237871d0042 0x3c380801d0036 0x438681730afa))) (q (q (w 0x9600987150e52 0x174045886f0a01 0x4620584ed0022 0x1c8a018c7a105a1) (w 0xbc2838031119a 0x129a01bc9d704c2 0x70407b81b70b1a 0xbbc0348109010e)) (q (w 0x9043704037806e 0x213439b80a7016a 0x4438980370a22 0x7400d871d0962) (w 0x5cc2be800f0e02 0x221c18440398e1a 0x129c32081ad01fe 0x141c05a83ed0392)))))) (q (q (q (q (q (w 0x15f44eb802f0062 0x14443e0852902d2 0x112018c4ed0816 0xd1412a89510152) (w 0x3b401a841d0682 0x1444018802b05de 0x130a015c40b0036 0xadc35180350076)) (q (w 0xc639b87470dc2 0xe4018802b0869 0x6c237871d0962 0x15f40078701003a) (w 0xae38a870d02e6 0xe24112844b0b7d 0x142c308876d0cce 0x1b6c29b85530aaa))) (q (q (w 0x123c296819f0dc2 0x1ca422b89cb0b62 0x5ec39640358e02 0x1f841a98225009e) (w 0x19343f386110bea 0x6b430a86ed0de2 0xb422d81c90bfa 0x182c0a1812f0a4e)) (q (w 0xd401586f50262 0x6c237840f004a 0x1c5438e84b10e02 0x15f4007801d0026) (w 0x1ca4000870d02e6 0x1f9c1a98378803b 0x47c05e84110cb2 0x7437e81c7043e)))) (q (q (q (w 0x1c7425880130e2a 0x4e000870d0e52 0xcc4017894d04f5 0x99401f8403054a) (w 0x153c0c58100803b 0x103c48e893903c2 0x1bcc4e7809508de 0x1adc33380dd03e6)) (q (w 0x4b433686eb0c9a 0xc5437086e30db6 0x1c8445187370706 0x7438a84990a32) (w 0x15f400787010026 0x4394870d02e6 0x1f8415b838a803b 0x272c20e80470382))) (q (q (w 0x1e840db825d119a 0x144428c85590a0e 0x1c0400e86f50c16 0x1c340b9857d001e) (w 0x3e00987290002 0x40a00ec0e10565 0xc54143866d0652 0x146439088a30986)) (q (w 0x13a40968033003a 0x1bd415186a30cb2 0x87c1598249017a 0x3c37e81c703ea) (w 0x1c3439480130996 0x64a007c00102e6 0x15c415f837d11aa 0x760b3806e8027))))) (q (q (q (q (w 0x1ba401783630155 0x20c13981c50052 0x1c4c23780cc804b 0x17940dd83370062) (w 0x9437989cf0bc6 0x2604370864d0d46 0x54400e871502d6 0x1c84095834d0dea)) (q (w 0x4c38086b701f2 0x1b8c361823f0c6e 0x1b6c3b686e50bea 0x5cc1c1812d0e72) (w 0x1c34392851f014e 0x67c29b89a6804b 0x1cec237840f0a82 0x1c5422b81b31396))) (q (q (w 0x1bd40a88025003a 0x1c84380812b069a 0x1adc31b801301f2 0x1b8c361823f014e) (w 0x1b6c3b686e50bea 0x147c1c1812d0e72 0x4e38681730e4a 0xcc4f980bb0671)) (q (w 0x4c37e81c705c6 0x1b0c3b685f5047e 0x1b94351864d0cb2 0x29c37086e30db6) (w 0x283c2ee851f0e72 0x1c340b9800f0e4a 0xa000c7290002 0x87430840038f1e)))) (q (q (q (w 0x14451820d08ca 0xef421a400f8002 0x25dc14a87010522 0x85c00786e10b5e) (w 0x1428c85d501e6 0xef438a400f8002 0x1f6414e840f0e02 0x83423281310ede)) (q (w 0x3c37a4013800a 0x146445185d50026 0x41d38001000a 0x115c12781fc801f) (w 0x122c38a84a5081e 0x13b4205881704ea 0x1428c85d508ca 0x4b404b804a803b))) (q (q (w 0xed419b86270266 0x16a43ec81df0db6 0xd3c12783b30502 0xa4c15a8715081e) (w 0x834232801d0e26 0x3c0b9870d0e42 0x146438e80130dea 0x42ea80051146)) (q (w 0x1072009c0510d56 0x1b6c19a80470b6a 0x103c12783b30502 0x157c02b87730e2a) (w 0x14432b80130dfa 0x1464451820d08ca 0x5cc3868001000a 0x46c3804013801e))))))))) (q (q (q (q (q (q (w 0x2412009c0010026 0xf3437e881b027a 0x46c380870d0baa 0x1c0402886570246) (w 0x3c38680130236 0x400288a30a32 0xd6c2e880a0801f 0x1d4c285401386ae)) (q (w 0x5f435281250dc6 0x25a43c8813d01d6 0x6ac4eb81150692 0x14ca00ec5db042e) (w 0x55414483c9039a 0x102c0e786cd0026 0x4c00a801c8027 0x2c38080510d56))) (q (q (w 0x3c12d80190422 0x1bcc13586f5003e 0x3c00c825b0422 0x6439480810e3a) (w 0x35c50c400b801e 0x17442028313095e 0x6422483930226 0x4e2ed8217001e)) (q (w 0x4200ac5db02b5 0x674276808b08d6 0x11b445485c28023 0x2bc3878015056e) (w 0x14c42640158bb6 0x3d41c2808f01be 0x54389801709e6 0x1c0402886ab0dd6)))) (q (q (q (w 0x3c00c825b001a 0x176c00587150e52 0x1f52006c1130026 0xf4c46681a1022e) (w 0x11dc23a81b3040e 0x119c43c86ab08da 0x12c415f822100a2 0xd540a587908027)) (q (w 0x1b8435582c70592 0x144439b83a50e8e 0x11bc01a86af006e 0x1c04010801b081e) (w 0x1c34394823b0026 0x1c4c1a784b102e6 0x3444686f50022 0x2c38a800f0032))) (q (q (w 0xc5435540138e3a 0x1c4c009872101ea 0x1c5439480190022 0x3444686f50016) (w 0x6ac001400d801e 0x96c2ed8019042e 0xadc1e54003801e 0x6cc068840f08de)) (q (w 0xa7400181a908ae 0x83c39087010442 0x3f441f86cd09da 0x85c38a801904b6) (w 0x1c342ed826b0dea 0x10d400786f304d2 0x2c38e87290962 0x32400c4003801a))))) (q (q (q (q (w 0x1cda005c003001e 0x1c5420781370db6 0x9a425c86f307a2 0x1c3439085190e02) (w 0x1c2ea800b0e3a 0x640018465000a 0x35c2b24003801e 0x101410a869b095e)) (q (w 0x14c249802f0046 0x34c00b808f070a 0x96c08985630216 0x6400189eb0bb6) (w 0x27ac37a8303001e 0x16001800f0032 0x152417787ab0e01 0x260437985190e52))) (q (q (w 0x15642b084930dea 0xb1444682690a6e 0xc26580050e1a 0x224a001c00f0032) (w 0xb84418400588ee 0x9942e883308017 0x8dc31984c8801b 0x3e0d781331396)) (q (w 0xa0c21583e70e41 0x115c37c4011890a 0xcd432985b30466 0x18441d985a90dc2) (w 0x1aac0088715081e 0x11941108051053a 0x2008c51f0962 0x4a419e401385ee)))) (q (q (q (w 0x14e40d884cd03b2 0x4c390836900ce 0xecc35581330d6e 0x103c33987d90c1a) (w 0x2c37e8715043e 0x147c008870104a2 0x119400187250962 0x410d871d0002)) (q (w 0x173c0fc88288017 0x14e42ec82e70a3e 0x1c9438e83dd0e42 0x283c1288701053a) (w 0x4600580190006 0x1c740b8813d12dd 0x1aac1ee87210e4a 0x1bd4128870100a2))) (q (q (w 0xc50780110606 0x32008c00b0032 0x2c00c801104b6 0x236c0028604801b) (w 0x1974028824b0dd6 0x49c13687010e26 0x8ec1808169126a 0x1ca4008800b0032)) (q (w 0x1c9428f800d0e2a 0xe543cd40058006 0x277c0af80650686 0x6040b089d90f1a) (w 0x1e408980050d16 0x2c00c801104b6 0x49c21a40058006 0x6400283030dea)))))) (q (q (q (q (q (w 0x86c00680110016 0xc50740058022 0x2341d586988017 0x174c1e783eb056e) (w 0xc0ee8573005e 0x1214215877300e6 0x13435b807c801b 0x14e40c786e30092)) (q (w 0xd7450082850972 0x19b400686d50e42 0x1c0444880510de6 0x2c23280a3090a) (w 0x1c9400281730e1a 0x1bca006c71d0006 0x223413486f5026a 0x14386800b001a))) (q (q (w 0x1c04110828e801b 0x2c2328715081e 0xc392871d001a 0x462008c0050e1a) (w 0x17dc24b82250a6e 0x195c35580d50c22 0x1a1411586f50dc2 0x12c428f834d0e72)) (q (w 0x5cc386801105e2 0x1c740018725000a 0x11940068715081e 0xec450040138016) (w 0xc390820d000e 0x3438a840f0e3a 0x4c003c00b08ca 0x125c03485728027)))) (q (q (q (w 0x4417880d504a6 0x1bd438682690de6 0x4c12d8005111a 0x1e005800d000e) (w 0x105410985e30111 0x1b0c36f812d082e 0x19643f385f70c22 0x1ce402b86e10dc6)) (q (w 0x11943b984b10a3e 0x140b9870d1452 0x87c38e80030e4a 0x3600580070dfa) (w 0x1c5420784b10615 0x143868465001a 0x87c38e80030e4a 0x1e00580070dfa))) (q (q (w 0x1a000c5b70001 0x2e00087290852 0x88428980090c21 0x1e740c481590e02) (w 0x8f434c850f0756 0x15ac4c1871111c6 0x1c54207824f06aa 0x439484650016)) (q (w 0xd344c086f50a3e 0x198437080070996 0xc39287390db6 0x1072004c0050e1a) (w 0x1ec121400b893a 0x188c314810507de 0xd3400384cb0672 0x1964351821f0d3a))))) (q (q (q (q (w 0x198404b82b90322 0x5340b9810d0db6 0x193437285f50bf2 0x1a5c04c87390dc2) (w 0x1438680090dfa 0x119400187250a3e 0x7a2006c0010e52 0x1ac26b84db04f2)) (q (w 0x99412689430856 0x1c3b981f1090a 0x1bd400480010e52 0x1c340018725069a) (w 0x460068701000a 0x1b7c1e781fb00c1 0x174c15b8a21060a 0x5b425a82f30016))) (q (q (w 0x93c308856b03ce 0x1c040088715081e 0x17d44be812d001a 0x1b94023864d0cb2) (w 0x1a7437a86e10db6 0x1c3428f834d0e72 0xc392800502e6 0x1c000872908ca)) (q (w 0x600486fd043e 0x11b429b81a7040d 0xafc2338805123a 0x2604001817f0e52) (w 0x1bcc03687150996 0x64003870d04d2 0x14000888d0dea 0x144a004c0510dd6)))) (q (q (q (w 0x143c1d581890b92 0x15ac4c188e30d32 0x18441aa824f096a 0x1c5420784cb1302) (w 0x5cc00786db0cc2 0x1ce4370864d0d46 0x1b4392851f0442 0x6438682690de6)) (q (w 0x24232888d0dea 0xc003800102fe 0xbaa004c701000a 0x1db40d985bd03de) (w 0x1ce43a386db08de 0x1ca415b82a50a3e 0x1c5400480271046 0x9a437a86f300da))) (w 0x412d8019111a 0x132c38681730e4a 0x18005000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h60 h61 h62 h64 h106 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u26 := (R (R (R Z4060 u60 60) u90 90) u124 124)
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1184 u8 8),(R u112 Z2042 112),Z3378⟩,⟨Z556,(R Z1451 u61 61),(R u112 Z2412 112),Z3670⟩,⟨Z745,Z1587,Z2729,(R (R Z4087 u60 60) u124 124)⟩,⟨Z1000,(R Z1847 u108 108),(R (R Z2881 u52 52) u64 64),Z1000⟩⟩,⟨⟨(R u70 Z279 70),(R u57 (R u26 Z1223 26) 57),(R u44 Z2175 44),Z3469⟩,⟨Z610,(R u26 Z1492 26),(R u112 Z2471 112),Z3776⟩,⟨Z814,Z1639,(R u50 Z2765 50),(R (R Z4159 u60 60) u124 124)⟩,⟨Z1041,Z1890,Z2910,Z1041⟩⟩,⟨⟨(R u65 Z399 65),Z1330,Z2283,Z3546⟩,⟨(R u6 Z651 6),Z1539,(R u50 Z2548 50),Z3828⟩,⟨Z903,(R u106 Z1721 106),Z2812,Z903⟩,⟨(R u70 Z1091 70),(R u70 Z1941 70),(R (R Z3236 u59 59) u64 64),(R u70 Z1091 70)⟩⟩,⟨⟨Z493,(R u26 Z1378 26),(R u112 Z2357 112),Z3589⟩,⟨(R u7 Z700 7),Z1564,(R (R Z2644 u113 113) u123 123),Z3876⟩,⟨Z942,Z1783,Z2837,Z942⟩,⟨(R u7 Z1130 7),(R u7 Z1978 7),Z3318,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,(R u112 Z2051 112),Z3385⟩,⟨(R Z576 u108 108),Z1468,(R u112 Z2416 112),Z3718⟩,⟨(R u112 Z772 112),(R Z1613 u64 64),(R (R Z2748 u113 113) u125 125),Z4097⟩,⟨Z1004,Z1852,Z2890,Z1004⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1231 57),Z2214,Z3500⟩,⟨Z618,(R u62 (R u26 Z1500 26) 62),(R u112 (R Z2484 u108 108) 112),Z3784⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1649 1),(R u62 (R u50 Z2771 50) 62),(R (R Z4166 u60 60) u124 124)⟩,⟨(R Z1051 u69 69),(R Z1901 u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z1051 u69 69)⟩⟩,⟨⟨(R u26 Z424 26),(R Z1346 u59 59),(R Z2301 u61 61),Z3563⟩,⟨(R u70 Z667 70),Z1544,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3835⟩,⟨Z916,Z1746,Z2817,Z916⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),Z3247,(R u70 Z1099 70)⟩⟩,⟨⟨Z506,(R u26 Z1387 26),(R u112 (R u106 Z2366 106) 112),Z3610⟩,⟨(R u7 Z706 7),Z1569,Z2680,Z3881⟩,⟨Z951,(R Z1794 u67 67),Z2841,Z951⟩,⟨(R u71 Z1146 71),(R u71 Z1994 71),Z3325,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨Z187,Z1200,(R u57 Z2078 57),Z3407⟩,⟨Z580,(R (R Z1479 u89 89) u125 125),Z2421,Z3737⟩,⟨(R u112 Z781 112),Z1628,Z2753,Z4107⟩,⟨(R Z1025 u5 5),(R Z1874 u5 5),Z2899,(R Z1025 u5 5)⟩⟩,⟨⟨Z368,(R (R u26 Z1291 26) u58 58),(R (R Z2221 u108 108) u123 123),Z3509⟩,⟨(R Z627 u69 69),(R (R Z1530 u90 90) u126 126),(R u57 (R u50 Z2490 50) 57),Z3801⟩,⟨(R u50 (R u26 Z860 26) 50),(R u65 Z1679 65),(R (R Z2801 u114 114) u126 126),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u6 Z1060 6),(R u6 Z1918 6),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u6 Z1060 6)⟩⟩,⟨⟨(R u106 Z451 106),(R (R Z1370 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3569⟩,⟨(R u70 Z674 70),Z1549,(R (R Z2616 u52 52) u59 59),Z3841⟩,⟨Z926,Z1760,Z2821,Z926⟩,⟨Z1105,(R u7 Z1962 7),(R Z3262 u123 123),Z1105⟩⟩,⟨⟨Z516,Z1407,Z2396,Z3619⟩,⟨(R u71 Z721 71),Z1573,(R (R Z2695 u114 114) u124 124),Z3886⟩,⟨(R Z977 u52 52),Z1800,Z2846,(R Z977 u52 52)⟩,⟨(R u71 Z1153 71),(R u71 Z2002 71),Z3333,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1210 u72 72),(R u122 (R u106 Z2160 106) 122),Z3425⟩,⟨Z599,(R u62 Z1485 62),Z2427,Z3756⟩,⟨(R u1 Z795 1),Z1635,(R u62 (R u50 Z2758 50) 62),Z4153⟩,⟨Z1034,Z1881,Z2906,Z1034⟩⟩,⟨⟨(R u1 Z377 1),(R (R u26 Z1295 26) u58 58),(R (R (R u44 (R Z2249 u42 42) 44) u48 48) u60 60),Z3521⟩,⟨(R u6 Z642 6),Z1535,(R u57 Z2499 57),Z3823⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u50 Z1699 50),Z2807,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u6 Z1074 6),(R u6 Z1925 6),Z3231,(R u6 Z1074 6)⟩⟩,⟨⟨Z478,(R (R Z1374 u89 89) u123 123),(R u62 Z2337 62),Z3575⟩,⟨Z682,Z1555,Z2627,Z3868⟩,⟨Z933,Z1775,Z2833,Z933⟩,⟨(R u7 Z1122 7),(R u7 Z1971 7),(R u112 Z3300 112),(R u7 Z1122 7)⟩⟩,⟨⟨Z527,(R (R Z1424 u90 90) u124 124),(R Z2404 u48 48),Z3644⟩,⟨(R u71 Z729 71),Z1579,Z2707,Z4072⟩,⟨Z992,Z1828,Z2855,Z992⟩,⟨Z1163,Z2017,Z3372,Z1163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1186 u8 8),Z2043,Z3380⟩,⟨Z564,(R Z1453 u61 61),(R u112 Z2413 112),Z3689⟩,⟨Z751,Z1608,Z2736,Z4089⟩,⟨Z1001,(R Z1849 u108 108),(R (R Z2885 u52 52) u64 64),Z1001⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 (R u26 Z1225 26) 57),Z2181,Z3470⟩,⟨Z612,(R u62 (R u26 Z1494 26) 62),(R u112 Z2476 112),Z3778⟩,⟨(R u65 Z821 65),Z1640,(R u50 Z2766 50),Z4161⟩,⟨Z1043,Z1892,Z2911,Z1043⟩⟩,⟨⟨(R u65 Z405 65),Z1343,Z2289,Z3547⟩,⟨(R u6 Z653 6),Z1540,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3829⟩,⟨Z905,(R u106 Z1724 106),Z2813,Z905⟩,⟨(R u70 Z1093 70),(R u70 Z1944 70),(R (R Z3237 u59 59) u61 61),(R u70 Z1093 70)⟩⟩,⟨⟨(R Z496 u3 3),Z1380,(R u112 Z2359 112),Z3591⟩,⟨(R u7 Z701 7),Z1565,(R Z2645 u123 123),Z3877⟩,⟨(R Z945 u67 67),Z1784,Z2838,(R Z945 u67 67)⟩,⟨(R u71 Z1139 71),(R u71 Z1988 71),Z3319,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1194,(R u112 Z2054 112),Z3386⟩,⟨(R Z577 u108 108),(R (R Z1476 u89 89) u125 125),(R u112 Z2418 112),Z3727⟩,⟨(R u112 Z775 112),Z1623,(R Z2750 u125 125),Z4098⟩,⟨Z1013,Z1860,Z2891,Z1013⟩⟩,⟨⟨(R u71 Z312 71),(R u26 Z1274 26),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3501⟩,⟨Z619,Z1509,(R u112 Z2485 112),Z3786⟩,⟨Z845,(R u1 Z1653 1),Z2782,Z845⟩,⟨(R Z1053 u69 69),Z1905,(R u62 Z3178 62),(R Z1053 u69 69)⟩⟩,⟨⟨(R u26 Z427 26),(R Z1348 u59 59),(R Z2302 u61 61),Z3564⟩,⟨(R u70 Z668 70),Z1545,Z2594,Z3837⟩,⟨(R Z919 u3 3),Z1749,Z2818,(R Z919 u3 3)⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),(R (R Z3258 u123 123) u125 125),(R u70 Z1100 70)⟩⟩,⟨⟨Z507,(R u26 Z1389 26),(R u112 (R u106 Z2368 106) 112),Z3613⟩,⟨(R u71 Z714 71),Z1570,Z2683,Z3882⟩,⟨Z952,(R Z1795 u67 67),Z2843,Z952⟩,⟨(R u71 Z1148 71),(R u71 Z1997 71),Z3327,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1202,(R u57 Z2080 57),Z3408⟩,⟨Z583,(R (R Z1480 u89 89) u125 125),Z2422,Z3739⟩,⟨(R u112 Z784 112),Z1632,(R u50 Z2754 50),(R (R Z4110 u60 60) u124 124)⟩,⟨(R Z1027 u5 5),(R Z1875 u5 5),Z2902,(R Z1027 u5 5)⟩⟩,⟨⟨(R u1 Z370 1),(R (R u26 Z1292 26) u58 58),(R (R Z2222 u105 105) u123 123),Z3512⟩,⟨(R Z628 u69 69),(R (R Z1532 u90 90) u126 126),(R u57 (R u50 Z2493 50) 57),Z3803⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R Z1687 u105 105) u113 113),(R (R Z2804 u114 114) u126 126),(R u50 (R u26 Z863 26) 50)⟩,⟨(R u6 Z1063 6),(R u6 Z1920 6),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u6 Z1063 6)⟩⟩,⟨⟨(R u106 Z460 106),(R (R Z1371 u89 89) u123 123),(R (R Z2327 u105 105) u125 125),Z3570⟩,⟨(R u70 Z676 70),Z1550,(R (R Z2618 u52 52) u59 59),Z3854⟩,⟨Z928,Z1763,Z2823,Z928⟩,⟨(R u7 Z1116 7),(R u7 Z1965 7),(R (R Z3263 u123 123) u125 125),(R u7 Z1116 7)⟩⟩,⟨⟨Z519,Z1409,Z2398,Z3620⟩,⟨(R u71 Z723 71),Z1575,(R (R Z2697 u114 114) u124 124),(R (R Z4029 u60 60) u124 124)⟩,⟨Z981,(R u44 Z1801 44),Z2847,Z981⟩,⟨(R u71 Z1155 71),(R u71 Z2003 71),Z3335,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1212 u72 72),(R u122 (R u106 Z2163 106) 122),Z3443⟩,⟨(R Z601 u5 5),(R u26 Z1487 26),Z2434,Z3757⟩,⟨(R u1 Z798 1),Z1636,(R u50 Z2760 50),Z4154⟩,⟨Z1035,Z1884,Z2907,Z1035⟩⟩,⟨⟨(R u1 Z386 1),Z1322,Z2276,Z3524⟩,⟨(R u6 Z644 6),Z1536,(R u57 Z2502 57),Z3825⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u50 Z1705 50),Z2808,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u6 Z1076 6),(R u70 Z1935 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z1076 6)⟩⟩,⟨⟨Z480,Z1375,(R u62 Z2339 62),Z3579⟩,⟨Z686,Z1561,Z2639,Z3873⟩,⟨Z935,Z1777,Z2834,Z935⟩,⟨(R u7 Z1124 7),(R u7 Z1973 7),(R u112 Z3310 112),(R u7 Z1124 7)⟩⟩,⟨⟨Z528,(R (R Z1427 u90 90) u124 124),(R u112 Z2409 112),Z3661⟩,⟨(R u71 Z730 71),Z1581,(R Z2721 u61 61),Z4073⟩,⟨Z995,Z1837,Z2857,Z995⟩,⟨Z1172,Z2023,Z3373,Z1172⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1187 u8 8),(R u112 Z2045 112),Z3382⟩,⟨Z567,Z1457,(R u112 Z2414 112),Z3696⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1609 u64 64),Z2742,Z4093⟩,⟨Z1002,(R Z1850 u108 108),Z2887,Z1002⟩⟩,⟨⟨(R u7 Z295 7),(R u57 (R u26 Z1226 26) 57),Z2183,Z3479⟩,⟨Z613,(R u62 Z1496 62),(R u112 (R Z2482 u108 108) 112),Z3780⟩,⟨(R u65 Z824 65),(R u1 Z1644 1),(R u62 Z2768 62),(R (R Z4162 u60 60) u124 124)⟩,⟨Z1045,Z1895,(R u57 Z2926 57),Z1045⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1344 u59 59),(R Z2297 u61 61),Z3550⟩,⟨(R u70 Z661 70),Z1541,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3830⟩,⟨Z907,(R u106 Z1730 106),Z2814,Z907⟩,⟨(R u70 Z1095 70),(R u70 Z1947 70),Z3245,(R u70 Z1095 70)⟩⟩,⟨⟨Z503,Z1381,(R u106 Z2360 106),Z3593⟩,⟨(R u7 Z703 7),Z1566,(R (R Z2646 u113 113) u123 123),Z3879⟩,⟨(R Z947 u67 67),Z1786,Z2839,(R Z947 u67 67)⟩,⟨(R u71 Z1142 71),(R u71 Z1991 71),Z3320,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1196,(R Z2060 u72 72),Z3388⟩,⟨(R Z578 u108 108),(R (R Z1477 u89 89) u125 125),Z2419,Z3732⟩,⟨Z777,Z1626,(R (R Z2751 u113 113) u125 125),(R (R Z4099 u60 60) u124 124)⟩,⟨Z1019,Z1866,Z2893,Z1019⟩⟩,⟨⟨(R u71 Z313 71),(R u26 Z1280 26),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3505⟩,⟨Z622,Z1510,(R u112 (R Z2486 u108 108) 112),Z3787⟩,⟨(R u50 (R u26 Z854 26) 50),(R u65 Z1670 65),Z2783,(R u50 (R u26 Z854 26) 50)⟩,⟨(R Z1056 u69 69),(R u6 Z1912 6),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z1056 u69 69)⟩⟩,⟨⟨(R u26 Z433 26),Z1353,Z2317,Z3566⟩,⟨(R u70 Z670 70),Z1546,Z2607,Z3839⟩,⟨(R Z921 u3 3),Z1752,Z2819,(R Z921 u3 3)⟩,⟨(R u70 Z1102 70),Z1952,(R (R Z3259 u123 123) u125 125),(R u70 Z1102 70)⟩⟩,⟨⟨Z510,(R Z1400 u60 60),Z2382,Z3615⟩,⟨(R u71 Z717 71),Z1571,Z2692,Z3883⟩,⟨(R Z973 u52 52),(R Z1798 u67 67),Z2844,(R Z973 u52 52)⟩,⟨(R u71 Z1150 71),(R u71 Z1999 71),Z3328,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1204,(R u57 Z2081 57),Z3415⟩,⟨Z590,Z1481,Z2424,Z3742⟩,⟨(R Z786 u72 72),Z1633,(R u62 Z2755 62),(R (R Z4129 u60 60) u124 124)⟩,⟨(R Z1028 u5 5),Z1879,Z2903,(R Z1028 u5 5)⟩⟩,⟨⟨(R u1 Z373 1),(R (R u26 Z1293 26) u58 58),(R u44 Z2232 44),Z3517⟩,⟨Z633,(R (R Z1533 u90 90) u126 126),(R u57 (R u50 Z2496 50) 57),Z3805⟩,⟨Z872,Z1693,(R (R Z2805 u114 114) u126 126),Z872⟩,⟨(R u6 Z1069 6),(R u6 Z1923 6),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u6 Z1069 6)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R (R Z1372 u89 89) u123 123),(R (R Z2328 u105 105) u125 125),Z3572⟩,⟨(R u70 Z677 70),Z1552,(R (R Z2619 u52 52) u59 59),Z3861⟩,⟨Z929,(R Z1768 u3 3),Z2824,Z929⟩,⟨(R u7 Z1118 7),(R u7 Z1967 7),(R u112 Z3298 112),(R u7 Z1118 7)⟩⟩,⟨⟨(R Z522 u67 67),Z1418,Z2399,Z3633⟩,⟨(R u71 Z726 71),Z1576,(R (R Z2699 u114 114) u124 124),(R (R Z4045 u60 60) u124 124)⟩,⟨Z984,(R u44 Z1804 44),Z2849,Z984⟩,⟨(R u71 Z1156 71),(R u71 Z2004 71),Z3339,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1213 u72 72),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3445⟩,⟨(R Z602 u5 5),(R u62 (R u26 Z1488 26) 62),(R u112 Z2464 112),Z3763⟩,⟨(R u1 Z804 1),Z1637,(R u62 Z2762 62),(R (R Z4155 u60 60) u124 124)⟩,⟨Z1037,Z1886,Z2908,Z1037⟩⟩,⟨⟨Z391,Z1327,Z2277,Z3525⟩,⟨(R u6 Z648 6),Z1537,(R u57 Z2505 57),Z3826⟩,⟨Z898,(R (R Z1715 u2 2) u42 42),Z2809,Z898⟩,⟨(R u70 Z1086 70),(R u70 Z1938 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z1086 70)⟩⟩,⟨⟨Z484,(R u26 Z1376 26),(R (R Z2351 u42 42) u48 48),Z3581⟩,⟨(R u7 Z694 7),Z1562,(R (R Z2641 u113 113) u123 123),Z3874⟩,⟨Z937,Z1778,Z2835,Z937⟩,⟨(R u7 Z1127 7),(R u7 Z1976 7),(R (R Z3312 u124 124) u126 126),(R u7 Z1127 7)⟩⟩,⟨⟨(R u44 Z543 44),Z1428,(R u112 Z2410 112),Z3663⟩,⟨(R u71 Z732 71),Z1584,(R Z2722 u61 61),(R (R Z4074 u60 60) u124 124)⟩,⟨Z998,Z1841,Z2859,Z998⟩,⟨Z1178,(R (R Z2033 u8 8) u48 48),Z3375,Z1178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1189 u8 8),(R u112 Z2048 112),Z3384⟩,⟨(R Z575 u108 108),Z1462,(R u112 Z2415 112),Z3716⟩,⟨Z771,(R Z1610 u64 64),(R (R Z2747 u113 113) u125 125),Z4096⟩,⟨Z1003,(R Z1851 u108 108),Z2888,Z1003⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z1229 57),(R Z2196 u59 59),Z3486⟩,⟨Z616,(R u62 (R u26 Z1499 26) 62),(R u112 (R Z2483 u108 108) 112),Z3783⟩,⟨(R u65 Z830 65),(R u1 Z1647 1),(R u62 (R u50 Z2770 50) 62),Z4164⟩,⟨Z1048,(R Z1900 u69 69),(R u57 Z2927 57),Z1048⟩⟩,⟨⟨Z421,(R Z1345 u59 59),(R Z2299 u61 61),Z3551⟩,⟨(R u70 Z664 70),Z1543,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3833⟩,⟨Z913,(R (R Z1742 u66 66) u114 114),Z2815,Z913⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z3246,(R u70 Z1097 70)⟩⟩,⟨⟨Z504,(R u26 Z1386 26),(R u106 Z2362 106),Z3596⟩,⟨(R u7 Z704 7),Z1567,Z2679,Z3880⟩,⟨(R Z950 u67 67),Z1789,Z2840,(R Z950 u67 67)⟩,⟨(R u71 Z1144 71),(R u71 Z1993 71),Z3321,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨Z161,Z1198,(R u57 Z2076 57),Z3390⟩,⟨(R Z579 u108 108),(R Z1478 u125 125),Z2420,Z3733⟩,⟨(R u112 Z778 112),Z1627,(R (R Z2752 u113 113) u125 125),Z4101⟩,⟨Z1022,Z1869,Z2896,Z1022⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u26 Z1281 26),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3508⟩,⟨Z625,(R (R Z1529 u90 90) u126 126),(R u112 (R Z2487 u108 108) 112),Z3789⟩,⟨(R u50 Z858 50),(R u65 Z1673 65),(R (R Z2800 u114 114) u126 126),(R u50 Z858 50)⟩,⟨Z1057,(R u6 Z1914 6),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z1057⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1365,(R (R Z2323 u105 105) u125 125),Z3568⟩,⟨(R u70 Z673 70),Z1547,(R (R Z2615 u52 52) u59 59),Z3840⟩,⟨Z925,Z1754,Z2820,Z925⟩,⟨(R u70 Z1103 70),Z1958,(R (R Z3260 u123 123) u125 125),(R u70 Z1103 70)⟩⟩,⟨⟨Z513,Z1406,Z2394,Z3616⟩,⟨(R u71 Z720 71),Z1572,(R (R Z2694 u114 114) u124 124),Z3884⟩,⟨(R Z975 u52 52),Z1799,Z2845,(R Z975 u52 52)⟩,⟨(R u71 Z1152 71),(R u71 Z2000 71),Z3331,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1207,(R u57 Z2083 57),Z3417⟩,⟨Z596,(R u26 Z1482 26),Z2425,Z3746⟩,⟨Z792,Z1634,Z2756,(R (R Z4137 u60 60) u124 124)⟩,⟨Z1032,Z1880,Z2904,Z1032⟩⟩,⟨⟨(R u1 Z376 1),(R (R u26 Z1294 26) u58 58),(R (R (R u44 (R Z2246 u42 42) 44) u48 48) u60 60),Z3519⟩,⟨(R u6 Z638 6),Z1534,(R u57 (R u50 Z2497 50) 57),Z3806⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u50 Z1696 50),Z2806,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u6 Z1073 6),(R u6 Z1924 6),Z3211,(R u6 Z1073 6)⟩⟩,⟨⟨Z474,(R Z1373 u123 123),Z2329,Z3574⟩,⟨(R u70 Z679 70),Z1553,Z2626,Z3866⟩,⟨Z931,Z1774,Z2829,Z931⟩,⟨(R u7 Z1120 7),(R u7 Z1968 7),Z3299,(R u7 Z1120 7)⟩⟩,⟨⟨(R Z526 u67 67),(R (R Z1423 u90 90) u124 124),Z2401,Z3641⟩,⟨(R u71 Z727 71),Z1578,Z2700,Z4063⟩,⟨Z990,(R u44 Z1810 44),Z2850,Z990⟩,⟨Z1158,Z2011,Z3341,Z1158⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 (R u26 Z1220 26) 57),Z2170,Z3446⟩,⟨Z609,(R u62 Z1490 62),(R u112 Z2470 112),Z3775⟩,⟨(R u1 Z806 1),Z1638,(R u62 (R u50 Z2764 50) 62),Z4158⟩,⟨Z1039,Z1889,Z2909,Z1039⟩⟩,⟨⟨(R u65 Z396 65),Z1328,Z2280,Z3545⟩,⟨(R u6 Z650 6),Z1538,(R u57 Z2506 57),Z3827⟩,⟨Z900,Z1720,Z2811,Z900⟩,⟨(R u70 Z1089 70),(R u70 Z1940 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z1089 70)⟩⟩,⟨⟨Z490,(R u26 Z1377 26),(R u112 (R u106 Z2356 106) 112),Z3585⟩,⟨(R u7 Z695 7),Z1563,(R (R Z2642 u113 113) u123 123),Z3875⟩,⟨Z939,Z1780,Z2836,Z939⟩,⟨(R u7 Z1129 7),(R u7 Z1977 7),Z3317,(R u7 Z1129 7)⟩⟩,⟨⟨Z554,(R Z1450 u61 61),(R u112 Z2411 112),Z3668⟩,⟨Z739,Z1586,(R Z2725 u61 61),Z4085⟩,⟨Z999,(R Z1846 u108 108),(R (R Z2880 u52 52) u64 64),Z999⟩,⟨Z1181,Z2038,Z3376,Z1181⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
