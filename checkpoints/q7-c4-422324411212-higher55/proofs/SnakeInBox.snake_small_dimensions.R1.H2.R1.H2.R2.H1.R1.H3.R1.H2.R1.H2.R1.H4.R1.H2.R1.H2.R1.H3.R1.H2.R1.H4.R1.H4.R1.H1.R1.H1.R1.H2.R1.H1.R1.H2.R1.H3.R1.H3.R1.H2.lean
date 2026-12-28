import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2473926 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 129204361715875) (lf 131956831289446) (lf 129204361715875) (lf 129204361715875)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 1695879) (lf 1089543) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 1531274456545771588) (lf 132507192058063)) (node (node (lf 13745439023113) (lf 16912449543) (lf 13745439023113) (lf 13745439023113)) (lf 12685107381) (lf 1810525) (lf 17249050873)) (node (node (lf 8264866511433774596240) (lf 119858847760436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7822338331541218279556) (lf 53332690051153) (lf 3522857))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 6375989319) (lf 13355938164705535475786)) (node (node (lf 3422724115) (lf 14228168788) (lf 3422724115) (lf 3422724115)) (lf 1396149973036711958) (lf 52232641372183) (lf 141303419363561)) (node (node (lf 837756402579759250) (lf 14362001425) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228309039) (lf 68725718556701) (lf 3416479)) (node (node (lf 3020234789) (lf 16644489270) (lf 3020234789) (lf 3020234789)) (lf 127007083520195) (lf 123709890961617) (lf 3359031))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 53331750395977) (lf 7584194605)) (node (node (lf 46731190542357) (lf 16912523388) (lf 46731190542357) (lf 46731190542357)) (lf 16711606425) (lf 119311441764505) (lf 679987)) (node (node (lf 14832378013) (lf 92369177608216) (lf 14832378013) (lf 14832378013)) (lf 1548465) (lf 139103053717661) (lf 3244303)) (node (node (lf 88858040197222780681601030) (lf 126457259802696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1477224663142154248) (lf 6913024035) (lf 3309885))) (node (node (node (lf 1679493) (lf 3424627) (lf 1679493) (lf 1679493)) (lf 11879702697) (lf 8855446076609772716176) (lf 7584211051)) (node (node (lf 47832447000599) (lf 14227767303) (lf 47832447000599) (lf 47832447000599)) (lf 11584834534455804051498) (lf 9150562459341049888920) (lf 208915598770268)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 13624713411) (lf 6376087639) (lf 3162395)) (node (node (lf 1333091880732508168) (lf 128657222615126) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 58829979607107) (lf 1612349146650951718) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3539287) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 16644915306) (lf 1417261) (lf 1417261)) (lf 15906513101) (lf 1117024664621465768)) (node (node (lf 927837191354318982) (lf 10201636888) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674136125476) (lf 1531274456545656852) (lf 1080995317913796814)) (node (node (lf 1261021641035644936) (lf 11274616849) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685058221) (lf 53332555816989) (lf 141303956250849)) (node (node (lf 6644080675) (lf 131953475846196) (lf 6644080675) (lf 6644080675)) (lf 954875284611965060) (lf 1585320401457348640) (lf 3260715))) (node (node (node (lf 565253) (lf 3391845) (lf 565253) (lf 565253)) (lf 1433647) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 5570256915) (lf 14630821978) (lf 5570256915) (lf 5570256915)) (lf 12282290327) (lf 1540282755446259734) (lf 141303419347153)) (node (node (lf 4093878299) (lf 15033171985) (lf 4093878299) (lf 4093878299)) (lf 12819325103) (lf 123709890977997) (lf 3547567)) (node (node (lf 774711505958748292) (lf 117660227125306) (lf 774711505958748292) (lf 774711505958748292)) (lf 118211393151171) (lf 9445746397716005191888) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 101553310987325458780586000) (lf 8389500973)) (node (node (lf 83418980732527781374738436) (lf 10200743943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711590057) (lf 136903762043081) (lf 17249018073)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (lf 17248526497) (lf 9298167940976408625308) (lf 3391763)) (node (node (lf 127005338443943) (lf 138551887888456) (lf 127005338443943) (lf 127005338443943)) (lf 128107668906181) (lf 6644342821) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (lf 16174686381) (lf 5704933395) (lf 7584210991)) (node (node (lf 84023517438318590189256710) (lf 14630469639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11584834533905444192282) (lf 51133398278171) (lf 17249050845)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 4899512387) (lf 6376054815) (lf 3178785)) (node (node (lf 8560081976655523119240) (lf 123159932829786) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1053955576194228418) (lf 130857454854342) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 7315234859) (lf 16913465468) (lf 7315234859) (lf 7315234859)) (lf 1695823) (lf 1925227)) (node (node (lf 401425) (lf 12080685108) (lf 401425) (lf 401425)) (lf 1387141674136010772) (lf 990910679573102740) (lf 1974385)) (node (node (lf 1269787) (lf 12214255633) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 68725718605901) (lf 1157563659344281824)) (node (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (lf 47834058006599) (lf 123710025212113) (lf 3244337))) (node (node (node (lf 1613957) (lf 3539301) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 14966972615) (lf 62129722712141)) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (lf 12282405033) (lf 122060287959238) (lf 9445818464107210014928)) (node (node (lf 6241394717) (lf 15704342545) (lf 6241394717) (lf 6241394717)) (lf 860289795624386718) (lf 139103053766869) (lf 3178765)) (node (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 9445746397715736690848) (lf 3440955))) (node (node (node (lf 630801) (lf 3375473) (lf 630801) (lf 630801)) (lf 1450033) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 117110136316053) (lf 12080021511) (lf 117110136316053) (lf 117110136316053)) (lf 2039961) (lf 136904298930389) (lf 2072795)) (node (node (lf 4228112411) (lf 123155503644696) (lf 4228112411) (lf 4228112411)) (lf 1597507) (lf 6510338139) (lf 3211543)) (node (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (lf 8560226109437932765320) (lf 195719646969892) (lf 3227975))) (node (node (node (lf 253959) (lf 3375485) (lf 253959) (lf 253959)) (lf 3959857203) (lf 6107586627) (lf 7449960527)) (node (node (lf 118209782161559) (lf 15435874311) (lf 118209782161559) (lf 118209782161559)) (lf 33539064504349) (lf 12765570287955625000986) (lf 7449862207)) (node (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (lf 46734412161093) (lf 123710025162959) (lf 3391779)) (node (node (lf 58827831894059) (lf 16644784218) (lf 58827831894059) (lf 58827831894059)) (lf 6241755211) (lf 130857387475110) (lf 3342675)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 7449747535) (lf 59930565173291)) (node (node (lf 1450129) (lf 12483338298) (lf 1450129) (lf 1450129)) (lf 34638307680295) (lf 990910679573102740) (lf 13577312605488510795824)) (node (node (lf 10404224882845128286226) (lf 13422362641) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576148511) (lf 53332555767837) (lf 3219847)) (node (node (lf 29139809902627) (lf 123157516910646) (lf 29139809902627) (lf 29139809902627)) (lf 56630687948871) (lf 123710025179297) (lf 3424565))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 7449468967) (lf 1712209) (lf 68726792478797)) (node (node (lf 46730922074131) (lf 16107217008) (lf 46730922074131) (lf 46730922074131)) (lf 1499289) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 10805813403) (lf 2031633) (lf 10805813403) (lf 10805813403)) (lf 1564833) (lf 123709890928797) (lf 3293453)) (node (node (lf 56628003282983) (lf 116561655005256) (lf 56628003282983) (lf 56628003282983)) (lf 40136939708425) (lf 811075) (lf 3178813))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (lf 11216124826914795126800) (lf 132506252353737) (lf 1080994218401956012)) (node (node (lf 1237015) (lf 12482723847) (lf 1237015) (lf 1237015)) (lf 34638710399003) (lf 136904298930377) (lf 1794235)) (node (node (lf 6375858207) (lf 16644243480) (lf 6375858207) (lf 6375858207)) (lf 6644342851) (lf 53332690001951) (lf 3424537)) (node (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (lf 50032947060803) (lf 61029808365607) (lf 3424585))) (node (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 51132995625029) (lf 110620845065368920025317422)) (node (node (lf 118209782210711) (lf 16107044871) (lf 118209782210711) (lf 118209782210711)) (lf 68723570810925) (lf 14967087323) (lf 7382745150)) (node (node (lf 10625756950164884652048) (lf 102266661453876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 97926090784102505085681668) (lf 1008928926708908190) (lf 3408169)) (node (node (lf 10994736881380318609451) (lf 131956428636256) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7315529805) (lf 136904835915977) (lf 3473749))))) (node (node (node (node (node (lf 286727) (lf 3424599) (lf 286727) (lf 286727)) (node (lf 837765199746654370) (lf 16644882534) (lf 837765199746654370) (lf 837765199746654370)) (lf 13758980293) (lf 132506789159081)) (node (node (lf 1433759) (lf 139269) (lf 1433759) (lf 1433759)) (lf 33538661834789) (lf 1531274456545771540) (lf 132507192058031)) (node (node (lf 18143619768329) (lf 16912539772) (lf 18143619768329) (lf 18143619768329)) (lf 12685107373) (lf 53332555817045) (lf 141304224686305)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 918844288368394372) (lf 53332690051105) (lf 3162411))) (node (node (node (lf 73733) (lf 3490145) (lf 73733) (lf 73733)) (lf 15906218149) (lf 7449731143) (lf 13355938164705535475754)) (node (node (lf 5570207763) (lf 14362001413) (lf 5570207763) (lf 5570207763)) (lf 1396146124410372118) (lf 1540282755446358086) (lf 132507192074449)) (node (node (lf 981871590655615122) (lf 14362484822) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228309023) (lf 105180088500219139439820828) (lf 3449251)) (node (node (lf 3557105701) (lf 138550679928886) (lf 3557105701) (lf 3557105701)) (lf 118211393167559) (lf 141302345474265) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3441003) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 139271) (lf 46732801155093) (lf 46732801155093)) (lf 1482921) (lf 123709622509769) (lf 203416228479026)) (node (node (lf 12684861589) (lf 98966247473176) (lf 12684861589) (lf 12684861589)) (lf 1548449) (lf 8265136760400524181660) (lf 3260687)) (node (node (lf 88859811084653856798556166) (lf 128656283091016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1477224663142137864) (lf 7181459523) (lf 3162431))) (node (node (node (lf 1417373) (lf 3473779) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 5839167571) (lf 7584211047)) (node (node (lf 47832446984211) (lf 14228185172) (lf 47832446984211) (lf 47832446984211)) (lf 11584834534455804051482) (lf 9150593986187843141784) (lf 208915598770236)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (lf 13624729795) (lf 6376087631) (lf 3195163)) (node (node (lf 1333091880732491784) (lf 131955757547606) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 12175256455500821782594) (lf 131407277777095) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 14832738501) (lf 1080992019110232232)) (node (node (lf 1187857) (lf 11274616837) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 121510599237829) (lf 1080995317913796782)) (node (node (lf 1261025489527685128) (lf 11275477032) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685058205) (lf 51133398294605) (lf 17249018097)) (node (node (lf 2886000675) (lf 16644472884) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 1585320401457250336) (lf 3309867))) (node (node (node (lf 1122437) (lf 3424613) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 14966989007) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 15033171973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 122610110881991) (lf 132507057660081)) (node (node (lf 6241361947) (lf 15033573472) (lf 6241361947) (lf 6241361947)) (lf 12819325087) (lf 139103322218715) (lf 3383707)) (node (node (lf 810740302977712260) (lf 119859250413626) (lf 810740302977712260) (lf 810740302977712260)) (lf 127008023044291) (lf 8302034753247350751392) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 101553901283135817486237712) (lf 139104396091627)) (node (node (lf 83418980840616371454885892) (lf 10201653272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16711590041) (lf 119311441666201) (lf 16712016089)) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (lf 1450145) (lf 1826911) (lf 3522835)) (node (node (lf 127005875314855) (lf 117661971955796) (lf 127005875314855) (lf 127005875314855)) (lf 128107668971721) (lf 7315431461) (lf 3195205))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 16174686377) (lf 6107619411) (lf 7449960551)) (node (node (lf 84023517546408279781031942) (lf 14630838362) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855787295844155546) (lf 52232909905995) (lf 16980484317)) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (lf 46734412128323) (lf 123710025195735) (lf 3211553)) (node (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 130857454854310) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 5436465227) (lf 61030211084387)) (node (node (lf 663569) (lf 12214255621) (lf 663569) (lf 663569)) (lf 12148056213) (lf 120960776315028) (lf 62129856716849)) (node (node (lf 50031738724379) (lf 12215001142) (lf 50031738724379) (lf 50031738724379)) (lf 9298010295745849426076) (lf 68725718605853) (lf 3162371)) (node (node (lf 11476983971) (lf 116560447045686) (lf 11476983971) (lf 11476983971)) (lf 56630151028807) (lf 141302345490653) (lf 3309873))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 4228243499) (lf 16040714439) (lf 8389501035)) (node (node (lf 84672462880915) (lf 15704342533) (lf 84672462880915) (lf 84672462880915)) (lf 12282405017) (lf 122060287959190) (lf 9445818464107210014896)) (node (node (lf 4093878293) (lf 15704662122) (lf 4093878293) (lf 4093878293)) (lf 1564861) (lf 121510733455517) (lf 3195149)) (node (node (lf 30239321546787) (lf 131953878499386) (lf 30239321546787) (lf 30239321546787)) (lf 8486466157489704943750) (lf 9445746396616225063072) (lf 3473723))) (node (node (node (lf 368669) (lf 3408241) (lf 368669) (lf 368669)) (lf 62125695688745) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 117110136348821) (lf 12080701492) (lf 117110136348821) (lf 117110136348821)) (lf 16711491737) (lf 123709622493337) (lf 2072763)) (node (node (lf 6375596059) (lf 126454038577176) (lf 6375596059) (lf 6375596059)) (lf 4765294659) (lf 53332690034719) (lf 3277079)) (node (node (lf 6715398561535624495238) (lf 128657088397396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560262138234951729288) (lf 1603340847549022244) (lf 3342663))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 3557187619) (lf 6107586579) (lf 7449960495)) (node (node (lf 100615985488019) (lf 15436144742) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860085) (lf 12765570287955624935450) (lf 901214)) (node (node (lf 53328528793625) (lf 16644374568) (lf 53328528793625) (lf 53328528793625)) (lf 5167980613) (lf 123710025162911) (lf 3457315)) (node (node (lf 58827831861283) (lf 138553095848026) (lf 58827831861283) (lf 58827831861283)) (lf 7315497035) (lf 136905372803303) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 5302214727) (lf 59930564976683)) (node (node (lf 1712273) (lf 13422362629) (lf 1712273) (lf 1712273)) (lf 34638307680279) (lf 1761367) (lf 1657386792661942320)) (node (node (lf 10404368998033204142098) (lf 13422960712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341815) (lf 68725987057741) (lf 3227907)) (node (node (lf 2751766563) (lf 126456051843126) (lf 2751766563) (lf 2751766563)) (lf 98530627489893313900199942) (lf 141302345490641) (lf 3473717))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 53331750412361) (lf 68726792478765)) (node (node (lf 46731190509587) (lf 2031621) (lf 46731190509587) (lf 46731190509587)) (lf 2039991) (lf 123709622509781) (lf 9445818463007429755056)) (node (node (lf 10537361557) (lf 2031761) (lf 10537361557) (lf 10537361557)) (lf 2105535) (lf 139103322218701) (lf 3326221)) (node (node (lf 56628540153895) (lf 117661166649416) (lf 56628540153895) (lf 56628540153895)) (lf 1477224663142154308) (lf 811043) (lf 3195197))) (node (node (node (lf 1417361) (lf 3506545) (lf 1417361) (lf 1417361)) (lf 11216124826914660876304) (lf 8265082710607389065360) (lf 1135037413930401964)) (node (node (lf 30238247673875) (lf 12483354682) (lf 30238247673875) (lf 30238247673875)) (lf 34638576115755) (lf 123709622395033) (lf 138554170359994)) (node (node (lf 10805829787) (lf 138548666662936) (lf 10805829787) (lf 10805829787)) (lf 5033746499) (lf 6510338127) (lf 3473689)) (node (node (lf 1333091880732508196) (lf 119861129461846) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 58829040083011) (lf 1612349146651181126) (lf 3457353))) (node (node (node (lf 1695889) (lf 3506557) (lf 1695889) (lf 1695889)) (lf 3691405331) (lf 51132995624981) (lf 132507192090855)) (node (node (lf 6715326495144419672198) (lf 16107233392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570810909) (lf 14967070923) (lf 7382745150)) (node (node (lf 15100813471) (lf 109963242962996) (lf 15100813471) (lf 15100813471)) (lf 117111478853827) (lf 1008928926440472734) (lf 3424553)) (node (node (lf 129204361732267) (lf 16644833376) (lf 129204361732267) (lf 129204361732267)) (lf 6241755205) (lf 136904835915945) (lf 3490133))))) (node (node (node (node (node (lf 548871) (lf 3473751) (lf 548871) (lf 548871)) (node (lf 1053944578930204834) (lf 138553901154406) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14027432133) (lf 136904835670185)) (node (node (lf 1695903) (lf 1089553) (lf 1695903) (lf 1695903)) (lf 33538661834773) (lf 1531270608053633044) (lf 131407411994831)) (node (node (lf 10330320810210796666888) (lf 10200743953) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107357) (lf 53332555817037) (lf 17249050865)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 954873085387358340) (lf 53332555735073) (lf 3195179))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (lf 15906349229) (lf 7449862223) (lf 13355929156955920744490)) (node (node (lf 1812127763) (lf 14362386518) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 1540282755446358038) (lf 141303419347177)) (node (node (lf 2214830107) (lf 14630469649) (lf 2214830107) (lf 2214830107)) (lf 11732412989545260630046) (lf 105181121531399715726917660) (lf 3482023)) (node (node (lf 3557138469) (lf 109963645616186) (lf 3557138469) (lf 3557138469)) (lf 127007486189767) (lf 123709890961569) (lf 3424567))) (node (node (node (lf 79791760533807327459983364) (lf 3457387) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 46732801187861) (lf 1187847) (lf 46732801187861) (lf 46732801187861)) (lf 1482905) (lf 136904298930391) (lf 141303956185305)) (node (node (lf 14832345237) (lf 100065759117336) (lf 14832345237) (lf 14832345237)) (lf 2105533) (lf 9298167940976811278492) (lf 3293455)) (node (node (lf 127004935774371) (lf 131954818023496) (lf 127004935774371) (lf 127004935774371)) (lf 128106595147973) (lf 7315677253) (lf 3277119))) (node (node (node (lf 1679517) (lf 3506547) (lf 1679517) (lf 1679517)) (lf 16174686383) (lf 6107603027) (lf 62129856897071)) (node (node (lf 47832447049751) (lf 14362001415) (lf 47832447049751) (lf 47832447049751)) (lf 11584834534455803985946) (lf 1794139) (lf 208915598639164)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 6376087583) (lf 3244315)) (node (node (lf 15637749927) (lf 16644751446) (lf 15637749927) (lf 15637749927)) (lf 12175328513094859710530) (lf 131407277777063) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 16644964464) (lf 3020251173) (lf 3020251173)) (lf 15906480325) (lf 1117020816129196200)) (node (node (lf 139273) (lf 11275378728) (lf 139273) (lf 139273)) (lf 1387137825643986964) (lf 121510330671253) (lf 1080995317913600174)) (node (node (lf 1261025489527668744) (lf 12080021521) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16980091061) (lf 68725718605909) (lf 17249018081)) (node (node (lf 6644129827) (lf 138550545711156) (lf 6644129827) (lf 6644129827)) (lf 47833655337027) (lf 1585320401323032608) (lf 3178801))) (node (node (node (lf 1220741) (lf 3457381) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 16040730831) (lf 7584194667)) (node (node (lf 10134659219) (lf 15033475168) (lf 10134659219) (lf 10134659219)) (lf 104465886920854) (lf 122610110881943) (lf 141303419314385)) (node (node (lf 2214830101) (lf 15435874321) (lf 2214830101) (lf 2214830101)) (lf 12819292335) (lf 123709890977949) (lf 3211529)) (node (node (lf 810742502000967812) (lf 123157785346106) (lf 810742502000967812) (lf 810742502000967812)) (lf 127008023109831) (lf 9445746397716005191840) (lf 3359035))) (node (node (node (lf 237585) (lf 3309935) (lf 237585) (lf 237585)) (lf 16040583343) (lf 101553901350691461298487312) (lf 132507057873101)) (node (node (lf 117110136283283) (lf 11274616839) (lf 117110136283283) (lf 117110136283283)) (lf 1384601) (lf 136903762043033) (lf 140754200363224)) (node (node (lf 6375612447) (lf 117657945423896) (lf 6375612447) (lf 6375612447)) (lf 2105505) (lf 53332690034775) (lf 3227925)) (node (node (lf 127005338427555) (lf 119860995244116) (lf 127005338427555) (lf 127005338427555)) (lf 8560262142083443769540) (lf 195720318304324) (lf 3162439))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 8855234388183685070992) (lf 5839151171) (lf 61030076833871)) (node (node (lf 118207768879251) (lf 15033171975) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 50033349713947) (lf 16980353213)) (node (node (lf 14966841503) (lf 126455112319016) (lf 14966841503) (lf 14966841503)) (lf 5167947843) (lf 123710025195727) (lf 3244321)) (node (node (lf 32438613270563) (lf 128657491050586) (lf 32438613270563) (lf 32438613270563)) (lf 5436448843) (lf 1071984270166769830) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 5436465223) (lf 61030211084363)) (node (node (lf 1187977) (lf 12214902838) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 118761551593620) (lf 1657386792662171728)) (node (node (lf 50031738740763) (lf 12482723857) (lf 50031738740763) (lf 50031738740763)) (lf 1564735) (lf 53332555767885) (lf 3187075)) (node (node (lf 93469629776035) (lf 117659958689846) (lf 93469629776035) (lf 93469629776035)) (lf 56630687899719) (lf 123710025212065) (lf 3375413))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 7449468971) (lf 16040845519) (lf 7315742797)) (node (node (lf 1220629) (lf 15704563818) (lf 1220629) (lf 1220629)) (lf 16711606453) (lf 118761685827734) (lf 8892402629997261095088)) (node (node (lf 6241361941) (lf 16107044881) (lf 6241361941) (lf 6241361941)) (lf 12819341473) (lf 123709890928845) (lf 3244301)) (node (node (lf 56627600613411) (lf 16644522042) (lf 56627600613411) (lf 56627600613411)) (lf 1646665) (lf 843875) (lf 3506491))) (node (node (node (lf 630813) (lf 3441009) (lf 630813) (lf 630813)) (lf 62125695672361) (lf 123709085556937) (lf 1135039063399416012)) (node (node (lf 6641530511650192507012) (lf 12214255623) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1531963) (lf 136903762026697) (lf 1925339)) (node (node (lf 4228112407) (lf 128653061865496) (lf 4228112407) (lf 4228112407)) (lf 5033730115) (lf 53332690001999) (lf 3375385)) (node (node (lf 8486322024707295297670) (lf 131955623329876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560262142083443769480) (lf 195720318058532) (lf 3375433))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 102157552558725185994768402) (lf 7449927759)) (node (node (lf 118208171532435) (lf 15704342535) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860077) (lf 12765561280206010400794) (lf 901182)) (node (node (lf 53328528777241) (lf 138549740404776) (lf 53328528777241) (lf 53328528777241)) (lf 5704851525) (lf 122610245099727) (lf 3227943)) (node (node (lf 10994520702001000833058) (lf 126458870415456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436448837) (lf 132506789404873) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 6375989323) (lf 61030076801099)) (node (node (lf 1204243) (lf 13422862408) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 52232641470535) (lf 1657386792527724592)) (node (node (lf 87421711769747) (lf 14227767313) (lf 87421711769747) (lf 87421711769747)) (lf 4228341807) (lf 68725987057693) (lf 3326211)) (node (node (lf 3557072931) (lf 128655075131446) (lf 3557072931) (lf 3557072931)) (lf 98531217785703672605851654) (lf 123710025113761) (lf 3506485))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 62127843434569) (lf 8389533805)) (node (node (lf 46732801122323) (lf 2031749) (lf 46732801122323) (lf 46732801122323)) (lf 12282306713) (lf 119311441764553) (lf 811091)) (node (node (lf 12684861595) (lf 16912449553) (lf 12684861595) (lf 12684861595)) (lf 12819243169) (lf 139103322218653) (lf 3162383)) (node (node (lf 56628540137507) (lf 119860189937736) (lf 56628540137507) (lf 56628540137507)) (lf 12101424440460528091144) (lf 7181492323) (lf 3244349))) (node (node (node (lf 1679505) (lf 3359091) (lf 1679505) (lf 1679505)) (lf 11879702701) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 30238650343447) (lf 13422362631) (lf 30238650343447) (lf 30238650343447)) (lf 34638576115739) (lf 136904298930329) (lf 2072701)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 6644392003) (lf 6510338079) (lf 3490073)) (node (node (lf 10920688686960707141640) (lf 123159664394326) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 58829979623499) (lf 1612349146651181094) (lf 3490121))) (node (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 46734814781461) (lf 132507192090831)) (node (node (lf 7895918115861830975622) (lf 2031623) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11658617006051033448476) (lf 14967070875) (lf 141304224751857)) (node (node (lf 15100813469) (lf 116560312827956) (lf 15100813469) (lf 15100813469)) (lf 117111747289283) (lf 1004422578034032798) (lf 3457321)) (node (node (lf 129204227498147) (lf 138553498501216) (lf 129204227498147) (lf 129204227498147)) (lf 7315497029) (lf 128108608430249) (lf 3539285))))) (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 1053944579064422562) (lf 131957099724906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14832771277) (lf 1117024664621465800)) (node (node (lf 1695919) (lf 10200743941) (lf 1695919) (lf 1695919)) (lf 29140480991253) (lf 12544200348022960848916) (lf 131407411994799)) (node (node (lf 1261025489527685140) (lf 10201735192) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16980091067) (lf 68725987057755) (lf 17249050849)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (lf 954875284410613892) (lf 1585320401457348688) (lf 3244331))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (lf 8707709976289488486564) (lf 14027448523) (lf 13355938164155175485482)) (node (node (lf 5570224147) (lf 14630469637) (lf 5570224147) (lf 5570224147)) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 132507057856721)) (node (node (lf 1946378261) (lf 14630920282) (lf 1946378261) (lf 1946378261)) (lf 12819325111) (lf 123709890978005) (lf 3514795)) (node (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (lf 127008023060679) (lf 123709890896033) (lf 3473719))) (node (node (node (lf 79791760605864921497911300) (lf 3506539) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 62128917192777) (lf 8389501005)) (node (node (lf 83417800140907063963435012) (lf 1187975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 2039989) (lf 123709622509721) (lf 17249018089)) (node (node (lf 14832607389) (lf 102264782405656) (lf 14832607389) (lf 14832607389)) (lf 12685025441) (lf 9298154428528259072156) (lf 3326223)) (node (node (lf 100617059377319) (lf 16644636744) (lf 100617059377319) (lf 100617059377319)) (lf 128107132035269) (lf 7315677221) (lf 3350935))) (node (node (node (lf 1679533) (lf 3539315) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 5704933443) (lf 7584211023)) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11584825526706189451290) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 46734143692867) (lf 6376054863) (lf 3277083)) (node (node (lf 15637815465) (lf 138552827412566) (lf 15637815465) (lf 15637815465)) (lf 981897982156300482) (lf 128108608413863) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 4094009387) (lf 138554572243056) (lf 4094009387) (lf 4094009387)) (lf 15906611405) (lf 1117024664621220008)) (node (node (lf 270353) (lf 12080021509) (lf 270353) (lf 270353)) (lf 11363464594523139899412) (lf 120960776315076) (lf 1076488969238724782)) (node (node (lf 10268893333) (lf 12080783412) (lf 10268893333) (lf 10268893333)) (lf 16980091053) (lf 51133398294557) (lf 17248952545)) (node (node (lf 87650737709102135901454371) (lf 102266795671606) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 56629748359235) (lf 123710025212121) (lf 3211569))) (node (node (node (lf 1351813) (lf 3506533) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 16040714443) (lf 68727060930667)) (node (node (lf 10403094675) (lf 15435874309) (lf 10403094675) (lf 10403094675)) (lf 1499317) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 4093911069) (lf 15436226662) (lf 4093911069) (lf 4093911069)) (lf 12819292319) (lf 121510733455565) (lf 3227913)) (node (node (lf 810742502202318980) (lf 126456320278586) (lf 810742502202318980) (lf 810742502202318980)) (lf 7896134315035445444742) (lf 9445746397716005126304) (lf 3391803))) (node (node (node (lf 368657) (lf 3342703) (lf 368657) (lf 368657)) (lf 8781505959783715651750) (lf 114912858317001) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 11275395112) (lf 117108525703317) (lf 117108525703317)) (lf 2039977) (lf 123709622493385) (lf 2072811)) (node (node (lf 2080595991) (lf 119856968712216) (lf 2080595991) (lf 2080595991)) (lf 1153025970829394080) (lf 53332690034767) (lf 3277077)) (node (node (lf 127005875298467) (lf 123159530176596) (lf 127005875298467) (lf 127005875298467)) (lf 7969930299079227113608) (lf 195720318304292) (lf 3211591))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 3691421747) (lf 5839151123) (lf 61030076833839)) (node (node (lf 118208171548823) (lf 15033491552) (lf 118208171548823) (lf 118208171548823)) (lf 33539064504365) (lf 12765570287955625001034) (lf 1153060608667254972)) (node (node (lf 8191210140627843104918) (lf 128654135607336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5704818755) (lf 123710025195679) (lf 3277089)) (node (node (lf 58827831877675) (lf 131956025983066) (lf 58827831877675) (lf 58827831877675)) (lf 5167996997) (lf 127558852591782) (lf 3227987)))) (node (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 6376005711) (lf 61030211084331)) (node (node (lf 1319057) (lf 12482723845) (lf 1319057) (lf 1319057)) (lf 1499191) (lf 120960574849172) (lf 1657386792662171696)) (node (node (lf 50031738707987) (lf 12483436602) (lf 50031738707987) (lf 50031738707987)) (lf 34638576148527) (lf 68725987057749) (lf 3195139)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (lf 56630687883331) (lf 123710025179345) (lf 3391797))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 4228243495) (lf 8781650092566125297862) (lf 7315742765)) (node (node (lf 29138736029715) (lf 16107044869) (lf 29138736029715) (lf 29138736029715)) (lf 1499305) (lf 999917878962077846) (lf 9445818464107209818288)) (node (node (lf 6241624093) (lf 16107315312) (lf 6241624093) (lf 6241624093)) (lf 1564849) (lf 139103322218709) (lf 3260685)) (node (node (lf 30239724216359) (lf 138550948364346) (lf 30239724216359) (lf 30239724216359)) (lf 44535120453701) (lf 876643) (lf 3522875))) (node (node (node (lf 9887797121271134814212) (lf 3457393) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11215841098488869093392) (lf 132506252353741) (lf 1135039063399415980)) (node (node (lf 7822122132367603810436) (lf 12214919222) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638710399019) (lf 136903762026649) (lf 1925307)) (node (node (lf 6375596055) (lf 131951596797976) (lf 6375596055) (lf 6375596055)) (lf 5570601027) (lf 6510338135) (lf 3408153)) (node (node (lf 1384489) (lf 16644735060) (lf 1384489) (lf 1384489)) (lf 8560262142083443753096) (lf 1892455) (lf 3408201))) (node (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 1744981) (lf 7449927727)) (node (node (lf 118209782145171) (lf 15704580202) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 12765570287405265141786) (lf 770110)) (node (node (lf 10625473221738958618640) (lf 100067638165556) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5704884293) (lf 122610245099679) (lf 3375401)) (node (node (lf 10994736874783114616866) (lf 128657893703776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6241787981) (lf 132506789404841) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3440993) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 7449731147) (lf 61030076801067)) (node (node (lf 1812111379) (lf 14227767301) (lf 1812111379) (lf 1812111379)) (lf 1396149973036711974) (lf 52232641470487) (lf 132507192107217)) (node (node (lf 120407194820755) (lf 14228267092) (lf 120407194820755) (lf 120407194820755)) (lf 4228341791) (lf 68725718556749) (lf 3350935)) (node (node (lf 29140078370853) (lf 131953610063926) (lf 29140078370853) (lf 29140078370853)) (lf 98531217821735768159698950) (lf 141302345490593) (lf 3522869))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 62128917192783) (lf 7584194637)) (node (node (lf 29139004497941) (lf 16912449541) (lf 29139004497941) (lf 29139004497941)) (lf 16711606441) (lf 136903762043093) (lf 811059)) (node (node (lf 10805813397) (lf 16912621692) (lf 10805813397) (lf 10805813397)) (lf 17248542881) (lf 139103053717709) (lf 3211535)) (node (node (lf 56628540203047) (lf 123158724870216) (lf 56628540203047) (lf 56628540203047)) (lf 1477220814650114056) (lf 6913024067) (lf 3277117))) (node (node (node (lf 1286277) (lf 3391859) (lf 1286277) (lf 1286277)) (lf 132503030849709) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 47830836387863) (lf 13422878792) (lf 47830836387863) (lf 47830836387863)) (lf 34638576050203) (lf 136903761928345) (lf 68726792364093)) (node (node (lf 12819112095) (lf 100066832859176) (lf 12819112095) (lf 12819112095)) (lf 13356277955) (lf 52232909938767) (lf 3522841)) (node (node (lf 1333088032240467976) (lf 126458199326806) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 58829979639883) (lf 1612345298024710182) (lf 3539273))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 51132995510293) (lf 132507192090799)) (node (node (lf 18143619768341) (lf 2031751) (lf 18143619768341) (lf 18143619768341)) (lf 11658900734477227884572) (lf 999920078253801626) (lf 141304224751841)) (node (node (lf 15100813465) (lf 117659824472116) (lf 15100813465) (lf 15100813465)) (lf 117111747322053) (lf 1843297) (lf 3506473)) (node (node (lf 102816082649251) (lf 128658296356966) (lf 102816082649251) (lf 102816082649251)) (lf 7315628109) (lf 136905372803273) (lf 3359063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b84509c72310ed 0x285e39f8074942b 0x1d438b886f0e7d 0x6f40df8a198016) (w 0x28761d384b09437 0x1e8250fc31b0de9 0x21b43984a2190fe 0x2c511c0570e26)) (q (w 0x1c4e389800a944b 0x1cca513c65f0bb9 0x28ae02b8a298e32 0x6945114a2d8e7e) (w 0x1cac3f94a238016 0x1c843cb828a945f 0x28be51787fe9463 0xa82519c1bb053d))) (q (q (w 0x1c944164a3581c2 0xa3251cc5cd146f 0x216441c4a3b816a 0x177451fc7a7147b) (w 0x30c4c14a41853e 0x38c50d4a4392a2 0x21fc3bb4a4581ca 0x189a524c833148f)) (q (w 0x21fc41f4a4b8b6e 0x16dc3198620949b 0x16dc3168622949f 0x294e25f84b294a3) (w 0x1c6438b85b90015 0x295623286c28e33 0x174252bc5b50b9d 0x21fc4194a5986ea)))) (q (q (q (w 0xa2252ec79514b7 0x1e2252fc27105e6 0x17e42f747899096 0x1c243664a61874e) (w 0x119444f4a638be6 0x299e25e84b494cb 0x128a534c4650909 0x157e235855f0732)) (q (w 0x17ba3e8c8690fa1 0x10942ed4a6b874e 0x1f72536c3990946 0xa3444747dd8e4e) (w 0xe9c5334a6f858e 0x9c012828c94e3 0x128c21186f294e7 0x1eb639587ac94eb))) (q (q (w 0xaec4494a7785c2 0x1dd6434877494f3 0x176a53dc5b50ba1 0x141c3724a7d8726) (w 0x2a0651b879a94ff 0x16d4541c28d0ba2 0x2a1e43a87f4950b 0x20943ce4a898fae)) (q (w 0xa34546c7fb1517 0x1fe2548c485151f 0x1214549c82d10b2 0x2a5e39387fa952b) (w 0xc3c0344a99890a 0x1e7e394879e9537 0x12e254ec54b0ded 0x152c2594a9f8aee))))) (q (q (q (q (w 0x2a8e2a886f69543 0x1774552c7211069 0x22fa553c6631052 0x140c28b88a70da2) (w 0x28843ca4aa98912 0x1cac3bb81de9557 0x945344aad8f42 0x1c343664a698052)) (q (w 0x21ca558c4c5155f 0x21bc3a84ab390ea 0x145c2444ab58ec6 0x2ae60ef888a956f) (w 0x1b0c3ca887f10b9 0x2af6392877c9577 0x9455fc4630909 0x199c3794ac18052))) (q (q (w 0x2b162ab86f69587 0x1cfc3b1c86f0ec5 0x1bd2563c0750236 0x222a564c6f7084a) (w 0x2b2e45786050376 0x2b2a3b0c86d0ec1 0x123a530c1b114c2 0xe9c25b4acb86fe)) (q (w 0x2b3e2ff86cc959b 0x1a23aec8250eb9 0x21d44144ad18ca6 0x1b3256ac7d715a7) (w 0x29ba530c4c914c2 0x12ca537c027004a 0x152c3794ad78ad6 0x1e5e43a879695b3)))) (q (q (q (w 0x9c01186051571 0x106620c86f29573 0x2b6e2b186710df5 0x1d5a56ec5f30d99) (w 0x4341488adf8f2e 0x2b8601380250046 0x1ae2571c3a70bd1 0x2b4c3bc4ae58866)) (q (w 0x16d433185dc95cf 0x2bae2da85de95d3 0x198c576c5b50bb5 0x2bc650987f695df) (w 0x29e2579ca130f31 0x19445684af581c2 0xa40138a7a95a3 0x2be62ad86f895ef))) (q (q (w 0x1b9257dca9514b1 0x21ac3bd4afd95e6 0x2bfe33a86f28ef7 0x1e02580c6630de5) (w 0xe2c25c47298e52 0x2a7452947818a96 0x2c1631e86e09607 0x1fdc3918b0790ee)) (q (w 0x2c2644f85170912 0x2c0e01480251606 0x20741de87810b0d 0x12243fa87210fae) (w 0x22da3c0c517088e 0x1c2c45588bf1606 0x228c06c870d0e02 0xe9c58088ae9607)))))) (q (q (q (q (q (w 0x2c2e52984b50a96 0x29e418d86d9112d 0x207c2c38507114e 0x111c1de87d90e46) (w 0x152c1c58b0b1136 0xa40118a53096a 0x1c0445f870d1156 0x22dc584870b116e)) (q (w 0x1c0438588ab117e 0x36401480250e1a 0x22da1decb031146 0x1c0438588bf0f02) (w 0x1324455889f1136 0x8c1de84c5097e 0x228c06c8029004a 0x1e061af83b0877b))) (q (q (w 0xaec55c8a611125 0x1df43ed83bf1136 0x12d41c580290046 0x1e6c537477d8d9a) (w 0x224c137877d0e4a 0x1df6163888f0576 0x1df22c2c5850785 0xef61de88a301b2)) (q (w 0xb1c3bec26f111d 0x945544a6194de 0x298453c4a6f8052 0x29bc3fd87270f3a) (w 0x131425f88ab113e 0x20721dec8a3077a 0xf0a530c7f510ea 0x118c5484a6f95aa)))) (q (q (q (w 0xef657a83bc94f3 0x1c7e03a871f0e8d 0x1d1e0148025156d 0x22ea20cc4170831) (w 0x18f437143bd877a 0x2aa61ca85da9523 0x21bc3dd4ab78b7a 0x1d0c42587c48f77)) (q (w 0x209a3e2c075064a 0x21fc3ff4ab994b6 0x2c0e51784a295eb 0x200a524ca4903bd) (w 0xb44443480390d6 0x2c2e45d83bd1613 0x1fe4392882d0ba1 0x2c3e0d885ea961b))) (q (q (w 0x2b12588c6331165 0x6c42f84b138636 0x2c5e18a86f6962b 0x1f6a58cc6810bd1) (w 0x90c35847db90b2 0x17dc35d4b1b8d76 0x2c7e32e86f2963b 0x2962590c3a70969)) (q (w 0xe942f44b238d7a 0x2c9e26d85b0964b 0x217431084eb0d85 0x27c241fc72b107e) (w 0x432594c6d10aa2 0x196c35d4b2b8086 0x2cb602d805d0136 0x248c49584c50b61))))) (q (q (q (q (w 0x1ae2597c0970136 0x102c1c34b318d06 0x132426c89dc9667 0x26fc26289ba966b) (w 0x102c1c04b35966a 0x1a429e865a8703 0xeb458c4b37881e 0x5f429e85ac9633)) (q (w 0x1a0c0e685ea9673 0xc461888a9a9677 0x16dc501867b1411 0x100c1c34a9b8b6a) (w 0x21b43f04b3d86c2 0x30c0d1828c8fc3 0x2d0654085ce967f 0x45c1f083dd1449))) (q (q (w 0x7cc27884ef0226 0x20644264b4383de 0x213603a86790e8a 0x17345a2ca930901) (w 0x28544154b4786ea 0xdd45a5c5cd1693 0x2d3e061828a969b 0x2d4643d8a970905)) (q (w 0x1b825a9c6bb126d 0xe542514b558c66 0xc54176834e96af 0x1c4e38a871296b3) (w 0x1c561c5836507a1 0x17325adca950b99 0x30c2414b5d86ea 0x15a5b0c46316bf)))) (q (q (q (w 0x19ac2ee47318e62 0x2afe0618abe96c7 0x1ada5b2c0bf0515 0x3841514b678d1e) (w 0x2dae07084a696d3 0x1a52516ca2d00e9 0x1c5a5b6c4470cc2 0xee4084471790de)) (q (w 0x18b42e643b9894e 0x17a25b8c5b716df 0x9dc3614b738cba 0x2dde163890e96eb) (w 0x2de635b85f30d1d 0x2d4a5bdc6330dc5 0x26c04c862b0c5a 0x1e8443f875496a7))) (q (q (w 0x28925bec10b0f43 0x177a5bfc46708d2 0x1c0c3774b818376 0x2e1628b86e09707) (w 0x16bc5c3c6d10af9 0x2e2e23687129713 0x2e361b4838d077d 0x245a5c7c3730b99)) (q (w 0xc5418d834f060e 0x2e4e223869c9723 0x20aa5cac4470d29 0x9dc1504a139426) (w 0x2e660708906972f 0x155c48d84c91245 0x198434a86f3088e 0x68c4874b9b8c5a))))))) (q (q (q (q (q (q (w 0x24ec16782c71216 0x2e7e5098b7a973b 0x19745d0c5570de5 0x2e963308ba09747) (w 0xe545d3c66b0bb5 0x2e6e5cd89369753 0x2a525d5c8270b9d 0x173a5d6cb5d06ea)) (q (w 0x19843794baf8b6e 0x2ece54984889763 0x17c25dac1cf0bdd 0x2ea44974bb7839e) (w 0x2c7c35c4ba98be6 0x1974554892e9773 0x26459686b70be6 0x196c49985b70136))) (q (q (w 0x120a596c05d00b6 0xdd457d4bbb88c6 0x24fa57dc5b708c6 0x2d4e3198b530dfa) (w 0x1ae25dec2bb1225 0x1b243658ba39746 0x2de25dfc09b0132 0x1e43158b530d8a)) (q (w 0x24cc04d809900f6 0x1ae437e865a96f3 0x2ea4379865d0d6a 0x173c413872b1066) (w 0x155c5d8893716f2 0x26c04c805d00b6 0x247c268892b0b6e 0x246c4998b9d15f6)))) (q (q (q (w 0x24fc37e8bb895f7 0x26c04c8bbb0a2e 0x247c26c892b0aae 0x1c542e94bb989aa) (w 0x1c943ff882d0946 0x2ee43f987f90e56 0x16dc04d809516a6 0x247c2318b9d1266)) (q (w 0x1364495855709aa 0x2ec449b471595f6 0x24cc2ab871516a7 0x1c5657d84d91256) (w 0xa825dccaf50f29 0x214c5cd4aab9556 0x18b42e788290e42 0x24ac38a85ff126e))) (q (q (w 0x24cc2db8afb09b2 0x15342c34715973a 0x2f06231848095f7 0x2cb62ff8b2d1235) (w 0x1b842a585010b5d 0x24dc49586610de6 0x214c43b8b2d1736 0x1cac39087231066)) (q (w 0x173c41388291056 0x26c04b893f0c66 0x24cc3628b9d0b6e 0x12042808b888e47) (w 0x296441687250ff2 0x246c48f846306ea 0x1ec03b84d909a2 0x24cc2db809b012e))))) (q (q (q (q (w 0x1c8c362849b173a 0x173c55c8ba88e47 0x24dc2ff8b791236 0x1c8c49585571762) (w 0x1c8e5ce89330b6e 0x1bcc32d865d0d69 0x26402e805b0dfa 0x2ec449b8ba30136)) (q (w 0x1c8c04d80990aae 0xad448947239266 0x16ba414c4a501c2 0x20a42a586c98d92) (w 0x1ffc3fc84810a02 0x209c416872b0e4a 0x118c1ba8a59121e 0x241c48d891f0186))) (q (q (w 0x24ac26e84d909a2 0x16dc04d80970e46 0x1c5638a8b9d1266 0xa2a391c3750901) (w 0x1ffc25248299772 0x1ffe3f980e10e56 0x29ea596c0e10949 0x2eea5bcc3650346)) (q (w 0x1fec5dd4b039606 0x1c9e146879d0e4e 0x1ec03b84f90af9 0x128c51784808afb) (w 0x2e26231839506ea 0x217a5cdc1bb1215 0x1b0a5cec80110ea 0x1ea25d1c72b10ba)))) (q (q (q (w 0x17725dcc807104a 0x151a5e1c5b5037a 0x17402c85490ad6 0x2ecc2ea4bc58afa) (w 0x243c48381a30186 0x2ece1ba82c705a2 0x68c1448a8114b1 0x2f263678932978f)) (q (w 0x24dc4858bb30c5a 0x17e42f985fb1236 0x21ac41b4bb38d9a 0x1e9643587a4906f) (w 0x1774552caa510bd 0x24ba5e5c1bb0d86 0xb044834bcd9602 0x121c13780c31226))) (q (q (w 0x1c9442e87f90d86 0x2964413882d0e56 0x24dc2ff891b06ea 0x24bc2da81a3179a) (w 0x2f36167890a8e4b 0x2ecc163890f0e4a 0x249c232893b0d9a 0x14042c785930ad6)) (q (w 0x2f142be891f0a96 0x163e22385868afb 0xa32392c1bb0bb9 0x13241ea4bb38186) (w 0x26c04a83a70bf2 0x2f3e31585cc978b 0x1642be84f90a85 0x68c52b457d80ba)))))) (q (q (q (q (q (w 0x2d41b2849497a3 0x197c2de85da97a7 0x14c429b857897ab 0x15f62be807b00ee) (w 0x2f5e39088731609 0x15e25eccab31039 0x24ea5edc59309f2 0x21fc4284bdd8576)) (q (w 0x1ec03b8bda90a3 0x21f43cf828897b7 0xbb448586e50346 0x1bdc18a834f059e) (w 0x2f7e1378099012e 0x231c08780ad01f5 0x2f7c5bb4be180ee 0x152c280893b1226))) (q (q (w 0x2f6c5ee857d127e 0x77c523885c8afb 0x21cc3704a478d86 0x21c437047218e42) (w 0x1b92395c8330e56 0x2e641504b7785e6 0x2bf41444b9985a2 0x2f6e2358b2c95fb)) (q (w 0x1b825efc3cf1235 0x20944114be38c5e 0x2f9618d86f69047 0x5da5f3c65d0d6d) (w 0x1d43a1884b0ede 0x216441c85da97d3 0xe545f5c4a3100a 0x24dc5d88bc897db)))) (q (q (q (w 0x12fc4918bbf0a9a 0x150c2a2892b1276 0x2efe493805900ba 0xa7a3a0c74100e9) (w 0xa825e4c2a1148a 0x18b45d74bef9772 0x2fce1ca8aec97e3 0x13442a386cf0e29)) (q (w 0x2efc02c805d1276 0x1fec545828a97eb 0x2fd4597893a9517 0x15f45df857f0b46) (w 0xe5422383ba965f 0x2fd642c8856977f 0x24ea5fbc1c50bd5 0x19ec4994bf98e1a))) (q (q (w 0x26431586330d6a 0x2fe42d84bfb8136 0x25c02c805d0a8a 0x2ff6597857d0136) (w 0x25c5c84bff8dd2 0x2d9a5c8cbbd0132 0x26403c807b15ba 0x1bac4998b530136)) (q (w 0x2cbc49385510d9e 0x2ffc5fe85371256 0x1adc32589328dd7 0x26c04c865d0cd6) (w 0xf5c1bd83b296a7 0x254463807b07aa 0x28f440248c78136 0x1bae375893a96cf))))) (q (q (q (q (w 0x150c2a386e90b61 0x16402e8b2f0dd6 0x150e2be809b012e 0x12222a3cbd71069) (w 0x18f45ae46e986ea 0xc541a746eb8b6a 0x2ef631e8694965f 0x24ca3d5c7c90f55)) (q (w 0x4bc2c44bd78daa 0x2ffe25e8a1c97fb 0x2bba600c86b0fb1 0x2b72601c63d0e56) (w 0x24dc4978c058e16 0x245c50f86610cd6 0x150c36a86d91266 0x245e5ee89131276))) (q (q (w 0x17425f84c50a91 0x245c49d892300b2 0x2f764358758922f 0x245e2a186d1122d) (w 0x21ac4154c078e2a 0x302e5d289369813 0x14ac49586cd0dfa 0x1522606c9170a86)) (q (w 0x17402c84770e1a 0x30364998c07181a 0x247c2938c0b1255 0x24cc48b8543181a) (w 0x302e60386cd0e16 0x10c08484a10781 0x241c223858f016a 0x149c165892b092a)))) (q (q (q (w 0xdd40d1891f121e 0x20742e685cf06ca 0x21d441587590fb2 0x1b8443b887310d6) (w 0x24fc48b85430a02 0x2d1a250c62d0b6e 0x1284298891f08c6 0x24dc48d85b70c5a)) (q (w 0x17ec2f985f91216 0x14044998c071816 0x214a250c9170a86 0x150a3acc6950e42) (w 0x1fda250c4a10daa 0x285624087d9942a 0x21ac3fb4c0786ea 0x301e31e8c068fef))) (q (q (w 0x245c28083951805 0x302e250892f126e 0x21ac1b2882b0b99 0x1b841c58877079e) (w 0x246c2da863d1806 0x168c38489371816 0x24bc04d80950a02 0x180435c482b8942)) (q (w 0x197402189371216 0x20b42ed83bf0dd6 0x21d442c88330fae 0x1fcc3fa87f910fe) (w 0x2642da83750902 0x197c5eb47f58136 0x246c1ca87f4905b 0x16c426e84d9120e)))))))) (q (q (q (q (q (q (q (w 0x247c2a484631056 0x25c02c805d0a02 0x1284497857d0136 0x16323fac93f122e) (w 0x20141e084a70206 0x21fc42c881b0faa 0x2bb2081c8331072 0x14040818395105a)) (q (w 0x24ac22384d7120e 0x245c1ca85430a4e 0x24bc3fa84d51236 0x151c2ed41038942) (w 0xe5408186bd105a 0x24bc28084d51236 0x150c3fa89170942 0x2c1449f4103927e))) (q (q (w 0xe545ef45478a02 0x20ae04d80950716 0x20d443a88730a8d 0x128449785b50bb6) (w 0x20ac1b28b4a8a8f 0x40c2da863d0a8e 0x245c250892f127e 0x1284497882d0a02)) (q (w 0x17fc46341038a86 0x1ad43958ba88a8f 0x24cc32d868f0c66 0x1ec02e85b50daa) (w 0x26c04c807900b6 0x151c48d893f125e 0x128448b85010936 0x40c49b85430fea)))) (q (q (q (w 0x40c36a87148207 0x2eea081c543122e 0x2a2424040ff81fe 0x40a250c3750776) (w 0x1202081c5430da2 0x9c4144472b961a 0x1d0c42587528feb 0x125a415c07501ce)) (q (w 0x128a416c02d0062 0x173241cc6c3173a 0x26f2439c5db1572 0xfa2463c9f109aa) (w 0x2a0414443e986c2 0x28e651c88629267 0x176a39ec86d0e79 0x2a261ca86c3154a))) (q (q (w 0x2cb2552cae703bd 0x27fa573cb75173a 0x2f42576c5b50b6e 0x29525cec1a31266) (w 0x124a51cc3751472 0x9bc4c74ba9897e 0x2b7c1454bd784e2 0x2f7e1ba872a95bf)) (q (w 0x13245674c0b8346 0x303e2328722981b 0x304601680310929 0x1fec52a882510c9) (w 0x295623284810ff7 0x2dd256acad5077d 0x1b0a42ec87f10ba 0x16d45a3485f90be))))) (q (q (q (q (w 0x2dd6204845a968f 0x14f629d853d00d1 0x304e2a0853f00d1 0xc8c60ac5690ded) (w 0x14745fe86e4982f 0x19625fec877103e 0xab232cc06500c6 0xc6c1714c19839e)) (q (w 0x21b43e64c1b84ee 0x195403386568f9b 0x1b8c55988528cab 0x30762da85dc8caf) (w 0x307e38784590d71 0x20ca610c46b1399 0x1544379483390a2 0x308e33586f290a3))) (q (q (w 0x274a612c5070dc1 0x17ac4e84c278c5a 0x1f2e43787ca9853 0x28a602b8a290f1d) (w 0x2a615c50717c5 0x5f41a747178e2e 0x30be2a88bb0985b 0x41a32bc6570d29)) (q (w 0x2ee42544c31853a 0x30ce13780e10546 0x215e42c88571779 0x102635984090d71) (w 0x1b8a61ac5071399 0x1af42e64c378c5e 0x158423584a29873 0x15c40c87389877)))) (q (q (q (w 0x30f609a828a8e73 0x30fe05f82fb0515 0xc8c620c55d0ded 0x8ec11c829e9887) (w 0xbe428d8056988b 0x311e37186e105f6 0x312628e82fb0dc9 0x275a39ec73d00e9)) (q (w 0x193c0344c4b859e 0x2dc0834c4d8c9a 0x314622b85ae989f 0x311c31d863900ad) (w 0x1d439f886f0e66 0x30ca399cc490ce2 0x21d4420473f8aae 0x1e6643587989083))) (q (q (w 0x311e1d384c30799 0x1aea422c8591089 0x16c2629c6b3085a 0xc459e4c558ae2) (w 0xfa620183e8967b 0x6a20d5c02f0355 0xbc0d641a9805e 0xe260188388835b)) (q (w 0xe1a1c1c0310705 0xfc0ea43878062 0x6be01781ae83ab 0x3f20e9c03f03a5) (w 0xf407d40fd807a 0x60604b818081f7 0x122025c03b0095 0x26413640498076)))))) (q (q (q (q (q (w 0x35e01680d684db 0x117206ac02d01a9 0x26c22f445d8136 0x116e04d845a88bf) (w 0xe12230c09b08c1 0x1041d843858062 0xebe02083ae8763 0x2cca1d9c0410765)) (q (w 0xc41c04b338062 0x1e0602087808703 0x31a5bac09b16e9 0x8c02340c7804a) (w 0x112e049844a808f 0x112226c0930899 0x24c22440458046 0xde601483788893))) (q (q (w 0xe7a1cec0390739 0xe41cd439f8072 0x70601b81c08737 0x39a0e1c0370385) (w 0xd407540e7806a 0x95e048825681d7 0x322065c0250195 0x23c0bc40c9804a)) (q (w 0x5de047817682f3 0x96212dc09104b5 0xd407442598122 0x2ce63838b3881d3) (w 0x286a2a3c4d50a8d 0xd45224a1b806e 0x21ce2da8872948b 0x2a62bc5b71471)))) (q (q (q (w 0x1c74005471b8e36 0x1c7639b80568017 0x15a39ac73500ad 0x1d0c03a40578e76) (w 0x1d63a280748e6f 0x2aa39dc74b0155 0x1dc40c740ab8e92 0x63e3b9818e8e87)) (q (w 0x11d23a2c7ef08e9 0x218c36144758fe2 0x1d2e43086c28e93 0x1b0a3b8c8650d85) (w 0x21640c746c390ce 0x1dce4128806831f 0x1d7a3f7c8251021 0x1f243db475f8f92))) (q (q (w 0x1cee3e4873a8f6f 0x1eba3e4c87f1015 0x21d440647af90ea 0x2ae43a80aa8fe3) (w 0x217a3a1c8750e85 0x21ac3a5480790ea 0x1e0e43687828e97 0x1e123e1c86d0f85)) (q (w 0x21bc3f1478590de 0x1cbe434872e8fc7 0x1c6a3a6c8690e99 0x21a43a2471b90d2) (w 0x1c76425871c8e8b 0x1f9239bc84b0e6d 0x206403a47e59032 0x2e3e3800a80eb))))) (q (q (q (q (w 0x7a02bc7c700ad 0x20400f403d807a 0xee01d801e8103 0x7a01fc03f003d) (w 0x1f400f40418082 0x1fe03f801e80fb 0x7a3e3c8eb003d 0x233c00f480b91b6)) (q (w 0x2046479801e901b 0x7a40cc8cb003d 0x237c00f482591a6 0x216647b801e9097) (w 0x7a42fc8ff003d 0x240c00f486191de 0x219646b801e90c7 0x7a433c8e3003d))) (q (q (w 0x23ec00f486991ce 0x4e0098088803f 0x22200ac0150111 0xcc0234017802e) (w 0x1160198044808f 0x112023c08d008d 0xac0254045811a 0x12601580488097)) (q (w 0x1f1a015c02b0075 0x2264405403b9152 0x1f1e446880c8113 0x2062405c8b11021) (w 0x2244412480d9112 0x206644e884a9023 0x217a412c8b510b1 0x22b4430484b917a)))) (q (q (q (w 0x217e460886290b3 0x219a430c89510c9 0x229443448639142 0x7e45c801e90cb) (w 0x26aa433c1a114ad 0x21a637089ad0a0e 0x297a435c383091d 0xfc2f8486d8346)) (q (w 0x194090486f8082 0x21fe57986e290eb 0x2236179863d10da 0xbcc4c185071301) (w 0x51424748b18dc6 0x22c437048b9892a 0x3844cb486990d2 0x21b44bb48b1929e))) (q (q (w 0x232e1bf83ce9183 0x15ea467c16b01f9 0x281a2bdc08100fa 0x1732469c63d0c66) (w 0x18cc2e648d78b6e 0x188246fcaed11b7 0x2ec44ce48e38cbe 0x23ae5f288e7933e)) (q (w 0x23be4fb850713d9 0x2512479c5bd16c5 0x12d247bc94717ca 0x17a247dc041007a) (w 0x2dec50448ff8bea 0x26845f289b49207 0x31660e685f096c7 0x316e123824b0329))))))) (q (q (q (q (q (q (w 0x12a262ec6331339 0x10fc5164c5f81c2 0x10c41ea443f888a 0x141c4f844458856) (w 0xd7c25a4c6193f6 0x9dc14f4c63892a 0x2ca659489fa98cb 0x319e2a8855713b5)) (q (w 0x319c4f4856113b9 0x31a62dd8a1898cf 0x203a635c763142d 0x1da40bb4c6d8fee) (w 0x31c62dc8c6898df 0x201a393c0c30e4d 0x16d44e84c738b6a 0x31de2da8bca98eb))) (q (q (w 0x145463cc3770901 0xbbc389873118f7 0x16e42dd80c5017a 0x1e5c403828d0fea) (w 0x265a63ec271150e 0x32065f28c7f8576 0x2652641c6cf13d9 0x1f4a642cbe50576)) (q (w 0xe420d839d0016 0x5dc38e876e873b 0x322636789f6990f 0xaec4cc4c8b8b6e) (w 0x257a647cbe5191b 0x324e5f28c918576 0x264a64ac1b103c1 0x32665f28c978576)))) (q (q (q (w 0x2f9464dc2bb12ed 0x31ae6358118993b 0xea64fc271100d 0x249c00b8013002a) (w 0x24c047858a924f 0x328e2fc86cc9943 0xb643fa4ca589aa 0xc6c367899c994f)) (q (w 0x32ae2db8ca98576 0x268a653cca709e1 0x32be18d8cad8576 0xbbc3fa4cab9956) (w 0x329c28485050e62 0xc7437984230e7a 0x329e0aa8ca10072 0x1dcc3f784a51616))) (q (q (w 0x1dc441c881b0f2a 0x9c42358cab1746 0x324e6498ac50346 0x261a655c1171449) (w 0x17cc4c24cb18d9e 0x1bcc5d8866b1312 0x32d618d8c9a9967 0x256a649cc93158a)) (q (w 0x324c6474cb785a2 0x28a65148258991f 0x319c6428c8f1901 0x323e65384a4990b) (w 0x16dc649c6cf1411 0x206c6478838994f 0x1fbc3b98ba30f2a 0x9c423586f70ee2))))) (q (q (q (q (w 0x323e4b981a31176 0x32e618f831d1459 0x27ec6538c8f13e1 0x28aa647c98b18ce) (w 0x329e2e78a170c6a 0x32145088c8f13c9 0x323e214845a990b 0xeba65dc2bb11d5)) (q (w 0xc6c1504cbd8866 0x33065f289a2997f 0x330e06185030905 0x270a662c4390775) (w 0x2642663ca07088e 0x45450c4cc98576 0x23ca665c47308e2 0x67c1444ccd8376))) (q (q (w 0x15e2668c2ef199f 0x29c4571843502d6 0x11042c34cd397fe 0x286266bc50519ab) (w 0x163266cc1b9036a 0x11c44034cdb82ee 0x337e07884b299bb 0x2f4c1464ce18982)) (q (w 0x2f4e56987970ba2 0x2f4a669c5f519a5 0x6041a74ce38346 0x26841038083065a) (w 0x1d0c0d581b3044e 0x1c6c134818303e6 0x1bbc39a85411826 0x24ec47e8939141a)))) (q (q (q (w 0x130417682f1117a 0xb545e987f5097e 0x18ac3cb861104e2 0xa42e786370c6a) (w 0x68c2db8ad30ba2 0x339615c89588e87 0x28c3a14ce79342 0x201c2e88357051a)) (q (w 0x16dc1388ad30f2e 0x78a3a1c1a31762 0x1d4021879304b2 0x23f449c89c719ce) (w 0x33ae13486b699d3 0x15e42158cbb15a2 0xd7c63184b102d6 0x14fc0818c130706))) (q (q (w 0x2ea460884950a82 0xbbc05a8ce9097e 0x2f9413887f5051a 0x197437b831d063e) (w 0x23c45164c638de6 0x2b740898ced925a 0x140465d8c8109e6 0xd9467484bf091e)) (q (w 0x18d431b86150052 0x28dc3e485cf0ba2 0x1844631879b0f2a 0xc7c5f281a30b6e) (w 0x19ac33886f7063a 0x334c5014c638de6 0x30345004cd3941a 0x318c25e8cd31946)))))) (q (q (q (q (q (w 0x1d0c3bc86f30cd6 0x12fc36647439762 0x27bc3168b6c98c7 0x27ac5ff8add137a) (w 0x2f4c41a8853174e 0x68c25f84b10716 0x152c2a889f10b6e 0x33023a1c2710e86)) (q (w 0x15445088b6d8576 0x1d0e642874313e6 0x25b456e8bb112e1 0x15444b984bf1846) (w 0x1d0e642874312d2 0x32a66498ca90ded 0x2f946548cad1421 0x33061a9839e9953))) (q (q (w 0x1d041e083c30fa2 0x320c4f947d18086 0x28aa654cca90aa2 0x334e2e88a1707fa) (w 0x318a3a1c7431951 0x1c6a654c5511966 0x32a44c54cb388e6 0x1d0c4c689811962)) (q (w 0x3645294743990a 0xc6c1508ca98a96 0x1e8c15d899917ca 0x25ac0d185b717a6) (w 0x27ec64484bf04e2 0x32143a189fd1306 0x322606189408e87 0x31a2674c2d10906)))) (q (q (q (w 0x4541ae831d083e 0x13bc37b86f3022e 0x1fcc3e48ba309e2 0x222c484827119d2) (w 0x25942818465119a 0x31a64b989690aa2 0x1c8e23285030e45 0x33a623384690e25)) (q (w 0x2a3e0618a8f16bd 0x2a3c15d82d111ed 0xb6414548f78346 0x1ff43e4879f09e2) (w 0x9c40618b5f0fe6 0x23da677c50308ca 0xb5464c84650a06 0x33bc67248f784e2))) (q (q (w 0xb5447b89d716c6 0x32044f848f78dee 0x2a0414648f791ee 0x11ec23c8a829903) (w 0x2bba541c6bd0346 0x12c44f589ef0716 0x26f42648ca3181a 0x28f454b848906ea)) (q (w 0x30c146879b0f3a 0xb444a74c998346 0x9c45418c9919cb 0x27aa541c5510a96) (w 0x26f42da84c91946 0x1d5c3ca8b2b1746 0x9c40618c7d051a 0x68c49288e9114e))))) (q (q (q (q (w 0x2a0c2a8858319ca 0x31f45478ce498fb 0x154413881a31506 0x1d6e3ed875a9507) (w 0x15444e68a8313e1 0x11f42e848f791ee 0x3342541c28d0d7a 0x14545154c7d84e2)) (q (w 0x23dc6344c998a32 0x254247bc743190a 0x9c414680c305a2 0x322c5d14c698346) (w 0x25ac1388c690f2a 0x32163308a1e98d3 0x27a42328c6913f9 0x1d0e3a188f7139e))) (q (q (w 0x27ea634c67b0bd1 0x32723a1c8f70e86 0x262c4c189810aa2 0x2b1a3a1c74311ef) (w 0x19a45074c8b846a 0x1c5c5028a170be6 0x16e42dd85b5016e 0x1e8c3cb8bd3051a)) (q (w 0x268c18d8a1f0542 0x68c16882bb12b6 0x22fc49e890104e2 0x12fc6318a5301b2) (w 0x15742ad855713ce 0x27644ba8b6d0a96 0x1752668c7430da2 0x19cc6534cef8346)))) (q (q (q (w 0x19dc6694ca78b6e 0x334e0d185b517a2 0x282a678c6350c45 0x10c1e14cf38daa) (w 0xb9c04f811a99eb 0x33de3b1878503ee 0xb8a67cc04303c1 0xfa67dc28b024e)) (q (w 0xd3a67ec0170026 0x1b44508416182c2 0x33463a18cd119ff 0x9c417880c50515) (w 0x340e231874a9a03 0x1d2a682c4630949 0x2222683c4670b86 0xaec4a24d0985a2))) (q (q (w 0x16dc4f04d0b85a2 0x343e2648ca29a1b 0x2552688c3750ba9 0x341c0fb4d1385a2) (w 0x345e20c85869a2b 0xdae233836b0901 0x3466117823903b5 0x2c8e1ba8b230901)) (q (w 0x78a68dc5b71411 0x121268ec08d0122 0x132c5904d1f86ea 0x2eaa590c0f10997) (w 0x348e2db8d219746 0x349614685b71575 0x2a82693c6d10e85 0xa8437b8aa181b2))))))))) (q (q (q (q (q (q (q (q (w 0xb445084d298f46 0x80e0c982029a57 0x1c6c3988c9906d5 0x6cc39e8a170e82) (w 0xa8414f8c4501b6 0x15742ad82bb1346 0x240465786f70dea 0xbbc17888bf127a)) (q (w 0x1e7454b87951442 0x68c0618271051a 0x2c8c2c28b2a9a5b 0x28dc061804306ea) (w 0x1d7454b879b0fb6 0x155c58045858f3a 0x3ae05280ea9a5f 0x160c08d8469151d))) (q (q (w 0x12ca698c15302ea 0x41c4e480d90992 0x285c3b18d311656 0x8d44f3854b0ab6) (w 0x2b1437b86f502a6 0x240465782e305c2 0x1d743ca87ad127a 0x2844696828b0f3a)) (q (w 0x34b6061827109ca 0x34c623384690e2d 0x34ac4ad81a31a59 0x1d0c6688d2712ea) (w 0x27e433089f699a3 0x334436889fc9a4f 0x16ec38c4cd18e86 0x1cc41b587168e33)))) (q (q (q (w 0x34ae2fa8ae286d7 0x34b64c386611311 0x2632699c5b7130d 0x1d0e3a18cd10da2) (w 0xdae39e836b142d 0xdac668c55b1a2d 0x2f447e893906d7 0x29cc68bc28b0332)) (q (w 0xbcc3fa8d0118fa 0x1fdc18e831f04e2 0x21ec41188770f32 0x27ec69ac51716ee) (w 0x23241b54d3792e6 0x24841b54d39920a 0x1e644364d3b91ca 0x2ddc69fc8771a7b))) (q (q (w 0xdaa6a1c5171a83 0xa2c05e819d034a 0xc7c13887f51a02 0x23344458909063a) (w 0x1fdc3cc88231a86 0x145c5bb887710f6 0x159c57f436b85e6 0x29d62b38a749a87)) (q (w 0x12926a2c5b5178d 0x28f43a44d478ace 0x34dc1b58c8c9a93 0x345a1b5c7430636) (w 0xbcc3fa8d0118fa 0x21ec411879904e2 0x2ddc43b87f70e8e 0x2f42414d178a2e))))) (q (q (q (q (w 0x2f408d4d3788d2 0x352e1388d010516 0x345e2ae8d1712e5 0x341c07888d50e35) (w 0x13340fb8d290966 0x1d9c69c8d3b0f12 0x352c0cc80c30eca 0x1fd46808c7d0516)) (q (w 0x2b143cc84e504e2 0x15742a586f5046a 0x3c63fb8d370dee 0xa3a683c4cd19bd) (w 0x61c6984d39818a 0x46c062828f0906 0x233439b8a170ece 0x1d1c69b80f11212))) (q (q (w 0x1e643fb8ab309ca 0xb8c43d882310ee 0x9c43d682e1046a 0x156c2ae86f505e6) (w 0x145c5bb88710dee 0x1bd437b82351a2e 0x2ddc43887ad05c2 0x3c613882f30a2e)) (q (w 0x1e643d68d4b05c5 0x1d1e138887710e2 0x31f41088a770f29 0x147c290873114ef) (w 0x1d9c3a38b770dc6 0x9c417987370e7a 0x2f414747479592 0x7dc029819f0236)))) (q (q (q (w 0xb8c170818d0c3e 0x21c43cc874b0f5a 0x1d1a69bc27110ee 0x24a445588ed09ca) (w 0x34f43d8474792d6 0xbcc11a82e11a77 0x353637a8d4b84e2 0xb8a3a3c96b0e8e)) (q (w 0x9c417981531a76 0x3c44b587470dee 0x1622078c74306d6 0x5dc2c5436b8296) (w 0x1da42ad87478832 0x207c3b387610e6e 0x152c67089d68ed3 0x1dac3a38a169a77))) (q (q (w 0x19245154747903e 0x146c69d87471a9f 0x312417986e316ee 0xc6c4d0831f063a) (w 0x27c3b3811a9a77 0x9c463e828b0e3a 0x22ec47e8d3a9aa3 0x2942524d3b93ca)) (q (w 0xb9c57a811b08de 0x28ac63e82110f2a 0xc7c13887690e8e 0x13942ab87b1063a) (w 0x146c17986e31892 0x1da647e88bb16ee 0x1da63b48d3b12b1 0x156c0fb87330de5)))))) (q (q (q (q (q (w 0x1ce41738a170f16 0x31f46a881991456 0xc7c13882f30fea 0x2ddc28d8c49063a) (w 0x1b545044d3b8f62 0x285c515863b1aa7 0x355618e831f0ab6 0x355437987331aa5)) (q (w 0x146c624831d063e 0x23f417986e316ee 0x1e743ae81089aa7 0x8c1de8a731aab) (w 0x9c43b48d53004a 0x1da669f89391a7a 0x7dc47286171741 0x238417387831752))) (q (q (w 0x35440cc8731016a 0x1fd463e828b1a76 0xc7418f827114e6 0xbcc3718c490f62) (w 0x21dc5bb851b0a02 0x252c68389ca9a77 0x1b546894d519326 0x285c5848a2b0c76)) (q (w 0x18ee18e831f0ab6 0x353a6a9c2d11295 0x146c17986e31892 0x18ec3a38b0916ee) (w 0x1b8c624831d063e 0x21dc5bb851b05e6 0x1d1e16888c88c77 0x3ac627463b8c76)))) (q (q (q (w 0x28ac10882e70236 0x285c57087670ea6 0x156c2ab85830e6e 0xc7418d831f04e2) (w 0xaec36a899c81d7 0xc7418d831f0e66 0xef40844b098de6 0x2c221dec0250046)) (q (w 0x1b8c62484e501d6 0xef45bb851b05e6 0x2ea425488e481d7 0x42408580b50b06) (w 0xe401a803311c2 0x2bd43ae863b01d6 0x140469d87950f3a 0x13943d8887716ee))) (q (q (w 0x186630c81f681d7 0x106428d8c870b15 0x253231dc55b19a2 0x1882584c4bf09ae) (w 0x33dc1ed86390b86 0x1d0450b871b1456 0x9c4179855b0de2 0x3aa1edc31d063e)) (q (w 0xaec48840eb9a7a 0x1da418d80eb0b87 0x67e0cf828e81d7 0x1aea31cc66b1405) (w 0x68c1474c4f84d2 0x28ac31d8a16990f 0x3c407587428c77 0x128c05380e681d7))))) (q (q (q (q (w 0x146c66a40e78952 0x257c15d897299ab 0x3ae18d80eb19ef 0x285a53bc27114ed) (w 0x146c53b8a2b1a9a 0x15741798b770dc6 0x2dc6454d3b8ab6 0xa2c17182e10dea)) (q (w 0x21dc43887990f5a 0x157413882f31a76 0x2bcc61f4d3d8ab6 0x354c69e8d4d9892) (w 0x227c27282710dee 0x34a26a7c8e1123a 0x2acc4a58d53899a 0x155c69d8d3d1396))) (q (q (w 0x247444f84e504e2 0x33ea6abc6f711c2 0x21dc43887990f5a 0x353c4eb4cfb9892) (w 0x356647e8d3a9a9f 0x2b844518ce1110d 0x1bdc45d8d5895c3 0x24e469e4d599272)) (q (w 0x187c3a58745000a 0x1d343c480c903ee 0x157408d87650ece 0x1bdc0cc809f046a) (w 0xb8c1708ac50dea 0x29cc3fa8c7d0516 0x21dc43887990f5a 0x139413882f31ab2)))) (q (q (q (w 0x9c41798cfa800b 0x42c5ee87b08c3f 0x338408d88c905c6 0xd401988e50ece) (w 0x9c469d871d0002 0x1b8c53b851b0c3e 0x155c2ae854b05e6 0x42a3a2cb770b06)) (q (w 0x241405a80d915be 0x24846708ba914a6 0xbcc5708745011a 0x155c2a5850104e2) (w 0xb8a3a2cb770b06 0xa8408d87a30f5e 0x401a88d50ece 0x187c1388d3b0e3a))) (q (q (w 0x1b8c53b8b770a36 0x224a3c4c55d05e6 0x2aae5858a731556 0x2ea469480b51461) (w 0x1e244888921097e 0xbcc2ab87451556 0x1d165bb850104e2 0x187c0028d3f0dee)) (q (w 0x212a555cd4f09ca 0x1f6c1dd4adf802a 0xf1414589630f36 0x12c405a83650716) (w 0x12fc5d48c63091e 0x2ddc280858112e6 0x259c2a5827105e6 0x27c6454ae18aae))))))) (q (q (q (q (q (q (w 0xa2c17182e10dea 0x21dc43887990f5a 0xbcc2ae855b15c2 0x187c466890904e2) (w 0x543e34ae18dee 0x2aac57089649917 0x3c4272874301d6 0x148c38e881481d7)) (q (w 0x266415d89fa8a47 0x1e643d848158636 0x4d41718aab8516 0xffc53b85230256) (w 0x9c41798b770dc6 0x352c0a98ac695c3 0x1bdc5648127013e 0x1eb414582e30dea))) (q (q (w 0x2b8443b88710f32 0x22ac476827105e6 0x3ac4b588151252 0x3ae07884e50e86) (w 0x3c60aa814b0215 0x2b1e21d83910781 0x2960a780a50235 0xd7620f835d1431)) (q (w 0x350267dcd3513ad 0x31ba69ac9f10a0e 0x31fa096c73d025a 0x1e7c43e8b770a0e) (w 0x31be18d8d3510da 0x1e7c43e8d3b0ded 0x229c474892510da 0x1d0c637861f1546)))) (q (q (q (w 0x139c5bb4c6f81d6 0x1eb443e82e30dee 0x205443687950f3e 0x1d0c1798c6f13d2) (w 0x33da40ac0eb04e2 0x25a45518c6f8636 0x3ae075881512d6 0x28aa40ac5171869)) (q (w 0x261a61aca170c8e 0x30d43398cf78daa 0x157448688d1111e 0x32d437a89830ab6) (w 0x1b9417b82f50dc2 0x260c4c58517186b 0x5c00a88109a6b 0x1bda487c90f0026))) (q (q (w 0x34d64c58cb51a6a 0x13344bb82771a51 0xd9c2404d3b9a0e 0x1d04698871b12f6) (w 0x36c0d984c9142e 0xa846328d29188a 0x250c15d897704ee 0x25fc2a5855d1a76)) (q (w 0x2b1437a86f71592 0x21dc55987f70f4a 0x25744c58cb51a6a 0x145c48688d1111e) (w 0x100422d4cb59306 0x107c638874a9a6b 0x13c4277811705ba 0xb7643b88710f92))))) (q (q (q (q (w 0x285c3e4881b19a1 0xbdc16c8a2b09e2 0x21a4372821b0c8e 0x1bcc18f831d05ba) (w 0x234444782d50dee 0x260c2a88517121a 0xb7665a898108ca 0xbd4434c6490dc5)) (q (w 0xbd41fc8a2c98e3 0x1b94370858719a2 0x32d637b831d063e 0x326a69dc0eb1315) (w 0x30d464e4d4b943e 0x32fe13b8cbe986b 0x294c06c82bb12ee 0x353e2a5855712fe))) (q (q (w 0x32726acc64910cd 0x30d443b87a51a9e 0x30d616e897d1306 0x25ec083875b0775) (w 0x43c1b283c51286 0x123c06c80b50716 0x294c6318ba90962 0x160c2c0897f097e)) (q (w 0x3274280854b0aae 0x25f469d8983186a 0xb76075874305ba 0x1d0e18f831d142d) (w 0xbd4371821105c1 0x3ac16e88f6986b 0xb7621f8cda81d7 0x207a47bc6d512dd)))) (q (q (q (w 0x2342c6810d17ba 0x2d9266dc093011e 0x285a5b2c27105e2 0xbc461e4c999932) (w 0x267c67089e2987b 0x30f61388c3c9a77 0x10c1e08cc10785 0x353e5948a109983)) (q (w 0x356e09d80af01a9 0xcc01b81a303bd 0x357e0e885f09abb 0x324a6b0c043077d) (w 0x1c145068d639762 0x353e0758d4f1422 0x1a526b2c11309e1 0x28d2318c4430c62))) (q (q (w 0x4c42c54d678636 0x123a6b4c4470b1e 0x14246b24b7996f2 0x11dc3b480049acb) (w 0x1623b87690c3e 0x35023b4c2351a2d 0x27ec4b9800518c2 0x1bd43b486f6800b)) (q (w 0x2ddc43887ad05c2 0x1467d89d70a2e 0x27ec4b982f304e2 0x1c044d140059a9e) (w 0xf141c147698576 0xc6c3b44c6186be 0x67a67dc0eb000a 0x33ca0cfc27105de)))))) (q (q (q (q (q (w 0x1c2c50742ef8cc2 0x33ec36886f505de 0x28b2177c00501d6 0x162c66b8cf382e6) (w 0x3ac380800499af 0x2d9463e8a2a99f7 0x15445f287689a2f 0x33ec4f9800501d6)) (q (w 0x132450e42ef85de 0x33ee15d899e8ed3 0x1c2c6a7c88d17ca 0x35ae00282ef01d6) (w 0x1f52548c2f31521 0x24c21f4d6d95ea 0x33ee18d8cfa887f 0x23e445b89351a7a))) (q (q (w 0x35be1388d4d0aa2 0xf6e05b819907b5 0x19143cd8bf50d31 0x1d0c65c8d1704aa) (w 0x1c2c4468d6e9ae3 0x34ee69d89569adf 0x24144888ce11241 0x235467088e49ae7)) (q (w 0x9c1474d759192 0x191434b4d77804a 0xc6c6854d7984aa 0x1e245598d289af7) (w 0x255c4f18d3b19c2 0x152c13888b7126a 0x1e262ab8b090aa2 0x208c6bb819f0c75)))) (q (q (q (w 0x1b8c43b887b0f32 0xbcc13886690c7a 0x147424980b50dea 0x35cc2ae85010a36) (w 0x155c584854b1aea 0x27c0cf81f68c77 0x664147419f800e 0x46c029812703ee)) (q (w 0x1cdc3c58767033e 0x1bd4334866100ea 0x1e643d682e305c2 0x18ec5bb887710e2) (w 0xbcc1388d731aea 0x156c2ae85510a96 0x2ad405240538aae 0xa84171809f01d2))) (q (q (w 0x1e643d287ad0516 0x1d1430f887710e2 0x35bc6bd878900a6 0x154438582f304e2) (w 0x34a2029c5570aba 0x14c6b5419f8f2e 0x14e00282ef01d6 0x350231dc46d0945)) (q (w 0x2b0c65c47458a02 0x247447089d50c8a 0x1b8c28d8517113e 0x9c46a682f316ee) (w 0x1e2618d8d0b1a7e 0x160444f8d7113a9 0x1bc42ad851b0a2e 0xf6a55ac2711a9a))))) (q (q (q (q (w 0x35dc52f828b18fa 0x21c43cc88450f5a 0x2ad45bb887710f2 0x9c46a6855105e6) (w 0x145c0618cda87b7 0x2bcc1454ab5923a 0x145c0618b771613 0x2ad41ed88e119b7)) (q (w 0x35421edc2f304e2 0x341c4f14ce18a2e 0xb7269dc99f12ae 0x1e646bb887b1046) (w 0xc7439b876f10ee 0xbcc18f80c50ab6 0x120216ec27116ee 0x34c438d874b06b2))) (q (q (w 0x46c17382dd03da 0x1d8c64380bd018a 0xc7418f87430e82 0x21c43d687f70ab6) (w 0x2ddc43b87991aee 0x155c69d827105e6 0x7b618d854b0aa2 0x24144888d071241)) (q (w 0x235468388e485bb 0x354416e81ed1192 0x152c2ab83db19c2 0x7b618d870b0f12) (w 0x2a8c44f88e11a79 0xd6655a82711a9a 0xd621edcaf316ed 0xbcc13886f719b6)))) (q (q (q (w 0x354430f8d5686b3 0x155c2a58aa3139a 0x34e230fc3590dee 0x11a4698811b0332) (w 0x285c3c587671a6e 0x1e646bb80750e6e 0xb8411a82e310ee 0x1e2613888710f5a)) (q (w 0x23941538d0711a9 0xa9e01a80371192 0x24144908d5305b9 0x1e9437a82a70f12) (w 0x145c5bb88771566 0x15742ad85570c3e 0x9c41ac86f70a96 0x14c0f68aa305e6))) (q (q (w 0x14e177800501d6 0x14029831b1921 0x1bd433088f683db 0x25c2153caa312d2) (w 0x3ac0f682a70e16 0x2aaa029c053000a 0x139c5d482e3016a 0x18620f6c2710a02)) (q (w 0x22344fc418d831a 0x1438089fd12d6 0x14385805301d6 0x12f4247400581d6) (w 0xa9e05a849680a7 0x120216ec38d0c75 0x35b41dd42ef88ca 0xe36397873486b3)))))))) (q (q (q (q (q (q (q (w 0x18662a886d11301 0x260c30c8bb11961 0x1407587051312 0xd8420183828c33) (w 0x17040da85dc8c3f 0x1430c898c8b83 0x18ee0dd8c648c33 0x96410a82f50dc5)) (q (w 0x1e26002898a842b 0x3412464cbd90dc1 0x3fe40187f701fe 0xbd4472c6450dc5) (w 0x2ff466a873091ef 0x95434e4aa3903e 0x1464e87889557 0x162c28e8cf2956b))) (q (q (w 0x162e223858f19aa 0xe9c4c286631a95 0x1b92579c4c90962 0x324628e8c8785ee) (w 0x1cc428d86430dc1 0x21e264ec8f71922 0x1bc439e8c9d10ae 0x2434468888f063a)) (q (w 0x215e223855b0aba 0x33da64ec6690de9 0x25ec42b86f50cc2 0x155c4c0897f15e6) (w 0x262455a854b0aa2 0x1e2430c80051306 0x176c35e84a28c33 0x1e24385861890af)))) (q (q (q (w 0x1c1c50840eb81d6 0x1e262618a1c8c33 0x3aa50ec18b03ed 0x131c66f46198c32) (w 0x2bce36889ee956b 0xd945b84cb188d6 0x336e29b80531926 0x33861bb863f19dd)) (q (w 0x33ce13882f11a71 0x284267bc0570fd9 0x2bca683ca0d1ac6 0x16f44034af38ac2) (w 0x77c11582589a63 0x198437a4d3783c6 0xe401a84a69a73 0x34f629b84929a77))) (q (q (w 0x16c2454c6d11151 0x2e8a6a0c0970136 0x1b444f84d4b8b6e 0x214c34a4d4d8ac2) (w 0x19843168ad30872 0x14dc6498cdb0b52 0x18b46904cdb8986 0x11943678a090b6e)) (q (w 0x1b444f88cdb13ae 0x28446a689e50346 0x3ac683854b141a 0x16ca66dc61904e2) (w 0x15f604b809b0afa 0xc445085370931 0x15f46a04499805a 0x320e3688c828afb))))) (q (q (q (q (w 0x2dc2683c1a31a39 0xc7464e4b7186ea 0x24c048869a9a3b 0x101400d83828d37) (w 0x34f4247817f01aa 0x12ec59c85ad0b52 0x28dc3a44b398a6e 0x2f467087191a83)) (q (w 0x31f4680828d1456 0x1bd26a8c1a304e2 0x209c5268a5105ae 0x19842db8a59178e) (w 0x275c0d186cf1412 0x271c6a689e51672 0x9c40758d630a96 0x336c30c8a0d1422))) (q (q (w 0x2ce65d8896e8c33 0x32ea30cc61912e5 0x198c4ff4cbb8d9e 0x121266dc6f31762) (w 0xdd453c4d4d951a 0x68c5f84a798186 0x30c69e89d297e3 0x344c0d1828d016a)) (q (w 0x255459f89d29aa7 0x186465d8b6c967f 0x30c69e89d496db 0x32ee138828d016a) (w 0x2e8c6588d2913c5 0x255c65d87950f2e 0x267c18d827105a2 0x281c0d185b70576)))) (q (q (q (w 0x2bcc4f14cb18d9e 0x265a579ccb1098a 0x1c645d14cb18da2 0x32ee50b849f01c6) (w 0x158450f86611905 0x209a6abc5611962 0x16dc3168bf1107e 0x32c4367899d0cc2)) (q (w 0x32c63678d52907f 0x36436784b313c1 0x32c43ca8a210542 0x355c2a58a1f0cc2) (w 0x9c415d883f0636 0x32c60618d1e907f 0x274c4e18d1f88c6 0xb5c5268a509aa7))) (q (q (w 0x2fc43fa8d57904e 0x358e33086f50346 0x2fc26b5cc0917e1 0x358c6b7c79b146e) (w 0x2782641c5611906 0x30c367828d1ade 0x320c4a689cb0346 0x20fc26e84d1098a)) (q (w 0x33d241fc27115e6 0x110c1b88b2b0eb6 0x30c6808d1702f2 0x2cac09881788eb7) (w 0x1e7454b875d16c2 0x285c39b876f0eb6 0x30c2b485671a3a 0x256c4ec89e71392)))))) (q (q (q (q (q (w 0x137426884c509b2 0x22fc49e89010afe 0x2bce29384928eb7 0x118c6a88c9d142d) (w 0xa3405a8af313b2 0x22fc49e890104e2 0x347465d4c838346 0x320c3ca8a210542)) (q (w 0x9c415d89a30636 0x1d6c45f893d1202 0x15844f985670ad2 0x125429a8c609907) (w 0x27642588cbb9752 0xa326a8c0b50186 0x256c18d8d51033e 0xaec55882d11346))) (q (q (w 0x320c4f3854b04e2 0x20fc507875b0346 0x67e30c80eb16da 0x257a3adc17f0b59) (w 0x1b3c15d896f190a 0x2db654b8770907f 0x20fc4b84c83890a 0x67e30c819f12ea)) (q (w 0x13ba30cc7b710f9 0x283241fc8710f92 0x2dda6a8c19f111a 0x185c37a4d638a02) (w 0x18f434e4d6f85c2 0x20226b8c0930122 0x221a6b9c10b0ebe 0x8c5858a731aaa)))) (q (q (q (w 0x7b44f14b0b804a 0xbcc5bb8ae10ac2 0x34fc4ea8935116e 0x1ec46b741ed8afe) (w 0x54c11a8a1695c3 0xb8417186f51592 0x28ac43687950f5a 0x1b8c28f852114ee)) (q (w 0x29de179827116ee 0x1d438d878b1a29 0x2f40a982350e82 0xb8c37a8ac90332) (w 0x297c1458c7d05c2 0x21dc43887990f5a 0x7b4179827114ee 0x33ec49a88b711f2))) (q (q (w 0x16a20ccc88d1a9e 0x6646a841ed8e1a 0x7da0ccc19f01d6 0x297c11ac187041a) (w 0xb8c0a980750f16 0x21c43cc87ad05c2 0x2b243308a9110ee 0x9c437b8d1d0dea)) (q (w 0x31bc466890905e6 0x67e0cf819912e2 0x4fc1a786ab0b65 0x29de38186ef15a2) (w 0x16ca637c0ad01a9 0xc4422b8cfb8686 0x14dc2498a771a2b 0x24ec50889d70e06))))) (q (q (q (q (w 0xc540cf80eb117a 0x34fe23284f094ef 0x16ca6a7c269069d 0x68c6924d5188ae) (w 0x1b3c4f88a0908ca 0xae44ac80c30da2 0x29dc5088d259342 0xa9a53bc31b04e2)) (q (w 0x9a429e4d6f86ca 0x348a6bac5a5069e 0x27c4235862b0346 0x324c36889e50dde) (w 0x348e38184bb0a6e 0x9c46918d2513ad 0xc42691ca110636 0x14ec29585431142))) (q (q (w 0xf0c48c4d258a6e 0x1fd26bbc093011a 0x11ac0d185b71576 0x324c36889e513e2) (w 0x271a649c2710976 0x2d3c4ac84db14b2 0x16dc5d188270f2a 0x1b3c4f88a0908ca)) (q (w 0x324c4eb81a30da2 0x348c50882ed04e2 0x29de0cf80eb14ee 0x1b3409f86a70b65) (w 0x34f429b86ef15a2 0x1c242be8499192e 0x324e2688c968d4f 0xb7c27a46a78d4e)))) (q (q (q (w 0x28ac28583dd19e2 0x210c3a18c7d1a02 0x1d2c2b18795101e 0x16f43358c231746) (w 0x1b3c63f899d08ca 0x224c488899b0da2 0xc6c13882bb11aa 0x267264bc70915ba)) (q (w 0xaec664899718ae 0x33c636786d10c56 0x1c246788d750ddd 0x68c53c4cf189b2) (w 0x33c444488a5113a 0x137438483151722 0x1a9c64b84d9098a 0x3452353c31b04e2))) (q (q (w 0x349424c87090afa 0x2226353831b1926 0x68c52c84651a81 0x2cfc4a789490b6e) (w 0x2cd253cc477169e 0x2cd635e8463178e 0x2e8c2db8d5313c1 0x352a59ac477166a)) (q (w 0x2cd44a7895508ca 0x29e43ca879d152e 0xbb42bf86d10d9e 0x325c26c84c509ba) (w 0x32bc13886a71112 0x1a9e0cf80eb14ee 0x222625a84310f01 0x1ac42fa8b791405))))))) (q (q (q (q (q (q (w 0x1bcc371865d0c56 0x1e6c3cf8a3710fa 0xbcc2d4854b10da 0x1d163a284590e1e) (w 0x28ac0958a1d05cd 0x8543c6878f0f06 0x2dec32481df03c6 0x24e44e380430346)) (q (w 0x2ddc37183ff1176 0x1e7c55e87ad10fa 0xbcc138879b0f2a 0x275c3a2821590da) (w 0x67c353831d0d22 0x1d1618d8ce701d6 0x85250ec67b0bd5 0x85618e89d7099e))) (q (q (w 0x8544ac84d313ad 0x67c34880eb0e8a 0x1b544f842158d4e 0x21f45bb89030a1a) (w 0xbcc1388b4f0f3e 0x854353831b19ce 0x5400b803c842b 0x1d161bf80528d4f)) (q (w 0xa8a481c5bd144d 0x285a513c2a1046e 0x29e62108a7782b2 0x120a59ac16301f5) (w 0x1a5a546c28b151a 0x8dc1168ae91066 0x28aa419c6630c7a 0x20cc53c81370426)))) (q (q (q (w 0x21e437a86e10dc6 0x110c1db85cd146e 0x16d431e86950d2e 0x123a1dbc0390cc6) (w 0x28ac53c4b3f8976 0xdcc09b883314f3 0x1b8437186f5042e 0x2acc52b85cd15ee)) (q (w 0x18f442a88531812 0x2de601c86630b6a 0x22ec28084c503d9 0x228c51b88790dc2) (w 0x10e42238af71156 0x18f45bc8695076e 0xede2a583950cc6 0x24e4451c4bf0961))) (q (q (w 0x215460486eb123a 0x152c1db869b1242 0x1bcc1ca838b0cc6 0x155c22443b78cc6) (w 0x10841a983f50736 0xfdc2c084488dd7 0x173451b88790dc2 0x1c7c3f387d30dd6)) (q (w 0x18f434d86950e7a 0x1bd441981590b6a 0x1bcc21083b70072 0xe453c46eb8cc6) (w 0x244415a890c8fa7 0x1d2c49c82990506 0x1c5c1bc84690533 0xde61fd81850f96))))) (q (q (q (q (w 0x1f3c1cd849d0531 0x4dc10b87d306f2 0x1b84371835307f6 0x295c2e68af715d2) (w 0x214c60488371566 0xedc21086eb10aa 0x1bcc2da863d0072 0xa6633186f51066)) (q (w 0x32c084874711f9 0xd40198bd106ea 0x1cf412b84490002 0x16043c9874d0fda) (w 0x1cd402b87310832 0x1a5c09b82170e72 0x295c371869b0d2a 0x2b4c559875d10aa))) (q (q (w 0x20ec41b802907f6 0x176c4398c03106a 0x1bcc0ac88330532 0x18f42da86630dea) (w 0x16ec13988068067 0xa6617c88688197 0x21621a9c19d1445 0xde649580150026)) (q (w 0xa221dbcd410b99 0x1e642e784498d7e 0x35045f8449d9812 0x2b4c42945818b6e) (w 0x8c40c581f48dd7 0x2f440dd8aa68463 0x28c43d147478b6a 0x201c3d147cb8542)))) (q (q (q (w 0x20ce60485cc8fa7 0xf521d9c35f0765 0x2a2c242486988b2 0x330a511c4630186) (w 0xe6450c4a3188ca 0x17fc1eb4a79872e 0x2de65b385de954f 0x18c32d4c03894e)) (q (w 0x6945d74c9380ca 0x325e25d8492975f 0x11ac657c6d10075 0xa843d48773165a) (w 0x44007800d01c2 0x2cb45178b5e99cf 0x2e8c4384a2f88c6 0xddc1b78a2499e3))) (q (q (w 0x1f1c6a2889c9a2b 0x17cc30085ff1016 0x2276008800f001a 0x348e2ef80df19b1) (w 0x1f1a6a0c8c90b1d 0x17cc2fd801f0b02 0x3516008800f001a 0x118c06188291659)) (q (w 0x1dc43b98b6a9053 0x13446084d4b872a 0x35566aa828c9aa7 0xa2a6bac8770dc5) (w 0x1b142d5487f90fe 0x1af424246c58b5e 0x24ce4998cee9af7 0x3532545ca8b0911)))))) (q (q (q (q (w 0xdd452c828d0d7a 0x16141464d4d8346 0x16ec38945858346 0x30041e14d7d8b72) (w 0x94421c8be69aff 0x7841e185dd0c56 0x2af43ed8a3d0b9a 0x31943d187a715a6)) (q (w 0x74a5f3c5b50376 0x36062f485ef0d06 0x2a1c40385c50901 0x361633d8d2a9b07) (w 0x1b8223fc47f0519 0x93a6c1cab31b06 0x2b0a130c1c904c2 0x4cc5dd4ac38ace))) (q (q (w 0x199c57c4d87826e 0x310618f8c4095f3 0x197e32f85bd1795 0xb4017830d0529) (w 0x29060dd8a40805f 0x362638e87bf05f9 0xdaa072c0e50949 0x1eac151436b8ab2)) (q (w 0xd561aa83e29b17 0x212a6c6c3330529 0x44007800d058e 0x1416788bc9b1f) (w 0x3c0068d8f1022 0x218a6c8c8990022 0x3c006889d092a 0xbcc018802d0022)))) (q (w 0x1e8c3cb886c805b 0x2ac445280e10542 0x3c00687c704ee 0x203413b802d0022) (w 0x3c00682cf05a2 0xb3c3e381990022 0xc6c008800f001a 0x2d8502)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1008905283852263477),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(21,106663500726409),(22,616562149611065187107244269621),(23,16980025477),(25,8389533799),(29,981891382267494490),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,145140366901257),(35,145140367032329),(36,92369178460297),(37,109961364504713),(41,990910129817329860),(43,15089778950057228369924),(58,14942214005766452543494),(62,873787398823231620),(63,873794545850138756),(64,932351786366419076),(68,873800593164091450),(82,1270064574820999191),(85,126033542186047456325828627),(99,10182836931263069331474),(100,10182981046451145187346),(101,229253677752355),(106,810733705035423890),(107,954848893111279762),(114,12617996332616565317663),(115,846835010684043062270151082008),(116,10256777031044749778962),(117,123157383282747),(120,1261042532360593416),(125,819742003801809042),(126,963857191877664914),(127,127242910916704578211946521),(129,16711917713),(150,193132549993065121168972972038),(176,9445737372922416595103),(187,1297054836638056472),(188,1297089471455674396),(192,1008894837821505688),(198,10994750414719189090347),(199,128451984121095870547787811),(204,8855247895676448055337),(207,1080962877890191413),(212,94569275629730),(213,98967322140834),(214,98967590576290),(215,98967590600869),(224,10846928735012546469922),(225,10847144907794660253730),(233,819750800968704162),(234,1035927981531652258),(246,9187491980684071469264),(257,837765199746654375),(266,74960042400612920244740137),(280,1342104577746755623),(282,1342130966160039973),(299,1369121227842879528),(300,1369155862660497452),(301,1369155862660481064),(304,8781690615065019236521),(310,1080961229026328744),(332,208915598319661),(339,120960574849045),(366,1540282755446284355),(375,1531274456948449348),(392,1139522868595523716),(425,1541626553982344917482255098626052),(426,12175256455500821782597),(428,1544778657552711748),(430,18445046585771379046158618107393916932),(437,12986944727638753140767),(444,8265069193209423577184),(448,995412079304810690),(449,112163609419970),(450,116561655931074),(451,116561924366530),(452,116561924391109),(454,9777116656828877504516),(461,12027664488512367419458),(462,252562438029986288850331385860),(463,12027736550504854511682),(471,963883583378350274),(472,1035941177416278210),(473,1035945575865442501),(475,486442641329258546),(476,6937277357168033269390883992813588),(478,18790686725),(493,1391681010508718133),(500,128656686538949),(516,9445818464106941358256),(524,663631),(543,2292152470062705267505270049783812),(546,8560293671679284551816),(548,1387163115082653732),(549,12396716465226540220488),(550,12396716473473078771788),(557,1008921229322191048),(558,1080978823360118984),(559,1080987069898670284),(560,1080987069898653896),(570,123313754401981196552126482),(575,93090719587568061463805988),(588,1139534415279464532),(590,1896074820777844772),(592,3394583760616230035526),(613,1040449724912705686),(657,1947341606001797778061369811271684),(670,9335065932720770252932),(673,14832844945),(675,75264524637599770464559249),(687,1540287703517159503),(701,67708074110153092001579140),(702,140752589619345),(704,4169446090902021226537),(706,240186059988493937232780140564),(709,32154429971678521008880133346533593942607945318404),(711,12987016787982040137801),(736,1612349146650714147),(737,16710549521),(780,3121467),(783,13624737989),(792,13577312605488443662409),(796,136354877792363),(797,11437445230550361497641),(810,138554573168874),(811,4612194985665668710460),(812,131957302050973),(815,34156102471260893316792361),(845,202317723713553),(851,62266099888742817472839812),(865,237501088940082),(866,75264229467180991491211424),(868,75263934305763913543319712),(884,1531274456545697812),(885,3023205),(905,14351864145614343290884),(906,1121524964639514711),(907,14499438098204019703812),(908,1769969080590188548),(909,14647012050793696116740),(910,14794631044877875544068),(911,15089787958356128956422),(912,229256563884124),(913,1531277205727518793),(914,13208364209366475661353),(915,27808503967440405220589593),(916,3547433),(917,3615976216347537866788),(919,3252489),(920,14315015698961427202052),(921,517249969158873018266992701427225173475332),(922,14610163604140780027908),(923,14794640053176776130566),(924,14942204997467551956996),(925,130869245464505973024653331),(926,14351918195407746891782),(927,29319661174405796991385625),(928,14610172612439680614406),(929,14462598669197799194630),(930,990910129817362633),(931,4169450606046654930985),(932,233103042428978),(933,231453774987314),(934,3252501),(940,4612194985665668808784),(941,9445746397716005191833),(942,3514649),(943,3547417),(944,3186971),(945,3219739),(948,1121523315708190921),(952,235302065684530),(953,3514711),(954,3252519),(957,3449129),(958,98959737905157),(960,1035941177416278213),(961,3186987),(962,3219755),(964,1040455223880638665),(971,3416373),(972,3449141),(975,3547445),(976,2547993),(978,3449143),(981,3547447),(982,3383611),(983,3416379),(987,3547451),(989,3219773),(993,3187007),(994,193137688850243785514731831302),(995,873790697559441448),(996,3383643),(997,18740564061042717273276436),(998,3187015),(1000,3657461062055549678701799342916413853582622726),(1001,170980635459634),(1004,187475122028636),(1005,3481929),(1006,3514697),(1008,3187019),(1009,3219787),(1010,3318091),(1015,3514715),(1016,3416411),(1018,1387141674538803236),(1019,3449173),(1021,1535781355110703154),(1023,12581102844469146214425),(1025,3449175),(1027,229254751731762),(1029,1035934577795940454),(1030,873787398353469464),(1032,873797294629208116),(1034,981901275388715101),(1036,900826588974825544),(1041,3514721),(1042,1053948976305422442),(1044,232759024658444848613978161177),(1045,1582161660512826952449269436645382),(1046,14765695109),(1049,231454446207044),(1051,3449191),(1052,3615985224646304251954),(1055,14056842373115293614154),(1056,3416427),(1058,3481963),(1061,136352462291090),(1062,2271904730338006148787891343589382),(1064,7382769755),(1067,108211478923908318638039110),(1068,1008912980031717472),(1070,1860040527677186103),(1071,1135013769598091388),(1072,873798394140835894),(1073,954869784503271508),(1074,963876983758012502),(1075,1603340847884378153),(1076,72846340934460285912662152),(1077,8117540287063394943170),(1078,1387177408666705961),(1079,8781690617263169880196),(1081,495455339551440964),(1082,923340188796805266),(1087,4612172440176049930260),(1092,69521462848593782441025686),(1094,563012079788138537),(1105,1121518367436087494),(1108,16979632218),(1112,8043600154838470156311),(1116,118761551593629),(1120,93094003535885933092454441),(1123,981904030073307208),(1124,194072191795292),(1125,65289853509026811628535944),(1127,1004420374849577106),(1129,131957099831405),(1131,195720318378052),(1133,1603350194002083908),(1135,13135135749246232125508),(1137,109411956125732189210689610),(1138,1711436585461317677),(1139,1080992565643952182),(1141,1080992565643952187),(1143,8634085152667758051421),(1145,196819762864166),(1147,1711436585461309485),(1149,7969961820425911681156),(1151,1085498367583789254),(1153,1612350796187099174),(1159,927840490963058740),(1163,14832246870),(1171,981897980142665818),(1177,32643506157034130272231460),(1289,3121509),(1290,4612172457770383720516),(1291,14462598659850004201478),(1292,1582191371073917402547305542893572),(1293,2089281327771555914135819929124868),(1294,1085496718383702182),(1295,7382458423),(1296,3383607),(1297,26297272829388478740840473),(1298,1541626551262151142884897198227460),(1299,1396146124410445846),(1300,277321540198485968529253335044),(1301,14499483139698522718212),(1302,1582216129875072045039775274549252),(1303,28413151353713248679927833),(1304,12544222869319833788441),(1305,11437445230550093021225),(1306,11437373172956055093273),(1307,3481957),(1308,3984938122718229372978),(1309,1387190602403561508),(1310,3481959),(1311,2941239),(1312,33249260510068338506219561),(1313,8264952076524132671509),(1314,2089303614319446410256819423412228),(1315,29621708071789027054092296),(1316,1616814808764809224),(1317,1630363545428901930),(1318,3383659),(1319,1630371791967707210),(1320,1630365194897940522),(1321,1121518367436087446),(1322,3615976219646274076722),(1323,195720318345252),(1324,1603335349118509092),(1325,3383655),(1326,2941237),(1327,1387177408666705956),(1328,2892117),(1329,1121528813870391512),(1330,116554340130821),(1331,968391031363518614),(1332,186923084324869),(1333,1044962121573015718),(1334,108211478892380371997573199),(1335,1607829052335882248),(1336,1040449725718405270),(1337,169328347856901),(1338,188022327492687),(1339,118478235554923072574324742),(1340,17115575191167699038926681480905146372),(1341,195719982514212),(1342,13208364209366475857993),(1343,1711436584387829820),(1344,2924853),(1345,107605761522903003248869412),(1346,3800335553099242700820),(1347,3416405),(1348,33249260510082084213694514),(1349,27808430103906765209223188),(1350,27808430166957159992410132),(1351,27808430166953311500271641),(1352,1711436585461309493),(1353,2924885),(1354,1607831801718931476),(1355,3514709),(1356,1932090974889607188),(1357,136355617038435),(1358,1826878),(1359,986406529182982294),(1360,118761684983831),(1361,8519572712786697987837128723267588),(1362,1607807609510068232),(1363,75264524574546076341141640),(1364,13208364209366475923529),(1365,13577312604387119833129),(1366,1400642026651025416),(1367,136904768757976),(1368,136904768757975),(1369,3416445),(1370,1013431976378949785),(1371,13208364211565834723401),(1372,2941285),(1373,169881123831858),(1374,3481897),(1375,12544177830023884349465),(1376,186922815889413),(1377,7584014415),(1378,6510272574),(1379,12101501009351378804744),(1380,647230),(1381,990910679573176521),(1382,8523395679932774949014),(1383,1153058409979510985),(1384,9335137999109827461252),(1385,3416421),(1386,1607825203843858440),(1387,1013430327178879126),(1388,1826926),(1389,58829979639870),(1390,1153058409979633880),(1391,74961001748459372992938128),(1392,126941232931663381042520114),(1393,1071984270166909129),(1394,77380144830929271837483184),(1395,29622150960302523693850649),(1396,196820165517350),(1397,196819494158374),(1398,15705358435),(1399,196820165517382),(1400,3121493),(1401,1013430327178862740),(1402,3383639),(1403,23891599365),(1404,62128917176382),(1405,12986944727639021772880),(1406,4612100382582012002340),(1407,6912983119),(1408,7584145502),(1409,28413151353713250492006420),(1410,208915598811228),(1411,230905831366748),(1412,1715904446934171668),(1413,83566440890373),(1414,187473309761572),(1415,130857454854183),(1416,128651249950725),(1417,53332152901687),(1418,130857387474983),(1419,1564766),(1420,1085495069049020623),(1421,9445818463007429755055),(1422,77380144848956314797605033),(1423,1957982),(1424,1040449724912951449),(1425,13135613054937746448420),(1426,1071984270166843593),(1427,77379554490082916455153817),(1428,139104865747039),(1429,10330505466592283009044),(1430,12617996332616565317657),(1431,1153024870512328767),(1432,77380144830941916288123055),(1433,121510263562434),(1434,819740354534367378),(1435,71637488901824698408632452),(1436,1053934679365500968),(1437,1085495069048692899),(1438,14228742341),(1439,1013430876867567812),(1440,169881795051556),(1441,470968576149796767899684002923542193684484),(1442,1607835650211070020),(1443,3984960641266122113097),(1444,196271215050844),(1445,563009333626634308),(1446,4612172461069388390473),(1447,11363577188362316300313),(1448,1715922041267961876),(1449,9445872508945898004583),(1450,208915598762076),(1451,12618036868861838114889),(1452,1153018272368025661),(1453,3984938119419493122068),(1454,1603340847549161545),(1455,12544200348022960726041),(1456,12544200349122673680409),(1457,136351925583966),(1458,1387141124380139545),(1459,2941271),(1460,11437373169107428753433),(1461,12617964804669589348377),(1462,187473309876274),(1463,1603343596932317252),(1464,1603343596932210761),(1465,127558852591727),(1466,1067476271016558792),(1467,1711436584052023349),(1468,1544791303614152742),(1469,208915598762044),(1470,1400637077976170504),(1471,1724210337328127398455371941068804),(1472,13208332681418425950249),(1473,9335137998564702781628),(1474,1711436585126076501),(1475,1139533315634217118),(1476,3800452668132514504777),(1477,117571246064808974679588868),(1478,1477228511432826888),(1479,1603340847549096009),(1480,1153060609539055679),(1481,13577312604388260913200),(1482,13577312605488510935113),(1483,1396149973305188374),(1484,93700938151752247282163762),(1485,756684458903920679),(1486,3984960623671788322857),(1487,196271215042620),(1488,7382769751),(1489,227055728476210),(1490,62129588412503),(1491,1612347497383739462),(1492,1121517267924459668),(1493,226506643882020),(1494,3984938119419493163028),(1495,1603340848152879149),(1496,7584178270),(1497,11363577184513824161817),(1498,1044962120432017571),(1499,1071983718196240547),(1500,2810167),(1501,1531274456680013844),(1502,1657393389933281360),(1503,99136086636484344456749124),(1504,1531274456680013892),(1505,1612349146650828835),(1506,1121523315238314129),(1507,29621818855846707108134953),(1508,421967250557172199599835663569578553819140),(1509,33249260510079333622497321),(1510,16711295016),(1511,195728975347780),(1512,1603340847884443689),(1513,126038486647585534246273060),(1514,1612350796187099206),(1515,102266795630643),(1516,3121505),(1517,12617996334815924117529),(1518,3449113),(1519,3615976216347537907748),(1520,100065692786833),(1521,1711436585461702748),(1522,6308716599),(1523,42540184180869501483526750468869267464),(1524,193132549993065123368197554182),(1525,33249260510085932840009798),(1526,33249260510085932840009801),(1527,1544768760739938326),(1528,1603343596931948585),(1529,1612349146651091017),(1530,3481969),(1531,1071984270166532259),(1532,17248821393),(1533,8892375605644878651501),(1534,1891580569482674205),(1535,1040453574143418569),(1536,3449161),(1537,31133455808773400576704534),(1538,136905372786904),(1539,4612194975768520573001),(1540,3449189),(1541,29622077164319030540410921),(1542,1153058409979502793),(1543,1531274456948449353),(1544,14497259653),(1545,9335047913924214259844),(1546,5838979103),(1547,5838921759),(1548,1040435979809480854),(1549,1414163272303042586),(1550,196819964190758),(1551,8892402627797768020144),(1552,981901272838471763),(1553,7181492318),(1554,1711436585126076507),(1555,1053958868621434964),(1556,8781695130758669975636),(1557,14020088508102268952667),(1558,9445746380121671336093),(1559,62129588412507),(1560,84627131910496751762743316),(1561,28412966809694825110355993),(1562,114859537981652103437107245),(1563,1711436585461702716),(1564,195720318181444),(1565,188022595969094),(1566,1387159816480661533),(1567,11363757328498918924313),(1568,6510043167),(1569,6510010399),(1570,1396176911071592495),(1571,70126220946838673564442820),(1572,1711436584387518493),(1573,14228463700),(1574,8892398125842777112708),(1575,9445818463007429755053),(1576,77380144799411771899748512),(1577,9445818463007429746864),(1578,77379554463065167451775136),(1579,3984978655114875707442),(1580,1071983718196175011),(1581,131403384914083),(1582,1053942376752324662),(1583,12617996332615760011289),(1584,128106796474565),(1585,1153058409375523029),(1586,1396149973305188390),(1587,123159933796447),(1588,1085496718383702214),(1589,1582171564033141253508066162376710),(1590,2842965),(1591,810733705035440277),(1592,208915598368813),(1593,229255087276082),(1594,126458065084500),(1595,4058747612061388652585),(1596,1531274456545771597),(1597,1531277205324841037),(1598,1387141124380270633),(1599,136903828127798),(1600,1607814207385141268),(1601,3615944689499939160084),(1602,62129588101175),(1603,1711436584052023325),(1604,6198790602642570936341),(1605,510089935508051612032952303656),(1606,136904230830134),(1607,1008921229187940551),(1608,1711436584387567645),(1609,138554371817629),(1610,1333157302144147464),(1611,1013430876867567764),(1612,16118775923458626993603849360657924100),(1613,136901277696052),(1614,7583809583),(1615,1878054926186668085),(1616,193520556818449),(1617,1153058409308422345),(1618,1153058409308397769),(1619,484580535704268847215951552448650541056004),(1620,1121514519010205719),(1621,123875410563966681466545386598760192196612),(1622,138555176222774),(1623,1139517369225461850),(1624,12544168821175697711129),(1625,119989245278008415965200388),(1626,517287686287182389999968565154797271957508),(1627,138555176222744),(1628,1582216135013560243774555336785924),(1629,616564567795119657949796556948),(1630,1076477972109123778),(1631,170428262178838),(1632,6653437517734143567478510691098649),(1633,102762273745468080341295129),(1634,1477295581642145860),(1635,8855491107651666583633),(1636,136902620020790),(1637,15121652085187000624538223610226065412),(1638,1612347497383387177),(1639,11363464594523139973161),(1640,193520556802127),(1641,3969683747824756420785956145820899327330009092),(1642,12987070831177568460873),(1643,263406532488259866535643180935030725933675485287464964),(1644,17115392637100354808231985657279463428),(1645,128658296414302),(1646,1878054926790713394),(1647,999917878961954969),(1648,13134590733973505613865),(1649,126038486647585534246273065),(1650,136903828127768),(1651,626437860130284338632544632857),(1652,14351949740946371952644),(1653,9445818464107209818285),(1654,4665206772184756009858194104090628),(1655,1603340845535633449),(1656,209463542431794),(1657,11363577187812560371741),(1658,12101424440460393652249),(1659,12433447803443052937220),(1660,10920801280799883444249),(1661,9445746396616225063101),(1662,62266099929281262238433412),(1663,16644792444),(1664,1387155418434150429),(1665,1896069325031907378),(1666,1540282755446382614),(1667,162731278016529),(1668,16711196696),(1669,16710549528),(1670,128657222557782),(1671,1153058409308414153),(1672,1603340846676647972),(1673,136904902000664),(1674,1724175665335251888982071854546948),(1675,7971749568271073798052581579292676),(1676,1333126515751460900),(1677,16644915299),(1678,7583785007),(1679,12544177830024219893785),(1680,486442641329111076),(1681,267896813625850444935680462834872848669786570227761156),(1682,1139534415615467604),(1683,1080992568462663776),(1684,15348663965047520157746),(1685,1085498367583903945),(1686,1080992565509873716),(1687,62129319977047),(1688,1878059875398467634),(1689,128654940856372),(1690,1008921229322182856),(1691,91889283267630803605291016),(1692,7584178238),(1693,188022327492615),(1694,1139534415280119956),(1695,12765570287955625025562),(1696,37783101313559912447180873),(1697,6912925775),(1698,616564568016106728682819067954),(1699,1540278906820091926),(1700,197368914526258),(1701,255045269985471699174772064281),(1702,107597534220986440384585748),(1703,9445818437715709239456),(1704,77380144799410672119685280),(1705,136904298897541),(1706,16020111946444539477262344),(1707,107900798860221099312390203),(1708,1603350193733214249),(1709,98966449619093),(1710,162731278016519),(1711,1071983718196240559),(1712,12101392913613734617113),(1713,1711489362824749109),(1714,104575662488404121520398365),(1715,11437373171306787651609),(1716,12987016787982039982109),(1717,1896077572711030825),(1718,2810185),(1719,120960573808661),(1720,202318529044497),(1721,1544752266052026376),(1722,230905831325756),(1723,180333329285137),(1724,13577366650333440614441),(1725,1531278304836354068),(1726,1751954682080706564),(1727,1896059428487593992),(1728,72846340961471986796920994),(1729,15385147558010427162674),(1730,1085496718316462281),(1731,1531271707766530077),(1732,188185324230183448801647394820),(1733,1950088878576943126),(1734,105015508500628),(1735,1482885),(1736,15033909381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc607080c30f95 0x137445288a1101a 0x3401684c509a2 0xc6c13b8011001e) (w 0x3c006884b05e6 0x147c370402d8022 0xb46c788908f97 0xb644c88951b22)) (q (w 0x3443184d10931 0x22a224cc011001e 0x339a24cc49908ca 0x1374452880d0ac2) (w 0x44007800d098a 0x224644c831b04ee 0x1f1c33585bd1481 0x1b346a282cf1016))) (q (q (w 0x204438086cf116a 0x3c0068011005e 0x22744488cae913b 0x226418d82770932) (w 0x1266007800d0022 0xc6c13b855719cd 0x22a442f48919132 0x340078011005a)) (q (w 0x37406d835c913b 0xa842778189188a 0x28843e48ba30df6 0x11945af8a8f0fe6) (w 0x221444080210a06 0xd762a8831b04ee 0xd7443184bf1821 0x2274684889110ca)))) (q (q (q (w 0xbc4088499115a 0xb442f8899112a 0xb6006800f0022 0x44007800d1095) (w 0x1c743df402d805a 0x1b4c42f402f85fe 0xc8c06e82a086bb 0x1efe17c88e48933)) (q (w 0x462412c6d71049 0xfec3704891813e 0x1bda44cc64719de 0x55e19182a102ae) (w 0x17c244ec6710e79 0x131456b48a183a6 0x143443288ad0076 0x1b8406c80e10a2e))) (q (q (w 0x1e6451088770546 0x44007800d0f2a 0x5e46188ac8914b 0x1c74515876f142e) (w 0x6dc17d85170a3e 0x229414c887f0dc2 0x1d7444288810042 0x12643cc88770f3a)) (q (w 0x68c14687951442 0x2092010c26f0186 0xb3c3e380210c66 0xb445e82c71022) (w 0x2254007800d0022 0x2d62010c8bd1a12 0x30ca412c17104a2 0x22160dd8881872a))))) (q (q (q (q (w 0x17c03086d90a89 0x218c41686dd1aa6 0x4401688bd0042 0x1612010c00f001a) (w 0x2d04146405f8186 0x2d842b087fe80c3 0x841ae454588ca 0x44007800d005a)) (q (w 0x2bd43ae83b88043 0x288c14587950f3a 0x2cb2016c0c308c6 0xdbc38d435d8a9a) (w 0x159c1c884a28773 0x70e3ba81c28acf 0x1cea2c2c4210bb5 0x1434241473b817a))) (q (q (w 0x143437247ff88ca 0x22561b78480905b 0x2d72452c0e11a09 0x2892454c3751af6) (w 0x105c225436786ce 0x105422648ad8b1a 0x9ec2348806882b 0x22f60bd85aa916b)) (q (w 0x1bda472c5010dc1 0x2f020a5c14b029a 0x15342524a418a2e 0x158437b4b4188d6) (w 0x304622986b096b3 0x1742618c5610949 0x1bd2657c3690b72 0x1afc52c4ce78cd6)))) (q (q (q (w 0x30c2684c1a31a9a 0xcc00f4c3188d6 0xbec05f82909a8b 0x354e2b286f69a9b) (w 0x2d5a6bdc2711739 0x1b326c7c46b0ac2 0x19745874d9189b2 0xdd454a8d08961f)) (q (w 0x8415d884a952b 0x36008800f001a 0xefa007c5611761 0x460218cf5082a) (w 0x2a52010c3db14bd 0x212e23183db8186 0x36426c9c4d91945 0x9cc1464d918bfe))) (q (q (w 0x86c39a4d95833a 0x9d46c385cf0e36 0xdbc14682910d7e 0x118c24281a31b2a) (w 0x28960cd8a249b0f 0x5340834d978342 0x17720a6c0df094a 0x12926ccc1b91a32)) (q (w 0x28926cdc0df0ad2 0xd4a433ca5710ce 0x161a1a9c37706de 0xb240d44a258aae) (w 0x21bc4054d9d852a 0x29da6cfc65d0cc6 0x15445f24a77882e 0x368e09f834e9b43)))))) (q (q (q (q (q (w 0x367a6d2c5610de5 0x4f40904d9f801a 0x369e2068382827b 0xc42034c00d00d1) (w 0x345684311801a 0x2cde0068b3695a3 0x14f2626c00d1899 0x34609453d801a)) (q (w 0x21be006886e9827 0x23ea020c00d0081 0x3401f48fb801a 0x2060068080807f) (w 0x1f201ec00d0079 0x342bd407d801a 0x1fe006807e8af7 0x1a9a67ec00d19f9))) (q (q (w 0x1b2c0f4400d801a 0x26a2353c099012a 0x203231dc9df0c76 0x241c00a80170026) (w 0xa401385d49b53 0x116438785b29b57 0x36be2938c969b5b 0x36c6382826b0d75)) (q (w 0x2ffc538816b01f5 0x4c00b88609b67 0x28b26dac913002a 0x161c2c4843b025e) (w 0x1f0c398443b99aa 0xc9617982f9064a 0x17aa3e1c647171d 0x133c2d44b8f8392)))) (q (q (q (w 0x11242e84db788b2 0x31aa6dccc090f32 0x13dc27781510256 0x46413e88068257) (w 0x285c3b3871b0e32 0x49c11d87370e82 0x1bdc20f8151013e 0x31ae3f884ef1a7e)) (q (w 0x1b640ad81390241 0x11c4659413989fe 0x103c0a380689967 0x36ee25f848e9a7f) (w 0x93419880850d19 0x36fe2e388069b7b 0x215e52d8af510ad 0x1af4236846f1a45))) (q (q (w 0x215c25184a90cea 0x1cc2691ca5b15ea 0x1b84372864305ee 0x32761168c9c9b83) (w 0x5141c0801b01ad 0x263c66689b08703 0x371631686209b87 0xf5a6e3c26b0d65)) (q (w 0xa321d9c3d50766 0x124a6e4c5d10d7e 0x19a437c40d181a2 0x20045964dcb8642) (w 0x2f360dd8bcc9b9b 0x201c6e7c7a31469 0x374e13b8d489ba3 0x20026eac4c50af9))))) (q (q (q (q (w 0x145c5a64dd795a6 0x1a5437585cc9bb3 0x24fa6edc44706ea 0x1b826eec6ff0066) (w 0x18bc50a4ddf8a1a 0x18cc5a488de942b 0x378e31e8b4a9bc3 0x173a6f2c6470dc1)) (q (w 0x7941564de78c66 0x37ae0b985889bd3 0x183a2a1c52b0a85 0x37b62f885e903ca) (w 0x16bc03b807b170d 0x131404d80970a86 0x30c5d645438afa 0x1c1c2a1893a970f))) (q (q (w 0x105c21286948a87 0x2f14603891a9bdf 0x1c2449b8ddd125e 0x11942a1893f1baa) (w 0x16ac2b589270a1a 0x248c48b893b098a 0x25c03c807700f6 0x150e2a1893f0136)) (q (w 0x1a5a48bcaf514e9 0x84e32286e30426 0x19a453ac3210de9 0xbb45978a349bab) (w 0x9bc404802d0f56 0xaec48980e1165a 0x1e403b807b121e 0xb1c2318099012e)))) (q (q (q (w 0x13642d7891b0a96 0x241c04d80970206 0x24ec2a18bf90afa 0xe5469187d4805b) (w 0x147c1b88480812f 0x150e29086e486e3 0x2002597cbf90af9 0x55425247218e42)) (q (w 0x24ea6f8c6f71bbb 0xb60168b2f09ba 0x247c2be84d11275 0x249a016cbf9005a) (w 0x1bf45a9457d8daa 0x1cc2597c663126e 0x6440d44b538c82 0x24dc2f98bfa8323))) (q (q (w 0x1c842514bf98c7a 0x1c862ab84630a2e 0x18ac2ff8dd91235 0x24fc38586b70d72) (w 0x19743318b2f126e 0xb4495809b0132 0x297460e4b2f8b6a 0x9bc0d18bcd1766)) (q (w 0x243c489890b120e 0xb1c15d82cf05a2 0x2cbc03c807700f6 0x28845cc892294bb) (w 0x2ecc48d8795178a 0x244c483826f00be 0xb449582bb05a2 0xb1c4878b910346))))))) (q (q (q (q (q (q (w 0x242c03d807900ee 0x29744978701059e 0xdd461c8480965f 0x8ec07f812c9733) (w 0x2eec2c48cd106d6 0x248c2ab8ac51742 0x208c5cc891b178a 0x21dc43d8c090fee)) (q (w 0x24fc5fc85170dc2 0x22c52e892f165e 0x22e016892b118a 0x2fe462f8dd719dd) (w 0x241c1b2838b127e 0x155c48789131216 0xb441eb83d50e02 0x248c16382bb059e))) (q (q (w 0x1ec5e285f91946 0x26c04a807900ee 0x247c26a802d1256 0x30342a340958116) (w 0x155c37c40ff8e16 0x4b6016892b1246 0x36ec5f083c514cd 0xaec0968c631752)) (q (w 0x198c49f87011722 0x24bc07f89370066 0x22c48f8103012a 0x3fe00d80d4812b) (w 0x36ec16882c70706 0x40c02c805d1752 0xdae00d886a825b 0xf5e16882c701a9)))) (q (q (q (w 0x1741b5c36b0926 0x22c48f810300b2 0x9bc51a4547812a 0x30cc3538b9a90d7) (w 0x24bc03c891303aa 0x740d6c1ad0576 0x243c06a84970706 0x1e402d805900ba)) (q (w 0xe54483807b0206 0xb449585571236 0x4b403b892f1246 0x243a0eac2c709ae) (w 0xe0c24b80cd035a 0x241c0ea80190036 0x155c1ca854709ae 0x174497812d1246))) (q (q (w 0x1e403b805b00f6 0x247c081802d1256 0x16e04a891b0116 0x2642f9867b0d71) (w 0x35b462f40998136 0xaec22389130782 0x10c38a8099126e 0x25448d82cf1216)) (q (w 0x155c26b890700b6 0x12fc491802d1256 0x1c5204cc08b123e 0x2fe46a085070afa) (w 0x1c04385893f126e 0x1e403b807b0132 0x155c02d80951236 0x12fc491802d1256))))) (q (q (q (q (w 0xa8a016c08b123e 0x1b2c2f74099955a 0x38413780990362 0x68c02182bb1226) (w 0xb41c582cf1216 0x1e403b807b121e 0x241c02d80951236 0x247c25f892309ae)) (q (w 0x33ba016c2c70116 0xb41b5405b9902 0x247c081805900ba 0xb649d80950116) (w 0x19dc37a82371839 0x176403880080b3 0x173a03bc01d075d 0x42a03cc5bb030a))) (q (q (w 0x2884632407b81ba 0x145c6f1408b8f2a 0x9bc151409586ea 0x40e31e87468137) (w 0x68c6778a810fe9 0x6b62318c06825b 0x20f20eac5b51bb1 0xdae13782379b16)) (q (w 0x21fa2a3c2f30dc5 0x6c090457d85e6 0x1c563328c988d4f 0x161a3a3c01901a9) (w 0x3192462c5510a0e 0x1d7c3fe49078636 0x244e00a8cfc9217 0x4c00b801510dd)))) (q (q (q (w 0x247e592891b805a 0x5400980171015 0x2c459a480b805a 0x80e12282029247) (w 0x34f20c6c2110319 0x24c53b42118976 0x24be2de8ba69257 0x37121cec35b0739)) (q (w 0x22bc67649378b6e 0x24fe0478be89277 0x67a52ec03719b1 0xe453c419f8502) (w 0xd4e013835294cf 0x2d3253bc0271b2d 0x75c10a4a798b6a 0xc9617d8324842b))) (q (q (w 0x1a2634480870d15 0x237a345c637175d 0x9bc41448df8c22 0x1614080049053) (w 0x8520ccc1d70331 0xb448942158502 0x2ab607c84b29227 0x217a592c24b1225)) (q (w 0xb400a80170026 0x111c1ac8b5690bf 0xd66231839506ea 0xe641cb87ab1791) (w 0xe5e23188390d86 0x27a2597cd4917a9 0x205640a89cf0a1a 0x2cd601680130019)))))) (q (q (q (q (q (w 0x26ca058c0b10241 0x23044af4b4d8c7a 0x2e460d189609183 0x25844d78103131d) (w 0x33c437041039366 0x25e413b89769733 0x2e9e1ca88729737 0x2a9c1ea835f1665)) (q (w 0x16a416882cf0092 0xb42ff845909b2 0x2eee1ca892e975f 0x213246dc5b711b5) (w 0x1bcc277823b083e 0x17aa426c7c90dee 0x19ac4394bc58be6 0x1bea5e6c3951793))) (q (q (w 0x7442f54bd58636 0x2fa61ba887297c3 0x2d2a5fcc4c50961 0x18cc5fdc5b70a2e) (w 0x5f462686b69867 0x26222cec02d0b3a 0x3ac4bc4c398066 0x336622e85a89933)) (q (w 0x2fba676c6bd180d 0x34d25f7c31b04ee 0x10e43584cfd884e 0x3d403e4d358c56) (w 0x14f418886ee81eb 0x1acc358826908ae 0x180c35d4d41805a 0x13bc0a988909adb)))) (q (q (q (w 0x5fc2d8415389ea 0x22463878dc689eb 0x12c26cbc66b130d 0x1aa42d54dc58746) (w 0x58c05846a98b5a 0x375e07b82ac8163 0x1a2535c5fd14d5 0x376601685350a72)) (q (w 0x124c24b84cf0705 0x37d612581d29be7 0x3ea552caa514f5 0x5c6454df7815a) (w 0x137c0244c8b805a 0xb42fc83d1079a 0x37e63848c0c89bf 0x16b42d8840708b9))) (q (q (w 0x26640dd89f4880f 0x37f63198a789bf7 0x37fe2188435176d 0x2b7e016801715bd) (w 0x379a700c2230529 0x14bc0344de78b6e 0x3622297c02d0a66 0xb403445338436)) (q (w 0x12e016804a80d3 0xc42024c02d0091 0xb45684311805a 0x2cde0168b3695a3) (w 0x14f2626c02d1899 0xb4609453d805a 0x5e01680169827 0x52009c02d0025))))) (q (q (q (q (w 0xb40064015805a 0xb60168d3e801b 0x1a269fc3dd1459 0x16b2701c3050606) (w 0x80400a46ad8d5a 0x17ac65e85ee8403 0x381629c8c4c997b 0x3032703ca8110d9)) (q (w 0x33c0344e098e16 0xc2c1848068819f 0xc2e2fb8db08613 0x20e244ec6731139) (w 0x6940174db188c6 0x20a428b85190a2a 0xeba017ca2f1766 0x1d7c43e4e0b8852))) (q (q (w 0x38365598c2490fb 0x19409f845d0b55 0xefc20a83c29c1f 0x4c00a8864882b) (w 0x4c0204865802e 0x1ae2708c3ab075a 0x7841e082510872 0x2cd2709cabd0fb6)) (q (w 0x2cd270ac6810d06 0x17c270bc6870d0a 0x1ada155c2ab1c2a 0x15c422e4e198482) (w 0xeac2f84e1b8b66 0x1a0434180149c3b 0x72c5354e1f8be2 0x125445c80d49c43)))) (q (q (q (w 0x371625e8dc49c47 0xbcc2a3861905c5 0x4c0e88dd68c33 0x32ae0898caa9baf) (w 0x2c9a712c27f1745 0x16f45974b2788b2 0x101420585b2965f 0x35463878d509c4f)) (q (w 0x19be0dc866f0bb9 0x38a618b8319142d 0xc4a27ac70f09e9 0x1dc2189c06500ce) (w 0xe5423183bb0fba 0x281428689ea9c57 0x18b42db83b69c5b 0x287c15b89a29c5f))) (q (q (w 0x283c33086d9136e 0x36da718c6d51416 0x38d62938e338e1e 0x285271bc3f70a45) (w 0x2ec45054a158a2e 0x34e45044e39941e 0x27942ab89fa9c77 0x275c50a89fa9c7b)) (q (w 0x281250aca0d1412 0x27f271fca0b1846 0x283c4f38a0b174a 0x28041ca89c49c83) (w 0x27f46978a049c87 0x155c4fc4e4593ce 0x155c4ef4e4793c6 0x392e0198e4993ea)))))))) (q (q (q (q (q (q (q (w 0x39364f3855713f9 0x281c4f18e431791 0x336c5e4c8d31402 0x390e7228a0e99b7) (w 0x18e45044e4599b6 0x1ada727c6f50c73 0x25ba19bc33b066e 0x174446f89870346)) (q (w 0x13fa729caed1ca3 0x48472ac315153a 0xe1c72cc0651caf 0x21459e8019003a) (w 0xf142584e5b8db2 0x118c4d34e5d8792 0x37ec4b54e5f9352 0x274c2de89d09bf7))) (q (q (w 0x275423189e29cc3 0x17762de85dc9cc7 0xcfe2d4833f0b55 0x3912096c2f30259) (w 0x15b421a8dff066e 0x1b54368854b0aea 0x100c202812109fe 0x641b2838300ca)) (q (w 0x1b640438331003a 0x339c4d84403810a 0x26da722c0eb135e 0x34bc4c44e6581d6) (w 0x399e4c2897f1306 0x13fa09dc13b0241 0x37fe5db8dff085e 0x18243018e331c89)))) (q (q (q (w 0x39a601989b29c67 0x3994735c0eb135e 0xadc15d8e329cdb 0xadc7224e33855e) (w 0x37fc1578e330ada 0x21400c84930276 0x2140438331062a 0x100c1e483c50daa)) (q (w 0x13fa201c6d91cb6 0x2c5a6ffc16d02ca 0x1c3c35b4b178a96 0x19400c8e569c67) (w 0x741c38b3d1bfe 0x395e0cc898a9bff 0x1bd472386631c91 0x18b45074e498dee))) (q (q (w 0x37fa72dc8d31416 0x10c5374dff8db2 0x6472c838294df 0x100c1f48083003a) (w 0x13fc09d84929cb3 0x6420183e9162e 0x37fc0418e590792 0x1b541f44dff8daa)) (q (w 0x39660b6816509fe 0x52255c4ab075d 0x100e2018e591bfe 0x100a6ffc1a7044d) (w 0xd7c1c244038db2 0x4e42d54e6f878a 0x18341e383369ce3 0x10141c44e73849a))))) (q (q (q (q (w 0x6c43a4e75878e 0x391273bc3850712 0xc547274e458c06 0x92412685f11cf3) (w 0xcc5064e7b9cde 0x39d436386b69cfb 0x1b1e73d824d0482 0x1b8a735c2b51cd5)) (q (w 0x2dbc5074e7f91a6 0x392c7234b6f9416 0x1bdc0f68e819c82 0x13fc73b83c90962) (w 0x2a7473a8e6f167a 0x3a0e19c85b283db 0x17c473d86c703d9 0x20c73783150da2))) (q (q (w 0x28520f6c249049a 0x275c50889e508c6 0x28565eb86188d8f 0x39ee13b84630cbd) (w 0x3a0a09dc0af0275 0x1c1435b433b8676 0x39162fa8e449d07 0x3952742c0eb134d)) (q (w 0x1a3c19b4e55967a 0x3a261578e449d0f 0x3a1c21b86a10b52 0x1a8619883150bea) (w 0x5c0098875070d 0x1a8419d86c690eb 0xcee27e84b102ca 0xcec2ff85f90d11)))) (q (q (q (w 0x39dc1e48875086e 0xd9472a816509fa 0x7b473a8e6f167a 0x6ec48141ed8da2) (w 0x13f62fd88a08677 0x7b20d5c1ab044d 0x101422d41ed8db2 0x19ac50246a1878e)) (q (w 0x17c472748759416 0x3ac4da48a186be 0x395635083369207 0x38cc20288a10705) (w 0x21c18a8e5509a2 0xf241208249049a 0x7b4041813b0926 0x22861af83ae8483))) (q (q (w 0xb0c4da8a151315 0x4443078e3111a6 0x4ec24986cb0792 0x17c250ac3e909fe) (w 0xcb450a48a19142 0x20c1f484ff0482 0x9060f68315010e 0x228250ac0851cb1)) (q (w 0x2c5c12048a18bea 0x26cc2be89888483 0x384415584b89c63 0x3dc1d480408557) (w 0xea625984b1166a 0xf2472cc2b70c19 0xaae19682ab0752 0x3912745c2b909c5)))))) (q (q (q (q (q (w 0xd8430f8081019a 0x391609d84ff07d2 0x391424983c91d15 0xaec50a83150556) (w 0x5c00988fa8557 0xc5454e82aa9c8b 0x3952155c1ed0806 0xaac1988087049a)) (q (w 0x114c48d42ab942a 0x1a0471946a38d46 0x16bc09c833d0026 0x187c72c870f0d46) (w 0xcb43878a151b6e 0x2a740f682ab0576 0x4ec24942ab862a 0x2a7633586fa8d47))) (q (q (w 0x280c5e6c6331799 0x282450889c713ca 0x90612083309cab 0x2612155ca150556) (w 0xadc3074d979b2e 0x1a8e35184fe9cb3 0x26ca745c2af1205 0x26c44d489ad174a)) (q (w 0x187c2fe8e8a9d1b 0x39661e48e589d1f 0x1a8a747ce8f0d46 0x17e430f8e918d96) (w 0x181a747ca151d1e 0x39241d483c9097e 0xcb450a83151d1e 0xfa4213833e8753)))) (q (q (q (w 0xaec72c8a150d46 0x2e444bc433f8752 0xcfe58b833e8753 0x90272cc2cf0c15) (w 0x285420182ab067e 0x7b636c86d103da 0x397c4d48b2d128d 0xaae1de88868483)) (q (w 0x259a19fc3951ac1 0x26321dec9950c76 0x100e4db89750332 0x25ca31dc0b109fd) (w 0x246a50ac9b51cae 0x370c4b04e578d1a 0x9c430c4dc3935e 0x257473d89848c33))) (q (q (w 0x25e44bb898712fa 0x197c4d94e7b9312 0x397c4c789af12c2 0x3a3e5eb819f1362) (w 0x39ee7478e7b12fd 0x268c5028ccd12e9 0xcfc4aa4e8f9416 0x270c4b789ff13c2)) (q (w 0x284473e8a02867f 0x7b636a81ec9cfb 0x17c41c486031ce5 0x102c1268e6f0492) (w 0x396c5a54e7383da 0x2bb41b285011ce6 0x93473782490be2 0x2d2a739ca1103da))))) (q (q (q (q (w 0x3a4e72d8b4b95da 0x209c52d832d1d1d 0x17fc3028e9316de 0x9242f88aed1ce6) (w 0x39bc1b28501049a 0x2dbe0f6840b0712 0xcdc739c65d0de9 0xcbc0e94337862a)) (q (w 0x10dc2f880171d1f 0x2d2c2fe86f50cba 0x7418a83371cb6 0x16c219bc5011422) (w 0x390400b815f0e1a 0x17e43448e93086e 0x12c45b783370bfe 0x2ccc1c483c90a02))) (q (q (w 0x102c59e8e6f1cea 0x57e58b836503da 0x2a5c4eb8bc113c9 0x9a47414337905e) (w 0x57e368815e962f 0x2dbe5088de31419 0x390a737c70b19d5 0x39bc5a5ce5b1696)) (q (w 0x92435085f11cf2 0x14041b28087049a 0x12c4298852f0a4e 0x102c630815f0916) (w 0x3a3c2f8408783da 0x39e421b891b0bee 0x391a124c3151ce6 0xc5437b82491c76)))) (q (q (q (w 0x3a2c2fb8e4e8493 0x1a8423080850662 0x187c1c1801d0492 0x12c42938087062a) (w 0x102c630815f0916 0xc54744424983da 0xcc40428e869237 0x149c04385f51236)) (q (w 0x57c12483c703da 0x17c40d3803e9237 0x5a40b28d8d0166 0x3ac74583311b7a) (w 0x246c7248e8d0bfa 0x149c18a824906f6 0x122c258852f091a 0x7b42058c6102be))) (q (q (w 0x37844db40b3810e 0x6aa0b2c0eb1362 0x180413482c70666 0x36f427e4169840e) (w 0x740b48b4b0576 0x149c28083650706 0x122c25885310a5e 0x7b42058c6102be)) (q (w 0x592043c0b3010e 0x21c30285f9058e 0x149c28083650166 0x21e0f6815f0a62) (w 0x21a059c24d1c31 0x12c2043c1ed09f2 0xf2420583890916 0x1b54043415f8962))))))) (q (q (q (q (q (q (w 0x26a40708946810f 0x5140a3829482cb 0x5a61388b6c828f 0x35e14a82b301ad) (w 0x7b64d3819f12f9 0x9264ec846313cd 0x262a198c52d00d1 0x2202199c9b516ee)) (q (w 0x26a44a381bb0aae 0x25844bc89a5135e 0x256a440c9ad131e 0x279c4c689a310d6) (w 0x2d2e30183829237 0x2dbe50485b716dd 0x21a6c6c5ff0705 0x19ac50340878db2))) (q (q (w 0x19844ff4dbd9402 0xfa26decdbd0cc6 0x149c5994de1810a 0x39260d1898c9c33) (w 0x26d44d0831b1c9d 0x4a737c5f71c9f 0x74401f8437023e 0x183460c85e70bca)) (q (w 0x101405882ad03ca 0x187c1c184ff00ca 0x16ac0ad86a2823f 0xabc72741e589fe) (w 0x17d430184379206 0x47c3018e8a8bcf 0x267462e88d69cf3 0x3a2646d89b09d0f)))) (q (q (q (w 0x27944fd8b131341 0x3a3e2598e8b936a 0xbdc62280351459 0x32fc0ab8c351592) (w 0x9dc18d8c1b143e 0x10c56a88d6986b 0x25cc50889590c66 0x12e41c58a09138e)) (q (w 0x3a3c48182c509c6 0x19ac50f4c4586ca 0x26dc5028a0b1346 0x2c47378c449d1f) (w 0x187c1c184ff00ca 0x17d47274c459cf2 0x16a2622ce79188a 0x2822737c3c9078e))) (q (q (w 0x30d44d048db91b6 0x21e46bb88bb136a 0x28dc51087ad0fba 0x284446d8827105e) (w 0x47c27f83eb0222 0x1c3c737861f0706 0x47e0438365188a 0xe0c5a585f5086d)) (q (w 0x47e08f840b1c32 0x73c60c84af1c3d 0x15d42bb8dd711f6 0x233c60c857a886f) (w 0x10dc48180d1019a 0xfa21bc4f90926 0x12b46eb82ad1832 0x240a2bdc5750aee))))) (q (q (q (q (w 0x10dc2bd84e30566 0xc6c74442b3870a 0xc6c4d144379d0e 0xacc5b144e3936e) (w 0x352159c54b0c1a 0xec425a80f70562 0x12b427c84930aea 0x393c6f482bd1caa)) (q (w 0xe1403282b30bee 0x21c2f383650706 0x74445042b1823e 0x244c15642b38d06) (w 0x361598013001a 0x641028b1f049d 0x98c0e382bd119e 0x18342a58de9166a))) (q (q (w 0x15ac2b6856f001a 0x1a0c1328e32801b 0x8162a58b62838f 0x812127c4e30df1) (w 0x21c1c18067001a 0x280a006c11f0562 0x152c102ca091846 0x3608f800d0bea)) (q (w 0x3208fc31b1325 0x2f5c5cd400d8da2 0xac609d829484c7 0xace25a80ad11f5) (w 0x36b2256c2f305cd 0x1b54006457b82f6 0x13fc2ba86c6801b 0x21bc0908c59002a)))) (q (q (q (w 0x21dc60484368df3 0x152c71c86f70dc6 0xbb415786c71cba 0x396c1b281a9052a) (w 0x3972450c0670c1e 0x6437c86c70aee 0x2cf459983651142 0x183c1e2838700ca)) (q (w 0x23ac74646f98c12 0x13fc2ba854b1143 0x1b1a46dc13b002a 0x2d2e1b288eb9cba) (w 0x2d2c2a585771141 0x21bc0e78c5911b6 0xf142f88b3d1666 0x6415986c69143))) (q (q (w 0x18241b286f91142 0x1b1e30783c50792 0xd1614a834519f5 0x39c42b7856d0029) (w 0x2d8a37cc86f18b2 0x15bc2b68e5703a2 0x2bc27f88a18a96 0xf2436383450df2)) (q (w 0x64459e8b33078e 0x182430783c50be2 0x3a32057c38700ce 0xd342d5419181d6) (w 0xf1c1e483459cde 0x2be0578a14869b 0x197456c8b4b0c1d 0x2b641a64387815e)))))) (q (q (q (q (q (w 0x1974599860f070e 0x2edc43740af815e 0x3f46f084fe870f 0xe1c2f282ad0162) (w 0x34406980cd1d16 0x14045b740b18926 0x18241b28e5d0162 0x2bc30783c50792)) (q (w 0x1b1e6d98e8a8163 0x1a3401e829318b5 0xe1c2f28435055a 0x124c06880cd0d8e) (w 0xf2430480b109f2 0x2c6057860f078a 0xf2437c84fb0689 0xfa2149c3c7078a))) (q (q (w 0x69c0ca4345885e 0x15b4346824700fe 0xa4c2f2834503ca 0x2bcc06980cd00d2) (w 0xf2430480b11c32 0x183c057837f078e 0x18c08780d48163 0xacc62c8c5b035e)) (q (w 0x13e459a8493015a 0x397425a85770aea 0xf141e486090322 0x2c605880af0c1e) (w 0x182430788a10699 0x2b408788ce81ab 0x152c2b58b63055a 0x3542f8834503ca)))) (q (q (q (w 0x18240588e1915e6 0x183c1e383c50792 0x2be0068087015e 0x1bca058c463076d) (w 0xcc4cf40d59b7a 0x268418d8e3a832b 0xadc0d3c9b5141a 0xa4e2b584b0835f)) (q (w 0x3600681af015d 0x3512057ca130a8d 0x4c42f880b002a 0x26bc5f2899a835f) (w 0x267c5f289b2868b 0x27d21a6c3450cc6 0x1b5400643878a2e 0x26c45d889b2801b))) (q (q (w 0x10be37b88e70636 0x263a27dc0ad0079 0x9dc4d042418482 0x36368800c8bcb) (w 0x18264ee85171395 0x16aa0a1c1431b45 0x266a363c3c9078e 0x2e0237cc99116ae)) (q (w 0x8cc0fb486f872a 0x254a0fbc2e705c6 0xd3a171c9df165a 0x56c2d741e783ce) (w 0xd361a686f282b7 0x56e2b7815b09fd 0x26b20b1c16309fd 0x155c4ca48a19742))))) (q (q (q (q (w 0x58e0b58162919f 0x269a46dc70f02b5 0x2b664db89ad0a2e 0x2cd64d8819f130d) (w 0x2cf64d9819f1311 0xec25a5c62f0d2d 0x29044e94b9b8862 0x290650589e113ee)) (q (w 0x283c4fe8bbf1391 0x28125dbca0513ce 0x145c4fc4387870e 0x18244f34bbf941e) (w 0x2f5e1c389d08c13 0x12ca081c10312f1 0x10ac351463b8c76 0x12d2215c45d010a))) (q (q (w 0x15dc2ba8df70762 0x16a421383e88763 0xec427f43e989fe 0x198c50f43b19ab6) (w 0x26244c28977084f 0x109c4d14575833e 0x109e4db8a05141e 0x322bbc54b085d)) (q (w 0x15d40814c19858e 0x109e15d8103884e 0xe142fc86050bfe 0x109a1c2cc19001a) (w 0x396400686051832 0xc6c4604427801a 0x20c452d879f1b86 0x93c37d8437104e)))) (q (q (q (w 0xaec1a58e330cba 0x16cc2a586d5058e 0x363438484050b52 0x38641b284270c02) (w 0x3066006838509a2 0x152c61ac2bb085d 0xe0c20286d503ca 0x30642fc85f30c3e)) (q (w 0x341c28e1909a2 0x20403e81ae9833 0x392c66d41af80fe 0x2202622ce431792) (w 0xb441d8888181d6 0xb1c36584930576 0x18046c6861f0816 0x341c284270bfe))) (q (q (w 0x58c07e43b19832 0x356c2bb84fe884f 0x124c36a82bb05a2 0xe0c20582c70d96) (w 0xec42fc85f30c3e 0xe16368800d070a 0x275c508851713f5 0x237a1d8c5d1066e)) (q (w 0x145c4e94577973e 0x25bc04b833e973f 0x270c4ff88b312aa 0xe1204bc93111ea) (w 0x19845074c198db2 0x336e724897498b3 0x15de50485771421 0x27844fb8d2f140d))))))))) (q (q (q (q (q (q (q (q (w 0x18cc0ea4cfb93fe 0x36362318b569a8b 0x272c4dc8bcd13a1 0x2ec45064bcd93b2) (w 0x68c4b24da39412 0x19846ed4db392fa 0xadc5b14dd78b6e 0x381c4c54de18c1a)) (q (w 0x2d8c31982af11ae 0x26d45088a0912e6 0x1a0c6af8b629c0f 0x2d8e2a5856d002e) (w 0x2da64c98b691295 0x152c1af8b631bc1 0x2d8e60c86d90ade 0x2c9407e82ad1c9d))) (q (q (w 0x9946d686b702fe 0x15bc2b5856d0e1e 0x2d8c1e483c70bea 0x21c2b6856f002e) (w 0x306436c86d50036 0xf1e2a58de081fb 0xf1c2fb854b1c0d 0xf1e36c86d506ca)) (q (w 0x3f41e386d50bcd 0x118c4f240fd8db2 0x2c7c2f843c793ae 0x3f42a58da2963f) (w 0x16ba07ec6d10daa 0x2d8e387834f0d5e 0x13fc36c8139027a 0x58c6f48e4e9bc3)))) (q (q (q (w 0x1ab42d54e078c1a 0x18cc10a86188d5b 0x284450489731316 0x2d8c2028309136a) (w 0x17dc27f811111b6 0x1b640438de11c0e 0xd8409c86d10daa 0xf2407e8c190036)) (q (w 0xd8407e81390d5a 0xac2088cc190036 0xadc07d42b1827a 0x124c72a84b90982) (w 0xf261b2813b1cee 0xf240b18a9f1ca9 0xd9436884ff0c1a 0x6a415889028793))) (q (q (w 0x3a2a158c12100c6 0x2a7c260c903055e 0xf242fb82b102c6 0x1b6427f801b06be) (w 0x179c1b0801d0daa 0x3f436a86d90222 0x37a40d341119832 0x36bc24984d3084e)) (q (w 0x69e307813b1cee 0x20c3468ded0c0d 0x6c1af81a7010a 0xd8427f86d50db2) (w 0x6c1b081390d8e 0xac671e8da2834f 0x79a1e4c5b71415 0xac425c8163027a))))) (q (q (q (q (w 0x6c09c835f0c1e 0x1c4427f86d50db2 0x79e1b086d1034e 0x69c0f3837b11d5) (w 0x3f436a86d10222 0x3f660c808706ca 0x259c4ef8ccd1329 0x1f7419f8bcd08c6)) (q (w 0x209c4178a5b1746 0xf5a088caed1ca2 0x124c2d986af0286 0x4420a1c70909a2) (w 0x16ca088ce8f04c6 0x1c240a18e750d96 0x124c09f83d68287 0xaec08841a78036))) (q (q (w 0x16640d3817f058e 0x17fc00d83650286 0x1b642f9856b0c02 0x306436a808701fa) (w 0x308c4d740878da2 0xb1c36a80eb1362 0x35144d341118a96 0x26c44d289af135a)) (q (w 0xaec1638e8f01d6 0x17cc30081108287 0x21e07e80870db2 0x2552088c265069d) (w 0x27844c389d31096 0x25ba0d3c9c312de 0x261a0f3c8d719de 0x3520f3c1e711ae)))) (q (q (q (w 0xac61af801d09fa 0x27da19fc5fb1889 0x375c4fe43d7973e 0x109e50589c913b2) (w 0x25d44fe805f12b5 0x13f22ccc9c913b2 0x235c52045e78576 0x1b8c43b8c090fee)) (q (w 0x19c0d480d705da 0x396c1c4819100ca 0x39aa06bc3651c82 0x6c15880d70bf2) (w 0x20ca06bce41003a 0x109c50742b195da 0x30d407e44279cb6 0x1b64043854b0daa))) (q (q (w 0x356c3658492810f 0x342303c2d1058e 0x181c27f40d189ae 0x1c240ad460786c2) (w 0x16662cc898c82b7 0x17fc30085f30285 0x181c73b8e7502b6 0xd8436c84ff0bfe)) (q (w 0x134421585aa8287 0x20c34685e682b7 0x179e3058e91010a 0x4ec09e80631b39) (w 0xcfc2f340638242 0xdec451837d02b6 0x6c09c835f06ca 0x50c1b0801d0db2)))))) (q (q (q (q (q (w 0x4e473a86c48243 0x64415a84fc8273 0x3a0406a413b8c16 0x1a3454f813b0bf6) (w 0x39dc042808302c6 0x18c04180d68277 0x39743448e6d1d02 0x4e409d86050bf2)) (q (w 0x13fc36c81430242 0x3f436a86d1010e 0x6c00e836106be 0x21e27c80639832) (w 0x28444da82f30aed 0x284c6f340d79316 0x4862ff838881fb 0x89a09cc5f90711))) (q (q (w 0x395209dc2691c06 0x1b5436c800d06f6 0x36031853106ca 0x4f6020803d096d) (w 0x102c0068c610961 0x36031848b010e 0xaec16882c71101 0x180463088a30db2)) (q (w 0x149c043840b0bfe 0x31120a1c00d00c6 0x1b5436c838506f6 0xd940a18c611146) (w 0x149c29880870816 0x264a006c00d00c6 0xd3a0a1c9650376 0x6ec2ee415b8b4e)))) (q (q (q (w 0x259c4ef89e1132a 0x168c6a78068867f 0x394a1b0c52d0b4a 0x10da1beca11066e) (w 0xcdc1be8e73055e 0x14b4387806919d6 0x284430186d91cea 0x102c04383891cba)) (q (w 0x3436a80630a02 0x65c0a3433786ca 0xcdc2a489030762 0x21c72e86d906ca) (w 0xe2430186d515da 0x39f400680630816 0xaec1638e7a828f 0x181409086d90daa))) (q (q (w 0x102c1c481471cba 0x1b44043800d00c6 0xe242fa8b6e801b 0x17dc260412186ca) (w 0x57c090852716de 0x1b5436c838506be 0x18c205850106ca 0x486368800d010e)) (q (w 0x1b5436c82c70321 0x4e463085271146 0x3409085f30bf6 0x18e031840b010e) (w 0x21e501892f1411 0x962090c66b17d5 0x1b9209cc73d0f1a 0x149c247414785f2))))) (q (q (q (q (w 0x446194811082bf 0xcc20c8c4c709e9 0x4c56f43318a52 0x16a41a485aa866f) (w 0xdf63f187428693 0xefc1e083f50899 0xbcc13882e0870b 0x1c7c3f683848713)) (q (w 0x148428f8730870b 0x26bc33589b08763 0x12de25e84b08917 0x334a260c1a31bcd) (w 0x152c25b44f58cea 0x20d449786f30716 0x149c6db44f98cd6 0x116426185a889fb))) (q (q (w 0x152618386ee8a63 0x1c3c2bbc17f164d 0xd5620e83548b47 0x17322eec6d11409) (w 0x322f3c3770c8e 0x57a006c365179e 0x146c6f2415f899e 0x150e17d85428c0f)) (q (w 0x307230cc3ff0b99 0xd3a344c1b90cee 0x19fc13283290b3a 0x1ab62908c868d1b) (w 0x32e2362c7e70895 0x32e437b46c79922 0x66c0f1471195fe 0x22060098c8a9067)))) (q (q (q (w 0x2e120fec1fd1bfd 0x191c2f388db9426 0x356432488da91d7 0x19d41cc85da91b7) (w 0xdbc29088668733 0x22d446f85e716aa 0x333441a8ad31566 0x2682481c6330b6a)) (q (w 0x280c5048903055e 0x290645d88fd1272 0x29044c580af17a1 0x25cc50186d9136a) (w 0x275c5088a090c66 0x2d5455984f8815f 0x38d471e80530a02 0x2bc029c54b1412))) (q (q (w 0x183450886d5040a 0x13e636880631406 0x38f402983c5096d 0x8142a580af09fa) (w 0x280c3068a110daa 0x14e36884f90d4a 0x122424080c516fd 0x1a2c5098298815f)) (q (w 0x10841be83e2878b 0x211404386210dea 0xda443b8879106e 0x26d406b854706e6) (w 0x19ac161898b0db2 0x16d436a8a090c66 0x24e450189c71422 0x14c30184e511fa))))))) (q (q (q (q (q (q (w 0x21e63886c680a7 0x7da06bc2870909 0xe5462f437d833a 0x24841ca83c0896f) (w 0x21a27cc093011a 0x13f65698ab30f86 0x162407381751971 0x200440e875319aa)) (q (w 0x310433b84fd0e6e 0x2bfc37986f717ca 0x14bc10483950b6a 0x308c4e140e78a02) (w 0x14c36a82048413 0x24c047858c80a7 0x26ec2ab89be840b 0x26b4138898289fb))) (q (q (w 0x26a4138897e8a5f 0xc6c15b89a08b1b 0x38f45c489e48d4b 0x14e36880528d8f) (w 0x2b4c3cb8a83100d 0x380c194834e8ea7 0xde600b83789483 0xc3e329830f0ddd)) (q (w 0x1676132867f0b39 0x20d2541c2711745 0x16d40d18ccd0ea6 0x5b40b04a9f84de) (w 0x33a4712871282c3 0x2c9e05180c895bf 0x2d8e4f1803313cd 0x2dbe4ea803313b1)))) (q (q (q (w 0x149602b88170a49 0x36f240bcb01141d 0xcc4fc4b7f8daa 0x1b440298e7c973f) (w 0x2f3605e835280a7 0x16ba5e7c0ed0079 0xf5c5054beb82fa 0x24b427c89189833)) (q (w 0x9dc1798b9c89f3 0x268c231885c986b 0x21764db89d913ce 0x2612471c5bd11c5) (w 0xfec30c4c458b6a 0x25dc5af89448c33 0x28d44aa4c879326 0x340c4f24c8b93c2))) (q (q (w 0x2f360628bcc99a7 0x340e13b8d491701 0x2c2522ca4515d5 0x266c319837504ee) (w 0x35164e889df1382 0x281209ac1350a49 0x2bb44d789ff1a8a 0x351633589d28a4b)) (q (w 0x27826a7c66b1385 0x340c4ce4d9d8cd6 0x19ac231839512de 0x122e6a28d4f0916) (w 0x26442318dd31999 0x258c4e189b9134a 0x2bb424586f49a07 0x4d609a84849b47))))) (q (q (q (q (w 0xdd408fc11f134d 0x2aa441a8ad3086e 0x368c2458d0309c6 0x149221bc2bb15da) (w 0xfa221bc4370576 0x124c163848f1ab6 0xfa629384d105a2 0x18042ff849b086d)) (q (w 0x3ea21bc05307d2 0x1f9c226448b8036 0xfb667a8adf07da 0xdd419f8ab911bd) (w 0x279c4f089cb1b3a 0x18cc61a433f9376 0x274c4c9896512fa 0x32fc4604525934e))) (q (q (w 0x296c510879f1b86 0x394a554c8271062 0x2a7c4bd4adf86ea 0x2b7c4b189c31322) (w 0x2632554c5251552 0x27644ba89a3153e 0x2b5c06c8aa91416 0x17fc19f84c5058e)) (q (w 0x10dc02983e90c02 0x261219fc0530576 0x18cc1638375025a 0x27fc4e889c1140a) (w 0xfa419f89af12da 0x4b602986010bfe 0x4d654381351781 0x273c4e58d451741)))) (q (q (q (w 0x21dc30486e0867f 0x18cc33582b1174e 0x30642ab8b888563 0xdd415889e113ee) (w 0x353c27e86f28563 0xac619f82b107d3 0x269c19fc2c701d5 0x26b41f68950886f)) (q (w 0x13340c5896b1156 0x23cc5278623170a 0x29343ee88790962 0xe2c1c9838f14b6) (w 0x209c4178a370072 0x18cc33588df17d2 0xc6c5f3403986ea 0xcfc4d8418b8086))) (q (q (w 0x2bb4348803907db 0x4b42ff82b1086e 0x332201cc0530c02 0x237448c89c31206) (w 0x10dc01c89631136 0x14c300812d0bfe 0x268c0c58cb68073 0x27241ba89750576)) (q (w 0x17fc01c89b713b2 0x2fea01cc0530c02 0x2704502863306ea 0xe44fa89ff13a2) (w 0xe609680530bfe 0xd9455988e51b75 0x19ac4978873106a 0x228c1c583ed0c66)))))) (q (q (q (q (q (w 0xcfc45089a88563 0x180409680390562 0x2b121f6c66b00a6 0x348c1b98871010e) (w 0x23d44598955012e 0x155c1ca896f1262 0x39c07580d113c2 0x27844fb855715fe)) (q (w 0x26c445988f51262 0xe415883e907da 0x14c2ff8601025a 0x268c15a80ea812f) (w 0x24bc41e87ab197e 0x294c45180d90716 0xad468b898c81a3 0xefc563874306e6))) (q (q (w 0x1e543ea80430df6 0xe54160885712b6 0x34472689e7049e 0x27244ba89fd10ea) (w 0x282c45f8901127a 0x18042ff8097136e 0xe601c812d00a6 0x4b401c833f135d)) (q (w 0x14c38580530c02 0x25e1ba818a8073 0x2fc098849f020d 0x148c6918ba30eba) (w 0x192432387950f3a 0xbcc5ce87f50042 0x25f46d9894b04e2 0x227c48e88e112ca)))) (q (q (q (w 0x209c52c40d18b6a 0x41e0d180e79746 0x2e2201cc6d50071 0xcc5df89c51c8e) (w 0x1c52096cb6316de 0x29642e68bf30432 0x1f5c3ea8ad314b6 0x2edc25085550ab2)) (q (w 0xdd41ca844706b2 0x24f448088bf1392 0x279c23185b5141e 0xb1c029413193fa) (w 0x27141ba8bc8849f 0x4d2158c03316de 0x2e9c41a86410c7e 0x4d6231837517e6))) (q (q (w 0x2dbc4e281d513f1 0x134424743598066 0x4c44ec43e98a4e 0x198c09a412d825a) (w 0x283c4ec89c913ce 0x283a098c8bf127a 0xd6421343ed8cc6 0xfb409a43599cb6)) (q (w 0x24f450789c913ce 0xcc7314135917e 0x2cf40198402884f 0x1cf221bc039049e) (w 0x32e439886fb0ad2 0x1a241cc8cf319c2 0x2e8c41a879f104e 0x16d42318c9f0d86))))) (q (q (q (q (w 0x279c66d83ed04e2 0x24f450789d912ea 0x12864db88bf1202 0x181401c86d506b1) (w 0x4c227ec053086e 0xfb45f441318562 0x4c2158c9d91392 0x1394096857f0daa)) (q (w 0x14c21b86050072 0x27146de8be8825b 0x396c158803313aa 0x13f45fc86d50716) (w 0x10dc3028039025a 0x36f455b412d80a6 0x20dc01989e3138a 0x33ec733854710ee))) (q (q (w 0x195472d806307d2 0x93c01c8e690daa 0xfa2098c053025a 0x34bc56989fd001a) (w 0x16d41ca8aef106a 0x4c450789c913ce 0x36029812d0072 0x57c03186d50ca9)) (q (w 0x57e3028e6d0263 0x4b41278039001a 0xb4c711400d80a6 0x19540318495015a) (w 0x93c01c860b0daa 0x4b40068a53097e 0x93c01c815f00a6 0x2702006c053025a)))) (q (q (q (w 0x30245b8819f0c0a 0x28041798c3710ee 0x93c4c286d513fe 0x27444d7803900a6) (w 0x792096c00d140a 0x187c031840d0856 0x149c26883e90262 0x111c5bf86948263)) (q (w 0x181443c89c117ea 0x93c4c2819f0a8e 0x14c31e813113ea 0x28140968a01135e) (w 0x1caa006c039001a 0x251c1ba805f0d82 0x25844d283a9135a 0x16d40758c99134e))) (q (q (w 0x4b65b684808073 0x32098c0eb135d 0x18b44c3400d8da2 0x7961ba812c82bf) (w 0x268c72685b5072d 0x98c45f8901127a 0x251a127c9e709c6 0x397c4bc83a9151e)) (q (w 0xac61318e8501d6 0x792215c2f3178d 0x25c4ad44378b6a 0x13f64d189751392) (w 0x34d22aac6d51361 0x2fcc71585cd0cba 0x16d43a48a3706ea 0x145c158460988c6)))))))) (q (q (q (q (q (q (q (w 0xe2127ce85049e 0x3a1426485990a2e 0xe6131824f0d9a 0x37ec436831b0115) (w 0x26b44c1896b1332 0xb44098803913fa 0x1c2c16382cf0576 0x33b404a4039801a)) (q (w 0xb1c1678e6c8117 0x27f45cf89f4812b 0xe601c8094849f 0x118c158cd490c11) (w 0x16662da8949129a 0xe645758c171435 0x201c51e846d08de 0x1c562da87a30f4e))) (q (q (w 0x26e44e5839501a1 0x151c2e5828e81a3 0x1fcc4388795157e 0xbcc13884631746) (w 0x2f1c4b347438186 0xb3c36a852490af 0x21d64e882bb058e 0x20d451a86091321)) (q (w 0x118c2da88070f46 0x238626286cc9143 0x25b44a9884b1381 0x25ea472c9df130a) (w 0x182471489631a2e 0x230427c8d3b14da 0x20d445085e715ee 0x209c3ca87d51002)))) (q (q (q (w 0x118c5d188070b32 0x10ac4b345998b6a 0x16d42cc89bb12fe 0x16661ed89a48857) (w 0x25e4304c961128e 0x98c472842b1cbe 0xb1c16782d11562 0x1c2443a82bb175e)) (q (w 0x2742215c039001a 0xb3c081487596de 0x40e15d842b058e 0x10ae13b82f31445) (w 0xac623185b50561 0x12844ba879518f9 0xb1c167885d131a 0x16d44db8baf0576))) (q (q (w 0x9dc65644a18e1a 0x12844e481350562 0x3427289e70e1a 0x28144db80390afe) (w 0xe4558810313b2 0x2c4c4c94039801a 0x2bc45b04103939e 0x4d65eb895316ee)) (q (w 0x116a250c46f1715 0x376a42ec6bb18a6 0x17c4b848a18c5a 0x23964c48957138a) (w 0x201a171c2e31335 0x22844e0490395da 0x22864fa8a0113fe 0x308a01cc6d10071))))) (q (q (q (q (w 0x33c45bb4a238aae 0x33fc536c2710a2e 0x2aa64fd89e508c6 0xe02016c2250059) (w 0x10c42554381891a 0xd561f783548957 0x12b2187c705061d 0x194c58b44ad84e2)) (q (w 0x1cee234873a95bf 0x35022bec2710af9 0x140c57d4aef8e1e 0x19be2de866e95f7) (w 0x167209dc0670275 0xa040cc459d8b3e 0x167e3858bae8333 0xd820a2c1451c1d))) (q (q (w 0x24409c43618a52 0x219e6d588668273 0x10ea58bc671194d 0x2b046c3443b9942) (w 0x2dfe0128c6a9583 0x1cea5c4cca11969 0x15fc002473b84ea 0xc613780309717)) (q (w 0x1cca5cfc8f71b81 0x11945bf47338ce6 0x31428c848296ff 0x275c55489b4975f) (w 0x280c2da80391553 0x2d3c4ac4bb78072 0x1c3c15889c70aee 0x27942318ba30f2a)))) (q (q (q (w 0x28441798e7d13ae 0x1d222bbc2711406 0x1b442bb4bbf908a 0x2edc01c89b5001a) (w 0x15de1a586ba801b 0xe450185b50019 0x2ede00a8862801b 0x4c00b80151031)) (q (w 0x4c00b8bb69793 0x2f9e15f80ea976f 0x29b2081c9cb0206 0xe5c4d14a6d88c6) (w 0x22fc49e890109c6 0x20a21cbc27114da 0x25444fe899905e6 0x2f944ca4397872e))) (q (q (w 0x152c08182bb072e 0x40e16882810da2 0x28bc1cbc2bb131d 0x240416889469203) (w 0x40c4d489a715b2 0x40e00686d10a96 0x1b441c38b891409 0x207443b8a97175e)) (q (w 0x9c464f874b0ee2 0x22bc4ef89af08c6 0x40c47889f513a2 0x1aca081c00d0a96) (w 0x4d21c3c6b916ea 0xa04502813105a6 0x16d44ef89d1135e 0x2c6a081c1030da2)))))) (q (q (q (q (q (w 0x4c638485ff08b2 0xb3c33f82bb0a49 0x4d613285ff183e 0xb442bf82cf01a1) (w 0x27645b784e5026a 0x15dc6d640d1976e 0x4d638684d908b2 0x246444d88dd0e21)) (q (w 0x140428f862b026a 0x2ddc2a185470532 0x118c1588ba310e2 0x259a09ac70d04e2) (w 0x4c4167862b173a 0x26ec16788568563 0x9c409a88650562 0xe544a4413585e6))) (q (q (w 0x9c423188390e86 0x259c5e389ba8563 0x4d430085ff0562 0xeca09ac2f304e2) (w 0x136422c82cf0092 0x34416881348563 0x24d438841358502 0x147c31e88f9116e)) (q (w 0x2ddc2a185470532 0x9c42138ba310e2 0x15b42a580d1026a 0xac209ac2810ade) (w 0x138a158c2d10bfe 0xac41f686fb0576 0x1dc43b98d8d1392 0x34409a89e708c6)))) (q (q (q (w 0x15b42b7854b0502 0x1b44138800d0206 0x26dc1588e6881a3 0x36c415d8262826b) (w 0xa0409a89a5072a 0x34436889a71352 0x34081856d0a96 0xffc3338cb881a3)) (q (w 0x1b942a187bf0dee 0x23c450085470de6 0x2e8c438892d115e 0x4d64d782f304e2) (w 0xac44a98d1f1381 0x1dc454b813505a2 0x277c23189af04e2 0x152c06885dd13a2))) (q (q (w 0x34600681030ada 0x266a081c2cf033d 0xb444a988290576 0xbcc4ef89d10a96) (w 0x4d636885b5140a 0x34409a85b5135d 0x16d455480d1801a 0x32e209ac0d11406)) (q (w 0x147c29081ef0732 0x1bec50486e70c46 0x1aec32e867f0c56 0x1c3c1328459183e) (w 0x20d447e89391176 0x327c4008d8d138e 0x2832158c2f308c6 0x152c50882b11602))))) (q (q (q (q (w 0x1b442b7856d066e 0x280c669884310ee 0x16d4029827113ca 0x275c50189b5026a) (w 0x163a006c00d01a2 0xb3c075413597b2 0x3416389790563 0x2acc63d8086801b)) (q (w 0x23ac2254087950e 0x1f9c043881d144a 0x310437b86770e7a 0x145c01986c70de6) (w 0x27ec47e89391176 0x33fc4f284631a86 0x26d471e89d71406 0x3450185b5001a))) (q (q (w 0x250c5738c9a801b 0x25f44bf846305a2 0x21e01c854b188a 0x16220cac1951345) (w 0x118c581417582ea 0xece13d871a8733 0x120413d82790771 0xba1dcc7f70e96)) (q (w 0x118c59688010f2e 0x2db45af402f84de 0x112e58486e4884f 0x267a006c6d90019) (w 0x2622271c99d0c5a 0x36f4450415f82be 0x1b5443a8aed06b2 0x101422f43598da2)))) (q (q (q (w 0x25521e9c3d507a6 0x75222fc9491bfa 0x14964cc899118ba 0xf6a2bbc633130d) (w 0x9bc02f45dd8d82 0x1c465d9895a8d8f 0x216440686c71021 0x218c3e3881910c2)) (q (w 0x10401e84b88d8f 0x23d44988a2c8e87 0x308c4e947bf9166 0x35144e847c793a2) (w 0x261461c898c901b 0x281427e89b69023 0x62c4b744fd93b2 0x8246fe83751362))) (q (q (w 0x62e1a2852508be 0x62c5eb8c231831 0xb4415d84fd0f8e 0xd6438586d1059e) (w 0x1b5436c80390a96 0x382436880948317 0x3600686d90316 0x255a04ac1951335)) (q (w 0x2d3a0c5c9530066 0x2d8c4ef420984de 0x97612e8a40868b 0x344163808712f1) (w 0x212c48740878db2 0x22044328bc9176e 0xcc42d740d19b52 0x15b435c8269067a))))))) (q (q (q (q (q (q (w 0x16f4311433188a6 0x62e0c5895a867b 0x21c2b586d90071 0x353c4e0400d801a) (w 0x17bc59285e88073 0xd6633089d2810f 0x1d0a22fc8e513f1 0x17ba27ec017002a)) (q (w 0x258a01fc03f0082 0x19844e145258b02 0x2da44e5456d938a 0x1f1e16780488e87) (w 0x206616884d907aa 0x2752414c3ad17f1 0xf6c4e2435986b2 0x398c425c95712e2))) (q (q (w 0x1b3242bc98913aa 0x17aa2cbc5970b36 0x17a2121c243047e 0x522cdc431086a) (w 0x1bfc36648599676 0x22863438b8e90c3 0x6ec07082371701 0x1bac34a48dd872a)) (q (w 0x2daa472c44717e2 0x23c646e83950d7a 0x240626a86050d99 0x17b20d5c2070355) (w 0x1b4432a41c98392 0x18cc508420780c6 0x21bc4b7492d9412 0x21be4ff89e11386)))) (q (q (q (w 0xf423adc4d30eb5 0x210419e4a418092 0x10fe0b9843e94db 0x283c4c482f31365) (w 0xb60168e009553 0x2c0e4868d071211 0x27dc4c18bf112d5 0x7262fe81c89613)) (q (w 0x2b9a58dc5b71505 0x9c46394b258b6e 0x20ae01a882a9677 0x3925b1c5b71071) (w 0x2dc44d240e58ab2 0x2da61ba89c68ab3 0x30722acc5591361 0x6ec0f041bf837e))) (q (q (w 0x2dd60c981d296df 0x2e7a0dfc665037d 0x13f21d8c8f70762 0x16dc3e944fd8026) (w 0x1f2e32187ca8ccb 0xd3a5c7c11b03ed 0x275a5cfc221044a 0x1b4c2174b6996d2)) (q (w 0x17b60d885ec885f 0x262a5dbc661126d 0xd725ebc9b50afa 0x151c4bb435d88d6) (w 0xd4c2424bd9931e 0x12cc07784fc97d3 0x10b421a85b089fb 0x1cd46598522885b))))) (q (q (q (q (w 0x186414182fb100e 0x2acc2db8b5516f6 0x2b4c6f3819d0d16 0xe9422783d08507) (w 0x119423189da889f 0x25e439f894697e7 0x1cfe4d4898f135a 0x1d025fdc6d31365)) (q (w 0x140c4ec4c199966 0x205640a89f313fa 0x2b3a0bac50902e9 0x4041464acf8e16) (w 0x1ca43cf809b03be 0x9bc41388311442 0x30e62688860986b 0x12d231fc63f16a5))) (q (q (w 0x2b400d8a531736 0xe0a056c4951c46 0x3ec249801b0a7e 0x1e04451401b9bee) (w 0x6c5a9c08502d6 0x22245294b9b897e 0x2e6e0568b9b1113 0xb4c2fd82c9057e)) (q (w 0xb2625f890118c6 0x36ea169c4bf1111 0x1c0416448898a02 0x240625f8b9a8593) (w 0x6a5a9cb531bed 0x6e25a84b102d6 0x2e6e4cc8551132d 0x1b941f981290a65)))) (q (q (q (w 0x2146fb43f38dc2 0x432622c2d30f02 0x1c244704c6b9216 0x2cc61218b3091c3) (w 0x2722610cbf31841 0x1ffc2428c7386ea 0x27cc31989ec9933 0x317662e89a29937)) (q (w 0x2fce6108bf31395 0x30864ee8463139d 0x276a64fc01d1979 0x32864ee89e70a0e) (w 0x2bca653c55113e5 0x12746ba4cb589a2 0x1b845098cee996f 0x2860508d82997b))) (q (q (w 0x31c1428d7d100d 0x1cc438e874f0142 0x120410d813307fa 0x2a1c232882d0dc2) (w 0x19b431040a19566 0x3bc70a40c787be 0x17ba1fec4cb1a56 0x2dfc37944cb9bea)) (q (w 0x12bc0b580868cdb 0x3b442c803c8e9f 0x130c56640ed81de 0x12542058ba890b3) (w 0x232e22a88ca959b 0x1602434c5ff10d1 0x21a25bfc26f08d6 0x17cc2f7486989b2)))))) (q (q (w 0x5c00980411226 0x12fc47d45ef802a 0x119459d87a291f7 0x340dd8927053e) (w 0xc6c440826f1016 0x4c43182bb1b6a 0x2242f78015002e 0x17be00a80170026)) (q (w 0xec368886d10bd 0x1ea43cb87731862 0x36a443580e10f46 0x17bc47d82d110ca) (w 0x5c00980890636 0xaec6da8881002a 0x113 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123156577083445),(5,15089733908562725355524),(6,136904634491092),(7,62129588363351),(8,6815701749346197538292087801585689),(9,113261375897747),(10,113261375938718),(11,113262785314974),(13,5131984484808465919627919753658520),(15,1080970574069645424),(16,563000534916046884),(21,106663500726409),(22,1067474619869798548),(23,16118796210822106865371530018479538180),(24,26297272802366881110859801),(25,8389533799),(28,1053968770064572488),(29,981891382267494490),(30,106663500767378),(31,1044962120163410066),(32,109414427410578),(34,145140366901257),(35,145140367032329),(36,11275534473),(37,13423018121),(41,136355080093915),(43,15089778950057228369924),(44,24025817135),(45,32643506125507283009175572),(46,188572821504050),(47,29319587400939201322360857),(48,3984938101825159331860),(49,129758010237125),(52,13691617436),(58,14942214005766452543494),(59,963883583378350243),(60,195720317820963),(61,10330424396851120906248),(62,106663500832914),(63,106664373272722),(64,113812473921682),(67,1044962120969011358),(68,616566984945647481875353288757),(69,4612194978517769429065),(74,1135039062929227830),(75,5192893576766739312187441661943833),(76,16624574878776999966588936),(77,1396146124611698710),(80,69288544809297669760874730286313684996),(82,1270064574820999191),(85,126033542186047456325828627),(86,5050889509017264529007674656194712),(87,462799306858620840592785710223284575977476),(88,3984938120519206076466),(89,9445818463005819003055),(99,109411771653785653128945743),(100,10182981046451145187346),(101,229253677752355),(103,959378882359926933),(104,4340960604025173690487757035782296),(106,131957100691550),(107,102761830983068566870712357),(114,12618009843415447429151),(115,3615944689500274704420),(116,10256777031044749778962),(117,123157383282747),(118,596757225156455090229926371479),(120,1261042532360593416),(122,968380583385489559),(125,819742003801809042),(126,209465354575908),(127,878300893853974677),(129,136905304268853),(131,29621818896386250580049961),(136,9445818436616130519200),(143,954865387798429759),(144,32342566145374960958980166),(149,3858156880637391879129872562009310750438457350),(150,3615976216347537866802),(152,9187564045975026213039),(154,14056927944257194131529),(156,33852800861986789043453958),(157,8892393595856011739300),(158,8191327264457073377426),(161,7822239234750920949799),(162,594279229125663114352330514581),(163,1711436584051974189),(165,270367),(166,103373488145590321424834580),(169,7018411948854286449054533474811925),(171,170427993702431),(173,77379554485579865845629104),(175,1080992565509857332),(176,1153044112771252383),(177,990912328102043799),(178,7896044216645155479575),(180,1535781354506510389),(186,12986944728738532925465),(187,1297054836638056472),(188,1297089471455674396),(192,1008894837821505688),(197,1135039062928982040),(198,1342132618984276011),(199,128451984121095870547787811),(200,8892344075504383033497),(202,1135039059707355190),(204,131945355190313),(207,131952670105653),(211,579420623739227657459282935914),(212,94569275629730),(213,39216972425023949205077171292744253602),(214,4612194975768654815305),(215,9298240003517040574610),(223,1612350795918270511),(224,10846928735012546469922),(225,14647174186978827886626),(227,8892393620048757522607),(228,8781690621113876734121),(233,819750800968704162),(234,4612172463818503004233),(242,3615976216347537907762),(243,13135135721761327120452),(246,8855392020768249675860),(251,6369414459848786694579663816376346),(254,71335294173754012357468323),(256,1058459173606678686),(257,102266125508775),(258,193520556802065),(259,1080992569067528389),(260,11363577188362450542617),(264,1139534415213011092),(265,14021182889409192509485),(266,1116927346164015145),(280,1342104577746755623),(282,1342130966160039973),(283,1616822506151526422),(288,846815672224806747541147992122),(289,127558852419759),(292,1135024768069632083),(295,1135039062929571936),(299,1369121227842879528),(300,1369155862660497452),(301,1369155862660481064),(302,9445651802879356674208),(304,8781690615065019236521),(305,102266796671027),(310,1080961229026328744),(321,8458074322074875739739718055673860),(329,1013430327178879174),(332,208915598319661),(339,120960574849045),(341,18791727109),(344,136904231518267),(345,7969961822627082551445),(356,1139547609352544425),(361,75264118741675603815604374),(366,1540282755446284355),(369,846820508001854151458145681490),(375,1531274456948449348),(388,13691756725),(389,9335137998565105336489),(391,139104395952301),(392,16980213949),(393,1135019818724311220),(402,20770729053268071102268319071845089284),(408,633898146676441620065180836031),(409,14020642490993509113948),(411,136353267695774),(413,13208377722364716572713),(414,13355938164705535516714),(415,136904231419963),(418,1135039062929490006),(420,8302034753247350751421),(422,1080990366889853022),(425,210470662604424519479910858758),(426,1486240109874995269),(428,1080992567657357396),(430,12618009845614806229017),(432,72846082662030505810575548),(435,115708633899865784369771796588578694283268),(437,1616822506352853014),(440,12544348966810664149065),(444,1008919577906888800),(446,52178243255081260602010120081843200026),(448,995405482033348757),(449,112163609419970),(450,446469076539516715548335977590522587971590),(451,633898146676441619514552549552),(452,11585118262331840045098),(454,9777116656828877504516),(459,136901680382006),(460,3468402264857574424596),(461,12027664488512367419458),(462,30830375736082308503060484),(463,12027736550504854511682),(468,837768498012176421),(471,963883583378350274),(472,960756323050513455011801989124),(473,119988322814695694584037380),(475,486442641329258546),(476,8539877397150623004739092028112900),(478,767592345487607844760214749246),(482,68726657818669),(483,136353804877907),(484,138554169589859),(489,594281344819634416248291901576),(491,8634085149369223168093),(493,3136315827835799674905),(500,1121520016971964612),(502,1135039055815106663),(505,7707625162205517230153575222607876),(510,1085494518219350169),(513,9298239979326845288572),(515,633897843965326329546490314912),(516,9445818464106941358256),(522,831994842449487004186045874184),(524,663631),(531,29622077164319029198209049),(533,309511307094174456653900324889),(534,9445809449759787311264),(535,1139542662825033822),(539,3800443657084633423922),(541,3925101312243646365339898694696243487249055748),(543,18777313034753681551416683047986184196),(546,8560293671679284551816),(548,1387163115082653732),(549,4612100382582012002324),(550,12396716473473078771788),(551,70126220865768382243831944),(557,1008921229322191048),(558,1080978823360118984),(559,4868332962466933317396797089030194),(560,1080987069898653896),(570,123313754401981196552126482),(575,93090719587568061463805988),(581,878301993499820183),(588,1396146124410314777),(590,1896074820777844772),(592,14351958748145626693636),(597,1004422027338637506),(598,11585118260682169860122),(603,103366958029716177233043481),(608,1603350194001715241),(613,72241878051664672209567906),(623,75264155603631956639121576),(625,1080992565644075062),(634,484580535623077311799565069179853675216900),(636,1477307135977652241),(637,106663500767381),(638,8191327264457878782105),(657,1947341606001797778061369811271684),(658,495226794768022015288283668530),(663,1008908583192756275),(664,77380144799411771899830473),(665,269893900405549592242462785540),(670,139103322218668),(673,1711436583582212125),(674,27808651550417786673471513),(675,1711436585125765173),(676,1153060608667254971),(682,120409006358586),(684,107603031922750680258486330),(687,1540287703517159503),(691,1540278906820091977),(694,1080992566852051016),(698,8855473083362519089211),(699,1053941277240696884),(701,8892344074404938457247),(702,563009331009069076),(704,4169446090902021226537),(706,13208364209366475989071),(709,32154429971678521008880133346533593942607945318404),(710,963872586918969395),(711,12987016787982040137801),(715,1121523865665396945),(716,495232233901080009805735993369),(717,127558852796623),(718,8892389113150460780705),(719,9187564039927511023817),(721,1085491220154228889),(736,1612349146650714147),(737,16710549521),(750,3136275284443902844953),(754,136351656140851),(755,1603350193397997645),(758,1071984270166769703),(771,208915598680141),(772,495232236963554792860790767669),(780,195719647174733),(783,13624737989),(792,13577312605488443662409),(796,136355147202671),(797,549711876443434446675173130396),(799,14315182367881767813124),(810,138554573168874),(811,4612194985665668710460),(812,131957302050973),(815,34156102471260893316792361),(818,170981239439410),(822,8457997565258783759677824597884934),(823,1612347497383321641),(836,196819493969961),(837,195720250826797),(838,633898146565729629323939766447),(845,202317723713553),(848,1049461872507076805),(849,549711876443434445575661502622),(850,136350783758395),(851,878304192523108507),(852,72846525401904322818277536),(854,1711436583582261277),(865,237501088940082),(866,14315177848892333588552),(867,37222684248048273927265477112798314642),(868,75263934305763913543319712),(884,1531274456545697812),(885,3023205),(892,846820507485345285507434299446),(904,762647232134798662470166003748),(905,14351864145614343290884),(906,770029837485410358727807205380),(907,14499438098204019703812),(908,1769969080590188548),(909,14647012050793696116740),(910,14794631044877875544068),(911,15089787958356128956422),(912,4612172460519297032262),(913,1531277205727518793),(914,13208364209366475661353),(915,27808503967440405220589593),(916,3547433),(917,3615976216347537866788),(919,3252489),(920,14315015698961427202052),(921,63140865375838991487669998701407944708),(922,14610163604140780027908),(923,14794640053176776130566),(924,14942204997467551956996),(925,15975263202939601338387),(926,14351918195407746891782),(927,4543789645776554355376428522356774),(928,14610172612439680614406),(929,767587509710524379051856379942),(930,990910129817362633),(931,810737553594581141),(932,233103042428978),(933,231453774987314),(934,3252501),(935,8560329704325131124887),(937,15385025956970049716260),(940,4612194985665668808784),(941,9445746397716005167257),(942,3514649),(943,3547417),(944,3186971),(945,3219739),(948,1121523315708190921),(952,235302065684530),(953,3514711),(954,3252519),(957,3449129),(958,98959737905157),(960,1035941177416278213),(961,3186987),(962,3219755),(964,1040455223880638665),(971,3416373),(972,3449141),(975,3547445),(976,2547993),(978,3449143),(981,3547447),(982,3383611),(983,3416379),(987,3547451),(989,3219773),(991,579387977797812130688010534940),(993,1603350193397932105),(994,193137688850243785514731831302),(995,16711352457),(996,3383643),(997,1711436585461522509),(998,3187015),(1000,3657461062055549678701799342916413853582622726),(1001,170980635459634),(1004,187475122028636),(1005,3481929),(1006,3514697),(1008,3187019),(1009,3219787),(1010,3318091),(1015,3514715),(1016,3416411),(1018,1387141674538803236),(1019,3449173),(1021,1535781355110703154),(1023,1531292598890307604),(1025,3449175),(1027,229254751731762),(1029,1035941175671111782),(1030,1053968770869878868),(1032,1135039062929211444),(1034,1135030266031145053),(1035,1135039055815041118),(1036,9187523507529925075142),(1041,3514721),(1042,1152956143317164065),(1044,9187519003931237343439),(1045,193134968324319696343904960528),(1046,1711436583985127484),(1049,1333091880732483592),(1051,3449191),(1052,3615985224646304251954),(1055,14056842373115293614154),(1056,3416427),(1058,3481963),(1061,594271671346753880898440675381),(1062,562165081495519316631958159016609311752198),(1064,7382769755),(1067,594275904210652220758072426608),(1068,8523409194030191943830),(1070,633898146602654643219580125360),(1072,1139547610493493464),(1073,954869784503271508),(1074,963883581633183830),(1075,59152836567704570843141095777907113990),(1076,9187564039926101622920),(1077,11437373172956055117849),(1078,1387177408666705961),(1079,7261682063566814304858785549402167),(1081,495455339551440964),(1082,1135039062929473620),(1086,3121433),(1087,4612172440176049930260),(1088,927837192025522216),(1090,255044061059611542253212082201),(1092,1121514519011033181),(1094,563012079788138537),(1096,8892402629997261234345),(1098,1531274456545771587),(1100,14021128846211247677481),(1102,14352066847730554765318),(1104,1058473471284469929),(1105,1121518367436087494),(1106,12617996332616766644249),(1108,13135613063733839470612),(1110,7140240110045289810226628444880928),(1112,8043600154838470156311),(1114,1878054926387961875),(1116,118761551593629),(1118,8302034753247350751391),(1120,93094003535909577021677622),(1122,1585335794821455952),(1123,981904030073307208),(1124,194072191795292),(1125,68010047306142167665787016),(1127,963870382325751862),(1129,131957099831405),(1131,195720318378052),(1133,4612149942521025634345),(1134,255045269985431156882185461785),(1135,1603407919570575428),(1136,1121528813937500375),(1137,13355951675504417628234),(1138,279807698323514002842111615017),(1139,1080992565643952182),(1141,563003836001329229),(1143,8634085152667758051421),(1144,846782119921117446570435223577),(1145,196819762864166),(1147,1711436585461309485),(1149,9187446939738250166418),(1151,1085498367583789254),(1152,5132066193384604423805111000006808),(1153,1878129702909657138),(1155,170428262178854),(1157,2793753),(1159,927840490963058740),(1163,227054990278735),(1165,767598994579597709721581092926),(1167,8781695141206379839646),(1169,100065961246871),(1171,981897980142665818),(1173,14462675240287337824262),(1174,138555110015085),(1175,196819762864198),(1177,32643506157034130272231460),(1179,1630365194897940554),(1181,569483248557709473859642834972),(1183,23575750731575332442406918),(1289,3121509),(1290,1117024661466939560),(1291,14462598659850004201478),(1292,1582191371073917402547305542893572),(1293,2089281327771555914135819929124868),(1294,1085496718383702182),(1295,7382458423),(1296,3383607),(1297,58830785093719),(1298,1585320401323090000),(1299,1396146124410445846),(1300,277321540198485968529253335044),(1301,14499483139698522718212),(1302,1582216129875072045039775274549252),(1303,28413151353713248679927833),(1304,12544222869319833788441),(1305,11437445230550093021225),(1306,11437373172956055093273),(1307,3481957),(1308,3984938122718229372978),(1309,1387190602403561508),(1310,3481959),(1311,2941239),(1312,70125372288515545213763736),(1313,8264952076524132671509),(1314,59485042114989304906479123748639342596),(1315,29621708071789027054092296),(1316,1616814808764809224),(1317,1630363545428901930),(1318,3383659),(1319,1630371791967707210),(1320,1630365194897940522),(1321,1121518367436087446),(1322,3615976219646274076722),(1323,195720318345252),(1324,1603335349118509092),(1325,3383655),(1326,2089281327771039405301756061679620),(1327,1387177408666705956),(1328,2892117),(1329,1121528813870391512),(1330,116554340130821),(1331,2089303612203088261587729672962052),(1332,186923084324869),(1333,1040449724912836774),(1334,15385080012813586194474),(1335,13171335596735547645977),(1336,1040449725718405270),(1337,169328347856901),(1338,7382425647),(1339,188186834760201105790816354310),(1340,4612172463818167459913),(1341,195719982514212),(1342,13208364209366475857993),(1343,1711436584387829820),(1344,2924853),(1345,1860040527677186101),(1346,3800335553099242700820),(1347,3416405),(1348,33249260510082084213694514),(1349,27808430103906765209223188),(1350,27808430166957159992410132),(1351,27808430166953311500271641),(1352,1711436585461309493),(1353,2924885),(1354,3136315827835799674900),(1355,3514709),(1356,1932090974889607188),(1357,136355617038435),(1358,58830785069118),(1359,3948067149268398809129),(1360,118761684983831),(1361,8519572712786697987837128723267588),(1362,3800335546501367627784),(1363,75264524574546076341141640),(1364,9298239979326844829757),(1365,13577312604387119833129),(1366,999917878961954975),(1367,136904768757976),(1368,136904768757975),(1369,3416445),(1370,1013431976378949785),(1371,13208364211565834723401),(1372,2941285),(1373,169881123831858),(1374,3481897),(1375,12544177830023884349465),(1376,484618588932434816080471810149881087131654),(1377,7584014415),(1378,6510272574),(1379,12101501009351378804744),(1380,647230),(1381,990910679573176521),(1382,9187451444438664585364),(1383,136905372664009),(1384,139104396091548),(1385,3416421),(1386,1607825203843858440),(1387,1013430327178879126),(1388,9298167936026860560442),(1389,58829979639870),(1390,1153058409979633880),(1391,1139543212849496237),(1392,126941232931663381042520114),(1393,1071984270166909129),(1394,77380144830929271837483184),(1395,29622150960302523693850649),(1396,196820165517350),(1397,196819494158374),(1398,15705358435),(1399,9335137999664952705249),(1400,3121493),(1401,1013430327178862740),(1402,3383639),(1403,23891599365),(1404,62128917176382),(1405,12986944727088997507152),(1406,4612100382582012002340),(1407,6912983119),(1408,7584145502),(1409,162739801882641),(1410,208915598811228),(1411,230905831366748),(1412,107603032030833776471711840),(1413,83566440890373),(1414,187473309761572),(1415,127558851878951),(1416,128651249950725),(1417,53332152901687),(1418,130857387474983),(1419,59152897424827229599024308766847844356),(1420,1085495069049020623),(1421,1860045475479511093),(1422,77380144848956314797605033),(1423,127006881923166),(1424,1040449724912951449),(1425,13135613054937746448420),(1426,32342234054435439336939545),(1427,10182981076687983411221),(1428,139104865747039),(1429,10330505466592283009044),(1430,12617996332616565317657),(1431,4169446102448839639090),(1432,9445818460808339390639),(1433,121510263562434),(1434,8855491099960051826794),(1435,1067481769648562348),(1436,1053934679365500968),(1438,1080966177231274096),(1439,1013430876867567812),(1440,1540284404982276118),(1441,470968576149796767899684002923542193684484),(1442,1607835650211070020),(1443,3984960641266122113097),(1444,196271215050844),(1445,13577366650333441122352),(1446,1080966173539803194),(1447,11363577188362316300313),(1448,1715922041267961876),(1449,41376886855392946000521438505370574997),(1450,208915598762076),(1451,12618036868861838114889),(1452,6107619390),(1453,3984938119419493122068),(1454,1603340847549161545),(1455,12544200348022960726041),(1456,12544200349122673680409),(1457,3948026617973076181042),(1458,1387141124380139545),(1459,2941271),(1460,136353670561861),(1461,12617964804669589348377),(1462,187473309876274),(1463,10920936392637465042952),(1464,1603343596932210761),(1465,127558852591727),(1466,819750801170038951),(1467,1711436584052023349),(1468,1544791303614152742),(1469,208915598762044),(1470,1400637077976170504),(1471,34156102417220446567440425),(1472,13208332681418425950249),(1473,9335137998564702781628),(1474,1711436585126076501),(1475,32644613074284487991795737),(1476,63145469517478319091793037738622631940),(1477,92365486776373),(1478,1477228511432826888),(1479,28685292827509674815923575552947507181664432521234),(1480,837761893560393765),(1481,13577312604388260913200),(1482,13577312605488510935113),(1483,1396149973305188374),(1484,4612172461069388365874),(1485,1008926175513010230),(1486,3984960623671788322857),(1487,1153051809486839968),(1488,7382769751),(1489,227055728476210),(1490,62129588412503),(1491,4058770141606545268804),(1492,1121517267924459668),(1493,226506643882020),(1494,3984938119419493163028),(1495,12544222866021097578525),(1496,7584178270),(1497,11363577184513824161817),(1498,1044962120432017571),(1499,199019188805706),(1500,2810167),(1501,1612347497383649353),(1502,1657393389933281360),(1503,199567937781810),(1504,1531274456680013892),(1505,1612349146650828835),(1506,1121528814340202662),(1507,29621818855846707108134953),(1508,927851486079336520),(1509,33249260510079333622497321),(1510,25692219556204164505796614),(1511,968380583385440407),(1512,1603340847884443689),(1513,126038486647585534246273060),(1514,60479448244279),(1515,9150422829055064506388),(1516,114854815871939288167710774),(1517,12617996334815924117529),(1518,3449113),(1519,3615976216347537907748),(1520,1071984270166646959),(1521,1711436585461702748),(1522,6308716599),(1523,1121519464799961147),(1524,56493914028713421065495267738692747270),(1525,9445746397716005126301),(1526,33249260510085932840009801),(1527,188570204037142),(1528,1603343596931948585),(1529,119861130461267),(1530,3481969),(1531,1071984270166532259),(1532,1121520017173307590),(1533,139104327958586),(1534,1891580569482674205),(1535,1040453574143418569),(1536,3449161),(1537,31133455808773400576704534),(1538,136905372786904),(1539,4612194975768520573001),(1540,3449189),(1541,29622077164319030540410921),(1542,1153058409979502793),(1543,1531274456948449353),(1544,77380144857966264442429647),(1545,139103053717676),(1546,5838979103),(1547,5838921759),(1548,1845904795554574117783764385972228),(1549,1414163272303042586),(1550,196819964190758),(1551,8892402627797768020144),(1552,1008923978503028819),(1553,7181492318),(1554,1711436585126076507),(1555,1053958868621434964),(1556,8781695130758669975636),(1557,14020088508102268952667),(1558,9445746380121671336093),(1559,62129588412507),(1560,188022595969046),(1561,563008783803654212),(1562,107898658781167084682641433),(1563,1711436585461702716),(1564,1139547610493493461),(1565,188022595969094),(1566,1387159816480661533),(1567,11363757328498918924313),(1568,6510043167),(1569,6510010399),(1570,41376886855392946000530453952975798421),(1571,70126220946838673564442820),(1572,1711436584387518493),(1573,14228463700),(1574,132507057873052),(1575,9445818463007429755053),(1576,77380144799411771899748512),(1577,9445818463007429746864),(1578,77379554463065167451775136),(1579,3984978655114875707442),(1580,1135039055815106667),(1581,131403384914083),(1582,1135035761172521014),(1583,12617996332615760011289),(1584,128106796474565),(1585,1153058409375523029),(1586,1396149973305188390),(1587,123159933796447),(1588,1085496718383702214),(1589,1535745066797269000),(1590,2842965),(1591,810733705035440277),(1592,208915598368813),(1593,1135017065582338117),(1594,126458065084500),(1595,4058747612061388652585),(1596,1531274456545771597),(1597,1531277205324841037),(1598,1387141124380270633),(1599,136903828127798),(1600,1607814207385141268),(1601,3615944689499939160084),(1602,62129588101175),(1603,841863306497923736609925775414),(1604,6198790602642570936341),(1605,767593554413274295213503209522),(1606,136904230830134),(1607,1008921229187940551),(1608,1711436584387567645),(1609,138554371817629),(1610,1333157302144147464),(1611,1013430876867567764),(1612,102767992727026588422127636),(1613,1135035763588440154),(1614,7583703087),(1615,8560329699376321839267),(1616,9298167939327274491990),(1617,1153058409308422345),(1618,1153058409308397769),(1619,1135026961187086431),(1620,1121514519010205719),(1621,15121510078609214046209153087049875460),(1622,138555176222774),(1623,195717969240100),(1624,12544168821175697711129),(1625,14647124667723489001476),(1626,1121520016971964564),(1627,563009331076177956),(1628,1582216135013560243774555336785924),(1629,616564567795119657949796556948),(1630,4612172457769242632233),(1631,170428262178838),(1632,6653437517734143567478510691098649),(1633,102762273745468080341295129),(1634,1477295581642145860),(1635,8855491107651666583633),(1636,136902620020790),(1637,15121652085187000624538223610226065412),(1638,1612347497383387177),(1639,11363464594523139973161),(1640,193520556802127),(1641,15533275520425351880754),(1642,12987070831177568460873),(1643,263406532488259866535643180935030725933675485287464964),(1644,5192891137763953309664745130393800),(1645,1135006073419169829),(1646,1878054926790713394),(1647,999917878961954969),(1649,126038486647585534246273065),(1650,136903828127768),(1651,7181492286),(1652,14351949740946371952644),(1653,9445818464107209818285),(1655,1603340845535633449),(1657,11363577187812560371741),(1658,12101424440460393652249),(1659,12433447803443052937220),(1660,10920801280799883444249),(1662,123159329726664),(1664,1387155418434150429),(1666,1540282755446382614),(1667,162731278016529),(1668,13134464626585258762260),(1669,16710549528),(1670,128657222557782),(1671,1153058409308414153),(1672,1603340846676647972),(1673,136904902000664),(1674,1724175665335251888982071854546948),(1675,7971749568271073798052581579292676),(1676,1333126515751460900),(1677,16644915299),(1678,7583785007),(1680,486442641329111076),(1681,68623484603344482165669647568469016580),(1682,1139534415615467604),(1683,1080992568462663776),(1684,15348663965047520157746),(1685,1085498367583903945),(1686,1080992565509873716),(1688,1878059875398467634),(1689,128654940856372),(1691,91889283267630803605291016),(1692,7584178238),(1693,188022327492615),(1694,1139534415280119956),(1695,145655974592827369775372087065332959723524),(1697,6912925775),(1698,1053958868487168084),(1699,1540278906820091926),(1701,255045269985471699174772064281),(1702,11363757328497979400217),(1704,8892344074404938490016),(1705,6107414559),(1706,16020111946444539477262344),(1707,107900798860221099312390203),(1708,1603350193733214249),(1710,162731278016519),(1711,1071983718196240559),(1712,12101392913613734617113),(1713,1711489362824749109),(1714,104575662488404121520398365),(1715,11437373171306787651609),(1716,12987016787982039982109),(1717,1896077572711030825),(1718,77380144848943669944123561),(1719,120960573808661),(1720,202318529044497),(1721,1544752266052026376),(1723,180333329285137),(1724,13577366650333440614441),(1725,3984960623672191000617),(1726,1751954682080706564),(1727,1896059428487593992),(1728,72846340961471986796920994),(1729,15385147558010427162674),(1730,1085496718316462281),(1732,188185324230183448801647394820),(1733,1950088878576943126),(1735,1540287703517159497),(1736,1153058409979584713),(1737,1153058409308496073),(1738,169328347734036),(1739,1053968768722395188),(1740,108209781791925588034134052),(1741,1540278906819698713),(1742,1053959967998795862),(1743,873787397950546031),(1744,53332421337143),(1746,7382720599),(1747,130305551278274),(1748,927837191354384408),(1749,23891640325),(1750,8892344074404938457248),(1753,954862088324022309),(1754,927841590474686518),(1755,77380144799411771899814089),(1756,1896052830545289252),(1757,1121517267924459716),(1758,131957100691567),(1759,1878060973500547109),(1761,108207494967665988298145850),(1762,999917329072120009),(1763,9445818464107210014889),(1764,13135468926553383272468),(1765,62128715653167),(1766,15348114455525578956825),(1767,15348082916582480035865),(1768,29621892683356498238521369),(1770,7583752239),(1772,123709890928812),(1774,12617996332616565383199),(1775,1711436585126027349),(1777,563012082405703748),(1779,195721459228708),(1781,12986944728738600050713),(1783,1657386792527847503),(1784,1540282755446358047),(1785,8302025742198999892116),(1787,819742003801809045),(1788,1121528813467656393),(1793,13691756731),(1794,8892398125847408255189),(1796,136905372655817),(1797,963885232645791938),(1798,1878069771338784859),(1800,8523364145386782736542),(1801,70620430169691229157081694970684162056),(1803,1076489519061254295),(1805,42540164200562607744228500713282011296),(1806,1071983719337189542),(1808,1040449724912951465),(1811,9445746394416463519904),(1812,118477608298068373619736582),(1814,9298194960917522522197),(1815,508965587268436018),(1816,594267440548985490276962680852),(1817,8892402629996791333040),(1819,1947341606001797800579367948124164),(1820,1135039063197188190),(1822,136354475982943),(1823,1135035764393869406),(1826,7969961827023786885278),(1827,1080987070233444447),(1830,1135030265761988703),(1836,1121528264248836296),(1837,138554573144173),(1839,963886880972759098),(1840,1053968770869780564),(1842,9298167921732807360636),(1844,1080966173539754042),(1854,138555110064358),(1855,1711499815500619836),(1857,9335137999664952508592),(1863,9298212981918739644540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36022f7c4d5159d 0x155c442880b0be6 0x220415d8db50082 0x5400b88fb10ca) (w 0x2f241688da90026 0x16d446e485f8bde 0xde42688add1016 0x36a42f78bc910be)) (q (w 0x4c47d82d110ca 0x9bc3858017002a 0x217e44082bb1b6a 0x3844788bb90135) (w 0x4f2442c1bb04de 0x140c2a288650992 0xb441bc85791b52 0x36d4020802b10d2))) (q (q (w 0x5c00988630576 0x217c36c8927002a 0xb446d4402b8112 0x249c232888107b6) (w 0x217c43180890db2 0x2f2400a80170026 0xb1c487402b8056 0x6ba015c2cf0056)) (q (w 0x3912020c03f10c2 0xb1c3634089802a 0x5400b88fb059e 0x131426684c90026) (w 0x1bca044c0890576 0x22443285571b3e 0x4c00b802b003e 0x1584580413d802a)))) (q (q (q (w 0x202c0068927035f 0xde4268802b003e 0x5400b8013027a 0x4c01f808910ca) (w 0xfe3658017002a 0x202c0dd836b1839 0x1b54103436b9946 0x3446d2803b07d2)) (q (w 0x36d46d480e106d6 0xb3c15d82d11102 0x7c1638d9f121e 0x5400980170056) (w 0xfc09e83790e1a 0xac020808910ca 0xde400a8013002e 0x2eca009c03f027a))) (q (q (w 0x4c19b401584de 0x9ac3018c1e8027 0x140c2328a8e802f 0x334449f8588803f) (w 0x19d421085e08057 0x18b44e1403b95fe 0x10631e8c24807f 0x140c2c78a61181d)) (q (w 0x34622283d28113 0x12fc1d385f917fe 0x81e1ba8948827b 0x218219bc40d091d) (w 0x36944ca436b898a 0x4862b0812086f3 0x123c05a83651509 0xf4e0d185371a7a))))) (q (q (q (q (w 0x2a22192c0f10649 0x17ec0cf44cd88d6 0x8ec37b45798be6 0x11945cc423b8de6) (w 0x1b1e5508cbe8bc3 0x9ec38d83e10255 0x127c65f480b84f2 0x10ea24fca2117ca)) (q (w 0x1544621843b8476 0x218e069806890bf 0x2196247849306fe 0x272a10ec21d04d9) (w 0x25344b389bb07b6 0x22061d288fe84db 0x1382478c56113e5 0x13862d785ad08b2))) (q (q (w 0x23ee34186810025 0x342226ec4dd14c5 0x68c1378bb31502 0x17dc50e490f8186) (w 0x80c50e41cb8396 0x380c195834e8407 0x1b5c10186289227 0x19c32686b50802)) (q (w 0x15845f242038cf6 0x20403f80128c9b 0x1984506407d80fa 0x265c281899880ff) (w 0xcae19580128103 0x2552043c59b010d 0x14e4249459b8cc2 0x1d3c258492781a6)))) (q (q (q (w 0x12c42b88a61896a 0x17aa542c3ab1503 0x22f20e6c1cd18b6 0xdec1e648bd8ae6) (w 0x16fc66e4a8f8742 0x2a863878bea8b7f 0x2b3e4cc8be51359 0x2b76283883f1849)) (q (w 0xdc406080b906cd 0xd9e23287ff0902 0xdc66ef8af10ffd 0x1c6a40bc8171409) (w 0x303c4e24b3b8196 0x272401989c09793 0x15845734beb938a 0x9dc3e98c6498b7))) (q (q (w 0x1c5c1b68a2a98cb 0x20fe41f86e086db 0x19f633e867f0025 0x19fe1d78e0b15c9) (w 0xd72572c7ef0f69 0x158437d4bb99772 0x33863678d4499bb 0x2cb2068c0d10961)) (q (w 0x25fa5f7c0e117de 0x1c1c3774ced8aae 0x211a67dc30d19e3 0x10fc2c34cff8fde) (w 0x132c2f4443f8b12 0x2e0e29b8b828997 0x25b2103c2071295 0x18cc4b74d038066)))))) (q (q (q (q (q (w 0x1940a08cd89a3f 0x15941aa4141880e 0x7d43c587e500ea 0x2dc44be4355883a) (w 0x10d4530441d92f6 0x13242fc83a70ed2 0x92c11f86b28ed3 0x277c2b089ea847f)) (q (w 0x1f9618d8a9c8497 0x342c4c8805f1325 0x29864bb895f1332 0x251a01ec0f30079) (w 0x3ce13889a707b6 0x20e22f6c38b0bd9 0x26544c883950aae 0xb8a54ec99b1332))) (q (q (w 0x6c46458c9f0fca 0x1dc463287ab0ee6 0x2eec4b34b718d86 0x1a3a5ddc96f12c6) (w 0x255264fc0850106 0x33664ce89b117de 0x2fcc697cd0d0b6e 0x266451889929a6b)) (q (w 0x1bea6a0cae712ee 0xc6c63d8731113a 0x254463e8d0101ca 0x252c4a28941120a) (w 0x34ec4588d411286 0x1dcc54b8cd9094a 0x1d741558ba30f2a 0x2532155c2630ee2)))) (q (q (q (w 0x272c4ed89dd1462 0x1dcc12082ab12fe 0x98c69a8771152e 0xb3c6338bf30576) (w 0x132436786d30da2 0xb1c37e8d910d9a 0x9dc3358a888483 0x25344aa894912a6)) (q (w 0x16644b042ab928e 0x316a2ccc979134e 0x26ec4de8cc90b6e 0x257c1ed89929163) (w 0x9b44bf4c5b92ee 0x316c3328d6684db 0x166415d82631162 0x9b436781a70da6))) (q (q (w 0x9043688bf3058e 0x3cc2db81068b33 0x250c4a589411292 0x1b3c36981a70b32) (w 0xb1c3688bf30482 0x11944be40f3859e 0x140c09641079302 0x253c48789cc834f)) (q (w 0x16664de89691302 0x243c0d1801f137d 0x79628181e4803f 0x25bc4b589630b6e) (w 0x34cc0f2897a8ccb 0x796332801f1306 0x68c2db85030e55 0x25044aa8951040e))))) (q (q (q (q (w 0x7962cc81e51286 0x19746a281b11851 0x15442db86fb18ca 0x47c4e789d3134e) (w 0x98c530859903ca 0x384c3d341e58576 0x17a40d8838b053e 0x19746a289d10bd6)) (q (w 0x298408f86fb0d82 0x252c2a880430576 0x11944e789651372 0x17c4e646658d82) (w 0x27a44de8969129e 0x79436081070cca 0x1b3c36986d1059e 0x1b3407984c50482))) (q (q (w 0x25c4f540f38dfa 0x253c4d589cd132e 0x3ca04bc9bd12d2 0x2c92079c2d1058e) (w 0x5cc58b41e588d6 0x1a2c5b2810b0df6 0x1e5c3ae80430346 0x25a4474892515a6)) (q (w 0x1ea44f689e9118e 0x359c070846b0f46 0xaaa120c31b15ce 0x2d8c5b8838b0996) (w 0x9044a7895508d6 0xc6c1318b0b18ce 0x77c58786fa8483 0x9a442e46658ef2)))) (q (q (q (w 0x2d424b8c130a7e 0x173c14683650c56 0x217656987970ba2 0x21743d186650779) (w 0x26ec4b380430346 0x319c18d8241129a 0x20041ae424184c6 0x26b44d5894710ba)) (q (w 0x98c1208b911352 0xc7434581388483 0x209c1c881e31b36 0x20e43bc88010cca) (w 0x11ac42e8a9d1746 0x263c4cb81a30086 0x267446a89951322 0x1a44120895f1a16))) (q (q (w 0x1b4c13184d50d9e 0x1b442688c670576 0x1b3407984bf09ae 0x1af469742418dfa) (w 0x134463382bb0482 0x3cc25f84d70da2 0x1b4c36786fd0d9a 0x250c2358bee8483)) (q (w 0x26044bf897712f2 0x135c36982bb0482 0x3cc25f84d118ce 0xb1c36886fd0d9a) (w 0xf6c4c840f3859e 0x25dc4af8993128a 0xc6c6b383bc8483 0xb446e1826f0556))))))) (q (q (q (q (q (q (w 0x2bb448187a3106a 0x17fc30086cf0da6 0xaae07985f304de 0x25a44a7888513d5) (w 0x3332332c46b137a 0x68c02181bb1492 0x259c4ef89e1129a 0x17cc30086651376)) (q (w 0x199636880f30bfe 0x21764ca846b132d 0x17cc14089010cca 0x1b3c36880f30bfe) (w 0x23744f5466585a2 0x26f44b4894f132e 0x22c636086bd08d6 0x17fc2f982c71201))) (q (q (w 0x25fa463c2d101e6 0x199445888c7058e 0x17fc2f9860105a2 0x1252332c6d101e6) (w 0x6c0b588b19bee 0x297200dc4b1096a 0x308c4f048c781be 0xaec33248e993be)) (q (w 0x252c232894e8ccb 0x25a423289649493 0x26f423289b894c3 0x27ac23289d0953b) (w 0x296c6708724961f 0x292402181df0eee 0x2a7453086bd05a2 0xaec0a189930bfe)))) (q (q (q (w 0x18042f986d1161e 0x36ca524c66501e6 0x19943008a49058e 0x1b4c04b4a4981e6) (w 0x19942f986010dfa 0xaec07985ff0da2 0x25e1688a4908ca 0x26144b683db12a5)) (q (w 0x1bf61328e828ccb 0x2702524c53b0621 0x31b427746658cca 0x2a76658894094c3) (w 0xc6c519896312ba 0xb4433284770482 0x1e8c41a8a971b86 0x98c57689030ee2))) (q (q (w 0xaec16386d30d9e 0x3cc2ff85f30c02 0x10c5234903812e 0x240404b82aa948f) (w 0x2c5e07985f30bfe 0x2c5c4a188dd12fd 0x17cc48085b504c6 0xa8a58bc0f30bfe)) (q (w 0x26ec4a480e10fa6 0x98c04b81bb162e 0x17cc2ff89010b6a 0x352c4a047d381e6) (w 0x18043e9896312ce 0x24042da8263012e 0x1f4e07985f30bfe 0x26541ca85611071))))) (q (q (q (q (w 0x24043e98991132e 0x1b4407985ff0be6 0x1f4e2da8263012e 0x252c6d98143148d) (w 0x16d43e989b912ca 0x25c07985ff0c02 0xaaa0a1c2631206 0x26144cd89d11202)) (q (w 0x3cc2ff85f30286 0xb1c3698903012e 0x15844b4409785a2 0xe545bc8b5681e7) (w 0xaae13887708287 0x2fb204bc2bb012d 0x34fa300c97f1b2e 0x2be43e847d387be))) (q (q (w 0x29aa3e8c7d7088e 0x330c4c241c5838a 0x24064a989eb13ea 0x25544f68a31130d) (w 0x1fee3fd8a309207 0x274c4e8865f1325 0x16b232fc9d512ca 0x240c4e94a479c36)) (q (w 0x107620e89889207 0x25d2481c90313ed 0x27644e4898d07b6 0x5ec2b9840694d7) (w 0x29ac4ad4af9810a 0x182630489a694d7 0x32f258bc3db12d5 0x322a592c3750c7a)))) (q (q (q (w 0x2d964f089551772 0x26623b4c76915c5 0xe2c45148cf919e 0x2dc6611892f0a96) (w 0x26ca3b4c5f90ed1 0x68c6904b798db2 0x69c4f74b9184de 0x69e50386d10b6e)) (q (w 0x2e425dcca9319dd 0x4e25f6c46b0b6e 0x76c0ab86890076 0x6ec3bc87a3106a) (w 0x9bc2da8ce28077 0x11ac2de812083b7 0x11e42e64121872a 0x247a23cc6bd0dc2))) (q (q (w 0x25f2342c0130d0a 0x256a48fc547170a 0x26dc4d189e717de 0x77c08082a29853) (w 0x16aa080c7a50ef6 0x3844a442a38d92 0xb8c37c84a516ae 0x26042be89aa85c7)) (q (w 0x151628685448b57 0x255a364c90113a1 0x6bc4f346f985a2 0x6be5078a0513e6) (w 0xdc240bcca7102d 0x25fc4ed894d0186 0x325c09f8a469203 0x6407d4a478a72)))))) (q (q (q (q (q (w 0x6600c812281f7 0x1f204ec09d00f9 0x47403e40f781ee 0x1f6066807c823b) (w 0x359a063c5bd018d 0x396402940cd84ee 0x48e04b86a480a7 0x2612171c49b05c5)) (q (w 0x111c50746018c02 0x31ac24146a593fa 0x50e2da814298b7 0x37642c9859504b9) (w 0x15c4258425d8a6a 0x2a022c9c45d0852 0x1a8a540c3a70986 0x2b5c2b5852702c6))) (q (q (w 0x6741b641638976 0xdb638c85cf0b9a 0x1a8e35e86c10ea5 0x28654380a10ffd) (w 0x5da56bc55d1bd5 0x12bc58f41778296 0x93400944af8a96 0x5f421a8161069e)) (q (w 0x194c5688b371542 0x180c00b86bb0c96 0x37da126c26b08b2 0x1b3c4db415d82ba) (w 0x19040d08d10886b 0x1094117873c963f 0x20bc54b8bc0845f 0x67435180ca884b)))) (q (q (q (w 0x1a8e13184268197 0x25e2635c7f30905 0x139c39d46a38d46 0x25c5f4834d01b6) (w 0x1fcc3ca89b7002a 0x2e8c361850d0a1e 0x25e413186a30186 0x11942da891511b2)) (q (w 0x251c1638297135e 0x344d582d1134e 0x198c428434d872e 0x2582273c9af1366) (w 0x25e413182cf07a6 0xd3426882bb058e 0x26dc27389ad135e 0x26aa1e9c9af1cd2))) (q (q (w 0x26dc1e984e78da2 0x308a1e9c9af1cd2 0xe2c25886a38a96 0x12fc38586cc8e77) (w 0xea4021809897d3 0xb44163894704c6 0x2fa42ff89a503ae 0x26bc1a6898f0376)) (q (w 0xb1c4bc4be987a6 0xe2c575883503b6 0x12fc5f480d9096a 0x26bc4c781bb069a) (w 0x2fa615d82cf12c2 0x12a457580a7118d 0x231e40188370946 0x28ac5c08ab91ab1))))) (q (q (q (q (w 0x310c1678a1712c2 0x236440f8bfd19aa 0xaec4c78897122a 0x19dc2ab8aff072a) (w 0x2fa44d485b51742 0x26bc1e98097136e 0x12a416e8a449573 0x2bfc55c8803106e)) (q (w 0x26bc44b8915072a 0x26a42ab82bb131e 0x17bc4d24a4597d2 0x29161a683d3148a) (w 0x25e413187150135 0x206416381650716 0x26a444b891505a2 0x17fc22c898f0376))) (q (q (w 0x1b5446f89b08e2b 0x363c4d583e906ca 0x20d441d8ad30ee6 0x16d44d283951702) (w 0x26a41e98097136e 0xd3415d898f17d2 0x26bc4b08715135e 0x29144d682bb17d2)) (q (w 0xe121a6c2cf07a6 0x2004253855f01be 0x37e1ca846b0fae 0xe9c14943858cde) (w 0xf4e3868d928527 0xb3c304455f869a 0x118c4bc847705a2 0x2ac44d4455f8abe)))) (q (q (q (w 0x26c22afc9ad0abe 0x1194304466f8d9e 0x11dc36882d11356 0x1174200863a8e2b) (w 0x15ac41485a90282 0x1c544db850d1356 0x26b428084c50e1a 0x17e42f985fb12f2)) (q (w 0x19ba0a0c34d0abe 0xb4430444018b02 0x17ec2fc81411cbe 0x11dc1a689790abe) (w 0x117627389b68283 0x2b620a0c2c70281 0x5042bf850309ce 0x6c439f414188ee))) (q (q (w 0x2e942aa44e78716 0x9540f045559352 0x1bdc333829d0b16 0x4242c18dcb0de6) (w 0x1d7c3948821021a 0xd9467a87df0fb6 0x14045d48dbb016a 0x263c2aa8043088e)) (q (w 0x245446c89a50576 0x26ac1678961112e 0x5044d389ad0a0e 0xea402d41e1928e) (w 0x2d41b2897904c6 0x123c15d82c7169a 0x269c28084d50926 0x16e4b086910282)))))))) (q (q (q (q (q (q (q (w 0xb3c02d82d103c1 0x198442889aa80b7 0x26b436886cf1362 0x128202dc05b136e) (w 0x2e4404c87310366 0xea431985b7078a 0x25e444b891511b2 0x5944d4826312c2)) (q (w 0x26944b08043131e 0x139c50e41e1928e 0xb3c0f089b118d2 0xd342f984d709aa) (w 0xd320f0c097136e 0xa7602d89b3180a 0xaec14e84bf03c1 0xb1c4db851d0a36))) (q (q (w 0x26b402d89b3012e 0x126202dc141134e 0x2b0c4048a170f56 0x78651585231862) (w 0xfec1fb8a6f19dd 0x10c04c81b703c2 0x4dc168894702ca 0x23645a68cb705f2)) (q (w 0x26cc2bf8897122a 0x25846c989a514c6 0x16c26886cd0bf6 0x26a41a68141134e) (w 0x26ac235840083c3 0x26cc0f089b70da2 0x98c4b0898f14c6 0x25e436685fb0752)))) (q (q (q (w 0x269c02d84d1069a 0x10d20f0c9a90282 0x2fc467789b10c7a 0xd94146879b146e) (w 0x78464b8dbb016a 0x14044bc82630752 0x17ec4b08a631366 0x269c02d84d10d9a)) (q (w 0x1c34163834d0282 0x1f4202dc2bb00b6 0x17aa0a0ca250de2 0x1d644d2865d0bf2) (w 0x6c439883f506e6 0xa3405b81011afa 0x30243cc85d50b9e 0x2bf443b82f905f6))) (q (q (w 0x225c48a88d90dc2 0x26dc31e805b069a 0xb444a382c712f2 0xea415d898f04c6) (w 0x40616782c712c2 0x26c43198b490981 0x59404c81b1143a 0xea44c782630086)) (q (w 0xaec63189a512c2 0x17cc38585ef059e 0x16c1a681011366 0x25e44db82d1128e) (w 0x13445574101858e 0x32cc1ec815283c3 0x1ef43b087130e72 0x2dc17f87b90f82))))) (q (q (q (q (w 0x6cc144828d017e 0x245446c898f04c6 0x95415d8979112e 0x1ca43cf81df03c6) (w 0x2fc441388310f92 0x26944b080430752 0x329416789ab1362 0x1c0436886cf1366)) (q (w 0xd3408086dd012e 0x251c163897900b6 0x1344531410185a2 0x343c5b089a882a7) (w 0x243c3ce89a5152e 0xaec4a3898f002a 0x25e44b083a905a2 0x16c163870b059e))) (q (q (w 0xa761a68101134e 0x25e448782cf12c1 0x4044d389a5058e 0x34217fc2d1128e) (w 0x343c1d3870d0f8e 0xd3417f80d18992 0x70a17fc2d1053a 0x540c2874103b2)) (q (w 0x289c6a38109029a 0x2bd43af879f0136 0x2d843f987fd1442 0x23644bc82630186) (w 0x16c1a685d7122a 0x26a40b282971cbe 0x269c168894705fe 0x10d20a6c2c70202)))) (q (q (q (w 0x1fe451b8559180e 0xa744d9805b0902 0x5342fc89a506ea 0x59608089a7069a) (w 0x1af42328de308b9 0xdd414e89b300b6 0x269c1a685f9134a 0xe5c0a681650202)) (q (w 0x40637f8d9280b7 0x1aea0a6c5c908fd 0x63a0b2c269173e 0x19d453e418583f2) (w 0x2bfc33a858483b3 0xa76205838283f3 0x1cc431f81a50ba9 0x12ec1d684b085ff))) (q (q (w 0xe5e3198954869b 0xea6196832f0025 0x274a1ecc6331385 0x18cc4f043f58c66) (w 0xfee2b48df087ef 0x27da200c4db1b59 0x19243df44358c66 0xeb4076445d8c66)) (q (w 0x3bc04340ed8756 0x1aca043c4b50962 0x304447d801304ca 0x3762077c70f11f6) (w 0x3ac02d447f84d2 0x139e29a8ba88993 0x2e2a28dc63313fd 0x318c1fb4555859e)))))) (q (q (q (q (q (w 0x1acc629868e8ab3 0x1b7415d892c8abf 0x161636c8c9a8b07 0xe5a2e4c6811101) (w 0x4a304cd1f07b6 0xe6231dc5710ae6 0xb1c2bb463f8a1a 0x1b7449685550cdf)) (q (w 0xc447083f68aab 0xfd42f9858318ba 0xb1c2bb82f302a6 0xc636e892d11a6) (w 0x10d401884dd072d 0x160c62e831b0aaa 0xc646986dd125a 0x1b7449684dd11a5))) (q (q (w 0x1e7c2e38bb289bb 0x1ffc3f987fd1746 0x119426e83970186 0x1b642bb8c9b04de) (w 0x31740a982c707ea 0xc402d88d30b06 0xfd226ec6dd125a 0x200c518835d0ab2)) (q (w 0x3174462881f0fee 0x1b7449685f30b06 0x10d436e858511a6 0x1b74496866f072e) (w 0x1b74168892c8aab 0x16c26e85550ab3 0x18ac35884390062 0x1b74469892d0be6)))) (q (q (q (w 0x1b7449688d30e16 0x2ecc2e584868063 0xfd4061850d08ca 0x15dc2c18c5d04de) (w 0x1fdc36e892d058e 0xd741fb44dd8f32 0x13740a98c63086a 0x17cc2c18c5d1006)) (q (w 0x1b7449688d30e16 0x318c2a183f489bb 0x158c19083f708ba 0x21dc37986f51b4a) (w 0x15dc2ac839709ba 0x191c64d82c70e16 0x52432e892d0be6 0x3174469803111f6))) (q (q (w 0x16a22ec6dd0b06 0x24b450f84dd8db2 0x160c62e80310cba 0xe5a018c45d0dba) (w 0x2aec104445d85a2 0x33ac6ec455584de 0x146e018851a8b07 0x1c3c13584591ad9)) (q (w 0x1bfe36c88ee8b0b 0x18c38ac2c70159 0xb446068c63097e 0x15442ab8c9b07ee) (w 0x234c38580310c56 0xea39fc6dd125a 0x19bc13781a303b6 0x317416788f51a3e))))) (q (q (q (q (w 0xaec26886330c92 0x146c348873f086a 0x19be36e88d3125a 0x15dc16782d10c11) (w 0x10d42cf82c707b2 0x3464d855108ca 0xc42a5866f07ea 0x182646986dd125a)) (q (w 0x167c35884450d1d 0x17fc22c813109b2 0xe5c02483db07b2 0x1194469870b0c56) (w 0xfd4018800d1936 0xb3c68f86dd125a 0x15dc36e892d0ab2 0x1fdc51880a08263))) (q (q (w 0x1434462881f103a 0x1ac447a89310872 0x18ac379865d0cd6 0x1824469870b1622) (w 0xc40068c9b07ea 0x28628d86dd125a 0x2842ff8c0b07b1 0x4c421a82cf1a3e)) (q (w 0x11942868aed11a6 0x24b4018800d1936 0xb1c2bb83f50dba 0x24b2050c6dd125a) (w 0x234a098c6dd058e 0x1b7449680a10bde 0x146c442845c87eb 0xfd41ec81310aee)))) (q (q (q (w 0xaec62e82cf1a3e 0x26221ac6dd125a 0x10c16980d90346 0xfdc1688397015a) (w 0x31740dd826f086a 0xc416782bb1a3e 0x1b7449680a10a36 0xfd41ec81310aee)) (q (w 0x22141678d1e886b 0x135c1cb81310aee 0x28421a84bf07ee 0xfd41ec86dd125a) (w 0xaec62e40a18a36 0x28636e892d0142 0x1372098c06307d1 0x8e42ed439781d6))) (q (q (w 0x15cc55642398bbe 0xfd62b88dc487b3 0x2adc1c588691321 0xe121fbc66b125e) (w 0xd944444385906a 0x2b4c55985cd0dc2 0x10d441a8b70886b 0xe160218384888b)) (q (w 0x20d45b88a231329 0x146e56984c088bb 0x266c163897708ba 0xb3c4af445d9332) (w 0x3354192445d88ba 0x78c1158cb7158a 0x1d74411872903be 0x68c260882f1062))))))) (q (q (q (q (q (q (w 0x25dc4ca88cf0086 0xb1c631895f1322 0x11742f982cf194a 0x251444989111332) (w 0x363c4cb43258e16 0x20ec1b2877307d2 0x266c33583f7174e 0x1e143c743f782a6)) (q (w 0x21b4105823104b2 0x1e7c0dc833d03c6 0x20c45528a4d0e52 0x68c2608365104e) (w 0x26541638977015a 0x124348866b07ee 0x10c1da81531336 0xc9426882cf12be))) (q (q (w 0xd9443941b9928a 0x11644348aa70716 0x12433581b91322 0x54c268899b059e) (w 0xb44050899d064a 0x2e62118c2bb0373 0x141c2358add0c3a 0x21dc621873284b3)) (q (w 0xfde05c8d7c864b 0x30243fb85cd090a 0x25dc18d8d2888bb 0x2acc16a82bb04c6) (w 0x131407545599316 0x260a2acc5591316 0x15de25f84c5123e 0x2d741d883f71151)))) (q (q (q (w 0x18f42bb898a87ef 0x29dc06d80aa8aef 0x58c2d585111956 0x1af42dd85b90baa) (w 0x10d41b2861f016a 0x140416a8dbb1752 0xfdc4be40ab95a6 0x34a45698a870156)) (q (w 0xb44651894312f6 0x2f6418d80eb0e1a 0x15dc4c582bb04c6 0x31c43718b0505ee) (w 0x234444782d50ab2 0x26244ae863d121a 0x214c6bc40ab9022 0x34b469984351b12))) (q (q (w 0x18f4348890d111e 0xd9a0b1c9790dae 0x2a6415543678a1a 0x30c1fbc5b506ea) (w 0x6ec11b87248ab3 0x15de2358dd0846f 0x37642d48405091d 0x1b5c72d459f80d2)) (q (w 0x100c0cf80aa8b57 0x14346f145db80b6 0x122c1c184948bbf 0x12d42b985ff9bee) (w 0x2aa304c4c517f2 0x18a431584030afa 0x97402d86db03f6 0x13ec57c8a530026))))) (q (q (q (q (w 0x376429b874707ce 0xeb42f183ab0a6a 0xfa424788b90bf6 0x318c16382d1015a) (w 0x239a12ec0b5098a 0xeb60d1828d04de 0x4dc1d681631311 0x1e7c43c86e11cfe)) (q (w 0x4de0f38831146e 0x38e20b1cb3912e1 0x1b5c72d8163026e 0xd0c37785db05aa) (w 0x389c2fd859f0a96 0x369c032806707d6 0xd7c1c08c61188a 0xb4405a825d06ca))) (q (q (w 0x4de2628c63058e 0x4da0b1c4c51975 0x4de63181630576 0x58e07f87470565) (w 0xafc15484af0c15 0x2fe426284b518c6 0x37dc273425d826e 0x12d42b9825d0c12)) (q (w 0xb44262813717f2 0x97636b8a0a826f 0x18a209bc70d026d 0x28fc51941fb83f6) (w 0xace0708c308553 0x17c20a3c507028d 0xe0632e8693192a 0x163c47c88b70875)))) (q (q (q (w 0x1b8410d8ad70aa2 0x35fc40f43ad8dca 0x207c43b83ac87d7 0x10ee1ba88d6875b) (w 0x122a257c2f30411 0x13145fc84b50ae6 0xfb61f68a0489cf 0x281c5078b491bcd)) (q (w 0x17e46de44fb9cb6 0x2b5c0ba8a2c8bb7 0x30240d088230f86 0x15441d684fb10f6) (w 0x396c6938507184a 0x5d649a88b711f2 0xeb626082c71311 0xb1c4f1886b1311))) (q (q (w 0x1be415d8137133e 0x278c3788bda89f7 0xaec09b84fb133e 0x2bd4370850d13aa) (w 0x209c51b8a2110f2 0x25c44f78175075a 0x19cc33886f9138a 0x17ec2ed85b70cc2)) (q (w 0x335a0bacdbd1cb6 0x31621d6c54d1ad2 0x154409a417582ea 0x2d6209ac5070dc2) (w 0x4dc4ce89e10646 0x14343df89d30576 0xacc4f044fb8a22 0x200c15d8137133a)))))) (q (q (q (q (q (w 0x1b84592887713a6 0x27dc17d82f909f6 0x19a43338135196e 0x270c16389870346) (w 0x25bc6898a0713da 0x17ec2ed81751416 0x2cd209acdbd1cb6 0x5020bac2cb0db2)) (q (w 0x5d42cd858f15ae 0x1b8443d8ab31046 0x19a44b7893111ea 0x1b2c2474141940e) (w 0x331c0a0850107ae 0x18c72d85d70afe 0x17ec2ed89c30caa 0x50609a8dbd1416))) (q (q (w 0x23dc39e8cb91829 0x2c7c39841758762 0x5d443b8c0908ba 0x6b4231851f0a42) (w 0xb1c0f3417586ea 0xe2c1df87d715a6 0x5d44f0856b17f2 0x24c445988f50086)) (q (w 0x16c4e1837512de 0x4c41ac8d130db2 0x19a4333814113ee 0x176c2fd8a071416) (w 0x36f409a8e5b0caa 0xb541638b3c8283 0x5043308dbd0bf6 0x504330813516f2)))) (q (q (q (w 0x26645bf8982826b 0x5064f4896b13ee 0xfc4c88bed12f5 0x26f44e189631376) (w 0x140c5e4403f938a 0x79e168884a835b 0x19846de85fb1669 0x4d414081e70da6)) (q (w 0xd646de85f90bf6 0x10542878cf683cf 0x18dc31a81a7025a 0x28e402183750fae) (w 0x27bc4b889c5100e 0x16dc45b89350df2 0x17ec09a86d10cc2 0x69e1ac8dbd0bf2))) (q (q (w 0xf0c1df838b0701 0xdd450387790fae 0x270c16889550086 0x36f42fd896f0bf2) (w 0x30428587348567 0x16ec05c871b0902 0x201c58f84850b72 0xdd41598ad3150e)) (q (w 0x27b44b789c312aa 0x281c47a88b31262 0x4d436882d1034e 0xd646de85f90bf6) (w 0x9dc15a899c8173 0xf6c69686d300b6 0x270c2fd896f026a 0x267a0d3cdbd0bf2))))) (q (q (q (q (w 0x16c13b8661056a 0x4d40f38d2d0da6 0x69c4aa41e78172 0xd6405c82d103ce) (w 0x27bc33089ec8173 0x12640d98c18834f 0x1e8c0ef82bb133e 0x34b40d18bd30ef2)) (q (w 0x278c02184bf058e 0x22dc49a86f912e2 0x1984339867111f2 0x36f42fc856d0bf6) (w 0xd6423586c10d7a 0x4d436881a708ca 0xb1c3698b3483cf 0x36f40f382b38bf6))) (q (q (w 0x35cc61841e7826a 0xe062b08bee8597 0x1b4c4cf89e300b6 0x10ba1d8c2bb026e) (w 0xec469385510576 0x4d436881a70bf2 0x2e66de81e70172 0x79e09a82b31b79)) (q (w 0x79a159c6d319b1 0x1be205cc0b90cc2 0x2e616880b90b36 0x319c4f0846b0565) (w 0x1b440d38c3918c6 0x2e438082bb05a2 0x11942b082b283cf 0x2ac4068801e8567)))) (q (q (q (w 0x79c1ac82b313c2 0x26744b7859b04de 0xaec16782d11a5a 0x19846de80b9058e) (w 0x30ea00fc6d1034e 0x19145c941e78716 0x2acc44c425584aa 0x155c3e887bf15a6)) (q (w 0x19a42c5855d0de2 0x24c445988f50cce 0x1bfc21f42b38cc2 0x270c09e89e10aae) (w 0x16c17d82f90566 0x396c0d1888d196e 0x175c167896f0092 0x22cc47a86691b7a))) (q (q (w 0x15fc330801f1416 0xace1638d2d0b36 0xdc42be84dd13d9 0xb1c69680c30062) (w 0x282c2cd82b306b2 0xace6de8661003e 0x7c50580311b79 0x137447740318cc2)) (q (w 0x2acc01886e10a8e 0xb1c69682b3103a 0x198400f8a0b0afe 0x27dc05c81e08063) (w 0x25ba018c6610062 0x52159c661059e 0x1b840d188770f32 0x282c15d8e5b133a))))))))) (q (q (q (q (q (q (q (q (w 0xd64330859b003e 0xace69682b30062 0x1b6402d8e5b0af9 0x30c159850d13da) (w 0x166c00f8a0b1a5a 0xb1c01883590cc2 0x734009401f85a2 0x1cc417c8cce8063)) (q (w 0x208c69486f119aa 0x1ccc39e887b1566 0x1e643d28c3f0932 0x34b4192826f0ada) (w 0xb1c4b8899f01a2 0x23e425f82cf0576 0x1be41688935116e 0x7c50386710ce6))) (q (q (w 0x2e46de81e11a4e 0x26c2f684a8839b 0xc9407087a51006 0x23e432e82bb133e) (w 0x34b437c8935116e 0x349c0e689e31c8e 0x2e46de8a0703c2 0x2b820e6c2c7003e)) (q (w 0x38c4257831b0f32 0x30c36e805b1552 0x2db2159c6f904de 0x11941b887ff0c26) (w 0x9bc15986d9034e 0x30c50382bb133e 0x7c37c82c71a5a 0x318a0e6c1cd06b2)))) (q (q (q (w 0x73450780b90e02 0xb1c22f42b3803e 0x2fec1b582d104ee 0xacc1ac82bb133e) (w 0x7c0e68a0f0172 0x36f405c865d15c6 0x32fc5fd40b9859e 0x11ac25288090f56)) (q (w 0x2e44f180e10ac2 0x1b440d382bb133e 0x7c37c81cd141e 0x2e614e8494803f) (w 0x36420d3c1db1069 0x1b0446e41cd8e12 0xa7656a8a7a83b7 0x1e5c51e823901bd))) (q (q (w 0x17fa06fc3950f36 0x12fc45184b502d6 0x12fc60287148567 0x17e2ee805e86b3) (w 0x1c6a087c10f05a5 0xdcc39a828d016e 0x95462486bf0b76 0x1e7465785cf19de)) (q (w 0x68c417887b10b6 0x192451442558c7a 0x2872115c22b0c8e 0x15144f143b18be6) (w 0x1be44ea89ef133e 0x27bc2a889f8877f 0x329c01989ea87af 0xf5e12783d70aa2))))) (q (q (q (q (w 0x378c243809f0e31 0xfbc1b783e4882b 0x54450b87e3082a 0x1bcc37b823b0cce) (w 0x18f437088770fee 0x38b437043e589e2 0x27ca1f7c0330c7a 0xd1412585610066)) (q (w 0x191c5a485e68497 0x10be00f86f2882b 0x6644d5443f8dae 0x4320ccc9691302) (w 0x13ba22ec12f0266 0x3ea210c41b0842 0x5ae5ff8a7102d6 0x26a22fc2f103ed))) (q (q (w 0x16e459d44a996fa 0x9c440388c31106 0x46c0c684ac895f 0x1ebc25787650f0e) (w 0x151c036806b009a 0x63613888071566 0x63405e85c7051d 0x2acc2a38797100e)) (q (w 0x63613882f30a1a 0x9c40c6847b0515 0x2acc5bb879705e6 0x151c36a80a0831b) (w 0x17dc6e344af9566 0x13ee2e3854689bb 0x11ac4908d63192d 0x9c452f84fb100e)))) (q (q (q (w 0x24a43cb818d123a 0x2acc257892514fe 0x1e1c0fb418d85e6 0x24942748cb309f7) (w 0x2842e388070daa 0x2acc2a386e516f6 0x67446188830f5e 0x63405a804f051e)) (q (w 0x6363cb82f304e2 0x36ca2a2c6110141 0x297c140886d1912 0x153617982710516) (w 0x15763cb82d1059e 0x25a22b6c79714bd 0x12bc2b681a3059e 0x12be55982f314fe))) (q (q (w 0x1fd40d182cf12d5 0x12be3cb82f3095e 0x32ac28886470dcd 0x16fc1c4820d030e) (w 0x25b44b48c1b0636 0x1ebc559895f119a 0x9c452f8a73031a 0x2bcc436879705e6)) (q (w 0xaec167828b016a 0x13443cb82f304e2 0x40c257855d02a6 0x32cc0c384ac841b) (w 0x1dc0e944af89d2 0x17a422984590486 0x1de35886b30bd6 0x90e47e88bb1431)))))) (q (q (q (q (q (w 0x151655985450a8d 0x36fa1c4c2350711 0x151c3d78271095e 0x1cd455982f30dca) (w 0xffc013818d0a26 0x151c10c82f30dca 0x7da257c56d1566 0x12bc27480030a8a)) (q (w 0x1e5c145847b0a46 0x1ce43c5857f0f5e 0xffc2e388070432 0x2acc17986e50a8e) (w 0x9c40c6856d004e 0x29fc5bd8b8e8a47 0x4038800311da 0x1cc0a883888003))) (q (q (w 0x2dec0fb80a90236 0x1c743b387af04e2 0x63401387390f16 0x86417986e507fe) (w 0xe2b68ab30a8e 0xb84173831f0235 0x12bc0018007030e 0x148c2e388070002)) (q (w 0x1c7439c87670f16 0x9c0c687af04e2 0x1b941ff856d0432 0x30f4559854705e6) (w 0x1e5c55982f30dca 0x134c26383c68003 0x1e26182928007 0x9e0348dd91595)))) (q (q (q (w 0x5ec2d3867d1c65 0x1ce456858880e3 0x6d457584230735 0x327412b40a98b82) (w 0x7de367893c8237 0x24e210cc0f91c2d 0x1b5c48a4257858e 0x21546b881f68527)) (q (w 0x75c12b8b030ef6 0x287449c85f3126a 0x24404681dc83ef 0x63414941dd8346) (w 0x7dc0d881dd0ef2 0x77648686cf127a 0x243442a877b1a0d 0x77449a863d0d3a))) (q (q (w 0x1b3c49e80910126 0x245436c892483bb 0x77612b81dc83ef 0x244049862d0d31) (w 0x1ac3df8691003e 0x1bc028806d009a 0x1ffc0fb4293809e 0x4343ab8a87031a)) (q (w 0x54c482891d0186 0x636046808f05a2 0x7de28b88c90409 0x1a64102cd6b10a9) (w 0x6341c4c935003e 0x1efc31980910126 0x1b4026806b03ba 0x636027806f00a2))))) (q (q (q (q (w 0x384085851b0ead 0x1efc046808f0462 0x1ac036806f009a 0x24141c4804f00a2) (w 0x2474048809305a2 0x634494892103ee 0x13403587bf0c66 0x13c037805100da)) (q (w 0xe220fbc1dd121a 0x1ac3df80910126 0x1bc028806d009a 0x1b82049c1dd009e) (w 0x30c28b810d10fa 0xb446318905123a 0x7dc04985f30e16 0x23c319818d1252))) (q (q (w 0x13403587bf011a 0x13c037805100da 0x24e0ee8257121a 0x1ac3df82050525) (w 0x1bc028806d009a 0x77412b890d009e 0x24c49e8097126a 0xeac27340939272)) (q (w 0x7761bd848e831b 0x244407081bb0951 0x382415d89051242 0x24ec046808f05a2) (w 0x1bc02680510126 0x7de035806d009e 0x24ec048808d16dd 0x1bc02680510126)))) (q (q (q (w 0x170c035806d009e 0x1ffa046c7df0e52 0x30c4928b2b1216 0xd64482891d001a) (w 0x35dc27c836505a2 0x24340fb8919011a 0x236049808f058e 0x14404980331275)) (q (w 0x1b4027806f009a 0x236046893500d6 0x24340cf86d31229 0x16d43928911056a) (w 0x1a6c42a883703ae 0x24f404b89350cc6 0x144049893b011a 0x1b4027806f009a))) (q (q (w 0xc42026c93900d6 0x13e2c2824d0ca2 0x34a2028c5351aa1 0x114c009406b8002) (w 0x1c3c1a786b902f6 0x2424167893880db 0xe34023404d809a 0x31e2011c04d0046)) (q (w 0x158431f406f8a3e 0x23e47889e6811b 0x2461c384290d71 0x24e4f7809713e1) (w 0x260a0fbc6031b8d 0x1e5c560420599da 0x20042858ad3150e 0x93602684a30732))))))) (q (q (q (q (q (q (w 0x34212bc2790765 0x26a149c5f905a2 0x1ddc5108037006a 0x30c68440359aba) (w 0xd415d88d4806f 0xb3c46682c711a2 0x15c41a6403591fa 0xdee0b085b0869b)) (q (w 0xf921c3c17f0801 0x1b8443887c91762 0x1434232863d107e 0xaa1c4c04d006a) (w 0xae01a823b17fa 0x155c562829b0949 0x8f410e429b8d82 0x8f62f289b4843b))) (q (q (w 0x21921c6c46b0701 0x37ca1cdcdd9099e 0x29021d9cdd910c6 0x17d454043c789b6) (w 0xf2463985d087cb 0x78a1ffcde713b2 0x209c3bb88670456 0x35341b9836904ea)) (q (w 0xa740a188391a46 0x224c4a2804301be 0xe542da895f0346 0x37e02680350ac2) (w 0x2d0a0a1c04d1435 0x297214ec035009a 0x1343984401809a 0x10a60268a2a8847)))) (q (q (q (w 0x15a251c04d0e69 0x13439c4057809a 0xd402680748953 0xd4026873680eb) (w 0xd4026871e895f 0x13401a873c89b7 0xd4026874089cf 0xd40268a1689f3)) (q (w 0x148e01a87128a37 0x332a2a2c0350e35 0x1c5a2aec035009a 0xd4005456d806a) (w 0x15f601a8b888017 0x32e22c5c035127d 0x13d22cdc04d006a 0x1c6227ac04d006a))) (q (q (w 0x13468b45a7806a 0x170e01a8ce88b7f 0x2a8a2edc04d14cd 0xd449545e5809a) (w 0xd402683528bdb 0xd40268a7686a7 0x13401a8d228bff 0x184e01a8cb28c13)) (q (w 0x4ae01a804d0255 0x191601a804d1099 0x2272299c04d0a65 0x35f2331c035009a) (w 0x134655466f806a 0xd47144699806a 0xd4057469b809a 0xd409c40af809a))))) (q (q (q (q (w 0x1a760268d888273 0x1b2e02680351799 0x12821dcc0350771 0x13441544a1806a) (w 0xbe026802e8dff 0xa0e02680350505 0x34521f9c04d07e5 0x19b2389c035009a)) (q (w 0xd9a336c035009a 0x217a1b3c035009a 0xd44054715806a 0x1341aa4717809a) (w 0x1343e24355806a 0x1344634719806a 0xee01a803a8e37 0x8be0268035045d))) (q (q (w 0xdb6026803506d9 0x1c7602680350fa5 0x95601a804d04a9 0xc9601a804d0649) (w 0xeb601a804d0759 0xe12115c04d0455 0x5d21c2c035009a 0xbfa0bac04d006a)) (q (w 0x13471b42ff809a 0x13602682428e3f 0x95a121c0350499 0x3841524035806a) (w 0x158412589ee849b 0x2dc2a2424b868a 0x1e5c44c828d0946 0x95e0d18ad31566)))) (q (q (q (w 0x300c40486bf1b15 0xe540dd80e116d6 0x1cc62738422854b 0x252c4e582a51371) (w 0x148c211473392ca 0x13bc5f283f28e6b 0xfce407887709e2 0x4be09780c118b5)) (q (w 0x26022bac57500b5 0x13e239bc97f08d6 0xd7401547398a8a 0x1d2c1918801103a) (w 0x1cf62358b59100e 0x322015c81f0055 0x624224828d05f6 0x13e43cc874d0a8a))) (q (q (w 0x38c137823b0056 0xb742b38b4101ca 0x9bc283873d08d6 0x1b940a387148057) (w 0x20044018ab3103e 0x254444385070056 0x11dc26a84d71292 0x3260a481188057)) (q (w 0x128a071cbcf0965 0x13dc27986130a12 0x4666b2871c81cb 0x1b8203fc07f1411) (w 0x7c03f41478142 0x88c00e81a880ff 0x12cc0a28c6e8293 0x62603e8492828b)))))) (q (q (q (q (q (w 0xaca0d4c2a90675 0x32fa111c40b18c2 0x1a52154cbe51952 0x16c36b8e5b003e) (w 0x300451088550552 0xaa602183c10faa 0x6a2169cb5305a5 0x10c079433b8636)) (q (w 0x1d743b98109165a 0x38416780cd0f52 0x7c40f7871c819b 0x323c2f18ade81e7) (w 0x17d4340874e8817 0x11266958bff14e2 0x70226bc31119e1 0x23920e0c4f90eea))) (q (q (w 0x18bc5ca45678c5a 0x27b44f489ef003e 0x36ec1698ba88bc7 0xb3c369819885a7) (w 0xa4c4f5462f812e 0x1b5c0504695937a 0xb4416385988e2b 0x11dc4cb82cf1c12)) (q (w 0x22c34a45998576 0x20542cc89ef0066 0x22e4f984770afe 0xb1c4c08a2f19c9) (w 0x11dc40a82bb132e 0x22c4ed857f18ce 0xac2045c2c70c5e 0x1b4c02d82c70afe)))) (q (q (q (w 0x214c21a89da8b33 0x27b42f18ba50b6e 0x10d631e86910afe 0x10d22f1c6670a35) (w 0x22c4e689bd0dae 0x27b221ac59913e6 0xa4c4ed86d7174a 0xcc4f58691086a)) (q (w 0xb1c0cc859913e6 0x4e221ac2cf0d22 0x310c0f186f30ab6 0x30d43948325036e) (w 0xf1426088311812 0x27cc45389ed0462 0x17bc4de80430126 0x253c16789690346))) (q (q (w 0x95a118c9ef05a2 0x19e212bc6bf0b76 0x2b1c11d80f109ea 0x276c6338ac51742) (w 0x95c2e8836506b2 0x2b4c3ae87dd195e 0x212469b87790efe 0x312430384290f1e)) (q (w 0x15fc45388770532 0x26f4021809313e6 0xb3c4b481a30bde 0x18444f782d1129e) (w 0x22c4e684350462 0x2f441d889ea81e3 0x78c6a681b10456 0x30243bd879903be))))) (q (q (q (q (w 0x229c0d1823101e2 0x253c021809313e6 0x26f4167896905a2 0x273421a89ef0bde) (w 0xb1c4c0408b8116 0xf8a045c08b01e3 0x1e0c3f081f50012 0xbec12984130846)) (q (w 0x30dc5a58bbd07e2 0x214c5288bb717c6 0x28dc5698a4d10f2 0x19845f883c5104e) (w 0xb541678969114e 0x2eca115c6d313e6 0x2734168894f0bba 0x68c0e68153137a))) (q (q (w 0x31fa118c2cf12d2 0x296c11889eb199a 0x1304418879f104e 0x22c4f4822b13de) (w 0x1b4c4f982cf12d2 0x8ae36b80f113da 0x2e743cb86490075 0xee0d1826f0512)) (q (w 0xb3c34882c70331 0xbcc01d41998456 0xaec4f58981132e 0xb3c4b48153058e) (w 0x8ac02d808b13d2 0x94e04989f313de 0xb3c4b4803b18fd 0x66404989f305e6)))) (q (q (q (w 0xda01dc22b00b6 0x1e6c4de894f146e 0x27ac11881cd05a2 0x27a416789690076) (w 0x94c4e689ef0116 0x27c401bc0f10332 0xe9422883d48077 0x24e1b984228117)) (q (w 0x9ac2fb80910bd1 0x2f406287348123 0x6663c2851a81e3 0x319c115c2cf072d) (w 0x11945a34231858e 0x9161228b7484a7 0x38fa003c0070019 0x95e36b86d9194e))) (q (q (w 0x1b5432a806303c1 0x95c747439787d2 0x1b541cb89fd056a 0x16d40d3872484af) (w 0x95c36c8402834f 0xf5c5804257859e 0x283c1da81af026e 0x26320d7c257140a)) (q (w 0xaec16389a3034e 0xb3c4ba8a0507da 0x6be0d78beb09aa 0x30a212bcda5006d) (w 0xb4472682970dae 0xe5e4f3803708d6 0x207c1d686411555 0xe96402880317ea)))))))) (q (q (q (q (q (q (w 0x1bcc03f83971959 0x1bcc03f86d51c9a 0x17ec0f043979c9a 0x1dba1d6c397035e) (w 0x2b0c1918179095e 0x32d401b8b590596 0x26405a80bf036e 0x10c070826f1aaa)) (q (w 0x27244d1898d19b6 0x25d41e982bb058e 0x279c1cb857f075a 0x6bc50782d112b6) (w 0xd941f5858e8597 0x2d45d484950a02 0x1a944fe8d55194e 0x256c4e481370086))) (q (q (w 0x25d416584bf05a2 0xf4c09e4397941e 0x12d41c582a8827b 0x283c25f839701b2) (w 0x272416581370d4a 0x336c4ba82d112b6 0x100c36c898d04de 0x12409e82c71346)) (q (w 0xaec16581af05a2 0x4f63b4813681b3 0x8da06cc2cf01b1 0x6be50283ed0b6a) (w 0x78c14488251235 0x1ca43cf87ab0216 0x9bc14082970ebe 0x42e4ad89e701c2)))) (q (q (q (w 0x174434584a10125 0xf2408588310d86 0x6cc05f8a1d1416 0x38404c8d550362) (w 0x318c4e489e70086 0x17cc45f870b0bde 0x9bc168895b01b2 0x24e163898d0346)) (q (w 0x26620c84e70d89 0xb3c4ba80931959 0x25d40ed82a48127 0xb444ad89e7059e) (w 0x268c0498a050b6a 0x88c366410b8576 0xb4c25f870b06b2 0xaec06c809303b7))) (q (q (w 0x24e4e4810b05a2 0x24e04985ef01b1 0xb1c4ba890f1319 0xb3c4e4809313b2) (w 0x36616889a312b6 0x362085c2c71319 0xb043884237856a 0x282c1ff88310f3e)) (q (w 0x9c41678cdb0daa 0x1b6402d8237131a 0xa9606c809313b2 0x29aa154c2bf01b1) (w 0x119406c82370582 0x24c4ec82a5006e 0x95c4f340d98552 0x90c1c585f916e6))))) (q (q (q (q (w 0xdc4f38249011e 0xb444ad80c312ea 0x364163898d13b2 0x9bc0d7408f8126) (w 0x256c0478cad01c2 0x25d4163898d05a2 0xdbc336408f93ce 0x20045438bc10906)) (q (w 0x23e167808e835f 0x1b6416782c70805 0x159438c408f811e 0x7e434486f30dea) (w 0x2f4211bc5b5106a 0x67c11b8ad30b56 0xdc50283ed0806 0x26344ba808f000e))) (q (q (w 0xa5c04980d9058e 0x8de04780d90ed2 0x95e06c870d1a1d 0x95c50283ed18ed) (w 0x263411b89a304de 0xdc2328975058e 0x276404780d9000e 0x205a003c2cf0126)) (q (w 0x1c4fe8293001a 0x1e06c8093011e 0x28147328c2304b9 0x24c00689fd194e) (w 0x734167810b0502 0xba047c0d9000e 0x27f47268cad17de 0x343c4f38249039a)))) (q (q (q (w 0x22fc168870b12b6 0xb1c4c680d913b2 0x1e0038093011e 0x2c3c3cf8a3b1a79) (w 0x68c5f885811062 0x28044c289ff04de 0x2eda017c99b12da 0x23e5268ba309d6)) (q (w 0x25c367801f0de9 0x2f446ab8b9c8127 0x2674271897712be 0x16c131831b133e) (w 0x7c01780930da6 0x1b4404b82c70d9e 0x136443086050202 0x24e00382bb005f))) (q (q (w 0x1cd206cc465170d 0x9f41f083dd03de 0x29345d186210c46 0x1bec2b2851a8217) (w 0x8de13f82db0ada 0x209c13f80c10215 0x57c20e8c57175a 0x119444789871a66)) (q (w 0x25bc3168c568183 0x215c060827107b6 0x15e4060410b88ca 0xb44085836b0c16) (w 0xdc04b86cf003e 0x1492060c2cf0da2 0x25ec4e18271059e 0x25c36780c1138a)))))) (q (q (q (q (w 0x306368803708ca 0x255c10382711c5d 0x1194060894312aa 0xdc36782d1012e) (w 0x23c37d40c18da2 0xb3c6d985cf104e 0x9c42db82bb023e 0x27544be89d3184e)) (q (w 0x1b3c00f805b0182 0x3063688037012e 0x259c0d18c8117e1 0x138a085c9e113c6) (w 0x47e1db86fb0636 0x16dc4ce80cd12a9 0x42c2358561023e 0x42e04b801f0da2))) (q (q (w 0x1cdc4bf80cd12ed 0x2d401f810b1286 0x98c2498365059e 0x14dc26882bb091e) (w 0xb4404b80c1026e 0x1b4401b86cf00b6 0xcec4ef403f858e 0x27844f1899512ce)) (q (w 0xa843d081088183 0x1c049803e819b 0x264c2db80d88127 0x26744bb89451322) (w 0x1c36980928217 0x47e262894c8127 0x258a0afc6d3000d 0xb3c58b4207953a)))) (q (q (w 0x1194124c951137e 0x5e43b1876a84af 0x25ac5958125014a 0x1e543d682cf1836) (w 0x30c1048499197e 0xdc36c852f00b6 0x1af45e340a58502 0xafc124896b024b)) (w 0x1d5c3d180a51332 0x16c29782f3041a 0xa0412b80370db2 0x52c951137e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,1117016417209884755),(2,123156577083445),(3,16913473660),(5,1842008533760098308),(6,136904634491092),(7,62129588363351),(8,6815701749346197538292087801585689),(9,13825851550),(10,11363577185613537116185),(11,1085498367181136041),(12,981874339568910491),(13,626462949805720937454579925144),(15,136905305702511),(16,563000534916046884),(17,2804229382568962916361),(19,8302007727800288903324),(21,338958460238946971485510730311807187460120),(22,1067474619869798548),(23,1139547610023534774),(24,8560329694975859384478),(25,8389533799),(26,1787965339641208836),(27,16711893082),(28,1053968770064572488),(29,1785946),(30,873798943896756375),(31,1139547610023526586),(32,1711436585461620827),(34,145140366901257),(35,145140367032329),(36,11275534473),(37,13423018121),(38,74956278805445373977673746),(39,9445872508951267451049),(40,8892344072205713907872),(41,1080992019110387912),(43,1842014031989407748),(44,24025817135),(45,16711630906),(46,188572821504050),(47,3579051196403711025177),(48,3984938101825159331860),(49,129758010237125),(52,13691617436),(53,534855081346053839118131437618),(54,596759038582123027520885751982),(55,1531292598487629901),(56,72846488553453821007102113),(57,871611341558262914637089013792),(58,222656339492894),(59,42540184515162581869021976614397198504),(60,195720317820963),(61,10330424396851120906248),(62,959373385405841557),(63,16108044399),(64,8265123229802445840438),(67,8560329700476840362137),(68,4169401061505367711817),(69,72846340961481884079562888),(70,4612095893827939254292),(71,124825760321310163221569586),(72,77380144857963515126284457),(73,16711950460),(74,1135039062929227830),(75,16980582641),(76,4132435505867030642718),(77,1396146124611698710),(78,13020446739),(80,15704498285),(82,616561846789400041486648254517),(84,886463599383047497444481114147),(85,623994323281919228295040688180),(86,5050889509017264529007674656194712),(87,6896247071901274332296635362852868),(88,3984938120519206076466),(89,9445818463005819003055),(92,8154433775210545561748),(96,4868357730335917113768215262486578),(99,13355929156956256428111),(100,10404679761800655495186),(101,229253879078947),(102,18740379571068586999054344),(103,959378882359926933),(104,75264487753128168283250840),(106,131957100691550),(107,102761830983068566870712357),(108,32644613101307735023460377),(111,16626454594148147814160449343385750964273840308277),(113,8191327264457073377433),(114,57491078444189398967406892503074553860),(115,3615944689500274704420),(116,10256777031044749778962),(117,123157383282747),(118,72846340961481333786484887),(119,8892393620598916128926),(120,210472778704296257388619669508),(121,264946674236744958718098243588),(122,968380583385489559),(123,968380584794800279),(125,819744752983539863),(126,209465354575908),(127,878300893853974677),(128,1139547610426384585),(129,136905304268853),(131,981901279079587892),(133,4746608794284154286746006100598838),(135,616563660731806546457431056533),(136,9445818436616130519200),(140,3858174576317636185872762697997317640739340292),(141,1369156412416294952),(142,873787398823321755),(143,9187491977930727931928),(144,481941791085092937),(145,1139543208217796667),(146,25692736155122867452133417),(149,57491017589530227767376192838092308498),(150,3615976216347537866802),(151,27808430166957708137406472),(152,9187541526327622066389),(154,9298280541413929984111),(155,9187559536327413899464),(156,4132421980222996709406),(157,8892393595856011739300),(158,9187559539626619887829),(160,4746638510285263324147231394365527),(161,255039224581488759049782706180),(162,39881403965418965182955435152184115349),(163,208922913775708),(164,130305215496357),(165,270367),(166,93090940984534540164177970),(169,1121528813870391509),(171,170427993702431),(173,77379554485579865845629104),(174,819743653069250709),(175,16711639164),(176,1153044112771252383),(177,65289927250953363277414549),(178,77380144830929270696419488),(180,1535781354506510389),(181,69823399142073763710132376),(186,1393950400484354933736733242378864910888280068),(187,158331889221656),(192,1008894837821505688),(194,578529539658616447770048764928558920663075),(196,8117540287062723698850),(197,1135039062928982040),(198,75264155680200846684373144),(199,128451984121095870547787811),(200,8892344075504383033497),(202,1135039059707355190),(204,164382223220766),(207,131952670105653),(211,65289853067617963254128681),(212,34156102471249898200514601),(213,39216972425023949205077171292744253602),(214,102767550005180365070360661),(215,103668857434221508463075410),(220,75264524655613617137229878),(223,1612350795918270511),(224,23576045938032805247467550),(225,14647174186978827886626),(226,1040449724912836771),(227,8892393620048757522607),(228,8781690621113876734121),(229,1085496718316200105),(230,136905372737737),(233,819750800968704162),(234,4612172463818503004233),(236,1612345298024783945),(237,616566985831221823245229932696),(238,990910679573143747),(240,136904768757973),(242,32342234072452586625490969),(243,188029843759191),(246,8855392020768249675860),(251,9445818464107209760937),(252,196819494387791),(253,8781713157803979694253),(254,71335294173754012357468323),(256,1058459173606678686),(257,8892389116999288594608),(258,1008923976355536948),(259,841859679203829921034656981032),(262,1878137942200246325),(264,1139534415213011092),(265,14021182889409192509485),(266,1116927346164015145),(268,8818602140153620652183),(270,131953275003048),(273,5050896938168657515807610586448024),(277,136904231837876),(279,1751961284318208030),(280,136904231796831),(282,1342130966160039973),(283,18278730834455121135924400114744180740),(284,1612345298024710191),(285,770095),(286,136351925583923),(287,9445818463007429484711),(288,524947029663407551148345409590),(289,1906771834127679851505444343586836),(290,100067035119783),(293,9298240003518651613279),(294,11437373172956054994969),(295,1135039062929571936),(297,3984960641266524790857),(298,8681180829528469687773634777784324),(300,2535576055790125327142042586505266),(301,1369155862660481064),(304,8781690615065019236521),(305,102266796671027),(310,529902417262090702789009915986),(321,126035128862781461175377924),(329,1121528264114495689),(332,208915598319661),(333,1540284404713578547),(334,7017978670445036409790575547867140),(337,9187491980684071403680),(339,120960574849045),(341,1927594522087743541),(344,136904231518267),(345,616559127186155482906608713880),(356,1139547609352544425),(361,616563660916283001540808458392),(366,1540282755446284355),(369,846820507485345317393741307986),(375,1531274456948449348),(383,960749069052707266935260413956),(388,13691756725),(389,9335137998565105336489),(391,139104395952301),(392,16980213949),(393,1135019818724311220),(402,1039907416027241510930628386820),(405,113262516986030),(408,633898146676441620065180836031),(409,14020642490993509113948),(411,1067474072463122637),(414,13355938164705535516714),(415,136904231419963),(418,1135039062929490006),(420,8302034753247350751421),(422,1040455223410860239),(425,3136257270044453732370),(426,235231277369251942769885536290),(430,12618009845614806229017),(432,72846082662030505810575548),(435,6896328777757587960723098902405124),(438,973128469260990032959909281796),(440,563009333156814868),(444,963870383198134326),(445,633893310161398315570353668255),(446,52178243255081260602010120081843200026),(448,3357699279666656239641),(449,112163609419970),(450,69122127675641536167196642308362936345),(451,1085491220020011161),(452,4612194976868434878468),(454,409875398806396953),(460,3468402264857574424596),(461,1013427027637084332),(462,30830375736082308503060484),(463,12027736550504854511682),(466,3824731625296585496550646620118316942222368772),(468,13825990839),(471,963883583378350274),(473,8301994212053134778540),(475,486442641329258546),(476,1042465502581863159758189944836),(478,767592345487607844760214749246),(479,5050914268422476248418839809622069),(482,68726657818669),(483,574472188312593557670917079208),(489,136904701649097),(492,1013428677844066463),(493,3136315827835799674905),(498,1085494518890553545),(500,1121520016971964612),(503,114857251058350690663276629),(505,8518921546956674294852568243142660),(506,1013428127954231497),(507,31132976170904537451110420),(509,188022327492639),(510,1085494518219350169),(511,107603696158674020622753828),(512,255039224581425708654999519236),(515,633897843965326329546490314912),(516,9445818464106941358256),(517,5132046387251260567783839333146797),(522,563003835665784909),(524,663631),(528,12765561280206010441799),(529,1747438439814627332),(530,1607835650345312324),(531,29622077164319029198209049),(532,1769956437951479812),(533,309511307094174456653900324889),(534,9445809449759787311264),(535,136905305702494),(539,3800443657084633423922),(541,1603340848153141321),(543,136905305317470),(546,616559127185799647952404013154),(548,1085494518219448521),(549,4612100382582012002324),(550,12396716473473078771788),(551,70126220865768382243831944),(557,1008921229322191048),(558,1261041432714747912),(559,52178243255080958149180773441946755098),(560,1080987069898653896),(570,123313754401981196552126482),(572,14021128846213328314451),(575,1085491220087218353),(581,878301993499820183),(588,1396146124410314777),(590,1896074820777844772),(591,1860034480430342199),(593,1783467236833591300),(596,1823999633479925764),(597,1004422027338637506),(598,11585118260682169860122),(603,103366958029716177233043481),(608,1603350194001715241),(612,1121519465001287848),(613,8560329690579020873890),(614,33249260510084283572494386),(619,1139540463198109900),(621,224855362748446),(622,9445818464107210006697),(623,75264155603631956639121576),(624,42540326499454122751438858546780045464),(627,213860246470686),(634,7220812672720511433475689130721284),(636,217708537167902),(637,8032611661429480801512135193804826),(638,8191327264457878782105),(653,215509513912350),(657,1751936541212688388),(663,1008908583192756275),(664,77380144799411771899830473),(665,32946032764349315459284996),(670,139103322218668),(673,1711436583582212125),(674,1787965338231652356),(675,1711436585125765173),(676,1153060608667254971),(678,93095110286502007973306421),(682,29621818896379103888711705),(684,31132976170904537451110425),(686,225330175238654026754770034692),(687,633898146602663654818626011310),(691,34156213169747981628776489),(694,1769950939722170372),(698,75264487744096227802120360),(699,29622040279827086051786777),(701,8892344074404938457247),(702,7708187196957802623509892302077956),(704,4169446090902021226537),(705,633898146676459634463824584912),(706,1085497267669508265),(709,2877899259225504448536),(710,963872586918969395),(711,12987016787982040137801),(713,72543851184606650820034760),(715,1121523865665396945),(717,23576857671343687828996100),(718,8892389113150460780705),(719,77379554490087315307069596),(721,1085491220154228889),(723,216060678782980),(735,973113960970590063238840524804),(736,1612349146650714147),(737,1751946989861617668),(740,132506654990537),(749,255041944849009797557095907332),(751,4612194979067458134084),(752,37782916801080430097506354),(753,1765473183785664542),(754,1039986903416344969218399502340),(755,1603350193397997645),(758,1765463286167887918),(759,136905372639433),(767,2804202359321729925138),(768,4746653364356734772783752715771956),(771,208915598680141),(772,1022569605757958921278560870404),(777,1787979085415464964),(780,195719647174733),(783,13624737989),(792,13577312605488443662409),(796,136355147202671),(797,123710025162926),(799,37782400260718419656622100),(802,8376912496917237589239450678476830),(806,50033618018359),(810,138554573168874),(811,4612194985665668710460),(812,131957302050973),(815,4868357730335843326791920290250802),(817,213862461562910),(818,569512871003840212754898788434),(823,213861655527428),(830,132507192090782),(831,633898146454999612642135916720),(834,8671014676764122529950),(836,196819493969961),(838,633898146565729629323939766447),(844,225328059175747842285173432324),(845,1765453939111059511),(846,22971841336692315527544836),(848,1049461872507076805),(849,14966153319),(851,878304192523108507),(852,72846525401904322818277536),(854,1711436583582261277),(865,237501088940082),(867,11437954221423309840439),(868,6896588785367528852765977432866898),(869,382843905034723349),(884,1531274456545697812),(885,3023205),(892,136905304703000),(894,9335137999664952508591),(895,23576045938027306682605586),(905,25692219515670119061798916),(906,12550381677),(907,36267367550848847772746870389987736727366463242244),(908,2877975834164675854366),(909,69952712599129398333851986738962178052),(910,264946674236686412472698241028),(911,237712598388891333078536126468),(912,4612172460519297032262),(913,1531277205727518793),(914,13208364209366475661353),(915,27808503967440405220589593),(916,3547433),(917,3615976216347537866788),(919,3252489),(920,23576857594774246886965252),(921,4340960602210604243305267995492407),(922,22972025741072761161400324),(923,981902378591215668),(924,23576488659887275137712132),(925,972895724193505351),(929,767587509710524379051856379942),(930,990910129817362633),(931,810737553594581141),(932,233103042428978),(933,231453774987314),(934,3252501),(937,15385025956970049716260),(940,4612194985665668808784),(941,9445746397716005167257),(942,3514649),(943,3547417),(948,136904701567177),(952,235302065684530),(953,3514711),(958,98959737905157),(960,1035941177416278213),(961,3186987),(964,1040455223880638665),(971,3416373),(972,3449141),(975,3547445),(978,3449143),(981,3547447),(982,3383611),(983,3416379),(987,3547451),(989,3219773),(993,1603350193397932105),(996,3383643),(997,1711436585461522509),(998,3187015),(1004,187475122028636),(1005,3481929),(1006,3514697),(1010,481941791286190135),(1015,3514715),(1016,3416411),(1018,1387141674538803236),(1019,3449173),(1021,29622261658783013325389849),(1023,1531292598890307604),(1025,3449175),(1027,229254751731762),(1030,1053968770869878868),(1032,1135039062929211444),(1041,3514721),(1046,1711436583985127484),(1049,1333091880732483592),(1052,3615985224646304251954),(1055,37782916783066031587999818),(1056,3416427),(1058,3481963),(1061,594271671346753880898440675381),(1064,7382769755),(1068,8523409194030191943830),(1070,981902378725433398),(1077,11437373172956055117849),(1079,7261682063566814304858785549402167),(1081,495455339551440964),(1082,1135039062929473620),(1087,4612172440176049930260),(1090,31133049917338539635580953),(1094,563012079788138537),(1096,8892402629997261234345),(1098,1531274456545771587),(1104,1058473471284469929),(1106,12617996332616766644249),(1112,65289853454970968830312599),(1114,1878054926387961875),(1116,118761551593629),(1118,8302025743849005645983),(1120,93094003535909577021677622),(1122,1585335794821455952),(1125,68010047306142167665787016),(1127,1008923976489754678),(1131,195720318378052),(1133,4612149942521025634345),(1134,255045269985431156882185461785),(1135,1603407919570575428),(1137,13355951675504417628234),(1140,1053968771003957334),(1141,563003836001329229),(1143,8634085152667758051421),(1145,196819762864166),(1149,132507192058014),(1151,1085498367583789254),(1152,539806541301287664922389037141),(1153,841869957139629289039084060778),(1155,170428262178854),(1159,3136275285543548690457),(1161,9445651802879423676575),(1163,227054990278735),(1169,100065961246871),(1171,1013428677709832349),(1174,138555110015085),(1175,196819762864198),(1177,32643506157034130272231460),(1179,1630365194897940554),(1289,3121509),(1290,1117024661466939560),(1294,1085496718383702182),(1295,7382458423),(1296,3383607),(1297,58830785093719),(1299,1396146124410445846),(1303,28413151353713248679927833),(1304,12544222869319833788441),(1305,11437445230550093021225),(1306,11437373172956055093273),(1307,3481957),(1308,3984938122718229372978),(1310,3481959),(1313,8264952076524132671509),(1315,5192891137763731926216213077229725),(1316,139103322218685),(1317,1630363545428901930),(1318,3383659),(1319,1630371791967707210),(1320,1630365194897940522),(1322,3615976219646274076722),(1323,195720318345252),(1324,1603335349118509092),(1325,3383655),(1328,12581102847218529484874),(1329,1121528813870391512),(1330,116554340130821),(1332,186923084324869),(1334,15385080012813586194474),(1336,1040449725718405270),(1338,7382425647),(1340,4612172463818167459913),(1344,1044962122244219081),(1345,1860040527677186101),(1346,8560329705424709935299),(1347,3416405),(1348,33249260510082084213694514),(1349,27808430103906765209223188),(1350,27808430166957159992410132),(1351,70126220906305177406480579),(1352,1711436585461309493),(1353,2924885),(1354,3136315827835799674900),(1355,3514709),(1357,136355617038435),(1359,3948067149268398809129),(1360,8892344075504718577821),(1368,136904768757975),(1369,3416445),(1370,1013431976378949785),(1373,169881123831858),(1374,3481897),(1375,12544177830023884349465),(1377,7584014415),(1378,6510272574),(1379,12101501009351378804744),(1380,647230),(1382,9187451444438664585364),(1383,1008908583326974046),(1384,139104396091548),(1385,3416421),(1387,1585320401322631193),(1389,58829979639870),(1391,1139543212849496237),(1394,2842939),(1395,29622150960302523693850649),(1396,196820165517350),(1397,196819494158374),(1398,15705358435),(1399,9335137999664952705249),(1400,3121493),(1402,3383639),(1403,23891599365),(1404,77380107905920325610176671),(1405,12986944727088997507152),(1406,4612100382582012002340),(1407,6912983119),(1411,230905831366748),(1412,107603032030833776471711840),(1413,83566440890373),(1414,187473309761572),(1417,53332152901687),(1418,130857387474983),(1420,1085495069049020623),(1421,1860045475479511093),(1422,77380144848956314797605033),(1423,13134590733973237112873),(1424,1040449724912951449),(1425,13135613054937746448420),(1427,10182981076687983411221),(1428,139104865747039),(1430,12617996332616565317657),(1431,4169446102448839639090),(1432,9445818460808339390639),(1433,121510263562434),(1435,1067481769648562348),(1438,1080966177231274096),(1439,1013430876867567812),(1442,1607835650211070020),(1443,3984960641266122113097),(1445,13577366650333441122352),(1447,11363577188362316300313),(1448,1715922041267961876),(1450,208915598762076),(1451,12618036868861838114889),(1452,6107619390),(1453,3984938119419493122068),(1455,12544200348022960726041),(1456,12544200349122673680409),(1457,3948026617973076181042),(1458,4746613731534397313960044485074994),(1459,2941271),(1460,136353670561861),(1465,127558852591727),(1467,1711436584052023349),(1473,9335137998564702724284),(1474,1711436585126076501),(1478,1477228511432826888),(1480,3984938117768413618217),(1483,1396149973305188374),(1484,4612172461069388365874),(1485,1008926175513010230),(1486,3984960623671788322857),(1487,1153051809486839968),(1488,7382769751),(1489,227055728476210),(1490,62129588412503),(1493,226506643882020),(1495,12544222866021097578525),(1496,7584178270),(1497,11363577184513824161817),(1498,1044962120432017571),(1500,1535786851125076009),(1501,108207494895616089901555752),(1502,1657393389933281360),(1503,199567937781810),(1505,1612349146650828835),(1506,1121528814340202662),(1507,29621818855846707108134953),(1509,33249260510079333622497321),(1512,1603340847884443689),(1514,60479448244279),(1515,9150422829055064506388),(1516,114854815871939288167710774),(1518,3449113),(1519,3615976216347537907748),(1520,1071984270166646959),(1522,6308716599),(1523,1121519464799961147),(1527,3468379744108913549337),(1528,1603343596931948585),(1529,119861130461267),(1530,3481969),(1531,1071984270166532259),(1534,1891580569482674205),(1535,1040453574143418569),(1538,136905372786904),(1539,4612194975768520573001),(1540,3449189),(1541,29622077164319030540410921),(1542,1153058409979502793),(1543,1531274456948449353),(1545,139103053717676),(1547,5838921759),(1550,196819964190758),(1551,8892402627797768020144),(1552,1008923978503028819),(1553,7181492318),(1554,1711436585126076507),(1557,14020088508102268952667),(1558,9445746380121671336093),(1559,62129588412507),(1561,563008783803654212),(1562,107898658781167084682641433),(1568,6510043167),(1569,6510010399),(1571,70126220946838673564442820),(1572,1711436584387518493),(1573,14228463700),(1574,132507057873052),(1575,9445818463007429755053),(1576,77380144799411771899748512),(1578,77379554463065167451775136),(1579,3984978655114875707442),(1583,12617996332615760011289),(1584,128106796474565),(1585,1153058409375523029),(1586,3615931167705336832038),(1587,123159933796447),(1588,1085496718383702214),(1589,1855533629716447252),(1591,810733705035440277),(1592,208915598368813),(1594,126458065084500),(1598,1387141124380270633),(1600,1607814207385141268),(1601,3615944689499939160084),(1602,62129588101175),(1603,841863306497923736609925775414),(1606,136904230830134),(1608,1711436584387567645),(1609,138554371817629),(1611,1013430876867567764),(1612,102767992727026588422127636),(1614,7583703087),(1615,131407344877727),(1616,9298167939327274491990),(1627,563009331076177956),(1631,170428262178838),(1632,6653437517734143567478510691098649),(1634,1477295581642145860),(1638,1612347497383387177),(1640,193520556802127),(1641,15533275520425351880754),(1646,60479247147070),(1647,999917878961954969),(1651,7181492286),(1653,9445818464107209818285),(1655,1603340845535633449),(1657,11363577187812560371741),(1658,12101424440460393652249),(1660,10920801280799883444249),(1661,1139540463198109877),(1662,123159329726664),(1663,2974043),(1665,1035920281661481000),(1666,1540282755446382614),(1670,128657222557782),(1671,1153058409308414153),(1672,1603340846676647972),(1676,1333126515751460900),(1677,16644915299),(1678,7583785007),(1680,486442641329111076),(1682,1139534415615467604),(1684,15348663965047520157746),(1685,1085498367583903945),(1688,1878059875398467634),(1689,128654940856372),(1691,91889283267630803605291016),(1692,7584178238),(1694,1139534415280119956),(1697,6912925775),(1699,1540278906820091926),(1705,6107414559),(1708,1603350193733214249),(1711,1071983718196240559),(1712,12101392913613734617113),(1714,104575662488404121520398365),(1719,120960573808661),(1725,3984960623672191000617),(1729,15385147558010427162674),(1730,1085496718316462281),(1736,1153058409979584713),(1737,1153058409308496073),(1738,169328347734036),(1740,108209781791925588034134052),(1742,1053959967998795862),(1744,53332421337143),(1746,7382720599),(1747,130305551278274),(1749,23891640325),(1750,8892344074404938457248),(1753,954862088324022309),(1755,77380144799411771899814089),(1756,1896052830545289252),(1757,1121517267924459716),(1764,13135468926553383272468),(1766,15348114455525578956825),(1767,15348082916582480035865),(1768,29621892683356498238521369),(1770,7583752239),(1772,123709890928812),(1774,12617996332616565383199),(1775,1711436585126027349),(1779,195721459228708),(1783,1657386792527847503),(1787,819742003801809045),(1788,1121528813467656393),(1793,13691756731),(1794,8892398125847408255189),(1796,136905372655817),(1797,963885232645791938),(1798,1878069771338784859),(1800,8523364145386782736542),(1806,1071983719337189542),(1808,1040449724912951465),(1822,136354475982943),(1837,138554573144173),(1840,1053968770869780564),(1854,138555110064358),(1855,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4405282c71305 0x25445968c8c814b 0x834400817985a2 0x1b64163805b1306) (w 0x11dc610823113ba 0x1fcc57a81788413 0xb441638a430ffe 0xdc610823113ba)) (q (w 0x29470484770412 0x8c415d8ace82f3 0x5e405282930db2 0x5e414980a48413) (w 0x2941188388814b 0xdc0bc89f91156 0x5e436e824f0412 0x1c543908900814b))) (q (q (w 0xa6c12c41798716 0x200c64389030de6 0x51c48088770fee 0x2fcc0bc8c690142) (w 0x3ac02d86d9006e 0x11dc28b82c705a2 0x8c42fc82cf014a 0x82636b84c882f3)) (q (w 0x5e4124c42f058e 0x5e63b482cf0462 0xd212bc6d7028d 0xee427c425987c2) (w 0x29a466885b51886 0x1fdc41186c9190e 0x11dc232887710f6 0x16c12b85510476)))) (q (q (q (w 0x145c16382d101d6 0x3405282cf006e 0x8aa0bcc47702f2 0x226c1c4422b858e) (w 0x1fdc41181ad0b1e 0x154428b887710f6 0x1fcc621864484bb 0x97402081ad133e)) (q (w 0x119428b842f0c22 0x18a2020c5d70aa2 0x8fc67e81d30326 0xb3c33d8a1d0d62) (w 0x17cc37081470c56 0x303c4c841938e16 0x1d2c3be8716835b 0x191420f861d09f2))) (q (q (w 0x2f9442886f70476 0x1f2427781ad1886 0x64c43b88710fee 0x175c16380410d22) (w 0x154423281790a2e 0x106052822b006e 0x145c36b8c0f0071 0x15445f2805b0de6)) (q (w 0x21dc12b4193814a 0x2f9402d81930fee 0x64e05285510a2e 0x8ec27881510a35) (w 0x19243e484290dee 0x1fdc5fe8aff0c8e 0x266c0d68a790fe6 0x1040c988931322))))) (q (q (q (q (w 0x8ac01b84650aa2 0x1060bc80a50a2e 0x13c40a8841f0e31 0x1bdc379823b09de) (w 0xaec02040a58f92 0x5461c584de8083 0x5e60148025090d 0x68c2da8abb0029)) (q (w 0x2804168895712e2 0x540c5419384de 0x68c43b82d10f32 0x2540c98d0307de) (w 0x204436c803708ca 0x1da415d86dd058e 0x2560208df9059e 0x520c5c5610711))) (q (q (w 0x25344b389950346 0x1e640bc83890ac2 0x2c1c28684650fee 0xdc2868477077e) (w 0x6b66c988108327 0xb440d682bb0325 0x734163870d059e 0x10436e86d9012a)) (q (w 0x8ae0cf805a812b 0x25438682cf035a 0x73436e8041058e 0xd8415140958082) (w 0x19fc19883410696 0x1c3425583af1c16 0x168427f423f898a 0x20c59886a70b2e)))) (q (q (q (w 0x8fc00e836303a6 0x17a42f580771926 0x17cc53184c50daa 0x287c46041d38e1a) (w 0x374211fc8770f32 0x250c4bf831b08c6 0x98c2a38bd91a66 0x19740e9425d8142)) (q (w 0x131436a825d047e 0x3436c8a6300b6 0x11dc02082cf0dba 0x2f1433241d3812a) (w 0x230448381b10bb2 0x1e643d2874b0cba 0x16c04a8877047e 0x1de469b423f84c6))) (q (q (w 0x4b46c187930b8e 0x191c1ba80430952 0x250c4ae82f705ea 0x1b946ef888f12f6) (w 0x16c131823f16ee 0x143423280950d22 0x131403b423f806e 0x1de53185f30cf6)) (q (w 0x1c3403b85b50cc9 0x51c2328095059e 0xdc6ef862b0a1a 0x1c9212ec04103a6) (w 0x81c3328af709ea 0x1fcc51e87ab02ae 0x2e8c3a486c3104e 0x11dc2a1824104de)))))) (q (q (q (q (q (w 0x10c097869c84fb 0x25ec4a1895d0c8e 0x97403b827d111e 0x377c416862b0436) (w 0x1434232870d028e 0x74c11f82d5006e 0x1de04a8041059e 0x2964097c1a106cd)) (q (w 0x9e44bd894312ba 0x11dc3a5824104de 0x11943fb81791812 0x4bc591421b8a1a) (w 0x25ec4a1895d0b76 0x4be286846502f2 0x298c00a8561023d 0x55c33281a30c8a))) (q (q (w 0x16dc12085b5040e 0x1afc23284770d22 0x1e643d2821b025e 0x21dc4388c090fee) (w 0x25402082cf00ee 0x1de0e980370a1a 0x34741368ac302e9 0xdc36c805b0156)) (q (w 0x1b7423b8c070a1a 0x262431e895d111e 0x47e4a1809512f6 0x25fc36c80ab00b5) (w 0x1b7408f8463020e 0x2742d340ab88ee 0xc846d580fb0bda 0x1bd45cc8c090966)))) (q (q (q (w 0x1d6413788770a96 0x42c0a3842f026a 0x182c0c686d70142 0x13145588af91096) (w 0xdc0c984650a1a 0x2ac0cf805b0db2 0x1c3404a86dd08ee 0xb4416780770082)) (q (w 0x171424340418576 0x1e543ce8ba3152e 0xb1c0204077851a 0x25618d8dd08083) (w 0x14418780cf0925 0x2760bf853709a6 0x13ba055cadf0a79 0x289a067c3dd0a16))) (q (q (w 0x3dc25a40fb84de 0xe9c2fa8bb5150a 0x299430940f78986 0x275c2328d30820f) (w 0x15f41fc85328217 0x2ff42c386e10dca 0x263a08fc81f10ee 0x7c2b3412f81d6)) (q (w 0x1044c94135933a 0x296052887082eb 0x6e416381530411 0x25c4d180411326) (w 0x2e944ce4179859e 0x26620c9c99f031b 0x268c04986cf026a 0x267c167895f1322))))) (q (q (q (q (w 0x22c425a413592ee 0x1b5c0c9419f897e 0xd941c5819f132a 0x9543ee8cf50782) (w 0x25140218893088e 0x25dc4cf888d00b6 0x4d4167895f05a2 0x64e0bc8991058e)) (q (w 0x14042b080a50dc1 0xfa4247899710ba 0xde2052c99509a2 0x78c370871f0d26) (w 0x1f74394887919ea 0x33bc4178831146e 0xb444a280431126 0x18f465b82fb05f2))) (q (q (w 0x67e167895f0346 0x4dc0cf83650149 0x18f444681931332 0x26441638977026a) (w 0x5e44cf82cf12be 0x1b5c0c640a588ee 0x265416389770456 0xf4c2fc80d11332)) (q (w 0x267c16882cf014a 0xd940a840a582f2 0x11940d18dc90486 0x2bec4c884390186) (w 0x28dc3cf881d0b1e 0x2d843fc87fd150e 0x5e44cf82cf12be 0x268c3688081132e)))) (q (q (q (w 0x233c16889451332 0x2944c980410126 0xb1c4bb4151932a 0x2e6c044415182a2) (w 0x265c0a88d0f1322 0x24c38086d11332 0x2944c980411346 0x267a044c179133e)) (q (w 0xb3c12440a582f2 0x2960528691119e 0xbb40b0821d05d5 0x8ac31e81a3196e) (w 0x101c4bb816702da 0x5ec163870d07a6 0x264c0a984d1133e 0x257c05280930082))) (q (q (w 0x2960448085059e 0x1c341e985f315f1 0x265a0a8cab1098a 0x16c41186d9118a) (w 0x224c09a888d04aa 0x25144bb899f088e 0x2644167895f05a2 0x22405281511332)) (q (w 0x318c0ba4135858e 0x4d404b85f31346 0x1b6401b4135814a 0x834410805b118a) (w 0x58a01bc7d70fb6 0xd941c584951172 0x25dc01b83c30782 0x111c4c984bf058e))))))) (q (q (q (q (q (q (w 0x1c2c4d1899f0082 0x264402181350e02 0xb3c4af82d1128a 0x22405281511332) (w 0x17e470480d0806f 0xde05282d1006e 0x25dc6438169131d 0x20423282c70da6)) (q (w 0xb4400689970b6a 0x264c02089a30126 0x412040c0371336 0x52c0aa8501054e) (w 0x179456284e715ae 0x2e346b0871b06ca 0x206c3aa87d51ab2 0x182457f8677104e))) (q (q (w 0x10c1ca85571742 0x2240ed89948113 0xb444a28893076a 0x1b740ca82cf12be) (w 0x266404080371336 0x2242f789908113 0xdc4cd86dd032a 0x217406f40898102)) (q (w 0x1b544cb81db132a 0xb3c16882c712ee 0x2042bf81b90066 0x6543848d911322) (w 0x22401b899b0dba 0xb1c369812e806f 0xdc04989a3059e 0x2bac11c81c0806f)))) (q (q (q (w 0x2acc0a340818b6a 0x29633d86b48113 0x19603284bb148d 0xa7a068c1330d39) (w 0x13e203cc07904f2 0x15cc6fb40df8386 0x4165ff8a71192e 0xcaa097c6470851)) (q (w 0x2a8456841338652 0x4d638780ab0dde 0x2bbc26b86af02b5 0x30b20a8c4570e1e) (w 0x4d40a88ad10d56 0xd1c35b41358e1e 0x14ec22b86510b5e 0x4d638781350622))) (q (q (w 0x32fc24c80db0285 0x1c3c62884d68287 0x56e0ee818882a3 0x287a0b0cb15053d) (w 0x9d42a241678cc6 0x5b6005847482d3 0x5d61f083dd0e69 0x57a0bcc05b1369)) (q (w 0x10443a418d8082 0x54c09e4193800e 0x6562a8842e827b 0x93a0cfc4bf1599) (w 0x17425241b990a2 0xac4a1405d88d6 0xcda015c4d101c2 0x25c00341c3881e))))) (q (q (q (q (w 0x16045c889d50142 0x274c4be826f0b6e 0x2fcc62589650dae 0xb1c15d80370db2) (w 0x23e047882683a7 0x2fc40eecbb10b6e 0x2754163897d04de 0x1b5c4e986d90076)) (q (w 0xaec01b8c4b12ca 0x8263c88d36840f 0x6cc144810705f2 0x20c461a87290f3e) (w 0x16dc6d98b910982 0x274c36c803b0142 0x25c00386910dae 0xdc163897d04de))) (q (q (w 0x81c168894b0086 0x1da44dc8c4b12ca 0x27720e9c2bb03a6 0x6340e941418282) (w 0x25fc1ae8942831b 0xe0c1af82b283a7 0x67e25f819f092a 0x81e4a0835d12cd)) (q (w 0x2fc2106c6d90075 0x27844b389e3011e 0x9bc3798da51a1a 0x36944bf421b8076) (w 0xdc09e803b0436 0x7c16382cf0576 0x1b6436b818d02a6 0x2c2413781dc827b)))) (q (q (q (w 0x6544fb89f91306 0xb1c16782bb006e 0x65610686d7027a 0x319c650802b00b9) (w 0x6343858c0518c6 0x1b5c47785b70be6 0x260c15d803704de 0x25c00382c70a0e)) (q (w 0xb44272813d032a 0x19e426081d28057 0x81c66884db109e 0x310c11d870b18c6) (w 0xaec01b855110a2 0x1a44167818d0bae 0x21dc4018c090be6 0xac370887b1046))) (q (q (w 0xb1c0ca8097000e 0x13044b5418d85a2 0x25c00389f71306 0x302409e82cf031a) (w 0x1c01586e110ee 0x1b5c1638195012e 0x2840af402b841a 0x6e4015c02b0dae)) (q (w 0x4f610686d7003e 0x2bb450384451401 0x1b5c72d80070056 0x2fc40478bb082bf) (w 0x57c681803313fe 0x4c40d6803b04de 0x4dc0f082c70e1a 0x2bb415d8037027a)))))) (q (q (q (q (q (w 0x195400382cf0056 0x1c02088750dae 0x76a047c6d30056 0x303401582bb05a2) (w 0xa0c4be4131811e 0x21443928835058e 0x227c4e989d112ca 0xdc36c880d139a)) (q (w 0xac15d82cf15da 0x23c04b80070082 0x1c2c098413d8dae 0x7d2047c13d011e) (w 0x158410641318332 0x25fc4c389851846 0x23c01586d7058e 0x1ccc0e6865e827b))) (q (q (w 0x1b5c36c8bf313a2 0xaec01b826f011e 0x24c020802b027a 0x92c06a415f85a2) (w 0x33345dd418d8dba 0x28f40c685ef10de 0x23c36b8aed0e92 0x57c15d803704de)) (q (w 0x6360158093027a 0x11ac4b38d9d034d 0x1b5c15d8037031a 0x4f40af84d1011e) (w 0x2845c8415f8076 0x277c4b6846b15da 0x1b5c01b803b02be 0x24c09e82bb011e)))) (q (q (q (w 0x57e16786d90056 0x23c0af8231087d 0x26fc46e8950831b 0x25ac2de85ef05a2) (w 0x27744fa89f7139e 0x9bc047802b0dae 0x57c15d8037027a 0x1b4c0038041059e)) (q (w 0xe45d04195831a 0x65401586d7110a 0x17bc15d8037027a 0x288c4aa4039831a) (w 0x65436b82d10072 0x1e8c16887428073 0x1b645f98e61100e 0x23c36b81bb0072))) (q (q (w 0x1c020826f0056 0x4f415d80370da6 0x6661928ba08073 0x126407d81b30e71) (w 0xe443d2826f0136 0x42462f82dd016e 0x3840cc8bdd1006 0xb444e089530086)) (q (w 0x27fc45789d10bde 0xaec36b80370072 0x8c4020813d0056 0x23c0af86d3000e) (w 0x66201cc195031a 0x258c4a084b71006 0x259444585ef05a2 0x1b5c01c896d12de))))) (q (q (q (q (w 0xb3c15d80370056 0x1c118813d0082 0x634047815f0da6 0x57c11888e9032a) (w 0xae36b802b011e 0x124c6dd810f05a5 0x88c0564039897e 0x1b5401d40398072)) (q (w 0x3ee08a82e4811f 0x1194087c6d10075 0x188c0798620827b 0x39428284f281e7) (w 0x57e5f2803681cb 0x16a0c6c69901c9 0x15fc0158195867e 0xb3c2ba4199859e))) (q (q (w 0x17bc15d802b058e 0xf4c1678194834f 0x69e01581a7032b 0x25ec18d80011b9d) (w 0xb1c01b894904c6 0x26fc04982bb05a2 0xac02d8199034e 0x25ec18d806a8333)) (q (w 0xaec163803704c6 0x12fc015805b0126 0x12035c1991376 0x16c4bd806b059e) (w 0x302002c2c70056 0x16c36782bb059e 0xd14163802b0b1a 0x1ae01581950bde)))) (q (q (q (w 0x1b74164809301d5 0x16a060c02b00b6 0x304408802b0206 0x1ac16385ef0526) (w 0x3aa002c199000a 0x64c16782c7005e 0xaec3b4802b00b6 0xb1c0e680ea80d7)) (q (w 0xac02d806b059e 0x7346338be480d7 0x1ac006802b00b6 0xac0af805a8183) (w 0x64c017800d18ce 0xbe01b806b0182 0x16c08082cf067d 0x2c4c4e740c18056))) (q (q (w 0x1044e5802b00b6 0xb1c0f64101800a 0x10408082cf039a 0xdc01780c1000e) (w 0xaec002806b0056 0x10404982b0805f 0xbc16380051372 0x2622002c02b00b6)) (q (w 0x163c50086f90ab2 0x16c6078a87103a 0x1c04b84650056 0x154400285030082) (w 0x290c1fb402f8076 0xec232805b05a2 0xbc4fa802b1306 0xbe00280410126)))))))) (q (q (q (q (q (q (q (w 0x8c4000880116ad 0x2774367846b000e 0xac02d898313ea 0xef2035c03b000a) (w 0xaec01b831b059e 0x16c04980010f46 0xaec17140c18056 0x304235856105a2)) (q (w 0xac02d80011002 0x24c01d8005076a 0x250c5f780368183 0x1cdc16885610576) (w 0x16c03580c112fe 0xe12035c03b0056 0x25c4b580070002 0xac02d89f9059e))) (q (q (w 0xe544a88b2f000a 0x27744fb82d108d6 0xac4c189f50a5e 0x40601d806b000a) (w 0x1cdc2b085bd0c01 0x3044bf8985130e 0xec002806b0202 0x318c15d803880d7)) (q (w 0x1c3400283b505a2 0x41c1044039898a 0x2e745d181b50c92 0x36cc021879503be) (w 0xb3c63a89650a9a 0xbcc138803b000a 0x24c4be80010ef2 0xbc4a5802b00b6)))) (q (q (q (w 0x1b7434881928183 0xb4406041018126 0x2742060c0390202 0xe601780c10072) (w 0x2b4169848d033d 0xaec25f8005076a 0xe44e780ad85a2 0x16a017c02f00d6)) (q (w 0xbc2bf802b17ce 0xe46d080368073 0xbc01d802b00b6 0xe611880d4805f) (w 0x141da805303c1 0x2b401c4053801a 0x1b54017800d00a6 0x324c07f4039805e))) (q (q (w 0x123c0318da70daa 0x1b4400283b50926 0x14e017800d05a2 0xac02d84d101d5) (w 0x18e017800d059e 0x18c029852701d5 0x34167802b00b6 0x18c366400d805e)) (q (w 0x3601c870b001a 0xbe01582b100b5 0x3425f8c05026e 0x23a01cc005076a) (w 0xc6c642898716b2 0xac02d82bb006e 0x1c446803912fe 0x792029c02b00b6))))) (q (q (q (q (w 0x25fc4c38943040a 0xe401d802b00b6 0x1f6c5634063806e 0xd740218805074a) (w 0x27845b28955062e 0x111c03185671616 0x7c0a0803704c6 0xb4401f82bb0076)) (q (w 0x16c02986d10d9e 0x141da80390056 0x7c115895c803f 0x7e0158b3d0056) (w 0x16c00f815301d5 0x7e167800d0056 0x28dc50e83ff13a5 0x15340ef879b0362))) (q (q (w 0x43bc83b51b66 0x10c4be802b00b6 0x252c00282cf12ca 0x10400685f305a2) (w 0x1600f8097000e 0x10400282cf03d9 0xac0178093003e 0x2cb44f24005858e)) (q (w 0x136c4274007800a 0x7e22a83d0801b 0x262c6158a130981 0x2844504897313f6) (w 0x2e40c4402b800a 0x1b5c0bc402f80fa 0x7a4166804a806f 0xfe002860c8073)))) (q (q (q (w 0x280a020c0050c1d 0x144ac404b800a 0x16e002898a80a7 0x2792031c00513ad) (w 0x144e3406b800a 0x25e0028a108127 0x2682056c0051419 0x1450440b9800a)) (q (w 0x35600288ba8183 0x25ca07fc00513f5 0x1454d4101800a 0x41e0028b288207) (w 0x285209bc0050429 0x141994141800a 0x57e0028e7c82a7 0x24b20c4c00519a5))) (q (q (w 0x145b44193800a 0x6660028bd6832b 0x346a0cfc00509c1 0x1400141a7800a) (w 0x136002804c8007 0x38f20d6c0050479 0x1408541b5800a 0x1600286388217)) (q (w 0x232a0dcc53f0e89 0x1c1c02741cd899e 0x22e2fa808a809f 0xf32014c0290e25) (w 0x9407841d3878e 0x33e23280ce804b 0x1182013c4cf004d 0x36ac1b640f18b26)))))) (q (q (q (q (q (w 0x19e033840a83b7 0x6ba004c0090151 0x1b0438b40a988d6 0x741d584ca835f) (w 0x776293803a803b 0xea0efc5290075 0x14b401d41e18a56 0x7a62b5803a83cb)) (q (w 0xf9a01dc56f0075 0x139400c41ed89ca 0x81627286da8033 0x532103c4651931) (w 0x17d4033414d8d7e 0x46e08d825a80cf 0x6ba054c5610151 0x18b405641af84ee))) (q (q (w 0x3ec33142098182 0x44c39840fb8c2e 0x19cc30a84f3022a 0x11c40c642158ce2) (w 0x63631384ef03e6 0x86e36084ed05d1 0x45427b86c105d1 0x85428484290a36)) (q (w 0x19c433986170c2a 0x8763f887af0aa2 0x2e2111c6d302f1 0x1b4c0bc81070fca) (w 0xd3c18a86fa8457 0x41c11582b90302 0x304c13485410096 0x6aa0c0c7050dde)))) (q (q (q (w 0x2e415c82af0e8e 0x180c1e584950fca 0x157c675845b0d42 0x6040428083193e) (w 0x1504609853f04d2 0x41c38280c10dde 0x1402586d302f2 0x186c0f980e48107)) (q (w 0x1fc43d7808585ce 0x13b4274818c8303 0x6063f888410302 0x1004115c2b70201) (w 0x60441a81d9183a 0x11cc03581b90126 0x16dc06a846b08e2 0x13da0c0c6370c6a))) (q (q (w 0x359438e862705be 0xaac3a587ef1086 0x1bec18e831f0302 0x16c13887e50172) (w 0x20c176830d0622 0x354315804b000a 0x30431b85b701fe 0x1b4c0bc810f020e)) (q (w 0x20e0c9820900c6 0x189c42187990fe9 0x60608982df0e3a 0x1e642e88d6f051d) (w 0x203c04242319812 0x68c11881810f62 0xc7c05c82b70202 0x35437d831d0636))))) (q (q (q (q (w 0x9c403186370b6e 0x3ec11887b0810b 0x85428484230b36 0x9c431b86350b6e) (w 0x166a07dc1a30ce2 0x44e17382e10226 0x3ec08081f70121 0x185c08987b50fde)) (q (w 0x9c4042865d0ce2 0xbb4376830d00b6 0x18d407f80d50c56 0x43c08387050c6e) (w 0x21603186d302f2 0x185c10a8ae50225 0x48c37d40fb8ce2 0xf7c30d81128247))) (q (q (w 0x21143d687c9031a 0x68c144879b0f2a 0x35407d81230202 0x18dc31a85b701fe) (w 0x1b4c0bc810f020e 0x1c1431586ef0a02 0x292c67f84ee81f7 0x6ac0c1861302ea)) (q (w 0x45c08a84e70452 0x5e4060859b05d2 0x44e06a84a30846 0x1fbc27982d90df5) (w 0x44c1ef8a4b108e 0x1bea089c1790182 0x166c37d418185ae 0x1ecc422862707be)))) (q (q (q (w 0x3042db81810226 0x9a4280810f020e 0xa0438286ef1826 0x354369817905e2) (w 0x1b4c0bc81070246 0x4543db82e88227 0x854331859b1026 0x108c08986710c2e)) (q (w 0x18d406a80fb05e2 0x5e408781070c6e 0x1bbc28080630da6 0x18ac0608083010a) (w 0x3ee10481930e0a 0x1acc3d1806702c1 0x1c14315865d043a 0xc6c37d831b04d2))) (q (q (w 0x3ec02d82af0172 0x18dc31a80ff01aa 0x1b4c0bc810f020e 0x20c04286ef1826) (w 0x64c382862b0182 0x16a033c20900c6 0x6b41388083855e 0x1b4c0bc8067010b)) (q (w 0xb5404240678326 0xc7c08c84ee810b 0x1d2c37d880f063a 0x3ee08784650a06) (w 0x16dc07f80d5000a 0x18dc0c98067010a 0x2f9405c41138182 0x48e38284dc8233))))))) (q (q (q (q (q (q (w 0x1e6424385cb19e5 0x24a0b0c0c50fee 0xaf40808c0b1642 0x35430b80fa8303) (w 0x3ee31b85b701fe 0x292c5d7841b0b35 0xaac37d8843152e 0x1ac2318b630e96)) (q (w 0x60e2db80ff01aa 0x11940b0880f1ac9 0x1c7453041618a06 0x60402981611462) (w 0xc7c08784650a06 0x16dc07f80d5063a 0x18d40c186fb0c6e 0x58607d81190c6e))) (q (q (w 0x209c52c8d2b0125 0x48c08081a31636 0x19742db862b027a 0x146c0a782e88247) (w 0x2ebc68284290b36 0xaac3d88a970ee6 0x48c03584630e96 0x3ec0b086710ce6)) (q (w 0x18d42db80ff01aa 0x44c08c80830c6e 0x64c1048067010a 0x19e0c981070182) (w 0x1bd2041c7050a91 0x2a7c05c40858cc6 0x64c033822281f7 0x44e2a8811e80cf)))) (q (q (q (w 0x4c2090c12100d5 0x9ac01c41238466 0x4c61b2812c8073 0x14dc247837f09ad) (w 0x19c31584cf0326 0x1e0434186fc829f 0x123c1a484310c76 0x15dc03584bb0036)) (q (w 0x27426b805308ae 0x43c0bc81ad0636 0x82429b8b830da6 0x19c3158193034e) (w 0x287a0a7c14f0172 0x59c21141618c2e 0xba41708129022a 0x18dc31a80d502c2))) (q (q (w 0xc6c23286c30f6e 0x2e406081a7021e 0x6b40bc814f00c6 0x1b4c04b41298326) (w 0x7d2094c1290142 0x20c0c9414f8452 0x1bb41a741618c56 0x2e0c03141678b2a)) (q (w 0x1e541448bb305da 0x16c1388a830346 0x11ac15b8101055e 0x1b4c0bc810f00d6) (w 0x36b20c1c2b900a6 0x71c01f84c30686 0x135c37784570d76 0xcb413282b702ce))))) (q (q (q (q (w 0x69c38781830c76 0x19c094862b0326 0x5fc5a7805282cf 0xc4422b853b0b5e) (w 0x1e540c982ed0e1e 0x59c03382711506 0x5e418381928307 0xc340c941838306)) (q (w 0x60e0c1805b031b 0x6ae692834302a1 0x19c701853502c1 0x6ae0d5831282c3) (w 0x59c0d584d70325 0x18c0b0862b00ce 0x6ae29b819282c3 0x634031806702c2))) (q (q (w 0x584231818282c3 0x64a0b0c1a700d6 0x19c22986810156 0x63652481928307) (w 0x24c025813d07ed 0x4d426180c311f6 0x5fc19a85a900a6 0x5e402d845702f6)) (q (w 0xc1c186831102a2 0x19c387862b0326 0x19c0c6816102ce 0x77c0f2806882c3) (w 0x16f45418c6a831b 0x60c029804b0186 0xea402d82b902f2 0x3041a782af064e)))) (q (q (q (w 0x4a428081610e1e 0x14f413481e108ca 0x88a0c1c0670326 0x68c03b81c784e2) (w 0xabc080805b0186 0x60c0bf8053056e 0x14040c981e108ca 0x64a03bc0670252)) (q (w 0x19c38780770dde 0x64a03bc1610c56 0x59c033862b02a2 0x48625d81208253) (w 0x43c47d859f0096 0x3040c9830f026a 0x18c0b38db70126 0x5ec0be870f00ee))) (q (q (w 0x64a09ac0670252 0x4a409a83351706 0x1dc03180670c56 0x19c03b80630356) (w 0x4041338b1c80cf 0x12043fc87db1ac2 0x12e402985a10716 0x18c2808ab507b2)) (q (w 0x1de07c80f70126 0x10e42fb8cf50201 0x1fe435b86b30fb6 0x4c47d848104be) (w 0x65455a807700a6 0x1c0c28080f70126 0x18c0f084650a7a 0x3e6106817880ef)))))) (q (q (q (q (q (w 0x2a12094c0670411 0x193401b4135898e 0x586232808e82a3 0x178a0b3c63b09f9) (w 0x4d407141838cd2 0x59a071c4c70c76 0x14340474135898e 0x181c50987c282cf)) (q (w 0xc8433b86f48327 0x77e04781288357 0x17820f2c08f0181 0x1f6410341f58a1a) (w 0x3f45c241f78a1a 0x3f605080ff0182 0xc0417580190419 0x654212843a8033))) (q (q (w 0x4a4060809300c6 0x8265418baa840f 0x40410ac2b70171 0xae407d805a843b) (w 0x40404e8063058a 0x3374035409d859a 0x2cc009842d0986 0x2ce22c834f062a)) (q (w 0xcf407dc2370445 0x296c52686890b82 0x235c1db8351104e 0x10cc1e783651666) (w 0x4a42de80d50822 0x18c232866b0c22 0x31c1ad80fa8463 0x24bc2e08621067a)))) (q (q (q (w 0x209c52d8a4d1746 0x91c113819714ae 0x1694118868f0452 0x194c64f84650166) (w 0x2924055806304d2 0x3540f085370a7a 0x19ac30881290b7a 0x12408084590e06)) (q (w 0x2ae025809d009e 0x16c1768d7b02f1 0x1c0c67d86ef0106 0x2a82041c04f0202) (w 0x2ac0418ad10d46 0x12c308812908b2 0xd9459f81948107 0x16f454483b700d6))) (q (q (w 0x24c33586110252 0x40418f84008157 0x152c15b88f30df6 0x209c258801b14b6) (w 0x21cc46b838b0726 0x11c4247806b06ca 0x5e409084cd08e6 0x16f406a86d3021e)) (q (w 0x27433586110252 0x18a04ec0ab0126 0x276055809d027a 0x16c36982af0359) (w 0x18a04ec09d038e 0x14040f0853704a6 0x4a40418093013a 0x175c041c04b0c22))))) (q (q (q (q (w 0x1ac32e8cdc813b 0x17d422c83e50d62 0x2e8c413843b0126 0x1c0c3088129034e) (w 0x18c232853d0ca6 0x27402581e10a6e 0x5e405c831b035a 0x1dc03540ab8da6)) (q (w 0x164422c8453040e 0x14f432985370a02 0x194c3818c4e80ef 0x27402580770a7a) (w 0x10ea03bc6110156 0x17d40498195168a 0x119404e804b00ee 0x14040f0853700c6))) (q (q (w 0x24a03bc6110252 0x5e204ec063168e 0x2ce05c80ab97aa 0x20d207dc5c10099) (w 0x13407d81f314da 0x146a07dc6110252 0x5646ee41218aa6 0x125c1b288d6838f)) (q (w 0x81e2bb806a83c3 0x3c2113c61309f1 0x48c52840f1880a 0x1e1c22f84a28453) (w 0x8c613886130d32 0x17a20b4c27302d1 0x369c2d9835f0d3e 0x14dc69e848f027e)))) (q (q (q (w 0x564114413f95a2 0x2ec469c86611bde 0x42e085810e8453 0x146a006c00d0cf1) (w 0x35c52c423381ba 0x8de5698a87100e 0x1e2211cc54b0f11 0xe9c0e4823d8c76)) (q (w 0xe9c6af823c8393 0x8f410c8858847b 0x864343863a8433 0x7a42584219847a) (w 0xa406b85d0847b 0x6842e740d784ea 0x24a11fc5b70c6e 0x225401a42418876))) (q (q (w 0x153c09042438d82 0x74e1c581d28243 0x6a123cbbf0c45 0x123c08283830756) (w 0x12ec29b8cfb0386 0x12ec5ff81448037 0x31bc1564145869a 0xabc108870700ca)) (q (w 0xf6400981d10572 0x70e1a683a90976 0x29c426b865918dd 0xabc15c81c30372) (w 0x70e10885370d9e 0x15c40bf878102c5 0x19407885a90b66 0x2a02032c4bb091e))))))))) (q (q (q (q (q (q (q (q (w 0x2f433741d18bfa 0x15b2124c48505fe 0x66c114424b88de 0x26402a858a8453) (w 0x26666885870b12 0x2b2127c6d30281 0x30408780ff185e 0x1fec08742538d9e)) (q (w 0x19640b1425580a6 0x21cc0dc838b09ae 0xb34247836500ca 0x1c1c29b84bb0422) (w 0x12c129807f0252 0xd5409186fa80cb 0x83c06388e30286 0xedc2aa884306de))) (q (q (w 0x43c23282470e96 0x2f0c16680530932 0x1e8c41a81bf15d2 0x35405c826f0216) (w 0x1fc094805b015a 0x18c02580c1034e 0x43a032c2b700ca 0x9bc0e880931472)) (q (w 0x69c094805b0172 0x43a085c06504a6 0xaf4049805301b2 0x4a402d810b1c42) (w 0x2f5206cc065034e 0x51405c81790a96 0x8440e186d3059a 0x1fc03280d900c6)))) (q (q (q (w 0x19616186cf04a6 0x137206ccbb10159 0x42e382867b0c96 0x174c0a1c1970071) (w 0x1d246328a370362 0x5e418d813d0bee 0x13c05c826f0da6 0x194085806700b6)) (q (w 0x42c0318195034e 0x516032804f056e 0x241c00a81b10285 0x1fcc3fe8a210f3e) (w 0x4cc1a741438bee 0xc2c22b84d682c7 0x51429b84bb027e 0x1942fb8705009e))) (q (q (w 0x3fc12a8062809f 0xb3415b80b904de 0x13c085805b034e 0x36c084410b80ca) (w 0x540d283530046 0x1e7c28a8519090a 0x1b0c2138a970eba 0x56061826f0ee2)) (q (w 0x1b4c05c81070155 0x24432e8023856e 0x1c14027810b0892 0x20c060404f80ca) (w 0x13c03286cf0107 0x13c002802280cb 0x8e16180650d9e 0x43c027c56100b9))))) (q (q (q (q (w 0x38413786cf034e 0x48a02ec06b00a6 0x351c6ca828b041e 0x20043cf81c70636) (w 0x201c3618dd1048e 0x9bc03180c308c6 0x196035805301c2 0xb0c02d802300b9)) (q (w 0x65405840238172 0xb34011405d80c6 0xb340294023856e 0xabc011824e8123) (w 0x1b3c03382088157 0x2ac01181010346 0x88c087806b08d6 0x11c418f80fa8163))) (q (q (w 0x1bec34480c708e6 0x209c52d8a4d1746 0x304025800517a2 0xb5c14440fb84e2) (w 0x41e13886fb0c46 0x1f342df84411981 0x31f469b878d0f1e 0xae4029410b8086)) (q (w 0x41c338810b027f 0x29343ee87290f3e 0x173c413882f1062 0x35434884490126) (w 0x68c36780c100ce 0x175c24d80230202 0x1fec0c08052820f 0x41c031850308ca)))) (q (q (q (w 0x8c080827101f6 0x88c2a886cf00ce 0x2ac07f810f0162 0x19e367805b034e) (w 0x12a402187931a6d 0x5d409080e48157 0x11c4239856d0aba 0x19e15780668163)) (q (w 0x19cc0d982f10161 0x1bec4838c7d0512 0x28843e4879f15b6 0x173c5c888271062) (w 0xc6c2a881a304de 0x35408786d302f2 0x4a405c80230202 0x3fc03380c1034e))) (q (q (w 0x63a058c6cf00b6 0x45402685ff0366 0x13bc27883e1022e 0x203c0678d65053a) (w 0x1d2c3a486730ce2 0x15440d681790166 0x43c369850308ca 0x40403380b901aa)) (q (w 0x30403180ff0046 0x15b2067c6cf034e 0xc5c34d81391066 0x37411340e58632) (w 0xa7c15081b70366 0x11c4239827701ca 0x3340f8823281bb 0x15b434c80b505d2)))))) (q (q (q (q (q (w 0x65c0cd8373052a 0x2b4c3d785cf11ae 0x396021847108e6 0x3943bc87a301b9) (w 0x86c31240dd8086 0x7bc4138a4d0f5a 0x112404980dd047e 0x1a4406a87e50096)) (q (w 0xc6c2bb806b15b6 0xda406d85fe81bb 0x35942e78cbf06e6 0x1b0c4078a370f56) (w 0x15441db874b0e92 0x12c224809301ba 0x15442bb806b0fca 0xb14029831b01fe))) (q (q (w 0x40436981ad02f2 0x33c03380b90046 0x154406c80b1061a 0x3040d3812901fe) (w 0x14a033c6cf021e 0x29645d98093070e 0x9c454188270f2a 0x1dc11180b18346)) (q (w 0x1194011810100ce 0x43c031805b0182 0x88a03bc6cf034e 0x4045f888271506) (w 0x2b4060813d0046 0x1dc031805b034e 0x35bc2e940778d9e 0x2a0c3cf8827051a)))) (q (q (q (w 0x182067c2710d86 0x11ac0358c97016a 0x1b3c094810f019e 0x9c401181010346) (w 0x19c29b86d302f2 0x1dc367805b034e 0xecc0a4829480c3 0xc3c568865101a6)) (q (w 0xc3401185371706 0x209c1f2824080ef 0x11941c08ba300d6 0x18c04180b9035a) (w 0x1dc0bc8053055e 0x69c09486d3058a 0x18408786cf0182 0xabc030407780ce))) (q (q (w 0x143c05d84828107 0x7cc0f880f3009a 0x158c3f9884306de 0x1d2c1db82470aca) (w 0x20c0d680b31746 0x1b4c031817908ca 0x3040d3812901aa 0x1dc367807f021e)) (q (w 0x12c00d82068107 0x2e40d6831b0352 0x1b4c0298179055e 0x1dc0568083058a) (w 0x43c08080c1034e 0x19c01180610d9e 0x9d41ce8a4e8037 0x1c9c1cc8a4d04e6))))) (q (q (q (q (w 0x15843ff850d0fe6 0x30c2318a950346 0x67c0b2818c8047 0xcbc0bd80230076) (w 0x1c3c2eb865d11f6 0xe2c046820c8047 0x2c4206801f02f2 0x1ac41348b370cb6)) (q (w 0x17d422c80230d72 0x1240808a950126 0x30c04b80d50e1e 0x18c035846300a6) (w 0x7e00d81a70182 0x5bc2a5863f0075 0x313401e811d02f6 0x2f8435881cf0d0a))) (q (q (w 0xea41c583a1143a 0x172447f85f508b2 0x7c54a867b0126 0x30c23182b70202) (w 0x16c031805300d6 0x7e00d870f012e 0x3732011c6d70251 0x1944038dd10de2)) (q (w 0x14c09480c1034e 0x9bc031806b08c6 0x68c0b387268077 0xf600d826f012e) (w 0x5e2030c30502c5 0x114c0be80610856 0x5c35c8c4d032a 0x40413585f709ba)))) (q (q (q (w 0x1c3c01d867b007a 0x18c029806b0172 0x6c00f809700b6 0x7e0f48788802f) (w 0xee0fb820d0331 0x16c061801b012e 0x14c031801701ee 0x11942868130807b)) (q (w 0x130c22c823d188e 0xea030c5f5074e 0x69c13780610186 0x2e402d8017012e) (w 0x14c0318129007a 0xbcc092403b8036 0x4040bc83db04e2 0x16c04b81cb0dae))) (q (q (w 0xf600d8d850126 0x137431586d70331 0x2e448781010e1e 0x19ec6c28093007a) (w 0x18c02980c30076 0x6c00b809700b6 0xee0f484b2802f 0x19ec04781e711fd)) (q (w 0x22845fb80e2807b 0x20e2030c67b0bee 0x174c2a5836503a6 0x9bc3a48a370b46) (w 0x4040d182b90172 0x11642fa806b08c6 0xa1465b4065859a 0x25c0d18a9500ba))))))) (q (q (q (q (q (q (w 0x69c094806308c6 0x402033c01b0126 0x1940338077859a 0x18c035805b002e) (w 0x2a2032c1a70252 0x25c047803d0a1a 0x6c032806b00c6 0x2f1c36f805c80cb)) (q (w 0x18c23180971816 0x24ca02ec01b0126 0x19e0d1864905f2 0x943238bb900dd) (w 0x16ec2dc80670107 0x118c04b8a9500ba 0x6c0ca809300c6 0xae405c826f00ee))) (q (q (w 0x1ac02d801700ca 0x6441c58cc480bb 0x1d4c0f4823d0fae 0x4a406081a718ae) (w 0x19602d81a3098e 0x39c2dd85b90105 0x19e03381a3152a 0x16c04b806502c2)) (q (w 0x19600d83fd0126 0x69c01d850d14a9 0x17dc043806101da 0x131c04b80650202) (w 0x320452c40618036 0x2e4137806080cb 0x1741fe81950572 0x5e031805b002e)))) (q (q (q (w 0x14c42d9859d0c75 0xeea02ec4c308b2 0x148c2268369071e 0x15e02b84230fda) (w 0x201c14c854301ad 0x2b4c5438ab30196 0x17440d1810080c3 0x1fe43158a370b0a)) (q (w 0x2c3455f407796b6 0x2041b786ff0346 0x9d42ed804d094e 0x16d406a826f04e6) (w 0x179c211408188c6 0x21dc41382990a86 0x139c04081891746 0x200441a83fb00b2))) (q (q (w 0x25c06a8d4300c2 0x1ac231804b0b6a 0x172c37340818036 0x1fdc3cf88770522) (w 0x31454640838ffa 0x1212043c2fb0a42 0x14845a8407780ee 0x30c03b80290a86)) (q (w 0x1b0404b82b900a6 0x9bc05c827504e6 0x2bc405740778036 0x16d403b805a811b) (w 0x69465b40778096 0x2c632480af85f2 0x6c02d809700ee 0x1484041848280ef))))) (q (q (q (q (w 0x68c023408385f6 0x14c0618bb3021a 0x52c0ab80b90572 0x179c214872d0a36) (w 0x209c3ca81f900b2 0x2e8c3ab87a3106a 0x16d404b80d5100e 0x11a059c01b076a)) (q (w 0x1d5c41a810d0012 0x1cb43e785450196 0x105406184290946 0x16c4280805302e2) (w 0x119c0f485310b46 0x354059846508d2 0x11641da85b5012e 0x6c38784c30936))) (q (q (w 0x1484062844a8013 0x147c20a404785f6 0x16c02380088167 0x25c058801b012e) (w 0x179a004c01b00b6 0xa421184891526 0x22058c4690b86 0x12c02d808100ee)) (q (w 0x314041808c8013 0x1b0402a85430a42 0x24031405584e6 0xa6402b4009802e) (w 0x2f7c6dc851f10ee 0x15fc0628287050a 0x16d4031809701aa 0x6c13a82730d82)))) (q (q (q (w 0x1dc54a822a80ef 0x1f5c13780b90d22 0x1b0411b883503b2 0x15a03bc5b500c6) (w 0x2f40ec8a59033a 0x20d428f88270c92 0x2e8c1db8c830fae 0x16d411b8437010e)) (q (w 0xa7c0aa80e880af 0x32c0de87a30136 0x191c21480250ea2 0x20e06180c50c92) (w 0xc66f80b914f2 0x11a4061847b00a6 0x118c03581e908ce 0x35404b805708ca))) (q (q (w 0xe00d86910afe 0x21e17d85211515 0x694058851f0945 0x1940ce8545010e) (w 0x15c23484670006 0x25c06a857f0d22 0x1dc00d804b0b6a 0x16c0048093032a)) (q (w 0xe00b804b00c6 0x23c03580a90079 0x5dc03940099b0a 0x2d7c5d7876d0fd6) (w 0x2e6200bc6c102d2 0x145c00b828d08fa 0x208c2e9836f06ee 0x21ec60487f70f32)))))) (q (q (q (q (q (w 0x4a40d3814710ee 0x145c06a86910012 0x6c1da809701fe 0x11a41a940098346) (w 0x69c07e8c331732 0x3fc28b81290182 0x1aa00bc01b012e 0x3fc28b81b5145e)) (q (w 0x5a01ec01b012e 0xb34029803d1b0a 0xadc05c826f008e 0x25c02d80090202) (w 0xa439540098036 0x1b04139827500aa 0x146c0b980448053 0x36646688d3700e6))) (q (q (w 0x20d4397878f0fd2 0x128c2148779103a 0x23ac01480470ea6 0x16d428b88db0346) (w 0xed4025822b0053 0x1a4406a809701fe 0xf602d80090036 0x6f43c181850f35)) (q (w 0x108c308819d1b2a 0x23ac0d580170162 0xbcc02385b501aa 0x145c137844b05f2) (w 0x11600d809701fe 0x16d407f80c3002a 0x40401e80b90122 0x16c06a86910052)))) (q (q (q (w 0x12c1da809701fe 0x18c001801b0012 0x40402f813e8013 0x16c00ac2b701fe) (w 0x58400b40298126 0x24c0ca810100ce 0x18c04b826f008e 0x95c0bc40178036)) (q (w 0x1ba43fb814310ee 0x3fc28b80530186 0x6c049809700c6 0xa405c8017059a) (w 0xc031800900b6 0x119c0418044802f 0x2e4137843708d2 0x754040849b002a))) (q (q (w 0x16c06a80170096 0x2404980970a2e 0x6c00180ff00c6 0x1840a682488007) (w 0x2b4c23c8797150e 0x1f2c31e86e10a86 0x18c02d80d51566 0x6c04b8003015a)) (q (w 0xbe42dd80248013 0xdbc365849d0b9e 0x30243fb806f0902 0x14346ef837110ee) (w 0x30c09f401588ca 0x18f400a820d0332 0x5600d809700b6 0x146c0c184191779))))) (q (q (q (q (w 0xa643e58428802f 0xbe40d2849c804b 0x76c234806e8053 0x30243fb80290852) (w 0x11c00b802510ee 0x2e413781571baa 0x18f402d80d5002a 0x1e8c429801b012e)) (q (w 0x18c00180ad0012 0x2610681408007 0x5622c85f50d61 0x307c00bc2650025) (w 0x15ec02488fb0116 0x962fa84cf070e 0x23ea014cc250419 0x376201eca7101ea))) (q (q (w 0x17d40128459189e 0x1a3431d40458e1e 0x44409a40478e1e 0x72202ac70f02fe) (w 0x116454781c5007a 0x224201ec5f7099e 0x17dc31580a10cf6 0xfec11d800c80af)) (q (w 0x11ac2b08da5122e 0x3d4259400d95ea 0x22845fb8e110c76 0x17dc542867b18d2) (w 0x984701806c80bf 0x189432e81eb0812 0x16dc387826b149e 0xe0c637849080c3)))) (q (q (q (w 0x16b41d5845702fa 0x37a032c5a90eb6 0xc6c4838ac900f2 0x17e25d805e80cf) (w 0x1be0d880a70135 0x288418d86c70ded 0x23ec0bd837a80e7 0x376411282210d72)) (q (w 0x17d422c8025008a 0x160c02e4025899e 0x174702804588b2 0x1c4489867c80ef) (w 0x14d43278269008a 0x1da022c05d1bb2 0x114c00b405d8e1e 0x1c3c33e86b10d66))) (q (q (w 0x11c3544017807e 0x313429c817d060a 0x85c2e740478976 0x8c2038c6490dc6) (w 0x248c259407788e2 0x2fc225408185d6 0x20e17982710a3a 0x76a043c649025d)) (q (w 0x21dc05b81a51812 0x21c3718199196e 0x5e417980d50106 0x20e00d809700b6) (w 0x2bf43d6812706f9 0x312428e88710896 0xbcc1388649010e 0x12b40938b268117)))))))) (q (q (q (q (q (w 0x21c411a874b0f5a 0x1b8c0cc8cb710ee 0x1d343c580830116 0x310427c80750a36) (w 0xbcc41a81f900b2 0x3540bc82710002 0x6c2da805b012e 0x3fc23b86110dae)) (q (w 0x31040ce81c08107 0x32dc0fc88f300b2 0xbcc50f8b9d106a 0x3e42da82710002) (w 0x4a4060800510a2 0x16c04b85d70106 0x196a041c01b01fe 0x6c04b408b8036))) (q (q (w 0x24600d8c92811b 0xaa04bc01b02bd 0x6c102402b8036 0x2e40d889068037) (w 0x3ac2fb82b7143a 0x2340bc80010f46 0xc041804b00b6 0x184c0b4874a8137)) (q (w 0x1734251819d06d2 0x28660487c30b9e 0x2e204dc6d70135 0xadc00584751b42) (w 0x3ac46b80a306ae 0x21dc0ce8c090e96 0x9c41798547196e 0xc23b81790332)))) (q (q (q (w 0x3fc02d808d01aa 0x28e014808c8017 0x11240b6806f0071 0xe62fb849b08ee) (w 0x11cc11d86710099 0xd5c01c855110a2 0x2e413781571746 0x4040cb819d056e)) (q (w 0x1e942608de711ae 0x28c43b88711812 0x16c04680d50006 0x4a406081a70016) (w 0xc041804b0136 0x139a005c49b01fe 0x19a01cc66314ea 0x18f405c8c411a3a))) (q (q (w 0x302415b808d0066 0x223443b87a30202 0x2340568a910002 0x195c17d84228067) (w 0xe404984470326 0x2ec42a5855b17fe 0x69c03f83c51886 0xadc05c86d70182)) (q (w 0x234056863d01aa 0x3fc04b803302f2 0x3fc019803680cf 0x1bc015820c80df) (w 0xc019817900ce 0x2c05680ff00b6 0x2f9410a80ea8017 0x23401180288057))))) (q (q (w 0x146c236824a8047 0x2e41378c171746 0x6740808671056e 0x379c260823b0de6) (w 0x8c43b88711812 0x5e436b80c1034e 0x16c04680d50056 0x2c03581b501fe)) (w 0x17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,1736884),(2,15705358447),(3,12618536768420140474393),(4,131953476304986),(5,1835188),(6,15237515066323317252183),(7,62129588363351),(8,6815701749346197538292087801585689),(9,13825851550),(10,77380144857966264375320777),(11,596758434229916221888951287966),(12,57430876329223455153307804),(13,15704997979),(14,8560329699925742239912),(15,1040455223410761818),(16,563000534916046884),(18,77380144826435018461618344),(19,1013427027637010588),(22,1067474619869798548),(23,7969952816527339593890),(24,8560329694975859384478),(26,1787965339641208836),(27,1925178),(28,1751959084154150942),(29,1013428677843796058),(30,72846304040971589543076009),(31,128108541313192),(32,131957033337000),(34,633898146565729624927571091643),(35,72846525446941968023855291),(36,11275534473),(37,1884262),(38,2877989338365145890834),(39,441402797100253206),(40,8892344072205713907872),(41,1245208),(42,72846082635001759274590361),(43,8892371098748327010413),(44,24025817135),(45,1474612),(46,72846562340430115442958537),(47,72846451641951274676166825),(48,4036762951688052244808196105245533441843093578),(49,1736788),(50,23386713751549165706915794294479659238181693718679),(52,13691617436),(53,1753174),(54,596759038582123027520885751982),(56,1711563579859943469),(57,1860105407788703799),(58,222656339492894),(59,52174348995306110253406419833533513732),(60,13135477955743474704419),(61,10330424396851120906248),(62,959373385405841557),(63,16108044399),(64,4503229787094415532208920475287704),(66,213862192758814),(67,1769983380348436484),(68,229263878889564),(69,130307833036972),(70,124),(71,1925210),(72,15906717853),(73,1638472),(74,29621892683354848971079705),(75,1966310),(76,7139685508374107442322375962771480),(78,7822320266558864851026),(80,69953158846806324796224751074602614788),(82,72846488553457669969150128),(84,1544785255830577237),(85,49183707662106446775612257953873338372),(86,1966192),(87,68726724927533),(89,68726054101069),(92,1490998),(96,1917034),(99,13355929156956256428111),(100,10404679761800655495186),(102,18740379571068586999054344),(104,22971841336692315527487492),(106,5),(119,8892393620598916128926),(120,8855410051111624179909),(124,737338),(127,1835104),(128,1376296),(129,16175194211),(130,571996308344734793358038712472),(136,9445818436616130519200),(137,126941823182454238229200900),(140,12214583355),(141,167129056116776),(143,126941823182455337807937540),(145,23576378033471526839533598),(148,1917037),(149,57491017589530227767376192838092308498),(150,3615976216347537866802),(153,13825990843),(155,34638576132137),(157,8892393595856011739300),(160,131953879056552),(165,270367),(167,10995047629754472947746),(168,129198723883063),(169,1711470125062791260),(171,170427993702431),(173,8117540287063193460898),(174,819743653069250709),(181,69823399142073763710132376),(182,222855202075917003447540531204),(186,264946674236677399775751061508),(188,1523770),(197,4612194975218899001348),(201,563003836001263689),(202,14228717637),(211,1917027),(213,6912663599),(214,12483739699),(215,540425889951718565415396725176370899304452),(218,15034138719),(227,1540278906819960863),(230,8301994212603360493704),(238,123709890928730),(239,893018),(240,13135072689507143614571),(242,868442),(244,123710025162842),(246,927853687049044059),(250,4612172461069321281586),(252,196819494387791),(253,8781713157803979694253),(254,71335294173754012357468323),(256,1058459173606678686),(257,8892389116999288594608),(262,1531994),(265,14021182889409192509485),(266,1384502),(268,8671010169866900021431),(270,442408),(276,7464823036888396714081859806765093),(277,1499176),(279,1751961284318208030),(282,1342130966160039973),(284,1040455223410761823),(285,770095),(286,1013428677844189274),(287,195720250761257),(289,119998431797099966738358276),(290,100067035119783),(294,11437373172956054994969),(300,119989835609852520901795844),(304,8781690615065019236521),(321,126035128862781461175377924),(375,1531274456948449348),(388,13691756725),(422,1040455223410860239),(452,4612194976868434878468),(454,409875398806396953),(461,1013427027637084332),(463,12027736550504854511682),(498,1085494518890553545),(505,8518921546956674294852568243142660),(506,1013428127954231497),(516,9445818464106941358256),(524,663631),(528,12765561280206010441799),(529,1747438439814627332),(532,1769956437951479812),(541,1603340848153141321),(551,70126220865768382243831944),(557,1008921229322191048),(558,1261041432714747912),(575,1085491220087218353),(581,878301993499820183),(588,1396146124410314777),(591,1860034480430342199),(608,1603350194001715241),(622,9445818464107210006697),(627,213860246470686),(636,217708537167902),(637,8032611661429480801512135193804826),(653,215509513912350),(675,1711436585125765173),(686,225330175238654026754770034692),(717,23576857671343687828996100),(721,1085491220154228889),(751,4612194979067458134084),(758,1765463286167887918),(771,208915598680141),(777,1787979085415464964),(780,195719647174733),(783,13624737989),(792,13577312605488443662409),(797,123710025162926),(846,22971841336692315527544836),(854,1711436583582261277),(885,3023205),(910,264946674236686412472698241028),(913,1531277205727518793),(914,13208364209366475661353),(920,23576857594774246886965252),(925,972895724193505351),(933,231453774987314),(940,4612194985665668808784),(942,3514649),(943,3547417),(964,1040455223880638665),(978,3449143),(981,3547447),(982,3383611),(989,3219773),(996,3383643),(1005,3481929),(1006,3514697),(1016,3416411),(1019,3449173),(1023,1531292598890307604),(1025,3449175),(1046,1711436583985127484),(1055,37782916783066031587999818),(1056,3416427),(1058,3481963),(1064,7382769755),(1077,11437373172956055117849),(1087,4612172440176049930260),(1106,12617996332616766644249),(1114,1878054926387961875),(1118,8302025743849005645983),(1131,195720318378052),(1135,1603407919570575428),(1149,132507192058014),(1155,170428262178854),(1161,9445651802879423676575),(1171,1013428677709832349),(1175,196819762864198),(1179,1630365194897940554),(1294,1085496718383702182),(1295,7382458423),(1296,3383607),(1305,11437445230550093021225),(1306,11437373172956055093273),(1307,3481957),(1310,3481959),(1320,1630365194897940522),(1336,1040449725718405270),(1347,3416405),(1352,1711436585461309493),(1369,3416445),(1374,3481897),(1377,7584014415),(1380,647230),(1385,3416421),(1395,29622150960302523693850649),(1400,3121493),(1402,3383639),(1417,53332152901687),(1420,1085495069049020623),(1423,13134590733973237112873),(1430,12617996332616565317657),(1445,13577366650333441122352),(1450,208915598762076),(1452,6107619390),(1459,2941271),(1465,127558852591727),(1483,1396149973305188374),(1484,4612172461069388365874),(1487,1153051809486839968),(1496,7584178270),(1502,1657393389933281360),(1509,33249260510079333622497321),(1522,6308716599),(1530,3481969),(1535,1040453574143418569),(1540,3449189),(1551,8892402627797768020144),(1554,1711436585126076507),(1561,563008783803654212),(1568,6510043167),(1569,6510010399),(1574,132507057873052),(1578,77379554463065167451775136),(1584,128106796474565),(1586,3615931167705336832038),(1592,208915598368813),(1602,62129588101175),(1608,1711436584387567645),(1611,1013430876867567764),(1614,7583703087),(1627,563009331076177956),(1638,1612347497383387177),(1651,7181492286),(1653,9445818464107209818285),(1658,12101424440460393652249),(1660,10920801280799883444249),(1672,1603340846676647972),(1676,1333126515751460900),(1678,7583785007),(1680,486442641329111076),(1684,15348663965047520157746),(1692,7584178238),(1705,6107414559),(1708,1603350193733214249),(1712,12101392913613734617113),(1729,15385147558010427162674),(1730,1085496718316462281),(1744,53332421337143),(1746,7382720599),(1772,123709890928812),(1775,1711436585126027349),(1779,195721459228708),(1787,819742003801809045),(1793,13691756731),(1798,1878069771338784859),(1806,1071983719337189542),(1855,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x13ea011c6d70181 0x9c45cc86130aba 0x166c6a9851a8053 0x441a81f900b2) (w 0x144c04380370b6a 0x234323864901aa 0x1eb403b402b8096 0x21dc438819d0e96)) (q (w 0x5e40a982710042 0x1b5c02d808d01aa 0x16c02585b50056 0x23c32386490c22) (w 0x346428d402b811a 0x1bd456480870aca 0x4dc3bc85130dee 0xdc0d180010042))) (q (q (w 0x23c015805f0202 0x23406a863d015a 0x86001800b00b6 0x1eb4014861900ed) (w 0x6940ce8c090e96 0x21dc43881f900b2 0xbcc2a38835196e 0x62da82710002)) (q (w 0x12c0d1805f0201 0x3541798001196e 0x23c01b8611011a 0x84001800b00b6) (w 0x21c403980b88003 0x5e40a08a91056e 0x1b5c056805b011a 0xc00584bb0002)))) (q (q (q (w 0x12c39d892e8003 0x30414188350976 0x16c06a857f011a 0x19401d402188ee) (w 0x7740f4801f047a 0x7e38780030976 0x21c40d180730439 0x2341798547196e)) (q (w 0xc00584bb00b6 0x28442180608053 0x21fa015c5f70e3a 0xc8401582fb017e) (w 0x2e41378d2902ae 0xf415b80530126 0x1e8c05784bb059a 0x3542bf808d0506))) (q (q (w 0x4cc00f847700b6 0x2c1a6802902f2 0x1444055402b8006 0x21e402a8b5500a6) (w 0x32dc51b82ed05f6 0x940d184c10126 0xa40bc802b0202 0x1c3c010834d003e)) (q (w 0x4a405781a70d22 0x23406082830ef2 0x16c06a800b0afe 0x32da00fc00308ee) (w 0x46c21481a305f6 0x139c049878d0c62 0x56411685ed17fe 0x1a5c5de854b082e))))) (q (q (q (q (w 0x25c03f8bb11a72 0xa0c429801f015a 0x409480c1015e 0x23406a800308ee) (w 0x6005857f00b6 0x1bdc05c81370455 0xdc00fc05b17ca 0x4035808f0ac2)) (q (w 0x40424f82148043 0x21dc43881a30e96 0x9c41798547196e 0x1b2014c05b011a) (w 0x380c10f831504c2 0x102405c808b10d6 0x17dc15b84dd00a6 0x1c3c02d82cd04d6))) (q (q (w 0xa407c402b8016 0x4aa014c129034e 0x9cc13a87c902ea 0x32dc690882705f6) (w 0xac08081a30982 0x14338801f02f2 0x2d646d2823b0cba 0x69c014856108d6)) (q (w 0xa0c3d18129015e 0x2c2bf808d0182 0xc23b805b01aa 0x46c0eb8008803f) (w 0x15a464e84e70f1a 0x3c5d88ac30d2e 0x214c00f80ad00fe 0x4a406080af0506)))) (q (q (q (w 0x11dc000806b0042 0x16c04680d50006 0x202000c00b0afe 0x87c1818b9f0b2a) (w 0x15cc26185b08007 0x260bd870f08b2 0x168c0bf81110c75 0x11fc489400b8e1e)) (q (w 0x1c3c25d80510b5a 0x273a00fc57302f6 0x8661286e10a1a 0x1d62014c14b00f5) (w 0x2015c6430886 0xabc00040338502 0xf62838112806f 0x2028c2c30001))) (q (q (w 0x3443ff4055858a 0xf202cc033105a 0xb0c012403d8066 0x103422740258002) (w 0x99413480690026 0x23ec0778c1f0122 0x1a1c0fd405b8bea 0x249c013848b03da)) (q (w 0xfd40e6863b0ae6 0x133c1d38bff14e2 0x80c22d40278002 0x9ac02f8b19014a) (w 0x22f4100405f8bee 0x3874630807d080a 0x18a41228a1d0be2 0xd3464b848f0c3e)))))) (q (q (q (q (q (w 0x402f867b0976 0xbc1d584b080bf 0x9a467581fd0b22 0x1c3c25d805f1bb2) (w 0xc22030c0010cf6 0x402f80610a6a 0x96387802480bf 0x186211859b0109)) (q (w 0x2032c3010001 0xcc17e4067852a 0x1b6019869c80d3 0x2016c02d0001) (w 0xe6c000406f924e 0x1ee01983f280ef 0x2019c033023d 0xbc000407d82b6))) (q (q (w 0x600c8000805f 0x662b283230ded 0x7c00b870f0089 0x339c0604017808e) (w 0x2e418d804b011e 0x2c4c035404582f2 0x11601b8044808f 0x181c6488c410e61)) (q (w 0x19d45698ab31ab2 0xc6c51986f50f46 0x20604680d50356 0x108a041c05500a5) (w 0x23406a86ad18e2 0x1161068044810b 0x202043c0050de5 0x40401b80b9035a)))) (q (q (q (w 0x5e407f804b00a2 0x1c8c3fb803c8103 0x20201ec08d01aa 0x3fc2a880870dae) (w 0x9443594081808a 0x174049803f19f2 0x1c94060865d189a 0x1e9c55e8a3d199a)) (q (w 0x14408081bb1466 0x2e40d6806f0636 0x12c2da80370976 0x15402981790e1e) (w 0x6b404a403f8102 0x11ac01b80b900bb 0x154029803f00d6 0x5e4022804b0b6a))) (q (q (w 0xc6c0dd8c64807f 0x12c2da80370172 0xfc031846502f2 0xfe0288101008a) (w 0x4cc19c845318a9 0x123c6ec813b0006 0x188c0cb836503d6 0x2b4c4208de711be)) (q (w 0x1405c8ccd106a 0xdc25d80c10252 0x40438785b5002e 0xe04680550096) (w 0x31c12683230245 0x21043d58d590c46 0x20d441e827915a6 0x4a40028ccd1796))))) (q (q (q (q (w 0x2e40dd86d70182 0xc035846b006e 0xb542da805500a6 0x20401f80510202) (w 0xe046804b008a 0xe8c3c3814f0025 0xd941b783cf006a 0x21046ac88df0c46)) (q (w 0x2f2c41a827915a6 0x1401b80b9199a 0x12436b80c10252 0x1164004800b0986) (w 0x40403282d50b6a 0x35403184650096 0x4a404e4005811a 0xfc02880050dae))) (q (q (w 0x1194286804b0102 0x234022800300c6 0x33345b388a4800b 0x15402980370172) (w 0x1ac2b086d70182 0x4040018063000a 0x12c022803f00a2 0x34a428080888007)) (q (w 0x2e425e816b00fa 0x310c0304005811a 0x324406a831b1592 0x5b2004c08d18e2) (w 0x2e5c03c835701b6 0x30243d2874b11ae 0x24c0c9800910ee 0x23c06081a7000a)))) (q (q (q (w 0x6b423b800303be 0x14c05c81790636 0x23406a849b00aa 0xdc05c8da1008e) (w 0x16b2002c0ff02f2 0x77401d8c9702ba 0x17a004c4bb03d2 0x1bc0018025189a)) (q (w 0x154004801b0976 0x2601b80050e1e 0x2d456981e10181 0x1e8c0ef81dd011e) (w 0x38451a838d019a 0x6b418d800900d6 0x24c02180370172 0x1540298003004a))) (q (q (w 0x144080800502f2 0x4040cd8de6800b 0x6bc3a5861300a2 0x1f2462186f709f2) (w 0x21c433886731812 0x1544612885110ee 0x30409481a7041a 0xdc05c80ff0dae)) (q (w 0x2606a808d000a 0x12d2005c20d0009 0x200bc3ab0916 0x1bc00b802f03fe) (w 0x12ec00f81330026 0x1402a8037069a 0x60048003004a 0x19c0cb8de70045))))))) (q (q (q (q (q (q (w 0x4040218109016a 0x2024569875f00a2 0x2e40708b2d1002 0x1ac2b0846b006e) (w 0x194049800b0002 0x1540298003004a 0x60468009000a 0x3fc0318c3303c9)) (q (w 0x2c4c0bc4005832a 0x2dcc50f40098172 0xe9c2fa820d02f2 0x2e01b80030172) (w 0x6d445288030065 0x154029800b00d6 0x3fc28b80370172 0x23406a800100c6))) (q (q (w 0x160468001000a 0x4420c80390fcd 0x1d743ee802919ea 0x69c21d80b3105e) (w 0x1a4404780c10252 0x40ca857f00c6 0x40402180370172 0x24c02a805300a2)) (q (w 0x234002800307ca 0x83402e8178800b 0xdc05c808f034e 0x18c002806b08c6) (w 0x1602a80530002 0x2e0108af10e45 0x3416a887100b1 0x1fdc6c2806b0012)))) (q (q (q (w 0x154401e807b0126 0xc2eb869101fe 0x18c002850d08ca 0x192431980b90002) (w 0x35401b81290c8e 0x8bc0424009811a 0x1ec0f18499143e 0x171c3bc87a310ee)) (q (w 0xbbc0968d830fee 0x6b402a80530086 0x143423286d702f2 0x191c05c8063000a) (w 0x4040008195006e 0x1c3c00a809300ae 0x4a433d862b0012 0x2606a808d0006))) (q (q (w 0x19c41f08c430099 0x9ec13c883f0ce6 0x69c0fa855110a2 0x11940018d850182) (w 0x403180050a1a 0x3fc00480370172 0x2c049400d811a 0x403180ff001a)) (q (w 0x2e0468009000a 0x1f3c48387bb00d1 0x10842f8839f0362 0x10c6b0845d0716) (w 0x11942eb805500a6 0x288424d80370172 0x1d7c3ed87f30f92 0x40c2ea81a10ffa))))) (q (q (q (q (w 0x14408085cd0b72 0x24c3fb88770dce 0xbbc3fc8a370012 0xc00583e5032a) (w 0x403180050a1a 0x207404c400b811a 0x38340e38321114a 0x1a445ac803d0152)) (q (w 0x18c002850d08ca 0xdc03580090172 0x2c00081b501fe 0x54405c4009811a) (w 0x14005806b006e 0x49c3b280c8801b 0x1ffc12184f100b6 0x2a1c3f888b50092))) (q (q (w 0x2b9c400804f00a2 0x15402988a501c2 0x1194001800d034e 0x2e400080630a1a) (w 0x1ac2b08009006e 0x35404680050016 0x2bd400380828007 0xc0ca82ef0fe6)) (q (w 0x1428684650ac2 0x1ac05c800100c6 0x604680370016 0x6542ef4003815a) (w 0x16046800300c6 0x232003c001012d 0x9a004c0030c7a 0x41403b8df7005a)))) (q (q (q (w 0x29c402a85730092 0x2e00380510f12 0x3fc005815100d5 0x5e401b80b91b42) (w 0x65c018400b811e 0xd9407885d5117a 0x21c43708501091e 0xd34039802f104e)) (q (w 0x2e46d080ff0976 0x5e431e8037003a 0x23c028800b0082 0xc0468001000e) (w 0x158401b81188017 0x23c0bc800b00d6 0x3fc2a883888017 0x35404680630432))) (q (q (w 0x3fa006c0070006 0x2e46d08be50472 0x2c0478179001a 0x62c035400d800e) (w 0x2c031808f001a 0x3600180d5011a 0xac11a86f105d1 0x27c05d84230f16)) (q (w 0x121c2738075009a 0x158c2b28b1f1a22 0x347460487f70f5a 0x1afc2dc85bb0712) (w 0x377c002887710e2 0x65404784650a1a 0x2c031800d0126 0x144080861102f2)))))) (q (q (q (q (w 0x35404680030c7a 0x2e06080058dae 0x2c01b8c850171 0x4607c800d8006) (w 0x1404082800f00d5 0x214407f805516aa 0x2c01b807f0022 0x404680070006)) (q (w 0x8a46f34007800a 0x30245fa8845047e 0x404003887710f2 0xc005800d00a2) (w 0x1c2003c08d0012 0x144403682130dd6 0x1fc5aa8e7f0a26 0x23400681a70022))) (q (q (w 0x1400080d50006 0x82c091400f8016 0x6437a8187087a 0x379c5de8b4b14a2) (w 0x21e46048bf5108a 0x1c049800f10ee 0x4401b80b900fe 0x2340058003001a)) (q (w 0x7d2003c0050002 0x21140d3893704b2 0x159427c8ddf10f2 0x158c05c86f50642) (w 0x1fc00380630de6 0x2c06a8011006e 0x140018009011a 0x2)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h92 h96 h114 h125 h188 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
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
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1043,Z4154,Z1043,Z1043⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨(R u71 Z310 71),Z3897,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,(R (R Z2138 u44 44) u58 58),Z2838⟩,⟨⟨Z529,Z3975,Z529,Z529⟩,(R u96 Z1508 96),Z2329,(R u96 Z3303 96)⟩,⟨⟨Z787,Z4054,Z787,Z787⟩,Z1741,Z2437,Z3515⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,(R u70 Z1099 70),(R u7 Z1976 7),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3918,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1345 u28 28) u59 59),Z2188,Z2890⟩,⟨⟨(R Z627 u69 69),Z3995,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u63 Z1552 63),Z2348,Z3331⟩,⟨⟨(R u50 Z858 50),(R Z4074 u60 60),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1775,Z2472,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1144 71),Z2022,(R u50 Z2766 50)⟩,⟨⟨Z434,Z3936,Z434,Z434⟩,(R u92 Z1411 92),Z2253,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z674 70),Z4015,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R u92 Z1624 92) 96),Z2374,Z3385⟩,⟨⟨Z919,Z4107,Z919,Z919⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2503 57),Z3603⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3837,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1194 96),Z2063,(R u63 Z2808 63)⟩,⟨⟨Z484,Z3957,Z484,Z484⟩,(R Z1450 u61 61),Z2273,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4034,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1673 65),(R u63 Z2394 63),Z3441⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z4127,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1869,(R (R Z2619 u52 52) u59 59),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1057,(R Z4159 u60 60),Z1057,Z1057⟩,(R u70 Z1947 70),(R Z2695 u114 114)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R Z2853 u127 127)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3981,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u96 Z1518 96),Z2333,Z3307⟩,⟨⟨(R u1 Z802 1),Z4059,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1745 u114 114),(R (R Z2458 u44 44) u64 64),Z3522⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3776,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1110,(R u71 Z1991 71),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z386 1),Z3922,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u92 Z1356 92),(R (R Z2195 u44 44) u59 59),Z2899⟩,⟨⟨(R u6 Z641 6),Z3999,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1562 96),Z2357,Z3339⟩,⟨⟨(R Z894 u114 114),Z4080,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1783,Z2482,Z3578⟩⟩,⟨⟨⟨Z188,Z3820,Z188,Z188⟩,(R u71 Z1153 71),Z2033,(R u50 Z2771 50)⟩,⟨⟨Z443,Z3943,Z443,Z443⟩,(R u92 Z1416 92),Z2257,(R u92 Z3097 92)⟩,⟨⟨Z686,Z4020,Z686,Z686⟩,(R u96 Z1629 96),Z2381,Z3403⟩,⟨⟨Z931,Z4111,Z931,Z931⟩,Z1839,(R u50 Z2551 50),Z3620⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 Z1204 96),(R u57 Z2074 57),(R u63 Z2815 63)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,(R Z1454 u61 61),Z2283,(R u125 Z3187 125)⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u50 Z1696 50),(R u63 Z2401 63),Z3469⟩,⟨⟨Z1000,Z4132,Z1000,Z1000⟩,(R Z1901 u69 69),(R (R Z2641 u113 113) u123 123),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1067 6),(R Z4165 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1958,Z2700⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1295 u28 28) u58 58),(R Z2165 u105 105),Z2859⟩,⟨⟨Z580,Z3985,Z580,Z580⟩,(R u96 Z1523 96),Z2337,(R Z3311 u127 127)⟩,⟨⟨(R u65 Z821 65),Z4065,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1751,Z2463,Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3783,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),(R u71 Z2002 71),Z2756⟩,⟨⟨(R u65 Z405 65),Z3928,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u92 Z1403 92),(R (R Z2217 u105 105) u123 123),Z2906⟩,⟨⟨(R u6 Z648 6),Z4005,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1586 u127 127),Z2361,Z3372⟩,⟨⟨Z898,Z4085,Z898,Z898⟩,Z1795,Z2486,Z3593⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3826,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,Z2043,Z2793⟩,⟨⟨Z463,Z3947,Z463,Z463⟩,(R u96 (R u92 Z1420 92) 96),Z2261,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z700 7),Z4024,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1640,(R u63 Z2385 63),Z3424⟩,⟨⟨Z942,Z4117,Z942,Z942⟩,Z1848,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3873,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1223 57),(R u57 Z2081 57),(R u63 Z2820 63)⟩,⟨⟨Z510,Z3967,Z510,Z510⟩,Z1487,(R Z2299 u61 61),(R u63 Z3231 63)⟩,⟨⟨Z739,Z4044,Z739,Z739⟩,Z1704,Z2413,Z3479⟩,⟨⟨Z1019,(R Z4137 u60 60),Z1019,Z1019⟩,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),(R u7 Z1968 7),Z2707⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3912,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1333,(R Z2169 u122 122),(R Z2883 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3991,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1546,Z2342,Z3320⟩,⟨⟨Z847,Z4069,Z847,Z847⟩,Z1763,Z2468,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1129 7),Z2011,Z2761⟩,⟨⟨Z425,Z3932,Z425,Z425⟩,(R u96 (R u92 Z1407 92) 96),(R (R Z2222 u105 105) u123 123),Z2910⟩,⟨⟨(R u70 Z661 70),(R Z4009 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 (R u92 Z1619 92) 96),Z2368,Z3378⟩,⟨⟨Z905,Z4102,Z905,Z905⟩,Z1803,(R u57 (R u50 Z2496 50) 57),Z3598⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3830,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1187 u32 32),Z2054,(R Z2802 u114 114)⟩,⟨⟨Z474,Z3951,Z474,Z474⟩,Z1431,Z2266,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u7 Z706 7),(R Z4029 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1650 1),Z2389,Z3434⟩,⟨⟨Z954,Z4121,Z954,Z954⟩,Z1857,Z2607,Z3654⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3877,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1231 57),Z2122,Z2829⟩,⟨⟨Z519,Z3971,Z519,Z519⟩,Z1499,(R u125 Z2305 125),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R Z763 u32 32),Z4049,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1715,(R Z2432 u127 127),Z3509⟩,⟨⟨(R Z1028 u5 5),Z4143,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u6 Z1921 6),Z2681,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3719,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1051 u69 69),(R Z4155 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u70 Z1938 70),Z2692⟩,⟨⟨(R u71 Z311 71),Z3899,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1274,(R (R Z2140 u44 44) u58 58),Z2839⟩,⟨⟨Z532,Z3976,Z532,Z532⟩,(R u96 Z1509 96),Z2330,Z3304⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,(R Z1742 u114 114),Z2439,Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),(R u7 Z1977 7),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3919,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z2891⟩,⟨⟨(R Z628 u69 69),Z3996,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u63 Z1553 63),Z2351,Z3333⟩,⟨⟨(R u50 Z860 50),Z4075,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1777,Z2473,Z3574⟩⟩,⟨⟨⟨Z161,Z3805,Z161,Z161⟩,(R u71 Z1146 71),Z2023,Z2767⟩,⟨⟨Z437,Z3939,Z437,Z437⟩,(R u96 (R u92 Z1412 92) 96),Z2254,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z676 70),Z4016,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u92 Z1625 92) 96),Z2377,Z3386⟩,⟨⟨Z921,Z4108,Z921,Z921⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57),Z3606⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3839,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,(R u57 Z2067 57),(R u63 Z2811 63)⟩,⟨⟨Z490,Z3958,Z490,Z490⟩,(R Z1451 u61 61),Z2274,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4036,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1679 65),(R u63 Z2396 63),Z3443⟩,⟨⟨(R (R Z977 u28 28) u52 52),Z4128,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R Z1874 u5 5),Z2626,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1949 70),(R Z2696 u114 114)⟩,⟨⟨Z315,Z3905,Z315,Z315⟩,(R (R Z1292 u28 28) u58 58),Z2154,(R Z2854 u127 127)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3982,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u96 Z1519 96),Z2334,(R u96 Z3308 96)⟩,⟨⟨(R u1 Z804 1),(R Z4060 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1746,(R (R Z2460 u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3778,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2753⟩,⟨⟨Z391,Z3923,Z391,Z391⟩,Z1365,Z2201,Z2901⟩,⟨⟨(R u6 Z642 6),Z4000,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1563 96),Z2358,Z3341⟩,⟨⟨(R Z895 u114 114),Z4081,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1786,Z2483,Z3579⟩⟩,⟨⟨⟨Z189,Z3823,Z189,Z189⟩,(R u71 Z1155 71),Z2034,Z2781⟩,⟨⟨Z446,Z3944,Z446,Z446⟩,(R u92 Z1417 92),Z2258,(R u92 Z3098 92)⟩,⟨⟨(R u7 Z694 7),Z4021,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 (R u92 Z1630 92) 96),Z2382,Z3410⟩,⟨⟨Z933,Z4113,Z933,Z933⟩,Z1842,(R u50 Z2560 50),Z3633⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3861,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1207 96),(R u57 Z2076 57),(R u63 Z2817 63)⟩,⟨⟨Z500,Z3962,Z500,Z500⟩,(R Z1475 u89 89),Z2287,(R u125 Z3192 125)⟩,⟨⟨(R u71 Z730 71),Z4040,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1698,Z2409,Z3470⟩,⟨⟨Z1004,Z4134,Z1004,Z1004⟩,Z1905,(R (R Z2642 u113 113) u123 123),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1071 6),(R u7 Z1962 7),Z2701⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3909,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u92 Z1309 92),(R (R Z2166 u105 105) u122 122),Z2869⟩,⟨⟨Z590,Z3986,Z590,Z590⟩,Z1532,Z2339,Z3317⟩,⟨⟨(R u65 Z830 65),Z4066,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1752,Z2464,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1124 7),(R u71 Z2003 71),(R u50 Z2758 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3929,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u92 Z1404 92),(R (R Z2219 u105 105) u123 123),Z2907⟩,⟨⟨(R u6 Z650 6),Z4006,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u92 Z1614 92) 96),Z2362,Z3373⟩,⟨⟨Z900,Z4086,Z900,Z900⟩,Z1798,Z2487,Z3594⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3827,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1170,Z2045,Z2794⟩,⟨⟨Z466,Z3948,Z466,Z466⟩,(R u92 Z1421 92),Z2262,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z701 7),Z4026,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1644 1),Z2386,Z3427⟩,⟨⟨Z945,Z4118,Z945,Z945⟩,Z1849,(R (R u50 Z2566 50) u58 58),Z3651⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3874,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1225 57),(R u57 Z2083 57),(R u63 Z2821 63)⟩,⟨⟨Z512,Z3968,Z512,Z512⟩,Z1488,(R Z2300 u61 61),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z746,(R Z4045 u60 60),Z746,Z746⟩,(R u50 Z1705 50),Z2415,Z3483⟩,⟨⟨Z1022,Z4138,Z1022,Z1022⟩,(R u6 Z1915 6),Z2678,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R u7 Z1971 7),Z2710⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3915,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1334,Z2170,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3992,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u63 Z1547 63),Z2343,Z3321⟩,⟨⟨(R u50 Z849 50),Z4071,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1768,Z2469,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1130 7),Z2016,Z2762⟩,⟨⟨Z428,(R Z3933 u60 60),Z428,Z428⟩,(R u96 (R u92 Z1408 92) 96),Z2250,Z2911⟩,⟨⟨(R u70 Z664 70),(R Z4010 u60 60),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 (R u92 Z1620 92) 96),Z2369,Z3380⟩,⟨⟨Z907,Z4103,Z907,Z907⟩,(R (R Z1820 u44 44) u52 52),(R u57 (R u50 Z2497 50) 57),Z3599⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3831,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1189 u32 32),Z2059,(R Z2804 u114 114)⟩,⟨⟨Z477,Z3952,Z477,Z477⟩,Z1439,Z2267,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 Z714 71),Z4030,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1653 1),(R u63 Z2390 63),Z3436⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4123,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1858,(R (R Z2615 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3878,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1232 57),Z2124,Z2833⟩,⟨⟨Z521,Z3972,Z521,Z521⟩,Z1500,(R u125 Z2316 125),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨(R u96 Z775 96),Z4051,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1721,(R Z2433 u127 127),Z3510⟩,⟨⟨Z1034,(R Z4144 u60 60),Z1034,Z1034⟩,(R u6 Z1923 6),Z2682,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1055 u69 69),Z4156,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u70 Z1944 70),Z2693⟩,⟨⟨(R u71 Z312 71),Z3901,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1275,(R (R Z2141 u44 44) u58 58),Z2844⟩,⟨⟨(R Z549 u44 44),Z3979,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 Z1510 96),Z2331,(R u96 Z3305 96)⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1743 u114 114),Z2450,Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3763,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),(R u7 Z1978 7),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3920,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z2896⟩,⟨⟨(R u6 Z635 6),Z3997,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1555 u32 32),Z2353,Z3335⟩,⟨⟨(R u50 Z863 50),Z4078,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1778,Z2474,Z3575⟩⟩,⟨⟨⟨Z163,Z3806,Z163,Z163⟩,(R u71 Z1148 71),Z2025,Z2768⟩,⟨⟨Z440,Z3940,Z440,Z440⟩,(R u96 (R u92 Z1413 92) 96),Z2255,Z3095⟩,⟨⟨(R u70 Z677 70),Z4017,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u92 Z1626 92) 96),Z2379,Z3388⟩,⟨⟨Z928,Z4109,Z928,Z928⟩,Z1828,(R u50 Z2547 50),Z3610⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3840,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1198 96),(R u57 Z2070 57),Z2813⟩,⟨⟨Z493,Z3959,Z493,Z493⟩,(R Z1452 u61 61),Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4037,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1693,(R u63 Z2398 63),Z3445⟩,⟨⟨(R u92 Z986 92),(R Z4129 u60 60),(R u92 Z986 92),(R u92 Z986 92)⟩,(R Z1875 u5 5),Z2627,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1063 6),(R Z4162 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1950 70),(R Z2697 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1293 u28 28) u58 58),Z2161,(R Z2856 u127 127)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3983,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u96 Z1520 96),Z2335,(R u96 Z3309 96)⟩,⟨⟨(R u1 Z811 1),Z4061,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1748,(R (R Z2461 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3780,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),(R u71 Z1994 71),(R u50 Z2754 50)⟩,⟨⟨(R u65 Z396 65),Z3924,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1374 u89 89) u123 123),Z2203,Z2902⟩,⟨⟨(R u6 Z644 6),Z4003,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1565 96),Z2359,Z3352⟩,⟨⟨(R Z896 u114 114),Z4082,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1789,Z2484,Z3589⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3824,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1156 71),Z2035,Z2782⟩,⟨⟨Z457,Z3945,Z457,Z457⟩,(R u96 (R u92 Z1418 92) 96),Z2259,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4022,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 (R u92 Z1632 92) 96),Z2383,Z3415⟩,⟨⟨Z937,Z4114,Z937,Z937⟩,Z1846,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3642⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1212,(R u57 Z2078 57),Z2818⟩,⟨⟨Z504,Z3963,Z504,Z504⟩,Z1481,Z2294,(R u125 Z3194 125)⟩,⟨⟨(R u71 Z732 71),Z4042,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u50 Z1699 50),Z2410,Z3471⟩,⟨⟨Z1009,Z4135,Z1009,Z1009⟩,(R u6 Z1909 6),(R Z2643 u113 113),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1073 6),(R u7 Z1965 7),Z2703⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3910,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z596,Z3987,Z596,Z596⟩,Z1534,Z2340,Z3318⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4067,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1754,Z2465,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1126 7),(R u71 Z2004 71),(R u50 Z2759 50)⟩,⟨⟨Z421,Z3930,Z421,Z421⟩,(R u92 Z1405 92),(R (R Z2220 u105 105) u123 123),Z2908⟩,⟨⟨(R u6 Z651 6),Z4007,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1616 96),Z2366,Z3375⟩,⟨⟨Z902,(R Z4087 u60 60),Z902,Z902⟩,Z1799,(R u57 (R u50 Z2490 50) 57),Z3595⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3828,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1176,Z2048,(R Z2800 u114 114)⟩,⟨⟨Z468,Z3949,Z468,Z468⟩,Z1428,Z2263,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u7 Z703 7),Z4027,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1647 1),Z2387,Z3432⟩,⟨⟨Z950,Z4119,Z950,Z950⟩,Z1850,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3875,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),Z2086,(R u63 Z2823 63)⟩,⟨⟨Z513,Z3969,Z513,Z513⟩,Z1490,(R Z2301 u61 61),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z752,Z4046,Z752,Z752⟩,(R u50 Z1707 50),Z2419,Z3501⟩,⟨⟨(R Z1025 u5 5),Z4141,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1918 6),Z2679,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R u7 Z1973 7),Z2712⟩,⟨⟨Z368,Z3916,Z368,Z368⟩,Z1339,Z2181,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z607,Z3993,Z607,Z607⟩,(R u63 Z1549 63),Z2345,Z3327⟩,⟨⟨(R u50 Z854 50),Z4072,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1769,Z2470,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1139 71),Z2017,(R u50 Z2764 50)⟩,⟨⟨Z431,(R Z3934 u60 60),Z431,Z431⟩,(R u92 Z1409 92),Z2251,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z667 70),Z4011,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1621 96),Z2371,Z3382⟩,⟨⟨Z913,Z4104,Z913,Z913⟩,(R Z1821 u44 44),(R u57 Z2499 57),Z3601⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3833,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1191 96),Z2060,Z2806⟩,⟨⟨Z480,Z3955,Z480,Z480⟩,Z1440,Z2268,Z3158⟩,⟨⟨(R u71 Z717 71),Z4032,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1659 1),(R u63 Z2392 63),Z3437⟩,⟨⟨(R Z974 u52 52),Z4124,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1860,(R (R Z2616 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3879,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1234 57),Z2126,Z2835⟩,⟨⟨Z522,(R Z3973 u60 60),Z522,Z522⟩,(R Z1502 u32 32),(R u125 Z2318 125),Z3301⟩,⟨⟨(R u96 Z781 96),Z4052,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1724,(R Z2434 u127 127),Z3512⟩,⟨⟨Z1037,Z4145,Z1037,Z1037⟩,(R u6 Z1924 6),Z2683,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1056 u69 69),Z4158,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1946 70),(R Z2694 u114 114)⟩,⟨⟨(R u71 Z313 71),Z3903,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1277,(R Z2142 u58 58),Z2845⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3980,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u96 Z1511 96),Z2332,(R u96 Z3306 96)⟩,⟨⟨(R u1 Z798 1),Z4058,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1744 u114 114),(R (R Z2456 u44 44) u64 64),Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3775,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1105,(R u71 Z1988 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3921,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1348 u59 59),(R (R Z2194 u44 44) u59 59),Z2897⟩,⟨⟨(R u6 Z638 6),Z3998,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1561 96),Z2356,Z3337⟩,⟨⟨Z876,Z4079,Z876,Z876⟩,Z1780,Z2476,Z3577⟩⟩,⟨⟨⟨Z164,Z3808,Z164,Z164⟩,(R u71 Z1152 71),Z2028,(R u50 Z2770 50)⟩,⟨⟨Z442,Z3942,Z442,Z442⟩,(R u96 (R u92 Z1414 92) 96),Z2256,(R u92 Z3096 92)⟩,⟨⟨(R u70 Z679 70),Z4018,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1627 96),Z2380,Z3390⟩,⟨⟨Z929,(R Z4110 u60 60),Z929,Z929⟩,Z1837,(R u50 Z2548 50),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3841,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R u57 Z2072 57),(R u63 Z2814 63)⟩,⟨⟨Z495,Z3960,Z495,Z495⟩,(R Z1453 u61 61),Z2280,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1695,(R u63 Z2399 63),Z3446⟩,⟨⟨(R u92 Z995 92),Z4130,(R u92 Z995 92),(R u92 Z995 92)⟩,(R Z1900 u69 69),Z2630,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1065 6),Z4163,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1951 70),(R Z2699 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3907,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1294 u58 58),(R (R Z2164 u105 105) u122 122),(R Z2858 u127 127)⟩,⟨⟨(R u92 Z556 92),Z3984,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u96 Z1522 96),Z2336,(R u96 Z3310 96)⟩,⟨⟨Z814,Z4063,Z814,Z814⟩,Z1749,Z2462,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3782,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z2755⟩,⟨⟨(R u65 Z399 65),Z3927,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 (R u92 Z1402 92) 96),Z2214,Z2904⟩,⟨⟨(R u6 Z647 6),Z4004,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1566 96),Z2360,Z3353⟩,⟨⟨(R Z897 u114 114),Z4084,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1794,Z2485,Z3591⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3825,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1158,Z2038,Z2783⟩,⟨⟨Z460,Z3946,Z460,Z460⟩,(R u96 (R u92 Z1419 92) 96),Z2260,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 Z697 7),Z4023,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1637 96),Z2384,Z3417⟩,⟨⟨Z939,Z4115,Z939,Z939⟩,Z1847,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1220 57),(R u57 Z2080 57),Z2819⟩,⟨⟨Z507,Z3964,Z507,Z507⟩,Z1486,(R Z2297 u61 61),(R Z3210 u122 122)⟩,⟨⟨Z735,Z4043,Z735,Z735⟩,(R u50 Z1701 50),Z2412,Z3472⟩,⟨⟨Z1013,Z4136,Z1013,Z1013⟩,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1074 6),(R u7 Z1967 7),Z2704⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1322,(R (R Z2168 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z599,Z3988,Z599,Z599⟩,Z1545,Z2341,Z3319⟩,⟨⟨Z845,Z4068,Z845,Z845⟩,Z1760,Z2466,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),Z2005,(R u50 Z2760 50)⟩,⟨⟨Z424,Z3931,Z424,Z424⟩,(R u96 (R u92 Z1406 92) 96),(R Z2221 u123 123),Z2909⟩,⟨⟨(R u6 Z653 6),Z4008,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 (R u92 Z1618 92) 96),Z2367,Z3376⟩,⟨⟨Z903,Z4088,Z903,Z903⟩,Z1800,(R u57 (R u50 Z2493 50) 57),Z3596⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3829,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1184 u32 32),Z2051,(R Z2801 u114 114)⟩,⟨⟨Z469,Z3950,Z469,Z469⟩,Z1430,Z2265,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u7 Z704 7),Z4028,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1649 1),(R u63 Z2388 63),Z3433⟩,⟨⟨Z951,(R Z4120 u60 60),Z951,Z951⟩,Z1851,Z2594,Z3653⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3876,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1229 57),Z2117,(R u63 Z2824 63)⟩,⟨⟨Z516,Z3970,Z516,Z516⟩,Z1491,(R Z2302 u61 61),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z760 u32 32),Z4048,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u50 Z1710 50),Z2421,Z3508⟩,⟨⟨(R Z1027 u5 5),Z4142,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u6 Z1920 6),Z2680,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),(R u7 Z1974 7),Z2713⟩,⟨⟨(R u1 Z373 1),Z3917,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1344 u28 28) u59 59),Z2183,Z2888⟩,⟨⟨Z619,Z3994,Z619,Z619⟩,(R u63 Z1550 63),Z2346,Z3328⟩,⟨⟨Z856,Z4073,Z856,Z856⟩,Z1772,Z2471,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1142 71),Z2019,(R u50 Z2765 50)⟩,⟨⟨Z433,Z3935,Z433,Z433⟩,(R u92 Z1410 92),Z2252,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z670 70),Z4012,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1623 96),Z2372,Z3384⟩,⟨⟨Z916,Z4105,Z916,Z916⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2502 57),Z3602⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3835,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1193,Z2061,Z2807⟩,⟨⟨Z481,Z3956,Z481,Z481⟩,Z1442,Z2269,Z3178⟩,⟨⟨(R u71 Z720 71),Z4033,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1670 65),Z2393,Z3439⟩,⟨⟨(R (R Z975 u28 28) u52 52),Z4126,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1866,(R (R Z2618 u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3881,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1235 57),Z2135,Z2836⟩,⟨⟨Z528,(R Z3974 u60 60),Z528,Z528⟩,(R Z1505 u32 32),(R Z2324 u105 105),Z3302⟩,⟨⟨(R u96 Z784 96),Z4053,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1730,Z2435,Z3514⟩,⟨⟨Z1041,Z4153,Z1041,Z1041⟩,(R u6 Z1925 6),Z2690,Z3716⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
