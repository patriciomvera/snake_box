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
private def s1821854 : Store4 := (node (node (node (node (node (lf 548883) (lf 105015844192414) (lf 1612349146650951718) (lf 98967321215016)) (node (lf 50031738707987) (lf 5436448843) (lf 1657386792662171696) (lf 119860995244116)) (node (lf 56628003282983) (lf 120960776315076) (lf 3244303) (lf 56628003282983)) (node (lf 3691405347) (lf 139103322218709) (lf 3391835) (lf 3691405347))) (node (node (lf 1433759) (lf 5704884293) (lf 1925227) (lf 109963242962996)) (node (lf 10537361557) (lf 7449731147) (lf 17248887001) (lf 126458870415456)) (node (lf 1333091880732508196) (lf 122060220711062) (lf 3457321) (lf 1333091880732508196)) (node (lf 1396149973036711974) (lf 6376087631) (lf 3539301) (lf 1396149973036711974))) (node (node (lf 46731190542357) (lf 12027736546106405347394) (lf 7584194637) (lf 126456051843126)) (node (lf 14966595743) (lf 53331750395977) (lf 16980484285) (lf 14966595743)) (node (lf 3020251173) (lf 52233044189259) (lf 3506487) (lf 3020251173)) (node (lf 1531963) (lf 53332555735073) (lf 3359091) (lf 1531963))) (node (node (lf 118209782161559) (lf 1477224663142154248) (lf 7449960527) (lf 1753174)) (node (lf 6644129827) (lf 5704933443) (lf 3326211) (lf 6644129827)) (node (lf 16040468655) (lf 53332555767885) (lf 3195211) (lf 16040468655)) (node (lf 103916399665325) (lf 843875) (lf 3539325) (lf 103916399665325)))) (node (node (node (lf 1597603) (lf 4765294659) (lf 130857454854310) (lf 109962437656616)) (node (lf 102815008776339) (lf 6241787981) (lf 132507057856721) (lf 138552693194836)) (node (lf 10847144912193109418018) (lf 1761367) (lf 3227925) (lf 10847144912193109418018)) (node (lf 1482805) (lf 139103053717661) (lf 3342685) (lf 1482805))) (node (node (lf 1812111379) (lf 112163609419970) (lf 13355938164705535475754) (lf 123157382692916)) (node (lf 12684861589) (lf 14027448523) (lf 2072811) (lf 128658296356966)) (node (lf 11879653543) (lf 119311441764505) (lf 3178801) (lf 11879653543)) (node (lf 11437260579116744491030) (lf 123710025195735) (lf 3457383) (lf 11437260579116744491030))) (node (node (lf 117110136283283) (lf 127007486173379) (lf 132507057873069) (lf 1523770)) (node (lf 12819095703) (lf 12396716465226540220488) (lf 770110) (lf 12819095703)) (node (lf 7315365933) (lf 14967087323) (lf 3440955) (lf 7315365933)) (node (lf 11584834534455804051482) (lf 1585320401457250336) (lf 3506547) (lf 11584834534455804051482))) (node (node (lf 963870386017198226) (lf 128107132035269) (lf 110620845065368920025317422) (lf 1917034)) (node (lf 1351717) (lf 5839151123) (lf 3482023) (lf 1351717)) (node (lf 16040452263) (lf 68725987057693) (lf 3375445) (lf 16040452263)) (node (lf 1135011022429847708) (lf 7181492323) (lf 100065759117336) (lf 1135011022429847708)))) (node (node (node (lf 368669) (lf 13624713411) (lf 16175145191) (lf 123156577386536)) (node (lf 2214830107) (lf 14027432133) (lf 8892402629997261095088) (lf 128657222615126)) (node (lf 127005338427555) (lf 1540282755446358038) (lf 3195163) (lf 127005338427555)) (node (lf 1387137825643986964) (lf 53332690034767) (lf 3440993) (lf 1387137825643986964))) (node (node (lf 10134659219) (lf 1630279) (lf 68727060930667) (lf 138550545711156)) (node (lf 4228128799) (lf 16040714443) (lf 1925307) (lf 138554169589866)) (node (lf 58827831861283) (lf 15101272277) (lf 3424565) (lf 58827831861283)) (node (lf 12282405017) (lf 123710025162911) (lf 3457387) (lf 12282405017))) (node (node (lf 954848893111279762) (lf 1035941177416278210) (lf 1957999) (lf 119859250413626)) (node (lf 53328528793625) (lf 132506252353743) (lf 17249050849) (lf 53328528793625)) (node (lf 15906218149) (lf 1810525) (lf 3547567) (lf 15906218149)) (node (lf 33539064504365) (lf 123709890961617) (lf 3187075) (lf 33539064504365))) (node (node (lf 10330320810210796666888) (lf 8560262142083443753096) (lf 131407411994799) (lf 117661166649416)) (node (lf 29140078370853) (lf 46734814781461) (lf 3178765) (lf 29140078370853)) (node (lf 62125695672361) (lf 105181121531399715726917660) (lf 3490133) (lf 62125695672361)) (node (lf 4228341807) (lf 195720318304292) (lf 116558433779736) (lf 4228341807)))) (node (node (node (lf 1679517) (lf 5704818755) (lf 16175145161) (lf 138549740404776)) (node (lf 4093911069) (lf 5436465223) (lf 811091) (lf 126458467762266)) (node (lf 1035923583082487970) (lf 122609976533143) (lf 3211553) (lf 1035923583082487970)) (node (lf 12685058197) (lf 53332690001951) (lf 3391845) (lf 12685058197))) (node (node (lf 29138736029715) (lf 56630151028807) (lf 7315742765) (lf 116560447045686)) (node (lf 6375596055) (lf 8781650092566125297862) (lf 208915598770268) (lf 6375596055)) (node (lf 1053937981860438178) (lf 123709622395033) (lf 3359031) (lf 1053937981860438178)) (node (lf 1482921) (lf 1008928926440472734) (lf 3375473) (lf 1482921))) (node (node (lf 47830836387863) (lf 40136939708425) (lf 7584211023) (lf 131953878499386)) (node (lf 88521290514584) (lf 1080978823360118984) (lf 3187075) (lf 88521290514584)) (node (lf 4228243495) (lf 53332555816989) (lf 3408201) (lf 4228243495)) (node (lf 68723570860061) (lf 9445746397716005191840) (lf 3416479) (lf 68723570860061))) (node (node (lf 10805780629) (lf 12175256455500821782594) (lf 1076488969238724782) (lf 128656283091016)) (node (lf 99517413499043) (lf 12544200348022960848916) (lf 3293453) (lf 99517413499043)) (node (lf 3691421747) (lf 121510733455565) (lf 3473751) (lf 3691421747)) (node (lf 11732412989545260630046) (lf 1892455) (lf 126454038577176) (lf 11732412989545260630046))))) (node (node (node (node (lf 141841429446674) (lf 105015844126878) (lf 128108608413863) (lf 100066832859176)) (node (lf 10404224882845128286226) (lf 5167996997) (lf 132507192107217) (lf 123159530176596)) (node (lf 56628540153895) (lf 120960776315028) (lf 3260687) (lf 56628540153895)) (node (lf 3691405331) (lf 123709890928797) (lf 3440987) (lf 3691405331))) (node (node (lf 1695903) (lf 117111478853827) (lf 61030076801099) (lf 116560312827956)) (node (lf 12684861595) (lf 6375989319) (lf 2105577) (lf 128657893703776)) (node (lf 1333088032240467976) (lf 123709622509781) (lf 3522857) (lf 1333088032240467976)) (node (lf 1396149973036711958) (lf 6376087583) (lf 3359079) (lf 1396149973036711958))) (node (node (lf 46732801155093) (lf 127007083520195) (lf 68727060930605) (lf 128655075131446)) (node (lf 10671579287) (lf 62127843418185) (lf 1153060608667254972) (lf 10671579287)) (node (lf 7315234859) (lf 52232909905995) (lf 3522871) (lf 7315234859)) (node (lf 34638710399003) (lf 1585320401457348688) (lf 3391859) (lf 34638710399003))) (node (node (lf 118208171532435) (lf 1477224663142137864) (lf 7449960495) (lf 1785946)) (node (lf 11208532131) (lf 5704933395) (lf 3350935) (lf 11208532131)) (node (lf 11745452199) (lf 68725987057749) (lf 3178833) (lf 11745452199)) (node (lf 103916399665309) (lf 876643) (lf 3383707) (lf 103916399665309)))) (node (node (node (lf 13020446866) (lf 5033746499) (lf 1071984270166769830) (lf 116559507521576)) (node (lf 120407194820755) (lf 7315529805) (lf 141303419314385) (lf 119861129461846)) (node (lf 127004935774371) (lf 52232641470487) (lf 3277079) (lf 127004935774371)) (node (lf 29140480991253) (lf 9298167940976811278492) (lf 3318163) (lf 29140480991253))) (node (node (lf 1812127763) (lf 116561655931074) (lf 13355938164155175485482) (lf 126455917625396)) (node (lf 14832345237) (lf 14027448519) (lf 2072795) (lf 131956831289446)) (node (lf 11342766217) (lf 15101272279) (lf 3309873) (lf 11342766217)) (node (lf 12819292327) (lf 123710025195727) (lf 3506535) (lf 12819292327))) (node (node (lf 117110136316053) (lf 127008023044291) (lf 139104396091597) (lf 109963645616186)) (node (lf 14966579351) (lf 12396716473473078771788) (lf 7382745150) (lf 14966579351)) (node (lf 11879686309) (lf 14967070923) (lf 3277117) (lf 11879686309)) (node (lf 11584825526706189451290) (lf 141302345490653) (lf 3539315) (lf 11584825526706189451290))) (node (node (lf 1253401) (lf 128107668906181) (lf 132507192090855) (lf 1966192)) (node (lf 29139809902627) (lf 6107586627) (lf 3514795) (lf 29139809902627)) (node (lf 16040583343) (lf 68725718556749) (lf 3391829) (lf 16040583343)) (node (lf 1135011022027194524) (lf 6913024035) (lf 102264782405656) (lf 1135011022027194524)))) (node (node (node (lf 630813) (lf 1613893) (lf 15638257865) (lf 126455112319016)) (node (lf 1946378261) (lf 14832771277) (lf 9445818464107209818288) (lf 131955757547606)) (node (lf 127005875298467) (lf 1540278906820018198) (lf 3244315) (lf 127005875298467)) (node (lf 11363464594523139899412) (lf 6510338139) (lf 3490145) (lf 11363464594523139899412))) (node (node (lf 10403094675) (lf 47833655337027) (lf 62129722712141) (lf 102266795671606)) (node (lf 4228112411) (lf 14966972615) (lf 1794235) (lf 138554572243056)) (node (lf 10994736874783114616866) (lf 14564368585) (lf 3473717) (lf 10994736874783114616866)) (node (lf 1499317) (lf 122610245099727) (lf 3285391) (lf 1499317))) (node (node (lf 1237015) (lf 1035945575865442498) (lf 62129856929895) (lf 123157785346106)) (node (lf 53328528777241) (lf 132506252353741) (lf 17248952545) (lf 53328528777241)) (node (lf 15906349229) (lf 53332555817045) (lf 3211591) (lf 15906349229)) (node (lf 33539064504349) (lf 123709890961569) (lf 3219847) (lf 33539064504349))) (node (node (lf 1261025489527685140) (lf 58829979623499) (lf 1080995317913796814) (lf 119860189937736)) (node (lf 3020234789) (lf 1531274456545771588) (lf 3195149) (lf 3020234789)) (node (lf 1369155862660497452) (lf 123709890978005) (lf 3359063) (lf 1369155862660497452)) (node (lf 4228341791) (lf 195719646969892) (lf 117657945423896) (lf 4228341791)))) (node (node (node (lf 1679533) (lf 46734412161093) (lf 16175145129) (lf 100067638165556)) (node (lf 6241361941) (lf 6376005711) (lf 811059) (lf 128657491050586)) (node (lf 1035927981128999074) (lf 122060287959238) (lf 3277089) (lf 1035927981128999074)) (node (lf 12148056213) (lf 6510338127) (lf 3424613) (lf 12148056213))) (node (node (lf 46730922074131) (lf 56630687899719) (lf 68726792478797) (lf 117659958689846)) (node (lf 6375858207) (lf 1712209) (lf 208915598770236) (lf 6375858207)) (node (lf 1053944578930204834) (lf 15101272217) (lf 3408183) (lf 1053944578930204834)) (node (lf 1482905) (lf 1843297) (lf 3408241) (lf 1482905))) (node (node (lf 47832447000599) (lf 1477224663142154308) (lf 7584210991) (lf 138550948364346)) (node (lf 123156108116120) (lf 1080987069898670284) (lf 3195139) (lf 123156108116120)) (node (lf 7449600047) (lf 51133398294605) (lf 3424585) (lf 7449600047)) (node (lf 68723570810925) (lf 9445746397716005126304) (lf 3441021) (lf 68723570810925))) (node (node (lf 10805780617) (lf 12175328513094859710530) (lf 1974385) (lf 131954818023496)) (node (lf 94569275629730) (lf 1531274456545656852) (lf 3326221) (lf 94569275629730)) (node (lf 3959857203) (lf 139103053766869) (lf 3490135) (lf 3959857203)) (node (lf 105015911309487) (lf 1612349146651181126) (lf 128653061865496) (lf 105015911309487))))) (node (node (node (node (lf 1335443) (lf 105015575691422) (lf 131407143297191) (lf 102265856147496)) (node (lf 10404368998033204142098) (lf 7315497035) (lf 141303419363537) (lf 126458065109076)) (node (lf 56628540137507) (lf 118761551593620) (lf 3293455) (lf 56628540137507)) (node (lf 3959840803) (lf 139103322218653) (lf 3490139) (lf 3959840803))) (node (node (lf 1695919) (lf 117111747289283) (lf 61030076801067) (lf 117659824472116)) (node (lf 10805813397) (lf 7449731143) (lf 1908953) (lf 131956428636256)) (node (lf 1333091880732508168) (lf 119311441764553) (lf 3260715) (lf 1333091880732508168)) (node (lf 1396146124410372118) (lf 6376054863) (lf 3408231) (lf 1396146124410372118))) (node (node (lf 46732801187861) (lf 127007486189767) (lf 8389501005) (lf 131953610063926)) (node (lf 12819095707) (lf 62128917192777) (lf 901214) (lf 12819095707)) (node (lf 4094042157) (lf 12765570287955625001034) (lf 3359035) (lf 4094042157)) (node (lf 34638576115739) (lf 1585320401457348640) (lf 3424627) (lf 34638576115739))) (node (node (lf 118209782210711) (lf 114912455614661) (lf 7449927759) (lf 1835104)) (node (lf 11476983971) (lf 6107619411) (lf 3416479) (lf 11476983971)) (node (lf 16040452267) (lf 53332555767837) (lf 3211601) (lf 16040452267)) (node (lf 139100905971885) (lf 811075) (lf 92369177608216) (lf 139100905971885)))) (node (node (node (lf 40134926082057) (lf 6644392003) (lf 127558852591782) (lf 117659019165736)) (node (lf 837756402579759250) (lf 6241755205) (lf 9445818464107210014928) (lf 123159664394326)) (node (lf 127005338443943) (lf 47834326425623) (lf 3490073) (lf 127005338443943)) (node (lf 1387141674136125476) (lf 1826911) (lf 3375457) (lf 1387141674136125476))) (node (node (lf 5570224147) (lf 116561924366530) (lf 1941613) (lf 128654940913716)) (node (lf 1302559) (lf 14966989007) (lf 2072763) (lf 138553901154406)) (node (lf 11879653513) (lf 14564384969) (lf 3375413) (lf 11879653513)) (node (lf 12282290327) (lf 123710025195679) (lf 3539303) (lf 12282290327))) (node (node (lf 117110136348821) (lf 127008023109831) (lf 139104396091565) (lf 116560715481146)) (node (lf 14966841503) (lf 123709085573321) (lf 7382745150) (lf 14966841503)) (node (lf 12685025453) (lf 14967070875) (lf 3277119) (lf 12685025453)) (node (lf 855787295844155546) (lf 123710025179345) (lf 3252619) (lf 855787295844155546))) (node (node (lf 18143619768341) (lf 8560262138234951729288) (lf 132507192058063) (lf 2064508)) (node (lf 2751766563) (lf 6107586579) (lf 3547567) (lf 2751766563)) (node (lf 8781505959783715651750) (lf 68725718556701) (lf 3424597) (lf 8781505959783715651750)) (node (lf 1564735) (lf 7315677221) (lf 1245208) (lf 1564735)))) (node (node (node (lf 147339658756124) (lf 46734143692867) (lf 15638257833) (lf 128654135607336)) (node (lf 4093878299) (lf 14832738501) (lf 9445818464106941382832) (lf 138552827412566)) (node (lf 127005875364007) (lf 1540282755446259734) (lf 3277083) (lf 127005875364007)) (node (lf 1387141674136010772) (lf 53332690001999) (lf 3514795) (lf 1387141674136010772))) (node (node (lf 10403111059) (lf 56629748359235) (lf 8389501035) (lf 1490998)) (node (lf 6375596059) (lf 16040714439) (lf 138554170359994) (lf 6375596059)) (node (lf 102815948431523) (lf 14564368537) (lf 3506485) (lf 102815948431523)) (node (lf 1499305) (lf 122610245099679) (lf 3309935) (lf 1499305))) (node (node (lf 30238247673875) (lf 1646665) (lf 7584211051) (lf 126456320278586)) (node (lf 1297054836638056472) (lf 132506252353737) (lf 141304157569248) (lf 1297054836638056472)) (node (lf 4228259887) (lf 53332555817037) (lf 3342663) (lf 4228259887)) (node (lf 68723570860085) (lf 9445746397716005191888) (lf 3375485) (lf 68723570860085))) (node (node (lf 1261025489527668744) (lf 58829979639883) (lf 1080995317913796782) (lf 123158724870216)) (node (lf 3557105701) (lf 1531274456545771540) (lf 3244301) (lf 3557105701)) (node (lf 97318457409704) (lf 123709890977997) (lf 3408215) (lf 97318457409704)) (node (lf 4228309039) (lf 1603340847549022244) (lf 119856968712216) (lf 4228309039)))) (node (node (node (lf 13691617436) (lf 5167980613) (lf 15638012073) (lf 102266661453876)) (node (lf 6241624093) (lf 7449747535) (lf 679987) (lf 131956025983066)) (node (lf 1384489) (lf 122060287959190) (lf 3162407) (lf 1384489)) (node (lf 103366241058964) (lf 6510338079) (lf 3457381) (lf 103366241058964))) (node (node (lf 46732801122323) (lf 56630687948871) (lf 68726792478765) (lf 119858981978166)) (node (lf 10805829787) (lf 53331750412361) (lf 208915598639164) (lf 10805829787)) (node (lf 1417261) (lf 8265118743802991411352) (lf 3424567) (lf 1417261)) (node (lf 1384601) (lf 53332690051153) (lf 3441009) (lf 1384601))) (node (node (lf 10256632915856673923090) (lf 12101424440460528091144) (lf 7449960551) (lf 1638472)) (node (lf 2885984291) (lf 5839167571) (lf 3219847) (lf 2885984291)) (node (lf 11879702695) (lf 68725718605909) (lf 3457353) (lf 11879702695)) (node (lf 68723570810909) (lf 9445746397715736690848) (lf 3473789) (lf 68723570810909))) (node (node (lf 1269787) (lf 1053955576194228418) (lf 62129856946257) (lf 138551887888456)) (node (lf 1368103) (lf 121510599237829) (lf 3162383) (lf 1368103)) (node (lf 3557187619) (lf 121510733455517) (lf 3539287) (lf 3557187619)) (node (lf 105015911309471) (lf 1612349146651181094) (lf 131951596797976) (lf 105015911309471))))) (node (node (node (node (lf 1597587) (lf 1597507) (lf 130857454854342) (lf 1376296)) (node (lf 120407194837147) (lf 5436448837) (lf 141303419347177) (lf 128657088397396)) (node (lf 56628540203047) (lf 120960574849172) (lf 3326223) (lf 56628540203047)) (node (lf 3959840787) (lf 139103053717709) (lf 3277149) (lf 3959840787))) (node (node (lf 13825851550) (lf 954875284611965122) (lf 13355938164705535475786) (lf 119858847760436)) (node (lf 14832378013) (lf 7449862223) (lf 17181769944) (lf 138553498501216)) (node (lf 1333091880732491784) (lf 14564384981) (lf 3309867) (lf 1333091880732491784)) (node (lf 1396149973036613654) (lf 6376054815) (lf 3424615) (lf 1396149973036613654))) (node (node (lf 10182981046451145187346) (lf 127008023060679) (lf 8389500973) (lf 138550679928886)) (node (lf 14966579355) (lf 12396644407632502292552) (lf 901182) (lf 14966579355)) (node (lf 4094009381) (lf 12765570287955625000986) (lf 3391803) (lf 4094009381)) (node (lf 11584834534455804051498) (lf 12986944728738600452128) (lf 3473779) (lf 11584834534455804051498))) (node (node (lf 819742003801809042) (lf 128106595147973) (lf 7449927727) (lf 1884262)) (node (lf 93469629776035) (lf 5839151171) (lf 3449251) (lf 93469629776035)) (node (lf 12819226791) (lf 68725987057741) (lf 3342673) (lf 12819226791)) (node (lf 139100905971869) (lf 811043) (lf 98966247473176) (lf 139100905971869)))) (node (node (node (lf 11275534473) (lf 13356277955) (lf 130857387475110) (lf 119858042454056)) (node (lf 981871590655615122) (lf 13758980293) (lf 9445818464107210014896) (lf 126458199326806)) (node (lf 127005875314855) (lf 1540282755446358086) (lf 3162395) (lf 127005875314855)) (node (lf 1387141674136125460) (lf 53332690034775) (lf 3408225) (lf 1387141674136125460))) (node (node (lf 3422773267) (lf 116561924391109) (lf 7584194667) (lf 131953475846196)) (node (lf 2214846491) (lf 13893198023) (lf 1925339) (lf 131957099724906)) (node (lf 58827831877675) (lf 14564384921) (lf 3391797) (lf 58827831877675)) (node (lf 104465886920854) (lf 123710025162959) (lf 3359083) (lf 104465886920854))) (node (node (lf 810733705035423890) (lf 963883583378350274) (lf 1135037413930401964) (lf 117660227125306)) (node (lf 8191210140627843104918) (lf 132505178595529) (lf 17249050865) (lf 8191210140627843104918)) (node (lf 15906250925) (lf 999920078253801626) (lf 3350935) (lf 15906250925)) (node (lf 1548349) (lf 141302345490641) (lf 3449251) (lf 1548349))) (node (node (lf 18143619768329) (lf 8560262142083443769480) (lf 132507192058031) (lf 116561655005256)) (node (lf 3557072931) (lf 1744981) (lf 3383707) (lf 3557072931)) (node (lf 1450033) (lf 105180088500219139439820828) (lf 3473749) (lf 1450033)) (node (lf 4228341815) (lf 195720318304324) (lf 109961363914776) (lf 4228341815)))) (node (node (node (lf 1417373) (lf 46734412128323) (lf 128108608430249) (lf 131952670539816)) (node (lf 2214830101) (lf 15906480325) (lf 9445818463007429755056) (lf 123159932829786)) (node (lf 819750800968704162) (lf 12617996332616565440534) (lf 3178785) (lf 819750800968704162)) (node (lf 12685058213) (lf 6510338135) (lf 3375461) (lf 12685058213))) (node (node (lf 1220629) (lf 47834058006599) (lf 7315742797) (lf 109963377180726)) (node (lf 4228112407) (lf 16040845519) (lf 2072701) (lf 4228112407)) (node (lf 129204227498147) (lf 15101272265) (lf 3522869) (lf 129204227498147)) (node (lf 1499289) (lf 1008928926708908190) (lf 3342703) (lf 1499289))) (node (node (lf 47830433718291) (lf 44535120453701) (lf 7584211047) (lf 128655343566906)) (node (lf 123705863954589) (lf 1008921229322191048) (lf 3162371) (lf 123705863954589)) (node (lf 7449468971) (lf 68725987057755) (lf 3375433) (lf 7449468971)) (node (lf 68723570860077) (lf 8302034753247350751392) (lf 3391869) (lf 68723570860077))) (node (node (lf 10268893333) (lf 58829979607107) (lf 1080995317913600174) (lf 126457259802696)) (node (lf 3557138469) (lf 1531270608053633044) (lf 3260685) (lf 3557138469)) (node (lf 131953275011240) (lf 123709890977949) (lf 3424599) (lf 131953275011240)) (node (lf 4228309023) (lf 195720318058532) (lf 123155503644696) (lf 4228309023)))) (node (node (node (lf 148439304618014) (lf 5704851525) (lf 1080992019110232232) (lf 1474612)) (node (lf 10805813403) (lf 5302214727) (lf 203416228479026) (lf 138553095848026)) (node (lf 10920688686960707141640) (lf 118761685827734) (lf 3408169) (lf 10920688686960707141640)) (node (lf 1499191) (lf 6376087639) (lf 3506533) (lf 1499191))) (node (node (lf 29139004497941) (lf 12027664488512367419458) (lf 8389533805) (lf 123157516910646)) (node (lf 10805829783) (lf 62128917192783) (lf 17249050845) (lf 10805829783)) (node (lf 3288703019) (lf 1794139) (lf 3473719) (lf 3288703019)) (node (lf 100067639099544) (lf 53332690051105) (lf 3482023) (lf 100067639099544))) (node (node (lf 10256777044239291965458) (lf 1477220814650114056) (lf 61030076833871) (lf 1736788)) (node (lf 2886000675) (lf 6107603027) (lf 3227907) (lf 2886000675)) (node (lf 12819243183) (lf 51133398294557) (lf 3490121) (lf 12819243183)) (node (lf 11658617006051033448476) (lf 9445746396616225063072) (lf 3506557) (lf 11658617006051033448476))) (node (node (lf 50031738740763) (lf 1679437) (lf 1657386792662171728) (lf 117661971955796)) (node (lf 56627600613411) (lf 121510330671253) (lf 3211535) (lf 56627600613411)) (node (lf 3959873587) (lf 123709890928845) (lf 3359067) (lf 3959873587)) (node (lf 105015844192430) (lf 1612345298024710182) (lf 138548666662936) (lf 105015844192430))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e4273c4e70bb5 0x1ade27f801e8d6b 0x7c26d85d309fd 0x41408386b98006) (w 0x1aee10f8674820b 0x131a35ec2470635 0x178c29c46bf83de 0x135c2e884f08a73)) (q (w 0xa360c003002a 0x114c1fe44d789ae 0x5426e84f288a7 0x15a2362c4ff0d87) (w 0x1aec34146c789de 0x1b1e36385728d77 0x68a364c1030341 0x13a42ce46cb80b6))) (q (q (w 0x16a2367c3ef0d9b 0x1b4e29f86d18b7e 0x16ba36ac16b004d 0x10d421345af8bc6) (w 0x10bc21446d787c6 0xad436a46d987c6 0x1b6e193831c8dab 0x137426d83e50005)) (q (w 0x137616f849e87cb 0xfca36ec3e107e1 0x178c2d146df843e 0x5ec0ea818c8dc3) (w 0x14542d985248dc7 0x91c209840c8a4b 0x1b9e26984a68dcb 0xc9418f46e98822)))) (q (q (q (w 0x157e275855e8dd7 0x1312375c2470dd5 0x1512376c30f054a 0x1bbe0e3854589de) (w 0xfea378c3e107e5 0xd5c25e46f38472 0x1bde36685328deb 0x156437cc5d90ad5)) (q (w 0x15c42ca85348ab3 0x15ba37ec1910df7 0xbdc37fc59d0b7e 0x13ae27585708e03) (w 0x132229bc4ed0a6d 0xed41904571871a 0x1c0e1c6831c8643 0x1692382c3930991))) (q (q (w 0x14e4296470789ca 0x1c2e2ec85d68e13 0x127c29685e30b81 0x148627485208e1b) (w 0x1322387c6d107fd 0x174c2884711872e 0x7c04284ff0a23 0x132415384c68e27)) (q (w 0x143e2e8850e854f 0x143238ac419094d 0x113400e450d8b2a 0x16662ec85988e2f) (w 0x14ba38cc38d0989 0xa74262452f8bb2 0x1c6e20884a6853b 0x101a38ec167004d))))) (q (q (q (q (w 0x115c1fe471f848e 0xf841fd472187c2 0x15b2392c4570e47 0x139c298472789ce) (w 0x1c5e22587168e53 0x1312395c4650989 0x13b4291472d88ae 0x148e21f84b889db)) (q (w 0x98a397c20f04a1 0x17642c743c18782 0x7540e4456b8ad6 0x7c27185068e63) (w 0xa7614d829c89c7 0xfea283c43f0975 0x16cc2a647338476 0x7e600f81f90a06))) (q (q (w 0x15ca2a6c6e10b2d 0x173c2bb47358bc6 0x13a42ce83f28aef 0x3f420444e98ade) (w 0x1cde0f684c88b3b 0x157239cc46d080d 0x584246455d8b7e 0x1144262473b892e)) (q (w 0x1cfe24c86de8e7b 0x1d219cc33907b9 0x11bc24a4075801a 0x1d0e14a822c8e83) (w 0x1d1619683370d19 0x1d1433a832b0ce1 0x103423781168e8b 0x241258747880e)))) (q (q (q (w 0x89e14a82268e93 0x102239cc24d0e71 0x8b23a5c46f0222 0x6423a6c211051e) (w 0x162c2da474f81ea 0x16d600f84690a0a 0x87c1f786ff05e5 0x1d4e35a859a8ea3)) (q (w 0x10c0c7475587de 0x1d6621a84b88eaf 0x135a3adc23b061d 0x1c041f744d789b2) (w 0x1d7610f83ee89b3 0xb743afc04305e9 0x13c627880148ec3 0x63a3b1c45d07f9))) (q (q (w 0xa1413c4765807e 0xc4a13cc42b0852 0x1b1400f442b80b6 0xb1422a847e8d8b) (w 0x136e2e984da8ecf 0x1da61f1842f07dd 0x12ea3b5c17f093d 0x40c1ff476d886a)) (q (w 0x1dc61b184b88edf 0x11fa3b9c21d07dd 0x139c2cd4775858a 0x1dde0f684c689cf) (w 0x1de61f784e70ed9 0x11543bdc3970989 0x1dfe22e83fa8efb 0x1e063ae821f0e01)))))) (q (q (q (q (q (w 0x13123c1c3e307e1 0xb7417a478588aa 0x1e2616e82f28f0f 0xc423c5c21f05e5) (w 0x15a402d84ef0ae6 0x1e3e02d83108f1b 0x15cc277858d0789 0xc3c36382f28ae7)) (q (w 0x1b1e16e823b043e 0x1e462ba85d90b85 0x170627785c1093d 0x1e4e2bd85950a81) (w 0x14f22d3c5cf0b4d 0x1c1c2e1453d8b9e 0x1e5616283c28e0f 0x6423cbc10307f9))) (q (q (w 0xcb413747998086 0x1b723cdc2470826 0x84c182479d81ea 0xd241db479f806e) (w 0x16e62f185b88f43 0x139627285d70971 0x168c27785d50971 0x175e0ea84bc89df)) (q (w 0x1e8e182821307dd 0x164a3d2c4310971 0x7bc26445938b2a 0x1ea622884928f4f) (w 0x140c2d9851b01a9 0x16a41fd451b803e 0x16a618785790b7e 0x140400f47ab8476)))) (q (q (q (w 0x1eb63c981a28a03 0x1c8a3d7c42f0f05 0x87c17d47b18476 0x150e2a8854285f7) (w 0x1af22a8c0990789 0x173c2ad4325864a 0x10fc27787248ab7 0x166e2e7859a89df)) (q (w 0x87c17986b50ad9 0x15b62e7856c8d6b 0x1e1a35ac43f0d69 0x13a4179406d80da) (w 0x1c960bd818c89d3 0x17428185b30a15 0x1e441874787803e 0x15341f747b3893e))) (q (q (w 0x84413e47b587f6 0x1bde37b818c8f6f 0x13f2367c6cf0b8d 0x1c1c1fd44fd8ba2) (w 0x1e3a383c23b093e 0x1aa23b5c76b0f22 0x1e723c8c3e107c6 0x137237bc0f50dee)) (q (w 0xc0a26ec21f0d9e 0x5e431946cf864e 0x87c274463382f6 0x1c5619687148f73) (w 0x97a3c5c2df0f15 0x87c00682f30ab2 0x170e2e1849e8ab3 0x723a8c3e10ea1))))) (q (q (q (q (w 0x12421c4c389070e 0x1eee12782ab056a 0x1ef60fb83a70991 0x16441b485510979) (w 0x840ff45518bb6 0x33436d41ff8402 0x1afc31a40c98192 0x1efe1f083fc8403)) (q (w 0x168a3e0c2e50d01 0x117426245a38b72 0x1f0e1ab84b88b73 0x1f1615d823104dd) (w 0xa3e3c037031d 0x8c418d44db89b6 0x6943c983148f93 0x1a023e5c17900b6))) (q (q (w 0x10c425d47cd86ae 0x542c584f88f9f 0xfc0ee818e89f3 0x1f4e1ce84c88fa3) (w 0xd9c00a47d583ee 0x12ec25c81dd03b6 0xda40ee84bc8faf 0x13f627e801e8fb3)) (q (w 0x52039c03900e5 0x13cc3eb843d0876 0x118400f84ff0ba6 0x173c298443b8fb2) (w 0x13fe2df85b089e7 0x1eda0f5c01b03d5 0xf843da4531851e 0x13761f184dc8b63)))) (q (q (q (w 0xa26fc4df0005 0x13dc00a400389c2 0x13d627a801489c3 0x7a00ac4fb0029) (w 0x141400f44f78a06 0x13ee2e3849e803f 0x127a281c5c5093d 0x172c24f45058b92)) (q (w 0x15ee2ca857a893f 0x15fa2c2c5950b09 0x17642a3457f8bc6 0x16062ec85808a8f) (w 0x140a2cac5d90b85 0x174428e45038b9e 0x15862e985608a3b 0x137a284c5cd0a11))) (q (q (w 0x16cc27044df8b9a 0x13de2d984f689c3 0xa00fc58b003d 0x153c00a40038a9e) (w 0x153e07986dc802b 0x6922c5c0f50dc5 0x64046430d861a 0x16fe39484ba8b67)) (q (w 0x170e0ea843f0b16 0x171618280ab0601 0x171e2fa805b0c79 0x1aba2e4c58b0c35) (w 0xfba2e5c43f086a 0x10d41f745cd87c6 0x190a2e8c7910b9f 0x18d22e9c6450f0a))))))) (q (q (q (q (q (q (w 0x7bc31a45d98f4e 0x19162ec86488bc7 0x39a3b1c3e90ec5 0x23a3dac16502d2) (w 0x10d432140c7818e 0x1f5e02d83148f6f 0x1f6e15682b304dd 0x1f76182820f063d)) (q (w 0x1a2a3efc17f0341 0x1a323f0c393072e 0x1f863f08697073e 0x155228bc51701a9) (w 0xe14f82410006 0x129a14fc17b0b29 0x12a433447e38826 0x1c923f3c3e30fcb))) (q (q (w 0x19b20e1c3470386 0x74439247e78fce 0x70c1ac835509e2 0x7c426282a509fa) (w 0x15ec2c28311016e 0x170428287b30a5a 0x3d40bd82e50fce 0x18b20e1c6070e22)) (q (w 0x104431543558952 0x13143c2845d0c5e 0x70e0e1861e86b3 0x19922c2c1b70bd9) (w 0x1f8433086630386 0x7cc0f886c48387 0x1fa615a824e8fcf 0x144a3f5c1ef0345)))) (q (q (q (w 0x11e04280470a12 0x1426021835305e9 0xbb4175807f0d71 0x144e081876280ff) (w 0x1fb60e880f10319 0x1ae2160c2c10785 0xc7235cc10101fe 0xca6194806180c2)) (q (w 0x14bc1f9879f0321 0x1fbe07a879f8b32 0xc9c335871b0ccd 0x1fc63c284c508ba) (w 0x1d9a3f9c327094d 0x1c6c339869d085e 0x16ec3bf8699064a 0xc6c118879f0b4a))) (q (q (w 0xe4c1f180f5064e 0x70c0bd87f1071a 0x1c6c3c286168d3b 0xe4c19385b90c26) (w 0x1a760e1869d0c1e 0x1a7634e87e50cd9 0xd661c983590fe5 0xd523b3c2ed09bd)) (q (w 0x1a74318862706b2 0x17920e1c6650386 0x1e542fe43558086 0xb8417184d686b3) (w 0x10c37e875e8d3b 0x1bf42c286448dfb 0x197c16f835301ea 0x1bf6331817b0382))))) (q (q (q (q (w 0x1bf43cfc3930cc5 0x126417883f28dfb 0x5ec3f642f18322 0x70c37e86068fdb) (w 0x1bf622a86be8387 0x101a0e1c1c30cc9 0x70c30f47f188d6 0x11e01480468387)) (q (w 0x19b2389c1570e25 0x70e0e187f58956 0x98a1fbc0f507ed 0x24c0e447f7801a) (w 0x1140c747f9831e 0xc423fdc17b03a6 0x10c17d47fd85ba 0x20061f186908fff))) (q (q (w 0x200e33484550cd5 0x1f8a402c4570ccd 0xa741e14807865a 0xb8410b82f29013) (w 0x87c39f82f2842f 0x202e10f82f68e7f 0x1c0a406c24d004d 0x14ec0d184c900a6)) (q (w 0x1cfc1e080748e07 0x1b34021800d043e 0x143427585330aba 0xe5c39640758a6a) (w 0xae015805e8783 0x17e17082e309b5 0x422407c45d0d45 0xf9c1f2410987ce)))) (q (q (q (w 0x13c410b84da87cb 0x2046118825a842f 0x204e31684550c5d 0x1ada40ac3e30c59) (w 0x202210bc4fd042e 0x85e10b88098736 0x176c40bc4f30b15 0x85a40dc5d71033)) (q (w 0x63c01e80ef01ee 0x7cc0bd87250ff6 0x15b4279859303e2 0xd8c2eb85db0bbe) (w 0xe94395421783aa 0xe961d286ec903b 0x1992376c6d109f5 0xbd210bc1c3042e))) (q (q (w 0x17a40fc2e3007a 0x20860c982f501d6 0x1fec0c7803d0109 0xcbc030482382f6) (w 0x2096022819280c3 0x64c17a80dd00bd 0x1adc28a8085008a 0x15b419f881f09ee)) (q (w 0x55c0e485db09e6 0x7540bd8545038e 0x13241cd839d098e 0x207e1b185d70baa) (w 0x722413c0610cc1 0x175427985451046 0x14b2411c17b0bb6 0x1bbe3f681430dde)))))) (q (q (q (q (q (w 0x12ec1b5836d09e2 0x13f428a88230bae 0xa9c0bd81d509ee 0x21401e81929047) (w 0x1094099801101e2 0x15140e481c701c2 0x176c2ea84f30a06 0xcfc411401182f6)) (q (w 0x205c2a440e18c22 0x7540ab81c701e3 0x3840c9c4c702f6 0x3c40e440e18c22) (w 0x13240bd81d5016a 0x85c40f861101c2 0x3541e440e18386 0x164428c86b7053a))) (q (q (w 0x3c622386c281ab 0x138401485150109 0x85e0bd87ed031e 0xe6c099843b0989) (w 0x13e40e586b70a4e 0x1fb410b80eb0d86 0x7cc0bd81d50e4a 0x175c1b387d903e2)) (q (w 0x19fa10bc5db0a92 0x18631c85f100c2 0x10f4212c4af0cd1 0x7cc1cd86b70d86) (w 0x1f64078443d83e2 0x175c1b381d50976 0x7cc21e80d501e3 0x75425d87d903e2)))) (q (q (q (w 0x3562ed85d706ce 0x72c042802b00e5 0x145428586c30286 0xe5c1df84f70d6e) (w 0x7bc0f9817b0736 0x3c435b402b83e2 0x1a1a039c1f103e6 0x4241f940f1895e)) (q (w 0xc9c18082130242 0x137c06f81ca8213 0x1bc1738085023e 0x198418a830f00ae) (w 0x14ac0b980f50212 0x13e427a850f0a3a 0x754223817b09e2 0x3c40f881ef03e6))) (q (q (w 0x1cac15284590792 0xcfc21d8073053a 0xd443ec81f103e6 0x75425d85d706ce) (w 0xcfc01584c50e6a 0xd9c0ea84bb0fb2 0x148428680d50bae 0x14cc29685350d9a)) (q (w 0x15242c885db042e 0x3840e18817067e 0xc3c016805c8057 0xd9c160402d862a) (w 0xae015860680af 0x1ada02ec17b0ddd 0xd9c02e86c30326 0xe740ea85d70976))))) (q (q (q (q (w 0xe4389405d8736 0x63c0e481c7098e 0x176c2ea84f30a8a 0xe740bd81d500ba) (w 0x1ca43e8406f8736 0xcbc38140738fb2 0x1bc33f870b0be2 0xcfc0bd839700ba)) (q (w 0x15143fc40d58992 0x1f642ed85d509e6 0x174078c17b03aa 0x42640c805d8992) (w 0x1824299855d04b5 0x84c1188267031e 0x1fcc180831b006e 0xd441de83270d9e))) (q (q (w 0xe340bd81d50bae 0x1c4a08fc3970c1a 0x7240e384c70052 0x17542798545031e) (w 0xe741cd811f0bb6 0x1324078817b03aa 0x70c01581090c16 0x161a015c0e1067e)) (q (w 0x1992070c36f09c2 0x8dc130402b8056 0x25c28b4109857a 0x25e40483c509fa) (w 0x17842eb83570cc5 0x70c08fc58b0a6e 0xae30386650056 0x1c0a0a1c3630f99)))) (q (q (q (w 0x111c25d419382fe 0x1b120e5c1d70387 0xf0c40481d70516 0x7c40f984bd0972) (w 0x5fc3f541d78992 0x8de223854e842f 0x1ada015c02b0c3d 0x1d3a130c1f303e2)) (q (w 0x74c3b242a5806e 0x2d438941d382f6 0x63c0e481c7007a 0xa9418140b582f6) (w 0x284019804e854b 0xdbe08a840e8583 0x11fa1dfc00d04bd 0x9f21e4c2c30866))) (q (q (w 0xd3c00c84af055e 0xc04160804f041e 0x8a2219c3270d9e 0x1f9221ec20f04ce) (w 0x198c1c984f98f0a 0xae01584cf0cd6 0x1b0a287c42f0cd1 0x19b20e9c1d30fda)) (q (w 0x1af2015c7f50056 0x154c11f4517865a 0x147616e830e8a33 0x155a283c1d50a0d) (w 0xc4219452b8e6a 0x1202219c6db0d9e 0x10920b8c1710886 0x7cc29b85e10876)))))))) (q (q (q (q (q (q (q (w 0x47c2c584c503e2 0xd4440d411f8992 0xc9c194831b0866 0xca62f186630cc2) (w 0x5ec039839300dd 0x63c02381c880df 0x176c2ea84f30a8a 0xca403780f100ba)) (q (w 0xe341c9839d072e 0x7540bd82ef023e 0xe5c41340478056 0x9844108097071a) (w 0x164c3ab85ed1012 0x176c2ef856d09e6 0x197c2f183630bae 0x7540bd81f303e2))) (q (q (w 0x1be03784c880bb 0x1a0403080f101a9 0x13241cb838d0e0a 0x3ac412406180de) (w 0x44171805f010a 0x13dc35b85270a2a 0x7242ed84f3003e 0x17542a281c702ae)) (q (w 0xd8c2eb84c702f6 0x13241ce839b00c2 0x11c02e870503aa 0x4633286070056) (w 0x96a00fc37b0605 0x4430f402b8a56 0x8441478228808f 0xfac07f83fc80bb)))) (q (q (q (w 0x15b403687fc80c3 0x76425e406d8aee 0x116c263406f86d2 0xfec24c830e80e7) (w 0x199c1928660812f 0x3ae1c082a481ab 0x3c6110844107ed 0x1da208fc4f90cd5)) (q (w 0x7c40394157843e 0xa3e36684fa80e7 0x1b0c01e80f107ca 0x5ec3f687fb0322) (w 0x1e1430a40f181ea 0x1e1422b86a8854b 0x1bec17b4329898a 0x110607a87ae884b))) (q (q (w 0x47c33644438fca 0x13e61b9830288b7 0x10f2293c20f0451 0x1526367830506fe) (w 0x3aa2a7c39f0cc5 0x1cc35b40eb82f6 0x3ac32f82df01e2 0x1ce33183a10746)) (q (w 0x1cc29986cd0885 0x1982039c66b0956 0xcac25580eb8a9e 0x11c22d866d00e6) (w 0x3c6275850480e7 0xd12039c0730c0d 0x19aa1d0c5d50afe 0x4ca039c0730b86))))) (q (q (q (q (w 0x181a06ec0dd0282 0xc4027413380e6 0xe8e16f83468283 0xb7429a84eb1015) (w 0x1cba221c0430eae 0x114a22dc31f0566 0x8cc189445387d2 0x2ec35b423385ce)) (q (w 0x19a2a9c2a30a67 0x168c24045878186 0x10fc0ac81550e42 0x514361415588ae) (w 0x12ec0aa8553013a 0x1b342ee84c70972 0x1204161825707de 0x115c1f0843f08fe))) (q (q (w 0x95e361855282b3 0x51c10e809d02aa 0xfbc25c84bb098e 0x16ec2cd870b0dba) (w 0x115c1f0843f0b7a 0xc9c18d415982b2 0x115c0ac84c48587 0x8fc1cb82c682b3)) (q (w 0x8261518209050e 0x12e414483bd058d 0x8241f786cd0bba 0x13f427185630aaa) (w 0x2ec1f0843f08fe 0xa8c0ac84c702aa 0x95a0acc457098a 0x12ec146809d028e)))) (q (q (q (w 0x1c2c36e83ef0972 0x5642de85bb0b36 0x55426283e1087e 0x13f20acc457098e) (w 0x2740a384f1053a 0x16f436e84bb08fe 0x169c14685990e16 0xfec2d884ef0b4a)) (q (w 0x131405d815502b2 0x10fc1f08457098e 0x5560ed81c28177 0x5661f3817d0a05) (w 0x3620e1c28f07dd 0x126c0c640c18182 0x8262cd84f307e2 0x8fe1f1828f0881))) (q (q (w 0x1f5a12bc5950a75 0x166c1f74287872a 0x94e10782528513 0x72146c2df0a11) (w 0x9c20f3c1e503ce 0x5c22742718832 0x3dc3c1428f8032 0xb1e191830281ef)) (q (w 0x1661ff80590d71 0x63a1cac5db0975 0x12841eb43bd8b7e 0x126421243ff87b6) (w 0x3d410f86df0322 0x3d403a8190884b 0x5bc15d87a880eb 0x49413183fd085a)))))) (q (q (q (q (q (w 0x14842ae86d107de 0x1f7c29d853f0b32 0x1f4a092c3e10206 0x152c0ef416f83e6) (w 0x150c0d241df89c2 0x68c05c84c8889f 0x45c20740b983ee 0x1d6021807489c3)) (q (w 0xb7c3b0839f0f19 0x152e20d81be89df 0x137a2a9c38f0f1d 0xd8c2eb45a38432) (w 0xb7c1ae82f48b7f 0x1786267871a8b87 0x1ff235cc35d0979 0x85436046bd80b6))) (q (q (w 0xa6614c82ca842b 0x1b760c182e30b29 0x1e22377c3510971 0xe7c26446fb86c6) (w 0x1c4e22e84c68e0b 0x3d4212849b0dbd 0x77401f8194884b 0x65603281ae807f)) (q (w 0x8ec172838f061d 0x1c6e19b84a68937 0x10922cec4510b39 0x1e12212c21f0e02) (w 0x10c2124701873e 0x1f8a390c2dd084b 0x106438d4725866e 0x3bc0be81908e53)))) (q (q (q (w 0x3cc07686c081df 0x3ce1cb83c281db 0x5f60ce81b901f5 0x1e9a14dc29b0a65) (w 0xe7c26245338726 0x28e051808c8e9f 0x23a14bc2970451 0x19a3b2c049009a)) (q (w 0x1da619286eb0196 0xf1415e80990d89 0x1dca04cc0570786 0x43420442bd888a) (w 0x20c0c285948ee7 0x1adc28a84df07ca 0x24c0ad84f70a02 0x132415080b30052))) (q (q (w 0xe8e2c083450746 0x12cc05e809f0119 0xbac3b3409f869e 0x1456193830089bf) (w 0x16060dc81bb001d 0x25e3708735012d 0x126417382e900b1 0x25c187831508ca)) (q (w 0x7202cc6e10e6a 0x142173c1e103c6 0x89e0558227000e 0x109a186c49d0619) (w 0x12c1814315885e 0x1d9e0bf86ec8097 0x17423c1c35d0971 0x1d523a9c4350ea6))))) (q (q (q (q (w 0x10d41f8478d887e 0x1ea6021878087e3 0x155a1d2c7350749 0xbca3d7c23b00b2) (w 0x15d210dc36b0436 0x2dc188436b89ca 0x1e4c3eb43118992 0x9ba272c3970d96)) (q (w 0xc3a129c27104a6 0xe5c16e836306d6 0x1e4e003804e86d7 0x1f3610f83630f19) (w 0xa1a0d2c1790349 0x113c2d6423d847a 0xc36186878e850f 0x113e36780310db5))) (q (q (w 0xef23e9c1d50975 0x1b0c14d47d983aa 0x1f8e002804e8537 0x161a071c0e30819) (w 0xfa43bf4587806a 0xe10580028eff 0x4ca105c3e30629 0x9423a41338312)) (q (w 0x10e407b431588e6 0x11ce21085d081ef 0x1ca008c1890021 0x19418e4073823a) (w 0x4760b4802680cb 0x50c341835d0d2d 0x5a601a808c8287 0x186a23ac5c90c05)))) (q (q (q (w 0x16c22e4c61d02fe 0x8ec3bf45d18476 0x173e1f185ce8fcb 0xd140ad82a10b69) (w 0x16d62bf84c9098a 0x10223f5c45d0b61 0x87c2d847ed822a 0x1fe6195831a8feb)) (q (w 0x202e1f183630ea9 0x1ad240bc0bb0c5d 0x5fc0d448198932 0x5fc3d641a983de) (w 0x4b400747ad83de 0xaec246412d84a6 0x11743164253885a 0x208605280d8903f))) (q (q (w 0x10220b4c0c302d1 0xe0c00e4823882a 0xac189482586fe 0x209e01880668057) (w 0xd8c3ac4829863a 0x1c5626987149057 0xf641ee829305b1 0x18fc08186a08527)) (q (w 0xfc61f183f0905b 0xde61be83790039 0x1eaa1bec14903bd 0x122c1ec47ab873e) (w 0x10243f4840c87b3 0xf7c06083d48917 0x1fa6155824e8183 0x98a20bc4170815))))))) (q (q (q (q (q (q (w 0x5d2131c25f0532 0x53e24a848d029e 0x13a14cc24b0015 0x105a417c3050b8a) (w 0x61c2e04417848e 0xce616a8338830f 0x1e2417982df0d15 0x15d429d830c9063)) (q (w 0xa4414a83de861b 0x96c2af85049067 0xf5a12dc23b05ba 0x1e1435848359042) (w 0x1df435348378d66 0x20e635986950d62 0x20ee355823b0cf5 0x1a5435383c10d59))) (q (q (w 0x1a4c1cb86a48783 0x1a841cb868e907b 0x1a9a420c0bb107f 0x1faa421c695072e) (w 0x1aac35786931076 0xca6194883b8b96 0xca41e0c3c10d65 0x18b407a8614908b)) (q (w 0xfce3c883f308e6 0x7b4423c571069d 0x9ac133831a9093 0x193c16e864c9097) (w 0x20b64168610909b 0x8a21fec3e907f9 0x5ec398484f8012 0x10ce21982c28e63)))) (q (q (q (w 0x232428c0470cb5 0x2ec32c48538142 0x214442ac0470caa 0x1cde1c6873690a3) (w 0x131c41e8457107d 0x10bc35948578992 0x14c242cc5cb0d62 0x334062834f095e)) (q (w 0x99c107822a90b7 0x6400d81e884cf 0x9a4148822e90bb 0x8bc00385b290bf) (w 0x211e42385b38456 0x124a430c0470c91 0x57c42f88638946 0x7b4423486582d6))) (q (q (w 0x2152423c0210e9a 0x219e41c88558366 0xc6c43384a307a9 0x172e2e584ba90cf) (w 0x9ac20e857110cd 0x12ac42f81ed108e 0x99c0b3816b081e 0x210441e457183fe)) (q (w 0x21942b8483d9072 0x211e01988528ae3 0xc52424c74d1091 0x9c15c84190826) (w 0x2124062834d0b66 0x15c442f82670e9a 0xd360818452818b 0x312229c41509c1))))) (q (q (q (q (w 0xa4416b40c58966 0x117435642d784d2 0x83c12744e18d62 0x211c25283028ae3) (w 0x842988849869e 0x216a062c0c5004a 0x1cdc06248538046 0x195a062c8530406)) (q (w 0x107a39bc04707c6 0x211c1814853836a 0x207e40f862a90b7 0x196242dc85b069d) (w 0x195c32786530efa 0x211620a88448efb 0xefa062c4b30189 0x1cc31843bf8476))) (q (q (w 0xd3a039c65b0c32 0xefc2fd416982d2 0x19e430a86a90d22 0xc9c018831e877f) (w 0x12bc06248658d9e 0x219e173819c818b 0x1d52434c8590ea9 0x1d5633688590f22)) (q (w 0x1d52435c4350cd1 0x8bc1a884190826 0x1d5610980c5052a 0x1d52436c17f0385) (w 0x7b442b47558956 0xc6c11484190826 0xdcc14a843d05fa 0x214a0f6c0c50eaa)))) (q (q (q (w 0x88c20781ff10c6 0x59c0af82d703da 0x1d541b9802502d6 0x57e0628295087a) (w 0x11c32b87530cb5 0x7b60ff81b302cf 0x107a16bc41b0822 0x11dc0d581b5081e)) (q (w 0xb5c10181ff0046 0xdec1b983510426 0x31414a843d0eaa 0x104c0f6415f82be) (w 0xd44109815f083a 0x3143aa837b06e6 0x187a062c0c50692 0x12bc062415f83aa))) (q (q (w 0x193c02d85ea818b 0x6740d8805083db 0x761bb801c8363 0x8a2101c3b3004d) (w 0x80c16142d78832 0x31625980c48407 0xbf6355845d0d5d 0xbf422b84550d51)) (q (w 0xdde3ac866885fb 0x19b222bc3730e85 0x2f442d46af86ee 0x5b23a9c34f07ae) (w 0x14013811b0276 0xd3c04f82b9017a 0x46e116874d0036 0x4ee32187b70b99)))))) (q (q (q (q (q (w 0x1afa0b6c5cf0cad 0x1ab4358864708ba 0x7bc0b642b98cb6 0x7bc323413b8276) (w 0x132e265816d8cb6 0x17222e7c1ef0c71 0x1dec33245c98c66 0xc400546338cc2)) (q (w 0x1df23aac31f0e9b 0xbf4262477d808e 0x215e3e9862890a7 0x19b4431c0bb0cd5) (w 0xea418d486f8cce 0x19642eb862e90e3 0x21d61b186a090e7 0x7bc32b87850cb1))) (q (q (w 0x19fa43bc4c90ba6 0x17da43cc68d06c6 0x5fc3d9487b80b6 0x2016402866a8f67) (w 0xeb41a780bd07b5 0x32c061834e817b 0xd601a800a90fb 0x21fe32b81330c59)) (q (w 0x672440c38d0c89 0x10c42404883806e 0x120615982508863 0x2216334845d0ccd) (w 0x1a4435186fb0d0d 0x201426246fb8d62 0x221e0af8648900b 0x6ec0284889897a)))) (q (q (q (w 0x21d4356488b833a 0x21e643c869490eb 0x19b2446c8750d09 0xc72447c66506c6) (w 0x6dc060416982d2 0xab442d48918946 0xc7a156c2d90046 0xed41d9882704a2)) (q (w 0x8c15488349127 0x187a154c5310696 0x20d6324834b8266 0x1e5e30087970c35) (w 0xd3a44ac3a90ea5 0xf5a449c2c11126 0x21da08dc7430236 0x12bc18a811b071a))) (q (q (w 0x8b40d9801b02ee 0x9ac133885f018a 0x8ac209841d0832 0x197c44788688237) (w 0x6cc25787910572 0x104c20c811b0426 0x106441a411b8456 0x46e08d822b083a)) (q (w 0xbf415487190ea5 0x115c0258269095e 0x20d408d833109f2 0x2ec41d4177883a) (w 0x8ae257866d0cce 0x1741148291112a 0xcc422b821302ee 0x1e406041778236))))) (q (q (q (q (w 0x134c00c829107be 0x13e422b817705ae 0x19120bbc11b0662 0x1d4c1c6822d9122) (w 0x17411480190522 0x115c19881770826 0xe3442541778236 0x12bc17e86330c8a)) (q (w 0x5dc42881770366 0x6e420f4267883a 0x6f4449822a84d3 0x9ae20f8303036a) (w 0x8ae13583270455 0xf0441d88410651 0xa54134822a84d7 0x84c133805d0452))) (q (q (w 0x117441f422b8236 0x99e31986690c8a 0xaa625782698366 0x94418f81b300cd) (w 0xaa40b483b50766 0x12940dd83030092 0xb5c14a801900ba 0x8ac20d88610832)) (q (w 0x198208dc1770236 0x21dc115c665072e 0xae625782a98366 0x97216bc4af10ed) (w 0x6cc16b425d801a 0x129415c8169071a 0x8a400c82950822 0x1054430841300ba)))) (q (q (q (w 0x46e25581770236 0xefa0bbc3630d0d 0x1aa42fd86150f5e 0x12cc08d42b98cf2) (w 0xca609a80e685af 0x1d6a1dfc1750925 0x1af42f643c185ba 0x19a43c2866a8927)) (q (w 0x188c07a860a8d7b 0x1d0e44284c48e33 0xf5a39ec73d081d 0xf8c3bc43d987b2) (w 0xe3420887428ea7 0x29403c80d88eb7 0x12bc3ad40798606 0x1a1c39085fa8eb7))) (q (q (w 0x19e430a86910c5a 0x17341fb86148e43 0xfdc2e6862c87ef 0x24229885287ef) (w 0x10541354779841e 0x5de0bb86a28f5f 0x20ee1d583ad004d 0x80a41fc2b708ed)) (q (w 0x6cc4304203876a 0x20fc20f884188a6 0x84c1118203108a 0x20ec1c6820f0012) (w 0xecc1da80268407 0x15b42e686fa8767 0x73c25d85db0b36 0x6400d80fb0362))))))))) (q (q (q (q (q (q (q (q (w 0x20e442c822f0efa 0x104c42a41b18426 0x2400387790362 0x105442941b19072) (w 0x80c1d981b10df7 0x80e1c6883b107e 0x128c198807907bd 0x88c11282d90042)) (q (w 0x1cf203cc203004a 0xece20f8877022a 0xecc0de81b500cd 0x1e41dc8327063e) (w 0xe3410780070446 0x1e61018021004a 0x80e00c84a50459 0x8ba116c7910511))) (q (q (w 0x21ba101c85f0406 0x1e41c682030826 0x217444588608407 0x6c00c80fb0513) (w 0x214a1d9c22f0df6 0x1e410183b30826 0xb5c2578009000e 0x1e6259875b071a)) (q (w 0x12a101c33107b1 0x6bc133404b866a 0x2124010887d0232 0x27c10782c30406) (w 0x84400484b3000e 0x2f208cc4110836 0x6c07d828909a6 0x16cc117885f010e)))) (q (q (q (w 0x1c20c841b0232 0x84400484b3069e 0xcc415683d6810f 0x8423b8840817b) (w 0x46620f88490046 0x211c051801702f9 0x1ebc08c408d811a 0x88c1618225017a)) (q (w 0x1c04f820f0426 0x21c10880090966 0x27c42f83fe8147 0x1df40d98452813f) (w 0x20f442940bd883e 0x11dc19080bd082a 0x16cc011802110fa 0x23401081b0817b))) (q (q (w 0x212c18a8851107a 0x27c05e841d0826 0xd3c25980870146 0x83c25784ab00f2) (w 0xb5c00380090422 0x21e1a48079818a 0x2360b28163081d 0x1acc32c881b0c5d)) (q (w 0x1064117409f8c2e 0x2f6209822e8147 0x12bc259826902cd 0x84c20d843d0586) (w 0xdec043829506a2 0x9aa062c07906e6 0x12bc259811b0446 0x84c062843d0586))))) (q (q (q (q (w 0xdcc1bd8087052a 0x40c31c40c580f2 0x40c1fe41198c16 0x183434786910c76) (w 0xa54051886e8237 0x28e25580c500f2 0x12cc25782a90ef9 0x2f421e83730586)) (q (w 0x21c0518411082a 0x16a203cc079052a 0x14a40b9408788ba 0x119c27e40a389fa) (w 0x761ba801c817b 0x195a062c5e30c91 0xfc20b3c65508ba 0x11141f7417381ea))) (q (q (w 0x119c3df41b18442 0x158c16441018202 0x84603787e68407 0x6c4110c4e70ee1) (w 0x111c11041b1888a 0x2f42634221846e 0xe74037821109e2 0x5e438140bd8736)) (q (w 0x3dc27381548447 0x72e0e5821081ef 0x84615e84990435 0x72a112c23b0fad) (w 0x8be2cc870b057a 0xf1401680d30fcd 0x15d42c7850b00ae 0x5bc233822f09ee)))) (q (q (q (w 0x1cac26284c90f4e 0xde409e823b07c2 0xe5c33a402d86a2 0xbc42ca40578ce2) (w 0x69a069c5990a5e 0x5ec2e0413d8a86 0x144c06985a4845f 0x34e0bc83e101ea)) (q (w 0x61e34e818709ad 0x99e34980bb0d29 0x9a600a858906e1 0x2d2135c2010c91) (w 0x1b8c30f40b5854e 0xaa60af84ba8513 0x5dc32f882b0cc9 0x5fc0e442ad86ee))) (q (q (w 0x5de0bb86b0857b 0x41617483990209 0x19aa164c52310e5 0x21216bc4b9087e) (w 0x1e642f640858a4a 0x1dba174c65f0c3e 0x9a2178c17f0dda 0x1174343409b8136)) (q (w 0xc5622e867884d3 0x190a190c45d0d21 0xb7411d861505e2 0x9a418a816708ba) (w 0xb743b3851282cf 0x19e4337864b0c6e 0x59c26342f18c12 0x26c17b43718f22)))))) (q (q (q (q (q (w 0xdd62e7864c8137 0x16942cc813b043e 0x59c178816d0e66 0x19a09dc79106e2) (w 0x158c1654167800e 0x5b63fb81870502 0x87c08d854d08e5 0x1a54348867f0642)) (q (w 0x87c1f9411b8ce2 0x46e09d811a830f 0x19a410f84350fd5 0x8c432f866d0cba) (w 0x106c20c811b0ff2 0x165c37087e48237 0x19a4330821f08e6 0x1e2209dc65d0cbe))) (q (q (w 0x10e42d286f90136 0x87c2d883fb086e 0x19f416e823b09c2 0x197c09d86950d62) (w 0xfea04dc3bb0f22 0x4ee2cb86e1110a 0x1e4409d81870cb9 0x6cc118865f0cda)) (q (w 0xcfc08d809b0ff2 0x26e333841b0832 0xf54180848900f1 0x26e04d83730662) (w 0x1a0c33f82690ef5 0x176c43c84b88237 0x10d422e822d0ba2 0x5dc1cb86c68277)))) (q (q (q (w 0x87c09d86910d46 0xc5402b84c48277 0x46e08d813b00af 0x1844329816d0bed) (w 0x10a43b8832f01be 0x177418d87630dae 0x8d437085af0abe 0x167c36682310472)) (q (w 0x117423987f50b2e 0x49206fc21f086a 0x19a2092c00d03de 0x11ec08d865d01be) (w 0x106432f87910836 0x46e04d866d01bf 0x1ab421a821f1015 0x1a8435486850cee))) (q (q (w 0x46e04d84190236 0x84c38586ef0a29 0x11743bf85b10b4a 0xb0c1188669086a) (w 0x5b622e86328277 0x5de04d811b0276 0x8742ea81cb0e21 0x18542fd82b900b2)) (q (w 0x12c34883970476 0xe5c395802d008e 0x5dc32b86910d46 0x26c08d813b00ae) (w 0x11a016c4190836 0x150c10b86470366 0x14c118877f0b5a 0x18c2025c6db0586))))) (q (q (q (q (w 0x98410e81b303a6 0x34266825f0212 0x25c2ff852d0aae 0x1a54265823b036e) (w 0x1a9c270804b1086 0x196c358867d0c32 0x26c20d8419005a 0x19a2016c6670236)) (q (w 0xddc2ed85a70efe 0x19a2025c2c30462 0xd44025805782da 0x134c25080df0602) (w 0x19b4016848700f2 0x2f40eb402d8cce 0x16610f81248097 0x87c2f681250c69))) (q (q (w 0x16c09e857c80f3 0x12bc01640978856 0x26e10f886c805b 0xb6336802d10c5) (w 0x2f60a5814d0339 0xc0206fc103012d 0x199a084c3730662 0x3c4179402d805a)) (q (w 0x4ee02386548237 0x212016c4ab0059 0xa2423380dd0ff6 0x131c0e381c90c3e) (w 0x1514171871302de 0x176c2ea84f30a06 0x178c2e4888902be 0x1ffc2f640858cda)))) (q (q (q (w 0x176c2b680dd8cba 0x6d41f08084827b 0xcfc324865f008e 0x52e1f88668810b) (w 0xce01980a100a1 0x96c1f7845104a5 0x13ec366821f0f62 0x197a050c2dd07c2)) (q (w 0x12bc02b414d86c6 0x164c037804a80af 0x1f7c29d85410e16 0xf8411081030362) (w 0x178c1b186350c0e 0x6cc0dc865f0c92 0x197c1b180848097 0x199c332866d0096))) (q (q (w 0x1be40c87cc8097 0x18d2042c6d70d0d 0x110c32e416d82fe 0x5ec0af86610bda) (w 0xb7437680a082bf 0x5fc1f085ef0be6 0x8ec06f41778bd2 0x1b2c050863681bf)) (q (w 0xf842ca853b0b4a 0x1e4301418785ba 0x17240bf81b90c6e 0x1e60bb85e3030e) (w 0x198426983370676 0x5de025865f005a 0x125c24a844908f1 0x3640118021025a))))))) (q (q (q (q (q (q (w 0xf741ea80a7003a 0xb403c84d305aa 0x83c22b401d89a6 0xf5403d827104de) (w 0x1e626982d50672 0x169403c80a10cb9 0x740dd85c90b2a 0x197c269802d05ba)) (q (w 0x12c0bb866107c2 0x187a00ec6490cce 0x6cc0db865f02be 0x129c00e804b066e) (w 0x1e602584d3005a 0x17ac212871b0c95 0x1e4426861d0c0a 0x740d981b5036e))) (q (q (w 0x12c32f84d3005a 0x1e619584a6803b 0x12c269802d003a 0x76336866710c6) (w 0x17e42eb87270ec1 0x4c413c404b911a 0xb8435b856100be 0x1924263822f03e2)) (q (w 0xe741f4845d0c3e 0x164c40487430cd2 0x17742ea85df09fe 0x199c33283631112) (w 0x1e442ca405f8cbe 0x76255801c80f7 0x2032050c2ff044d 0xc8c4384115822a)))) (q (q (q (w 0x57e0bd87d8825b 0xe8a0bbc4630875 0xd9417a418785be 0x1dac31a4045808a) (w 0x21d40eb86ac8363 0x176c27580450956 0xa7c28185050b1e 0x1a3c32a82dd02f6)) (q (w 0xe3402b86a10d0a 0x6f40254045803a 0x19540c486ad0276 0x12ac1f0868f0d0a) (w 0xb5439d4045808a 0x197440284d30832 0xf041548027085a 0x14142e0857b0baa))) (q (q (w 0xb740bd81890cda 0xeb41c6865f0cc2 0x12ac00e80450756 0x199a022c6670c92) (w 0x1762022c04507c2 0x7430f81b3071a 0x6cc30f4045808a 0x11602286488097)) (q (w 0xbcc0c181810b45 0x11202bc56d0a06 0x85c32440458966 0xa4416d413b8c6a) (w 0x5d20c0c26f04da 0x5d624b848d02c2 0x12bc255805f0cd9 0x17e0d984b3067e))))) (q (q (q (q (w 0x17c25988810039 0x18ac40b863080bf 0x71e43186668307 0x1a3a0e4c1790ead) (w 0x107c25341cb84ce 0xaa0e9c33b037a 0x34c31a41d7843e 0x199c303861f0cd2)) (q (w 0x1984249863481a7 0x8861f48428843b 0x1141d484b30039 0xabc203401d80be) (w 0x47420340458562 0x5ac23b405f881a 0x1c7436a840882d7 0xf8c26c422780be))) (q (q (w 0x640f5422d843e 0x185c212867a83d7 0x594204422f8bfa 0xf3c253416382c6) (w 0x5742044165879a 0xadc203415d82c2 0x1d2c01341618566 0x87610e865e8473)) (q (w 0x1dca129c4d1094d 0xa1c3b7425b88e2 0x98611d810300b6 0x99e199841d094d) (w 0x1c2c2bb830d0fad 0x1e5431042698bb6 0x9c642b865284db 0x184213cc76d0cad)))) (q (q (q (w 0xa0635186290882 0x197212dc41504b5 0xa1e334815782ae 0x19a436583e304ad) (w 0x18d42f6817f0cc2 0x82e22a820a8513 0x1a7a14fc2e50aa5 0x1a2a157c14306a6)) (q (w 0xbd2158c2df05ba 0x902157c2b1055e 0x1ff418787870002 0x6271855505ba) (w 0x1a22120c04504f9 0x50c34f86a706a6 0xadc09584168287 0x18c00f83b70fb6))) (q (q (w 0x1da437583250062 0x1b6c240831e803f 0xc144178031000e 0x106c26787f280c7) (w 0x1c1c3822884fb 0xace41380670606 0x8c065872f0585 0xb2e19382b30573)) (q (w 0xb2c16ac45b0db5 0x10540dc81b500c6 0xc9c13387f3037a 0xb2e19382d484cf) (w 0x6c21e84bf0a29 0xb6e1a8851485ab 0x1d0a171c50f0ee9 0xbc618d838d0952)))))) (q (q (q (q (q (w 0xb0a16ac32705aa 0x156c3a1838d1022 0x199417182c50b7a 0x12a433582fd0cba) (w 0xb541c485150426 0x9f420e841509a2 0x14f409d42c584ce 0x12b417e826a85ab)) (q (w 0xb8e0da827d0952 0xaca15cc2b9104d 0xace18f831b0196 0x13c227838d023d) (w 0xacc10782290032 0x6e413e85150d9e 0x6d426882e3003e 0xb140de8267064e))) (q (q (w 0x192200fc267097e 0x172430f818f03aa 0x99e2588668823f 0xd5c13ec4b30cc5) (w 0x13240fa8098858b 0x7c33683c501a2 0x137c33142e38cba 0xfb427a85030966)) (q (w 0x163c38584b9088a 0x51c16282e30b22 0x3bc0c8818f0fa2 0x17b431a866502f2) (w 0xdc322861f0cda 0x26425e4147803e 0x5e405c82c505c7 0x55431a865d0cca)))) (q (q (q (w 0x18d4111863503ea 0x14bc32283270c3e 0x14d42c9852d0a72 0x19b40a384f30bb6) (w 0x641144147803e 0xc4417804f041e 0x51c1c682c30db6 0x32c18d4031864e)) (q (w 0x1c10787dd00ce 0xc0c18282950452 0x176a018c3270062 0x1c2408f404f85aa) (w 0xe4c31e40678276 0xdc033411f8c7e 0x13c44483510d9e 0x19141c686db00a6))) (q (q (w 0xa1404a837c809f 0xd1c1a284b9097a 0x160c3d3835705ca 0x57c32440678bb6) (w 0xec4195831c812b 0x1e626980788277 0x1d020a3c1e30399 0x178c3ef41e382ba)) (q (w 0x193c426842a8447 0x14f42bb82230bd6 0x193c4268096850b 0xd7432f40978bd6) (w 0xac43e042958cda 0x53e236814e858b 0x2161ae83410109 0x19fc338821f1061))))) (q (q (q (q (w 0x1314331839f010a 0x176c2ee856d09fe 0x7a4259866d0976 0xa3c44581cf02a6) (w 0x195a042c42d000a 0x13320a9c64b045a 0x197c15881530bc6 0x6741ed8037071a)) (q (w 0x112c0f3838501ae 0x21425684ab0e2e 0x6cc03c842d0906 0x134c2538331066e) (w 0x130a042c4510822 0x2ae0cc80510156 0x79c06bc2d302e9 0x2ae055819d03ca))) (q (q (w 0x67443381e101ad 0x1a6c116867281af 0x87c33e41e18d02 0x1a7c21a869a83d3) (w 0x1443bb8146845b 0x2ac25a80d70066 0xcc40dd81b9000a 0x35e20884d3094e)) (q (w 0xcc02880a5019d 0x1f7c0f681a68067 0x2963db864680a3 0xeb41a783d3019d) (w 0xaf413c865a828f 0x14429d870b0a8e 0x51c03e80c50c6a 0x6740e7885d0482)))) (q (q (q (w 0xeb425981ff0066 0x39404280ab01ae 0x1144236811d01fa 0x140348407081a) (w 0x6e40d980790376 0x1fc426984a70662 0x87c3a940338822 0x190c31b8647014a)) (q (w 0xac433f40698c72 0xb74144407d858a 0xcc3a340858cc2 0xce20881b90366) (w 0x93c3f48025029d 0x129c19b874701af 0x134c0d981b900f2 0x35c01980e30822))) (q (q (w 0x129c19b81b900f2 0x75a019c41109a6 0x192c327884d03da 0x31432f8635010a) (w 0x38e1f1866881af 0x4761ae87b90cb9 0x1a2c33985c703ad 0x47603e865f023a)) (q (w 0x1a540f4805b0055 0x19f42ff86470d12 0x12cc03e80e3023a 0xaec1e884c301ae) (w 0x544247849708d6 0x65c0cd80fb017a 0x129c198833701d2 0x1d1c11881bb00f2)))))))) (q (q (q (q (q (q (q (w 0x134c0d981b90012 0x97a015c0330822 0x7a4006842b0a56 0x186432386890d2a) (w 0xfd205ec67d0bfe 0xd74307822d01da 0x1b7410d883106da 0x35e10f85990df2)) (q (w 0x10ac28e839f0be9 0x197406b85750cc2 0x35e03e80bd0cbe 0x87c26c81cf1105) (w 0x18e431b80a500d2 0x1f4015820701ae 0xcc00487470462 0x6e425383370662))) (q (q (w 0x10440dd80790366 0x25a034c0e309a6 0x8c420480fd010a 0x9aa04bc0c50e8e) (w 0x1e432f809708a2 0x2403484b30376 0xcc40d981b90066 0x18d420884d3094e)) (q (w 0x1e0c2e340698366 0x15042bd86610626 0x197c14280510bb6 0x18d403e80c5017a) (w 0x123c21684af0962 0x102407e811702ba 0xcdc0dd806908d6 0x1d1c11884a70662)))) (q (q (q (w 0x6cc0dc80330012 0x1a6208807909a6 0x18dc2f4821f04b9 0x15742a180510c06) (w 0x147204bc5790afa 0x200404d40a5873e 0x78a04dc63b0ce2 0x3f408b80970576)) (q (w 0x29426684510812 0x25e3a38231073e 0x26a05ec3e301e1 0xdc0f08153012e) (w 0x10b422684c102fa 0x31403e80ab0cbe 0x1a425684ab0952 0xcc00380090056))) (q (q (w 0x6e425383370662 0x134c0dd80790366 0x1c44330402b8822 0xac3324033818a) (w 0x19a04bc03300d3 0x198c10e809b8aee 0x1a433686350cc2 0xac3f0818900d6)) (q (w 0x1ae04b84b3095a 0x1ae03581bb0bd9 0x25e34186bb05e5 0x2ae034814d0cd9) (w 0xbcc02082e101d9 0x87c17d873f0422 0x3f402a86e50cba 0x181c0bf82230346))))) (q (q (q (q (w 0x166c06285ed0c6a 0x192432f853d0ada 0x176c35740558cda 0x12cc05584af00aa) (w 0x197202ac06b0376 0x2ae11882470ab2 0x118402b87d50a01 0x20ac26284630bb6)) (q (w 0x2ac3f8866907c6 0x197c331839305be 0x6ec2f686350c0e 0x19b401581430822) (w 0x156035806900aa 0x2ac08d87f101c5 0x197416f817f043e 0x181c32f86630c92))) (q (q (w 0x10440dd85ed0c6a 0x178419684ad0956 0x98a055c06b00aa 0x10e42af80150ace) (w 0x5fc1f184dd0a0a 0xd6c1af86bb001a 0x1d1432986a305be 0x12a42fb8697065a)) (q (w 0x6ec25585e1095a 0x11ec03580550612 0xac341863f0c22 0x197c1a98662802b) (w 0x5600a80550956 0x134183884f02f9 0x130c22687170896 0xa44183406b899e)))) (q (q (q (w 0x66426081e702ea 0x133c199806b03ca 0x1912035c4110bc2 0x198c1cb80d78966) (w 0x19941ab83270cc2 0xd4400a806b0cda 0xed40b440e98056 0x1ce411c86630966)) (q (w 0x134005876900ba 0x1d2436785150092 0x1a41ab81bb0822 0x3a61a8801501d2) (w 0x14629e80510c69 0x1144076c4b304d5 0x3a4259803281e3 0x1a41ab866300d2))) (q (q (w 0xd4400a806b0cda 0x1e3a00ac1b30372 0x19b42f686350136 0x19843f0803385ca) (w 0x1912035c6650cc6 0xac332809b8f3e 0xc9c38140e98366 0x5b406286610c6a)) (q (w 0x3ee062870b0e22 0x45e00a84af06ed 0x199408b80fb0c91 0x12dc02a802b01d2) (w 0x1aa074c1b90366 0x3a425987470532 0x6e40d984b70376 0x1ae20881890056)))))) (q (q (q (q (q (w 0x19842cd83270f45 0x38c3ac85db0066 0x12dc1c9866910d6 0x12425880338cc6) (w 0x1d940e640e38312 0x101c1278023040a 0x122c07284c508a2 0xc72004c0090fc2)) (q (w 0x1312063c587018e 0x39420484510f3e 0x8e406480c7039a 0x66400483270e72) (w 0x1d2c2588033009a 0xac0c480e300d6 0x15407484b30376 0x540d981b9096e))) (q (q (w 0x2601586650822 0xb3c06587a110c9 0xc9412386eb0ed2 0x16040dd802b0f36) (w 0x6cc25b80550012 0x1f143eb40338372 0x164c2f6866101e6 0x1ae2ed85df0aee)) (q (w 0xe2a063c2670c89 0x1d640634017802e 0x6ec00a841100d6 0x15400483330b02) (w 0xcc03481b9096e 0xce0d986350366 0xfe41c6839701a9 0x15400480690066)))) (q (q (q (w 0x2625b81b90366 0xe52019c33109f1 0x117c21340558412 0x29c06c406984ea) (w 0x193a035c3d507ba 0x6cc05540a78e22 0x61c2624015802a 0xc64065805e8157)) (q (w 0x3661cf872c80bf 0x38e404851b0789 0x1cac23282a30801 0x3a621f87c281cb) (w 0x3ee3ca856b0f15 0xc9408bc7db0301 0x47619382470826 0xba20a1c21f0bdd))) (q (q (w 0x197c07a82dd0e1a 0xcac12941478312 0xe7c38080c6829b 0x21e1cf8086818f) (w 0x53e20884150265 0x546262815b0991 0x1cbc0a9c007105d 0xc2c10b415b84a2)) (q (w 0x18ea0aec5390f4e 0x19120b4c64f02fe 0x5742e0416d8fc2 0x57630d861d0b92) (w 0x5d6237846d004d 0xc0a0bec33b0dd1 0xf5a026c04d0706 0x9c1d8831d017e))))) (q (q (q (q (w 0xc7c02f831a8303 0x4d417381cc80bf 0xebc02f41358036 0x10220c3c24b0636) (w 0x1f0a088c1110f6a 0x8520cbc3570742 0xbcc10d80410076 0x170a0ccc2df0b86)) (q (w 0x19da0cec7830e4e 0xbe207dc6ab01f6 0x15b428186df0316 0x2ec33b418b8b36) (w 0x1f7a05dc67b0cfa 0x12e20d1c17f04ae 0xcc437341a78742 0xc04298834e839f))) (q (q (w 0x786364860e83af 0x1e3a08bc1170635 0x17c20f1c05b0f5a 0x20cc21e41438286) (w 0x145c15b805e83cb 0x79e1968413048e 0xe4c08f81e10d31 0x13ac2a180970c8a)) (q (w 0x1e440628505093e 0x193421285ea812f 0xa24324411f82f6 0x187c212865e83c3) (w 0x5ec30041e98bda 0x5ec0a341ed8c0a 0x187c30386610c92 0x6d40b641478e6e)))) (q (q (q (w 0x1ca4253832d02db 0x12a425684ab028e 0x133c39484a7065a 0x78606281e0828f) (w 0x1f40a382058366 0x12a425684ab065a 0x1c1a0a3c4cf094e 0x17bc2fc817f08ba)) (q (w 0x81e2f585f30bf6 0x1f425484ad0409 0x1f40f442058956 0x197430382050956) (w 0x6d40f04205828e 0x1f425484ad040a 0x2f414641e18956 0x1994334865f0cc6))) (q (q (w 0x14cc30e40bd8b92 0x2f605e86270c52 0x81631382df0c45 0x197c104c2df0cc5) (w 0x2f631a80bd0423 0xb7c1f183530235 0x17d42fd85f70286 0x6d42e480bd0be2)) (q (w 0x13a407a861e817b 0x181c32e8353043e 0x17dc21286288237 0x46e08d86110cea) (w 0x189c2fa811f00e9 0x46c34b86730c1e 0x197a08dc7370cbe 0x1d4340411f85be))))))) (q (q (q (q (q (q (w 0x1a5c339860f0bea 0x46c24e8205023e 0x12a425684ab017a 0x129c0f0832b028e) (w 0x16434c4075899e 0x17d432886810c7a 0x25a02cc6730c1e 0x68c0bf882d06a6)) (q (w 0x192416f8791018a 0x197c00a80590c6a 0xcac03a81b30372 0x12b4255814703c2) (w 0x16626784a70952 0xcec0dd81bd10c1 0x133c25384ad00b2 0xcc4256886080b3))) (q (q (w 0x1d626784a700b2 0x192417281e30bd9 0x6cc33186610c6a 0x1f8419a84ad00ea) (w 0x129c02c83270662 0xcc40b684ab099e 0x12b42538059064e 0x207a02cc4cf0956)) (q (w 0x96437840758952 0x40c3b780f50246 0x16641f086070c6a 0x14fc36885210a76) (w 0x16420d84190cba 0x25c03a8796812f 0x104420d853f0da2 0x192203ac3e100b2)))) (q (q (q (w 0x40c1118097895a 0x106c03a86070c6a 0x164208866700b2 0x18f4130869880eb) (w 0xb94339860f0bea 0xc1205ec49d0932 0xc7c15980cb104e 0x1dbc30340cb8636)) (q (w 0x185208dc53f0da2 0x46c364811f8e26 0x199c062849d0932 0x51e38986428287) (w 0x32c11881430c82 0x198425480c5064e 0x106c25684ab017a 0x2f602c84190822))) (q (q (w 0x2f40a1c1bb00e9 0x19841728662817b 0x112c1df416d8956 0x9415a82ab0036) (w 0x18c178815b087a 0x10640db81b302b7 0x133c02c841b0822 0x197c05e816d064e)) (q (w 0x7a205ec4ab0412 0x2f41778075036e 0x170425681ec82db 0x179402182f70ad2) (w 0x87c1f0816d0c02 0x2f420d8075036e 0x10942fc416d80b2 0x106c0b6862b0c26))))) (q (q (q (q (w 0x6dc05e80590822 0x5b60dd807580ea 0x199c32481250bd9 0x104420d86070c6a) (w 0x133c10f84ad00b2 0x197403a81b302da 0x68a03ac0590832 0x193408c83e106ea)) (q (w 0x2f402c841b0c72 0x192208cc4ad00ea 0x46c08f81030fbe 0xc9c06580c50462) (w 0x1e4425684190836 0x16420881190952 0x8ec1cf87b28197 0x466307860d0c0a))) (q (q (w 0x1ec2bd842b02d1 0x1e443b785a50b56 0x193c0f781a280f7 0x1e44103807b0476) (w 0x32c3c881190206 0x2f425584190836 0x12b402c84110952 0x51c02c84190cba)) (q (w 0x199c25684a9018a 0x1ee0a180590822 0x32e02c84190cb9 0x12a43c880870cd1) (w 0x2f406586610476 0x104433380590822 0x21e255866300b2 0x106c32f832702b5)))) (q (q (q (w 0x1d402c84190822 0x133c03d8087036e 0x18aa02cc07b0366 0x17e434c86a10a12) (w 0x197c3af85ec80eb 0x21e2a584a680f7 0x192205ec24b080d 0x200c1354085810a)) (q (w 0x197a065c4b3036a 0x12cc0da80c5010a 0x14f40d08634810b 0x1e433682ad0bb6) (w 0x32c20a84ab01fa 0x2140da80c50b92 0x466259801d0372 0x187c32f836301b9))) (q (q (w 0xab42ed856d0cca 0x105425580790cda 0x740dc80850196 0x105c1da817480f3) (w 0x21408c80790a2e 0x1c7a03cc0cb003a 0x434411408583ce 0x1e60de8078821b)) (q (w 0xb0402e883b069d 0xce019810906e6 0x175440a815d0c49 0xd4401b8889012a) (w 0x10b414b885b060a 0x11412487bb0966 0x54a022c02702c2 0x114011824f0ae2)))))) (q (q (q (q (w 0x135420484070252 0x6e40de80330cda 0x105425381b50956 0xdcc219402380f2) (w 0x6e40de80310752 0x4340114033836a 0x1352011c0790066 0x4ac13782cd059e)) (q (w 0x33a019c2450816 0x36c259834903fe 0xc0418285c50e9a 0x176a022c00b0116) (w 0x29a028c0c500a2 0x31402882710552 0x994248842d0966 0x12ac33684d5008a))) (q (q (w 0xeb40eb4045894e 0x2c045804506e6 0x3f408581290486 0x9c0428409080e) (w 0x6f4011810d0066 0x12ac0dc8415094e 0x3b2011c079036a 0x8e0118451036a)) (q (w 0xce19383310c65 0xe5c13487bd02ed 0x19a42f686650cc2 0xcc433680330c6a) (w 0x43c30f84ab064e 0x8c03c81bd01fa 0xce07884088047 0xca022c1750815)))) (q (q (q (w 0x6e420a8023036a 0xe3411882c28047 0x14626a87f28067 0xce2dc80330efd) (w 0x32c02ec41b0dcd 0x1a82045c0790662 0x7c02840a7901e 0x216209808480a3)) (q (w 0x28a065c0cd044d 0x48405c810101ca 0x40c28f853b0b4a 0x5e41f087ee8173) (w 0x17dc1c985f4819b 0x18d406f865c819f 0x199c33085ed0c0e 0x17dc067835881b7))) (q (q (w 0xa5433140cf8bde 0x16002808e81bf 0x2a003c007011d 0x12400540898112) (w 0x560dc80148017 0x88a024c3e900d1 0xbbc1574069833e 0x19e1cb8066811f)) (q (w 0xc6a05ac7fb0169 0x39616c82ab075e 0x14f435f859d0351 0xc6439e40f18bb6) (w 0xf3c3fc410b871a 0x1e6c2098247022e 0xcb40dc800f100e 0x21b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,465523227511552005697920345700783280603160),(1,3763473600595984924690),(2,981874339568910491),(3,981891931754954907),(4,132506654777469),(5,959373385405841557),(8,123156577083445),(10,132506655031477),(11,9298167940976811278509),(14,15436832980),(15,139102651064489),(17,128658364391593),(21,132506655137973),(22,1049465171914481850),(24,554662125221868444866330304664),(25,1612406878393688167),(26,106663500800151),(31,11363757328497979400217),(34,8892375605648435757214),(35,123157383282747),(36,13355929156956256428111),(37,1499188),(38,1013428677709832349),(39,7933059320682533781629),(40,8855482113653867192489),(42,563009331076177956),(43,127254089670637592743919671),(44,2072817),(46,132506252411049),(47,8560329700476840427718),(48,1612349146650714147),(49,569517707998593444809085976728),(50,999917878961954975),(51,126941823182453688204976180),(52,170428262178854),(53,77379554490087314971410584),(54,127242910916704578211946521),(55,4612194978517769429065),(57,9298239979326845288572),(58,6896588785367528708635392838639698),(60,128657559027881),(61,12544740816812556042293),(62,119861130461267),(63,27506124907062259125338139),(66,15503909065),(67,9445818452008957804696),(68,873801142920011931),(69,128657961738409),(70,127006881996971),(71,841875397305817555964311281684),(74,837738257415839764),(75,2072634),(76,58488567355925535639224927048329166878),(77,119859251167329),(79,76171181910645516603883612),(80,995405482033348757),(81,4132421980222996709406),(82,1540281106178940998),(83,1053968771675185248),(85,126033985097092148060766229),(90,52178446091567276756332044664837726261),(92,1029999966408662602987379957796),(93,1135039062929375304),(94,1071984270166909123),(96,77379554481080115716653208),(98,12483739711),(99,100063142174807),(100,118211795738783),(101,1044962122109927615),(102,126038486647588283159584809),(103,871582331471207830981475794968),(105,8634112154478004469845),(106,999916228754325590),(107,14698332254),(108,62129319927895),(109,569517102982141686099623952446),(110,12544686773617027620917),(111,138553096568925),(112,29017651170518961221894172),(113,871539107576435610600364802072),(114,72543851184606650820034760),(116,1711436585461620827),(117,14631485535),(118,14698332270),(119,169328347734036),(120,14057463946277781168150),(121,1585320401323090000),(123,68726657818669),(125,4868347817744526730097136465829973),(128,196819493969961),(130,2089328378258941740597820128682023),(132,123709756711108),(133,1040454123898847383),(134,8855477605105497710744),(136,1044962118888358051),(138,8523364145387386757278),(142,72544072581564332622028936),(150,1013430327111753926),(153,131952670105653),(154,7010605020657361379482),(157,123709487833238),(158,14057319787661210853429),(160,810733705035440277),(165,195728774242340),(166,139103792013527),(167,128108607266869),(168,770095),(170,208915598319661),(171,1603391426090852437),(172,231452701007907),(175,563009331009069076),(177,127558852403371),(178,127558450143441),(179,878301993499820183),(181,1080995317913600191),(183,6510043167),(184,13577366650333440614441),(185,1603350194001715241),(186,132507192058014),(190,132506655137945),(192,68010194893611054252277934),(193,1135039062929211444),(195,8560329705424709935299),(197,1042375135155454510495603130421),(201,15348663965047520190519),(202,968378385771577503),(203,37782916796577929981739082),(204,6896328778060040830614779828912153),(206,563009333156814868),(210,1396146124611698710),(211,37782916783066031587999818),(216,55009740777690273753292825),(225,486442641329258546),(227,16108011645),(228,11363577188362450542617),(229,1135039062929490006),(231,132506722246869),(233,9445813956108797673625),(239,2804179850670448672796),(241,3468379744108913549337),(242,77379849651503292602687648),(245,138552223965364),(252,2877975834164675854366),(256,12214714427),(257,14315177848892333588552),(261,199019188805706),(264,14631469139),(270,12618536833298038194270),(272,13355938164705535516714),(274,103366958029716177233043481),(277,15034138719),(279,594271671346753880898440675381),(281,1540278906216013846),(283,1603350193733214249),(286,103366958043226976517808153),(287,4169446090902021226537),(297,139103792013528),(301,129208119845033),(305,831994842449487004186045874184),(309,12483739758),(310,871570240589225271613673144372),(318,1531994),(320,107603032030833776471711840),(323,1603410123627044949),(326,12544222869319833788441),(329,633897843965326329546490314912),(333,28714976930695593230434332),(334,663631),(335,12618009845614806229017),(338,1053934679365500968),(339,647230),(340,1711466822836781115),(348,4665486587439456390443754144850069),(352,98966449619093),(353,122060220833990),(355,1013430876867567764),(356,14020606462196490149980),(357,8486470664937690144918),(363,208923316428892),(365,118211795779677),(369,63145469517478319091793045436412297246),(392,1540282755446358047),(402,1040453574143418569),(404,842268249215500451),(421,131953476304955),(422,13208377722364716572713),(426,6198790602642570936341),(437,4612172460519297032262),(439,1071983718196240559),(443,208922913775708),(466,227054990278735),(478,4612172440176049930260),(484,13577312605488443662409),(498,26374594578),(504,195721459228708),(507,13135135721761327120452),(533,12617964804669589348377),(536,13577366650333441122352),(542,128106796474565),(544,1603343596931948585),(570,93094003535909577021677622),(589,12618036870511374032969),(619,213859441066002),(621,216058464321554),(625,224855362748446),(626,29319661174409645416398873),(630,3547433),(631,27808651550417786673471513),(632,213310356422684),(633,3449141),(636,1013430327178862740),(638,213860246470686),(640,217708537167902),(641,231453774987314),(643,1711436585461309493),(646,3514649),(648,3219739),(650,120960709206212),(652,14462634706242028232770),(653,2877899259225504448536),(657,208915598811228),(659,112163609436357),(663,3416373),(667,3547445),(668,3383607),(670,3449143),(674,3383611),(676,70428231000281050032693396),(679,14630510679),(680,1891580569482674205),(686,3481929),(688,3219787),(694,3449173),(697,1544788004811014176),(699,3449175),(703,3383643),(704,1482889),(706,1499160),(709,1387177408666705961),(713,3514721),(714,229254751731762),(716,3416421),(717,3449189),(718,127558851878951),(727,3383659),(730,8376912496917237589239450678476830),(735,14020088499304699224117),(736,227055728476210),(738,118761551593629),(740,102266796671027),(741,1711499815500619836),(742,195720318378052),(745,1080992565643952182),(747,1711436584052023349),(748,12214583355),(802,12483739742),(846,213860716535842),(858,4612194975768520573001),(859,215509513912350),(860,1711436583985127484),(862,16108044382),(863,7382458423),(864,2804202360970796040210),(865,216059135492124),(866,2878034374362090684444),(867,3800452668132514504777),(868,11437445230550093021225),(870,3481957),(871,120960709206164),(873,2941239),(875,1630371791967707210),(876,1630365194897940522),(877,122060220833942),(880,3383655),(881,1387177408666705956),(884,132506655138008),(885,1040449725718405270),(889,13208364209366475857993),(890,1711436584387829820),(891,3984960623671788322857),(892,3416405),(894,62129588101175),(895,2924885),(897,15348663965047520157746),(898,6107619390),(901,3416445),(903,1914086473058533414),(904,6510272574),(905,7181492286),(906,132506252402889),(908,954862088324022309),(911,1071984270166909129),(912,579420623739227657459282935914),(913,196819964190790),(914,140752992346313),(916,140753663434953),(917,6912983119),(918,7584145502),(920,11585118262331840045082),(922,3383639),(924,1085495069049020623),(929,15705358430),(934,106663500767381),(935,7382720599),(936,3984960641266122113097),(938,7969961822627082551445),(942,1603340847549161545),(952,1711436585126076501),(957,7382769751),(959,196819762864198),(960,3984938119419493163028),(961,1711436585126027349),(962,7584178270),(964,1531274456680013892),(965,1531274456948449353),(966,563012082405703748),(968,15705358435),(969,878300893853974677),(970,12987016787982040137801),(973,1040449725382860936),(974,1603340847884443689),(978,1711436585461702748),(980,32644613074284487991795737),(981,33249260510084283572568137),(984,1612349146651091017),(993,1711436585126076507),(995,1387190602873348146),(996,122060287959111),(997,28412966809694825110355993),(999,1711436585461702716),(1001,1711436585125765173),(1008,123159933796447),(1009,810737553594581141),(1014,1071984270166646959),(1016,1085496718383702214),(1017,140753059373269),(1019,12101424440460393652249),(1020,123709958054086),(1021,1387155418434150429),(1024,128657222557782),(1025,16108044399),(1026,16108011614),(1027,140752992264393),(1030,1040449724778659998),(1033,1080992565509873716),(1034,128654940856372),(1038,6912925775),(1039,1053968768722395188),(1040,88521290481813),(1041,130857387237542),(1042,123709890928812),(1043,819742003801809045),(1044,67103352950425747769720981),(1048,12544767872495180750916),(1050,131953879056552),(1051,1135039063197188190),(1068,138554573144173),(1072,123157786034344),(1077,15704498285),(1079,16913400038),(1085,8264825944947636494359),(1087,8855491099960051826794),(1091,102266662002749),(1092,1711470125062791260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1821854,get4 s1821854 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1821854 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x126a027c1b9009d 0x43e1ab838f0ae6 0x134060829101c9 0x39a072c3310a2a) (w 0x209425a80f9026e 0xcc437440e78212 0x45e19d825281f3 0x1bca08cc4d10e49)) (q (w 0x30c003411b88ca 0x30c0024007806a 0xe9c1884005800e 0xd61bf86ce800f) (w 0x14fa061c4b30c91 0x33405c411f8e1e 0xc2066c17901ea 0x30a018c1b9037a))) (q (q (w 0xec403240c3808e 0x12e410982da80cb 0x4862cc870b07de 0xce09085a50065) (w 0x4840ef85bb02e1 0x10fc23d8813102a 0x1732090c61d0962 0x87c21a88310dfe)) (q (w 0x4a61ae8198824b 0xc72095c16704a1 0x11d205fc3dd017e 0x176c38584f30e06) (w 0x4dc21f82a8826f 0x19242e480c500e6 0x12c442c40738cd6 0xf240fa829a826f)))) (q (q (q (w 0x16ec38186bd08fe 0x3dc0a1c1dd0b32 0x200c334805507e2 0x5e430384b101ea) (w 0x18d432e861f026e 0x6dc33581bd00e6 0x534336832b029a 0x11040a1805480e7)) (q (w 0x19a407a817901ee 0x12c4303861f1006 0x19b431a865d087e 0x20d40db832b0cd6) (w 0x4de20a886e81ef 0x192207bc07301ee 0x50e256861f029e 0x1cc07b84d103a6))) (q (q (w 0x3de257880280e7 0xb5a039c1bb00e5 0x192431a866d01e2 0x2c41480c9026a) (w 0x8a40298005060a 0xf2c1bf88250db6 0x134039835106e6 0xcac0c381b309a2)) (q (w 0xa440888180800b 0xb1c114819b0016 0x61c12680050a2a 0x1344437832b0946) (w 0xb1c0d98826800b 0x1fe418f83b10796 0x161958073000a 0x209c0b382290609))))) (q (q (q (q (w 0xcac3fc831f0762 0x66c19480e6809b 0x92c20183050016 0xe0420f804d087a) (w 0x6cc0dc837f104a 0xcac00287f301ca 0x57c30f400580e6 0x18c20a81be8017)) (q (w 0xcac3f9800500e6 0x6440bc85d280a7 0x484317406381ea 0x12e42e5809d00c6) (w 0x168436685370bba 0xa9430b406387ee 0x32403188368193 0x18e0e084b110b2))) (q (q (w 0x10f400c82910181 0x1fcc03980530142 0xcac2a440538656 0x27c21f800a8143) (w 0x27e1a883810cda 0x192404f81e50a29 0x9c18c81af03f6 0x208412684030526)) (q (w 0x14c0da8065083e 0x1403980a1006e 0x1d52029c32b0fe6 0x107a032c7930fc6) (w 0x1fcc0da81ad0216 0x14c3fc832b063e 0x1344138034813f 0x1fe418f83b1013e)))) (q (q (q (w 0xd6039832b00a6 0x19b442c800b0c91 0x234238816b039a 0xb0401b841f06de) (w 0x17c437400b826e 0x2a401388270016 0xc7c03283af0762 0xd4268832b0ff2)) (q (w 0x2e0398005058e 0x4540d784a30195 0x84c0314053875e 0x20d416380370a2a) (w 0xe3409d84d100a6 0xb2c01a827f0db6 0x8a400c87e30e9a 0x83c1638073000a))) (q (q (w 0x1af2029c5150016 0xe34406805304b6 0x1d3436d82cb0276 0x83c11480190fc6) (w 0x1cc28a82c70016 0x149c182400b800a 0xe0c36d82c30282 0xd400583cb06fe)) (q (w 0x16039832b000a 0x9aa005c6d30d91 0x12cc0d9801981ee 0xd43748664806b) (w 0x14e33080d7072e 0x1ba4031c4b10d79 0x12b433680670cca 0x14c331839f0c8a)))))) (q (q (q (q (q (w 0x14e31a86610312 0x102a032c1b30c69 0x91c13781ad090a 0x87c2e640678dd6) (w 0x27e256887e811b 0x11f403685db0ee1 0x2861cb80f3078a 0x19c434a86b50cfd)) (q (w 0x30626987288153 0xb2a064c4b10c91 0xa41f2407780ee 0x9ea014c78d05f2) (w 0x158401482830432 0x54422c80b30d6e 0x176c2b684c50992 0xa61a3843f0972))) (q (q (w 0x872065c0eb0989 0x15dc06bc6610a9e 0x43401a80ca81cb 0x1912073c86f0376) (w 0x39402940f18962 0x6ec08681b3066e 0x39c40184af10de 0x1f84031864480a7)) (q (w 0x3960d9803500a6 0x1354072880710dd 0x6142e0405380a6 0xe441e140e587ce) (w 0x12bc43540e7857e 0xc0a079c70b0fa6 0xd5438c40f78f8e 0x63c37181890b16)))) (q (q (q (w 0x17b2085c1d502f6 0x162c0218607037a 0x7540bd865f031e 0x3cc331410d8a5e) (w 0x199438581d50dea 0xdc27c866281e7 0x1fcc330818f05ca 0xde26983310836)) (q (w 0x165401b858b0c0d 0x14bc0ea817b07c2 0x3cc08680f90cce 0x1c2c283866a806f) (w 0x106c0e74037806e 0x89411e810481e7 0x1cd40d2842b0466 0x16e11d805b0a72))) (q (q (w 0x32a045c4af0115 0x37c29140ed81da 0x15fc3c2802881bf 0x10fc0d384b90baa) (w 0x38a014c35d05be 0x189a071c1510aa2 0x38a082c62505ca 0x7dc2ba858f053e)) (q (w 0xb9438285950a06 0x199c30f817907c2 0x27407040e386ae 0x5d43f68026813b) (w 0x6c00b40e18e72 0x2e005834c802f 0xe2a086c2b90595 0x44619385150b8a))))) (q (q (q (q (w 0x43628a810d0d9d 0x2e208ac4b110d5 0x63437b852f088e 0x30a090c0f502f2) (w 0x51404e41358312 0x10c41e487a50f9e 0x13c204ec5bd0bb6 0x136c28c41378ff6)) (q (w 0x1e6c20981648277 0x1208ec11d064a 0x13f41014141810a 0x12bc03c4145853a) (w 0xbd410c80aa828f 0x2ae2ba86f90f12 0x12cc0a380531069 0x53e26a8806829b))) (q (q (w 0x199c303817f0015 0x314334866b0c6a 0x16425684a90c92 0x46419b8253083a) (w 0x17041a1820a8017 0x12409d41538b5e 0x1b842d7872300c2 0x165c17282eb05da)) (q (w 0x9542178441047e 0x199c22a84ab0cc6 0x5ec04b40498232 0x27c0d9861f0092) (w 0x2c0d98253083a 0x19ac02c84a9066e 0x25a024c66d00b2 0x6cc02486010266)))) (q (q (q (w 0x94c20e80590016 0x50a005c66d066e 0x13440e981170376 0xb7c3d4404980b2) (w 0xb9410981c2812f 0xe0419886610602 0xf8c04b865f000a 0x5ec2548669085e)) (q (w 0x19ac32e86490c3e 0x198c02485ed00b2 0xb941cf81b0812f 0x17b400286610366) (w 0x19a41f180590092 0x4bc360409f8952 0x1b6413b82730262 0xec02085af0416))) (q (q (w 0x197c0ab87810b2e 0x10bc1f1809f0422 0x1242f6866b0cba 0x19a402c88030cc6) (w 0x12ac32480970952 0x1fe41c684cc8077 0x19b4005803a8083 0x19b2005c66d095a)) (q (w 0xe4c35e403b895a 0x198c04bc6650093 0x2c02c84a90956 0x564001409f8cda) (w 0x6742ed8003807a 0x21ac1bb81970c3e 0x2ac05282310fe2 0x191416e84b30cc6))))))) (q (q (q (q (q (q (w 0xbbc1b180150cc2 0xc0ce403d87f2 0x176c0cb861f06d6 0x198c03e80e9087e) (w 0x14c25986610cd6 0xbbc115803d0c8a 0xfe412a8665096e 0x19aa001c0850826)) (q (w 0x7433183930052 0x12c41bb403d85de 0x3d42ca80b8814b 0x76c31a860702f2) (w 0xd8c05240ab87c2 0x5141e340a58cca 0xbc04180130122 0xf8435b85030a22))) (q (q (w 0xd1c33382a10166 0x13142648151068a 0x17542ef857f0b26 0xd8c32480a50bb6) (w 0x198c1c982df04aa 0xf423d82ef003a 0xe4c2ec86650006 0xbbc001801d0cc6)) (q (w 0x5416b40038cca 0x12f400e84b3110e 0x54404c401385de 0x12e425e80af0292) (w 0x163c2ed8347078a 0x15a437c856d0afe 0xb7c1c9865d0f16 0x2d430f402f86c6)))) (q (q (q (w 0x743358015110e 0x15142ed84f30c92 0x9ac1b180130baa 0x198c25980c50992) (w 0x19941778003005e 0x1974332836300de 0xa3413640038006 0x198c33580cf0726)) (q (w 0xbe0da80028027 0xd8c1bb84b10591 0x1cb403a403d8cca 0x19ac16f8393036e) (w 0x1994177801d0cc6 0xf42ed856d0006 0x188402185ee80df 0x53c061801280eb))) (q (q (w 0x15b42c9806f036e 0xbc01e85db0bbe 0xc3328363096e 0x3ea009c0030366) (w 0xd8c25b80bb0d8e 0xf60d98002805f 0x2bc03681510a35 0xf1407386610126)) (q (w 0x15fc2c9808f068e 0x176c2ea85df0ada 0x198c03e866b0a46 0x129c0db833d029a) (w 0x4c11584b709aa 0xbbc33283630006 0x1e54050800080db 0xe942bb8593000e))))) (q (q (q (q (w 0x5442ed85d50bbe 0x19ac29180a9098a 0x12cc03e83f9033e 0xd8c01e81b5106a) (w 0x8ac1778003096e 0x1b433284130026 0x1be2df80c880db 0xa3400380d90001)) (q (w 0x15b42bb83a50cd6 0x54403785db0baa 0x72c01786bd04aa 0x198c0cf84b70306) (w 0x1b4177801d00fa 0x1994009822b007a 0xa840fc40018006 0x5441a283470166))) (q (q (w 0x1e2bf84c9098a 0xb7c00181b700f5 0x19941b182ef0ad2 0x67c1b180070096) (w 0x19941c982df0006 0x17540d988888027 0xe001866506c6 0x8342da83eb09b5)) (q (w 0x71435b85c10846 0xd141a382a10102 0x1324262815102de 0x4c0e080030afe) (w 0x19941b182df0726 0x11a001c00108f6 0x12cc00a8649028e 0xbbc0018663003a)))) (q (q (q (w 0x2140e340018002 0xa2001c0010e2a 0x18a009c661073e 0x12cc3318661073e) (w 0xe00080030182 0xef200ac1330c91 0x19ac0bd8043087e 0x192400a81bd0bda)) (q (w 0xbbc0298003110e 0xbbc029861f096e 0xe00080c1096e 0xd7433084ef0c69) (w 0x21a014c61f0bda 0xc143402f89a6 0x19ac29185db0b36 0x12cc03c8834807b))) (q (q (w 0xbc01e835d0cc6 0xbe00082ef0656 0xa43318079037d 0x34a017c2ef005e) (w 0x4017817d037a 0x1cc40180ec807b 0xbc0018001007a 0xf62578662805f)) (q (w 0xa6043832b0052 0x12e22880fd1045 0x198c06f835d0279 0x14e00184b705de) (w 0x17a421f80430129 0x1afc025813280c7 0xdc29d80630342 0x12cc32485c9018a)))))) (q (q (q (q (q (w 0xbbc3358053003a 0x12c0de80148097 0x4c33140158c3e 0x12c03980150966) (w 0x187c00180010cd6 0x176c10f818a8027 0xd7405584bd0cba 0x199c33183e105be)) (q (w 0xbbc0be81bd003a 0x4c23d861f0006 0x4c26980290002 0x6dc009c001005e) (w 0xa62eb80c8802b 0x8ba017c1b50025 0x1ad4317404b8d6a 0xc025835d05be))) (q (q (w 0xd7416f802f002a 0x10fc0ce404b8cc6 0x198c025867b00ea 0x20d2025c003002a) (w 0xbe017804b0966 0x1882025c2ef0215 0x166c279804b011a 0x21ac39082a90bb6)) (q (w 0x1ba4324832b095e 0xc177801d0966 0x4c00081b5002a 0x764064404b805e) (w 0x111c13185650d86 0xddc3c186b90516 0x15b42ae85db0fee 0x87c00682f30ade)))) (q (q (q (w 0xeec31085e70c02 0x6d423d80150006 0xb7c01780130002 0x4e025866306ba) (w 0x198c1ae802906ed 0xd7400a8003027a 0x4e009804b0cc6 0x19743a881250d51)) (q (w 0x31406d401590d6 0x35a00ac0150962 0x87c41885690e6a 0x198c1ae81bb0cba) (w 0xa600182ef003a 0xbe00080130056 0x1d0a025c0130366 0x4ac18e405381e2))) (q (q (w 0x6cc029838d0ff2 0x6ec001804b0656 0x9400980010056 0xebc03540218042) (w 0xec405f4025804e 0x6e40018015004a 0x198c1ae82df0376 0x134c0d982ef003a)) (q (w 0x8400980010056 0x111423386c4802b 0x199c13581d9054e 0x5242588649018a) (w 0x176c3c186b906ee 0xbbc00e866306ba 0x9600980010056 0xb7c31a83e100ad))))) (q (q (q (q (w 0xbbc00e866306ba 0x11a400980010056 0x11ec28084e30b6e 0x12e4358421004a) (w 0xac02584670ccd 0xa9c13580130002 0x12e43584b1018a 0x190407282370251)) (q (w 0x64c16f85e90c06 0xc32480c50cba 0x17542b681bb0372 0x166c02587830e16) (w 0x9c056802f004a 0x6cc00a802105a2 0x4c015801d0cc6 0x1972017c00105de))) (q (q (w 0xbc25887910eba 0x2b4012859b0096 0x6cc00a82d1004e 0xc00980010056) (w 0xcac01440158042 0x6cc00080130056 0x19aa000c013002a 0x4001865d0d6a)) (q (w 0x198a001c35d05be 0x40098003006a 0x21ba001c65f0003 0xc19884b700ba) (w 0x4840ed80cc8027 0x4c30381c708f6 0x199c00183310c6a 0x9cc09f84f08027)))) (q (q (q (w 0xe436b822109ae 0x12c433180710cd2 0x192409680b70162 0x1984118823503f2) (w 0x404093858b007e 0x1ec408d806107f6 0x16bc28684ed0a6e 0x165c2cf85a10dc2)) (q (w 0x3d41f0819f0f3a 0x19743038585001a 0x28a00ac1b50182 0x147c2d281270236) (w 0x192401b81f103e6 0x11ec43584470962 0x161400680f507c2 0x6d4060865d0c0e))) (q (q (w 0x19a425888868043 0x8400a845d00aa 0x6d430380f50312 0x3fc03f8730802b) (w 0x46c08085450b82 0x147c2d2852d0246 0x192401b817b0b16 0xf8425784b10cc6)) (q (w 0x1f24330402181ea 0x13343d8877f071a 0x52c22e85970dc2 0x3400a80210cd2) (w 0x1614303865d01ea 0xc19881b50182 0x12dc43780130cce 0x7dc0aa82e2801b)))))))) (q (q (q (q (q (q (w 0x119c27285d50b1a 0x19843bd823b00b6 0x6f42f680310456 0x199432e80010cbe) (w 0x6d4333863502f2 0x1cac3624013801a 0x41c0fb80f703b6 0x16c3e584e50a5a)) (q (w 0x43411586610476 0x4c1a8836706d2 0x6d42f6863502f2 0x199c0068665037a) (w 0x4e32e80010cbe 0x56009800d0269 0x1994010c3930e85 0x5433184b1001a))) (q (q (w 0x4c00680110c92 0xdc0a881f88023 0x1c4440e857501a2 0x62424d810f01c6) (w 0x17b432e86670cca 0xc9c330822b066a 0x34000865f0022 0x6d4322401384fa)) (q (w 0x8ac0098649008e 0x340c48011064e 0x8a008c0010cbe 0x58c09c40138962) (w 0x9340224015839a 0x12b4001866c804b 0xa607c81408007 0xa433088030e9d)))) (q (q (q (w 0x6cc0c1402b81f2 0x12c4015800d096e 0x4143d5402f8006 0x207c31080330c4a) (w 0x6cc060862b0c5a 0x1e44006886b005e 0x12c400186630056 0x198c25880968057)) (q (w 0x7ac00a402f8056 0x14540888017002b 0x6c00a40178006 0x44c04480170452) (w 0x1fcc03380e10812 0x6dc0da800f064e 0x3e20880bd0006 0x7ec0d58025004d))) (q (q (w 0x17a00ac41103fa 0x5d42368195080a 0x10441938015001e 0x1f0c332400f8006) (w 0x19841728006802b 0x8ac332800786ae 0xbc0cf81c1001e 0x6cc25b80150baa)) (q (w 0x12c4331802b022a 0x131400380a6801f 0x21ac0cf80150baa 0x1a82003c6630456) (w 0x1e4443586a30066 0x70425880070042 0xac00786630006 0x165a003c4b30076))))) (q (q (q (q (w 0x1e141f1800f82a6 0x140c1f185fa802f 0x19842bb82e5053e 0x1a3200dc1790cc6) (w 0x69400dc01b10f6 0x542ed861f0a7a 0x18d4336866310d6 0xc5a010c4b1000e)) (q (w 0xb9420682310036 0x15dc11584150cc2 0x5401080fd0bb6 0x19b4258866310d6) (w 0x1c31a81bd095a 0x189414f85e68037 0x176c2bb801b0c52 0x12c4331886b002a))) (q (q (w 0x1c31a84ad0cda 0x562588023037a 0x3e440180130195 0x4e00a84b10006) (w 0x5600180070061 0x5400dc0f90009 0x6e400980850006 0x2425880488027)) (q (w 0x199413e84ad0cda 0x1984001801b002b 0xfe41c6839f01aa 0x5407c86bd0006) (w 0x5613e84b10006 0x1834349800f0881 0x13143a788010d22 0x1892007c66302f2)))) (q (q (q (w 0xa4331800f0e9e 0x5400980070c6a 0x12c400180f91006 0x5e400b400f8966) (w 0x1a8c35286290502 0x4c00386350092 0x9f4258800f002a 0x19b41ab8664800f)) (q (w 0x3e007800700b2 0x19a430381730c3d 0x12e42ed859b0026 0x1c02c866d001e) (w 0x1e13e84b1002a 0x1c258886b0075 0x3e01d81c7000f 0x19a2009c0070ccd))) (q (q (w 0x1c3c880130066 0x3c02c866d10d6 0x1d0a001c0030962 0x12c42598663073e) (w 0xe00380030cc2 0xc0c28a80770219 0x47c3644007864e 0x5fc30383e10206)) (q (w 0x8c433380030c92 0xdfc44481bb009a 0x1c0c003870b06a2 0xcac0cf817f03de) (w 0x3e400186490016 0x60a003c0f30e2a 0x3e00584b7001a 0x21ba009c0031069)))))) (q (q (q (q (q (w 0x160400584b7023a 0x31c01e40158026 0x5433086fd0cd2 0x19240d986350cd6) (w 0x272009c0130006 0x19a440185cd0b36 0x198c0848213095e 0x10fc32e80010776)) (q (w 0x78c03240158016 0x17b400a839f05ca 0x19ac330834b0376 0x4c0018649000a) (w 0x22c38286628027 0x4c00181b5018a 0x1c7c2288040802b 0x3143308005048e))) (q (q (w 0xc00781b5082a 0x1600980150372 0x2c07c800d0c3d 0xb4075400d800a) (w 0x18d400385d9071a 0x134c253800d0366 0x1924198800501f2 0x2c000865f0006)) (q (w 0x1e0018860800b 0x19b2005c0050cc9 0x26c00540098012 0xc00c400d8006) (w 0x260d98009001a 0x2600484b7013d 0x360d984af0019 0x7433183931009)))) (q (q (q (w 0x1c4c334400f8016 0x3400181b3018a 0x1c004c0090cce 0x8ac2ec4007800a) (w 0x3600280030c92 0xc02c866d009e 0x19b4000865f036a 0x24002804700b2)) (q (w 0x1a000c0030c92 0x40074013836a 0x14200ac085001f 0x540008005083a) (w 0x140018649008e 0x105402840158012 0x19b400f8046802f 0xc32483f90022))) (q (q (w 0x54004861f000a 0x199c00b80068023 0x1600080050022 0x14e4100859d00d1) (w 0x4c31a80030c92 0x1a740e881368023 0xbdc0e480ef06c2 0x442b4852d01ba)) (q (w 0x19742f6821f0086 0x10540de865f0c3e 0x4c31a800b0c92 0x1400a80090006) (w 0xe4c07d4003800e 0x74342866306a6 0x54000800b0006 0xfe40074001800a))))) (q (w 0x32000c0050002 0x10026 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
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
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1821854 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1583 u96 96) u127 127),(R (R Z2619 u52 52) u59 59),Z4032⟩,⟨Z599,(R u6 Z1909 6),(R (R Z2881 u52 52) u64 64),Z4114⟩,⟨Z905,(R (R Z2164 u105 105) u122 122),Z3385,Z905⟩,⟨(R u57 Z1231 57),Z2367,Z3735,(R u57 Z1231 57)⟩⟩,⟨⟨(R u71 Z311 71),(R u50 Z1710 50),Z2700,Z4051⟩,⟨(R u70 Z664 70),(R u7 Z1974 7),(R u124 Z3095 124),Z4141⟩,⟨(R (R Z973 u28 28) u52 52),(R (R Z2222 u105 105) u123 123),Z3512,(R (R Z973 u28 28) u52 52)⟩,⟨(R (R Z1344 u28 28) u59 59),(R u63 Z2396 63),Z3783,(R (R Z1344 u28 28) u59 59)⟩⟩,⟨⟨Z434,(R Z1769 u3 3),(R u50 Z2765 50),Z4071⟩,⟨(R u71 Z721 71),Z2022,(R u125 Z3193 125),(R u71 Z721 71)⟩,⟨(R u6 Z1063 6),Z2278,Z3578,(R u6 Z1063 6)⟩,⟨Z1428,Z2450,Z3833,Z1428⟩⟩,⟨⟨Z510,(R (R Z1824 u44 44) u52 52),(R u63 Z2820 63),(R (R Z4092 u32 32) u96 96)⟩,⟨(R u1 Z811 1),(R u57 Z2072 57),Z3327,(R u1 Z811 1)⟩,⟨(R u71 Z1146 71),Z2340,Z3663,(R u71 Z1146 71)⟩,⟨Z1512,(R u57 (R u50 Z2490 50) 57),Z3879,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u1 Z1644 1),(R (R Z2642 u113 113) u123 123),Z4036⟩,⟨Z618,(R u6 Z1920 6),Z2897,Z4121⟩,⟨(R Z924 u3 3),Z2170,Z3415,(R Z924 u3 3)⟩,⟨Z1269,Z2374,Z3749,Z1269⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1742 u66 66) u114 114),(R Z2722 u61 61),Z4055⟩,⟨(R u70 Z676 70),(R u71 Z1988 71),(R u125 (R u121 Z3136 121) 125),Z4153⟩,⟨(R u92 Z982 92),Z2253,Z3545,(R u92 Z982 92)⟩,⟨(R Z1348 u59 59),Z2409,Z3789,(R Z1348 u59 59)⟩⟩,⟨⟨Z457,Z1784,Z2783,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u71 Z729 71),(R Z2034 u8 8),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z729 71)⟩,⟨(R u6 Z1077 6),(R u125 Z2305 125),Z3593,(R u6 Z1077 6)⟩,⟨(R Z1451 u61 61),(R (R Z2460 u44 44) u64 64),Z3840,(R Z1451 u61 61)⟩⟩,⟨⟨(R Z524 u67 67),Z1837,Z2829,(R (R Z4097 u32 32) u96 96)⟩,⟨Z845,(R u57 Z2080 57),Z3335,Z845⟩,⟨(R u71 Z1155 71),Z2345,Z3707,(R u71 Z1155 71)⟩,⟨(R Z1531 u96 96),(R u57 Z2499 57),Z4017,(R Z1531 u96 96)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u65 Z1673 65),(R u124 Z2678 124),Z4040⟩,⟨(R u6 Z635 6),(R u70 Z1944 70),Z2908,Z4127⟩,⟨Z937,(R (R Z2193 u44 44) u59 59),Z3443,Z937⟩,⟨(R (R Z1293 u28 28) u58 58),Z2384,Z3760,(R (R Z1293 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z396 65),Z1746,Z2755,Z4061⟩,⟨(R u7 Z694 7),(R u71 Z2000 71),(R u125 (R u121 Z3149 121) 125),Z4160⟩,⟨Z1022,(R u124 Z2261 124),Z3566,Z1022⟩,⟨(R u92 Z1404 92),Z2415,Z3806,(R u92 Z1404 92)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1795 u67 67),Z2806,Z4081⟩,⟨Z746,Z2045,(R u124 Z3302 124),Z746⟩,⟨(R u70 Z1102 70),Z2329,Z3620,(R u70 Z1102 70)⟩,⟨Z1486,Z2472,Z3866,Z1486⟩⟩,⟨⟨(R Z548 u28 28),Z1851,Z2845,Z4103⟩,⟨Z856,Z2126,Z3372,Z856⟩,⟨Z1176,Z2353,Z3713,Z1176⟩,⟨(R u63 Z1549 63),(R (R (R u50 Z2563 50) u52 52) u58 58),Z4021,(R u63 Z1549 63)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u50 Z1701 50),(R u124 Z2690 124),Z4046⟩,⟨(R u6 Z647 6),(R u7 Z1965 7),(R u57 Z2926 57),Z4134⟩,⟨(R Z947 u67 67),Z2214,Z3470,(R Z947 u67 67)⟩,⟨(R u92 Z1307 92),Z2389,Z3776,(R u92 Z1307 92)⟩⟩,⟨⟨Z424,Z1752,(R u50 Z2760 50),Z4066⟩,⟨(R u7 Z704 7),Z2005,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z704 7)⟩,⟨(R Z1053 u69 69),Z2267,Z3572,(R Z1053 u69 69)⟩,⟨(R u124 (R u92 Z1416 92) 124),(R Z2433 u127 127),Z3826,(R u124 (R u92 Z1416 92) 124)⟩⟩,⟨⟨Z481,Z1803,(R u63 Z2814 63),Z4086⟩,⟨(R (R Z786 u72 72) u96 96),(R Z2060 u72 72),Z3318,(R (R Z786 u72 72) u96 96)⟩,⟨(R u7 Z1127 7),Z2333,Z3653,(R u7 Z1127 7)⟩,⟨Z1491,Z2484,Z3875,Z1491⟩⟩,⟨⟨(R u92 Z565 92),(R Z1874 u5 5),(R Z2858 u127 127),Z4108⟩,⟨Z876,(R Z2142 u58 58),Z3378,Z876⟩,⟨(R u57 Z1220 57),Z2360,Z3721,(R u57 Z1220 57)⟩,⟨(R Z1555 u32 32),Z2594,Z4026,(R Z1555 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1584 u96 96) u127 127),Z2630,Z4033⟩,⟨(R Z601 u5 5),(R u6 Z1912 6),Z2888,Z4115⟩,⟨Z907,(R (R Z2166 u105 105) u122 122),Z3386,Z907⟩,⟨(R u57 Z1232 57),Z2368,Z3737,(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1721,Z2712,Z4052⟩,⟨(R u70 Z667 70),(R u7 Z1976 7),(R u124 (R u92 Z3096 92) 124),Z4142⟩,⟨(R (R Z975 u28 28) u52 52),Z2250,Z3515,(R (R Z975 u28 28) u52 52)⟩,⟨(R (R Z1345 u28 28) u59 59),(R u63 Z2398 63),Z3784,(R (R Z1345 u28 28) u59 59)⟩⟩,⟨⟨Z437,Z1775,Z2768,Z4072⟩,⟨(R u71 Z723 71),Z2023,(R Z3210 u122 122),(R u71 Z723 71)⟩,⟨(R u6 Z1067 6),Z2287,Z3579,(R u6 Z1067 6)⟩,⟨Z1431,(R (R Z2456 u44 44) u64 64),Z3835,Z1431⟩⟩,⟨⟨Z513,(R (R Z1825 u44 44) u52 52),(R u63 Z2821 63),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z821 65),(R u57 Z2074 57),Z3328,(R u65 Z821 65)⟩,⟨(R u71 Z1148 71),Z2341,Z3689,(R u71 Z1148 71)⟩,⟨Z1513,(R u57 (R u50 Z2493 50) 57),Z3881,Z1513⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u1 Z1653 1),(R Z2643 u113 113),Z4037⟩,⟨Z619,(R u6 Z1921 6),Z2902,Z4123⟩,⟨Z928,Z2183,Z3427,Z928⟩,⟨Z1277,Z2379,Z3756,Z1277⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1743 u66 66) u114 114),(R Z2726 u61 61),Z4057⟩,⟨(R u70 Z677 70),(R u71 Z1991 71),(R u125 (R u121 Z3137 121) 125),Z4154⟩,⟨(R u92 Z985 92),(R u124 Z2255 124),Z3550,(R u92 Z985 92)⟩,⟨(R u92 Z1353 92),Z2410,Z3791,(R u92 Z1353 92)⟩⟩,⟨⟨Z463,Z1786,Z2793,Z4078⟩,⟨(R u71 Z730 71),(R Z2035 u8 8),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 Z730 71)⟩,⟨(R u70 Z1095 70),(R u125 Z2316 125),Z3602,(R u70 Z1095 70)⟩,⟨(R Z1453 u61 61),Z2464,Z3841,(R Z1453 u61 61)⟩⟩,⟨⟨Z527,Z1839,Z2833,(R (R Z4098 u32 32) u96 96)⟩,⟨Z847,(R u57 Z2081 57),Z3337,Z847⟩,⟨(R u71 Z1156 71),Z2346,Z3708,(R u71 Z1156 71)⟩,⟨(R Z1533 u96 96),(R u57 Z2503 57),Z4018,(R Z1533 u96 96)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1693,(R u124 Z2681 124),Z4042⟩,⟨(R u6 Z638 6),(R u70 Z1946 70),Z2909,Z4128⟩,⟨Z939,(R (R Z2194 u44 44) u59 59),Z3445,Z939⟩,⟨(R Z1294 u58 58),(R u63 Z2385 63),Z3762,(R Z1294 u58 58)⟩⟩,⟨⟨(R u65 Z399 65),Z1748,Z2756,Z4063⟩,⟨(R u7 Z700 7),(R u71 Z2002 71),(R u125 (R u121 Z3150 121) 125),Z4163⟩,⟨(R Z1027 u5 5),(R u124 Z2263 124),Z3568,(R Z1027 u5 5)⟩,⟨(R u124 (R u92 Z1405 92) 124),Z2419,Z3823,(R u124 (R u92 Z1405 92) 124)⟩⟩,⟨⟨Z474,(R Z1798 u67 67),Z2807,Z4082⟩,⟨Z752,Z2051,(R u124 Z3307 124),Z752⟩,⟨(R u70 Z1103 70),Z2330,Z3644,(R u70 Z1103 70)⟩,⟨Z1487,Z2474,Z3868,Z1487⟩⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z1860,(R Z2853 u127 127),Z4104⟩,⟨(R u50 Z858 50),(R (R Z2138 u44 44) u58 58),Z3373,(R u50 Z858 50)⟩,⟨(R (R Z1187 u8 8) u32 32),Z2356,Z3716,(R (R Z1187 u8 8) u32 32)⟩,⟨(R u63 Z1550 63),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4022,(R u63 Z1550 63)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1704,(R u124 Z2691 124),Z4048⟩,⟨(R u6 Z651 6),(R u7 Z1967 7),(R u57 Z2927 57),Z4135⟩,⟨(R Z948 u67 67),(R (R Z2217 u105 105) u123 123),Z3472,(R Z948 u67 67)⟩,⟨(R u92 Z1309 92),(R u63 Z2390 63),Z3778,(R u92 Z1309 92)⟩⟩,⟨⟨Z425,Z1754,Z2761,Z4067⟩,⟨(R u7 Z706 7),Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z706 7)⟩,⟨(R Z1055 u69 69),(R u124 Z2268 124),Z3574,(R Z1055 u69 69)⟩,⟨(R u124 (R u92 Z1417 92) 124),Z2435,Z3827,(R u124 (R u92 Z1417 92) 124)⟩⟩,⟨⟨Z484,(R (R Z1820 u44 44) u52 52),(R u63 Z2815 63),Z4088⟩,⟨(R (R Z791 u72 72) u96 96),(R Z2061 u72 72),Z3319,(R (R Z791 u72 72) u96 96)⟩,⟨(R u7 Z1130 7),Z2334,Z3654,(R u7 Z1130 7)⟩,⟨Z1499,Z2485,Z3876,Z1499⟩⟩,⟨⟨(R u92 Z570 92),(R Z1875 u5 5),Z2859,Z4109⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z2143 u44 44) u58 58),Z3380,(R (R Z894 u66 66) u114 114)⟩,⟨(R u57 Z1223 57),Z2361,Z3722,(R u57 Z1223 57)⟩,⟨Z1571,(R (R Z2615 u52 52) u59 59),Z4027,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1585 u96 96) u127 127),Z2639,Z4034⟩,⟨(R Z602 u5 5),(R u6 Z1915 6),Z2893,Z4117⟩,⟨Z913,(R (R Z2167 u105 105) u122 122),Z3388,Z913⟩,⟨(R u57 Z1234 57),Z2371,Z3739,(R u57 Z1234 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1724,Z2713,Z4053⟩,⟨(R u70 Z670 70),(R u7 Z1977 7),(R u124 (R u92 Z3098 92) 124),Z4143⟩,⟨(R (R Z976 u28 28) u52 52),Z2251,Z3522,(R (R Z976 u28 28) u52 52)⟩,⟨(R (R Z1346 u28 28) u59 59),(R u63 Z2399 63),Z3786,(R (R Z1346 u28 28) u59 59)⟩⟩,⟨⟨Z440,Z1778,(R u50 Z2770 50),Z4073⟩,⟨(R u71 Z726 71),Z2028,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z726 71)⟩,⟨(R u6 Z1071 6),(R Z2297 u61 61),Z3589,(R u6 Z1071 6)⟩,⟨Z1440,(R (R Z2458 u44 44) u64 64),Z3837,Z1440⟩⟩,⟨⟨Z519,Z1826,(R u63 Z2823 63),(R (R Z4094 u32 32) u96 96)⟩,⟨(R u65 Z830 65),(R u57 Z2076 57),Z3331,(R u65 Z830 65)⟩,⟨(R u71 Z1152 71),Z2342,Z3690,(R u71 Z1152 71)⟩,⟨Z1525,(R u57 (R u50 Z2496 50) 57),Z4015,Z1525⟩⟩⟩,⟨⟨⟨Z161,(R u1 Z1659 1),(R (R Z2644 u113 113) u123 123),Z4038⟩,⟨(R Z627 u69 69),(R u6 Z1923 6),Z2906,Z4124⟩,⟨Z931,Z2185,Z3437,Z931⟩,⟨(R (R Z1291 u28 28) u58 58),Z2382,Z3758,(R (R Z1291 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1744 u66 66) u114 114),Z2753,Z4058⟩,⟨Z686,(R u71 Z1993 71),(R u125 (R u121 Z3138 121) 125),Z4156⟩,⟨(R u92 Z994 92),(R u124 Z2257 124),Z3563,(R u92 Z994 92)⟩,⟨(R u92 Z1356 92),Z2412,Z3792,(R u92 Z1356 92)⟩⟩,⟨⟨Z466,Z1789,Z2794,Z4079⟩,⟨(R u71 Z732 71),Z2042,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z732 71)⟩,⟨(R u70 Z1097 70),(R u125 Z2318 125),Z3610,(R u70 Z1097 70)⟩,⟨(R Z1475 u89 89),Z2466,Z3854,(R Z1475 u89 89)⟩⟩,⟨⟨Z528,Z1849,Z2838,(R (R Z4100 u32 32) u96 96)⟩,⟨(R u50 Z849 50),(R u57 Z2083 57),Z3339,(R u50 Z849 50)⟩,⟨Z1158,Z2348,Z3710,Z1158⟩,⟨Z1534,(R u50 Z2548 50),(R (R Z4019 u32 32) u96 96),Z1534⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1695,(R u124 Z2682 124),Z4043⟩,⟨(R u6 Z641 6),(R u70 Z1949 70),Z2910,Z4130⟩,⟨Z942,(R (R Z2195 u44 44) u59 59),Z3446,Z942⟩,⟨(R (R Z1295 u28 28) u58 58),Z2387,Z3763,(R (R Z1295 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z405 65),Z1749,(R u50 Z2758 50),(R (R Z4064 u32 32) u96 96)⟩,⟨(R u7 Z701 7),(R u71 Z2003 71),(R (R u125 Z3155 125) u127 127),(R u7 Z701 7)⟩,⟨Z1035,(R u124 Z2265 124),Z3569,Z1035⟩,⟨(R u124 (R u92 Z1410 92) 124),Z2421,Z3824,(R u124 (R u92 Z1410 92) 124)⟩⟩,⟨⟨Z477,Z1799,(R u63 Z2808 63),Z4084⟩,⟨(R (R Z760 u8 8) u32 32),Z2054,(R (R Z3314 u96 96) u127 127),(R (R Z760 u8 8) u32 32)⟩,⟨(R u7 Z1118 7),Z2331,Z3651,(R u7 Z1118 7)⟩,⟨Z1488,Z2482,Z3873,Z1488⟩⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z1866,(R Z2854 u127 127),Z4105⟩,⟨(R u50 Z860 50),(R (R Z2140 u44 44) u58 58),Z3375,(R u50 Z860 50)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2357,Z3718,(R (R Z1210 u72 72) u96 96)⟩,⟨(R u63 Z1552 63),(R (R u50 Z2566 50) u58 58),Z4023,(R u63 Z1552 63)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u50 Z1705 50),(R u124 Z2693 124),Z4049⟩,⟨(R u6 Z653 6),(R u7 Z1968 7),(R u57 Z2928 57),Z4136⟩,⟨Z951,(R (R Z2219 u105 105) u123 123),Z3498,Z951⟩,⟨(R (R Z1320 u89 89) u122 122),(R u63 Z2392 63),Z3780,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z431,Z1763,Z2762,Z4068⟩,⟨(R u71 Z714 71),Z2016,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z714 71)⟩,⟨Z1057,Z2271,Z3575,Z1057⟩,⟨(R u124 (R u92 Z1421 92) 124),Z2437,Z3828,(R u124 (R u92 Z1421 92) 124)⟩⟩,⟨⟨(R Z495 u3 3),(R Z1822 u52 52),(R u63 Z2817 63),(R (R Z4090 u32 32) u96 96)⟩,⟨(R u1 Z798 1),(R u57 Z2067 57),Z3320,(R u1 Z798 1)⟩,⟨(R u71 Z1142 71),Z2335,Z3656,(R u71 Z1142 71)⟩,⟨Z1500,Z2486,Z3877,Z1500⟩⟩,⟨⟨Z580,(R Z1901 u69 69),Z2862,Z4111⟩,⟨Z898,Z2154,Z3382,Z898⟩,⟨(R u57 Z1225 57),Z2362,Z3724,(R u57 Z1225 57)⟩,⟨Z1572,(R (R Z2616 u52 52) u59 59),Z4028,Z1572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1640,(R (R Z2641 u113 113) u123 123),(R (R Z4035 u32 32) u96 96)⟩,⟨Z610,(R u6 Z1918 6),Z2896,Z4118⟩,⟨Z916,(R (R Z2168 u105 105) u122 122),Z3390,Z916⟩,⟨(R u57 Z1235 57),Z2372,Z3746,(R u57 Z1235 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1741 u66 66),(R Z2721 u61 61),Z4054⟩,⟨(R u70 Z674 70),(R u7 Z1978 7),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4145⟩,⟨(R (R Z977 u28 28) u52 52),(R u124 Z2252 124),Z3524,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1347 u28 28) u59 59),(R u63 Z2401 63),Z3787,(R (R Z1347 u28 28) u59 59)⟩⟩,⟨⟨(R Z443 u2 2),Z1780,(R u50 Z2771 50),Z4075⟩,⟨(R u71 Z727 71),(R Z2033 u8 8),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z727 71)⟩,⟨(R u6 Z1074 6),(R Z2299 u61 61),Z3591,(R u6 Z1074 6)⟩,⟨(R Z1450 u61 61),(R Z2459 u64 64),Z3839,(R Z1450 u61 61)⟩⟩,⟨⟨(R Z521 u67 67),Z1828,(R u63 Z2824 63),(R (R Z4096 u32 32) u96 96)⟩,⟨(R (R Z840 u89 89) u113 113),(R u57 Z2078 57),Z3333,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1153 71),Z2343,Z3696,(R u71 Z1153 71)⟩,⟨Z1526,(R u57 (R u50 Z2497 50) 57),Z4016,Z1526⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z4039⟩,⟨(R Z628 u69 69),(R u70 Z1938 70),Z2907,Z4126⟩,⟨Z933,(R (R Z2191 u44 44) u59 59),Z3441,Z933⟩,⟨(R (R Z1292 u28 28) u58 58),Z2383,Z3759,(R (R Z1292 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1745 u66 66) u114 114),(R u50 Z2754 50),Z4059⟩,⟨(R u7 Z688 7),(R u71 Z1997 71),(R u125 (R u121 Z3148 121) 125),Z4158⟩,⟨Z1013,(R u124 Z2259 124),Z3564,Z1013⟩,⟨(R (R Z1374 u89 89) u123 123),Z2413,Z3801,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1794 u67 67),(R Z2804 u114 114),Z4080⟩,⟨Z735,Z2043,(R u124 Z3301 124),Z735⟩,⟨(R u70 Z1099 70),(R Z2324 u105 105),Z3613,(R u70 Z1099 70)⟩,⟨Z1481,Z2469,Z3861,Z1481⟩⟩,⟨⟨Z532,Z1850,Z2839,Z4102⟩,⟨(R u50 Z854 50),Z2117,Z3341,(R u50 Z854 50)⟩,⟨Z1163,Z2351,Z3712,Z1163⟩,⟨(R u63 Z1547 63),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4020,(R u63 Z1547 63)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1698,Z2683,Z4044⟩,⟨(R u6 Z644 6),(R u70 Z1950 70),Z2911,Z4132⟩,⟨(R Z945 u67 67),(R Z2196 u59 59),Z3469,(R Z945 u67 67)⟩,⟨(R u92 Z1306 92),(R u63 Z2388 63),Z3775,(R u92 Z1306 92)⟩⟩,⟨⟨Z421,Z1751,(R u50 Z2759 50),Z4065⟩,⟨(R u7 Z703 7),(R u71 Z2004 71),Z3158,(R u7 Z703 7)⟩,⟨Z1037,(R u124 Z2266 124),Z3570,Z1037⟩,⟨(R u124 (R u92 Z1411 92) 124),(R Z2432 u127 127),Z3825,(R u124 (R u92 Z1411 92) 124)⟩⟩,⟨⟨Z478,Z1800,(R u63 Z2811 63),Z4085⟩,⟨Z769,(R Z2059 u72 72),Z3317,Z769⟩,⟨(R u7 Z1126 7),Z2332,Z3652,(R u7 Z1126 7)⟩,⟨Z1490,Z2483,Z3874,Z1490⟩⟩,⟨⟨(R u92 Z556 92),Z1869,(R Z2856 u127 127),Z4107⟩,⟨(R u50 Z863 50),(R (R Z2141 u44 44) u58 58),Z3376,(R u50 Z863 50)⟩,⟨(R (R Z1215 u72 72) u96 96),Z2359,Z3719,(R (R Z1215 u72 72) u96 96)⟩,⟨(R u63 Z1553 63),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4024,(R u63 Z1553 63)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u50 Z1707 50),(R Z2696 u114 114),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u70 Z661 70),(R u7 Z1971 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4138⟩,⟨(R Z972 u28 28),(R (R Z2220 u105 105) u123 123),Z3509,(R Z972 u28 28)⟩,⟨Z1322,(R u63 Z2394 63),Z3782,Z1322⟩⟩,⟨⟨Z433,(R Z1768 u3 3),(R u50 Z2764 50),Z4069⟩,⟨(R u71 Z717 71),Z2019,(R u125 Z3187 125),(R u71 Z717 71)⟩,⟨(R u6 Z1060 6),Z2276,Z3577,(R u6 Z1060 6)⟩,⟨(R (R u92 Z1422 92) u96 96),Z2439,Z3830,(R (R u92 Z1422 92) u96 96)⟩⟩,⟨⟨(R Z500 u3 3),(R (R Z1823 u44 44) u52 52),Z2818,(R (R Z4091 u32 32) u96 96)⟩,⟨(R u1 Z804 1),(R u57 Z2070 57),Z3321,(R u1 Z804 1)⟩,⟨(R u71 Z1144 71),Z2336,Z3658,(R u71 Z1144 71)⟩,⟨(R Z1502 u32 32),Z2487,Z3878,(R Z1502 u32 32)⟩⟩,⟨⟨Z596,Z1905,(R (R Z2880 u52 52) u64 64),Z4113⟩,⟨Z902,Z2161,Z3384,Z902⟩,⟨(R u57 Z1229 57),Z2366,Z3733,(R u57 Z1229 57)⟩,⟨(R (R Z1582 u96 96) u127 127),(R (R Z2618 u52 52) u59 59),Z4030,(R (R Z1582 u96 96) u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
