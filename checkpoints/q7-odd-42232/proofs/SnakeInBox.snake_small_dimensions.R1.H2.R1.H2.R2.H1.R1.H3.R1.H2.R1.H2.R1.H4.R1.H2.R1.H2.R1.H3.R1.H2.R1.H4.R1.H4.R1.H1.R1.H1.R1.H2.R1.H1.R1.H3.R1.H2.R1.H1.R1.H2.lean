import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2439571 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (lf 1417261) (lf 9371810785588751548590) (lf 1117024664621465800)) (node (node (lf 118207768879251) (lf 138548666662936) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 1646665) (lf 132507192090855)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 13893198023) (lf 208915598770236)) (node (lf 56628540203047) (lf 68723570860061) (lf 16980353181) (lf 3309863))) (node (node (node (lf 1679517) (lf 3457387) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 106115557171361) (lf 1071986469458690218)) (node (node (lf 101715094462613) (lf 100067638165556) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 1044949476249747592) (lf 9372026984762366017742)) (node (node (lf 35736342732825) (lf 128657222615126) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719529) (lf 16174948553) (lf 210015244632126)) (node (lf 1035927981531660455) (lf 139100906021045) (lf 1810641) (lf 3424565))) (node (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 13624729795) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 1490998) (lf 50031738707987) (lf 50031738707987)) (lf 9002857885867424759956) (lf 981897982156300482) (lf 1085498367919587536)) (node (node (lf 11208532131) (lf 136355146301546) (lf 11208532131) (lf 11208532131)) (lf 7084382990303170461848) (lf 47834326425623) (lf 3211529)) (node (lf 128104984289447) (lf 35738356244511) (lf 15772442819) (lf 3195197))) (node (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 11216124835161333678124) (lf 56630151028807) (lf 1135039063399170220)) (node (node (lf 6241361941) (lf 136351925076026) (lf 6241361941) (lf 6241361941)) (lf 855785096552530086) (lf 15906513101) (lf 134155586912434)) (node (lf 3557138469) (lf 103916399648923) (lf 14832853195) (lf 3227927)) (node (lf 58827831877675) (lf 106115691405487) (lf 131407143526599) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 9371806279240076607646) (lf 1117024664621220008)) (node (node (lf 118209782145171) (lf 102265856147496) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 5436416069) (lf 140203907735783)) (node (node (lf 10551816850933027127318) (lf 138551887888456) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 66524279119913) (lf 16040714439) (lf 139104664527069)) (node (lf 96218610196643) (lf 68723839311917) (lf 2089179) (lf 3457321))) (node (node (node (lf 148439304618014) (lf 3408241) (lf 148439304618014) (lf 148439304618014)) (lf 3288719403) (lf 869299194305118384) (lf 1941613)) (node (node (lf 101715631349897) (lf 1474612) (lf 101715631349897) (lf 101715631349897)) (lf 33538930286629) (lf 58829979623499) (lf 9372026984762097385646)) (node (node (lf 12953329823) (lf 139652339056726) (lf 12953329823) (lf 12953329823)) (lf 136901614297257) (lf 5839151171) (lf 17114710206)) (node (lf 31338833174565) (lf 106115557138589) (lf 14765654176) (lf 3359031))) (node (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 8338874188302428700867) (lf 110016824881924623630434348)) (node (node (lf 120409073885339) (lf 128655075131446) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 5167996997) (lf 1085498367650955440)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 9150449853405299277976) (lf 14430036119) (lf 3260685)) (node (lf 128104984289445) (lf 69823350956087) (lf 195720318304324) (lf 3350935))) (node (node (node (lf 98966516703378) (lf 92369177608216) (lf 98966516703378) (lf 98966516703378)) (lf 106114751783081) (lf 12027664488512367419458) (lf 69826572574823)) (node (node (lf 12684861595) (lf 1572928) (lf 12684861595) (lf 12684861595)) (lf 855784546461073558) (lf 8707854109071898132676) (lf 138555110105268)) (node (lf 99517413531813) (lf 855787295844221098) (lf 14698504347) (lf 3178785)) (node (lf 10994736874783114616866) (lf 106115691372703) (lf 1071984270166769830) (lf 3178833)))) (node (node (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 11806208975238779568176) (lf 61030076801067)) (node (node (lf 963870386419859607) (lf 117659019165736) (lf 963870386419859607) (lf 963870386419859607)) (lf 3959840787) (lf 114912455614601) (lf 140203907735727)) (node (node (lf 1319071) (lf 1884262) (lf 1319071) (lf 1319071)) (lf 66524816023577) (lf 1513254010252525640) (lf 139104597409980)) (node (lf 127005338443943) (lf 95507501207548606221221916) (lf 1761439) (lf 3244331))) (node (node (node (lf 13825851550) (lf 3359091) (lf 13825851550) (lf 13825851550)) (lf 3154468903) (lf 869298094524989600) (lf 8389501035)) (node (node (lf 828746454143238280) (lf 128654940913716) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464594523139899412) (lf 12175328513094859710530) (lf 1657386792662171728)) (node (node (lf 12953329817) (lf 136354072559706) (lf 12953329817) (lf 12953329817)) (lf 136902151184565) (lf 14698602707) (lf 3219847)) (node (lf 10920724715757726105608) (lf 139100905971885) (lf 811075) (lf 3522871))) (node (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 1459208065542299714) (lf 139104127639757)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947558) (lf 7315497029) (lf 679987)) (node (node (lf 8338730055520019054755) (lf 139654889193596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11584834534455804051498) (lf 8120885273) (lf 3211535)) (node (lf 128105521225897) (lf 69823216705591) (lf 1892455) (lf 3522881))) (node (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 118211393167559) (lf 69826572574767)) (node (node (lf 14832378013) (lf 128655746220096) (lf 14832378013) (lf 14832378013)) (lf 31339772813337) (lf 7449747535) (lf 16712106216)) (node (lf 98967590576290) (lf 855786745484361882) (lf 68725718605853) (lf 3522851)) (node (lf 102815948431523) (lf 105015911309487) (lf 132506789404841) (lf 3408215)))) (node (node (node (node (lf 368669) (lf 3539303) (lf 368669) (lf 368669)) (lf 15906218155) (lf 11806208974138999439392) (lf 131407546245323)) (node (node (lf 13745439023113) (lf 131952670539816) (lf 13745439023113) (lf 13745439023113)) (lf 12148170899) (lf 1044949476249747652) (lf 140203773485263)) (node (node (lf 12819095703) (lf 2064508) (lf 12819095703) (lf 12819095703)) (lf 106115288719541) (lf 16174948559) (lf 2089087)) (node (lf 127005875298467) (lf 106115557187741) (lf 17114554575) (lf 3244337))) (node (node (node (lf 5570207763) (lf 3506547) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 97322144410151951708749891) (lf 68726792478765)) (node (node (lf 50029859676187) (lf 139650057355316) (lf 50029859676187) (lf 50029859676187)) (lf 103915996881045) (lf 129206375243971) (lf 1657386792527724592)) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (lf 106115288604825) (lf 14698569875) (lf 3449251)) (node (lf 101716168335525) (lf 9298010295745849426076) (lf 6913024035) (lf 3391803))) (node (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446957) (lf 13691822274) (lf 1135039063399416012)) (node (node (lf 6241361947) (lf 117660227125306) (lf 6241361947) (lf 6241361947)) (lf 105015777091735) (lf 14832738507) (lf 2007219)) (node (lf 3557072931) (lf 11584834533905444192282) (lf 51133398278171) (lf 3490067)) (node (lf 8560118005452542083208) (lf 69823216672799) (lf 1612345298024710182) (lf 3195205))) (node (node (node (lf 47832447049751) (lf 126454038577176) (lf 47832447049751) (lf 47832447049751)) (lf 1080961229026328744) (lf 127008023109831) (lf 69826438324303)) (node (node (lf 8117414157133615939732) (lf 139650862661696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023607) (lf 14027448523) (lf 16712007864)) (node (lf 56627600613411) (lf 33539064504365) (lf 14832853149) (lf 3309861)) (node (lf 129205167055019) (lf 140200551866527) (lf 136905372803273) (lf 3391835))))) (node (node (node (node (node (lf 141841429446674) (lf 3318163) (lf 141841429446674) (lf 141841429446674)) (lf 3288703019) (lf 9371810785588751548574) (lf 1117024664621465768)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 44535120453701) (lf 140203907735787)) (node (node (lf 2080595991) (lf 128656283091016) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 1695947) (lf 208915598639164)) (node (lf 10846928735012546469922) (lf 35738221977645) (lf 1135028616763637916) (lf 3375401))) (node (node (node (lf 1679533) (lf 3342701) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 106115557105825) (lf 1071986469458493610)) (node (node (lf 88520954929289) (lf 102266661453876) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 1044949476249731208) (lf 9372026984762366017710)) (node (node (lf 1297054836638056472) (lf 131955757547606) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 106115288719513) (lf 1080978823360118984) (lf 210015244632126)) (node (lf 1035927981531652258) (lf 139100906021037) (lf 1810593) (lf 3473717))) (node (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 15235342531) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 117659958689846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9002839869819446395028) (lf 1053955576194228418) (lf 1085498367919587504)) (node (node (lf 11476967587) (lf 138554169589866) (lf 11476967587) (lf 11476967587)) (lf 9150449853405433594024) (lf 1540278906820018198) (lf 3178765)) (node (lf 101716168335497) (lf 69823350956091) (lf 15772442787) (lf 3277117))) (node (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 56630687899719) (lf 1957999)) (node (node (lf 6241624093) (lf 138550948364346) (lf 6241624093) (lf 6241624093)) (lf 855785096552530070) (lf 14832738501) (lf 16980582645)) (node (lf 10773132750418941878306) (lf 103916399583387) (lf 14832853147) (lf 3195163)) (node (lf 58827831894059) (lf 106115691405471) (lf 1071984270166999238) (lf 3162443)))) (node (node (node (node (lf 13020446866) (lf 3424613) (lf 13020446866) (lf 13020446866)) (lf 4094042157) (lf 1581121) (lf 1925227)) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 44535120437257) (lf 132507192058063)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 1958095) (lf 139104664527037)) (node (lf 100616656707747) (lf 68723839311901) (lf 1794207) (lf 3522857))) (node (node (node (lf 1433759) (lf 3441009) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 869299194305118368) (lf 7584194667)) (node (node (lf 6789122479188201341064) (lf 117659824472116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782372) (lf 58829979639883) (lf 9372022478413690945710)) (node (node (lf 106113677893785) (lf 126458467762266) (lf 106113677893785) (lf 106113677893785)) (lf 136901614297241) (lf 5839151123) (lf 3162371)) (node (lf 31339370061861) (lf 139101174472885) (lf 1859683) (lf 3408183))) (node (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 1613893) (lf 139104396091627)) (node (node (lf 120409073901723) (lf 131953610063926) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930791) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 1531963) (lf 118211594469526) (lf 3293453)) (node (lf 101716168319113) (lf 69823350956079) (lf 195720318304292) (lf 3375425))) (node (node (node (lf 98966516727957) (lf 98966247473176) (lf 98966516727957) (lf 98966516727957)) (lf 132503030849705) (lf 113812943986883) (lf 62129856897103)) (node (node (lf 14832345243) (lf 117660629778496) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 1695823) (lf 2039929)) (node (lf 810742502202319010) (lf 855787295844221082) (lf 990912328639266970) (lf 3277089)) (node (lf 96218878664867) (lf 140200686117047) (lf 1071983720075411622) (lf 3211601)))) (node (node (node (node (lf 11275534473) (lf 3408231) (lf 11275534473) (lf 11275534473)) (lf 11879686315) (lf 11806208975238779568160) (lf 13355938164705535475786)) (node (node (lf 963870386419851410) (lf 119858042454056) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282405043) (lf 128107132035269) (lf 140203773485287)) (node (node (lf 10671579287) (lf 1917034) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 114912858317001) (lf 139104597278908)) (node (lf 127005875314855) (lf 95509714830349899919622172) (lf 2089167) (lf 3309867))) (node (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 4765294659) (lf 7315742797)) (node (node (lf 828750302635278472) (lf 131953475846196) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363464596172608667668) (lf 120410416455883) (lf 1657386792662171696)) (node (node (lf 864779649745649816) (lf 138553095848026) (lf 864779649745649816) (lf 864779649745649816)) (lf 101716973658265) (lf 14430134467) (lf 3227907)) (node (lf 10920724719606218145800) (lf 139100905971869) (lf 811043) (lf 3178809))) (node (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 112713432342723) (lf 139104127639725)) (node (node (lf 1286173) (lf 105565599039546) (lf 1286173) (lf 1286173)) (lf 11437260579666835947542) (lf 7315628109) (lf 203416228479026)) (node (lf 1351717) (lf 11584834534455804051482) (lf 8120770585) (lf 3244303)) (node (lf 6789194545579406164104) (lf 69823216705583) (lf 61029808365607) (lf 3547567))) (node (node (node (lf 47830836387863) (lf 1245208) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607917) (lf 127007486189767) (lf 69826438324327)) (node (node (lf 12684861589) (lf 131954281152576) (lf 12684861589) (lf 12684861589)) (lf 66524279136309) (lf 5302214727) (lf 136905574121656)) (node (lf 98967590600869) (lf 1548349) (lf 1567303803656044572) (lf 3178789)) (node (lf 129205167038635) (lf 105015911309471) (lf 136904835915977) (lf 3424599)))) (node (node (node (node (lf 630829) (lf 3359083) (lf 630829) (lf 630829)) (lf 11879686309) (lf 106115691421881) (lf 130307900137643)) (node (node (lf 1677893641) (lf 136350717116456) (lf 1677893641) (lf 1677893641)) (lf 12550856883) (lf 936859236700815496) (lf 140203773485231)) (node (node (lf 1302679) (lf 2080894) (lf 1302679) (lf 1302679)) (lf 101717107974313) (lf 14027432137) (lf 25636626542)) (node (lf 127005875364007) (lf 139101174472891) (lf 17114521807) (lf 3309873))) (node (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 13356277955) (lf 8389533805)) (node (node (lf 50029725442067) (lf 102266795671606) (lf 50029725442067) (lf 50029725442067)) (lf 134702859460773) (lf 129207314784459) (lf 132507192107185)) (node (node (lf 3422871587) (lf 138553901154406) (lf 3422871587) (lf 3422871587)) (lf 136902151184553) (lf 981902380672499858) (lf 3482023)) (node (lf 92919941079177) (lf 9298023808193998979228) (lf 15772475619) (lf 3440955))) (node (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 13691846853) (lf 1135039063399415980)) (node (node (lf 4093911069) (lf 126456320278586) (lf 4093911069) (lf 4093911069)) (lf 101717107859607) (lf 15906480331) (lf 1859795)) (node (lf 29140078370853) (lf 105016045559979) (lf 1558296054712647754) (lf 3195157)) (node (lf 8560118009301034123400) (lf 96111964126363120197550110) (lf 128108608643271) (lf 3227973))) (node (node (node (lf 10256777031044749778962) (lf 128653061865496) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1080969475564880044) (lf 963883583378350274) (lf 69826438324271)) (node (node (lf 1302559) (lf 1638472) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 14027448519) (lf 2072701)) (node (lf 56628003282983) (lf 33539064504349) (lf 139103053766861) (lf 3326245)) (node (lf 129205167022243) (lf 140200551833775) (lf 136905372803241) (lf 3440987))))) (node (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 9371810785588751483038) (lf 1080992019110232232)) (node (node (lf 118208171548823) (lf 98967321215016) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 40136939708425) (lf 132507192090831)) (node (node (lf 4228112411) (lf 131954818023496) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 16040714443) (lf 1711436585126035516)) (node (lf 10847144907794660253730) (lf 35738221977629) (lf 1794263) (lf 3408169))) (node (node (node (lf 13691617436) (lf 3285391) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 106115288670369) (lf 1062978719843958954)) (node (node (lf 101715094462601) (lf 105565196386356) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 1663051) (lf 8855513644349823500462)) (node (node (lf 106113677910169) (lf 136353804124246) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184567) (lf 1728595) (lf 210015244632126)) (node (lf 1384489) (lf 139100906021021) (lf 1712289) (lf 3506485))) (node (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 14161633475) (lf 8389501005)) (node (node (lf 10404368998033204142098) (lf 119858981978166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9002857884217955877012) (lf 1053962173398221003) (lf 8892402629997261095088)) (node (node (lf 12013838499) (lf 139653681234026) (lf 12013838499) (lf 12013838499)) (lf 9150418326558640242840) (lf 14430134471) (lf 3195149)) (node (lf 128105521160359) (lf 35738356211759) (lf 1053968771877191842) (lf 3162431))) (node (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 56630687883331) (lf 62129856929895)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 828762948696850582) (lf 15906480325) (lf 16712114357)) (node (lf 99517145063587) (lf 105015911211163) (lf 121510733373595) (lf 3277083)) (node (lf 58827831861283) (lf 140200686117051) (lf 1071984270166999206) (lf 3195211)))) (node (node (node (node (lf 40134926082057) (lf 3457381) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 35738356260913) (lf 61030211084363)) (node (node (lf 819742003801809042) (lf 109962437656616) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691405331) (lf 4899512329) (lf 132507192058031)) (node (node (lf 10805829783) (lf 1753174) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 1712209) (lf 139104127525053)) (node (lf 127004935774371) (lf 68723570810925) (lf 1761487) (lf 3162411))) (node (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 869299194305052832) (lf 68727060930667)) (node (node (lf 720660063086346376) (lf 119858847760436) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464596172608782356) (lf 58829979607107) (lf 1974385)) (node (node (lf 10805813401) (lf 128657491050586) (lf 10805813401) (lf 10805813401)) (lf 106115288703145) (lf 6107586627) (lf 3187075)) (node (lf 10920724719606218145828) (lf 139101174472877) (lf 843875) (lf 3424567))) (node (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 4899512387) (lf 132507057873101)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 31339772698647) (lf 6241787981) (lf 811091)) (node (node (lf 15235080355) (lf 138555109113976) (lf 15235080355) (lf 15235080355)) (lf 34638710399019) (lf 8120885321) (lf 3326221)) (node (lf 128105521160357) (lf 69823350956063) (lf 195719646969892) (lf 3408193))) (node (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 118210990497987) (lf 62129856897071)) (node (node (lf 10805813397) (lf 119859653066816) (lf 10805813397) (lf 10805813397)) (lf 35737953558581) (lf 5436465227) (lf 25233924152)) (node (lf 94569275629730) (lf 855787295844155546) (lf 1810525) (lf 3359011)) (node (lf 102816082665643) (lf 140200686117039) (lf 136905372803303) (lf 3342673)))) (node (node (node (node (lf 13423018121) (lf 3424615) (lf 13423018121) (lf 13423018121)) (lf 11611234469) (lf 11806208975238779502624) (lf 13355938164705535475754)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 128106595131529) (lf 131407411994831)) (node (node (lf 12819095707) (lf 1966192) (lf 12819095707) (lf 12819095707)) (lf 94298575369917379513745432) (lf 14027448521) (lf 139104060407996)) (node (lf 100617059360931) (lf 106115557187765) (lf 2089119) (lf 3178801))) (node (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 5033730115) (lf 7315742765)) (node (node (lf 828750302635262088) (lf 136351522422836) (lf 828750302635262088) (lf 828750302635262088)) (lf 103916265447589) (lf 129206509478091) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 128658296356966) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 14430134419) (lf 3260675)) (node (lf 10920724719606218129416) (lf 7084401006900703232156) (lf 7181492323) (lf 3277113))) (node (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 112163609419970) (lf 139104396091597)) (node (node (lf 2214830107) (lf 109963645616186) (lf 2214830107) (lf 2214830107)) (lf 11437233557518980268054) (lf 14027432139) (lf 2007267)) (node (lf 29139809902627) (lf 11584834534455803985946) (lf 189121771929624) (lf 3260687)) (node (lf 8560118009301034123428) (lf 69823216705567) (lf 1612349146651181126) (lf 3457347))) (node (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 127008023060679) (lf 61030076833871)) (node (node (lf 14832345237) (lf 136352327729216) (lf 14832345237) (lf 14832345237)) (lf 35737953558569) (lf 7449731147) (lf 16712106168)) (node (lf 1368103) (lf 35738222026805) (lf 14832853197) (lf 3195173)) (node (lf 102816082649251) (lf 140200551866551) (lf 136904835915945) (lf 3342681)))) (node (node (node (node (lf 147339658756124) (lf 3391851) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 106115691421873) (lf 129207851638955)) (node (node (lf 3825410069) (lf 138549740404776) (lf 3825410069) (lf 3825410069)) (lf 12282388643) (lf 8560226109437932765320) (lf 140203773452495)) (node (node (lf 1564831) (lf 119861129461846) (lf 1564831) (lf 1564831)) (lf 101717107974297) (lf 132505178579145) (lf 210015244632126)) (node (lf 819750800968704162) (lf 103916399665325) (lf 17114521759) (lf 3375413))) (node (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 13624713411) (lf 7584194637)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 6936804533563976614036) (lf 129207314800843) (lf 132507192074449)) (node (node (lf 3422904355) (lf 139653412798566) (lf 3422904355) (lf 3422904355)) (lf 136902151184537) (lf 1761367) (lf 3547567)) (node (lf 128104447402149) (lf 1564735) (lf 15504007363) (lf 3522875))) (node (node (node (lf 1243008891927830546) (lf 3383707) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 11215908654132681343016) (lf 1630279) (lf 1080994218401956012)) (node (node (lf 6241394717) (lf 128655343566906) (lf 6241394717) (lf 6241394717)) (lf 105015642841239) (lf 14027432133) (lf 1859763)) (node (lf 3020234789) (lf 105016045559963) (lf 1558296054712647706) (lf 3227925)) (node (lf 8560118009301034107016) (lf 96114251527134608856825886) (lf 128108608643239) (lf 3162439))) (node (node (node (lf 87421443301523) (lf 131951596797976) (lf 87421443301523) (lf 87421443301523)) (lf 1080969475564863656) (lf 1035945575865450695) (lf 69826438291535)) (node (node (lf 2214846491) (lf 117661166649416) (lf 2214846491) (lf 2214846491)) (lf 66524279136297) (lf 1712335) (lf 68726792364093)) (node (lf 56628540153895) (lf 68723570860085) (lf 139103053766813) (lf 3211559)) (node (lf 837765199746654370) (lf 140200551833759) (lf 132506789159081) (lf 3490139))))) (node (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 9371810785588483047582) (lf 1117020816129196200)) (node (node (lf 118209782161559) (lf 100066832859176) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 5436416071) (lf 132507192090799)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (lf 31339638497305) (lf 1695943) (lf 1711436585126035516)) (node (lf 10847144912193109418018) (lf 68723839311925) (lf 1794255) (lf 3424553))) (node (node (node (lf 385055) (lf 3375473) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 7121298999747529801888) (lf 1071985919098699946)) (node (node (lf 101715094446217) (lf 109963242962996) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834789) (lf 50033081294923) (lf 9372026984762365821102)) (node (node (lf 10805829785) (lf 138552827412566) (lf 10805829785) (lf 10805829785)) (lf 101717107875993) (lf 6107619411) (lf 17114718399)) (node (lf 26940786663461) (lf 106115557138605) (lf 14832771233) (lf 3522869))) (node (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 15235375299) (lf 8389500973)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424645268) (lf 5436448843) (lf 1085498367919390896)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (lf 9150449853405433495704) (lf 14430134423) (lf 3244301)) (node (lf 97318121808009) (lf 35738356211743) (lf 7315677221) (lf 3277119))) (node (node (node (lf 85772108734610) (lf 3539327) (lf 85772108734610) (lf 85772108734610)) (lf 132503030849709) (lf 56630687948871) (lf 69826572574827)) (node (node (lf 10537361557) (lf 109964048269376) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 15906611405) (lf 16980549813)) (node (lf 99517413499043) (lf 102816351084699) (lf 14698569883) (lf 3490079)) (node (lf 10994520702001000833058) (lf 106115691372719) (lf 1044962122311188646) (lf 3293515)))) (node (node (node (node (lf 145140366901257) (lf 3539301) (lf 145140366901257) (lf 145140366901257)) (lf 7315234853) (lf 96716463925156082222497824) (lf 59930565173291)) (node (node (lf 963857191877664914) (lf 1376296) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959840803) (lf 128106595147973) (lf 140203907735759)) (node (node (lf 12819112095) (lf 1785946) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 62127843434569) (lf 139104597410012)) (node (lf 100617059377319) (lf 68723570810909) (lf 2089175) (lf 3195179))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 869299194036617376) (lf 62129722712109)) (node (node (lf 828750302635278484) (lf 126455917625396) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363446580124630417428) (lf 12175256455500821782594) (lf 62129856946225)) (node (node (lf 12953329821) (lf 131956025983066) (lf 12953329821) (lf 12953329821)) (lf 106115288703129) (lf 6107586579) (lf 3195139)) (node (lf 10920688686960707141640) (lf 139101174472861) (lf 876643) (lf 3473719))) (node (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 5167980613) (lf 132507057873069)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239992635415) (lf 6241755205) (lf 811059)) (node (node (lf 15235113123) (lf 139654620758136) (lf 15235113123) (lf 15235113123)) (lf 34638576115739) (lf 5839069209) (lf 3162383)) (node (lf 101716705222793) (lf 34638576148511) (lf 195720318058532) (lf 3440961))) (node (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766697) (lf 127007083520195) (lf 69826572574799)) (node (node (lf 12684894365) (lf 126456722931776) (lf 12684894365) (lf 12684894365)) (lf 31339772813353) (lf 5436465223) (lf 136905641238713)) (node (lf 98967322140834) (lf 846779546229620890) (lf 68725718605901) (lf 3391779)) (node (lf 129204361732267) (lf 140200686117023) (lf 132506789404873) (lf 3359063)))) (node (node (node (node (lf 13423149193) (lf 3457383) (lf 13423149193) (lf 13423149193)) (lf 12684992683) (lf 11806208975238511067168) (lf 13355929156955920744490)) (node (node (lf 18143619768341) (lf 128654135607336) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 128107132035209) (lf 131407411994799)) (node (node (lf 1302683) (lf 2031736) (lf 1302683) (lf 1302683)) (lf 94300641436780481776779288) (lf 132505178595529) (lf 1139544861982818492)) (node (lf 127005338427555) (lf 106115557187757) (lf 14698602655) (lf 3211569))) (node (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 5033746499) (lf 68726792478797)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 120410282221763) (lf 1657386792661942320)) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 14698569923) (lf 3416479)) (node (lf 97318121824421) (lf 9298023808194401632412) (lf 6913024067) (lf 3359035))) (node (node (node (lf 29138736029715) (lf 3473789) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672361) (lf 13423386818) (lf 139104396091565)) (node (node (lf 4093878299) (lf 1523770) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835849238) (lf 13758980293) (lf 2007251)) (node (lf 2751766563) (lf 11584825526706189451290) (lf 1794139) (lf 3293455)) (node (lf 8560081976655523119240) (lf 69823216672815) (lf 1612349146651181094) (lf 3178821))) (node (node (node (lf 47832446984211) (lf 119856968712216) (lf 47832446984211) (lf 47832446984211)) (lf 864788446912544936) (lf 127008023044291) (lf 61030076833839)) (node (node (lf 14832607389) (lf 138551351017536) (lf 14832607389) (lf 14832607389)) (lf 35737953558553) (lf 7449731143) (lf 136905574121656)) (node (lf 30239321546787) (lf 68723839311931) (lf 16980353243) (lf 3227941)) (node (lf 129204361715875) (lf 140200551866543) (lf 128108608430249) (lf 3359067)))) (node (node (node (node (lf 1417373) (lf 3441003) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 106115691389089) (lf 1071986469458690250)) (node (node (lf 88520954929301) (lf 139649252048936) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 1044945627757707400) (lf 140203773452463)) (node (node (lf 35736342749209) (lf 126458199326806) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297269) (lf 16174948557) (lf 25636626494)) (node (lf 1035923583082487970) (lf 103916399665309) (lf 1144034166482518174) (lf 3391797))) (node (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 15235326147) (lf 7584194605)) (node (node (lf 50031738740763) (lf 109963377180726) (lf 50031738740763) (lf 50031738740763)) (lf 9002857885867424759972) (lf 129207314768067) (lf 132507057856689)) (node (node (lf 87650737709102135901454371) (lf 131957099724906) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136901614182553) (lf 5839151175) (lf 3383707)) (node (lf 101716705222823) (lf 35738356244535) (lf 15504007331) (lf 3178813))) (node (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 11216124826914795126824) (lf 56629748359235) (lf 1135037413930401964)) (node (node (lf 4093878293) (lf 131953878499386) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 14832771277) (lf 1728691)) (node (lf 3557105701) (lf 103916399648939) (lf 1558295504352788506) (lf 3277077)) (node (lf 1400875) (lf 106115691405495) (lf 128108608413863) (lf 3211591))) (node (node (node (lf 100615582834835) (lf 136349643374616) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 1035945575865442498) (lf 69826438291503)) (node (node (lf 2214846487) (lf 119860189937736) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 16040730831) (lf 208915598770268)) (node (lf 56628540137507) (lf 68723570860077) (lf 16980353229) (lf 3227943)) (node (lf 1053937981860438178) (lf 7084410014100092207262) (lf 136904835670185) (lf 3195229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x254e17982f91149 0x254c45e83051141 0x255e17582bf12ab 0x256645f854d1185) (w 0x22f24adc30f110d 0x64c2f3495d860a 0x2586043854a92bf 0x2a4b1c18d0bcd)) (q (w 0x187a4b2c5330a6a 0x20fa4b3c43f087a 0x1b4c376883110ba 0x25ae39c885492d3) (w 0x1d44014496d8dfe 0x1cbc426875092df 0x6044b8c0030052 0xe1c380497382fe))) (q (q (w 0x1c724bbc63b12eb 0x1b744af497987a2 0xa541ca836a92bf 0x194c328802492f7) (w 0x25fe0a985ca92fb 0x20fc4c0c85d0f51 0x1d0a4c2c2d11307 0xc00e872b1096)) (q (w 0x1cae3958002930f 0x1d124c4c6650bad 0x263600e898b8e62 0x136c012498f8ea2) (w 0x26463108627044a 0x924c9c3a512f9 0x14dc00549958af6 0x1b824ccc539132f)))) (q (q (q (w 0x5f4168499b8b76 0x267e03a82d2933b 0x205a4d0c73b1019 0x26963d789a3905e) (w 0x269e03c807712e5 0x20244d4c8531081 0xfe41fb80309357 0x26be26d870e935b)) (q (w 0x1e0a4d8c6d906d1 0x6b440889b390ba 0x26de26d856a936b 0x206a4dcc24d0061) (w 0x18c4309481b90ba 0x1b9437049bb8b5e 0x26fe3458030937b 0x27062d7862b0c29))) (q (q (w 0x26e24e1c1fb0c4d 0x8a40f349c58a12 0x104c04b82d2938f 0x1e743e587ad055a) (w 0x216c430873f0e72 0x16c400149c98502 0x26ba398c7310e5e 0x190c00e49af89b2)) (q (w 0x16b42e549cb8c82 0x273e42e8810939b 0x2746141837d0555 0x274e37383ab0e21) (w 0x2756149831f05c9 0x1f824d4c9a90f3d 0x11d42f347e1907a 0x276619886f293af))))) (q (q (q (q (w 0x1bd24edc84510c1 0x1cfc3db49dd864a 0x277e19286f28f6f 0x17323bfc83d0efd) (w 0x11842ea49e18b5a 0x210c422882a93c7 0x279e42e885a93cb 0x1e8a4f4c71d107e)) (q (w 0xcd437b49eb9342 0xaba4f7c6e513db 0x27c642088530f3e 0x1e9a4f9c3ad0049) (w 0x216c38e47a78e7a 0x9d421849f58e7e 0xa4c18c82e293ef 0x27ee39b881293f3))) (q (q (w 0x6c24fec3e512f5 0x27fe3d4873f0f06 0x1ca2500c85310a1 0xcec3794a038d12) (w 0x21744184a058bea 0x1e22503c6d30f3a 0xddc38147898e76 0xa4c18f82e29413)) (q (w 0x211c4d185d69417 0x1cfc41386b2941b 0xa6c1714a0f90b6 0x284e1d0836a9423) (w 0x1c7a50ac275085d 0x285e3ce873f10b6 0x286614d839b06d5 0x27ba3b1c84d0ec5)))) (q (q (q (w 0x210c3764a1b8bfe 0x20fc3764a1d8e72 0x1c7450fc85b0e7e 0x288e50f871e9443) (w 0x1f2a512c7391085 0x1bc23e5c7a910ba 0x276c38e4a278bf2 0x1bb433489e89453)) (q (w 0x28ae32b802493d3 0x1c6a516c8531011 0x214c3cf4a2f943e 0x27c64f886ec9463) (w 0x28ce37283310de9 0x1c6a3dfc7bf0725 0x28c43e64a3589e2 0x28e637286f4946f))) (q (q (w 0x11742ea4a3b863e 0x28fe2f686f0947b 0x178a520c2490061 0x64c2f24a4388ea) (w 0x28461ef8a10948b 0x291e2d686690bad 0x1752524c5ad0bb1 0x29363348a4b8b5a)) (q (w 0x28aa527c96b0f41 0x293c3814a2b8caa 0x294e4f3880694a3 0x1c6a3c3c8450f0d) (w 0x1cf43c54a558cfa 0x295e1d587128f17 0xaba52cc0cd06e1 0x294c38d4a5b8502)))))) (q (q (q (q (q (w 0x297e1be835294bb 0x298614a8395057d 0x298e0fd89650dc1 0x1c02532c32d13ed) (w 0x29a61bb8a678c76 0x1f02535c4630ba9 0x20943e347c1909a 0xcdc51c47c78eaa)) (q (w 0x29b64e788069473 0x1bda537c25b0369 0x1fba538c3370dca 0x21143f947ef90ba) (w 0x29ce1e4871e8fe7 0x213a53ac85d100d 0x16ec2f14a7793ce 0xb0407a897c94f3))) (q (q (w 0x1bb253dc7130e22 0x29fe39b8a7d9082 0x16ac540c1750bc9 0x2a161e4871c9507) (w 0x17aa543c19905c9 0x29fc3cf4a8982ea 0x2a2e3318a2e94ff 0xb92546c68b0bc5)) (q (w 0x6240ec4a8f8316 0x1b2c12086c09523 0x27de09889f69527 0x178a4dfc68d137d) (w 0xeac1604a9588e6 0x2a6609880b2952f 0x15f44ca4a9b8672 0x1c3c38883ad132b)))) (q (q (q (w 0x941d78712953b 0x2a7432b8655132a 0x2a8634686c8953f 0x672551c4e308b1) (w 0x2a962f185e70d1a 0x2a32553c00908ee 0xc841704a8d88f2 0x1a340cb85e49553)) (q (w 0x27ce1d789f29557 0x232556c19303b5 0x135c22c404b8096 0x212c3f14aaf887a) (w 0x1c861e187208fc7 0x261a558c9eb0b95 0x2f406084ad0952 0x7840f2855d0ab6))) (q (q (w 0x2ace1c3870283c3 0x1bfa55ac3eb085d 0x1cb43954ab78c62 0x1cb64b688428e57) (w 0xba23a1c7430039 0xdd4155496d8326 0x104a55cc3050506 0x16c1564abb86ea)) (q (w 0x2afe3398a84957b 0xa2560c28105a5 0x2134397498f931e 0x2b0e31585c88e5f) (w 0x28a43d64ac58b5e 0x18c43804ac785a2 0x2b2e0be85d89593 0x2b3603a83bf05a5))))) (q (q (q (q (w 0x1caa567c6310e09 0x113c2e44ad18a52 0x2b5618c843095a7 0x202a56bc6730bad) (w 0x69c359496b92d6 0x2b6e4b58ac895b3 0x118c56ec6730ba9 0x2b8640385ca95bf)) (q (w 0x1b8239ec73d0fa1 0x16bc2e547d18b8a 0x1cdc40485ca95c7 0x20342e547379082) (w 0x15dc389473b8e76 0x2b960cc85ea901b 0xaaa573c6670e35 0x96c3594ae986e6))) (q (q (w 0x112c22e849a95d7 0x2bbe0af82b295db 0x2bc600280070b89 0x1cfe39f88310da5) (w 0x187a579c37506a5 0xc8c0594af58b76 0x211440a4af7810e 0x1eb257dc86115f3)) (q (w 0x2bfe4308afd908a 0x2c061e48a7305a2 0x175c4fdc9fb1065 0x175a581c17d0da6) (w 0x18a42e44b0582fa 0x2c26430871a960f 0x173239cc8150e72 0x29d43d44b0b82be)))) (q (q (q (w 0x2c360af89cc94eb 0x270a587c2810555 0x16d42ea49c38b86 0x57c1554b118cca) (w 0x2c5650e88549627 0x1cb43764b178e06 0x2c6e53b871a9633 0xdaa58eca770e05)) (q (w 0x1aa430f4b1f852a 0x2c8e42e88269643 0x18ec3964b2590b6 0x26cc418472d8dda) (w 0x7fa418c6d30362 0x17ec37849b38292 0x2ca618286ec964f 0xaaa595c37d0e05))) (q (q (w 0x2bfc1694a5194a2 0x2cbe33186c6965b 0x14ea3a9c7530051 0x2b8a29dc0050012) (w 0x118c5254b318c56 0x2cd6417882c9667 0x2cde5268afb0e3d 0x1b4c38d89db1069)) (q (w 0xdaa4edc5ad0cd2 0xef438e4b398092 0x2cf633186209677 0xdc259fc04f019d) (w 0x18ec358461d8c3a 0x1ec63e987b09683 0xbb442a8afd05a5 0x2d0e1e482811566))))))) (q (q (q (q (q (q (w 0x1b825a2c8451015 0x96c35c4b478536 0x2d2e0a989cc9693 0xaaa5a6c9a505a1) (w 0x29b42e44b4f8506 0x10f42614b518baa 0x2d564f582aa96a7 0x17523a7c84b0e9d)) (q (w 0x27ee23186d313f6 0x2d5e2d685af1269 0x2d560af8b551619 0x22ea2cec59d0061) (w 0x1b225acc2830502 0x1ca25adc26b0d22 0x16725aec69107ee 0xbac37a4b5f8b36))) (q (q (w 0x20ce41986d296c3 0x1bc24f6c5fb13d9 0xefc1684b638dc6 0x23c25b2c2f50512) (w 0xb8a5b3c8dd06ee 0x19a5b4c3e90106 0x2dae16182bf01e6 0xed25b6c11d0809)) (q (w 0x925b7c0210046 0xaaa5b8c57f0b02 0x28a440a4b739352 0x100c01584009453) (w 0x8400f865c8803 0x2dd60cc82e88807 0x1c745bbc3c31179 0xf441a94b7992f2)))) (q (q (q (w 0x20542eb4b7b8512 0x64c1704b7d908a 0x173c2d8845096ff 0x212c3ee4b818b96) (w 0x23a41ef88c08fbb 0x196a5c1c30505e6 0x264232cc6590046 0x196e1b8836901d2)) (q (w 0x2e163808a011051 0x16b42eb4b878d66 0x2e2e29086c89713 0x24525c6c527121d) (w 0x16340184b8f8c76 0x1a25c9c08b1723 0x109c5cac3950732 0x11ac28a84a10382))) (q (q (w 0x4c400580b50062 0x21cc03f801116d2 0x24342a6855111f6 0x62c0c78a111726) (w 0x2e5e190829b05c2 0x23ec5ccc5ff0df1 0x10ba5cec54f1737 0x21cc09886f90382)) (q (w 0x63c5c9890d173a 0x20420e0c32105c2 0x18ec5c34b239646 0x2e5c0e08916973f) (w 0x70614d83211422 0x126a5cbc3730e01 0x15444394ba18a1a 0x4454d4ba3921a))))) (q (q (q (q (w 0x24342a888731537 0x4454c4ba5922e 0x2e8622e8ba09533 0x74a5d3c5310dc1) (w 0x175c0a9825102ea 0x20b440b85cb0d66 0x211c429882f1012 0x2432404c5ad1082)) (q (w 0xa8c59c4ba98b1e 0x22a41ca842a9673 0x202437682f30262 0x19a40e088c10c76) (w 0x2a8c27287149013 0x11c4289849b08a6 0x9bc0958031004a 0xe6c214842b04d2))) (q (q (w 0x5040b84bab8022 0x7740ed8395072e 0x245413a85fd0852 0x445d589191012) (w 0x2e6448b890d010a 0x10a2404cba91236 0x1c041288bab86e6 0x2325d6c63b0d66)) (q (w 0xe6c2158b39021a 0x2ebe3348bac9673 0x1c0431485210d95 0x9d42fe842906e6) (w 0x2ce448c8baf122a 0x214c4178851105a 0xbfc3768841108e 0x2ea448d880910e6)))) (q (q (q (w 0x7044608b99122e 0x2ec60a982aa9013 0xda25d9c4e10935 0x202454c4bb5852a) (w 0x2a660fd83689013 0x1c525dbc6730e35 0x1acc3148bb996e2 0xe6c214825104de)) (q (w 0x21444168bad1232 0x21044238853105e 0x230417f86690dda 0x1b2a5ddc8730382) (w 0x9428e87010c52 0xe6c1cc83971232 0x214c214885106e6 0x245442082750bfa))) (q (q (w 0x163c48d8bbb0dda 0x21cc5cc891705fe 0x704460890d1012 0xa43e383dc8a3b) (w 0xc21eec66b0cda 0x152c04287c789fa 0x12840a0819112ca 0x11d400881dd03b6)) (q (w 0x1f1c25048098bee 0xb523e3c011010a 0x258c4b24bbb82ea 0x29e448949638db6) (w 0x16340c88030977b 0x234002817103aa 0x20241ca8397021a 0x20262fb8429085e)))))) (q (q (q (q (q (w 0x2ef633186671779 0x20bc428882d175a 0x1bb4420884710a6 0x21cc59c82ff1232) (w 0x9d413489150f8e 0x70446084751012 0x24442fb858f1236 0x24345cc89170a3a)) (q (w 0x11d42fb89630a96 0x1476486851d1222 0x2e523e3c63b1231 0x214438048098082) (w 0x2e561b98b3990a6 0x24425dfca770e01 0x1b945304bc18cd2 0x52c0a483689787))) (q (q (w 0x2f1e0a18170978b 0x2f2602180e700d1 0x4c405a88090855 0x18ac48948098022) (w 0x2e644048ba49797 0x245a404c51d0a7a 0x2e7428e4ba58aa2 0x2ee61cd8bb8973b)) (q (w 0x20244398b9d1749 0xe6c388451d8a3a 0x18a431d89191013 0x1f6642687d8973b) (w 0x10a40ee83731761 0x2ec60fc8368974b 0x2f36116822b05a1 0x2444489847514f1)))) (q (q (q (w 0x29e633186690cce 0x1e5a5e7c83d0fb5 0x9744c5c01d1316 0x1cbe397800297a3) (w 0x15445d44bd38e82 0x9d42fe8b8a9753 0x198c334891517ab 0x6fc5c5891497af)) (q (w 0x11d42fb85e914f2 0x246c3318bd71222 0x245c19c88731752 0x246a0dfc51d0676) (w 0x21cc5d48a79945e 0xbac19d89170672 0x154448681bf0a3a 0xcec19c891710e6))) (q (q (w 0x17d437c41bf8a3a 0xcec33489110a3b 0x2ea633187291236 0xe641cb84e10049) (w 0x9d436184290d92 0x198c5d489150bf6 0x216c38d4ba98676 0x1ac45ebc82710ba)) (q (w 0x2e143584bd98c76 0x2f6e0788024970b 0x10a4215821f09ce 0xe6c388871317bb) (w 0x2e425f0c6e317bf 0x10a421582690252 0x17242418a4c97c7 0x2154422880b102a))))) (q (q (q (q (w 0x2f645f183730e02 0x18ec2fa89110b5a 0x246c19d8be11232 0x6fc47d8ba90b1e) (w 0x1be25d4c33b0df2 0x2ea448a8bd98bf6 0x12243584ba98676 0x1754408885d104e)) (q (w 0x18ec394866316a2 0x118c2d68be11232 0x21444138bae97c7 0x204c408885310ba) (w 0x118c5f1891b149a 0x17d42fd8911122a 0x2ea448681bf11f6 0x1be419d8be11232))) (q (q (w 0x138436448118676 0xcec37c4ba98d86 0x2f863168700975f 0x1ba44c8835f14c5) (w 0x299a1afc3950732 0x21ca531c85310a2 0x2f960988be38aa6 0x1c04359820b04b9)) (q (w 0x2fa62a6890c97cf 0x1d2e00e88030e95 0x291a5f5c0850061 0x216c376871d0596) (w 0x211442e88151086 0xab2165c82b104e 0xe3c381882781c2 0x16c1c782ac90b7)))) (q (q (q (w 0x2f8e19c8be297db 0x8e611c823705a1 0x10aa5f7c38f0e05 0x6fc47d839517ca) (w 0x74a5f2c811122e 0x540a980751776 0xdcc09882ab10e6 0x2fc61408429085e)) (q (w 0x2fce47d858f17d1 0x246c4088917037e 0x2fde10c81fe97eb 0x24323a7c74f0051) (w 0x1c425fcc54d0b1a 0xd7c4864bfb8dce 0x6fc2148bf10736 0x1ea442088530f3e))) (q (q (w 0xbcc376883f10ba 0x7044608811122e 0x199c48985bb0cc6 0xd7e5fa86691222) (w 0x10ac0948bf90061 0x23ec31d870106e6 0x21044298851037e 0x204448b82f30dda)) (q (w 0xd7c13481c11182 0x25f23d4cbe51152 0x2dc42158715025e 0x9bc3d489190736) (w 0x2fd4333891306be 0x24621afcbe51152 0x2144214839b175a 0x20bc416884110a6)))))))) (q (q (q (q (q (q (q (w 0x22a417986ed108e 0x2304408891717ca 0x272a3d4c35f0382 0x1d44426874510b6) (w 0x1c741eb83d90052 0x24623a8c2f30502 0x143c31487511772 0x94413786b70d66)) (q (w 0x20b4430835f0f52 0x20bc42288510f3e 0x2104423884310a6 0x2f9445482f30dda) (w 0x70446081bf11f6 0xd7e408891717ea 0x198c0ba85c70bad 0x17c436381d31222))) (q (q (w 0xaac5d2862902a6 0x21443cf88170e02 0x21044238853105e 0xa0417986ed0a3e) (w 0x22a448c8025002a 0xe6c1cc83970262 0x10a42178373072a 0x6fc1af891504ea)) (q (w 0x7044608811122e 0xd7e0f983688383 0x143e326864f0049 0x6fc47d8be30381) (w 0x24320dfc811122e 0x45c1b541c18a4e 0x1e7e072842a8ea3 0x1e823d4c8531039)))) (q (q (q (w 0x204615587a1908a 0x2b9a30dc61b0ad5 0x4405a481793ce 0x216e23a8498903b) (w 0x1282410c82f1041 0xaa45e649cb8022 0xe445f38b810502 0x20f43e187970fb6)) (q (w 0x1d143a38825109a 0x1acc105801d0e92 0x18ec37f870101c6 0x16ec34a861e8553) (w 0x13343584745897a 0x214441686ff0552 0x214c417880b0f5a 0x218442f8863108a))) (q (q (w 0x11cc2fb8bbd0e3a 0xaa631d81a50902 0x11e43d6cbe911f5 0x20223edcbbd08e6) (w 0x18a43e388098dc6 0x293424186b08f8f 0x202c40a882d0b92 0x21844318845105e)) (q (w 0x246c33483bd0e3a 0x1f1c2d681bf07ca 0x1aca241c33b1736 0x4c431d843104a2) (w 0xbfc4548873072a 0x211442186ed1706 0xef438e82cb10c2 0x246c33483df1182))))) (q (q (q (q (w 0x2982165c1bf07ca 0x22a43738b9d12fe 0x202c42186ed1706 0x16b438e8861108a) (w 0x19a41de82cb1232 0x6fc1f2891b122a 0xbac51042cb9222 0xef424189170596)) (q (w 0xf9448d89150cd2 0x10c2165c911037e 0xcec5ec44838256 0xe540988a648f8f) (w 0xbfc45488731017 0x6fc1ef88c11706 0x20b6430871e902b 0x288a421c843108a))) (q (q (w 0xef43e38917102a 0xb2c0df83e51236 0x2056592871c8597 0x29ea28ec51d0595) (w 0x92428c2950dce 0x100c273897f82d2 0x2144388871314c2 0x23ea428c39b0dce)) (q (w 0x102c1a582a917f2 0xf841f18031077a 0x246448b83df1182 0xb2c0df83e51236) (w 0x29ee09885a88553 0x288a5c1c4790bd5 0x214445482f3077a 0x246c28e89170552)))) (q (q (q (w 0x6fc1ef88c107ca 0x141c2f542a9922a 0x244c2dd87db038a 0x288448b86630cce) (w 0xaa4175833b122e 0xf841f18031077a 0xb2c0df83e51236 0x146436442a9922a)) (q (w 0xaa413a89bf0be2 0xf841f180310596 0x144c24d41bf837e 0xb2e01183ba8553) (w 0x9ea289c29b16fd 0x58c2e5451d8426 0x2d4a3edc6cf0516 0x80c4e3485189ae))) (q (q (w 0x2d4e1988bc2938f 0x2aaa5cdc215178d 0x1b944f64aab8b7e 0x284e14a8a1293db) (w 0x2dd25b4c32316d1 0x1b9c52b4b75853a 0x2e7619f8b9894af 0xf725a8c5ad16a1)) (q (w 0xbc44e443dd8cd2 0x1cce39980029393 0x72001c7350005 0x1d1c00e47358e92) (w 0x763a6801c8e8f 0xa23a4c7550051 0x1d6401f40298eae 0x4263b38108807f)))))) (q (q (q (q (q (w 0x4fa3a6c76d027d 0x1dbc09f47558ee2 0x10e63ea8438827f 0x1b4a3abc8370da5) (w 0x20e43694759906a 0x1b4e41d86d28ecf 0x1ff221cc82f0871 0x201401f476d900a)) (q (w 0x4264028108807f 0x1d523b7c7d30f79 0x21743fb47558fa6 0x1d3642e874c8ee3) (w 0x1fe23dcc8530f71 0x214c09f47bd90a6 0x1f4e4298832827f 0x1e323acc8450eb1))) (q (q (w 0x212c3e2478d9096 0x1d6e426875a8f8b 0x1e3a3bac84d0ee9 0x21343f2478f909a) (w 0x1f9642687fe8fab 0x1d823aec83d0eb9 0x20f43bb4761907a 0x1cce41e87328eef)) (q (w 0x1cd2001c8250005 0x20943a44735904a 0x1f9e40187e68e93 0x1dea014c8030051) (w 0x1f2400e477b8f92 0x147611d851c803b 0x2a9a3e4c3df1431 0xa043ed47f78b7a)))) (q (q (q (w 0x1fe60ae89cc8fb7 0x5f416887cb0821 0x1f2e14483bf05ea 0x189a0b5c21502d5) (w 0x11223fec61f0432 0xbd420847ff897e 0xc045894803877e 0x17cc37b48058506)) (q (w 0xb04110816c904b 0x57c4e8482f8586 0x21ac19588a09067 0x5ae0a1816a906b) (w 0x20de30f87fd0cc1 0x33a2a0c54105a9 0x293c38048398042 0x20ee1be863b1066))) (q (q (w 0x228241ec08905c5 0xbd443648459066 0xbdc434484b861a 0x5b2425c84b110e) (w 0x213616082c7052e 0xa5c3708147057d 0x21762de85e290a7 0x23a50cc11b0125)) (q (w 0xf4438f4aa78236 0x18ec318893e9627 0x2eb62d785c8974b 0x2ee64698a731175) (w 0x2d5c5dec6310b91 0x2f1e5d689449787 0x184a5e6c117019d 0x2b9c4644be38cca))))) (q (q (q (q (w 0x25125f2cb131196 0x2f1e5e38be78c62 0x2dde38f8b1316ed 0x2fa61e183d11179) (w 0x2b5a5bbcb771771 0x141c23f4ad78b6a 0x2fc608d80909773 0x7f25fac5ef0bc5)) (q (w 0x140c3fec6270ffa 0x143c30f4bf9805e 0x7ec287862097fb 0x30060cb85ea97ff) (w 0x300e123824b02a1 0x21a2602c6311191 0x21b2603c2ff05fa 0x301e60388870626))) (q (q (w 0x1282604c1fb0cb5 0x188a605c4fd0a0e 0xa241684c0d83de 0x20161ba8804981f) (w 0x304644282f3110d 0x304417e83091141 0x2292609c6ed1823 0x221260ac88b0612)) (q (w 0x305660a830f060a 0x25ba60bc5b312e1 0x285c4024c198ec6 0x16c460b4a178786) (w 0x306e2d687d2982f 0x1f4c60ec5ad1221 0x1394271870e983f 0x217a610c9af0892)))) (q (q (q (w 0xcf437a4c238fa6 0x1d863b08752984b 0x1c4c613c3af12f9 0x13d44b74c298e1e) (w 0x30b631a87f89857 0x1f2a061cc190185 0x27cc38847cb84b6 0x17cc3784c1992fa)) (q (w 0x30c601d855e985f 0x261a619c75d0e8d 0xcac37a4c358182 0x30e62f686f2986f) (w 0x30ee115898b04c1 0xe02e80030ebd 0x30ee0d88c3b0369 0x263a61ec3090dd9))) (q (q (w 0xb4a61fc3d507a6 0xc042084c4187a2 0xf444ce4c4384b6 0x5f457f8c0e988b) (w 0x2bfe58983d105de 0x1d0a623c73d10cd 0x5f456b4c498fc6 0xde40ad82aa9897)) (q (w 0x313604382e282b7 0x251a627c25b0821 0x28ba628c89b1886 0x5e44b84c538ce6) (w 0x14b43e94c5582f6 0x31661ea871e98af 0x1bb209fc1e5027d 0x744114c5b982a))))))) (q (q (q (q (q (q (w 0x13444c646498c92 0x288a268c5cd12de 0x1cca411c3c3061e 0xde461d4c5d8a5e) (w 0x1e843c38b4f06f6 0x30ee22e8a4c86f3 0x56a62fc66912f1 0x3186184815b8506)) (q (w 0x178a631c66712f1 0x140c4284c658d02 0x31a64be871098cf 0x30a42bd857d1831) (w 0x31ae57189129833 0x2d3a636c15f0b9d 0x134253fc15f14fe 0x57c2d68b0d0cfe))) (q (q (w 0x31be0cb803089a3 0x7a41ab80370189 0x10b2638c7630f1e 0x19a44774c738222) (w 0x8e43b0807a98eb 0x2dc1a9407b85a6 0x8bc11b81ac8ec3 0x31de23c8030845f)) (q (w 0x21c63cc4750a95 0x2b8639f8ae098f7 0x31f647c83bf11a1 0x1c7a63fc6e31849) (w 0x5240fe4c8190be 0x1cc62d987309907 0x22ca642c5ef1485 0x22ba643c8b10cce)))) (q (q (q (w 0x1d5a644c8b30cd2 0xc2453f4c8b9346 0x1d643088356991b 0x31c402e8039006e) (w 0x18463a4896f0ebe 0x1b2a638c5ed0df1 0x402e4c8f84e6 0x18463a486110ebe)) (q (w 0x2002648cc3300b9 0x312400c5730e6a 0x245201dc1030076 0x1d62081c9110cd2) (w 0x3041a784f5182e 0x213c3b8855d0ab6 0x26143764c9390aa 0x191c380498582fa))) (q (q (w 0xc264bc37f192b 0xa246204c9987ce 0x1fe632387f89883 0x326e1ea83d312dd) (w 0xdfc380820706a1 0x32760ef8620840f 0x2af6141837b1579 0x327e141837b104d)) (q (w 0x5f43768983181d 0x328e0ca82e09943 0x17aa652c15f0361 0x1d243b54ca78336) (w 0x32a608b856a8e93 0x157a655c4b10abd 0x1572265c55d0996 0x170c3704cad817a))))) (q (q (q (q (w 0x7a2658c29d195f 0xa7c3704cb38f1a 0x2f342b54cb58a72 0x32e61e1871e996f) (w 0x310a65dc5ad0eb1 0x2a621c3c306ea 0x11a265ec29f053a 0xdf45334cbf8fbe)) (q (w 0x33065008c8094cf 0x217a527ca4f0559 0xab2531c71f14c6 0x1d240914cc38f42) (w 0x33161ba8a7e8e93 0x2e02646c37d1919 0x1f644c68cc782ba 0x10f426b84549993))) (q (q (w 0x16e40bc85d69997 0x333e0be8c0e999b 0x273264cc3e91931 0x2b66523863b15b2) (w 0xdfe1bf86430e01 0x1cc2321c29d1945 0x18f415785cb00ae 0xdd46284ca382be)) (q (w 0x328c61f4c5191ea 0x33144794c9b9936 0x1c5a651c9470612 0xf0c4744cc58c52) (w 0x334e1ba8c4e99a3 0x3356424873d11d2 0x3354376880511e9 0x3142651cca319a2)))) (q (q (q (w 0xc0447a4c518dda 0x1f346284cd58612 0x31463d38a311092 0x334c623cc470e3d) (w 0x164463b4cd38786 0xa0c0ad8c9a99af 0x1c6c3378307157a 0x28b451889e70e3e)) (q (w 0xc1c3768841107e 0xdcc215415b922e 0x2304098832314fe 0x2c4c1de830910e6) (w 0x1bb441f89e70e3e 0x743f64a7f8612 0x29fc48b4abd8a22 0x1f4a0adc91502b6))) (q (q (w 0x8ac1304a7f8b6a 0x3c64dc1b50362 0x336e333871c99b3 0x31a466ec3ad16e1) (w 0x130441b4cdf9852 0x328c6688c5099c3 0x2bda0adc15b19aa 0x19c438e4af78262)) (q (w 0x26843ab4c5187a6 0x33465298ae69947 0x16445c84ce3958a 0x30a42c08cde99cb) (w 0x56e0ad888e9853 0x24dc57f89dd1195 0x27745f24aff985e 0xde422785cc99bf)))))) (q (q (q (q (q (w 0x21845a2815f0b5e 0xc1c006832517ca 0x24fc612887d0dea 0x1b8c57f89051852) (w 0x24d21bcc40b1292 0x241638d8ae70cd2 0x2cc257fc6e31851 0x2bfc4898b3182be)) (q (w 0x2bfc66f8861168a 0x56c1bc89190dc6 0xde650b88f282b7 0xde4474830119a5) (w 0x31a42c0871286f3 0x56e0ad8378942f 0x27021bcc373169d 0xd36403834d1036))) (q (q (w 0x2bfe4308b451661 0x334e3d189a11661 0x223a66fc2250769 0x2f402e415b82b6) (w 0x1dc42ad4ce78182 0x15c461f4ce9909e 0x87413c4ceb8ade 0x6ba676c42b047a)) (q (w 0x95c22886b90916 0x1640c386110036 0x1d4c3ec87310efe 0xa0c158878712de) (w 0x16c42d98c6d0f42 0x1665a2815f0b96 0x324c67384cf1955 0x25bc02c875b0faa)))) (q (q (q (w 0x1dc43db8857166a 0x1e8414182b1109e 0x172c2d886cd18da 0x18ec42a8b4502be) (w 0xf4c1e883d506fa 0x19a4573883b060e 0x213c4f3871b0cde 0x2454531891514ce)) (q (w 0x364400405986fa 0xf4e4fa884e835f 0x7a202cc05902b5 0xab20adc137040a) (w 0x16444742059352 0x1d6e13986c68c23 0x31aa3ecc51f0b51 0x1bd24d4c6290c96))) (q (q (w 0x2492531c5a90842 0x1792635c5530a9e 0x4c405a4c938d02 0x1ff636e87fc9957) (w 0x261a4c4c5b51311 0x17343228647089a 0x15c36782850b96 0x2d1415982ab00b6)) (q (w 0x339e1c383030f42 0x33be02b82870559 0x33c60c9832903b1 0x33ce2de85bf0015) (w 0x298267ac1130119 0x25d40b14a61865e 0x1d2c3cb877904ba 0x133c11580e3131a))))) (q (q (q (q (w 0x1c04359820d026a 0x17245238ad90dfe 0x2be45008b35139a 0x218442f8863168a) (w 0x1c6c33485ad0c76 0xa143e947798cd2 0xe3464a47978b66 0x31962dd8c6495b3)) (q (w 0xda264acca30b91 0x4440994cf787ea 0x1c845928aea99f3 0x33ee36782aa964b) (w 0x2d143d08cfd8b96 0xe242668abc99ff 0x2af638086ff0716 0x33262888cc90fd5))) (q (q (w 0x328e2d78ca31661 0x2bac680ca2d1051 0x16bc33385c91a07 0xc040af8cfe9a0b) (w 0x9145fb4d07870e 0x79a684cb1f06de 0x1f2a118c2310272 0x41c1ee4d0b86ee)) (q (w 0x26042eb82d505a2 0x5f44038387139e 0xa042d68b0d16aa 0xdac10b837087bb) (w 0x343e3e987aa9a1b 0x344642a8b450b91 0x11fa689c5210b51 0x14842504d158876)))) (q (q (q (w 0xefc68782d29a2f 0xec41d980249a33 0x119423389709a37 0x347e2fc84a29a3b) (w 0x3486010801f0cbd 0x1c1a571c16115c5 0x1bd2383c6470712 0x1a543fe4d238db2)) (q (w 0x349639f884e8ffb 0x11ea693c5ff0ded 0x17942f58d298be6 0x33fc3e784109a57) (w 0x200a696c15f04b6 0x21543804d2f84b6 0x34ce36c86f09a63 0x1bd269ac25b0359))) (q (q (w 0x16cc3954d37867e 0x1dcc0b14d398b62 0x2ae08c80aa8ee7 0x34ee08e811706d9) (w 0x57c39bc7370dd9 0x34fe09884309a7b 0x18826a0c3c905a1 0x8e438e4d4383f2)) (q (w 0xf9c1734d4587ae 0x8e43594d47831e 0x90413c423984aa 0x19942da8b029a93) (w 0x35361ca83689a97 0x1bb26a7c39b06d1 0x28360be82fd141a 0x1f4a6a8c73f107d))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c1c84d538b56 0x1ec416a4d558e6a 0x10d621a84ae8f63 0x106c16244af89ea) (w 0xe4c39a87c289eb 0xf6403882d28727 0x355e26786fe8f87 0x1c7a6acc64518da)) (q (w 0x19e43a74d5b87b2 0x357e0ce85ea9abb 0xd026b0c5f90df1 0x17d437b4d638bf6) (w 0xbb41df8aba9acb 0xf1c03c82d29577 0x101a6b3c28105da 0x1b40564d69849a))) (q (q (w 0x35b60fc83709ad7 0xe0c15582090821 0x35c61d082c49adf 0x104201ac035130d) (w 0x4d41554d738456 0x8d46b94d758276 0x35de50087cc9ae7 0x2e1a6bcc4110e02)) (q (w 0x204a6bdc25b070e 0x16ac2eb8369172a 0x35f6124819e972b 0x35fe19180871421) (w 0x1c7a13dc23f04f5 0x142c30f41018202 0x33c62fa8cf09b03 0x1b026c1c3f50e51)))) (q (q (q (w 0x16c42e64d858a32 0x19cc38e4d87889a 0x362e04582e89b13 0x2d526c6c5710e05) (w 0x29126c7c3750506 0x44c0474d918be2 0x191c1c487009b27 0x16ec34b8d429b2b)) (q (w 0x2f661948bd89a87 0xaba6cbc32105cd 0x144a6ccc159050a 0x261a289c32107be) (w 0x175a4c3c15d02ae 0x17aa6cdc17b045e 0xcd40b64d9d8b76 0x1bb26cfc2c1058a))) (q (q (w 0x2dce179828116e6 0x3426d0c16d057d 0x3b42164da381d6 0x369e10a81fc9b4b) (w 0x33a6d4c6630bd5 0xbbc1ee4dab81d2 0x3dc075836c87bb 0x36be12c898e9b5b)) (q (w 0x36c6161804716d5 0x333e48f8ccf11b1 0xb4c0be807510f1 0x22c26d9cccf05a2) (w 0xbb41684db58cca 0x1345534db78502 0xb443318a889b73 0x2b12544c3d112f2))))) (q (q (q (q (w 0x33ea6ddc6ed1356 0x1b6415e4dbd8b8e 0xa6400542bd858e 0xfb439442c7852e) (w 0x1d0a6e0c69f1b7f 0xdf41c683db0f8a 0x1f163228ad287b7 0x17326e1c1910bc9)) (q (w 0x33ee5a287a119f6 0x37164be83b30e25 0x1c4c38783a51455 0x41406c80c29b8f) (w 0x1c42061c55f0ab6 0x16045b88a2b0746 0x1a346724dc99b8e 0x1b126e6c85d1b97))) (q (q (w 0x373e34685e9047a 0x33926e8c5910061 0x373422c84e51b9e 0x14842f7847510b6) (w 0x373e07280d09b9b 0x9262ec52d18b9 0x1aca6e9c4e701ee 0x279612d86ed13ca)) (q (w 0x4a6eac5c70fa5 0x1d0a6ebc335066e 0x1bfc38186410702 0x27be2fa89ee9bb3) (w 0xa846edc2a30015 0x377e11280249bbb 0x37861ce839f0049 0xb0c15f80f31bbd)))) (q (q (q (w 0x378e0fd86249bbf 0xb8a6f2c00700cd 0x10426bec2e51afa 0x23726f3c8670e7a) (w 0x37a645d88e51896 0x184a2a0c6d10a81 0xe845da4deb8c56 0x1bce19486f29bdb)) (q (w 0x2ac44024def8bf6 0x9d43614ab182be 0x37ce1bb88ba9be3 0x37d614a8293117a) (w 0x3940b681b7084d 0xb841b4836b0292 0x7c1ef8319057a 0x37dc073897a9bef))) (q (q (w 0x34542514df787be 0x1040494d158942 0x1c7a6fcc0b50166 0x37ee2938c239846) (w 0x37f63e987ab133d 0x15aa6ffc2ef16a9 0x10fc22c4e01819a 0x268442b89769c07)) (q (w 0x156c306871a9c0b 0x38262b786fe9c0f 0xdba705c6310b95 0x7141714e0d819a) (w 0xdcc20841c585d2 0x383e31486af0e2e 0x3846161804116d5 0x33161d086e71989)))))) (q (q (q (q (q (w 0x1c02709c0670589 0xc345374e1586ee 0xc845bf4a6f801a 0x19c41eb871c9c2f) (w 0x25d4683885487af 0x386629b86e09a0f 0x36ba6b5c0551ad5 0xbe416b425584aa)) (q (w 0x386e2b7898c9b5f 0x104a70ec2950dc1 0xbe45104e1f81ba 0x192c3874a218792) (w 0x2df60be8b7c9c43 0x2056333881515d5 0x16b40be8a290bad 0x1d0a712c3c91c47))) (q (q (w 0xc3c3764e278c7e 0x38ae0a0816c9c53 0x23a716c153057d 0x5cc0a84e2f8656) (w 0x38ce1e6871e9c63 0x116271ac20b04bd 0x2c7438e4e378876 0x27fe4ff82d49c73)) (q (w 0x38ee23a85ef18c9 0x19fc38e82351711 0x38fe1f58aa89c7b 0x172a720c6e30e1d) (w 0xb5209ac5b3026a 0xcd437a4e438502 0x1064116825e9c8b 0xcec37a425f8826)))) (q (q (q (w 0xf7631d83dc8833 0xb82723c00500d1 0x1dc16a4e498316 0x28f651e849a9c97) (w 0x393637383a10e2d 0x34ba727c14302d9 0x34be1bb8e151aee 0x6723d8c7b11031)) (q (w 0xf246db414b8296 0x39461be87009aef 0x29ca729c3330585 0x1c0674e559392) (w 0x38440028d7c9caf 0xb9272cc29316d6 0x396e1498087063a 0x397614d83f505c1))) (q (q (w 0xaac159828700b9 0x2c3e1768b0e8567 0xf446074e5f870e 0x398e1cd87129cc3) (w 0xc26c9c0491b25 0x12467a4a95952a 0x369e0a18da699eb 0x33da641c2431905)) (q (w 0xc846a34cf78536 0x36763498d9c9a8f 0x30026f1c5c31bc5 0x1b944ec4c018b7e) (w 0x2b762da8adc93b3 0x363a5fcc50b17f1 0x16bc6f54d8f8602 0x34f61848d3c9bd7))))) (q (q (q (q (w 0x34b26cfc6e51b3d 0xe3c1ed4d2d8602 0x1a8401786a287b7 0x1a8e07380248d43) (w 0x2b8a41ec29f1079 0x182c5e14ae38c6a 0x34163158d049787 0xf6a02cc1a500b1)) (q (w 0xa2454443db870e 0x399612580309513 0x772733c01103b5 0x4644e24e698022) (w 0x128426e84589cd7 0x39be23f8e6d893e 0x1ca2738c6e31231 0x39d61fd8e738d36))) (q (q (w 0x39de1b88149033d 0x3cc1dd4e798652 0x1b540fc865a9cf7 0x63c1704e7d8db2) (w 0x2c466458b109cff 0x322e4598db5115d 0x33a6dac5ad0b91 0x18ec46f4e818092)) (q (w 0x3a1631d88f29d07 0x2222422c845110d 0x349437f4e8782be 0x228c14488a09a4b) (w 0x3a2e2fc84989d13 0x17925dec5af1779 0xc941704e8d9a52 0x3a463398e249d1f)))) (q (q (q (w 0x3854749ca771971 0x3a5e37288a89d2b 0x2d46231867316a1 0x3a6638f81070a85) (w 0x290209ec13d03d1 0x17942f18e9b8a0e 0x2ada74ec11d0daa 0x217c3924e9f9636)) (q (w 0x1792751c7d31d43 0x6340ec4ea58336 0x1c8453b8e149d4f 0x3aa62f68e9c94ef) (w 0x1b1a554c18f1551 0x3aae2d2812f0a1e 0x1b6408d811d05c5 0x3abe3bc88b29d5b))) (q (q (w 0x2a758cb350d65 0xcfc40e4eb380fa 0x3ade4f987149d6b 0xc275cc2730861) (w 0xfbe1f78ebb87da 0x1b2a75ec0110935 0x4e46594ebf8bfa 0x36431687431ae6)) (q (w 0x303c1a9835109a6 0xa245048e1506fe 0x21043dc8a0106ee 0x212439e883f1302) (w 0x1ddc3ed82388273 0x32ce3a187470e9e 0xff46b9c3fb0061 0x1bb42d78d5087fb))))))) (q (q (q (q (q (q (w 0x3b0658a8e149aa3 0x22c2733c5fd1ccd 0x3241b74ec38ce6 0x3a02763c6d91d8b) (w 0x1c0474e818226 0x2a765c47b1d93 0x17dc4eb4ecd8542 0x3b3e2fa85e493af)) (q (w 0x3b4628084410981 0x31a26e2cdc50e1d 0x3b4e2bd857d1a36 0x188c2e1824503f9) (w 0x91c0fe4ed58c3e 0x2e2276bc6250c3e 0x20ba76cc72315f6 0x144ea831f0082))) (q (q (w 0x92c0ce4edb853e 0x37c3a787be9dbb 0x13dc083820b081a 0x366c0d682ab055e) (w 0x2e242ec82d105aa 0x273c4c0878b0f4e 0x57c2e68807101e 0x82e177817d0b5a)) (q (w 0x1792206c11d0ea1 0x13de17285e71cd6 0xaf23a8c97d0c41 0x1bb23dfc2250446) (w 0x2fc209cc2f90272 0xf244794bf18a92 0x39941744d9b9296 0x88c1624e6b8e52)))) (q (q (q (w 0x3b8668d87111dbf 0x5c2771c0e901a1 0x16bc7054ee58442 0xa0c18289689c17) (w 0x1a2c23985e89dcf 0x3240124ee98bde 0x3bae1b4836b03e6 0xdbc1b481151b45)) (q (w 0x91c34280309b47 0x2a776c61f0c4a 0x3bb677685c10b86 0x1a14777c6870061) (w 0x3bce1ef82e09de3 0x3bd61d283a30049 0x3bde1cc83970049 0x25a277cc69f0e51))) (q (q (w 0x28945944efb8b6a 0x3bfe36b870e9dfb 0x1b5c0b383b10589 0x3bf443041678dbe) (w 0x4742c98eba9dfb 0xc2780c7291d77 0xefc09c4f0383ee 0x33ac3a78dd88273)) (q (w 0x1c6a675c3d506fe 0x31444218ceb0cde 0x210441f8a0113ce 0x20142d68a0699d7) (w 0x376632a8d1a940f 0x2b5a782c7130e1e 0x20ca39cc6730e72 0x1b824f5cb3113d6))))) (q (q (q (q (w 0x134c01a4ad78dc6 0x35bc1568d7501c2 0xb441698ab312ea 0x1e8457e8a010e7a) (w 0x1c74430885f10ce 0xd61c382ed0502 0x22f267cccf90b51 0x21b2783c31105fe)) (q (w 0x3c1e783886f05f2 0xd7a379c5ff0de5 0xca4009435f8746 0x28dc1554f098656) (w 0x1441b74a378822 0x1b7c38882191b46 0xd2785c3a30dae 0xd61e485d30b6e))) (q (q (w 0x922e9c4e50049 0x29021d4c3a9074e 0x31345b48f0d8b1a 0xb92787c2931cb6) (w 0x1941604f118326 0x1ca434780309e27 0x19ec6ae468f96ba 0x187c0a781fc8cf7)) (q (w 0x9bc5ed4d5d8c46 0x2f6e19d84290856 0xa8413c864b03fd 0x3ac6d6836b0476) (w 0x36b6273821f004a 0x42c151857701a1 0x9410c836d06d2 0x139c6d6842d01e2)))) (q (q (q (w 0x3c5613586c49b5b 0x2a5a78bc16d0579 0x1a7c0184a978dce 0x13ec23d469d8d3a) (w 0x3c662fb85e889f7 0x2a5278dc21b04f1 0x5b278ec5e50336 0x2dac0338f1f803e)) (q (w 0xa4c18d8e7e96d7 0x3c8e07a80669e43 0x3c42758c62d1d61 0x4ca792c2930636) (w 0x96c5c34f2781de 0xa4c18d8b7e9e53 0x3cb63bb87469e57 0x1b24360821f04ed))) (q (q (w 0x1a5c34a80309e5f 0x142c08e89b89e63 0x18ac68185ca9e67 0x3cde11f86c69e6b) (w 0x33ca79cc4f71c2d 0x148c2d44f3b8112 0xc842f88f388a47 0xf7c1b54f3d8326)) (q (w 0x3d0623b85ea9e7f 0x3d0e1f483e718ed 0x3d161f883f30061 0x2a7a3c3870825) (w 0x20c1734f4988ee 0x3d3613481d29e97 0x257e2fb846f12bd 0x1ca27a7c18f05cd)))))) (q (q (q (q (q (w 0xc8c1734f518d22 0x35cc3944f53810e 0x2cc43158d029ae7 0x3d5e03f83489eab) (w 0x3c627acc2490339 0x2f461a4f1988ea 0x3d6e0b482bc986b 0x3d7636a86dd0585)) (q (w 0x2c561828b1512ed 0x3c4a753c1651d4d 0x35c2789c0250752 0x2fea6b8c6e7052a) (w 0x76a7afc3b10cae 0x10ba7b0c2750be2 0x3d961348f6387ce 0x16a2588c5b51621))) (q (q (w 0xdc27b3c4dd09c6 0xc040d84f698546 0x8c1dc4f6b82be 0x1240494f6d8042) (w 0x9242034f6f8226 0x3b166f08ec49ee3 0xa54310864d0a1e 0x324079836e9ee7)) (q (w 0x3dde598888e9eeb 0x246c4898ce31229 0x254467189429ef3 0xccc0334f7b9292) (w 0x17227bec2bf058a 0x220a7bfc71f14a6 0x3e06494890b0a9e 0x23427c1c5bf0dc1)))) (q (q (q (w 0x227c49e88b907ba 0x22dc140820a9f0b 0x82e49d889d119e 0x227c5f38d3d1171) (w 0x2f1a7c3c951129e 0x294c5e149ab9356 0x250449c894d1b12 0x25045de894c94a7)) (q (w 0x22c40af88969f13 0x2d5c7c5c5cd1786 0x250c56f893a9f1b 0x2be47c68909124e) (w 0xafa56fc861168a 0x16d45064f8d8632 0x16d42eb4f8f8cca 0x2cc07680689f23))) (q (q (w 0x31b44444f938162 0x250a636cba51ca2 0xa0c52f4f95958a 0x3e5e5d285c894bf) (w 0x3e5c7cacf951291 0x3e6607380ce9f2f 0x9142b586df02a1 0x140188a41019e)) (q (w 0x2422b4f9b823a 0x1c7c376894e9f3b 0x201c4d089e7108e 0x23e4714894e9f3f) (w 0x279c423871f113e 0x2d5c2e688071342 0x3e8e529894e9f43 0x201c4f3871f1235))))) (q (q (q (q (w 0x3e9e5ab8fa58b9a 0x2e7a7d4c153077a 0x3eae12d866506ee 0x23944a288f91296) (w 0x3eb644f8951127a 0x187c2c48c011f51 0x847cd8031049a 0x112c22c8aaf023a)) (q (w 0x161c7ce848f0012 0x93412286209f37 0x2abc0108cb69f3b 0x147cd86db08b2) (w 0x38a447c4cb78012 0x211c38f8f9b913e 0x173440389a113ce 0x38927d4cfa316ae))) (q (q (w 0x2454488888f0cce 0x3ebe48988c111d2 0x5f440389cf1311 0x25144a588d1178e) (w 0x3ec644f8951127a 0x24dc49a8d0511dd 0x26ac7cd4d05912a 0xbac15f49ab92a2)) (q (w 0x289460986ed1f37 0xd744d5871f10c2 0x54436a86db0ad6 0x3e8c1508fa102a6) (w 0x36ea7d0c3bd1bc6 0x23e44a588d105f2 0x54c7d24dbb928a 0x289437682eb03a6)))) (q (q (q (w 0x17f46dd871f10c2 0x2d5c1de8fa31f42 0xd742b54dbb9bc6 0x3e8636a86db0e2e) (w 0x3de2783cf070dd9 0x3e840a881730bfa 0x378c1508dbb1c9a 0xfdc1f081f51482)) (q (w 0x47401883f1047e 0x250c31589489b77 0x2d147cb4fa5974a 0x2d5c7d8871f10c2) (w 0x39347d08e309f2f 0x36ec2ff85f91f2e 0x7d41fb83f11802 0x47479980311482))) (q (q (w 0x8c6f18495091e 0x112c22c8aaf08ae 0xa842c38009077a 0x7d40a84cb7996e) (w 0x38c615082491b77 0x3e86485854d1251 0x3ec27d9c1311bf1 0x21fa7d6cfad07ce)) (q (w 0x3ec648389250a9e 0x22ec4648fab110d 0xbe450f4fab917a 0xbbc1c38b549f6b) (w 0x24f447c8be70502 0x3ede45c88d1113e 0x252c47c8e05178d 0x38165d28f7f1172)))))))) (q (q (q (q (q (q (q (w 0x123e247843b08ad 0xede0108023076d 0x116a7dcc4dd0d8d 0x20e27ddc49309ba) (w 0x20e622b845b000e 0x1c027decbc712a1 0x2b0c4a44fbf974a 0x107c2d44ac39286)) (q (w 0x23c7cc80b4883f 0x3eec3634fc18092 0x38127e1c23f049a 0xc7430185eb0b56) (w 0x3a0402180b1064e 0x16a40728133019e 0x123c1de844b1ef6 0x15ac41c84951f76))) (q (q (w 0x3f027e2c401155e 0x3b6c160808f013e 0xdcc6fa831f13aa 0x31b47df8e051d2e) (w 0x217c5a28a011586 0x1614164871f10c2 0x17cc2ff8b571f5a 0xef422584011f8a)) (q (w 0x20e424a8249049a 0x26642b585890056 0x3dfc7c34401955e 0x31b427a882e98db) (w 0x2c011804302da 0x1b5436e85bd1c06 0x13d61de844b0b56 0x17aa636c0431f31)))) (q (q (q (w 0x924126848f09ea 0x17dc2258f7b174a 0x74a27ac02b1072 0x13d43018fa702a6) (w 0x3eec1de844b083e 0x20e424a823f0492 0x17fc7cb441f8056 0x10041f3841f0be6)) (q (w 0xef42258fc30b12 0x32dc4cc856b1072 0x1162200c02b155e 0x1b9c5b780e91cae) (w 0xfb420fc70f0e2a 0x2b144a544f58056 0x1b1c7bc4ac5928a 0x37d67dd844b174b))) (q (q (w 0x100427a823f049a 0x2abc65b89990ad6 0x13d64cc856a8803 0x474702c5870061) (w 0x3dfe1498a969caf 0x3e22200c4011cad 0x1c7c4308a250dda 0x25727c4cf9f1f7a)) (q (w 0xbb447a495d92a6 0x37d24aec95d119a 0x100412683f7047e 0x37d60be89888803) (w 0x2a200c4011cad 0x26642b58e57819a 0x357e2fa8d5e9f2f 0x34b27ccc3330581))))) (q (q (q (q (w 0x19cc49d4d2d870e 0x3e9e024808e9f3f 0x3eb6475854d11cd 0x2d427e0c3290de9) (w 0x241c49289390c62 0x22ba5a8c941129a 0x3a1c4514ec39d86 0x3f0e14982c29d0f)) (q (w 0x253a7e2cf490a95 0x242e494890b0a9a 0x2bca7e3c02f07fd 0x153c4394af38506) (w 0x24347e5c8fb1f93 0x2514316894a9f9b 0x118c57d8adc9f9f 0x241c49289391b12))) (q (q (w 0xb127e8c94f1282 0x333c4484fd38752 0x16445b4ccf9186 0x1664718951113a) (w 0x2222643cc871171 0x152a6f4c8db1bd2 0x14e47004fd58082 0x3f5e57d8d889c03)) (q (w 0x3f661268c0d1da9 0x142c70180231da9 0x4747ec803117f2 0xa0c1024e03955e) (w 0x380c2004ed58dda 0x259c0054e03996e 0xd942b54fd9849a 0xd9630f86230db6)))) (q (q (q (w 0xd947edc50b0061 0x2abc08e8e011fb2 0xd967018401196e 0x252a200c2f90dd9) (w 0x9345d24cb79f0a 0xa2464a4ba5847e 0x4745d28e049c07 0x2e967dd844b0b12)) (q (w 0x3cda7ecc02f0811 0x328444e4f37849a 0x238c467893b129a 0x305442588f49943) (w 0x3f76029800a9097 0x3f7e1be83771149 0xafa7f0c2891a95 0x5440054fe3863a))) (q (q (w 0x3f9e18d8fc29fcb 0xb127ecc02d1fb1 0x24427f4c0f501ee 0xc740334d899b12) (w 0x246a7f5c2c5057e 0x22a26c4c9131b12 0x235c48d8fed8c22 0x3fc62bc80249fdf)) (q (w 0xc24c2c2fd1309 0x2a8c1b24ff38232 0x3fd6150816e86cb 0x11527fbcddd0dc1) (w 0x29b462544558bfa 0x3fe60f9862494db 0x3e744b3811d1fb5 0xd961b28ba5087e)))))) (q (q (q (q (q (w 0x259e122823f044d 0x24fa5d2c2951fe9 0x24d27edc9370ce6 0x3f6e7ed86690cce) (w 0x2d9e3818ab716cd 0x23dc17e83bf1941 0x238c4a6889d119e 0x3fd613686c69943)) (q (w 0x3e8a7fdc15f116d 0x3ff647088cd07a2 0x3ffe46e83c311e1 0x238447a83c31f45) (w 0x21147ef8b7a9f47 0x1732800c7b91462 0x3a1e46e8e870b5e 0x30164648c051759))) (q (q (w 0x25e25decbbd11b9 0x24ec4a188cf0ce6 0x25ac55b497991c6 0x400e4a289511f7a) (w 0x2ef660283d11779 0x401647183d1119d 0x279c4bc8bbd0e3d 0x25e6420883f145a)) (q (w 0x254e4a9895d1141 0x3ff44bc8c070dd9 0x2f0c17e88969ffb 0x66c1744c05980a) (w 0x21045168bbca00f 0x40167c486ed200a 0x21c2804c68d1fe9 0x2eaa438c8750a9a)))) (q (q (q (w 0x26ac564831904da 0x25444a2894f1f0e 0xc47de89a110ae 0x3e7c38d4bab96ae) (w 0x20fc51689e71786 0x3e243768fff1082 0x3e7e13680309f0f 0x287643082eb1439)) (q (w 0x3e1c17582bd1829 0xb9a805c3b71fff 0x198c732871b143a 0x5b4805826d0d8e) (w 0x3a046368031000a 0x28760118021179a 0x15aa805c1311a25 0x2eac4288459143a))) (q (q (w 0x112c551858b0b0e 0x2f0c3398a5c90a3 0x21444a0894d1272 0x112c2c585871756) (w 0x26042a085d890a3 0x5f417e8c95139e 0x227c4688289100e 0x25447de8be7127a)) (q (w 0x2d5c472894f1252 0x21845a28c048a83 0x37e40988b771942 0x15048028ffd05d6) (w 0x24e45368bc29253 0x250444d894d119a 0x17f442885411252 0x115c24a84930bde))))) (q (q (q (q (w 0xd94225858b0b0a 0x45c63648518b12 0x2dec0af88869253 0x28c43dc8e87169e) (w 0xf444604a1d945a 0x217c6f4872514bb 0x245c6088a1d1026 0xb8c331891b1152)) (q (w 0x1b9c1b984210d8e 0x1c3c38a841f0846 0x2dc08b804f0b52 0x842b58bcd1d02) (w 0x17bc2fe8459155e 0x214455184570926 0x13e2c483650896 0x2eaa20fc32f0165))) (q (q (w 0xc2428c58b0b0e 0x2876170800b032a 0x3e1c5178f9f165d 0x23c1744a6d85d6) (w 0x2c0188323032a 0x161c50e8a6d1f46 0x3ea2428c8510b16 0x21840a98b45177a)) (q (w 0xedc6508b77057e 0x304c17580b30262 0x15047fe8979200a 0x23343188e028a83) (w 0x15044708941129a 0x1c3c5ab88511432 0x3eec24a85ef0bfa 0x14e4551845908ae)))) (q (q (q (w 0x1b5c29286df0a62 0xd942258589009e 0x15065ac8e88809f 0x15ac0b68c6d0589) (w 0x11645578023076e 0x188c64182e890a3 0x45c59f8e811de2 0x2abc01080230ad6)) (q (w 0x1a0457a497988b2 0x15aa50ccccb0c0e 0x305451749299252 0x13c1b2897894db) (w 0x212c80088d692f3 0xd0c5bb80b110be 0x3a042e188511236 0x24a430f80b7167e))) (q (q (w 0x116455780210ad6 0x16244bc84951942 0x3bc40278a190bde 0x2abc6544343809e) (w 0x2a1a1c3431097 0x214617482e11eae 0x3bc436a8aaf0c3d 0x13c1a1884b9096)) (q (w 0x25e62fe84568687 0x7f21a1caa30686 0x187c31185c31fea 0x2bd622c8aaf0046) (w 0x2cbe2e18f030c41 0x28642498af50685 0x28660278ef1009e 0x286257ac37d06ad))))))) (q (q (q (q (q (q (w 0x4a46894a1992f2 0x28646548ccb16b3 0x3c0a1a1caa30686 0x189476b86850b16) (w 0x116455780230c3e 0xd0e02783430db6 0x22ea50cc6830e51 0x38825d5c8d30792)) (q (w 0x212c02783431546 0x3882425caa3009e 0xd0c551884b0dae 0x1de4488404f809e) (w 0x1de44794343922a 0x2ef647788f71097 0x401a5f3c7791195 0x112c7bc4c058db2))) (q (q (w 0x304e02785891823 0xb8417483271f4d 0x31b60188c15831e 0x18946548f031dad) (w 0x2a8c22c8aaf0046 0x320a650c5bb0e8a 0x2c4c4634ccb83de 0x2c4c46f4e0391b6)) (q (w 0x380c3348e879196 0xbcc185886c9c07 0x32866508c129d13 0x3d5e30f82470c49) (w 0xd0e48d83431231 0x13e02785891942 0xb0a650c50b1e05 0x162c65042c3865a)))) (q (q (q (w 0x8c30f86251dae 0x13c36d8459155e 0x104005404f9826 0x3b5c36a870e9943) (w 0x8c2b580cf000a 0x2a8c22c8aaf0042 0x1bb2067cc13009e 0x162c0674205840a)) (q (w 0xc4600800a819f 0x3e1e14487d29827 0x3bfa7d3c2891199 0x13e02780cf1546) (w 0x33e47983bf1195 0x369277fcf2d02c5 0x6541744da581e6 0xefc6674f2d8dbe))) (q (q (w 0x333e46c88c311d6 0x234a3cfc0e90f3d 0x8cc0f44fa9870e 0x245a7dec35706a6) (w 0x3cb40054ba39746 0x39947f24f2d8062 0x3a459f4fe58c42 0x400610e83b89ffb)) (q (w 0x4016149831b057d 0x54263acc7511e5 0x99411350079e06 0x12f625e8d8084cb) (w 0x1c6a6c0cae711bd 0xf244694e039c06 0x236c1e188eea01b 0x31f663e88e4a01f))))) (q (q (q (q (w 0x22c2808c0490015 0x22ca809c8dd0c22 0x3cb280ac8df0c22 0x360446e50178a72) (w 0x154447e4be597ca 0x1c6a438c87118d6 0x22f2635ccb918ea 0x360644782fd061e)) (q (w 0x20c01850198dda 0x3f7c7d488a2a037 0x2d960be8b649f53 0x1bb480ec30f111d) (w 0x28267498a08a03f 0x1b7c2b58ca9167d 0xafc19b8066967f 0x96c5cf4e93858a))) (q (q (w 0x23bc1df88c6a043 0x1b840a3882ea047 0x3f0e149831f1f86 0x22ba697c63b1a5d) (w 0x409644a88ef100a 0x3a4c16285391251 0x342c4685027967e 0x24f44a5889f11f2)) (q (w 0x12f4590502991ca 0x1f2c4504b219eae 0x1f2e4578885114a 0x1a842c3824f0061) (w 0x50c0a086250b16 0x9f4372902702da 0x11640118021076e 0x5b2815caa3155e)))) (q (q (q (w 0x40ac3729027028e 0x16241b28a33076e 0x8c0108aaf1546 0x17cc2ff85f908b2) (w 0x3fba0a3c04f08ae 0x115c2ff85f90b12 0xb820a3c147009e 0x40a44a850278336)) (q (w 0x233c3348e24a053 0x24ec4a4889d11ee 0x40b633388dca057 0x51c3718aa30e1d) (w 0x2564466404f809e 0x187c7ab86a8828f 0x40be6f1800a92b3 0xa541ca8a611c25))) (q (q (w 0x23d41e48fd09c27 0x153448f4fd1919a 0x36ec01850319202 0x3f3c3328f289b77) (w 0x252c44f88f9128a 0xc2794c951127a 0x3de2819cdbb0312 0x112c2c4800b1bc6)) (q (w 0x40d60278aaf1c02 0x23324d5c9ab129d 0x294e47a8a530792 0x23a44898e911181) (w 0x263a748c911111e 0x65474850379c7a 0x161c00580311b76 0x162c70082951356)))))) (q (q (q (q (q (w 0x91c35550398b12 0x161c15e84250d8e 0xe54098836900ce 0x8414a90391a26) (w 0x17f47dd8589205e 0x380422c903508ae 0x13c1b28aaf1c9a 0xb8474844258896)) (q (w 0xda41ca82b51356 0xa540b68e2b0286 0xba418e8aa6856b 0x26ac2c38e91143a) (w 0x1b542e28e13029a 0x162481782b5084a 0x16142c590350bfa 0x2abc70082950896))) (q (q (w 0x13c726845706ca 0xad622c80230042 0x109601881951b75 0x40ba2e2cadb1785) (w 0x26ae0278aaf1c02 0xda415d85670dc1 0x65c0fa8dbb06e2 0x2c14a85bf0062)) (q (w 0x2abc700858b0b0e 0xad615a804f06ca 0x40ac4098a011f7d 0x93c0ba81950bae) (w 0x3ca413e8fdb1a0a 0x7d41b48373072a 0x2d5c35085870062 0x16242c5800b1bc6)))) (q (q (q (w 0x17cc7008e4d052a 0x8c15a85f90bfe 0x2abc225845908ae 0x9f6551804f06ca) (w 0x40ca15ac1fb06e1 0x2f8215dc6df0db6 0xf244634adb870e 0x366c4654d0591de)) (q (w 0x384e7fd889c9b37 0x33543398cfb1611 0x17cc22b4b0982be 0x166460186a499ab) (w 0x159c1b84cfb8e52 0x162c2c3803103ea 0x2c36f804f06ca 0x2cc44434e2b8a72))) (q (q (w 0x36ea794c2811196 0x3fee15085bf18de 0x32a40b9800b0b0e 0x2abc01185f71c02) (w 0x13c13e845908ae 0x142c2f5502f9c56 0x199c50750338a0e 0x1d44ff4a0f95ce)) (q (w 0x2dca81ac2ef001a 0x22c444b88c902be 0x32c1b850399282 0x23c281ec0312077) (w 0x3e5a81fc8c90792 0x410e027904198ce 0x41164a085c51299 0x40e2823c6911fe9))))) (q (q (q (q (w 0x1c6a81cc20b0b8a 0x2d144f38bc71fb6 0x38125e3c855109e 0xdcc824c36903ea) (w 0x112c7bd8bc71f7e 0x3e4c5d14bc78542 0x6247b7824f03a2 0x161c2c2803118da)) (q (w 0x1a8430182a1000a 0x18046548363092a 0x410c2c48c670ad6 0x38ac1b2827d205e) (w 0x161c6dd41d1809e 0x2f1436a8b9b092b 0x2f1c0e8871706d2 0x9f41b28c671952))) (q (q (w 0x13c82182a11c56 0x17320e8d02f0b12 0x28b45ab8f8b1c26 0x40e2350cc5b1082) (w 0x161c3ec8421143a 0xe5c012800506e6 0x32a4150834b0896 0x2f1e633856b0192)) (q (w 0x2f1c350c6a12089 0x12525e3c44b06e6 0xda45e2816b029e 0x410c1508365178e) (w 0x319c65481d1205e 0x53e13e804f1c56 0x5ae4a285c512a1 0xbac217813110e1)))) (q (q (q (w 0x12563638663145e 0x9d4822858502d6 0xd9422583730776 0x319c2b580c9205e) (w 0x162413e804f1c56 0x115426e80230bfa 0xd9482481d1029e 0x319c65490430542)) (q (w 0x225a0a7ce2b009e 0x17340af88950ce6 0x28b45ab8a6d1d86 0x24e222acc5b1082) (w 0x22d44a0889b1612 0xdcc1cd891b08aa 0x162413e87150896 0x25e40a7804f205e))) (q (q (w 0xa8415a414f83a2 0x15ac1b1862483a3 0x38046548eec856b 0x15a46ee836a88ab) (w 0x376c1b5497992b2 0x13c1b284550ad2 0x2a6222ac14f1c56 0xd9422a8a6d8542)) (q (w 0xad222ac14f009e 0x15a430e42b5955e 0xad430ecf970dba 0x378c2b481d0856b) (w 0x2a6471582b49533 0x11541b2804f029e 0x13c2c4897888ab 0x12f4817845506ca)))))))))) (q (q (q (q (q (w 0x53c54c861d029e 0x2a6415a8365009e 0x53c715804f06ca 0x53c2fc8456829f) (w 0x3e5c1509048856b 0x13c1b28c671952 0x2b0a22ac9ab1c56 0x217c5a28a011f7e)) (q (w 0x5ac7ed871b10c2 0x335422582b516ae 0x53c22a89ab06e6 0x115c2ff8172856b) (w 0x187666a8cfb0442 0x27741058d111f7d 0x115c01185ff0776 0xdcc1a5844b08b2))) (q (q (w 0x1b545ab8b5d1f4a 0x16640188b5d0c3a 0xd948208cd5056a 0x324654814f04fa) (w 0x26ac633856b06c2 0x390402784551c56 0x3d5c018404f829e 0x53e29b8ca9097a)) (q (w 0x198c5298953145d 0x6f40e6824f0852 0x28bc24a895284fb 0x1374363866316a2) (w 0x242c13e8227004a 0x112c1b0829b06ce 0x9213ec60704d6 0xad60f682471f72)))) (q (q (q (w 0xd9e4788a731191 0x20fc682867313ce 0x254c3768f89145e 0x16a222ac16b208a) (w 0xb9c0e98aa70146 0x198c35e8a2f05d6 0x28e135818f049e 0x115424a84dd1ded)) (q (w 0x3b94822816b0146 0x9f415a836906e6 0xd94225860704d6 0x15ac0648009000e) (w 0x10f421f814f0a6e 0x3bdc35040a3809e 0x7b4133822706e6 0x114c2fe802502de))) (q (q (w 0x161c2c280310146 0x53c06480090896 0x14dc2b58ca9087e 0x1b1a051c04f087a) (w 0x2462127c4fd0a16 0xda41b989130b8a 0x161c018826b056a 0xa541b2844b0c0e)) (q (w 0x1156127803084fb 0x37841b481ed0426 0xa5413e8453004a 0x53c06483650146) (w 0x14dc2b58ca9087e 0x40ca051c04f087a 0x84c1b4829b0296 0x89a0a5c031049e))))) (q (q (q (q (w 0x10fc0a58267056a 0xc40ce903284fb 0x17aa24ac00908af 0x166634686c7047a) (w 0x13743748b47092a 0x10fc21d827d004a 0x116a13ec00902de 0xeea24ac0a30bde)) (q (w 0x125401184dd1fea 0x9f42c380310d1a 0x15ac65480c906ca 0x17c4027843d0a6e) (w 0x52c0ff427d8146 0x8ec15a414b8012 0x10fc1b4814b056b 0xc413b824e8297))) (q (q (w 0xe5426e824f8b32 0xa540a58de1073a 0xd9405185f104fa 0x15ac0648ca90876) (w 0x10f421f814f0a6e 0x57c44d40a3809e 0x23341e488f48297 0x10fc0a78c1084fb)) (q (w 0x28e051804f087a 0x366a132c1ed04c9 0xd9e38f836715ce 0x28a1cec39704c9) (w 0xe8c38a40a38b12 0x15ac06480a3004a 0x1256027843d0a6e 0x28bc38f86731a09)))) (q (q (q (w 0x1666376883f13ce 0x3e822e2c7150145 0x18764a989130b32 0x305430e8fd1129d) (w 0xe6c2c380310b0a 0x114c30385c506c2 0x53c6548365092a 0x15ac0518e4d087e)) (q (w 0x1716027843d0a6e 0x22a430ec15f111d 0x1c541cd824e8d43 0x32a421d85c50be2) (w 0x14dc0518fbb087e 0x13c24a8023087a 0x90c12385ea8147 0x53c0518c10849f))) (q (w 0x1624027843f087a 0x161c7cf842c8147 0x5ac1bb88f8892b 0x116a2e2c8e512a2) (w 0x15ac0038bcd0042 0x13c0518537087a 0x1217 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2435123355511764983826),(14,224855228514332),(20,222656339492894),(26,314474552710824718271183757351),(29,1270064574820999191),(31,129660319644891343849947155),(37,819753549076562071),(39,8707912662465063198914),(44,76776087785508279439130748),(61,421968579764885573702909716409178833223698),(81,74962108728769473894981819),(85,57732997009081030029770888),(97,7017939052736485233372188291481618),(103,8855301946572114747451),(128,210015244001311),(129,131956831412335),(132,15827585656013958889494),(154,195720317820963),(156,4612231016109069262903),(158,10994736877532027912235),(159,1032474335145509418911721095203),(163,1117010368755318838),(165,1116985074618114085),(167,71335294344912241560207555),(173,1342130966160039973),(179,9335002860335821774996),(181,76776087758510867306020924),(215,418884248469340187),(223,12953542825),(224,14362042451),(226,8597038522895112151190),(232,1058450378587398298),(240,104576031414278396456689707),(258,4464382312605236477972),(259,114859537981652103437107245),(261,623991299749885082857206480954),(279,10920972421984172711972),(280,1342104577746755623),(284,7464694291124310845380987174928431),(295,1040455772025512107),(298,34155032438498081972142108),(303,6491123774564741343056225133461536),(306,71333744647255119222907044),(317,1080969476504428716),(318,9150449851752474673215),(340,7637875394953573073032),(345,762654482295209178314668474392),(346,72846488382296141359046812),(349,63778437885496107359035550),(350,846777897163456660),(353,73751596254954231975674004),(355,13020602547),(357,9298082356639026282652),(417,139654890127590),(422,107900798860221099312390203),(431,9335110951675620638893),(434,1062977619862528191),(435,115461787800179096952422527),(444,11364045562174008369188),(447,1711436585461309485),(457,37479504601416623416770588),(462,8707732500335073534116),(468,112163139592373),(475,1135019818925662394),(489,209465488818238),(491,1720444884227645487),(493,309507981736482249234144673822),(494,37783101291020471216021545),(503,140201558548671),(510,140201558532279),(512,206716306726967),(513,131957302050973),(518,103366643826847),(524,136905573802153),(527,7121258451955640090760),(530,559611164336608577823624683678),(538,12175256455500821782597),(540,128451984265228652957433923),(554,1085497264380952734),(555,69823804830816952525275294),(577,7121289990348714778777),(583,15637995717),(586,72845861174984886864576670),(599,12175351037690066329669),(606,1062978719844098255),(613,1558295504352813082),(616,59153221953302241545503543683191128092),(634,990912328102068378),(635,574474002033287802400930152614),(637,963885232645791938),(647,132507057873052),(649,1040437629345521833),(654,131954281685163),(657,8855428060561995792544),(669,119861130453155),(672,102266796671027),(716,69520318997290441304268856),(718,140202162634926),(738,628949710917721061262726512708),(745,130305349746844),(776,1080956278068961333),(781,71637525772793750729613466),(782,11274723365),(801,855785096552505507),(804,37480832969676653955743772),(812,138554573168874),(813,71939757254703061325463722),(829,1751970081485447198),(839,1148550408882839710),(846,140203773452446),(848,12080971813),(849,112161730027669),(873,237501088940082),(889,1121530461124223145),(899,1711436584052072493),(912,1720444884026400827),(917,213859441066002),(918,563016481458847800),(919,216058464321554),(920,26374594578),(921,218257487577106),(922,220457182003228),(923,544994935116857380),(924,69826169856038),(925,233653469462564),(926,3547457),(927,227055728476210),(929,213310356422684),(930,1062978720179642575),(931,217708402933788),(932,2877899259225504448536),(933,222656205258780),(934,124825206662251983023669283),(935,213860246470686),(936,9335124487216131555484),(937,217708537167902),(938,130869835760325128897200163),(939,233103042428978),(940,231453774987314),(941,8892402629995650359469),(942,3252501),(944,11585253370320728318002),(945,3219739),(947,235302065684530),(950,3514715),(951,3547451),(952,3383643),(953,14314907612571175788578),(954,3219749),(955,3252517),(956,69827377897575),(957,3350821),(959,3252519),(963,3449129),(964,3481897),(965,3547433),(966,3186987),(967,3219755),(971,229253677752355),(975,869299194036461723),(976,3449141),(979,3547445),(980,3416427),(982,14362935417),(984,13245014476742516326422),(987,3383611),(988,3416379),(990,3416411),(991,1067454278904684692),(992,3219773),(993,93696436745360302324047897),(994,1603350193397932105),(995,136905372475561),(996,1139516821147672730),(997,4665429632827736160532455779426356),(1000,73753109108662251763941538),(1001,229254751731762),(1002,3219787),(1004,132505916776608),(1005,107605171330660042675683368),(1006,3187015),(1008,3252551),(1009,3187019),(1010,3219805),(1011,3318091),(1015,3383639),(1017,3449175),(1019,72846340961481333518287016),(1020,1603350193733214249),(1022,581901641568073349944506171554),(1023,71032730817084561135534275),(1024,418884248469340188),(1025,96716463916148333144834089),(1026,1387144423317872681),(1028,1139547610761666747),(1029,8892199941072571670681),(1030,139104597270716),(1032,15532428756830967447588),(1034,38387564223372722646269993),(1035,227057674887275),(1037,3383659),(1038,7416419872882147139732),(1040,3481963),(1041,572023677492092969),(1042,1121530463137636536),(1043,93090719474970923953963037),(1046,28186763326),(1047,73751264213560905136619668),(1048,242661032745497172557686931464),(1049,11363757331797856657449),(1050,9187311813598091051032),(1051,76171182144862937689981130),(1052,900828239852978331),(1053,4612194957624632320041),(1054,968378385838825619),(1057,25301082174),(1058,762626076966171254961583095862),(1061,8855301916336417726528),(1062,73751411801025943231070356),(1064,41210003132221906298417061860935516322),(1065,9002956967258451517603),(1069,8560329699926614810820),(1070,1071984270166769859),(1080,1117010368755073145),(1154,1720503715952058481),(1157,74962108728769473895006405),(1172,8117553796212875280533),(1193,9150449851756031451193),(1194,864791196093849657),(1195,604172774547402601065673072697),(1196,628946084214071732561583390922),(1197,6715371514092491055158),(1198,9150449851756030926901),(1199,8523301092793580413097),(1200,968389381894627481),(1201,8560329699926816112809),(1202,14430134434),(1203,8707723493685574607012),(1204,544989436484976690),(1205,3121509),(1206,8523251546600273944726),(1207,215509513912350),(1208,2877989338365145890834),(1209,31132717844420014532444178),(1210,1711436585125814325),(1211,1711436585461358645),(1213,869299194237984922),(1214,139104127639708),(1215,918833841128644764),(1216,3383607),(1217,3088695),(1218,4464575970687882510377),(1219,2804202359321729925138),(1220,1612350796187099174),(1221,167680623869980),(1222,216059135492124),(1223,2878034374362090684444),(1224,8781708649255677542556),(1225,1139541013624758459),(1226,139103053766828),(1227,120410684539026),(1228,14698569890),(1229,1099007517198532786),(1230,93695551328666912121307177),(1231,93694961032856553415655449),(1232,3481957),(1233,3481959),(1234,2941239),(1235,31133049939862585220587543),(1236,1603420571739988004),(1238,140201558532283),(1239,139104597156043),(1240,1103486374928408746),(1241,1053937981860438183),(1242,13245014472893621649444),(1243,8744747603266966757530),(1244,131405465510046),(1245,1630371791967707210),(1246,1121520566123536562),(1247,132507192058014),(1248,1630365194897940522),(1249,1071985917487964323),(1250,131404995747998),(1251,1342104578082299938),(1252,115757045584086491657052185),(1253,8560226109437932544153),(1254,195720318345252),(1255,3383655),(1256,11363757331797856657444),(1257,139104060186805),(1258,1121496924677259414),(1259,8523413693780588830886),(1260,136904768495797),(1261,572019281995907122),(1262,136905573802167),(1263,1121530463204679863),(1264,195719982514212),(1265,13208364209366475857993),(1266,36574175502958527894716457),(1267,3383679),(1268,4686017992406457630776),(1269,37783101309035419548426281),(1270,136905372377257),(1271,136904701288617),(1272,4464364296557258113044),(1273,139101912703165),(1274,227057674862654),(1275,8892199941622528811161),(1276,869299193969549462),(1277,33249260510082084213694514),(1278,1148524020402397338),(1279,138665908974841367788668502024),(1280,3416445),(1281,140203907670206),(1282,1121530463137570985),(1283,31132865413871204544430121),(1284,572025878327337019),(1285,1121500773102297238),(1286,4464607518428148195369),(1287,572019282331656240),(1288,869297544769233046),(1289,1139515171880214682),(1290,8892199942722040438944),(1291,139104597401788),(1292,140203907702974),(1293,136902688022697),(1294,510089936098419493731738828946),(1295,25703686200),(1296,572023680512041015),(1297,69827109044280),(1298,3449209),(1299,136905574195401),(1300,197370860912702),(1301,139104396091548),(1302,3416421),(1303,69827109437496),(1304,3416373),(1305,16711688373),(1306,210015244394575),(1307,160950945671164982053787009060),(1308,16711590041),(1309,16711606453),(1310,886427939687426135477235540066),(1311,136905574195431),(1312,113262516822174),(1313,8781695141208057897161),(1314,8781695141208057634985),(1315,1612358493171146790),(1316,196819494158374),(1317,196819964190790),(1318,1612358493171146822),(1319,14056689230934203318292),(1320,37782326334113491792052260),(1322,210015244574799),(1323,139102986444981),(1324,8080529691030267969683),(1325,11363446581224343371796),(1326,100064081469499),(1327,11585118262331840045082),(1328,9002880405514828939417),(1329,9187577547976674386109),(1330,8892199941622327484576),(1331,1711436585461309493),(1332,1711436585461358651),(1333,13208364209366475923529),(1334,1058450378654703779),(1335,89464679944441726964629529),(1336,136904768397465),(1337,210015244263479),(1338,2924855),(1339,4686036005156035239995),(1340,139646097801272),(1341,120960239280281),(1342,27918278712),(1343,1878059875398467634),(1344,1071984270166999079),(1345,1071984270165958695),(1346,1720444884026400823),(1347,8523224525002509672598),(1348,7748648061243099940566988172492855),(1349,131400163336248),(1350,8892375605650315206863),(1351,6789226075724801400982),(1352,70124486727690471777525896),(1353,1085497268139327663),(1354,71939646596776409353797790),(1355,9334921797192333541524),(1357,905329639316201622),(1358,1139544861982810305),(1359,1139544862318354625),(1360,8892375605649106927791),(1361,14832672962),(1362,596757225156504625426975752354),(1363,117657945956498),(1364,7121298996998348071081),(1365,1085495069048692899),(1366,70126220762173494508462216),(1367,1663173),(1368,3984938108422833217577),(1369,1711436584052072501),(1370,9408708773487305949344),(1371,208915598762076),(1372,11363739320698083385380),(1373,11806208973589176557600),(1374,114852565035841494197010497),(1375,14093884488297558319159),(1376,11437260579666835972118),(1378,13135225826743652696132),(1379,38387453335714659312222246),(1380,208915598762044),(1381,13208332681418425950249),(1382,767549120891854861372280422425),(1383,1711436585058926652),(1384,1751948089373245458),(1385,1603340847549096009),(1386,7121289989799294664864),(1387,1139547610090717362),(1388,208915598319661),(1389,14020088508102268690485),(1390,1612358492768493638),(1391,521354461551398315233359380390423223353412),(1392,486442641329111076),(1393,195720250826797),(1394,8781690634857772146851),(1395,210015244656747),(1396,11364045560524539576356),(1397,13577312605488510672937),(1398,936859232539041861),(1399,11363464596172608708628),(1400,128658297348243),(1401,11584848046354197815322),(1402,94905288791508336031121434),(1403,968380035038912648),(1404,3449191),(1405,3137895),(1406,3449143),(1407,1724940786870951977),(1408,4685765759488022167590),(1409,33249260510079333622497321),(1410,13208364209366475661353),(1411,195728975347780),(1413,1603335347977494569),(1414,1603340847884443689),(1415,11363487116369903132708),(1416,4169446102448839639090),(1417,210015244214327),(1418,563016481458626613),(1419,563016480049299512),(1420,563016481123303480),(1421,25569517678),(1422,210564866080828),(1423,855787295844245658),(1424,628946084214071732561583497418),(1425,3023207),(1426,38387564232380471656800297),(1427,136905574195369),(1428,206716306726965),(1429,1711436584052023349),(1430,14130485214428430483478),(1431,8781713157804248031390),(1432,1603343596931948585),(1433,1612349146651091017),(1434,3481969),(1435,572019281995808830),(1436,229256563884092),(1437,210019539738734),(1438,1062978719843696751),(1439,8117553791813754970268),(1440,1657393389933281360),(1441,38388006873149807222235158),(1442,3449189),(1443,1099002567986733239),(1444,13577312604387119996969),(1445,195724143591527),(1446,13245041498890372005926),(1447,11363464597822077575204),(1449,1121502422638174372),(1450,32644797429120939409686569),(1451,15705358435),(1452,1085488469965807775),(1453,9408924972659376513193),(1454,140203907309743),(1455,17114521774),(1456,16712106041),(1457,16980582632),(1458,11437445232199628939305),(1459,14020579443897663463516),(1460,869295345343127705),(1461,4949363559935925738530310989193362),(1462,1144019871287689390),(1463,923343489412317364),(1464,16980353196),(1465,544968543952085028),(1466,1040435979809480854),(1467,1720480623255535743),(1468,14094177263506634424379),(1469,11585127268431583174682),(1470,15532653962653879164969),(1471,8523251547150365376681),(1472,13135541006139197554724),(1473,8781690634858913194150),(1474,4612194985665668710460),(1475,4612194985665668546608),(1476,196819964190758),(1477,1085498367650898096),(1478,14630445139),(1479,16107151469),(1480,14429831326),(1481,118209782333591),(1482,37720698501265059875187144618802995238),(1483,208919893876844),(1484,136902688047273),(1485,12080996517),(1486,136902687924377),(1487,563012083210747952),(1488,905331286368460871),(1489,16644751512),(1490,102816351060133),(1491,1099002568590942386),(1492,1085498367650930864),(1493,7084387493899240202298),(1494,195720318378052),(1495,136904768495785),(1496,8670825501939333480623),(1497,8744680039376146169992),(1498,855787295844245674),(1499,210015244607591),(1500,126458200121538),(1501,11437733457627709849622),(1502,9298240003516906070080),(1503,210564866211900),(1504,126452360945775),(1505,1603407919570575428),(1508,12080865429),(1509,15704399981),(1510,102265051635858),(1511,3252549),(1512,22971951976621062603735068),(1513,145689720143890),(1514,1085498365570457769),(1515,24764211310),(1516,136905372393641),(1517,75263786650731685355159721),(1518,8744752092571600650424),(1519,9335151485721735815352),(1520,1711436585461702716),(1521,109411956125732189210689610),(1522,14094393464880010543231),(1523,8855256880340144021558),(1524,864791192536604731),(1525,968387181260513431),(1526,93091900048575593386844185),(1527,1711436584051974173),(1528,109413622022295),(1529,17114398841),(1530,8892402627248079315142),(1531,1067481766225600674),(1532,1058470171139063970),(1533,139104060145845),(1534,8892402629447102578844),(1535,72846562340430663319314588),(1536,1071983718196175011),(1537,8818561578617231671459),(1538,9039945032097489870998),(1539,819747501359702073),(1540,71939757254703061325463715),(1541,127557242003592),(1542,8781713157803979694253),(1543,11437260581316170539046),(1545,71939609590682877617750162),(1547,445899247150415890),(1548,1139544861915701441),(1549,229255087276082),(1550,1884259),(1551,229263610101810),(1552,76473561119662243826942147),(1553,572011034249248818),(1554,136905573802137),(1555,1139541013624791229),(1556,139104597401793),(1557,1765472081858117662),(1558,1603340298128564265),(1559,136905574113481),(1560,12765556771658043416595),(1561,152287461081116),(1562,27505866598602031528951835),(1563,136905573720217),(1564,1121530463808970936),(1565,1612398076529352807),(1566,206716306628649),(1567,38386272807148185243189276),(1568,11437553315291949621270),(1569,96718751551107552183230505),(1570,767561211552003557265953407017),(1571,21542985790),(1572,181974275031068),(1573,13208440772759499759657),(1574,7932955736791659724953),(1575,96718234826099057001693225),(1576,1720444884227678255),(1577,572023680311025720),(1578,31132717844412317951049746),(1579,1878054926790713394),(1580,210015244214303),(1582,218259165700130),(1583,14093884491596093153335),(1584,11363739317399145783337),(1585,14093884491596361588791),(1586,1085496718383702214),(1588,1139544861915447452),(1589,14094393462681389490235),(1591,1040444774828761246),(1592,136905372786872),(1593,869299194305052831),(1594,8855473088856519991360),(1595,1040449724778659998),(1596,1040449725517078678),(1597,8523364151435908800665),(1598,9371810782839703584831),(1599,139104932602009),(1600,27918327870),(1601,102266125508775),(1602,8892402627248079429833),(1603,9372026982009962094644),(1604,8855473082259450224692),(1605,8855491124149307170868),(1606,563016477834649641),(1607,8892393620597372362925),(1608,2804103272982229721106),(1609,8892389116999288766630),(1610,486442641329258546),(1611,208915598368813),(1612,113262651236535),(1613,6166585413865649138679527527186440),(1614,1071986469458690091),(1615,11363613216609780801565),(1616,106663500767381),(1617,4169446090902021226537),(1618,10920724722354997215240),(1619,8781690634857772146863),(1620,990912328639266975),(1621,869295893421129864),(1622,12765561280206010277917),(1623,1099007515788984483),(1624,1099007515789025443),(1625,275402814367539348174450523784103093035795858231377948),(1626,1099002568590680211),(1627,5152326320066331323638861588832314),(1628,210015244263483),(1629,231454110531634),(1630,13020618931),(1631,14462634706242028232770),(1632,25569517630),(1633,15532428756830967447572),(1634,1139531664554631277),(1635,107606351922292306368372777),(1636,881445951957044213214049804316),(1637,1058448178758901927),(1638,1612349146650714147),(1639,6288116494234704843226664334442552),(1640,196271349309547),(1641,1391674414445535273),(1643,127008023044270),(1644,413832544966538669154628069132443368849432),(1645,1720444884228071486),(1646,139103053553853),(1647,8744621485983115149468),(1648,5111761503278835184085114667237570),(1649,69826572542020),(1650,1761454),(1651,127244054529256658508742681),(1652,1715922041670615114),(1653,13909417057456738754619),(1654,594269556538370445468379701408),(1655,11363464596172608577555),(1656,9187518980837935972488),(1657,15504007314),(1658,100065961246871),(1659,1148521271623344298),(1660,990906280116977816),(1662,107605761626473150496022564),(1663,15532644931812305838116),(1664,3023205),(1665,13171484235866900537385),(1666,8486367065098930667583),(1667,563009331411722281),(1668,586854307718535750471763902618),(1669,37783101291024319775170601),(1670,855786745484386458),(1671,170980635459634),(1673,132505916743840),(1674,70126184003807081819349128),(1675,1085495067035615368),(1676,242661033077579106528583368726),(1677,139101912670389),(1678,31133049908326391303356434),(1679,9187564030580252770440),(1680,138554371817629),(1681,16711614643),(1682,4612172461069388365874),(1683,1121530461124231337),(1684,75264229494198190269325506),(1685,616566079173800140566827647142),(1686,37783101313542318113333289),(1687,4612194960923368546345),(1688,230905831325756),(1689,16712007859),(1690,89464679908407982143356964),(1691,136905573605529),(1692,26106159122),(1693,103366643761311),(1694,544994935116832809),(1695,869298094524989593),(1696,93696436785893249061896230),(1697,1062978720179380399),(1698,115463853326510728799469615),(1699,869295345141883030),(1700,1080995314088116392),(1701,34156102471260893316792361),(1702,7121298999197572677802),(1703,9334921800491271078058),(1704,544994384287301682),(1705,229263408775218),(1706,22971952030670855738851356),(1707,1711436585125912645),(1708,14021128846211247677481),(1709,210015244181535),(1710,71939794188730202393526444),(1711,5050909321196418182810300444950690),(1712,136905372541112),(1713,616566985941798689501686956184),(1714,1121530463137497257),(1715,11437373174605322559519),(1716,9372022455321329320094),(1717,720660062145798165),(1718,8670825501388973662362),(1719,792374714829109685930913316909),(1720,1139513522209980564),(1721,1148548760689107102),(1722,11363464596172608692259),(1723,11437553318590417379366),(1724,37782916652445147639250992),(1725,37783101322573157069398057),(1726,69520023853916902279889046),(1727,968380035307593881),(1728,864791195288543289),(1729,140203705983159),(1730,1085498367919587535),(1731,195717969240100),(1732,1720514711337615422),(1733,7932955736241568268447),(1734,1711436583984922653),(1735,3984960626420970070057),(1736,8892402627248079167657),(1737,117658147291287),(1738,208915598417965),(1739,7121298996997744017558),(1740,1387139475112747028),(1741,9372026958920352137279),(1742,1148547113099509926),(1743,75262569062031781549850772),(1744,604171565474004530247731839138),(1745,66801195160903945496641682),(1746,869299193499590805),(1747,102266259726501),(1748,1040455772025438319),(1749,851282594758877330),(1750,626469296887544765651485155496),(1751,93696215424967663082061846),(1752,73752260351253334273065112),(1753,51512250320768887432064321741725777961),(1754,195720318345284),(1755,11437274093764252966950),(1756,117661905387671),(1758,11363685296194319745077),(1759,140203706032303),(1760,140203236270255),(1761,8781695141208057569449),(1762,1139544861915709621),(1763,1139544862318362811),(1764,139104597450939),(1765,132507192058071),(1766,132506655056073),(1767,981873240057274514),(1768,14430093486),(1769,130306960498860),(1770,1878060973500547109),(1771,136901614280841),(1772,1139543212782231733),(1774,13020651699),(1775,73753219672018809186042020),(1776,112162871140533),(1777,1062978718233223331),(1778,107212853936277),(1779,14130498728526183071792),(1780,886441843551989962457528729658),(1781,1630365194897940554),(1782,1139515171880214698),(1783,1121530463808577705),(1784,8892402629997260972201),(1785,6863008519275973943350),(1786,13208377722364716572713),(1787,58337607614451320251367581),(1788,64684320570944889677881480),(1789,4685914397519326462002),(1790,242662544862056434120058617881),(1791,32644797429120389653872681),(1792,990912328102273171),(1793,14094393462680987287679),(1794,14698266782),(1795,945890766783391141358199332946),(1796,1711436585126027341),(1797,195721459228708),(1798,8080520683831013228691),(1799,53174251885207593049578039965913694264),(1800,73751264213560904868102295),(1801,1135006073419169829),(1802,1711436585125814331),(1803,8523265061247782371497),(1804,1099002568590778546),(1805,14499703843022526840860),(1806,1099002567986733237),(1807,96717496956336108619628573),(1808,1139544862318485724),(1809,4685968447310246895657),(1810,4685968447310448222249),(1811,1747458785142210588),(1812,206716306726953),(1814,9002857885867424759845),(1815,75263528310740760795472018),(1816,8338788611661627687075),(1817,210015244263455),(1818,11216124833512066236456),(1819,13691838661),(1820,4686036005154961473596),(1821,1085496718316462281),(1822,1720571878760570927),(1823,9408708772937214533798),(1824,139104932954332),(1825,11437233557519181594646),(1826,136905573703849),(1827,98966986522773),(1828,7010591510958326489251),(1829,93694961005834405559975955),(1830,1139540462862295221),(1831,94569476980901),(1832,1711436585125765173),(1833,73751153519580715926364308),(1834,38385793128750224475856921),(1835,986394983572717723),(1836,604184259195119492702319968408),(1837,968374537346662553),(1838,1148520721666203814),(1839,11363757335096324431908),(1840,11437553315291949621286),(1841,1139544860908855483),(1842,131405465313438),(1843,72845197051658138817970329),(1844,70125113957525223174865049),(1845,77076621914775524683792534),(1846,1044945627757691016),(1847,70126184003805981972119688),(1848,16712114300),(1849,140203504681135),(1850,140203504623791),(1851,569509848947590641309227212954),(1852,41376886793488085464959554867162308762),(1853,9298023808193998979221),(1854,9039976582034362949807),(1855,7010591510958326538409),(1856,102265051635863),(1857,1080966173539803194),(1858,1080969472074686528),(1859,14094393438491462590576),(1860,819738703185780789),(1861,9187564030580252786884),(1862,5050909320591770751523452421161126),(1863,9187347847901326229670),(1864,8634112159975696826495),(1865,616567890975906890394308411538),(1866,572025879401078843),(1867,16712114228),(1868,115465033918148490453106719),(1869,109414226124958),(1870,1103512766160625855),(1871,572025879535640668),(1872,228706942304318),(1873,4685968444562810060850),(1874,8781695141208057634991),(1875,70126220762172394527023240),(1876,9187582063123187425471),(1877,8892402629444887773345),(1878,134702523932831),(1879,8855247873140889280564),(1880,15680295474736330006576),(1881,873787398823288983),(1882,9187383865151929393300),(1883,1139540462862434497),(1884,8892199941622528843936),(1885,17114341567),(1886,7674750867053080813721),(1887,8892393607402762928297),(1888,4612231013360290193464),(1889,8634112153374935605300),(1890,66196215737755668879589533),(1891,9039890987802718191773),(1892,963877533245440151),(1893,64685132308770366667554967),(1894,106665178718354),(1895,9187550532427431878822),(1896,119860459299015),(1897,9335151508813560635573),(1898,4464382314254705270804),(1899,71335294344902343740719266),(1900,572017632728301606),(1901,75264635106376885273411731),(1902,1076460377775333538),(1903,73753219599959565679304852),(1904,76473561020567107294044308),(1905,981888633220063378),(1907,4464553463685533098037),(1908,1085494517682479270),(1909,71032472495102539003814066),(1911,1085498917608079518),(1912,132507192090782),(1913,7121285486749557342374),(1914,139101912670395),(1915,112163139592379),(1916,140203236245679),(1917,4464594007628192350258),(1918,210564597424181),(1919,22971509232241996432949276),(1920,17114710209),(1921,1058459173606678686),(1922,1139544862318362805),(1923,1693459025222631545),(1924,136901614297225),(1925,9335047916675610927277),(1926,118210319147166),(1927,7932969247590541861017),(1928,8523224525002509721750),(1929,604176401509337894539754832025),(1930,72846562344937562890952873),(1931,56826302738952798155849876),(1932,8781690628810659405990),(1933,1080961229026295973),(1934,71939646596776409353871518),(1935,92370051023005),(1936,855784546662473897),(1937,121506236637330),(1938,1040432131384615062),(1939,864795043109781656),(1940,107603253202604875472871475),(1941,1040435979809628329),(1942,522472963416333114554352582802),(1943,72846562326909969168187560),(1944,131407411994782),(1945,1958079),(1946,34156213169748530847621156),(1947,1085497266528575663),(1948,4706091024656767464244714648445094),(1949,1040456322922242199),(1950,72846304045463092529086633),(1951,7121289991998452154522),(1952,8781690634858913095846),(1953,8523364145388058042551),(1954,113262516986039),(1955,96718677547956825762471968),(1956,1040449724778561682),(1957,7010591510957521100953),(1958,58337459986447837458366600),(1959,7010591510958125162646),(1960,140203907334319),(1961,7932969250889076621465),(1962,4169459615445604016169),(1963,1062978719843958959),(1964,860287595661549730),(1965,6936804533563641110676),(1966,1022418282630906004),(1967,139104395632813),(1968,72846303896839356083912840),(1969,7121271975400449630368),(1970,7121271975400382472352),(1971,13758931104),(1972,855786744947359891),(1973,10920765254751643549704),(1974,1135019818724311220),(1975,117659959255191),(1976,9371810785588482990238),(1977,596759038692808011505621967018),(1978,8080516175283046555797),(1979,1603373833904807989),(1980,139654084771908),(1982,604171565363310550058253123730),(1983,9334921797192467783828),(1984,1144031966519296126),(1985,1099005316765728931),(1986,5152301546758361939615233331830842),(1987,1878054926186668087),(1990,73751596286482178951757988),(1991,4464621031426389106729),(1992,1612349146919657510),(1993,6789212551180748734600),(1994,13135216819544397938756),(1996,73751411787513494880067732),(1997,9002857884217955876921),(1998,1062978719843868847),(2001,42208100647480189318005848325865013316),(2002,138554573144173),(2003,1116992771199557683),(2004,864793395117137981),(2005,4746559272451342448825769424379958),(2006,963880284305956928),(2007,72544183289037726179197055),(2008,1117010368755073144),(2009,64684652621357510332457096),(2010,210564597424183),(2011,5152311464786228842970836133462141),(2013,15638077637),(2014,6369414459848786694579663816376346),(2015,1711499815500619836),(2016,136905573720233),(2017,75264635227975175596474516),(2018,8523364151433291284626),(2019,7637816842660053696670),(2020,10201260105),(2021,13423018071),(2022,14362935448),(2023,9372026982006338330733),(2025,73752002137368698985676948),(2026,968389381894348947),(2027,1616862092395864126),(2028,1144028117624897718),(2029,1080992568865448047),(2030,63475763668198435427893396),(2031,864790092890742843),(2032,34156102471260893585268777),(2033,73751411796522344006320281),(2034,39216992801523040988052408341697380498),(2035,9002835366219215044756),(2036,9003006503005659103389),(2037,604171565437111042099775766674),(2038,1080962877890748475),(2039,1144046259231162536),(2040,121510733381804),(2041,113262516879511),(2043,1099002567986790587),(2044,8707921672961711890605),(2045,8523323606392395554974),(2046,851282596168188059),(2047,190088386348008171559949348095341727504322209757732932),(2048,9298010295745849467036),(2049,9372081025201866506308),(2050,9002857885317668872356),(2051,581900130373797246123438792862),(2052,8892393620047616549039),(2053,1085488469965807769),(2054,7084387463658375430199),(2055,8486367067297953923135),(2056,106663500800151),(2057,72544183090872744565268586),(2058,8855274923878597517424),(2059,542281515644913593256714158230),(2060,1693459025222762617),(2061,927842140230459543),(2062,92367097438265),(2063,206719461302337),(2064,4612194985662782865449),(2065,8486367065097252626491),(2066,93095774477390448622878779),(2067,8523251547150365376687),(2068,5152356033651359663286203113078910),(2069,623994323835375601401323315324),(2070,8633913965853333643322),(2072,1035945575462150246),(2074,1764750391388116592179034406027289),(2075,7748766872050261587590893558546460),(2077,8080529691030267969695),(2078,66196289538246061134823594),(2079,8633941017688607113279),(2083,9408924974858399916207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2439571,get4 s2439571 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2439571 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17140b68fff1f45 0x125448585ef0bfa 0x36ac49480090896 0x2f34072801f1952) (w 0x53c29b856b000e 0x13c051843d087e 0x161c29145c586ca 0x148c24985a88a47)) (q (w 0x2f3407280210b8a 0x14dc2b580a3000e 0x3962c4804f087a 0x1c52249c2fd1181) (w 0x3942b58ca91b56 0x10f429b80070146 0x16bc4a140a3809e 0x17167dd85a881cb))) (q (q (w 0x1c6a485c29b1d21 0x1b1c48d866315be 0x25e65ab826d16a6 0xa6c4858fb70415) (w 0x82e1a583bb06d2 0xda41b98e9102d5 0x25e410582951476 0x169422d802302da)) (q (w 0x17e4004844b0b8a 0x3d5c2f685850bf6 0xad41b28589087e 0x10f429b856b0192) (w 0x162c2c380310146 0x20e42b5416b809e 0x162c2fc843d0a6e 0x390402780a302d6)))) (q (q (q (w 0x9b4216416b8146 0x3bdc13280248417 0x201c40b891484cb 0x3e942258913175a) (w 0xda411d8428856b 0xad615a891a8b8b 0xad241cc7791b35 0x10fc0a7858902d6)) (q (w 0xc2027c04f087a 0xad62c3816b8b16 0x13a21ec50b0d4d 0x2a8c027c0a31c82) (w 0x15847ab82b48147 0x28e051843f009e 0xdb477b890b2005 0x15b41b2844b1a1a))) (q (q (w 0x91c05185890ac6 0x9413386c70d1a 0x17f415a85a10af2 0x158602784e308b6) (w 0x2d9c38183730929 0x400c38d885f1402 0x15842c4858b1232 0x112c13386c70cc6)) (q (w 0xad4051856d06ca 0x15e401285a30b42 0x16247bc804f09c6 0x3faa051c0a30896) (w 0x15dc05143658526 0x17e422d404f809e 0x12563718a9c8147 0x244c4748f551151))))) (q (q (q (q (w 0x3bdc1b64561911e 0x25e64d28b649217 0x23024d5c4e308b5 0x3a4a529c88f02fa) (w 0x246254ccde1052a 0x5f47c84a9d8e06 0x224448f89211186 0x234c55f88ba9587)) (q (w 0x2afe46e88e511b6 0xeea56fcbe918f9 0x1d6c0124b098442 0xa140bc874c96a3) (w 0x1e54130415582aa 0xf8410542618e9e 0x1e563438e7c8e9b 0x15d47f84b679f3a))) (q (q (w 0x2ec67ce8bb0975b 0x25625e2c32f1e25 0x12fc224861f0a12 0xa8c70649598a6e) (w 0x2f361d18994978f 0x2fa62b484490015 0x3cfa13ec27d129d 0x8641b44c118536)) (q (w 0x3f6c38e4c15872e 0x366c3348d0498b7 0x3b32633c71f0e36 0x3bdc6084c6d978e) (w 0x3356090898e9953 0x33ee184831310d5 0x34461be828306a1 0xd4438e81df1679)))) (q (q (q (w 0x230259ec7bb10c2 0x17526cdc8a905e6 0x1fc0054dab8b6e 0x208641088629b77) (w 0x23a255fcb79157d 0x21a26edc8d70e42 0xb8a706c30f0622 0x154c47d4e2b9932)) (q (w 0x3ac44314ecd90e6 0x382a758c72104b6 0x19f42684ee582be 0x19cc1848a2e89a3) (w 0x1c52776c8a9111e 0x3bb44884f138aee 0x3cfe1cd87149ddb 0x13a776ceed1225))) (q (q (w 0xc641704f7989ca 0x382c48c4f7b8526 0x3e2e07188009f13 0x21840d48b451f11) (w 0x6a6339871b0e72 0x6a43738a9f11d1 0x10d20d4cc53061e 0x83407184f31892)) (q (w 0x2f0c56489bb099e 0x21845a28e9f1c16 0x1c6c42f87a91402 0x2a7c80f888a9377) (w 0x2b744dd889d0dce 0x1c6c4308af9144a 0x3bb42ab86730352 0x393a0d4c9131222)))))) (q (q (q (q (q (w 0x2c1c02749bb842a 0x12ec2744a9f8896 0x19146ab8db4960f 0x1c0a624ca01145a) (w 0x2104500838b1c3e 0x13a26abc8490e7a 0x387e32684bb0aea 0x2e22727c4d30b91)) (q (w 0xc20bdc17b0cfe 0x17043ff4e9f8252 0x326441e8a1c8fff 0xc64149847108da) (w 0x19340278e1e9ddb 0x8b411a81ac9c3f 0x188a116c22f0e3a 0x940f98d0d0ad2))) (q (q (w 0xa6c4c680d30a1e 0xef41e688c112de 0x28bc38f8a730cc6 0x235c62487f914aa) (w 0x5ec4208a2d1232 0x279c65c88471346 0x10b2117c6ed107e 0x1a1c13683e11d56)) (q (w 0x2d462878b50846b 0x3241ec8ca91181 0x30fc4c688d712de 0x31243fc8b5101a6) (w 0x1c7c331891911d2 0x5ec1178a2f14aa 0x20fc51689a313ce 0x387c3768841108e)))) (q (q (q (w 0x8be0d486070a42 0x344c21882731759 0x22a443983a90262 0xc3c184831311d2) (w 0x148470f822f05d6 0x8be44781a90c0e 0x188411d821d04ed 0x27cc36a8eef0d8e)) (q (w 0x388470f858b0b0e 0x192c2bb85210e2a 0x1b9c68d871687b3 0x13be27785d496a3) (w 0x6a430383d9045d 0x25ac6ca41a99222 0x2f1c005422f8ff2 0x6a60d4891687b3))) (q (q (w 0x119e33e84670ba9 0x1fe62e182a11811 0x924b5c1f90061 0x378a604c2951d8a) (w 0xce469f4ca98976 0x3b1656c87429bc7 0x244a777cab71225 0x10044744f918c62)) (q (w 0x16143d64f979182 0x387e28f8e1e9f3f 0x9d419683a90851 0x392614e8e489f43) (w 0x2a06ec0dd04bd 0x371212fce49107a 0x17f47cf4fa38dce 0x1b820d4c9170352))))) (q (q (q (q (w 0x74a7cfcaf10546 0x19a7dcc32d02d2 0xf842164fd1800a 0x1a1c6064feb9dee) (w 0x7b41b44ff18a1e 0x9b43438eaa9feb 0x3ffe141873e9d57 0x324801c24506d5)) (q (w 0x31ca80fc6d91d8e 0x6a448d4c73823a 0x40be3268ca88353 0x1c54218812b1455) (w 0x2d9e36a8b66a067 0x246281cc03900b9 0x6a4820c9150ef2 0x7ec0a850439222))) (q (q (w 0x41261798ac0a08b 0x247a7a6c1891e99 0x246a825c8790aa2 0xbe42cc5043a086) (w 0x166647988cb127e 0x37163738ed31b89 0x2072583c51b160d 0x3b4e1998065025a)) (q (w 0x126c48a8c3b1221 0x94403851b139e 0x30ee0a981690b96 0x217c3d48deb1225) (w 0xa5459f8abf094a 0x3f6c80282bf0b32 0x5a42e98c3a8b33 0x1b9c38b86290b32)))) (q (q (q (w 0x12dc23f45998aee 0x24a472944b38966 0x30ec5dc8537167e 0x126c25984e90c52) (w 0x3b4c00885770dce 0x3de468d851b0742 0x37145ab85991a36 0x2e8c19980111da6)) (q (w 0x16140d486010c06 0xeac40644b3a086 0x12ce82186e70966 0x245a2ccc5772085) (w 0xa0c59e44b38966 0x1aa22e9c3c306ea 0x98c3a886250a0a 0x235a131c6530a3a))) (q (q (w 0x20fc4f38abf96f2 0x3e7417089530dda 0x1d4433186a91762 0x1c5c36a86d9097a) (w 0x190c6fc44bd92fa 0x1aa42c585851e66 0x170c31086250a0a 0x2e8435846a9825a)) (q (w 0x28b44e788290baa 0x16b433489cd100e 0xc141ba8ed492a7 0x254c47788af11b6) (w 0x3dd422c86a90c52 0x2d4004814500aa 0x8400f812d02e2 0x2e6c0de81cd097a))))))) (q (q (q (q (q (q (w 0x2454300801102a6 0x180c82184b30b32 0x7bc01841458352 0x942c58263044e) (w 0x1b542c38b210976 0xc20dec97d0e2e 0x7dc7f24263a03e 0x2d4018805f1942)) (q (w 0x19a455f405f8166 0x22bc2e988da83ef 0x28944f381f711de 0xbac19386ed107e) (w 0x161c2c5826300be 0x1c5c36a86d912b2 0x6f40968011009e 0xa6c1f88eea80bf))) (q (q (w 0x28f20fbcdf90062 0x98e2d68669153e 0x1bb441f89e718cd 0x162c0fb82eb064e) (w 0x8400885850b0e 0x143413141f7825a 0x2cd44d184bd8d62 0x19a44208847145a)) (q (w 0x22a459488e88ba7 0x4425985d30d53 0x174e0d486010c06 0x1543dc876101f1) (w 0xa0c37682051082 0x403c46d830506ea 0x7dc2e988ef115e 0x6f4096805f0c52)))) (q (q (q (w 0x18043018915028a 0x166425990430352 0x32430d8ec680bf 0xf2482440f98dae) (w 0x6f663588de828b 0x6f20fbcb071dea 0x279c54f81f71326 0x1bb4420883f145a)) (q (w 0x23cc45985ad060a 0x410c0d48601126e 0x6f602f85990966 0x11941e489a72091) (w 0x228c46c88bb08ce 0x16141938b7911a6 0x291c526817503a6 0x20fc4d189e71302))) (q (q (w 0x16b410e8221108e 0x22ea0fbc6a90cd2 0x2de446988a3028a 0x1bb441f89e71302) (w 0x2b4175832700da 0xed409680f3016a 0x3bd4488866903ee 0x12cc821804f160e)) (q (w 0x17c2cc86030022 0x17e0d48601037a 0x17c31485d31221 0x3c4c821405f837a) (w 0x6f625f800a828b 0x2d1457c8b350979 0x245a0fbc86110c6 0xc14517405f80be))))) (q (q (q (q (w 0x3f6c47988b308cf 0x12cc02f85d3097b 0x22ba2ccc6290352 0x1664233c8ef08ce) (w 0x12cc02f8fdb028a 0x3bd446e41458352 0x279c13187210a36 0x211c41f8a2d1346)) (q (w 0x23c44588b291082 0x4482185d30c56 0x12cc02f84bd1fb6 0x6a430081450c06) (w 0x12cc02f8fdb08ce 0x7dc5db41458352 0x3f6c30086030022 0x17c4a0862b1272))) (q (q (w 0x17e0d48145128e 0x162c6fc8f650061 0x4409885850b0e 0x218439141458672) (w 0x180c0a2805e83ef 0x2f1a02fc1a90c02 0x16145d1414583e6 0x3e4389405f80be)) (q (w 0x3e64be857d1326 0x48a0d4c7e70f35 0x17c48d40ff81fe 0x2e2411586b280bf) (w 0x8ae4d18b350cda 0x1ffa131c0810015 0x1b741b844678a6e 0x12fc0a744b38c42)))) (q (q (q (w 0x3f7c380414f8b82 0x16661fd8728897b 0x24444868b3311f5 0x1764167873e8ba7) (w 0x18542578616859f 0xda43a181df0fc6 0x133c1b980e3041a 0x2f0c56486311c16)) (q (w 0x1e468e44af956e 0x185e1fa868e8c03 0x36fa30dc3091065 0xdf46ff466d8d22) (w 0x1ea4257468f8512 0x3432257ca2d1402 0x303c46046a98ac6 0x2b2a391c8d714a6))) (q (q (w 0x118c3b0cb65134a 0x237c70a88f28fcf 0x254e75e8ba28fff 0xaf24acc26f084d) (w 0x9724d3c32d02ca 0xddc47941a98352 0x1bfc3818e830c76 0x28f670a88e884bb)) (q (w 0x4640594a9f8c76 0xa4c0e24abf821e 0x2f8a0e2c0310106 0xac3524b078b6a) (w 0x16b44574b21805a 0x2cce2678e4e9653 0x225a59ec02d1f8d 0x24d447888c916ca)))))) (q (q (q (q (q (w 0x232c5b2889896f3 0x223a5cdc93711e6 0x23a447d88c10fce 0x23dc3f388ce9743) (w 0x1f9e4718909113a 0x2ec648986731235 0x36225f1cec31171 0x2d5c53589a310c6)) (q (w 0x297652e88d69877 0x223c45486310d1d 0x31ae46b89131182 0x246c5d8863114ed) (w 0x246447488d71226 0x37e408c842a8c63 0x21ca53bc1310166 0x294c45486a1206a))) (q (q (w 0x2e826dfc88f1182 0x2c125d0c90d0b5a 0x2c126ffcaeb1646 0x3284417497992f2) (w 0x3f6c33289449c2b 0x394e27386609c9f 0x3af64a4866912a1 0x28da022c04500cd)) (q (w 0x37643894ed584b6 0x1b8c7af89951c82 0x2bac68089cc9bb3 0x2052680c9450c56) (w 0x18ac57548158c56 0x1efc02282be9dd7 0x1b8c60c40458446 0x3c4e11187109833)))) (q (q (q (w 0x229272cc31f1cb1 0x22c27b2c88515d6 0x3d5446e4f758c56 0x3de644488a311a6) (w 0x3f1e12d815f146d 0x1bda5d0cba111ad 0x39c0334fe5867e 0x330c41650358086)) (q (w 0xa246878b649987 0x245441d888ea087 0x6bc1a9483b9152 0xbc443741af840e) (w 0x193c35542f185da 0x1bc2355c6cb0d92 0xbdc56650498dca 0xcfc37c4acd8512))) (q (q (w 0x413e19286f8a09b 0x1892828c33d0df1 0x21aa6d3cf571b4e 0x2b42829c2f105ee) (w 0x3ebc48d4ad18a56 0x415626d865c9f5f 0x23a44398acd1181 0x2d5c3e95057921a)) (q (w 0x416e01b8fbca0b3 0x374a734c3391cd1 0x151c6dc4dd3844a 0x42e0858dce8a8f) (w 0x10d21b0c3611ff9 0x1bac43844358992 0x36e618c8f7e90e3 0x414a4aec2a512b9))))) (q (q (q (q (w 0xd2c56f4dcf8816 0x2ffe2e18bfe95bf 0x3a2a6fbc2931bed 0x16fc5724e8b8a42) (w 0x2bd61418af495cb 0x5527bfc6570eb5 0x174472741558b72 0x393e1378fb88b73)) (q (w 0x3b6a7dcc01f1fe1 0xc747874edb8dca 0x109614e84249e1f 0x34227f8c537202d) (w 0x8c7704d09852a 0x1c363868dac9dc3 0x17126d6c6e51d25 0x1b947e145c587c2))) (q (q (w 0xd9e38c83669d27 0x3b425cac6dd1729 0x9143138f9d09b6 0x47452085eb0062) (w 0x16242dd85930e52 0x2dc47824fc38d26 0x37da782c6e71ebe 0x1ab42dc4df7873e)) (q (w 0x3b863738ee08b73 0x2792386c70d1011 0x3c840e249e5861e 0x3ac63338eb0838b) (w 0x3d7e31f81611399 0x1b0a4e5c5211395 0x19944894ffd8bf6 0xab40ac8002a02f)))) (q (q (q (w 0x1722001c2ed161e 0xcf46b04b0f9c1e 0x39ce1f68e729c1f 0x217c50087b9035d) (w 0xf0c74a8cb909a6 0x246c48c83751412 0x3ff20d7c28311d2 0x14845494a0984d6)) (q (w 0x155c0d74a938bf2 0x1a1c1928c6a835f 0x17e45c586f90f8e 0xf9c6fc4b8b84da) (w 0xcf42fd842f002e 0x2e2c7e690510262 0x246448d904104da 0xf9c6d24b8b8062))) (q (q (w 0x1fc018806904da 0x5c6fc80b50166 0x4c419e8e0f0bf6 0x4c68a4c6ba0a2) (w 0x3ff629087c71b4b 0x6ba829cc6b0bf2 0x161c2c582a51716 0x14ac00141af8b12)) (q (w 0x1d64176899f0a52 0x218446087a115fa 0xf0c44787251bde 0x243448d8bb11b1e) (w 0x18a4325828311d2 0x8941da80d306e6 0x15dc38982a51c82 0x1bcc82b40038dc6)))))))) (q (q (q (q (q (q (q (w 0x23ea295ceb50a53 0x310c447852b14d6 0x219c57e8af90e7a 0xf0c334872510c2) (w 0x23a4486891b122a 0x3bc07980030dc6 0x1c4c11282a5076a 0xe2bb8e410dc6)) (q (w 0xc4f984e114c5 0x1b8c2bb8e410e26 0xe46b8589035e 0x24420d7c5fb2099) (w 0xd46a040038006 0xed619d8b98806b 0x3d3a001cc1d0005 0x1f9c493452b864e))) (q (q (w 0x298e1fd8f508fcf 0x29ae4458df51179 0x2e2e13f8e8f0a81 0x7740ec823d0345) (w 0x2a4c51d8ba09887 0x3a5434386291412 0x23a448c86312082 0x161c01885891236)) (q (w 0x2e7429446318b16 0x118c4478afd11f6 0x241459b8b2510c2 0x24546e286290cd2) (w 0x18c46ec85771c82 0x23a4486891b0786 0x24444548e970b12 0x18c617a8d408a53)))) (q (q (q (w 0x233a294c52911ad 0x8fc215490597ce 0x18a45b34b258862 0x24f444f8fb716aa) (w 0x23441768281070e 0xf2461d4b3791f2 0x23a44608bb111f6 0x38625d0c90d1222)) (q (w 0xf246114be78b82 0x39e41744c238502 0x1c4261dc29b05c6 0x15ec2be8ef51456) (w 0x1a6c73e4d8f9b8e 0x17fc7f24dc587ee 0x1c3c5e687109b8f 0x2bc65788cb4979b))) (q (q (w 0x350265acd031619 0xc044608a530502 0xd46114d03911e 0xdc201ac28105da) (w 0x11946d54dd98192 0x386614d82e09b57 0xdb273ccd0d03fd 0x2c8c57545658aca)) (q (w 0x227c7e785b91bea 0x25444a5894511a2 0x2f9c0054b2391f2 0x198472989b69cfb) (w 0x3a3e25d8de0936f 0x2f1a74ad02b12a1 0x3ad64dd816d0442 0x3d3e34381f91ee5))))) (q (q (q (q (w 0x32c1b7902f1bc1 0x3d3c7b986850062 0x3dce14a85c303f6 0x3f3e4898815111d) (w 0x3f9647489151236 0x1cca591cb231279 0x2f6c386502b851a 0x293e527870297b7)) (q (w 0xb922b2c5651ff1 0x3e45e64ff99482 0x2f36272845a81f3 0x26da547c087151d) (w 0x8941dd49b7844a 0x319e58e8c668777 0x40fa817c22102e5 0x316c6828c5b176e))) (q (q (w 0x40fe079806a976f 0x4136464862b1195 0x22ca560c2ed1581 0xbd44424f759eea) (w 0x389444b505d85da 0x3bac44a505f926a 0x3f5c56e4eeb926e 0xa6c1f88e7e9faf)) (q (w 0x127c21f8e6c9cff 0x22e40a98e58a0c3 0x25142dc8f551a02 0x24f447c894b113e) (w 0x23bc77589348b73 0x218c57c8b351496 0x25167ed8bb710c2 0x22725ccc3291731)))) (q (q (q (w 0x22dc47b89491eaa 0xbdc4604bb79286 0x403217bc8e910e6 0x237a169c2d31882) (w 0xa846574b9b9736 0x34060458030995f 0x188a72cc0810a95 0x90413b4e8f9d1e)) (q (w 0x1e52806c6cb0d82 0x2cdc018506387e2 0x400e801836e966f 0x2fc40188053056e) (w 0x32bc00580cd0b2e 0x254215bc531052a 0x63c0ed4597966e 0x31325f8c26b166f))) (q (q (w 0x3fe6043832b1ff2 0x1c36371870d1cc5 0x2442257c4af1025 0x92c31350659762) (w 0x8400f8660a0cf 0x22e475788b6a0d3 0xbb45274eaf915e 0x24144634a4f8502)) (q (w 0x3f6c542490591a2 0x3cb41958d92950b 0x23ba50ec6df143a 0x20e4682484b9096) (w 0x21e43bc887c9073 0x41b607c8342a0d7 0x34dc837c6050de1 0x29da839cfcd20e3)))))) (q (q (q (q (q (w 0x3b42184a77867a 0x41de19e8fb2a0eb 0x22a283cc62d141d 0xc294907b9466) (w 0x41f62a38ff08a53 0x308a83fc23f0d91 0x2c9c8394c238b5a 0x75c0648b08964f)) (q (w 0x91c732837106d2 0x3fd2840c02b005e 0x88c0b84ff58776 0x84c10e8368a107) (w 0xd0437a508584ee 0x42261c388e8a10f 0x2a54cc2231531 0x246a233c7f908ce))) (q (q (w 0x364c1b8508b9742 0xa6c61b82e9211b 0x3247b48466a11f 0x116e326850f08b6) (w 0x28c25980cd08cd 0x28e0fc8e1f08b6 0x3e0448987391221 0x3e7c55382e902ea)) (q (w 0xbc14d8c3720fa 0x28c84582b50056 0xbc23e90730de2 0x2efc38f4467856a) (w 0x22a239cc3730967 0x2bf448888e91a06 0xfc448d871f10c2 0xad45938467077a)))) (q (q (q (w 0x92c847908a88cf 0x119c3438247049a 0x33e2233c2b520e6 0x99c22d8d21175a) (w 0x11f436486c10476 0x26ec6d64267805e 0x2c7c1b480c9019a 0x29c4133445b852a)) (q (w 0x99e22d8de10a3e 0x11f413380a32115 0x7c54c40a3805e 0x1b0c6f08c09178e) (w 0x37841ec42679752 0x3d3c7b98e1f0b82 0x91411f82672116 0x119c5938a3b0146))) (q (q (w 0x28e8398dc9056a 0x28ec05186872115 0x28e83982b508ce 0x28441708d931ced) (w 0x99e14d8325186e 0x23ea1ecc58b20ed 0xa0448689111b7e 0xf64233c8c11152)) (q (w 0x1f1c00b826707b3 0x13d2133d0730146 0x119a1b1c1f506c6 0xac63587c713ba) (w 0x41cc0518267005e 0x1f1c00b83d884cf 0x28c839826707be 0x10ac098903484cf))))) (q (q (q (q (w 0x5a1ecc39512f6 0x11f68288a770bf6 0x40d41b787c71375 0xb041ec83df08fa) (w 0xa545a983950662 0x14a483980a304ce 0x99e6ec8b088147 0xd8a1ecc2a314b1)) (q (w 0x400a1b1cbad0986 0x35ec44a447da07e 0x2e544778937115e 0x146c67c44c3976e) (w 0x15dc38983a51dea 0x2874657800a89eb 0x7e45f38371019a 0x2876015802f0536))) (q (q (w 0x2d1c0ba82430985 0x1bcc14d8ff105d2 0x28747d2802b005e 0x130c578808e8987) (w 0x13d450e85b91fb6 0x1bcc15a802b186e 0x13d41a144c38146 0x3e45ce8fae89eb)) (q (w 0x13d41a184c30146 0x32d444e44c38146 0x24ec4a488f7116e 0xe1c7b288b28b73) (w 0x280459a87011096 0x16e438e885f10c6 0x38122dccfa51fb6 0x287626183f307e2)))) (q (q (q (w 0x2b1a52ccc6d2005 0x417453bc28102fa 0x233c45b889d1d7a 0x2a9e49d895111ee) (w 0x266227ac4f50145 0x5cc2b586db1c62 0xe8c77a835d09b6 0x15dc389870f056a)) (q (w 0x2a9c2dc8cb686bb 0x13d45ce906d06ba 0x28c26183bd143a 0x20e4259435d8696) (w 0xd7450d80a28987 0x3e742c5840689eb 0x227440a89428b73 0x20e64a8894911ee))) (q (q (w 0x37d250dca3b06b9 0x233c4a18a8515f6 0x25444a488f7113a 0x16d430a49499276) (w 0x32a40a7800a943b 0x39f2578c4bb1c02 0x16b46ff86630ff2 0x24f44a588f9113e)) (q (w 0x380457886290986 0x15d474a89050976 0x2c8c542884a8987 0x130c7df884f13ce) (w 0xe846f089051d2a 0xd7414a845b06e6 0x400a22dca1b09ea 0xc46b482451d1e))))))) (q (q (q (q (q (q (w 0x2c06685870b16 0xa542dc85c30b82 0x2c2e086268987 0x35a420389c3048a) (w 0x15d425d858b1c02 0x7c0a28a988b73 0x130c2dc8de10cc2 0xe84389414581f2)) (q (w 0x389444c44c38aee 0x417c59a8eeb0ef2 0x3f6c62d884b10c6 0x130c4a48b23120a) (w 0x286c22d83bd028a 0x1b220a2c35d09ea 0x17e40e780310d0e 0x35a483f840686bb))) (q (q (w 0x34841dd836888b7 0xc436486cb048e 0x5120e7c5f9039e 0xd0a0a2c0a3144e) (w 0x28c0a283b50e1a 0x13d683588808987 0x16e61da90511b49 0x130c1f183e11c09)) (q (w 0x40d41b744c3828a 0x17e42c38ffc9293 0x28c0a284c31c1e 0x39fa051c5850a52) (w 0x1b8c1a141458652 0x38e2294c0a30987 0x3fd432f4a1b8cc6 0x9ac84086c31752)))) (q (q (q (w 0x2ec425785d2950b 0x246436c89111226 0x418c1f886e316ae 0x28c2948557056a) (w 0x1be47848d14895f 0x14a425785f90a42 0x1ce476344af8b0e 0x18a428789191236)) (q (w 0x1e545b381f9077a 0x2a146908a089533 0x1b9437186d92102 0x197a542c26b0bf6) (w 0x147c0eb8a090446 0x2a1422d8f711ad2 0x54018826b1532 0x28c37185fb035e))) (q (q (w 0x12bc2c585870a52 0x12cc1b9901e83af 0x2d9c1de86290a1e 0x24642cb8ba10f2a) (w 0x3a5c37181d7056a 0x161c29480a30dca 0x73a0ebc4af0b16 0x73e2fc845b06ba)) (q (w 0x2a468986a91759 0x345422d81cf0682 0x75c2fc85210df2 0x14a42c3858b095e) (w 0x28c37286e30db2 0x10bc0988d92839f 0x1b64121823d06e2 0xc945088e19056a))))) (q (q (q (q (w 0xf8c01841d787be 0x1f1c635846686bb 0x119e37286e30686 0x162c23390530685) (w 0x1b8c0e781d70b0e 0x73e2c280a30dca 0x3a5c0e785850005 0xcdc37a40038146)) (q (w 0xe2c480028147 0x73e28285010bc5 0x75e2f38e650bc5 0x15f44be81f30ac9) (w 0x119e2bd8ef5132a 0x17ac60981492075 0x65c0a4903c895f 0x199c48945298bca))) (q (q (w 0x15f63718e628acb 0x165e3718a050e19 0x363a354c2951379 0xa8c56b47958dc6) (w 0x9242f54a098a72 0x184c410871c950b 0x2a6612686a69043 0x75c52089c50bc9)) (q (w 0x2bee0f8836e95e3 0xa842bd89951dea 0x14142808ae48af7 0x16bc33388208a03) (w 0xb2e01082ca932b 0x233c47b83c91071 0x2a641b44ae592a2 0xa840a081430bca)))) (q (q (q (w 0x7cc32786208283 0x2c7e69983689613 0x414425083b50025 0x15962b289149647) (w 0x22a2593c0a90025 0x217c50088e912ea 0x1aa448c891b06ce 0x91c2f24b959f4a)) (q (w 0xd9c48d4ba18486 0x17925dbc84f13ce 0x2e525dfc241047a 0x162c2c38031028a) (w 0x3efc1b98b1e828b 0x30125cacbb715ca 0xa6c5a390271c5e 0x2e841ec8145172a))) (q (q (w 0x162c57885850062 0x6f20a2c0030b0e 0x1a5c0fc862707b2 0x2bc40b58145037b) (w 0x51600185870b16 0x1c025cace7906e1 0xa6c5e3cae5176e 0x3e941b6837106e6)) (q (w 0x2a1654c8a8497cf 0x2a141ec8be917cd 0x13c2fa8587049e 0x2a160a280030cb2) (w 0x2edc7d2897511d1 0xf2440a4bb795ca 0x22c445088a5110a 0x2f9e5db88b31172)))))) (q (q (q (q (q (w 0x2d1c37783f11c31 0xc454285df17ce 0x5142fa86a90b0e 0x29620a2c58b0006) (w 0x189c2b484bf136e 0x26de6a1869703f2 0xc2c3814502d6 0x26dc1338140828b)) (q (w 0x2bc40188ffb03ea 0x1a9c29441418542 0xac065811d03a2 0x2eda0a0c2a10282) (w 0x26dc81783691e8a 0x3a5c0188ffb03ea 0xa847c181410bea 0xc2c386a9028a))) (q (q (w 0x3ab40e88be684cf 0x1bbc13380cb023a 0xa847c181410bea 0x161c00186a9028a) (w 0x30020a2c9990283 0x9342f9826788f6 0xc40fa837115e2 0x5243538d2a94b3)) (q (w 0xac08e837103a2 0x14c42b3814514b2 0xc0a086df0a6e 0x12dc2b541418b0e) (w 0x15dc4068ef506c2 0x282456b800b0dc6 0x28244cb81410b16 0x34a425741458282)))) (q (q (q (w 0x4740e886a70a52 0x2e9c2b38a590056 0x51400482a11f06 0x161c0a086e31412) (w 0x142c2f141418006 0xeec4d841458a0e 0x2efc3618d210de2 0x2bc4018868d1742)) (q (w 0x1aa43ca85ed028a 0xc0a0858b1332 0x2bc40de80308777 0x23dc1e488ce837b) (w 0xeec2c581bc895f 0xc0a085ed028a 0x6f4555816a837b 0xc0a085ed028a))) (q (q (w 0x213c40b89128283 0x246c48a89191f7e 0xc45d08b1f06e6 0x6f6001814515e2) (w 0x11242b484b71215 0x2e1a1ddc3e1049e 0xdcc128891b0aca 0x24542e2842f1232)) (q (w 0x6f47d286e10dde 0x5042c3803107c2 0x244c507891a8a53 0xd84216891504a2) (w 0x9427485a50a52 0xeec220856b0192 0x6f432c804f1f4a 0xc2c3803107c2))))) (q (q (q (q (w 0xf62027cbad0282 0x13c005847b049e 0x161c01883e1073a 0x19642f981410b0a) (w 0x6f42fa86a902de 0x40bc2e2404f8006 0x161c15080311ff6 0x13c1508f830dde)) (q (w 0x6f42fa81410d52 0x161c52c404f8006 0x14e429885670016 0xc02786df0a6e) (w 0x141c6af8144809f 0x158c018843d0af6 0x165c2be83df07c2 0x13e0a08003009e))) (q (q (w 0x30642c389b70061 0x13e0a0804f0006 0xc2c38a591331 0x159c29885370dbe) (w 0x1c6a027c58b009e 0x16947f5416f963a 0x1a341368aa11752 0x17b40a0814502d6)) (q (w 0x2e52027c003009e 0x506015800b0546 0x5ae02786d50de1 0x15dc77a89af1c01) (w 0x6f47d28bc6837b 0x13c2dd86d506e6 0x33401890030006 0x17d402786dd19e6)))) (q (q (q (w 0xa8e2c3800302d6 0xb2c1ec8d0d06c5 0xc476d81bd07e2 0x3340189003019a) (w 0x1b542c382a319e6 0x17d42dd85bd0dba 0xc027816b0bba 0xa8e57e8ac0837b)) (q (w 0xc40298b5308f9 0x24467980cd1d6a 0x5ac2f9801720ee 0x16142c389dd140a) (w 0x16fc36e86db0daa 0x14e0de8003009e 0xc02985ed02d5 0x1bdc052801280a7))) (q (q (w 0x1b5423a90610a96 0x4740a040918db6 0x16fc2dd80530196 0x13e001804f0b7a) (w 0xfdc77c40538b12 0x50634b8626819b 0x75a0b5cb6b105d 0x2dfa0dec1cf0882)) (q (w 0x73e0c9832909ee 0x2b2a1b0c6971b85 0x5f417d80750f62 0x17fc378407588c6) (w 0xe7681288da86c7 0x22f21ddc7e71275 0x23ac473888b00ea 0x1eaa1ecc8ef10de))))))))) (q (q (q (q (q (q (q (q (w 0x240a21ec3771672 0xe1c527447b8a9e 0x14a6180886888fb 0x3e0a2b1c283146d) (w 0xfec77c4567853a 0x15a62de86e087f7 0x20122bdc1910bd1 0x6e4113457d99a6)) (q (w 0x337a0dcc26f084e 0x400421742278806 0x88c36245978856 0x772346c27103ba) (w 0xb8a0eec27102d2 0x17dc0ea4271863a 0x1b6436a900683ab 0x1aa6525893a8d4f))) (q (q (w 0x345237bcdd31dbd 0x89c38747958022 0x17dc2bd42278e26 0x1ec612d889c8af7) (w 0xea411280ef0771 0x3be214842f1dee 0xee62dd85f506c1 0x9c23f3c2f912b5)) (q (w 0x1aca138c2930106 0x25ca317c2590c5e 0x8540ff49039b56 0x1b542df882e9217) (w 0x5260a4819c92b7 0xd5e062813706ad 0x235a4b9cfe91b59 0x4e448a483b9076)))) (q (q (q (w 0x4e646b88c111d2 0xb424cbcfdf1145 0xc24d8c7d31506 0x2af45a449b78b26) (w 0x222c189886e9413 0x3f406a8748949f 0x23dc7da8ae681ab 0x25444a68943119e)) (q (w 0x1d262c4891a81fb 0x1b9c14a83a11c59 0x2d1417589550b96 0x2b9c3338861145e) (w 0x244c2d7862b0e92 0x1dec3f64943922e 0x1224276851102c6 0x6ac10484c9026e))) (q (q (w 0x172c30986150d62 0x2d143d48b3512ba 0x218442f8863145e 0x2f943338ce3141e) (w 0x244c2d7862b0e92 0x162407e8943122e 0x8a40d440fd922a 0x6ac10484ed086a)) (q (w 0x172c6f589c10d62 0x283c5a287a9166a 0x28bc430885f10c6 0x2b9c67185af0c56) (w 0x102c2ab89130cce 0x245c48a80fd0e92 0x6a63338dea81fb 0x346a114cafd1059))))) (q (q (q (q (w 0x1c4472084358afe 0x26d458244c98dce 0x16a2276c2f502fa 0x17323a4c70f09c2) (w 0x1dee0a98da70b56 0x1f4c3a38c5d1001 0x2b2459982a7071e 0x2b8c50085af156e)) (q (w 0xa9e5168e0b02b2 0x1fb60b2818b03b1 0x924a1c00b0126 0x13744aac3a91eb6) (w 0x2074250849f0256 0x109a4aec3390022 0xac13481db1482 0xb7c0d149b5805e))) (q (q (w 0x26d64da81db084e 0x283e0c8826903b5 0x25661d489590049 0x194250849f09ba) (w 0x494005881d08de 0x44753807d0232 0x24a03ec5f70672 0x13fc8308a451486)) (q (w 0x11cc4ae84a100c2 0x17dc507807d0062 0x26d203ec3390022 0x114c1d4802504de) (w 0x11c473644dd9942 0x59454880311286 0x9a459b44ff8012 0x11ac23680310126)))) (q (q (q (w 0x13fc65084dd093e 0x440308065013e 0x2072049c07d0672 0xce4049849f8262) (w 0x5a428d80248127 0x21468a80831886 0x4403e8065005a 0x24c19c8125103a)) (q (w 0x13740048e6e89bb 0x44049802d010a 0x1b9c7be409380fa 0x13760b282970756) (w 0x3eca02fc58900bd 0x250e19c80110236 0xaa224fc339093d 0x109c2298c9908d6))) (q (q (w 0x32840b481c9004a 0xeac37384dd06ca 0xfac2c981c486cb 0xd942fe807d0686) (w 0x1fc24f8065013e 0x4419c80931286 0x5947a68b9086cb 0x25642298ca108d7)) (q (w 0xce4008881d00ca 0x9224fc365010a 0x4c424f49439c9e 0x11c427e849a893f) (w 0x2c0b28f4d0062 0x19404f895892bb 0x4ac4aa409f8672 0x27e19c809f103a)))))) (q (q (q (q (q (w 0x251c49c89891281 0x126c28d809e92b3 0x4424f895d08da 0xd9404280810672) (w 0x393c28d8bc4813f 0x10fc24d84fd1482 0x21400886d50dba 0x131224fc36508da)) (q (w 0x3eec22484d509f2 0x194095881c89f3 0x259c0d1481d8672 0xea401281691c9e) (w 0x127c27c849b08a6 0x44004846d0a66 0x1f404985ff00be 0x13e640e8365010e))) (q (q (w 0x196427c846b0015 0x2042fe83390022 0x27c0498365010a 0x13e62cd803088d7) (w 0x2984204495d87da 0x14cc00581651e9a 0x21c04083390dae 0x114c15449b5810a)) (q (w 0x7cc0fd80250016 0x11c41ca829506de 0x1122154c0310812 0x114c25c846d093e) (w 0x393c0b280250016 0xaa4134824903a6 0xce4008895d136a 0x17c40e80d1010e)))) (q (q (q (w 0x20403e80930bfe 0x27c2358365010a 0x393c22980248127 0xbc27e81a30936) (w 0xc41348de2813f 0x2140438011013e 0x1374005846d0756 0xd9440e80930102)) (q (w 0x14cc2a5407d80fa 0x1f603e8a9a8127 0x3d84734818d02e1 0x4403e82750672) (w 0x88455f81b8813f 0x49404f8223042a 0x9d47b08e690062 0x27e0088339141e))) (q (q (w 0x33520d1cc8320cd 0x6e6208841304a6 0x85648d8a5d1fc9 0x1b54110c5f5039d) (w 0xe1c66142538db2 0x1c3c1d18b708553 0x11ae37183658e22 0xb9417185911e19)) (q (w 0x69c77f449f8db2 0x273435981350412 0x8262198468834f 0x390c0d88099055d) (w 0x203c4c0878b0f4e 0x25c204cc281100e 0x33fa22fc45f08c2 0x3e4a230c15f0c76))))) (q (q (q (q (w 0x194c5b844dd810e 0x18f4713481d8e26 0x25c61508afa92bb 0x29cc1e482a310c1) (w 0x343473d836a8547 0x29660c78e3e936b 0x303a541cbbf1541 0x147c8064a8595be)) (q (w 0x31f456f8baa9537 0x2ade5c6890c9557 0x2afe1de83691555 0xdbc1b481151ad1) (w 0x22f46f988ce9583 0x2b7e2c48ab695af 0x17b48244afb9236 0x16f421d8aa4963b))) (q (q (w 0x20bc020816a954b 0x2c7e774803082d7 0x34b259bced10c3d 0x33fc6984b398c76) (w 0x12ac33a861296d7 0x19d637186f48c27 0x31e46428085137d 0x2e5676e85e6971b)) (q (w 0xa4c7928f3b039d 0x46c02541cf8bea 0x46c2a5404b8526 0x1b5c5d5c14503ae) (w 0x17cc6178bad8daa 0x13fc0054bb788ea 0x4419980850102 0x179c1258ce489ff)))) (q (q (q (w 0x2f9e07b8582978f 0x1d42151c06d0545 0x12823a8c01f03e6 0x126a5f4c5210bde) (w 0x17e468b4c058a42 0xbb414082a89813 0xa0c50342a98792 0x33bc01f87a4940f)) (q (w 0x149c060806f00ae 0x1b3c5be403f8506 0x5f438e8ac710c2 0x1e964c9881c80df) (w 0x207629085fd0941 0xd9238bc97d0e2d 0x10d438847a58f4a 0x19fc2eb49938e1e))) (q (q (w 0xa1c3998c550ea6 0x3982563c6cf050a 0xe4a5bec2fd02fa 0xabc15580df0422) (w 0xec61d88bfa8727 0x25cc07a81431b3d 0xa546d18219004a 0x2fec371871309ce)) (q (w 0x3d46cf49738742 0x10c7704c19803e 0x306463480251a12 0x1c4c2738295000a) (w 0x30661d08bfb0dc6 0x25ce60c805312e5 0x19d260cc02f080d 0x405c48a46758662))))))) (q (q (q (q (q (q (w 0x15fc2e084c09887 0x164c38786210c46 0x1c4410b85770d06 0x1b8c7108b710c96) (w 0x111c28c84c098ab 0x111e31189910d8e 0x1af637186bd0de1 0x16443e988130ba5)) (q (w 0x315435e86ab0bf2 0x1a1c01886810cc6 0x87410b84470d0a 0x16042bb871116e2) (w 0x192c3718e210afe 0x174c14188d68ba7 0x2ada2e9c6e30f4a 0x22a2355c5770b22))) (q (q (w 0xc435585d31e0a 0x85c22386870d0a 0x2dc42bb8711043a 0x3884325857f0b02) (w 0x201444945d38dc6 0x1a84155468791da 0x26da355c2a506ea 0x285235ec5951ce6)) (q (w 0x17d430848058672 0x37c64849b78bda 0x5640008d990556 0x312c4d28b7c942b) (w 0x13fe23684fe934b 0x2c4a40ec0111039 0x1ef47034b7d93ce 0x315641f89e71082)))) (q (q (q (w 0x230a62dc31d1899 0x3b5a635c8d90512 0x10fc004802309ca 0x31b61098278887f) (w 0x21e25fec5bb17f9 0x236c47788c7159a 0x21ec7e1887898fb 0x324a43cc5af0b5a)) (q (w 0x13345a44c858b76 0x32462398bf4899b 0x3212649c9f30855 0x1b02654c1930be2) (w 0x2a1265bc64d0a3e 0x13545fe443d887a 0x1a04010864d0d8a 0x135626a861e950b))) (q (q (w 0x2b1230cc6190bc5 0x20fc51689e717ca 0x32647954ac59082 0x27662fa89d897fb) (w 0x16ec01881bd0ff9 0x234417f8736837b 0x1ff65f2894f1106 0x109c0e4804b057d)) (q (w 0xcb40468119021a 0x3f124a7c6e70756 0x24a661c6df052e 0xafc0b2800b1e92) (w 0xeac196894f1986 0xbfc46840938dce 0x3b3448b494f9106 0x942738a5699a7))))) (q (q (q (q (w 0x2a5c15f80630446 0x1b9c1d5832d0532 0x179c0db843080c7 0x255436e8f4901e2) (w 0x3c8c15e82c1134e 0xeac1968a5709ce 0x18e03180930dce 0x17ac34a8f3d0805)) (q (w 0x2ff40448cf300ce 0x3c947958db91e86 0x2e8c03182930326 0x9bc6f1406393b2) (w 0x295c2738403004a 0x2902049c0630756 0x6de7a485eb023a 0x28ac53280f12065))) (q (q (w 0x3c61d5832d04ea 0x7240e380ab0379 0x2c218842b04d2 0xaf44d382950532) (w 0x194c0958065178a 0x3c4049865112fa 0xcb41d586e700c6 0x24e1f1836880c7)) (q (w 0x1862055c11b1bf1 0x3c62dd84db1da2 0x4ae5d1847519a5 0x6f636b86df1b61) (w 0x19a025c04b1985 0x88c3df81bd1faa 0x64467241c7803e 0x46c2dd8f310bd6)))) (q (q (q (w 0x6465d1812b0a96 0x75a0e4c0630cb2 0x88c0b641d7828a 0x13f47988ce08c33) (w 0x1b54373849b0cb2 0x1c08d8fd308b2 0x2eca329c0410532 0x1864329895589ca)) (q (w 0x152c66981c90026 0x7260028ba30256 0xaf437383b70cc1 0x141a381c702d6) (w 0x71e02080890532 0x194e6e987491a35 0x196409986e7058a 0x46c0e381910806))) (q (q (w 0x4ac2a580410532 0x12620e3c1c91746 0x17dc32e84e509c2 0x71c11186190322) (w 0x6460028cd30256 0x16ec68483a10cb1 0xaf44aa8de0838f 0x17dc00983470c32)) (q (w 0x7240c881c703ae 0x2240028cd30236 0x4ac2a580490082 0x6ec7ae41919746) (w 0x39b42f480130386 0x71e2f789bf03ae 0x112c5628f07122d 0x24620e4c51b10b6)))))) (q (q (q (q (q (w 0x346c48b87498272 0x2a6412383710392 0x3c64285869d0062 0x384416282c30386) (w 0x71c02480890532 0x75c2dd86d50082 0x152c08d8e6d0026 0x1c0958ba319a6)) (q (w 0x28047df8f948387 0x1ff4430885f168a 0x112c0e48a971f4a 0x7261b9851b10b6) (w 0x7241d48d1b0e91 0x2a641238371122e 0x3c64285869d0062 0x54c0e581bb0582))) (q (q (w 0x1b542dd80130386 0xa640eb8e6d0b56 0x1040e380490112 0x334c2a5811b000e) (w 0x25420ddc12b1746 0xeac0e1cbe51f7e 0x16ec1a3841b12f6 0x7261b986e11c2a)) (q (w 0x18842f58ccb0061 0x46c0e18f3117f2 0x350c25a80308387 0x2b920e5cf310c3e) (w 0xe546f081cb1f7e 0x72436a86e70386 0x70e2a583730236 0x188c2d58fa50e6d)))) (q (q (q (w 0x92438a824d0bd6 0xc426085a1085a 0x116424d84fd0b4a 0x26ec0b680230436) (w 0x3854162834702a6 0x1040e38299000a 0x301c009811b000e 0x246a0e4c54b0112)) (q (w 0x72e41f89e717ca 0x400c0e58f310c41 0x72436a8457049e 0x20fc50089e70386) (w 0xa6400286ed1082 0x1040e381910092 0x224603811b000e 0x17dc5d1812b0a96))) (q (q (w 0x126a020ccd30376 0x245a0c8caa30b42 0x29e448b40418082 0x1a5c54c902705d6) (w 0x75c65385ef0cc6 0xc4679808d0096 0x16142c6858f0082 0x2e8c095854b0236)) (q (w 0x634009404199a6 0x2e8a025ce6d0bce 0x199c43d408d8b1e 0x151c02041bb9106) (w 0xba46038a788387 0x304c732824d0cc6 0x70c2c685910062 0x1b6c02585f7011a))))) (q (q (q (q (w 0x14d4299800b0dbe 0x4ac6698041122e 0x21c47d840419746 0x16f423b8baa8097) (w 0x65c60185e4811b 0x16dc62b412b8b7e 0x71e5e489b48387 0xdac60a80eb0049)) (q (w 0x72e77b8bda8393 0xb0e2cd8ef90b39 0x101a20dc4030e21 0x16761b78369022a) (w 0x69e7af863f034d 0x1696016802f0809 0xb022dbc3f11ad9 0xcc434ec9bb1292))) (q (q (w 0x1b9414a8b53072a 0x167408a84f88e93 0x101a27cc36906de 0xc2203c02d0b36) (w 0x10c1b58407023a 0x259437085c10016 0x13e44dd81fb058a 0x1d243728295063e)) (q (w 0x101c34e82be880f 0x400a203c6e5052a 0x303227cc295206a 0x170415b80230982) (w 0x1b842a5816d0c32 0xade0178295195e 0x188431384db0981 0x1b6c29985310b37)))) (q (q (q (w 0xb1416082b70d3b 0xfc41268cf509f2 0xbc0fc900306d2 0xade20386e5052a) (w 0x1892203c6951705 0x303a27cc6210a0a 0xdba282c2891a1e 0x29d44ce4749852a)) (q (w 0x227c1778281161a 0x30623fec93d11a2 0x16cc0c24871805a 0x13bc35849498b5a) (w 0x33a437f44ef8cd6 0x269e3718c3692ab 0x1b124dac3271e95 0x2fc40ea84912106))) (q (q (w 0x17a4774803104d6 0x7620eac1930be2 0x13ec00a868d02e2 0x17a4044807f03aa) (w 0x13dc4df8cf30b7e 0x17c45bf8f110232 0x1654018407f8326 0x10c411f827883ab)) (q (w 0x294c318426b8856 0x75227dc88f1182 0xfee1fd81d58b26 0x18c6032831d0581) (w 0x246c3348f051229 0x27662b6855c8d1b 0x195c35f90751099 0x259232bc3ab1456)))))))) (q (q (q (q (q (q (q (w 0x374c264484d8ff2 0x106a53acfa3142e 0x198c4c8441b8766 0x2a5e1d5871494f3) (w 0x3d8a54ccb950bc5 0xeb475c4ac584da 0x286e50d86c6875b 0x7221d6c3ad16e1)) (q (w 0x10ba0e4c4e71ba6 0x7525a9c26d07da 0x16bc79a4b8394c6 0x2eae38c804e972b) (w 0x2e540ae815703cd 0x37ac255896f0f1e 0x2bac41487a91382 0x20541e583cd0c56))) (q (q (w 0x55c5d588ac82af 0x38a47aa88b51146 0x18ac575882b144a 0x17cc23a8bc682af) (w 0x1e8465d839c83cf 0x474394439d8a82 0x178c0a6819c916b 0x3d440ea414d8bd2)) (q (w 0x22241418884833b 0x2d8c2f68002972b 0x22a450388e89757 0x2ece46b888f1222) (w 0x22344738a071201 0x247a480c8a711aa 0x22ac4758891140e 0x281c49e4bc591b2)))) (q (q (q (w 0x22e447288f9113e 0x3dac24289e091cb 0x16b40be8acb02be 0x268c3c487ab145a) (w 0x87422344858f5e 0x3bc43634217842e 0x24f652e891a888f 0x21dc46280751255)) (q (w 0x1b3429388ff1126 0x5e409f49e18da2 0x1b34324874718ba 0x16c40488d70da2) (w 0xabc22789a90422 0x28c458685cd0556 0x1b3435686fb145a 0x24442fc88fb0da2))) (q (q (w 0x223c0af83070bda 0x2eac4878b630bf6 0x4fe37189dc80b7 0x18cc6668c3515e5) (w 0x26844d187b7185a 0x1e8c3ce89131762 0x1aac1e18ab10ba6 0x23a42968dc911ae)) (q (w 0x246c36886cd121e 0x4fc2f689110b1e 0x2adc61b8873060e 0x17ec5d5888f0dc6) (w 0x28ec45445d396c6 0x274c45445d38ba6 0x1e14516805b1352 0x21cc17d800d0362))))) (q (q (q (q (w 0x23ec44786e3184a 0x174c52988c10bf2 0x2d8c2fd85ed1222 0x22a43468b0480b7) (w 0x13ec3d784851346 0x223c48d86d10d9a 0x195c5fd44fb9182 0x16c35083310756)) (q (w 0x17ec37184fb11d2 0x17e447d8ab70b1e 0x2d8c2f68bab1222 0xefc282405b8ba6) (w 0x174e03a88aa89f7 0xc1c00682811061 0x22a43508a530b5a 0x223c48888c110e6))) (q (q (w 0x17e42f685fb11f6 0x24f2324c05b16c6 0x1d4282890d0b1e 0x294c2d682fb0512) (w 0x223c460887311ae 0x2d8c2fc85fb11f6 0x1d6324897300b6 0x19265b185ed1221)) (q (w 0x195e63f807580ea 0x118c3b08dc911ad 0x22a42428d028d1b 0x24342c78a391236) (w 0x230447485ad0d1a 0x17ec37188fb111e 0x192403a8b630bf2 0x28ec5d940758cae)))) (q (q (q (w 0x16c5b185ed0bf6 0x16e3718dc900ea 0x16a324c54f1155 0x16e371807513ba) (w 0xa4c14c8f491531 0x6360c689d680eb 0xa666e782f11149 0x244c4888d4b1181)) (q (w 0x1a72178c915111e 0x1bd232bc9651e06 0x2212346c6f11ac6 0x222a355c8a5061a) (w 0x1aae35583070606 0x1aac437852910d5 0x13d627a88828a53 0x88636f86db0441))) (q (q (w 0x22cc4cb90211109 0x229440a88b29063 0x1b5c84349979162 0x275e2c783429353) (w 0x304c7998b751351 0x151429a853312ca 0x18142c685910a8e 0x3cb47a28bb29353)) (q (w 0x1b5c4d485ed0d1a 0x151c29a85330a4a 0x89a2a3c58d0b22 0xaec78181eb16e2) (w 0x275c37a81cd02a2 0x151c2fa85fb0312 0x259436f86d70db6 0x1bc42c685910062)))))) (q (q (q (q (q (w 0x3b8c1b441898dae 0x7360fa83e106e2 0xc40e6883b1231 0x14d44b286df0b1a) (w 0x1bd419d82eb0a62 0x7ae0c485910dae 0x1b5c0b9902f1e25 0x5442a2824e83eb)) (q (w 0x1b7c36d8031032e 0x7d42c6859112ca 0xcec37881eb0c0a 0x65e0c486d70dea) (w 0x2f8c0a881df1a21 0xf44282872502ea 0x37a43dd87a7108a 0x204c42f87590da6))) (q (q (w 0x300c32b905916ae 0x259436f85250db6 0x22120f5c5410062 0x274442288af188a) (w 0x1eac40987a71bd2 0x3ee45ab90590da6 0x54c0b980230982 0xc40e6854103d6)) (q (w 0x246c48c858d0b22 0xcec0cb805b0bda 0x1bc44ee86f505d6 0x1b7c29286d70312) (w 0x14c429a853312ca 0x1b5c61241898b1e 0x118442a41978312 0x7361808977070e)))) (q (q (q (w 0x7ae14083c9146d 0x7d629a832b09b9 0x93e36b8a3f1221 0x163c47c81cd12a1) (w 0x21c4560869c8577 0xdcc41c8a6d03f6 0x73402c815f03d6 0x259436f825b0792)) (q (w 0xbbc0c4801703ea 0x245415d88e90e32 0x73446741eb849e 0x93c48a81eb117a) (w 0x223c0c4801703ea 0x3de20f5c1971152 0x1c4c5b88f0b205a 0x18447e38373142e))) (q (q (w 0x246c14086d70792 0x1bd4175853100b6 0x163c47488a90dae 0x5c0fa88c1111e) (w 0x7ac02d89150312 0x62436b8d37032e 0x32241e4806e832f 0x174445288851172)) (q (w 0x1744838818880df 0x7ae36b86ad032e 0xcac0fa8a8f002d 0x7d60c489650dbe) (w 0x3edc48c424f9182 0x2d5c3e987ab1a82 0x195a15dc17d0ba2 0xa0415d858d0b22))))) (q (q (q (q (w 0x118629282eb0b1e 0xaec23085911de1 0x163c17585250502 0x8443884c08577) (w 0x228c5ff87f91386 0x389428286631d86 0xaec45c8b290792 0xbac29989650a4a)) (q (w 0x5f429885d10b1e 0x308c44542bb91d2 0x163c15d889f110a 0x7d429286d70dea) (w 0x65c12781eb122a 0x7ac02d906e83d7 0x34dc0cb85d10dae 0x1b5c61281890dae))) (q (q (w 0x9240d041978312 0x22146a588b08343 0xe9402480d083d7 0x39ac1238cf706e2) (w 0x1ca42858b210d4a 0x41c20fac29b07ea 0x139c0e5424f9b8e 0x72e731880907ca)) (q (w 0x1c4a15dc47710b9 0x1b8c26d865d044a 0x33e2230ce4100b6 0x59c01284c909c2) (w 0x16240278b3f1f06 0x19c371800308c2 0x2c29b856880cf 0x13c3718b3f00ce)))) (q (q (q (w 0x19e23080030b12 0x19c010840316a1 0x13c371822700b6 0x99a033c05b0b12) (w 0x2e9c15a85871806 0x2d8c2f986e10a6e 0x40bc37085370016 0x100c3898a57167e)) (q (w 0x33cc0338495140a 0x162402786e308c2 0x321a033c05b0006 0x217c39285cb02be) (w 0x2dec3dd87b9168a 0x59e460888f07a2 0x17740b3832505c9 0x277c0b342678b56))) (q (q (w 0x235c2d58a0504ce 0x2dc74086e11236 0x27cc4d7856b167e 0x100c3898a5706e6) (w 0x13c37184950c52 0x14e402d80030b12 0x3a4c10a40b780ce 0x1c4c11290551252)) (q (w 0x89c4f785390e1e 0x19c05b86e3009e 0x19e02d80030b12 0x1bd451c833d044d) (w 0x162402786e300ce 0x1d2027c57700b6 0x3592033c6dd052e 0x5c203ac32904a6))))))) (q (q (q (q (w 0x546788aad0436 0xca41298d270ace 0x79c52140b78bea 0x228418188bc82cf) (w 0x17a20b8c29910da 0x2440b341e7937e 0x59e08e8af08123 0x8567a4854916e9)) (q (w 0x99e7a183e903ad 0x271414e829f036d 0x258423c811d1ff2 0x85641e8214836f) (w 0x4740db86dd1ff1 0xcac4b08479042a 0x1b7c5438964836f 0x6de1958087036e))) (q (q (w 0x85641683871021 0xa5e67985db1cb1 0x10aa040c08119e5 0x37040ea429987ca) (w 0xa040af8ae0853f 0x118674b86f4856b 0x1ca42ca85931cc9 0x292224ace5d07ea)) (q (w 0x2bf457c82d70c02 0x37ec430828b051a 0x36da16bc5ad0e3e 0x2fc4c744dd8452) (w 0x14d674b89dc8a63 0x14de0be82ef1949 0x356c0bd8a5504c1 0x1e14409885f035a)))) (q (q (w 0x21c24f41ad82fa 0x127e11f8f1a84c3 0x18e1d5806317f5 0x14e6170823d03a9) (w 0x42c3288467029d 0x3924024800b03fe 0x945ef86d51422 0x10ac3cf8c6d0426)) (w 0x1f241cd85c50852 0x1ce2024c3df1a9e 0x127c215410b877a 0x14f8862))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16711991515),(14,224855228514332),(20,222656339492894),(26,767561212363858469187100270645),(29,1270064574820999191),(31,225331383500390860229234073619),(32,136354945474712),(34,604186374962882274493014966424),(36,76473413397078220654174386),(37,136353804779672),(39,139104932937947),(41,16711901371),(44,76776087785508279439130748),(45,16980582641),(47,136355080093915),(49,1139537712271237289),(51,8560329699924802691240),(55,5152326308581462196244655236374580),(58,136904701305001),(61,421968579764885573702909716409178833223698),(62,905329640121639065),(63,596756921559801500884354351273),(64,1040456322921996439),(70,1044962121573089475),(72,9187523510828929720488),(73,7121289991998116544671),(76,883906115040616682517260697625),(79,596757225156414555084433989785),(81,136905573703833),(85,64684320570944889342320776),(91,75264155612629259081031832),(97,7017939052736485233372188291481618),(102,140203236221103),(103,8855301946572114747451),(106,351306061917151256),(110,53175285961242823747539360430483111965),(114,138554169589859),(119,76171071311253015941808304),(120,8744815164409612288203),(124,1139544861915701435),(126,9150666053128065302652),(127,1297054836503805975),(128,210015244001311),(129,131956831412335),(132,15827585656013958889494),(133,860291441200439404),(149,8560329679583434801315),(154,195720317820963),(156,8855301948775836131449),(158,10994736877532027912235),(159,139104932602039),(160,8671010170415783207082),(162,127558852821199),(163,1117010368755318838),(164,819750801170038951),(165,1116985074618114085),(166,71939646596761014915940520),(167,72542670466868098660343968),(170,15237474504785585840163),(171,445696801706969278885585698857),(173,1342130966160039973),(179,1044962122311254207),(181,604170356437490934879188353175),(183,572025879535517756),(184,864791196094103609),(189,1612358492499599401),(196,9187446938639141339288),(198,8523413693780588830883),(200,995406031856615560),(203,1121514518876848308),(206,17114734782),(208,1035932929870856359),(209,71032730740510171787002023),(211,7464808181607999058490353017741340),(212,1630372891680661578),(214,69122431924164990154357539967621996580),(215,136905372278937),(219,1121523315238166681),(220,435574391173384216986078426828597522317337),(221,9371999915327724838936),(222,950360688592978072),(223,12953542825),(224,14362042451),(225,1878057675569782834),(226,70427529906895064424325273),(227,76169411041232688092954773),(228,8744752092571600642226),(229,9408979025203169861819),(230,563012080190791721),(231,9187518998431061680297),(232,1058450378587398298),(234,2089134),(235,1044962122311188638),(238,72846340749793457857699976),(240,104576031414278396456689707),(243,8892375605648435757214),(245,4746529556447687467993549469286450),(250,631425893449125689645711450295),(251,230905965559870),(258,4464382312605236477972),(259,114859537981652103437107245),(260,12027664488512367419461),(261,8892199942722308923552),(266,314474551308705530535108558884),(267,4888650045274046722056785977778332),(272,1121523314969731241),(275,626471413208890030131168886964),(276,20871897150),(277,1914091971288031279),(278,115463336817676664395079716),(279,563006582632587305),(280,1342104577746755623),(282,8892389095555926024367),(284,7464694291124310845380987174928431),(295,9187577558973266862233),(297,1121531012893302953),(298,34155032438498081972142108),(302,14020606465495427686492),(303,7932973754488771240105),(304,1103500118555287705),(305,968380583385440407),(306,71334150498142738969821340),(307,70126220951342272185098423),(309,72542670466868098928804000),(312,855784546662342809),(317,1080969476504428716),(318,9372062987717371166783),(331,8597223194671573516441),(332,9408708775686597705888),(335,17114652865),(337,680113367083835445),(339,229256563875893),(340,4686035980413466746900),(345,762654482295209178314668474392),(346,3984938117768413618217),(347,616565171888968467605315977368),(349,1071984270166909123),(350,846777897163456660),(353,140203236450494),(355,13020602547),(357,1135019818925662388),(359,1022646675111050293410137563159),(361,767580859659038056000489144342),(363,2576121062818127341133536233373734),(376,72544183289032227680829490),(379,105565331324985),(417,139654890127590),(422,107900798860221099312390203),(427,427441509965115563361383630296997228150802),(430,927847638929727662),(431,9335110951675620638893),(432,8671014676765800259753),(433,136905573867689),(434,139104597409979),(435,14094393464880413196415),(444,11364045562174008369188),(447,1711436585461309485),(457,51177793126404014430159200165374083108),(462,1042415033397305526545406034002),(468,112163139592373),(470,9335137990316217794720),(472,139104060088493),(474,136902688121001),(475,1135019818925662394),(476,1121525515335098537),(477,41875347351332480070178413284179279970),(489,209465488818238),(491,1720444884227645487),(492,38219645809705563672320320992006635570),(493,309507981736482249234144673822),(494,37783101291020471216021545),(503,140201558548671),(509,17114652855),(510,140201558532279),(512,206716306726967),(513,131957302050973),(515,8671010170416655884454),(518,103366643826847),(524,136905573802153),(525,9335151511563211808925),(527,7121258451955640090760),(530,68311909709058663345578142),(538,139103053521077),(540,128451984265228652957433923),(542,42206883539462937301948135597532438566),(543,8670893063630996660410),(547,8892393622246639665310),(554,1085497264380952734),(555,69823804830816952525275294),(557,628946386297831065546191716510),(559,31132533399492327435911186),(560,16711614516),(565,139104932954299),(573,1053952271081725977),(574,4612100385330925314068),(577,7121289990348714778777),(578,93997782833115113118408745),(583,15637995717),(585,100063678767145),(586,140200283406519),(599,9298023804342151118911),(601,572025879401054268),(606,14020390286112150356027),(609,1144051210993402086),(612,139104932954293),(613,1558295504352813082),(614,111225344855146434646253609),(616,7220852289221464919815161859260444),(618,8781713157805590585549),(622,4685765762786557075494),(630,272377942098493339841698537508),(631,111234383782268798545707087),(634,9372081028507381202968),(635,574474002033287802400930152614),(636,1062978719843999914),(637,29621708139352918277414950),(639,574469165407708167345565540503),(640,1040445327000658083),(642,29621708125842119395303462),(647,132507057873052),(649,1040437629345521833),(654,131954281685163),(657,8855428067708821373088),(660,864790095777169465),(661,7010587002960048496790),(664,225328664007592532174134542363),(666,136902151168052),(667,10920936392637800587272),(668,9408695262688423854257),(669,119861130453155),(672,102266796671027),(688,8633941016591847006318),(689,160950945671178494502137888804),(690,131957099847791),(701,8781690621113876734121),(702,4169446081556575068201),(715,623980117481228583114309370012),(716,140203705950383),(717,71939757254718455763452074),(718,628931575333132726761755623594),(722,1144028117692047546),(731,8670811988391068295322),(732,616564265748123183981583212737),(738,7121289991998519263407),(745,35560499976020426369694405743488606233),(776,1080956278068961333),(777,109411771653785653128945743),(779,1148550408681480350),(780,130303403532450),(781,11363757365882918445097),(782,11274723365),(791,13577312605488443564077),(792,73751411796522344006262937),(801,855785096552505507),(804,963869281203159065),(809,9335151509910924468384),(812,138554573168874),(813,71939757254703061325463722),(822,140203907358895),(826,139104932602037),(829,1751970081485447198),(835,93095331755526077289029685),(839,37782916823580283876319273),(846,8781708643209840279722),(848,12080971813),(849,112161730027669),(851,74055377348943474150629534),(852,13209003790334295916614),(853,864790095776391193),(862,17114685633),(873,237501088940082),(889,1121530461124223145),(891,73753219748578353382531220),(899,1711436584052072493),(902,9335174003719872667816),(907,9335151508813493272732),(912,1720444884026400827),(913,93698614028676679063814200),(917,213859441066002),(918,563016481458847800),(919,216058464321554),(920,26374594578),(921,218257487577106),(922,220457182003228),(923,544994935116857380),(925,233653469462564),(926,3547457),(927,227055728476210),(929,213310356422684),(930,1062978720179642575),(931,217708402933788),(932,846779546430947482),(933,222656205258780),(934,8892199941622730186912),(935,213860246470686),(936,9335124487216131694765),(937,217708537167902),(938,130869835760325128897200163),(939,233103042428978),(940,231453774987314),(941,8892402629995650359469),(942,3252501),(944,31133455732202860324511785),(945,3219739),(947,235302065684530),(950,3514715),(951,3547451),(952,3383643),(953,14314907612571175788578),(954,3219749),(955,3252517),(956,69827377897575),(957,107603105867361763047284804),(959,3252519),(963,3449129),(964,3481897),(965,3547433),(966,3186987),(967,3219755),(970,574473699359187614264108327065),(971,229253677752355),(975,869299194036461723),(976,3449141),(978,139104597401787),(979,3547445),(980,3416427),(982,14362935417),(984,9297915686064317014065),(987,3383611),(988,3416379),(990,3416411),(991,1067454278904684692),(992,3219773),(993,93696436745360302324047897),(994,1603350193397932105),(995,136905372475561),(997,4665429632827736160532455779426356),(1000,73753109108662251763941538),(1001,229254751731762),(1002,3219787),(1004,132505916776608),(1005,107605171330660042675683368),(1006,3187015),(1008,3252551),(1009,3187019),(1010,3219805),(1011,819747499278868537),(1014,70124486763725866201800840),(1015,3383639),(1017,3449175),(1019,72846340961481333518287016),(1022,628943059906972537670456557621),(1023,114856808165338543607906412),(1024,418884248469340188),(1025,96716463916148333144834089),(1026,8892199942721033732249),(1029,8892199941072571670681),(1030,139104597270716),(1034,4685981960308353646633),(1035,227057674887275),(1037,3383659),(1038,1085478024403820697),(1040,38387453542908282603651134),(1041,572023677492092969),(1042,1121530463137636536),(1043,93090719474970923953963037),(1046,28186763326),(1047,73751264213560905136619668),(1048,4868253730073178684393157892251700),(1049,11363757331797856657449),(1050,9187311813598091051032),(1051,76171182144862937689981130),(1057,25301082174),(1058,762626076966171254961583095862),(1061,8855473088856520106048),(1062,8781708643209840148667),(1064,41210003132221906298417061860935516322),(1065,9002956967258451517603),(1069,8560329699926614810820),(1080,1144028117692047542),(1084,140197933899800),(1114,17114710175),(1138,628943060275988513628781264978),(1152,569512871446643150714812645448),(1153,7261375016048990735290130600542226),(1154,9372081028507381448758),(1157,1053937981793280162),(1182,139650460467263),(1185,61662338058802992224895112),(1186,594281949503797052859982274630),(1188,1324112719359836199),(1191,9371765728147974070329),(1193,74961296959429793220690089),(1194,4612172457770786373706),(1195,604172774547402601065673072697),(1196,108208011521562439939194918),(1197,69823841733316148160954516),(1198,213312839983132),(1199,8523301092793580413097),(1200,968389381894627481),(1201,8560329699926816112809),(1202,14430134434),(1203,8707723493685574607012),(1204,544989436484976690),(1205,1058459174680486046),(1206,8523251546600273944726),(1207,215509513912350),(1208,846779545894019226),(1209,139104932552885),(1210,1711436585125814325),(1211,1711436585461358645),(1212,33249260510069988042137641),(1213,869299194237984922),(1214,139104127639708),(1215,918833841128644764),(1216,3383607),(1217,3088695),(1218,4464575970687882510377),(1219,2804202359321729925138),(1220,1612350796187099174),(1221,167680623869980),(1222,216059135492124),(1224,8781708649255677542556),(1225,139104597409973),(1226,4685981960860928131134),(1227,594281948101790429818843988009),(1228,14698569890),(1229,1099007517198532786),(1230,93695551328666912121307177),(1231,93694961032856553415655449),(1232,3481957),(1233,3481959),(1234,38387859366772102945759273),(1235,139104932520089),(1237,14832697541),(1238,140201558532283),(1240,69292297416595456813086117321003950130),(1241,1053937981860438183),(1242,7010586999661312336025),(1243,9187528014422650347573),(1244,131405465510046),(1245,11476992165),(1246,1121520566123536562),(1247,132507192058014),(1248,1630365194897940522),(1249,1071985917487964323),(1250,131404995747998),(1251,1342104578082299938),(1252,115757045584086491657052185),(1253,8892375589155761365145),(1254,195720318345252),(1255,3383655),(1256,11363757331797856657444),(1257,139104060186805),(1258,1121496924677259414),(1260,1558366973212639258),(1261,572019281995907122),(1262,136905573802167),(1264,569518311907961300728798699603),(1265,13208364209366475857993),(1266,4464621033075992174633),(1267,3383679),(1268,4686017992406457630776),(1269,37783101309035419548426281),(1270,136905372377257),(1271,136904701288617),(1272,4464364296557258113044),(1273,139101912703165),(1274,227057674862654),(1275,8892199941622528811161),(1276,869299193969549462),(1277,33249260510082084213694514),(1278,1148524020402397338),(1279,138665908974841367788668502024),(1280,3416445),(1281,140203907670206),(1283,3800398610091699773481),(1284,7708226811039650114531746854215721),(1285,1121500773102297238),(1286,4464607518428148195369),(1287,70126220802706440843501704),(1288,869297544769233046),(1289,1139515171880214682),(1290,762594035856640981818644127768),(1291,139104597401788),(1292,140203907702974),(1293,4888645085049231717561581120766012),(1294,13355938164705535516714),(1295,25703686200),(1296,572023680512041015),(1297,69827109044280),(1298,3449209),(1299,136905574195401),(1300,197370860912702),(1301,139104396091548),(1302,3416421),(1303,69827109437496),(1304,3416373),(1305,16711688373),(1306,210015244394575),(1308,16711590041),(1309,16711606453),(1310,1711473419906547771),(1311,136905574195431),(1312,113262516822174),(1314,8781695141208057634985),(1315,1612358493171146790),(1316,196819494158374),(1317,196819964190790),(1318,1612358493171146822),(1319,7084306412612870471737),(1320,37782326334113491792052260),(1321,100066833260583),(1322,210015244574799),(1323,139102986444981),(1324,9408708772937214582953),(1325,11363446581224343371796),(1326,102266796236863),(1327,11585118262331840045082),(1328,9002880405514828939417),(1329,140203907276975),(1330,8892199941622327484576),(1331,1711436585461309493),(1332,1711436585461358651),(1333,886423103283045288725422334016),(1335,89464679944441726964629529),(1336,136904768397465),(1337,210015244263479),(1338,1139547611298881717),(1339,314470019238834525277763575849),(1340,8670987632074533601391),(1341,120960239280281),(1342,27918278712),(1343,1878059875398467634),(1344,1071984270166999079),(1345,8892375605650315149487),(1346,8892389116999288594608),(1347,8523224525002509672598),(1348,7748648061243099940566988172492855),(1349,131400163336248),(1350,8892375605650315206863),(1351,64986552030362042941857945),(1352,70124486727690471777525896),(1353,1121528814205739183),(1354,71939646596776409353797790),(1355,1139540462862344373),(1356,70126220951332925597876386),(1357,72846488539932025062523048),(1358,208924121464892),(1359,1711473419906588731),(1360,8892375605649106927791),(1361,14832672962),(1362,596757225156374019388514566306),(1363,42208100627671938361622560404321304638),(1364,7121298996998348071081),(1365,1144019870952112191),(1366,70126220762173494508462216),(1367,1663173),(1369,1711436584052072501),(1370,9408708773487305949344),(1371,14631485523),(1372,11363739320698083385380),(1373,11806208973589176557600),(1374,114852565035841494197010497),(1375,76773873942030054512214079),(1376,628945780359091657592909742250),(1377,886435798775245876927977603158),(1378,8892199939423438495904),(1379,7261417106009994342781856164159518),(1380,208915598762044),(1381,13208332681418425950249),(1382,11437373174605591011353),(1383,1711436585058926652),(1384,213860850753570),(1385,1603340847549096009),(1386,7121289989799294664864),(1387,9298023806544864845878),(1388,208915598319661),(1389,14020088508102268690485),(1390,1612358492768493638),(1391,17114513491),(1393,195720250826797),(1394,628949711139100004545482522748),(1395,210015244656747),(1396,11364045560524539576356),(1397,13577312605488510672937),(1398,936859232539041861),(1399,11363464596172608708628),(1400,8560329705973794463902),(1401,11584848046354197815322),(1402,11585118260682169860122),(1403,968380035038912648),(1404,3449191),(1405,14362329171),(1406,3449143),(1407,1724940786870951977),(1408,4685765759488022167590),(1409,33249260510079333622497321),(1410,13208364209366475661353),(1411,13355951675504417628234),(1412,8892402629447102455981),(1413,1603335347977494569),(1414,1603340847884443689),(1415,3969968248809894539795619995785271166615666744),(1416,4169446102448839639090),(1417,210015244214327),(1418,563016481458626613),(1419,563016480049299512),(1420,563016481123303480),(1421,25569517678),(1422,136905372786869),(1423,8892371085554523357342),(1424,1080995317913796767),(1425,9187523498183606452417),(1426,869298094524981408),(1427,101716101177481),(1429,1711436584052023349),(1430,14130485214428430483478),(1431,8781713157804248031390),(1432,1603343596931948585),(1433,195719647174733),(1434,3481969),(1435,71939794188743398680789191),(1436,4612194960923569856553),(1437,210019539738734),(1438,932350688801276086),(1440,1657393389933281360),(1441,38388006873149807222235158),(1442,3449189),(1443,1099002567986733239),(1444,13577312604387119996969),(1445,195724143591527),(1446,13245041498890372005926),(1447,11363464597822077575204),(1449,9408924951217289158816),(1450,32644797429120939409686569),(1451,15705358435),(1452,1085488469965807775),(1453,9408924972659376513193),(1454,140203907309743),(1455,17114521774),(1456,16712106041),(1457,16980582632),(1458,11437445232199628939305),(1459,9039990093386020774063),(1460,869295345343127705),(1461,4612172440176251281444),(1462,1144019871287689390),(1463,923343489412317364),(1464,16980353196),(1465,544968543952085028),(1467,1720480623255535743),(1468,767593555003750291345859493947),(1469,11585127268431583174682),(1470,227057674444855),(1471,8523251547150365376681),(1472,13135541006139197554724),(1473,17114734775),(1474,4612194985665668710460),(1475,4612194985665668546608),(1476,196819964190758),(1477,75262753570009313875116083),(1478,72846304045475188969119897),(1479,16107151469),(1480,14429831326),(1481,118209782333591),(1482,837768498012119080),(1483,208919893876844),(1484,136902688039081),(1485,767595368392479715489584840816),(1486,136902687924377),(1487,563012083210747952),(1488,1044962122311000235),(1489,16644751512),(1490,102816351060133),(1492,1085498367650930864),(1494,1103509467558502598),(1495,136904768495785),(1497,8486367067301511233618),(1498,855787295844245674),(1499,136904701567177),(1500,126458200121538),(1501,11437733457627709849622),(1502,9298240003516906070080),(1503,1044962122311016623),(1504,126452360945775),(1505,1603407919570575428),(1506,569517102687011801916924149842),(1509,15704399981),(1510,15906439365),(1511,3252549),(1512,22971951976621062603735068),(1513,145689720143890),(1514,1085498365570457769),(1515,24764211310),(1516,136905372393641),(1518,8744752092571600650424),(1520,1711436585461702716),(1523,1135028616763637949),(1524,1085494517279801480),(1525,968387181260513431),(1526,93091900048575593386844185),(1527,1711436584051974173),(1528,72846340749794557503545480),(1529,17114398841),(1530,8892402627248079315142),(1531,1067481766225600674),(1535,8892402629444485013660),(1536,1071983718196175011),(1538,1085478024404041864),(1539,819747501359702073),(1540,1121528811856904328),(1541,127557242003592),(1544,869298094726373530),(1547,445899247150415890),(1549,229255087276082),(1550,1884259),(1551,229263610101810),(1552,76473561119662243826942147),(1554,136905573802137),(1555,1139541013624791229),(1556,139104597401793),(1557,1765472081858117662),(1559,136905574113481),(1560,12765556771658043416595),(1561,152287461081116),(1562,27505866598602031528951835),(1563,136905573720217),(1564,1121530463808970936),(1565,616563659809352239834249511062),(1566,206716306628649),(1567,38386272807148185243189276),(1568,11437553315291949621270),(1569,131957099716711),(1571,21542985790),(1572,229256563843149),(1573,13208440772759499759657),(1574,7932955736791659724953),(1575,96718234826099057001693225),(1576,1720444884227678255),(1577,572023680311025720),(1578,113945944462624711372398674),(1580,210015244214303),(1581,7932955736241769693337),(1582,218259165700130),(1583,14093884491596093153335),(1584,11363739317399145783337),(1585,14093884491596361588791),(1586,1085496718383702214),(1587,5152326320066700267504994978857020),(1588,1139544861915447452),(1589,963872587053187123),(1590,1080961229026320552),(1591,1040444774828761246),(1592,136905372786872),(1593,106115489988767),(1594,8855473088856519991360),(1595,1040449724778659998),(1596,1040449725517078678),(1597,8523364151435908800665),(1598,767592344675951105515920867415),(1599,139104932602009),(1600,27918327870),(1601,102266125508775),(1602,1085496718383702182),(1605,8855491124149307170868),(1606,563016477834649641),(1607,8892393620597372362925),(1608,8892402627248079364297),(1609,9334971341736640970912),(1610,486442641329258546),(1611,208915598368813),(1612,113262651236535),(1613,6166585413865649138679527527186440),(1614,1071986469458690091),(1615,11363613216609780801565),(1616,106663500767381),(1617,4169446090902021226537),(1619,8781690634857772146863),(1620,1085496718316200105),(1621,869295893421129864),(1622,12765561280206010277917),(1623,1099007515789058211),(1624,1099007515789025443),(1625,275402814367539348174450523784103093035795858231377948),(1626,34156213174254879254159401),(1627,1085498367852478669),(1628,210015244263483),(1630,13020618931),(1631,14462634706242028232770),(1632,25569517630),(1634,1139531664554631277),(1635,107606351922292306368372777),(1636,881445951957044213214049804316),(1638,1612349146650714147),(1639,6288116494234704843226664334442552),(1640,196271349309547),(1641,16644636824),(1643,127008023044270),(1644,413832544966538669154628069132443368849432),(1645,1720444884228071486),(1646,139103053553853),(1650,1761454),(1651,127244054529256658508742681),(1653,13909417057456738754619),(1654,594269556538370445468379701408),(1660,990906280116977816),(1661,810731503931039785),(1662,107605761626473150496022564),(1664,968387181864665239),(1665,93698466391651154615869493),(1666,8486367065098930667583),(1667,563009331411722281),(1668,71637488735172821102379162),(1669,37783101291024319775170601),(1672,11585118262331840045098),(1673,132505916743840),(1674,70126184003807081819349128),(1676,242661033077579106528583368726),(1677,139101912670389),(1678,31133049908326391303356434),(1679,9187564030580252770440),(1680,138554371817629),(1681,16711614643),(1682,4612172461069388365874),(1687,4612194960923368546345),(1688,230905831325756),(1690,89464679908407982143356964),(1691,136905573605529),(1692,26106159122),(1693,103366643761311),(1694,544994935116832809),(1695,869298094524989593),(1697,1062978720179380399),(1698,115463853326510728799469615),(1699,869295345141883030),(1700,1080995314088116392),(1702,7121298999197572677802),(1703,9334921800491271078058),(1704,544994384287301682),(1705,229263408775218),(1706,22971952030670855738851356),(1707,13909408017268712341533),(1708,14021128846211247677481),(1709,210015244181535),(1710,71939794188730202393526444),(1711,5050909321196418182810300444950690),(1712,136905372541112),(1714,1121530463137497257),(1715,11437373174605322559519),(1716,9372022455321329320094),(1717,720660062145798165),(1719,792374714829109685930913316909),(1720,1139513522209980564),(1721,1148548760689107102),(1722,11363464596172608692259),(1723,11437553318590417379366),(1724,37782916652445147639250992),(1725,37783101322573157069398057),(1726,69520023853916902279889046),(1727,968380035307593881),(1728,864791195288543289),(1729,140203705983159),(1730,1085498367919587535),(1731,195717969240100),(1732,1720514711337615422),(1733,7932955736241568268447),(1734,1711436583984922653),(1736,8892402627248079167657),(1737,117658147291287),(1738,208915598417965),(1739,7121298996997744017558),(1741,100067638714425),(1742,1148547113099509926),(1744,604171565474004530247731839138),(1748,1040455772025438319),(1749,1612349146651091011),(1751,93696215424967663082061846),(1753,51512250320768887432064321741725777961),(1754,195720318345284),(1756,1139516820879220884),(1757,873798943896707223),(1758,11363685296194319745077),(1759,450664582160551690916600553522),(1760,140203236270255),(1762,1148552610925994159),(1764,139104597450939),(1765,132507192058071),(1766,132506655056073),(1768,14430093486),(1769,15906611389),(1770,1878060973500547109),(1771,136901614280841),(1773,1720480623255085166),(1774,13020651699),(1775,73753219672018809186042020),(1776,112162871140533),(1777,869298093988061337),(1778,107212853936277),(1779,14130498728526183071792),(1781,1630365194897940554),(1782,1139515171880214698),(1783,1121530463808577705),(1784,8892402629997260972201),(1786,13208377722364716572713),(1787,869297544702107805),(1790,242662544862056434120058617881),(1791,279807698323495988992821092393),(1793,14094393462680987287679),(1796,1711436585126027341),(1797,195721459228708),(1798,756688308402659385),(1799,1121528811856863385),(1801,1135006073419169829),(1802,604173378862733952191225413783),(1803,8523265061247782371497),(1805,14499703843022526840860),(1806,1099002567986733237),(1808,1139544862318485724),(1809,4685968447310246895657),(1810,4685968447310448222249),(1812,206716306726953),(1813,7600927854263769907350),(1817,210015244263455),(1818,11216124833512066236456),(1819,13691838661),(1821,1085496718316462281),(1822,1720571878760570927),(1824,139104932954332),(1825,11437233557519181594646),(1826,136905573703849),(1827,98966986522773),(1828,855785096552456355),(1829,93694961005834405559975955),(1830,1139540462862295221),(1832,1711436585125765173),(1833,1135039063399309484),(1834,38385793128750224475856921),(1835,986394983572717723),(1837,968374537346662553),(1839,11363757335096324431908),(1840,11437553315291949621286),(1841,1139544860908855483),(1843,72845197051658138817970329),(1845,77076621914775524683792534),(1848,16712114300),(1849,140203504705711),(1850,140203504623791),(1857,1080966173539803194),(1858,1080969472074686528),(1859,14094393438491462590576),(1860,819738703185780789),(1861,1121528811856904388),(1862,5050909320591770751523452421161126),(1864,8634112159975696826495),(1867,16712114228),(1868,115465033918148490453106719),(1869,109414226124958),(1870,1103512766160625855),(1871,113262651097249),(1872,228706942304318),(1873,4685968444562810060850),(1874,8781695141208057634991),(1875,70126220762172394527023240),(1876,9187582063123187425471),(1877,1085496715765997729),(1879,9372081028507381432372),(1880,38388006967748489812336681),(1881,873787398823288983),(1883,1139540462862434497),(1885,17114341567),(1887,8892393607402762928297),(1888,4612231013360290193464),(1890,14316384837781590286364),(1892,963877533245440151),(1893,64685132308770366667554967),(1895,9187550532427431878822),(1896,119860459299015),(1897,905323042246467737),(1898,2292073236158309922888093182271524),(1900,572017632728301606),(1906,1603350194001715241),(1907,4464553463685533098037),(1908,1085494517682479270),(1909,911196412949475699200350797889),(1910,64987179291726390381420702),(1911,208922913775708),(1912,132507192090782),(1913,7121285486749557342374),(1914,139101912670395),(1916,140203236245679),(1917,4464594007628192350258),(1918,210564597424181),(1919,22971509232241996432949276),(1920,17114710209),(1922,16980517045),(1923,1693459025222631545),(1924,136901614297225),(1927,968380035039142041),(1928,8523224525002509721750),(1930,72846562344937562890952873),(1931,56826302738952798155849876),(1934,71939646596776409353871518),(1935,92370051023005),(1936,855784546662473897),(1938,1040432131384615062),(1939,864795043109781656),(1940,107603253202604875472871475),(1941,1040435979809628329),(1943,72846562326909969168187560),(1944,131407411994782),(1945,1958079),(1947,1085497266528575663),(1948,4706091024656767464244714648445094),(1951,1139540462862344379),(1952,8781690634858913095846),(1954,113262516986039),(1955,96718677547956825762471968),(1961,7932969250889076621465),(1962,4169459615445604016169),(1963,1062978719843958959),(1964,860287595661549730),(1971,13758931104),(1974,1135019818724311220),(1975,117659959255191),(1978,1080992565509857332),(1979,1603373833904807989),(1981,869299193969549478),(1983,9335137999663073337517),(1986,5152301546758361939615233331830842),(1987,1878054926186668087),(1988,195729982054436),(1989,418884248469479468),(1990,73751596286482178951757988),(1991,4464621031426389106729),(1992,15704498285),(1995,206721072414841),(1996,73751411787513494880067732),(1997,9002857884217955876921),(1998,1062978719843868847),(2000,8892249483967611707561),(2001,139103993299125),(2002,138554573144173),(2003,1116992771199557683),(2004,864793395117137981),(2005,4746559272451342448825769424379958),(2006,963880284305956928),(2014,6369414459848786694579663816376346),(2015,1711499815500619836),(2016,136905573720233),(2017,17114685671),(2020,10201260105),(2021,13423018071),(2022,14362935448),(2023,8633832901060040597566),(2024,89620667891861),(2027,572015983460925502),(2028,1144028117624897718),(2029,1080992568865448047),(2030,63475763668198435427893396),(2031,864790092890742843),(2032,34156102471260893585268777),(2033,73751411796522344006320281),(2035,9002835366219215044756),(2037,7527140879617729355936),(2038,1080962877890748475),(2039,1144046259231162536),(2041,113262516879511),(2043,1099002567986790587),(2045,8523323606392395554974),(2047,1860040527677186101),(2049,846779546229661850),(2050,9002857885317668872356),(2052,8892393620047616549039),(2053,1085488469965807769),(2054,72846488539933674329964712),(2055,8486367067297953923135),(2056,106663500800151),(2057,72544183090872744565268586),(2058,8855274923878597517424),(2060,1693459025222762617),(2061,927842140230459543),(2062,92367097438265),(2065,8486367065097252626491),(2067,8523251547150365376687),(2068,5152356033651359663286203113078910),(2069,1787965339641208866),(2071,103915929796773),(2072,1035945575462150246),(2074,10403119253),(2075,7748766872050261587590893558546460),(2076,1243039128766054421),(2080,138554572267623),(2081,31133455786246055852957737),(2082,71032730672951778725888163),(2083,9408924974858399916207),(2085,1035945572240924774),(2086,1080992565644075062),(2087,136904768495799),(2088,136904768495769),(2091,11437945201585510613051),(2092,1878129702909657138),(2093,52178243255081260601996605983754985491),(2094,810740296265965623),(2098,139653682085999),(2100,138554573168797),(2101,8855473066866287550488),(2104,9187577558973267116185),(2107,75263528346769008058638472),(2108,572025879736967216),(2109,16711688244),(2114,58035449946521208748359848),(2116,105561505374261),(2118,64684541954401668739301527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2439571 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd44478aeb11d1 0x2444334871d10c6 0x1ca434d81d483ff 0x224468588ea8427) (w 0x230c493891f11b2 0x12bc4a844679246 0x23e002808e893f 0x342002c00501a1)) (q (w 0x1c03440d1800e 0xce019800a800f 0x2a026c04d0015 0x11c00540438086) (w 0x146028800a808f 0x2a030c0610015 0x257c65e400b8112 0x2261498c5a80d3))) (q (q (w 0x13a257c29b0b6d 0x14cc04640f981f2 0x14ce1498630811b 0x184a2a2c29d151d) (w 0xb1c70a45478b6a 0x159e0048aa4858f 0x13ba2b4c5ad1bfd 0x32f442844ef8b5a)) (q (w 0x26617d80988ad7 0x119a0fac58903e9 0x1c6463344678816 0x69e00d81a68b6f) (w 0x32820dcc30d0371 0x7522edc5bd0b7e 0x36a438d45dd9cea 0xcac37c46018a92)))) (q (q (q (w 0x166412582e08c27 0x1b6419281d507d6 0x19c41e5871c8c63 0xe0c0b08cfc8caf) (w 0x312481b43838c7e 0x31cc4dc842c8c7f 0x28ac346c12f0a16 0x14842fe8bd50d96)) (q (w 0x63c67246a584ea 0x1b9c614470f9cb6 0x3e7445a83fe8e73 0x192c7108a190daa) (w 0x7bc1ff47c98d06 0x1b54310819d116a 0x1f245b886830c96 0x85c50b419d9706))) (q (q (w 0x16045b8857f033a 0x192c5c186830f92 0x17f45ad419d8b12 0x4c4191842e83df) (w 0xffe0a98a6e842f 0xb844ea8119011d 0x23e18f82930332 0x2da3e4c5f316c5)) (q (w 0x26fc54a40b7839e 0x73e36a85211506 0x9823fcc4751759 0x4c440242618646) (w 0x20461e4882c9013 0xbcc1c78827162d 0x19f44f148278502 0x20ee27b82e09073))))) (q (q (q (q (w 0x34241ed04703a9 0x12428d0110226 0x25ec089c8510226 0x37dc18c83df1422) (w 0x17bc28b86c090a3 0x4bc139802490bb 0x228e1d4842b0852 0x2462494c2931c55)) (q (w 0x2040eb495f9f22 0x2064b1854b010a 0x1b0a0ebc9630a95 0x36144df803104da) (w 0x12443624963937e 0x26fc11f8bf10af6 0x2dfc78881190062 0x64c77480690bde))) (q (q (w 0x145e28b84a08d8b 0x25ee4df8a410bd1 0x17a62f881930bd1 0x7524c7c15f0459) (w 0x181c36149a996ba 0x181e82386910a42 0x3afa4d7c57117dd 0x33e24dcc2750a42)) (q (w 0x2756010851f09c6 0x6c24ebcb5d16bd 0x8dc2ea49df930e 0x36ec05842378bb2) (w 0x272c251843b00c2 0x1fb600887ed0a42 0x49c0b28a910061 0x13fc05880b300c2)))) (q (q (q (w 0x2c623684710022 0x20d2128c2510d8d 0xcfc44383371a0e 0x153c45f4337812a) (w 0x13fe5eb8aea88e3 0x4f241ac6111149 0xd4c1aa81230032 0x35475887690f1e)) (q (w 0x10543a7896f0d56 0x96c719866f0822 0x20d47d488310786 0x1edc39e8c510a6a) (w 0x2214427885913ce 0x35646b90150c22 0x3a5c06a89dd0979 0x1c6402c863b0c22))) (q (q (w 0x75206ad01511ae 0x3be40ea40cd819a 0xd560be84fa827b 0x10ac21783a704f1) (w 0x423473543a78252 0x1443e844158536 0x22fa25ec0d1000a 0x3c7c6f244fb9f0e)) (q (w 0x26f441781bd008e 0xa244cf40478dca 0xa2417d8dfc8a6b 0x21cc460888f0b5e) (w 0x2bec48983fb121a 0x91c20a42fb8e32 0xcac2ca81d50b26 0xfd424a87290b1e)))))) (q (q (q (q (q (w 0xad42d7847a882b 0x27ac496447b9f4a 0x23c224ac933125e 0x3942d79077039a) (w 0x11ec15a891510f2 0x5c7d282c90a4e 0x33446b8495034a 0x248223dc5891f86)) (q (w 0x1aae493892313d6 0x24fc59c829f11e1 0x149c15a80e50b5e 0x162451f8fa5092a) (w 0x39606688d71f86 0x3a742f685f308f5 0x14f41de80e50b2a 0x2bec651891281cb))) (q (q (w 0x1c64072805b122a 0x22a429e87291f86 0xbbc14f88a481cb 0x3960d280e520ba) (w 0x118617582ef08c1 0x23aa23dc58f1155 0x22d42be80311b82 0x163c49089230b26)) (q (w 0x33446b8fc3147e 0x163c75486aa8afb 0x118423d857d0dc6 0x235c7e1872901ca) (w 0x17d444740e5819a 0x222a230c7291d3a 0x37f45798869067a 0x4f22bec6d30ede)))) (q (q (q (w 0x56461a857d077a 0x113422785cb15c6 0x149c39f8c95100e 0x33446b858f1122) (w 0x224c617888d0dea 0x28fc44c862b0b12 0x1bc42fa88970b5e 0x17d444282eb1f86)) (q (w 0x39423086f10dea 0x22d46b940e59182 0x396072813d8b26 0x394230c13d0a81) (w 0x322c41840e5819a 0xfdc0ea457d914a 0x118623083f78e52 0x23cc44c8a07126d))) (q (q (w 0x384c4bb888a8d57 0x201c42785cb161a 0x27ac44a47b78e7e 0x1aac3db89351276) (w 0x125624a88928d57 0x22da355c6ab0a4e 0x3e945ab86ab0afa 0x22cc29381ea8afb)) (q (w 0x7ae45788ad1142 0x151c01f83cf1205 0xdf46fe86651312 0x21a44438899112e) (w 0x172c0af8e13112a 0x1d5c403881f1346 0x2d5c293873f0eb2 0x30940f584951f4a))))) (q (q (q (q (w 0xbac46b85890afa 0xd8c37885f90dea 0x1c6457d8bb2807f 0xfb4072858f07ee) (w 0x1ca445a85930062 0x30ac21c41eb86c6 0x2f461a898d089a 0x222c1df8d6715e6)) (q (w 0x211411b815902c2 0x1f1434389d11066 0x1eac3ce846313f6 0x24043dd89a11346) (w 0x1d643ab87d30e7e 0x16c1dd88d7178a 0x22421e7c5ad0c0a 0x333c47588c3090a))) (q (q (w 0x12145b2443991fa 0x23fc462889311da 0x149c2c78438890b 0x235c24286f505d6) (w 0xf3a21cc58907ee 0xfdc2c484390b1e 0x1bc409e846101ca 0xf3e0f586f505d6)) (q (w 0x239c437854f11d5 0x12163d590568873 0x2adc46b85ad0fa6 0xf3c2fd824f0b1e) (w 0x118407283f70b12 0x1922127c6f1027a 0x394838886b0b1e 0x11ea1e7c1eb114e)))) (q (q (q (w 0x17ec442876108c6 0x228445388a5079e 0x4f41fb88d7049e 0x93e2d681eb0de2) (w 0x229c43585d31109 0x2b2c43443cf9142 0x242223dc4630a9e 0x1e7423d888d1066)) (q (w 0x27843ab873f1346 0x3e44347447b8b5a 0x11ee23d8891124e 0x11ec45f8dbf1185) (w 0x3aec109858f079e 0x309419d860500b6 0x235c2c485ad049e 0x4f423080e507ee))) (q (q (w 0x7ac37a82eb0de2 0x24520f5c0e51222 0x23a40d7824f92ee 0x23ec4868fc91766) (w 0x24442d6875910aa 0x415a1e7c71915f6 0x1f4c3d58bb3173a 0xfb446b871915f6)) (q (w 0x7541f683cf183a 0x3a5c2c78e710e52 0x394230813d03d6 0x14d443440e587ee) (w 0x2e6c208825b110e 0x215442c8afd0e7a 0x16b41aa41eb86ee 0x232c44c89370a4e))))))) (q (q (q (q (q (q (w 0x119c0f58a69125e 0x16b428241eb8df6 0x22f4475817d0a4e 0x7ac44588ed11de) (w 0x23c42938fe083d7 0x222c47688bd11d6 0xf3c1df8faa879f 0xef481180cf0426)) (q (w 0x7ae2c488d703d6 0x24b4490852705e1 0x36cc3d789a31bea 0x84e46b82890b12) (w 0x22441e7c5271bf9 0x84c1f6c89310d2 0x84e46b82890b12 0x2464230c6e514e9))) (q (q (w 0xbac0f583bd0426 0x289c2f980a30b1e 0x1b9437886f5066a 0x16b41fb8a331476) (w 0x84e3728a27122a 0x149c3d5846120b1 0x24ac48f8c7d1276 0x235c2c482890426)) (q (w 0x28c2c782eb03d6 0x1bd419a8a270be6 0x28cc51d86e50de2 0x28ec46083f701ca) (w 0x277a109c72901ca 0x14b4297800d017a 0x23f443a87c506a6 0x28b43dc8789123a)))) (q (q (q (w 0xd543d587af13c2 0x1744144817d1b66 0xfb41bb83bf0b5a 0xf6402d83bf0776) (w 0xa242e885ad0c0a 0x3f0c17d43bb91ae 0x162417583bb1222 0x28cc37886f5066a)) (q (w 0x235c1df8a3b0426 0x39437280a307ee 0x1b940518a330872 0x11c217dc21301ca) (w 0x1b94051886d0426 0x39451d82fb1186 0x9347f940e58b1e 0x22742d689788427))) (q (q (w 0xbee47b88cf1276 0x249c44889eb07b9 0x230c4908923123e 0xdc41cc84bc8777) (w 0x1c1435443d986d2 0x1d5c39f89a3109e 0x126c2b6845d15f6 0x114c1b984210b52)) (q (w 0x344132836d0a36 0x840978fea84cb 0x9fc6ee8ba504ca 0x9960098b5707b2) (w 0x2e2c01f83bb1155 0x1c647d2865904ca 0x1c9c2ca86630b12 0x91c120824b0d22))))) (q (q (q (q (w 0x30941da8a330d36 0x1a7c4ee86f505d6 0xfe2c780e503aa 0x72c56f8b8b05e1) (w 0x1c9c2c789dd007e 0x1a6c34f824b0d22 0xed451980e503aa 0xdf41b488d6807f)) (q (w 0xa0446441cb86e6 0x9065a287591e52 0x3e9444782b51181 0x1b8c74b863115f6) (w 0x163c38c83b5007e 0x1a6c34f8b570d22 0x230201fc0e503aa 0xa0c14088d7082a))) (q (q (w 0x1c0442a82658eb2 0x39c457d8fa50396 0x1c6436c86e31d2e 0x91c34887270b1e) (w 0x75434d869f16ae 0x105446b436d81ca 0x2d5c3488fff0482 0x3940ea869b0d3e)) (q (w 0x213c42a836d06c6 0x1c441bc88d68777 0x172c3148fa506ca 0xeea1bcc7a1168a) (w 0x57c44888930a4e 0x163c2c4885506f2 0x1a6c34f8b570d22 0xbac1b180e503aa)))) (q (q (q (w 0x2e521ddc36d0dea 0x149c1208759082a 0xde40af88911126 0x2d5c348858f0b12) (w 0x3940ea869b0d3e 0xdb437a82eb06c6 0x15b40f04241854a 0x1cea0f0c8d7044e)) (q (w 0x221c14087570c3a 0x18ac44e81e1082a 0x22642938adb1382 0x222c4488893112e) (w 0x1a442c786630b12 0x75434d869f16ae 0xdb41b1803f01ca 0x207c3fd83bb054a))) (q (q (w 0x2f4c00741e18482 0x6d41438285095a 0x96c6518deb0f16 0x172c45e88c9101e) (w 0x3e92007c15f056a 0x2454007862906ca 0x198c20a8341012a 0x1a7c5ab86910902)) (q (w 0xfc07281d50d36 0xdb437a82eb06c6 0x784120881f054a 0x3c1528bb2801f) (w 0xfc07281d50d3e 0x2312007c36d06c6 0x96c46b84ed082a 0x24ac49788ed140e)))))) (q (q (q (q (q (w 0x1a443318589001e 0x75434d869f16ae 0x7840af803f01ca 0x3e2c78589156e) (w 0x22cc4428f750ad1 0x198c45088a5115e 0xd8c01f869b0d22 0x1a7c20a800f06da)) (q (w 0x6420f0c0e503aa 0x146c2d4819188fe 0x37841cf8f2701a2 0x375c14a836906e2) (w 0x163c2c481e10146 0x1a7c39385930b2a 0xfc07281d5048e 0x2c420f0c36d0dea))) (q (q (w 0x2de42248c7d08ba 0x1eac2258ac31736 0x1d5c3e98c951346 0x1bdc36e86df04fe) (w 0x15fc26281911bca 0x4cc329871316e2 0xbec264841b0c52 0x28ec6eb81eb15be)) (q (w 0x163c33185890146 0x2d5c34885930b2a 0x3940ea869b0d3e 0x1bd41758363007e) (w 0x28e0f088d706da 0x22b445585271765 0xd8c00781e10146 0x75434f803f06da)))) (q (q (q (w 0x3e2c780e50b12 0x3c838858f1f99 0x3e07281d50d22 0x1c642c78afb04c9) (w 0x2d5c7c881cb1a62 0x754393869b048e 0x3c36c8e971ce2 0x1a7c0ea400f81ca)) (q (w 0x3e072800f007f 0x1643088fdf0f95 0x2a9a051c8d72052 0x417403740e5893e) (w 0x1be45288af1142 0xf24099ccc112e9 0x7864f383668323 0x205445841eb900e))) (q (q (w 0x11dc151854a844f 0x22dc47b88cf1fee 0x2c04474424192a2 0x164479885eb02ea) (w 0x3fdc370847704fe 0x7ac598426585d6 0x7ae44588a511e2 0xf240c882271109)) (q (w 0x24541328fa503d6 0x181414b81b70482 0x7ae00781970de2 0x22e4113c1cd113d) (w 0x6dc120891511f2 0x65c3788605052e 0x18ec19b4265801e 0x99448a81eb117a))))) (q (q (q (q (w 0x181414b81b70482 0x1bd400781970de2 0x22e459c889e83d7 0x2aac02c8fed11f2) (w 0x245400781eb11ae 0x34dc3788605036e 0x16342624059984a 0x3c48d41eb8892)) (q (w 0x11dc61081ea8483 0x3e45e687a51fee 0x26dc46b41eb86ca 0xdcc623880284cb) (w 0x96c40a9013142e 0x99445288851142 0x9040f588d71556 0x269c8388d37052e))) (q (q (w 0x3c0cb86f100b2 0x227a02ccc25122a 0x254447c88d11a5e 0x16651c8058832f) (w 0xada0cbc1971295 0x89c4a541eb9bc2 0x2252113c95111f2 0x1ba132c779039a)) (q (w 0x11d45f4406f8e32 0xa8e3378a2e852f 0x416a17dc5f71489 0x1c6a19bc05d0002) (w 0x16621b1ce330cf6 0x10ac10e82791a92 0xfac1918131042e 0xd9e2fb8aac84f3)))) (q (q (q (w 0x24d21b6c6810c41 0xde649b8fdb1eaa 0xdcc46b900f0ac5 0x57c1bc8a170f4a) (w 0x269c51d88af0a52 0x24dc379889504b6 0x1b8c3d2437991de 0x244c33382408777)) (q (w 0x47c7a343d9922a 0x25c7a343dd879a 0x179423c8c6e87db 0x105636d89650bc6) (w 0x108637882271d2d 0xf4e1e483d315b5 0x223c1e482291339 0x275422c42299222))) (q (q (w 0x4c60484a30876 0x7da21cc5210bf2 0x40320fbcaab073a 0x7da1cec02309ce) (w 0x103479788e50cc6 0x7de55b859f0056 0x116c0e881a30d4d 0x11b42c88fdd0062)) (q (w 0x40340b98d2103ee 0x2f9c2c1801f01d6 0x16c00780031da2 0x294053832b14e2) (w 0x1b5c36a8e8b0a0e 0x16a41ce8a270db2 0x1be421c8d1f0152 0x4032053c5f90a42)))))))) (q (q (q (q (q (q (q (w 0x162c2c1801f1a42 0x2a0c79780310d02 0x289c36a839d014e 0x347c05485a90a0e) (w 0x1be4290805b1d16 0x3cba053c4390bf2 0x152c0fb802f0a16 0xc6048be7014a)) (q (w 0x1b6455185670876 0x148402d800f0dae 0x1be421c832b14e2 0x29651380a70bf2) (w 0x344c0548e371811 0x10e42fc86f9014a 0x139480640a5814e 0x148405380a50046))) (q (q (w 0x72c25940a58bf2 0x25140b38ba1157e 0xb2c7d28ae51236 0x1b643718e971eae) (w 0xc422e86f10daa 0x302c538832b0942 0x3d9c67c80a9024e 0x29400784e309ae)) (q (w 0x235a053c0210df2 0x3a5c2cf8611081a 0x30bc3fc84210db2 0x2ef2075c00f014a) (w 0x3e142db806f070e 0x3ac05180e50696 0x15fc2ba85070596 0x2a448a85a90ada)))) (q (q (q (w 0x12640098dd71e12 0x29400780a70946 0x38dc25040a38df2 0x8a442540a78946) (w 0x24147578281044e 0x3c37c82eb01ca 0x184403741a3814a 0x68e5b181a28397)) (q (w 0x1b540a28be701d5 0x18440cb4145985e 0x514029819791ae 0x68c6178b631d2e) (w 0x375c05485a91e12 0x29400780a70026 0x28e05180a98df2 0x2c9c25184e5014d))) (q (q (w 0x2ef20a2c6f90b52 0x139c05441a384ca 0x1082051c0a3028a 0xfcc57840a981aa) (w 0x29400780a906d2 0x1b6436a80a30a2a 0xda206ac6e30dca 0x3541a141459e8a)) (q (w 0xd043308219044a 0x29400786e50dc6 0x1bc4051851b0df2 0x7de0ff87fc81ab) (w 0x2b042ce82490bc9 0x2afc0fb819706d2 0x3a5c3308219044a 0x1bc436a86d90dc6))))) (q (q (q (q (w 0x18a406a832b122a 0x146c37c80a5001e 0x65c74b40d58146 0x145407541978dc6) (w 0x65c02986e30146 0x3c05286f90656 0x2b42488a9881d7 0x59c08d81d1038e)) (q (w 0x350c0188127022e 0x3e445c241678a2a 0xdcc0b383d915ca 0x28c286819701d6) (w 0x1b9436c86d501aa 0x1be4195800f0dc6 0x89a075c0a5122a 0x245407580e50346))) (q (q (w 0x3a5c37286f90656 0x396052800f0dc6 0x198c2b28b370bc5 0x59e5eb86b681d7) (w 0x65e31d90891709 0x59c0cb87b111ed 0x3ac48a86e31d2e 0x130c05480530842)) (q (w 0x1b9437180e50682 0x1be4052800f0daa 0x354051851b0a1a 0x72c48d40a38de2) (w 0xdd44cb88848153 0xdcc50b88e90786 0x221439e8c4e81ab 0xf0c390861110ce)))) (q (q (q (w 0xde4474866901aa 0x245437782eb0152 0x28c2f988d7001e 0x125c00b40a3814a) (w 0x3dc07985a91956 0x10ac7b6821d004a 0x414419e8131085e 0x128c5518b588153)) (q (w 0x2c8c00981cf08de 0x2942908e0f147e 0x29e45cf40d58be6 0x12072c373073e) (w 0x23c02340eb822a 0x109a023c31f0526 0xf2c514408f847a 0x30ba07bc17b0cfe))) (q (q (w 0x25ba08ac3430dca 0x30461a8731094e 0x406c17140c18b62 0x66c6e84167a04e) (w 0x17a0bdc08705d2 0xbf444f41978be2 0x32f4171419b91a2 0x1ae03580071b76)) (q (w 0x160a0d1c377162d 0x3cda0e3c023003e 0x4c469f842f1ba6 0x15c458b41cb84da) (w 0x5560f28154839f 0x299a0fbc5590fa5 0x280412741ff9402 0x8a63058f90844f)))))) (q (q (q (q (q (w 0x243a11ec5bb06d9 0x244400185ad03ee 0x77c1138f91047a 0x2acc3148d1114be) (w 0x280414189750786 0xc1c43941f78f72 0x1a8444780a9169e 0x15641a987c7077a)) (q (w 0x1bec14182a50696 0x2cac3dc8a3106fa 0x23a44878a01122a 0xa0c3bc85ad0fa6) (w 0x2452054c91103ee 0x28040548a6718e2 0x89e30e89d08153 0x28c405482eb0676))) (q (q (w 0x23a2054c1f711d2 0xc1c44741f783ee 0x1f1c113c873044e 0x299c48a85ed20a2) (w 0x2a40018a311402 0x7de12080a983ee 0x156462e813715e9 0x78c05e8530847b)) (q (w 0x78e3dc8d1114be 0x232443d83eb1009 0xc24179830b111e 0x4c443d42419282) (w 0x9064a082410616 0x93e0ea8eab16a5 0x148430383390095 0x754127904704da)))) (q (q (q (w 0x12e0fb829f0b1e 0x41642f8859512c5 0x15c40b08747047a 0x1c144e888970ade) (w 0x3e4449682410c36 0xdf4141804b1282 0x7dc3dc8a311402 0x3274688404b8b12)) (q (w 0x23343e983bf0b56 0x9060fb87b90506 0x3be2148f6d01dd 0x83c400823d0e8d) (w 0x245c1828ab9193e 0x134c0fb87b91462 0x28041be87031ca2 0x29fc477424f91d2))) (q (q (w 0x996341868911e2 0x34447ce860f11e1 0x1ca42d58629077a 0x93c13287d303aa) (w 0xa0c3dc8a011ca2 0xc146de87d284cb 0xdf47288a310506 0xb2e132824f1402)) (q (w 0x18a4341813d0481 0x9941278a011ca2 0x28047288f910596 0x93e5a981d48483) (w 0x18a412082290095 0x3efa025ca011ca2 0xdf4500804b1ce6 0x28040258fbe8453))))) (q (q (q (q (w 0x1a64018424186fa 0x8a41208f010b2a 0x9063498f008453 0x7dc728863b128d) (w 0x3a12132ca010096 0x56a165ce51060a 0xa0c1a98af50466 0x56c688423386fa)) (q (w 0xde601383c106db 0xde406285591ba9 0x24545f08233006e 0x1d2c3b2879311d2) (w 0xab464f820f0e6a 0x134c13282cb13a2 0x12c1148e510e06 0x28c4500837d0506))) (q (q (w 0x8f46ea404b8f72 0x1c0c72887b90506 0xcda114ca0106fa 0x1cd43a5875f0f26) (w 0x134c3dc828315b2 0xdf438180e11ca2 0x28c41be82b11402 0x28047288f910c16)) (q (w 0x34e476242338506 0x134c3e9823300ae 0x280438180e11ca2 0x28c4141837d0562) (w 0x1d7c56c87348467 0xdf43818e5109a6 0x27402e423d9402 0x2d3c1198039047a)))) (q (q (q (w 0xac4500870301c2 0xe6518828306fa 0xbcc45e88091d11 0x2fc204ec309111e) (w 0x4a44dc8031002a 0x9d464c842f01de 0x1b043428f9081df 0x14645008e510c52)) (q (w 0x17c3a28f908467 0x30fc421405f8c52 0x21cc1858bed0dda 0x1c0c2698a310506) (w 0x2804728820f06fa 0x8a43a3423d8072 0x8f2158c57104cb 0x9d444d423d89d6))) (q (q (w 0x2504778815f0d8e 0x24c42b88c3f03c6 0x18a4269820f00be 0x28041be8e510e06) (w 0x7dc275802d0072 0x17e28c8233047a 0xe20a5c1970295 0x15c456741e382be)) (q (w 0x30d43c887471f7a 0x16b43e987c518ba 0x24e40b081590386 0x226c2fe85f1120e) (w 0xa0c0a5893103c6 0x1ee45008a2d06fa 0x20020a5c03903ee 0xa0c1858bed04ca))))))) (q (q (q (q (q (q (w 0xdf438184d31462 0xe45008e51041e 0x1c0c26982b082c3 0x2804728820f06fa) (w 0x65c43b41c38072 0x7dc0b088690386 0x52e518814b0c36 0x20020cbca310c35)) (q (w 0x3944269820f0386 0xe4500837d0e06 0x3a24077888e83c7 0x78a077c2a505d6) (w 0x1c0c0cb80ef193e 0x28041be86fb0696 0x245c0a5805f1462 0x58443e405f83ee))) (q (q (w 0x7fc0fb805f128e 0x3be0ff891480bf 0x314013810506d9 0xa0c5648fbd007a) (w 0x1e4c39a87650f72 0xdf438184d30e96 0xe45008e51041e 0x9d410b809c804f)) (q (w 0x65c1a9888f077a 0x3bc0f180d9193e 0x28041be82830e06 0x17c20587b91462) (w 0x4c41de8596807b 0x36464f835305d6 0xa0c152834b01a6 0x1ee4518837d0df6)))) (q (q (q (w 0xab481c87d2813b 0xf440af85c7062e 0x2542058a310506 0x27439a87b50ebe) (w 0x134c107805f007a 0x2804728837d0e06 0x9c3e9403d8072 0x1d1c14185c70452)) (q (w 0x1c0c2698039041e 0x4dc5008e5106fa 0x1c0c04e803d1a22 0xe43dc8a0106fa) (w 0x1564013403d80be 0x3642e387d300bf 0xf0c6888a5f026e 0xe43dc828311ea))) (q (q (w 0xf4728837d0e06 0x17a04eca0103ee 0x1ee46888a5f026e 0x28041be87030072) (w 0x9c000835680bf 0x1f4c02f83d50386 0xa0c39a85c70eca 0x134c01c820f0f72)) (q (w 0x2804728837d0e06 0x9e18288e88003 0x1c0c5188001193e 0x274500837d007a) (w 0x92000c04b1236 0x169c223403984de 0x1e7c089403d8252 0x1b9c1d58f8c8097))))) (q (q (q (q (w 0xa6c779405f8526 0x15b42738a1a813b 0x34e19c8e66818b 0x26e4352865513e5) (w 0x34e13a80d281df 0x246409bc97711d1 0x245438d885f1402 0x246c33186810297)) (q (w 0x2c020b0c6e31d2e 0x233c0cbc28105da 0x3a5c0e1c13711ee 0x35dc47441e38dc6) (w 0x7fe42a8afd1182 0x3a5c48d891503c6 0x5842f28175035e 0x94c00785bb0bea))) (q (q (w 0x83e1dc8cd682c3 0x4de42f8a01026d 0x235c48c81f70909 0x5d40ff81c283ef) (w 0x24540a586630bca 0x36f4380414b9236 0x1eac5008a310fa6 0xa040b883871aee)) (q (w 0x246455b88c111d2 0x32140ba81f700a6 0x17d40b0820f0296 0x1b9474b891b0b76) (w 0x52e371800f04a6 0x1c6c42f8a0103c5 0x3c63289151236 0x198c2f3817504a6)))) (q (q (q (w 0x16ec2fa814b0bc6 0x20da0a5c5f5175e 0x5142ce41619da2 0x20820e1c02b005a) (w 0x78e3398fd7086e 0x3c9427b85db0581 0xa4c0c98f2b0636 0x5ae0b58d7c83ef)) (q (w 0x17bc550823f1405 0x83e145902a83ff 0x2eba114c3270a89 0x2e0c13c42338bea) (w 0x17dc23a8080847b 0x9964df8f1c8103 0x176c4ad42ad96d2 0x14840e58ce48563))) (q (q (w 0xc41d48b248597 0x164453d858d0a36 0x188a18bc131065e 0x223a19bc629094a) (w 0x71c135435780fa 0x3f6408e859e838f 0x72c21582cb03aa 0x9aa1b6c1311a26)) (q (w 0x1c441bcc431043e 0xd5a1cec1311e0a 0x4c412743578926 0x1f4197839c849f) (w 0x344a1cec3ab0dce 0xee609885210396 0xf845da823b084d 0x3a0c38043bf91ae)))))) (q (q (q (q (q (w 0x2c4c1df8373072a 0x210441f8a0113ce 0x23041ab891b0dda 0x162c01883b90262) (w 0x24621dfc32f0b0e 0xee41df80fd0e72 0x1bac2c3858b0062 0x35c01d40fd865e)) (q (w 0xdba01dc35106b2 0xaf405789bb1ede 0x24f438f40d7852a 0x20fc4f3891b06b3) (w 0x109c0fc8c6c877f 0x198c1de85bb0cb6 0x2b9c38d871f1226 0x20fc4f389150686))) (q (q (w 0xefc14a891b0dda 0xf061d4832f0dda 0xdb42c1806501ad 0xcbc1e085211a26) (w 0x3f4098835700fa 0x14ec42940d78752 0xe541978a6102da 0x244462989128783)) (q (w 0x1b541e043d59236 0x142c42e83d50c3e 0xe5421583e30062 0x8c07e835700fa) (w 0x4c453d84d909ce 0xee41ce80d70a36 0x2c5c48c43b9865e 0xcbc1dc836d06e6)))) (q (q (q (w 0x29ec2b680fd06ae 0x3f61ce80d70a36 0x9ac3768395077d 0xd5c03e832f01fa) (w 0xe7406b80230262 0x3f61ca829881af 0xde4215896703a9 0x2a720a7c26b029e)) (q (w 0x280428d8a7b0ada 0x53c42083730752 0xcbc098824f0dda 0x8ec636414f80fa) (w 0x140308f16849f 0x10a4092827301a2 0x27f41f280fd0f3e 0x3f62c4832f072a))) (q (q (w 0xe741ab814f01ad 0x9ac1bc83b081af 0x16fc131414f8756 0x2e3423a87f70a96) (w 0x18413180ae84d7 0x279c701891a815f 0xd5c2c786ed107e 0x71c18b429981ae)) (q (w 0xe74098807d065e 0x4c41658d12838f 0xa641ca81c68597 0x161419780d70596) (w 0x3d6404741c781ae 0x28bc33185eb1802 0xa6623a86d5011f 0xb2e4b28a8b1801))))) (q (q (q (q (w 0xa6416085db011d 0xcbc03e83570262 0x71c06b84750a96 0x26045dd85ea811f) (w 0x1bb4517883f0cc6 0x1b404786dd04fe 0xc448d82cb0a96 0x164446083570b1a)) (q (w 0x23e06b81c708ea 0x279c4c08a8911ad 0xac213fc6ed107e 0xb2c2a5827f0dba) (w 0x11d42c680311236 0xd5c03e808f072a 0x71c2c8832f1182 0x35c2c7808f81ae))) (q (q (w 0x71e4268e1c81af 0x233213fcfa711c1 0x238447a889b2086 0x3cdc13b42999272) (w 0x1f9c0d142b18d8e 0x6bc70780a48597 0x22543bc8898862f 0x1d1c02b873286af)) (q (w 0x28045188d59055e 0xd202bc15f145a 0x45201ac82d15fa 0xde2198c3311ac2) (w 0xdb619e81311bc6 0xde631c86370e85 0x1ea42ea84f3160d 0x1c6c430885f15f2)))) (q (q (q (w 0x18921cec5b50cd2 0x3a9401843b18b86 0x4221dcca8d137e 0x2e408f83cd00e6) (w 0x1f743a7898d08d2 0x131c28887e90fd6 0x1acc11586b104b2 0x10dc2798b350cd2)) (q (w 0x32f40058d7c80e7 0x42608e8e9a8173 0x2b2115cac50061 0x60a12cc1271d66) (w 0x31a21e0c7530efe 0x3532206cfa3086a 0x45c61d4421852a 0xfd453186170236))) (q (q (w 0x10d6337896e822f 0xc1c36785b300ad 0x14068806080af 0x1d240e1903501ce) (w 0xa5416082bf1376 0xe7c53c8b8681cf 0x96c6bc443986e6 0x12c60844598c76)) (q (w 0x12e1928a1107be 0x116e2f686810d85 0x2d5451886470359 0x57c14082ef0556) (w 0xcbc098814e835b 0x11b62fe87ec88cf 0x76e0ec821b03b5 0x145a10dc15f13e1))))))))) (q (q (q (q (q (q (q (q (w 0x36ec172447188e6 0xc2410d4473864e 0x1e6c3a08cd88437 0x3ce223bc74b131a) (w 0x11ee19080690326 0x522074c0e90225 0x1cbc65f41498486 0x12461da80d4890b)) (q (w 0x18ac40a807310d1 0x2cd477589450352 0x1cc53588ee80e7 0x2be43d48b9b16f2) (w 0x217c431886515fa 0x2aac1ec872510c2 0xd044b9846111ae 0x243c240891b00b6))) (q (q (w 0x1bd45b185ff0006 0x1ce00786e3185e 0x24441ec8e231235 0x1b8c617800f1852) (w 0x27d4403449580b6 0x12544508b31092f 0x19d461483d91236 0x125602d86e3001e)) (q (w 0x1cbc3e1854712dd 0x6040bf8afd0f52 0x218442f852d0a5e 0x18ac3928ea31db2) (w 0x221c44288690502 0x2d5c487891b092a 0x19d4614891107b2 0x17fc37a82eb00e6)))) (q (q (q (w 0x30bc001800f16c6 0x22c224ac05b0dc6 0x125444b88c914ee 0x30a448883d91236) (w 0x1bd417580730cea 0x30bc0078b630bfe 0x2d3224ac05b0dc6 0x22cc625817d0502)) (q (w 0x125449f88991196 0x19d461489111236 0x17fc37a82eb00e6 0x1b8c617800f16c6) (w 0xd345aa449580b6 0x41344508887161a 0x15041e888cb1192 0x12541de870d11ae))) (q (q (w 0x19d461483d91222 0x30bc48d805b00e6 0xbac5b185ff001e 0x1212039c6e30dea) (w 0x206c5258ccd0a8e 0x149c296852f139e 0x18ac5988ca3100e 0xc4878481069b)) (q (w 0x246c33386e3185e 0x3d544774485801e 0x4fc3718c2f090a 0x1216007891b0cce) (w 0x265c45283c302ad 0x1ad20abc6670c16 0x1fac3c88511138e 0x12b4254872f0e66))))) (q (q (q (q (w 0x20a40d489c10956 0x2cc44038a2d1036 0x235c23586290cce 0x121414282870506) (w 0x120448d805b02ae 0x3c6178003121e 0x6a6371813f1476 0x3c48d83bb0145)) (q (w 0x2d8c2ff86e30dea 0x28e039813f1476 0x404c65a862908d5 0x6a449a88f11162) (w 0x1b8c617800f1236 0x4fc51d8b630bfe 0x16c05183d900e6 0x223c48c805b122a))) (q (q (w 0x28e48c8b630bfe 0xf6448886291969 0x184446b83bb08d6 0x4fe007891b00b6) (w 0x23c45188ae9142d 0xa04523834d1026 0x22f463a88ef02fa 0xbac487815f027e)) (q (w 0x1bc44786e30dea 0x16c007891b0006 0x28e419e89a7122a 0x2d8c37a85ff0146) (w 0x1b8c02d8481185e 0xdcc6f3406f9232 0x96c4588a170e3e 0x2aac4db888502ae)))) (q (q (q (w 0x246c371805b11ae 0xf642b040a3801e 0x34dc51c80a30776 0xcf417589a716c6) (w 0x245437190710dea 0x4b429140a380b6 0x20347208b6f12fa 0x16c2bb804f01f2)) (q (w 0x1b8c37a833d1472 0x1e403b8c16809f 0x1c9416986710cde 0x1e744f389810e7e) (w 0xdcc46b8aab169e 0x328c4788a170776 0x23ac140815f0a4e 0x28c45e888b114a))) (q (q (w 0xbac19e804f121e 0x269c48a8d370dea 0x1b8c02d8a3900b2 0x223a027c00f1236) (w 0x16c48a8ca30832 0x28e3718c291226 0xcec35084970b95 0x16bc4ee86f514ba)) (q (w 0x246c48a89131796 0x16c3718c2907b2 0x1c9207cca33001e 0x246c2a5806d165a) (w 0x3e4474413f801e 0x31dc09f40f99232 0x1c342c883bd07c2 0x62430286f50682)))))) (q (q (q (q (q (w 0x25cc02786e316c6 0x4fe02d83bb07b2 0x25cc47480a31151 0x2adc0df813e8147) (w 0x2d8402980a311d2 0xa0445440a38dc6 0x28e4b988c10146 0x23a4029839b0095)) (q (w 0x246403780f90146 0x24547e085608147 0xf644b9840b0dc6 0x2464051805b0776) (w 0x12a41c28cb281f3 0x26544e487c30956 0x2cd45a28873102a 0x1cf43d08d6f10c6))) (q (q (w 0x218457e828110ce 0xf2438e89130792 0x23040b888a9122a 0xf64314890f01f2) (w 0x25cc1dd846b00a6 0x13c007891b00b6 0x28c205891900de 0x246402d891481f3)) (q (w 0x17d45e08720827f 0x102c46083411392 0x21cc1ba82a50786 0x1a8476a888e82af) (w 0x1bd417581570652 0xf0c02786e316c6 0x246c1ba8283054a 0x1bc09f88d7001e)))) (q (q (q (w 0x13e05180f91232 0x246c46b83c31f9d 0x1bd419a800f08c2 0x13c09f88a90dc6) (w 0x13e48c80a301f2 0x2da037ca0f0061 0xdba051c221036e 0x289c08a40b781d6)) (q (w 0x26ca075c00f0dca 0xe6408983710486 0x12c17182e1072e 0x3e636c832507be) (w 0x44c0e884af033d 0x12c17182e10732 0x3202089c32507be 0xc9405241158792))) (q (q (w 0x4fe2fc86f91732 0x29c01884e51525 0x16e2053c5911a3e 0x14842488b230a0e) (w 0xf6438d41578bf2 0x44a0a5c91b0296 0xa6c82780f90be6 0x29a0b8c3b513ba)) (q (w 0xed40ab80130b1a 0x29e2fc8521062e 0x9140a8800704c5 0x10bc81780f30342) (w 0x4c4043826d1a7e 0x11247238dba800f 0x140c28389ab01ea 0xb428c90770b52))))) (q (q (q (q (w 0x4c419e80b31956 0x4c41159076805b 0x2cc016811b067a 0x2ca016c131067a) (w 0x2a6a079c1270106 0x1844ad40f58046 0x2e420a8c5bf0b7a 0x1b5c08d802d000e)) (q (w 0x1bd469180b30daa 0x5c19e8cab0262 0xb608a88c0800f 0xb208ac3c91181) (w 0x23a4007891b027e 0x6bc1f68872805b 0x2d0c23e83c905da 0x215457e88c11a06))) (q (q (w 0x246c55988590e7a 0x361c563411b801e 0x223c350830114a2 0xb447d811b17b2) (w 0x279c7198a550686 0x213c5008b4515f2 0xa9437d8ab310aa 0x246c48888e9070e)) (q (w 0x29543a7402d801e 0x339c159411b9c66 0x1d7c08d88610f42 0x8bc47d87350e86) (w 0x1a84052830101ee 0x23a41c382a5111e 0x15bc2b8891b1222 0xd0c001890f005a)))) (q (q (q (w 0x3952016c6fb001e 0x21cc5ec88c10792 0x1bec1a1802d035e 0x3c48d88e9070e) (w 0x4fe7bf8b70805b 0x228a0abc5211a26 0xc6428f85191932 0x6a619c84828343)) (q (w 0x10aa0e8c02d009d 0x4c418e839507be 0x8ae32084cc8443 0x5f437689831b5d) (w 0x29044a14243861e 0xea4532810f025e 0x43e28c851f1f42 0xcda131ce0d149d))) (q (q (w 0xd442ad870503be 0x1d643b7876d10aa 0x3872159c6d30ece 0x8dc1e042d38b76) (w 0x13da11bc5ad1492 0xa8482242df85be 0xbb60008a7c8543 0x17741fb803f03e9)) (q (w 0x4d414582d0807f 0xc5e1e3896e83eb 0x3392194c0771a39 0x18fa19ac0871a8e) (w 0x1cd43b5433794aa 0xcf6322898c8677 0xd0613a832d0851 0xe21a6c3e106b9))))))) (q (q (q (q (q (q (w 0x27cc6498429025e 0xd7627084d48073 0x3ada1b7c2811a89 0x27cc34643758fb2) (w 0xe5e35d86551456 0xdc21e3c3bd19b5 0x3a614d814501d2 0xc7450990351ae1)) (q (w 0xfb61d081f687c3 0x331207fc33b01fd 0x54c0b485cb16e2 0x7ec20381448677) (w 0x16ec16989650332 0x1b9c3d241458526 0x195c22f85d487ef 0x19a43678285050e))) (q (q (w 0x11263368b5e8833 0x32f40458f311e81 0x101c64c8e171b2e 0xafa203c5bb0326) (w 0x1b9c68d853312fe 0x37c4ae445f8526 0x57c69e821b0556 0x118637d804e81bf)) (q (w 0x24205bc0b706d1 0xd0a048c5f30146 0x742051c00f00ea 0x27b46f788a904a6) (w 0x11840df80a304a7 0x32bc2e080b88147 0x11ae29d8cb086d3 0x11f661b8a271f95)))) (q (q (q (w 0x11f448a8aff15cd 0x246c4868913111e 0x96c83c44838146 0x214423e88e9122a) (w 0x244c44784831152 0x118448c890d1236 0xd0a23ec0530146 0x23a2241c091144e)) (q (w 0xffc15f448593ba 0x22a41b98787063e 0x2bac6bd8b871056 0x164316825b10e6) (w 0x23ec48989150aca 0x28ec01688a887ff 0x2441a14491947e 0x1214205849107fe))) (q (q (w 0x223c14d891b08fa 0xffe05184611232 0xffa08bca03022d 0xfd408b43ff801e) (w 0x11f60e688a8822f 0x6dc04881891335 0x24620588a903a2 0x5140de89bb01c9)) (q (w 0xc7c12d899b0b76 0x16448a80a3111e 0xa6c1ff809101d6 0x118448c840b0922) (w 0x246420584910686 0xda202cc00f08c2 0x21440c48b471336 0x23a41928d7f0906))))) (q (q (q (q (w 0x28c029829b00b2 0x16600783ff08c2 0x93c764810d085d 0x67c4cd8c39009a) (w 0xa6c6c984af06e2 0xffc02c846b0146 0x284404e83df00a6 0x32aa026c8e9064a)) (q (w 0x5c30f906900d6 0x28c61c88251e62 0x11145b483df10a2 0x36ec14d85c10dc2) (w 0x23a41928a11009a 0xffc02c846b08c2 0xa6c474811300a6 0x13602983ff0146))) (q (q (w 0x19346838ddf1151 0x2c2430f816d0c52 0x1b8422283431de2 0x35f40418dbb0b82) (w 0x11ac051888f0536 0x13402983ff00b2 0xcac00784611232 0x24623e888e8107)) (q (w 0x1b42a184871691 0x215c50587f3166a 0x10e4380835b10aa 0x244073863b06e6) (w 0x23ec61c891504b6 0xcac04185bb104a 0x243455b80a3111e 0x102c02983ff00b2)))) (q (q (q (w 0x3c2308919009a 0x245402380908107 0x18a468340479232 0x9dc5428ed10c3e) (w 0x17b44548ea50bc6 0x11c58e86811612 0x164051888f0b76 0x134205805307fe)) (q (w 0x11e04184611232 0x24648c840b0059 0x28c14d831f02d5 0x14c1ff805908d6) (w 0x22a202cc0470106 0x13402380590122 0x44c07c404788c2 0x11c05180530536))) (q (q (w 0x1b8c48c8e97005a 0x17b4309404d808e 0x421422d4059922a 0x18a47c883bd1a86) (w 0x23ec6738b6b105a 0xc041c3840b014a 0x246c44781cd122a 0x45c02c88731232)) (q (w 0x3a5c14d81cd122a 0x1b8c48c86a1111e 0x13402386e50146 0x1ac6558fc880b3) (w 0x5c47d804b0732 0x6645c9890d02e2 0xf7c04e8a11204e 0x13402c88e9064a)))))) (q (q (q (q (q (w 0x14c05180470dca 0x334477240478536 0x13614d899a8097 0x188a02cc5c30541) (w 0x178a035c4e709b2 0x3a3423f40839abe 0x52476886268123 0x273c2688b88813b)) (q (w 0x14dc4ff878300e2 0xe3c1c6800d0132 0xa0417781ad10e6 0x22a400386a111f6) (w 0x23042058a33014e 0x223c0238a530ba2 0x3c48d90410ef2 0x1aa038c04f0776))) (q (q (w 0x33e43638ce50476 0x7ac1cf864d0a3e 0xb5c331890d056e 0x389407b82f51472) (w 0xb447488a90792 0x1744529904100e2 0x246c02983bb121e 0x223c02388c1001e)) (q (w 0x2742f2406b809e 0x1a042f68cb70bc6 0x111402840718b76 0xa541698749016e) (w 0x14602988a91d2e 0x361c2e580570f09 0x21cc00680990362 0x23a45b5836d071e)))) (q (q (q (w 0x14417781cd02be 0x80410f88fb02ea 0x264433085f30bd6 0x41a426d80f11da2) (w 0x23041dd86210c4e 0x1c448a863b0b76 0x11c029806b1222 0x242028c04f111e)) (q (w 0x12d425c80310b22 0x16a4088845680af 0xd7402b861f1ca6 0x7e40a4808302c2) (w 0xeec02881fb03e6 0x1ac48880710b76 0x10b2028c04700a6 0xd340948a01172e))) (q (q (w 0x13fc38d88e910be 0x245431d800f1236 0x1a540188663111e 0x1c412780510d2e) (w 0x14c027806b1222 0xdcc69d4057808e 0x22a435082ef16d6 0x1c448a863b1182)) (q (w 0x13c447804700a6 0x96c21c40838062 0xa5451988e90386 0x1a5c01880570106) (w 0x16ec00780510d2a 0x244403889150c76 0x223c023805300d6 0x4dc48a4051809e))))) (q (q (q (q (w 0x3b3c3318c850e3a 0x27bc45484dd02ea 0x23a41e485bb0bea 0x246c0278051037e) (w 0x15e02388c1001e 0xb4035c9ed1151 0x1440df80570686 0x14602783bb001e)) (q (w 0x24547c8805b1231 0xa042d78ca3056a 0x223c02889131152 0x23040298ab7037e) (w 0xb0a02bca33008e 0x12c454407187ca 0x244c48a804f1466 0x246c0df888f00a2))) (q (q (w 0x326a025c05700e2 0x31741c680718f32 0x1e2c3d381770556 0xad4772880f0132) (w 0x243c7c885af0d42 0x102c028891300a6 0xa0402d89190d5a 0x230458e88a905de)) (q (w 0x17b48288873001a 0x23ec0df888f0096 0x12e0238057176e 0x2cd44f78aeb111d) (w 0x18b41e988631152 0x244c1ec89150e3a 0x12c47483c900a2 0x4ca02bc0471182)))) (q (q (q (w 0x15c58e88a91f22 0x23a448d83c900a2 0x3c02388c10096 0x27b41a1404b809e) (w 0x13c01686fb1152 0x15e02581bf001e 0x12c041c00f0685 0x3a4448d409188c2)) (q (w 0x12c0288047001e 0x28cc15388a88133 0x223c5828e911026 0x230483289131222) (w 0x275c48d805716ae 0x16c48c804b008e 0x26202bc0510122 0xd403540918816))) (q (q (w 0x2304007891b0792 0x14c02b8ab7008e 0x246402589110122 0xd6230804b0106) (w 0x23a2035c1431215 0x223a01ac03520f6 0x2d5c83289111606 0x14402981bf156e)) (q (w 0x11c460828100ae 0x13c025802d001e 0x654672402d806a 0x11e22c8914806b) (w 0x21843228e330371 0x2bf433e843d0f9e 0x1c8c712817d045e 0x2c7424889111182)))))))) (q (q (q (q (q (w 0xddc007891b0786 0xc34372802d11ae 0x223c4748a3910e6 0x21cc1868047009e) (w 0x3c48d83c31472 0xb446b88e906ee 0x852023c04f111e 0x22a414183010d42)) (q (w 0x23a41e1888f008e 0x235c007891b009e 0x25c55d4047805a 0xbdc4398c410552) (w 0x23a412981af1182 0x2a43e687ab008e 0xb446b800f1236 0x25c154404b809e))) (q (q (w 0x2302028c3031882 0xc0c209805100ea 0x1f343d583770786 0x235c007891b0152) (w 0x3592028c04f005a 0x144439833f0296 0x744054885f0096 0xb446b800f1236)) (q (w 0x12e023804f11d2 0x12c74b8e451151 0x1b740a84047808e 0x1462c4890e8097) (w 0x1ca029c5b30181 0x11a02bc34318fe 0x15e0238057014e 0xed406a83311fdd)))) (q (q (q (w 0x11c01680570f92 0x1ce827804680af 0x11841a140758be6 0x15c03980750bf2) (w 0x1c202bc8fb001e 0x1cfc0bc864718ba 0xc1c3ce81b116aa 0x223c11386a1001a)) (q (w 0x102c48a87c7183a 0xa0c023890f00ae 0x22a4000878506fa 0x21cc01688d7009e) (w 0x3c356834280e3 0x1c2027c04f0df6 0x13c48a87c7000e 0x244402380570902))) (q (q (w 0x1f1c02340038006 0x32147c48912800f 0x6c43d181751342 0x43c286a1044e) (w 0x22a4183802d11ae 0x15c003888f001a 0xc2f6905110e6 0x1e02d8919008e)) (q (w 0x11c00182331fdd 0x28cc016800f000e 0xa2468c4003808e 0x23d42a8886e800f) (w 0xc44441400d8006 0xb628d849c801f 0x360c735824701d1 0xbc1fa829b0b12))))) (q (q (q (q (w 0x245a023c1d50056 0x150460d404f8006 0xb342a140579082 0x1f4c3f888131492) (w 0x241c29384630b5a 0x1624487827f124a 0xbe47d6405b8006 0x16e001814700b6)) (q (w 0x29f2038cc6b12d1 0x1c42a688d509f6 0x3fa038c5ad15f6 0x1ce1bb8413040e) (w 0x1e34395815b1b0d 0x48c101840e80eb 0x2f403a87690e86 0x1eec3e2835106a6))) (q (q (w 0x1e403b87cd100e 0x1cfc3ac818102fe 0x16b428280070fa6 0x23844a6852706ee) (w 0x9fc492890711ea 0x1c6402d88c100e2 0x16244878fcd012a 0x16e2c7860b0006)) (q (w 0xbdc038c5fd0f29 0x22f456b8b170596 0x220203ac521119e 0xd546fe889d00e2) (w 0x174417c81a30b5a 0x222a03bc2890a42 0x340388d81133a 0x1dc2d687d30f56)))) (w 0x14842e880750512 0x7542878f36801b 0x1d629085a9025a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,249),(2,981874339568910491),(3,29621708139352918277414934),(5,968380584794800279),(6,1544935862352731153673300226916448634064358608679698153531),(7,9371630605865165791289),(14,224855228514332),(19,105561236906037),(20,222656339492894),(22,8560212598639050653832),(25,13020446739),(26,118209782276259),(28,9334971341736640970921),(29,777511577262194832877031866391),(30,72846488553451620104798369),(31,1148557009308049591),(32,136354945474712),(33,106663500800149),(34,604186374962882274493014966424),(35,17114292407),(36,76473413397078220654174386),(37,8523418180336443785369),(38,9003069580890380656823),(39,120),(40,2089050),(41,245139633608178875969919238171),(43,13909682801175331397714),(44,1058448727910678691),(45,5172638441742747254547441322352702),(47,1139516820879220900),(48,873797844385079445),(49,1139537712271237289),(51,8560329699924802691240),(52,1040442027123564713),(53,128654538793125),(55,574474001295427046650863141000),(56,596756620066324459212292563097),(57,34714232433256132788797090735609198086533830344727),(58,77077913389543010092966041),(61,421968579764885573702909716409178833223698),(62,905329640121639065),(63,596756921559801500884354351273),(64,1040449724912836761),(68,968378385771700377),(70,127558852731075),(71,76774206005941379622183033),(73,7121289991998116544671),(79,596757225156414555084433989785),(85,64684320570944889342320776),(87,64986920969748765557915801),(88,574469165407708168995638419609),(92,69521167601592367714730146),(97,7017939052736485233372188291481618),(98,4888607946849123287987092768407612),(102,17114652859),(103,8855301946572114747451),(104,981891931754954907),(105,8892235973167320187033),(107,7416460412427028340857),(110,53175285961242823747539360430483111965),(111,7870337533855223367627615618089001),(119,1139543210366345385),(121,828762947421675656),(122,8892393620597171028136),(123,572013781887344681),(126,77077913200373682459181209),(128,210015244001311),(129,131956831412335),(132,13356228775),(133,860291441200439404),(135,8892272001965144481928),(138,100064081485887),(141,14353287334229587796014),(149,8560329679583434801315),(154,195720317820963),(156,8855301948775836131449),(158,17114710199),(159,9335137999663945875649),(160,8671010170415783207082),(162,604185772086532072955127980213),(166,71939646596761014915940520),(167,76473413397076571185283232),(170,124825538942345436901744675),(171,9335137999662603575456),(179,69823066997088299727077529),(183,572025879535517756),(189,69823399110542519071817881),(198,8523413693780588830883),(200,4686036004053637849141),(203,571992890495377446),(205,9371765736944067092537),(206,9408979020804519362746),(208,1085482422114902197),(211,911231467481445197567542747164),(212,7121289985950198505625),(221,9371999915327724838936),(223,12953542825),(224,14362042451),(225,76773873942032803291283615),(226,70427529906895064424325273),(227,604186678928520290956194832565),(228,8744752092571600642226),(229,72845935029516825112469657),(231,4612231004014105788445),(234,2089134),(235,8560329699925943459990),(237,8560118007651766681736),(238,72846340749793457857699976),(240,15238091597450405396607),(241,38387379751426189114761278),(243,8892375605648435757214),(247,9408924959464767217833),(250,107605835413450544845873187),(251,73753035326177461187027113),(255,9408924972109620912303),(258,4464382312605236477972),(260,12027664488512367419461),(261,8892199942722308923552),(263,218257487749171),(265,131405465510039),(267,869299193969508505),(269,544964695325745172),(272,869297544702107801),(276,968374536541331609),(277,111225787599522201812344873),(278,115463336817676664395079716),(279,563006582632587305),(280,1342104577746755623),(282,8892389095555926024367),(283,886396200846194710691126198302),(284,7464694291124310845380987174928431),(286,1148524020133855385),(288,140203505017025),(289,36573806365389781033361430),(295,131953275003048),(296,1085498367919390769),(298,34155032438498081972142108),(300,7158066371160383324296),(302,14020606465495427686492),(303,7932973754488771240105),(304,1103500119159267481),(305,864783497633407033),(306,72846340961487381234901150),(307,70126220951342272185098423),(309,4888635188481680117181805581631641),(312,855784546662342809),(316,9408920447617594622105),(317,1080969476504428716),(318,9372062987717371166783),(319,1116994974384062515),(331,1085494518219350152),(332,5030607092158987890110491467202642),(335,17114652865),(337,572023680713482296),(339,229256563875893),(342,4888635188482085905014632566112409),(344,596759038729620420016609788072),(345,323987861916653463633709441021870200021042),(346,3984938117768413618217),(349,1071984270166909123),(350,846777897163456660),(355,73751633161954827477205143),(359,1022646675111050293410137563159),(367,574474002033287802400930152599),(374,563016477834674229),(376,72544183289032227680829490),(379,105565331324985),(381,8781690634857973473449),(395,14462598670297579577390),(404,255041944849050336551080542231),(410,968380035039043737),(411,8458710699116307488826641302667292),(413,107603732840475941045313634),(414,1769983380348567580),(416,8892199942722308972713),(417,139654890127590),(422,113262651236539),(427,8855473075662380572712),(428,1720514708115996799),(431,9335110951675620638893),(432,8671014676765800259753),(433,1752110270291730497),(434,139104597409979),(435,69822882502625414641688712),(439,115463853326510728799494191),(442,9335137998564367016096),(444,1747465382212231196),(447,1711436585461309485),(449,107605761648993897411944493),(457,51177793126404014430159200165374083108),(459,1139543212916842689),(462,4685981960860928368719),(467,594269556538370447667805618335),(468,112163139592373),(470,9335137990316217794720),(472,1062978718233084067),(475,1135019818925662394),(476,72846340961487382174425246),(479,207274989011126),(480,23576045938032805247467550),(483,1720480069539733611),(487,242663753972343489486328840217),(490,1144042963648585784),(491,1720444884227645487),(493,309507981736482249234144673822),(494,792320013149394923604786012185),(496,76471568695648152356036772),(502,626471412913728596010388070569),(503,140201558548671),(507,139103993028789),(509,17114652855),(510,140201558532279),(512,206716306726967),(513,131957302050973),(515,8671010164367865340073),(518,1139544861915390108),(522,8781695141207319666846),(524,63477898215838766162417341037560619038),(525,9335151511563211808925),(527,7121258451955640090760),(528,869299194237984938),(530,68311909709058663345578142),(538,14462819373070820950046),(543,8670893063630996660410),(547,8892393622246639665310),(548,140203907539137),(554,1085497264380952734),(559,76472085190970317695426713),(563,9335133471322622197913),(566,72845197051661987913998489),(568,8892375605649040023688),(569,58639654561374146215035033),(571,402912933167973542150919582828882332712984),(573,70126220951334575603638441),(583,15637995717),(585,100063678767145),(599,1058448729051619482),(613,1558295504352813082),(631,13578415989046484197455),(634,9372081028507381202968),(635,574474002033287802400930152614),(636,1062978719843999914),(640,1040445327000658083),(647,132507057873052),(649,1040437629345521833),(654,131954281685163),(661,7010587002960048496790),(665,9002857885317668774041),(668,9408695262688423854257),(672,102266796671027),(690,131957099847791),(693,5030517960476306921193488325591202),(701,8781690621113876734121),(717,71939757254718455763452074),(722,1144028117692047546),(738,7121289991998519263407),(749,127008827957397),(750,17114685623),(756,8892402627246200119465),(768,115460939186890864424312959),(776,1080956278068961333),(780,130303403532450),(791,13577312605488443564077),(799,69293758047160790948467864244087668764),(801,855785096552505507),(811,1720444884227727407),(812,138554573168874),(813,71939757254703061325463722),(846,8781708643209840279722),(848,12080971813),(849,112161730027669),(862,17114685633),(866,72846488535426225875116201),(873,237501088940082),(891,73753219748578353382531220),(899,1711436584052072493),(903,968374537346687129),(907,9335151508813493272732),(912,1720444884026400827),(917,213859441066002),(918,563016481458847800),(920,26374594578),(923,544994935116857380),(924,139103993077941),(926,3547457),(927,227055728476210),(929,213310356422684),(931,217708402933788),(932,846779546430947482),(934,8892199941622730186912),(935,213860246470686),(936,9335124487216131694765),(937,217708537167902),(938,130869835760325128897200163),(940,231453774987314),(941,8892402629995650359469),(942,3252501),(945,3219739),(951,3547451),(952,3383643),(953,14314907612571175788578),(954,3219749),(955,3252517),(956,69827377897575),(957,107603105867361763047284804),(959,3252519),(964,3481897),(965,3547433),(967,3219755),(971,229253677752355),(978,139104597401787),(979,3547445),(980,3416427),(982,14362935417),(988,3416379),(990,3416411),(991,1067454278904684692),(992,3219773),(1001,229254751731762),(1002,3219787),(1004,132505916776608),(1005,107605171330660042675683368),(1008,3252551),(1009,3187019),(1010,3219805),(1015,3383639),(1023,114856808165338543607906412),(1024,418884248469340188),(1028,1085473625820438681),(1029,8892199941072571670681),(1032,230905965191223),(1034,4685981960308353646633),(1035,227057674887275),(1038,1085478024403820697),(1041,572023677492092969),(1043,11363757365882650009629),(1052,13208440770560141156425),(1053,70126220951325229083672742),(1054,1148550411970019521),(1057,25301082174),(1069,8560329699926614810820),(1080,1144028117692047542),(1105,8892249483967611732149),(1172,7600927854263769931926),(1182,139650460467263),(1188,1324112719359836199),(1191,9371765728147974070329),(1193,74961296959429793220690089),(1194,4612172457770786373706),(1195,604172774547402601065673072697),(1196,108208011521562439939194918),(1198,213312839983132),(1199,16913350765),(1200,968389381894627481),(1202,14430134434),(1204,544989436484976690),(1205,1058459174680486046),(1206,8523251546600273944726),(1207,215509513912350),(1208,846779545894019226),(1213,72846340961476385917362334),(1214,139104127639708),(1216,3383607),(1218,4464575970687882510377),(1219,2804202359321729925138),(1221,167680623869980),(1222,216059135492124),(1223,115463336817676664797782057),(1225,139104597409973),(1228,14698569890),(1229,1099007517198532786),(1232,3481957),(1233,3481959),(1234,38387859366772102945759273),(1236,17114734779),(1238,140201558532283),(1239,1711436583984865309),(1240,69292297416595456813086117321003950130),(1242,7010586999661312336025),(1245,11476992165),(1247,132507192058014),(1248,1630365194897940522),(1249,1071985917487964323),(1250,131404995747998),(1254,195720318345252),(1257,139104060186805),(1259,140203907539131),(1260,1558366973212639258),(1261,572019281995907122),(1266,4464621033075992174633),(1267,3383679),(1268,4686017992406457630776),(1273,139101912703165),(1275,8892199941622528811161),(1276,869299193969549462),(1278,1148524020402397338),(1280,3416445),(1284,7708226811039650114531746854215721),(1286,4464607518428148195369),(1289,1139515171880214682),(1290,762594035856640981818644127768),(1294,13355938164705535516714),(1295,25703686200),(1296,572023680512041015),(1297,69827109044280),(1298,3449209),(1301,139104396091548),(1302,3416421),(1303,69827109437496),(1304,3416373),(1306,210015244394575),(1310,1711473419906547771),(1312,113262516822174),(1314,8781695141208057634985),(1315,1612358493171146790),(1316,196819494158374),(1317,196819964190790),(1318,1612358493171146822),(1321,100066833260583),(1322,210015244574799),(1323,139102986444981),(1324,9408708772937214582953),(1325,11363446581224343371796),(1330,8892199941622327484576),(1332,1711436585461358651),(1337,210015244263479),(1341,120960239280281),(1342,27918278712),(1344,1071984270166999079),(1347,8523224525002509672598),(1355,1139540462862344373),(1359,1711473419906588731),(1364,7121298996998348071081),(1366,70126220762173494508462216),(1367,1663173),(1369,1711436584052072501),(1370,9408708773487305949344),(1374,114852565035841494197010497),(1376,628945780359091657592909742250),(1378,8892199939423438495904),(1382,11437373174605591011353),(1384,213860850753570),(1385,1603340847549096009),(1386,7121289989799294664864),(1388,208915598319661),(1390,1612358492768493638),(1393,195720250826797),(1397,13577312605488510672937),(1398,936859232539041861),(1399,11363464596172608708628),(1400,8560329705973794463902),(1403,968380035038912648),(1404,3449191),(1405,14362329171),(1409,33249260510079333622497321),(1410,13208364209366475661353),(1412,8892402629447102455981),(1413,1603335347977494569),(1415,3969968248809894539795619995785271166615666744),(1417,210015244214327),(1418,563016481458626613),(1419,563016480049299512),(1420,563016481123303480),(1421,25569517678),(1423,8892371085554523357342),(1424,1080995317913796767),(1431,8781713157804248031390),(1433,195719647174733),(1434,3481969),(1437,210019539738734),(1438,932350688801276086),(1440,1657393389933281360),(1442,3449189),(1443,1099002567986733239),(1444,13577312604387119996969),(1445,195724143591527),(1447,11363464597822077575204),(1451,15705358435),(1455,17114521774),(1459,9039990093386020774063),(1462,1144019871287689390),(1464,16980353196),(1465,544968543952085028),(1467,1720480623255535743),(1469,11585127268431583174682),(1470,227057674444855),(1471,8523251547150365376681),(1472,13135541006139197554724),(1473,17114734775),(1476,196819964190758),(1479,16107151469),(1480,14429831326),(1489,16644751512),(1492,1085498367650930864),(1500,126458200121538),(1502,9298240003516906070080),(1503,1044962122311016623),(1505,1603407919570575428),(1509,15704399981),(1511,3252549),(1512,22971951976621062603735068),(1514,1085498365570457769),(1518,8744752092571600650424),(1525,968387181260513431),(1528,72846340749794557503545480),(1529,17114398841),(1530,8892402627248079315142),(1531,1067481766225600674),(1535,8892402629444485013660),(1538,1085478024404041864),(1539,819747501359702073),(1544,869298094726373530),(1550,1884259),(1551,229263610101810),(1552,76473561119662243826942147),(1555,1139541013624791229),(1556,139104597401793),(1560,12765556771658043416595),(1561,152287461081116),(1566,206716306628649),(1567,38386272807148185243189276),(1568,11437553315291949621270),(1569,131957099716711),(1572,229256563843149),(1574,7932955736791659724953),(1576,1720444884227678255),(1578,113945944462624711372398674),(1580,210015244214303),(1582,218259165700130),(1583,14093884491596093153335),(1584,11363739317399145783337),(1585,14093884491596361588791),(1589,963872587053187123),(1593,106115489988767),(1596,1040449725517078678),(1597,8523364151435908800665),(1601,102266125508775),(1602,1085496718383702182),(1606,563016477834649641),(1607,8892393620597372362925),(1608,8892402627248079364297),(1611,208915598368813),(1612,113262651236535),(1613,6166585413865649138679527527186440),(1619,8781690634857772146863),(1620,1085496718316200105),(1622,12765561280206010277917),(1623,1099007515789058211),(1628,210015244263483),(1630,13020618931),(1635,107606351922292306368372777),(1636,881445951957044213214049804316),(1641,16644636824),(1645,1720444884228071486),(1646,139103053553853),(1650,1761454),(1653,13909417057456738754619),(1654,594269556538370445468379701408),(1660,990906280116977816),(1661,810731503931039785),(1664,968387181864665239),(1666,8486367065098930667583),(1667,563009331411722281),(1668,71637488735172821102379162),(1674,70126184003807081819349128),(1678,31133049908326391303356434),(1682,4612172461069388365874),(1690,89464679908407982143356964),(1692,26106159122),(1694,544994935116832809),(1695,869298094524989593),(1698,115463853326510728799469615),(1699,869295345141883030),(1703,9334921800491271078058),(1704,544994384287301682),(1705,229263408775218),(1706,22971952030670855738851356),(1707,13909408017268712341533),(1708,14021128846211247677481),(1709,210015244181535),(1710,71939794188730202393526444),(1716,9372022455321329320094),(1717,720660062145798165),(1720,1139513522209980564),(1722,11363464596172608692259),(1727,968380035307593881),(1728,864791195288543289),(1732,1720514711337615422),(1733,7932955736241568268447),(1734,1711436583984922653),(1736,8892402627248079167657),(1738,208915598417965),(1741,100067638714425),(1742,1148547113099509926),(1744,604171565474004530247731839138),(1749,1612349146651091011),(1754,195720318345284),(1756,1139516820879220884),(1757,873798943896707223),(1762,1148552610925994159),(1764,139104597450939),(1765,132507192058071),(1766,132506655056073),(1769,15906611389),(1773,1720480623255085166),(1774,13020651699),(1777,869298093988061337),(1778,107212853936277),(1782,1139515171880214698),(1784,8892402629997260972201),(1790,242662544862056434120058617881),(1796,1711436585126027341),(1797,195721459228708),(1803,8523265061247782371497),(1805,14499703843022526840860),(1806,1099002567986733237),(1812,206716306726953),(1817,210015244263455),(1818,11216124833512066236456),(1821,1085496718316462281),(1822,1720571878760570927),(1825,11437233557519181594646),(1828,855785096552456355),(1829,93694961005834405559975955),(1830,1139540462862295221),(1832,1711436585125765173),(1835,986394983572717723),(1837,968374537346662553),(1839,11363757335096324431908),(1840,11437553315291949621286),(1841,1139544860908855483),(1857,1080966173539803194),(1859,14094393438491462590576),(1868,115465033918148490453106719),(1871,113262651097249),(1872,228706942304318),(1875,70126220762172394527023240),(1877,1085496715765997729),(1883,1139540462862434497),(1888,4612231013360290193464),(1893,64685132308770366667554967),(1897,905323042246467737),(1907,4464553463685533098037),(1908,1085494517682479270),(1910,64987179291726390381420702),(1911,208922913775708),(1912,132507192090782),(1914,139101912670395),(1917,4464594007628192350258),(1918,210564597424181),(1919,22971509232241996432949276),(1922,16980517045),(1923,1693459025222631545),(1927,968380035039142041),(1928,8523224525002509721750),(1930,72846562344937562890952873),(1936,855784546662473897),(1938,1040432131384615062),(1939,864795043109781656),(1941,1040435979809628329),(1945,1958079),(1947,1085497266528575663),(1951,1139540462862344379),(1952,8781690634858913095846),(1961,7932969250889076621465),(1979,1603373833904807989),(1981,869299193969549478),(1989,418884248469479468),(1991,4464621031426389106729),(1992,15704498285),(1995,206721072414841),(1996,73751411787513494880067732),(1997,9002857884217955876921),(1998,1062978719843868847),(2000,8892249483967611707561),(2001,139103993299125),(2002,138554573144173),(2017,17114685671),(2024,89620667891861),(2027,572015983460925502),(2028,1144028117624897718),(2029,1080992568865448047),(2033,73751411796522344006320281),(2035,9002835366219215044756),(2039,1144046259231162536),(2045,8523323606392395554974),(2049,846779546229661850),(2050,9002857885317668872356),(2052,8892393620047616549039),(2053,1085488469965807769),(2055,8486367067297953923135),(2056,106663500800151),(2057,72544183090872744565268586),(2060,1693459025222762617),(2062,92367097438265),(2067,8523251547150365376687),(2071,103915929796773),(2072,1035945575462150246),(2074,10403119253),(2076,1243039128766054421),(2085,1035945572240924774),(2098,139653682085999),(2101,8855473066866287550488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2439571 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c5168b4b0579 0xd1c31486ed1082 0x75407681ef1e6e 0x16a467c81111e4e) (w 0x162448785270a42 0x15b403a800305ee 0x243c293800d00af 0x67402d858f0b12)) (q (w 0x1af41de8593135a 0x7bc0ea400d8bba 0x230c63589851122 0x16c290858f001a) (w 0xef42c989ad033a 0x16a006c5dd0d7a 0x23640ce85dd00ae 0x26b435e800d0b1e))) (q (q (w 0x90a02bc3bd0b26 0x17f42328889059e 0x19143a186c10e56 0x15c37f87070c52) (w 0x1f4c4d1828b051a 0x2104423883f1402 0xbe42d684011aae 0x236445d88d30a4e)) (q (w 0x1624487800d11c6 0x67402d85210b1e 0x1af41de8593135a 0x21fa006c6830bba) (w 0xa643d58acd00e2 0x238429385ad0fa6 0x233413f892511ea 0x67402d8521001a)))) (q (q (q (w 0x243c2e88593135a 0x1af42c785dd0b12 0x166a006c003077a 0x9146ce81410882) (w 0x16ec08e81d51482 0x15b403a40578b12 0x12944aa904b2062 0x24ec7ce86270c52)) (q (w 0x163c48f85271272 0x1624487800d0d06 0x1ca02dc003048a 0x1dbc42785710ade) (w 0xacc0038dfd0f9a 0x16ac6a986d30e7e 0x149c14483bd00b6 0x1624487858f123e))) (q (q (w 0xbe446d893b06ee 0x2cf402b8939118e 0x3434186bd0bba 0x15c47781d50006) (w 0x1af42ee8683167a 0x672003c9a9001a 0x1ca2006c6bd1352 0x1e341800d000e)) (q (w 0x180a006c08b150d 0xc30440578006 0x1ce001893880b7 0x251a03ac0030dd1) (w 0xc1a240778006 0x24600189408107 0x226a04bc00311e9 0xc1a440998006))))) (q (q (q (q (w 0x28e001856a813b 0x9f2052c0031745 0xc4a940a78006 0x2de00189588153) (w 0x10205ec00319a5 0xc9c17240038006 0x1b7403f4041810e 0x17c42f48a450886)) (q (w 0x32f4220862680ff 0x104122824d0dba 0x2584672818f0a56 0x106043822912ca) (w 0xd9c0ed827b16fd 0x3d02060c19300d2 0xb9c36e8cbd1e66 0x2c7a06ac1931e22))) (q (q (w 0x3962fb80c117e2 0x30600885f70181 0x392043c08701a9 0x1fa06ac1930022) (w 0x3cc06a407f937e 0x366c02740d58022 0x39e2df818c81cb 0xd82043c327010d)) (q (w 0x135c21f40e98b76 0x3b63458c9081d7 0x24a2078cdd317b9 0x16f47a040f38632) (w 0x3fe2fb847a81f3 0x11c2086c6e70819 0x26a401f41118bde 0x44e18e845e807f)))) (q (q (q (w 0x2aa2006c29d0019 0x17dc04f411787ce 0x12614d8048813f 0x70a091c31d08d9) (w 0x32f423940938126 0x4ce16e82de825b 0x11209bcf97009d 0x1b9c20d4045844a)) (q (w 0x50e18283828283 0xab20a3c30307b9 0x20413541498bde 0x1e603c83288103) (w 0xdba0a5c02b074d 0xa4c29c415185e6 0x2c619980b082b7 0x243a062c4df0189))) (q (q (w 0x12ec48741619332 0x5c625f890e82d7 0x243a0c0c575121d 0x15e448741898aee) (w 0x63e2c2890e831b 0x243a0cac587121d 0x12dc487419d8b16 0x32e065890e833f)) (q (w 0x243a064c0c9121d 0x155c26041a39cae 0x3462ab80d0835b 0x160a002c5570009) (w 0xb6409941af8aae 0x11600f80448267 0x2852040cc7b0101 0xc640ad41b1850a)))))) (q (q (q (q (q (w 0x14e05f805282b7 0x22200cc019034d 0x7da05fce5b0492 0x1b54012865f0766) (w 0x32a436281330f7e 0x20ea0d3c31b1e56 0xeda0dbc5bf0332 0xfc436281a70caa)) (q (w 0x176c01882c70582 0x4cc08c86d50b7a 0x6dc17282e11dd2 0x2202099c5ef0526) (w 0x69e18588d70002 0xc746dd8f110095 0x6e62df85bd0526 0x3e940dec6e71325))) (q (q (w 0x1d520e1c6291152 0x16bc0f2815902fe 0x2062f7808082b3 0xb04162831b1375) (w 0xe846f68a13206a 0x1ac049417f8dce 0x400c03541cd8056 0x14030406b8e92)) (q (w 0x34402141d181a2 0x9b412386c68087 0x9b412586c683b7 0x7ce1d6837483d7) (w 0x9cc2858c990859 0x2dc42d185a1027e 0x4a44df413f8e2a 0x12842848d1483ef)))) (q (q (q (w 0x6040c680248403 0x8c00f81ae831b 0x8742f88276803f 0x146434586c70d82) (w 0x26fc6534023805e 0x17f413b42038062 0x148436386c1043a 0x85668082e2840f)) (q (w 0x152c174803512c9 0x8568138214806b 0x16a210ec309111d 0x2ac059421f96e2) (w 0x89e1d781a88157 0x89613782251bc5 0x89432e84e1043d 0x2aa112c1310cb2))) (q (q (w 0x309c0d4826919ca 0x28aa055c13112fa 0x3bfa0d4c275044e 0x17242e785b3041a) (w 0x5ae0b58024844f 0x378c38a826f16e1 0x5ae0b5861e8453 0x27ca119c6710869)) (q (w 0x8a466e8a7b0a36 0x5c42e0861e8477 0x90c5ff81a28487 0xf421841a38192) (w 0x6341d482730c9e 0x170c6d041818302 0x840d6418d8daa 0x860048bff1386))))) (q (q (q (q (w 0x6b6368834f0ab9 0x952121c3c5062d 0x8fc20241218242 0x392417281d30232) (w 0x17f428e418b8316 0x62a0e9c1d903a6 0x24a0b2c29302ca 0x3424068802b17ee)) (q (w 0x24c00240098012 0x482015c1f112e2 0x24e2088413023e 0x3bc2060c3270181) (w 0x2b4a065c1a30196 0xe144ae40d18c7a 0x22247c788ba823f 0x3422090c8db11ba))) (q (q (w 0x13a0c5cfd1206a 0xf1c1f041a38f5a 0x20fc0a989e7057e 0xe8437386ed0e6e) (w 0x21ca0ecc5af052a 0xc3c188888f0e1e 0x23a451088c103b2 0x5fa0ecc6671796)) (q (w 0x7640d140898112 0x20fa0d1c91b122a 0x9c0ecc6ed102e 0x68c48a81f19152) (w 0x68e02789131236 0x20fc4f386671bb5 0x1c3c454423f9236 0x2884182888f1182)))) (q (q (q (w 0x199c37688e91c52 0x8fc48d87ad017a 0x244c0d18915009e 0x25240d2805a8347) (w 0x8fe16887d31362 0x22a422686e7161d 0x83e3678281041e 0x1abc4ae80db082d)) (q (w 0x34403d81f50126 0x8fc366852f18ba 0x1d3c3bf818f041e 0x1d447198b710ea6) (w 0x23ec338866f0cc6 0x244429e8a2d0b76 0x2c4c46b407b8cd2 0x260439e87ad00f6))) (q (q (w 0x210441f884913ce 0x5aa03dc2f90802 0x104447409392fa 0x21ca06dce29017a) (w 0x235a020c88f0082 0x210c06d416b9972 0x1ee03d88c10f5a 0x259443881fb0d39)) (q (w 0x71e3738e1d038e 0x1ee48a807b0345 0x289420080db1181 0x1ec3d6871d10c2) (w 0x674018407b8346 0x8fe2578030841f 0x83e34b8695041d 0xe840bf85330e2d))))))) (q (q (q (q (q (q (w 0x3392122c29b0dce 0x16ec124c65b03f2 0x235c46089110536 0xf243d686630cd2) (w 0x245403d83bd0786 0x22c4b6424b8346 0x854018817b013a 0x35d2045c6970d2a)) (q (w 0x37c4c683c1070a 0x1064068896f0e9e 0x244460e88391712 0x92204ec14311f6) (w 0x9c04e85bb0116 0x279c5b882451152 0xd7c5168a311346 0xa6c4208847107e))) (q (q (w 0xf341de88c101b6 0x235c3d683c90796 0xf0c48a81a30496 0x51203dc8e900f6) (w 0x246a04ec6e70742 0x5c46ee407b80f6 0x3240fc90030c4e 0x1d440498031074a)) (q (w 0x16ec107819d032a 0x25940fd8ac08127 0xe8404e8e1d038e 0x2762dd86e7052a) (w 0x230203dc07b009d 0xb2068c5651442 0x184351846f08a6 0xafc753806b0446)))) (q (q (q (w 0xa541998f990022 0x78441f402d8bee 0x17dc1f6802d1e0e 0x223a06dc3a10dce) (w 0x36c0a1c56513ca 0x36e314807b122a 0xac00480610315 0x1b9c5b881890dee)) (q (w 0x23a2004c3a1052a 0x292015c91b01b6 0x1b9c40a8099005a 0x3f8a016c0910742) (w 0x37b4795817f1376 0x1dc01683bd014e 0x1ec01580971236 0xae1d082950dce))) (q (q (w 0x5a415f83330149 0xb61d082950dce 0x245403bcbcb0285 0x13c48d88e9005a) (w 0xae0158e4d16e2 0x2184016cb450675 0x3440a18d89200a 0x2665ab83a10dce)) (q (w 0x2704802802d103d 0x1b9c48980d10286 0xef46f681df0742 0x3f6c3148b570132) (w 0x246c01588e9122a 0xafc0b48076805b 0xa543738a2f05d6 0x3f6c47489150742))))) (q (q (q (q (w 0xb47268b711236 0x244a015c04f0056 0x246c48a802d83e2 0xd8c3a14077809e) (w 0xae01580768133 0x22206dc6e706c9 0x18a41b24089852a 0x142fb816c8287)) (q (w 0x146c272818f10b6 0x1ac11181cd004a 0x36c20183a1052a 0x31e47fd8964804b) (w 0x62c05085910b1a 0x100c0128d71057e 0xe8414a86e701b6 0x1bb40a98956804b))) (q (q (w 0x207c5a28a25139a 0x2240ef8d05143a 0xa5437383bd1bda 0x54c7cd406b8742) (w 0x2d1451285cb0dda 0x1b9c0358cdb10c2 0x2d5c48983a1052a 0xef404480a680d7)) (q (w 0x18bc3c782308143 0x2cd43ef80b70c2a 0x218c2348af90f52 0x3f5c0f1886110be) (w 0x1cc1ce80a119b6 0x120403580970122 0x2d5c48a853d0696 0x1ec01580251fb6)))) (q (q (q (w 0xdc2012c6e70286 0x404400582471ad2 0x2340eb857b1bba 0x39c2fb859119ca) (w 0xb4027402b88ea 0x9648d8025122a 0x223c06880c110e5 0x764474830f0622)) (q (w 0x13c03d89151226 0x146c5768db4805b 0x440898b451fae 0x223c43988610786) (w 0x376c46b891101a2 0xc3c188862b1fb6 0x23a4489891503b2 0x9403d802d009e))) (q (q (w 0x21ca012c0771236 0x15ec672402d8622 0x654018406b88ea 0x1de1fb802480e7) (w 0x24644786a11a69 0x23043c0818705f6 0x279c7198a730052 0x211c41f87970f12)) (q (w 0x24c37685271082 0x22a448880270b76 0x19bc3388077121a 0x9403d86630cd2) (w 0x47c6ba4093922a 0x1d3c06f83c1026a 0x1bb44208a31145a 0x2860138a2e812f)))))) (q (q (q (q (q (w 0x1de04980771152 0x23a2049c13b0305 0x230203bc04f00ee 0x100444788730182) (w 0x21845128e290aa2 0x243403d816b014f 0x2de474810300ee 0x29e48680a71bb5)) (q (w 0x112c39587730b99 0x276c054828f0522 0x6422e853f0a36 0x175c2ea8dab0226) (w 0x4dc44780a51152 0xc1446b8c1d1222 0x289459a8e290dda 0x21844318b4515f2))) (q (q (w 0xec403040199bb6 0x3ac3bd8fe703a6 0x1944054844b155e 0x44c22e81750a36) (w 0x292c52386e70022 0x22ac44888751186 0xc4417c8b4515f2 0x21841758305061e)) (q (w 0x247c1e1872113d2 0x29c48a801911b2 0x9403d80b711d2 0x1a441d401980ee) (w 0x1de2dd85f70326 0x6648d8019009d 0x29e20b8e350825 0x16ec2f581750121)))) (q (q (q (w 0x2a608a871c8123 0x211c3c480910cc6 0x2454376883f13ce 0x64015809d08ea) (w 0x3392015c07b004a 0x22a048c475194e 0xa6c04886631676 0x279c2dd809d0056)) (q (w 0x6403d86ed107e 0x40c054402b804a 0x22e376883f13ce 0x25c1048b0b0125) (w 0x244445485d7149a 0x1dfc42389a3183a 0x210451687530fc2 0x1c741de80890dda))) (q (q (w 0x38cc29e84810206 0x20fc4f386570546 0xac04582c90dda 0x246c00c807b122a) (w 0x20fc4f38b768057 0x16ec04840898dda 0x279c6ed86630206 0x6404486ed107e)) (q (w 0x246c015807b004a 0xbe4460402b91d2 0xc44020802b00f7 0xac00c8025061e) (w 0x94200cc04f11d2 0xdcc77a84110a3e 0x16bc48940258e2a 0x1061e488428057))))) (q (q (q (q (w 0x39437688c111d2 0x22648d80191e0a 0x92035cdcb00d5 0x1c743318b0916e2) (w 0x20fc42489e70e7a 0x966e486d50c96 0x1ca044c089009d 0x28ac38580c92006)) (q (w 0x13a2045cdc9033a 0x177c24780a3033e 0x3d421282030562 0x3bd4011902f0a3e) (w 0x364404587150746 0xa6c0c4819d137e 0x8e6e486d51e0a 0x64c4df89b50149))) (q (q (w 0x2ec2af408b9b22 0x1ef44f380990186 0x18d4319860d0cf2 0x34f45178841107e) (w 0x149c045888f0dda 0xf2c1de85af121a 0x64c6c583b88117 0x38462a40918be2)) (q (w 0xe141558aef0da2 0x1a8469e86330e86 0x2b8c1b18091111e 0x20fc5168a3113ce) (w 0xef404586ed1082 0x22a42d780271446 0xa6c1a5891311d2 0x8c6e486d51e0a)))) (q (q (q (w 0x22a477e8cb88047 0x23a40118f0511ae 0x235c411888e8047 0x6401180888117) (w 0x22a483280a08047 0x8e00c8f050046 0x246a048c1230f59 0x81c3d640238046)) (q (w 0x16a40938ce51de2 0x3bd41d2851f19f2 0xef41af8b710e2a 0x372414d8b67004a) (w 0x22a401386ed0c96 0x279c0b588e91e0a 0x22a401386ed107e 0x8c0448f0511d2))) (q (q (w 0x66027891b0032 0x16bc31a815d0b95 0xfe400280428047 0x86437b8ded0e92) (w 0xe8414a871316e2 0x160de86e700a2 0x9608685811f45 0x126c2c989c50389)) (q (w 0x2266a889128087 0x50400288d70512 0x23a457d8f0505f2 0x1600c87191182) (w 0x14049c58f0031 0x2d5c6218a0c800b 0x1204bc911111e 0x10c1004005804a)))))))) (q (q (q (q (q (q (q (w 0x4408984e109ca 0x3c1409e8b21037a 0x2452021c02507f6 0x10c04cc88f13ca) (w 0x9409e81c30cc6 0x23a43d680a51e0a 0x24c00282a50032 0x7541fe8f20800b)) (q (w 0x1402740258b26 0x1c6457d8088800b 0x3f0c00288a9004e 0x150400c858f0032) (w 0x10e0028019019a 0x230448882811df5 0x37140ea40899226 0x2bec044409d8f4a))) (q (q (w 0x6445480270e32 0x642c78043000a 0x307477388d68113 0x163c050c8e915f6) (w 0x1c640218089013a 0x10e00c80051152 0xfc1fd80930141 0x1445487190086)) (q (w 0x148403840058032 0x16002804e8033 0x1439c800901b5 0x31c4be40098b02) (w 0xe6c1f1871506d6 0x89411d403f800a 0x140048e628087 0x24f466d40098dce)))) (q (q (q (w 0x6fc7bb40719226 0x235a044c9131152 0x2c1462f888f037e 0x307446089110206) (w 0xfc4b54093922a 0x27609088de807f 0x24fc49b89a51131 0x18c00240a19196)) (q (w 0x1eb402180a480c7 0x8941144043800a 0x6fc00240a3800a 0x1c650f80708153) (w 0x18c07280a98152 0xce405540b7922a 0x1eb405280110476 0x2dc401f40ab800a))) (q (q (w 0x1b641a6835f1a9e 0xd6401fc0051852 0x1634376883f13ce 0x18c07280b70156) (w 0x14233800280c7 0x28b404480048157 0x2de07286ed1082 0x404c3088c631141)) (q (w 0x20fc4f380b711ae 0x2ac07289150dda 0x1d4410f40ab80c6 0x16ec01f86950a2a) (w 0x1eb405281311fde 0x3fba05bc0050e72 0x2dc05dc58d007e 0x1403180ab0e72))))) (q (q (q (q (w 0x268c4f3809280c7 0x24e3768847107e 0x274a055ca570009 0x28c0558b71008a) (w 0x1437383ab065a 0x3940548914808b 0x301c0384045808a 0x2404e80a108ce)) (q (w 0x260228063000a 0x2104516808900e1 0x2448a80e50dda 0x18c0494009800a) (w 0x14004873901ca 0x13f464c80388013 0x1419085a90a36 0x18e67d888e808b))) (q (q (w 0x1b6436f85491841 0x351c12f80390dba 0xc8467283e7022e 0x3fba01cc043000a) (w 0x4c4191814f0092 0x1802038c005014a 0x398c01a82db0daa 0x3fbc1ef829b0092)) (q (w 0x18c376883f13ce 0x1c4002800308ea 0xd605e80090072 0x2a5c30c812f1fa1) (w 0x36e402f8319029e 0x18c5174049800a 0xe401a8fdb0092 0x3f4405c40358012)))) (q (q (q (w 0x36e418c80031bca 0x7b46724049800a 0x3fbc1ef829b1a9e 0xd42c08b710092) (w 0x2401c8071000a 0x85c6768f52806b 0x4c4191858d1932 0x1401c8071006a)) (q (w 0x339405240358012 0x8ec38480448073 0xe409882610f5a 0x1461486d9022e) (w 0x11405d8070808b 0x2400280350e72 0xc2c45440099236 0xf7c6a7403590e6))) (q (q (w 0x32640b34045800a 0x17e04b88c08093 0x12038cc990429 0x163c02140898d7a) (w 0x22021c0090112 0xa0417840938b1e 0x1c640498afb1182 0xa7c04480431152)) (q (w 0x292044c0050012 0x10c044858f04f2 0x292004c009000a 0x24021809308ce) (w 0x10e0278009800a 0xc8404380151559 0x1407780bc8113 0x4a41f4842e8127)))))) (q (q (q (q (q (w 0x2762248004812f 0x7ca049c0930085 0x1409881a90672 0x292049c0430126) (w 0x4bc51540a194f6 0x148401c874d03b6 0x114002839b017a 0x1164608dc90db2)) (q (w 0x173422e844b1809 0x1cfc409880715ba 0xa0c48885af183e 0x5e43aa40a391ae) (w 0x2b74395881903ca 0x3014228845d0fae 0x17342e5844b0c66 0x2a614184810b5e))) (q (q (w 0xabc3cc809b1935 0x1e2c3d38c5d18c2 0x2a4403880f02aa 0xa0c051852f0a5a) (w 0x22a446b86a11222 0x102c05e80a51b9a 0x18c00986ad000a 0x244c43980450126)) (q (w 0x1eb2022c093111e 0x2b141d6900b19ca 0x1409888c10646 0xa5c4864045808a) (w 0x26941e780bd1222 0x16bc46b893d10e6 0x24c00980e50e32 0xe2031c2c90a82)))) (q (q (q (w 0xe6c6e486d90b8a 0x24c041891300c6 0x323a01cc2c9000a 0x17bc0ab8b71072e) (w 0x14098900b0a42 0x31046b582ae80c7 0x1f4c39f87ab0f3a 0xdec61990388107)) (q (w 0x17345a782af089e 0x16bc5168a310046 0x123464d409b82be 0x1e8c4d080230b9a) (w 0x2b43cc805514b6 0x31040bb806d18ba 0x26c3c287ab1cc2 0x18c00b88fb0106))) (q (q (w 0x57c46b89a51222 0x24c20585af1152 0x4c404a80e50d5a 0xb242a080050072) (w 0xe4a011c0451226 0xad439f86330f3a 0x1420586fb0b5e 0x704489828102be)) (q (w 0xe6c3a688a919ca 0xe409880230696 0x11416480e5000a 0x2302011c093111e) (w 0x1e201cc91b1706 0x204c72185d90cee 0x5f40ac8b030f56 0x235c4888c1f0da6))))) (q (q (q (q (w 0x26a414f8afb121a 0x142d7891b013a 0x244c1408093043a 0x223c01188a90072) (w 0x402c3d640238126 0x624002818f014a 0x1152011c04f0046 0x1f640948eab0846)) (q (w 0x192c00287151d6e 0x11609f80048073 0x3e740228c730811 0x2dc4139803d085a) (w 0x1d4201cc03919ba 0x3cfc01f8b710d0a 0x1461486d50c96 0x192c35e8038807b))) (q (q (w 0x14614803d0daa 0x22002c0430046 0x1602780051e0a 0x2f5404b85e103cd) (w 0x9d40c980ff0642 0x25c03f40098bde 0x162011c2750642 0x2c244b281730332)) (q (w 0x1a042dd8ca9009a 0xf671d80bc8073 0x34f4447806b0179 0x1448c802b1f22) (w 0x13c05288a9007a 0x2600480d4807b 0x17bc04089bf0829 0xc9c004403f8b22)))) (q (q (q (w 0x394011821c8013 0x5844cd4023804e 0x32142378199197a 0x1a042dd85ef17ea) (w 0x5444c788868087 0x17c40748ce4808b 0x2b43a68bea809b 0x23a202cc13109d6)) (q (w 0x2304088809f0322 0x34f444780090022 0x1eb448c802b1f22 0x1745774009800a) (w 0x41c1ed80330eba 0x117423785430e8e 0x7044d7871f0042 0xb2402180ed17ea))) (q (q (w 0x2b6434085bb121a 0x11da010c0051232 0x8446088271022 0x1fbc56c8d59045a) (w 0x2804518878913ce 0x20fc51288d7145a 0x30f46468841108e 0x22a4356888f0d42)) (q (w 0x8600284811232 0x23044748a81032d 0x1a040108ca917aa 0x1eb42f780090b76) (w 0x246c01e809500ea 0x2600288a90046 0xdcc3a180590e9d 0x209c6ad805511d2))))))) (q (q (q (q (q (q (w 0x356452d8e5f16e6 0x1a8400b88c1008a 0x235c0268039111e 0x279c4c08ad91226) (w 0x28c415380010f12 0x211c41f8a2d1402 0x2401f86ed1082 0x22a448d89190046)) (q (w 0x26002803d00ea 0x1484010c1ff03a9 0x26027800917e6 0x14842d48eab19c9) (w 0xce00289188047 0x207406981091011 0x87201cc027043a 0xf601380e5066a))) (q (q (w 0xfe064850f0195 0x22a405280391631 0x812021c0071f22 0x1161c78b1701c2) (w 0xe645480390069 0x156011810513b1 0x30c39584371d31 0x26bc38f87430c7e)) (q (w 0x2b6462480010f7a 0x1663cb8e3d1402 0x23a47198d1d046d 0x3e2c070900b15de) (w 0x304202ec56d1002 0x23a431483730196 0x1745598b19162e 0x28c448680a500b2)))) (q (q (q (w 0x280456c87ef1892 0x268c41f89e71c7a 0x235c1538913108e 0x1bb442087970002) (w 0x16600288c11232 0x46c47480550e3d 0x1ef44d787430c7e 0x244c5008ad91892)) (q (w 0x1448c8e3d054e 0xa041438059031e 0x268c52a88410fa6 0x1bb441f89e7108e) (w 0x15440d88ad080ab 0x7240f5803080b3 0x8c1ef858d05d2 0x32bc2e088e90016))) (q (q (w 0x24342aa8b47028e 0x356c460829b00b2 0x1d0c31f87f501f6 0x14943688045003a) (w 0x235c4898a5500aa 0x268c4f3873d15b2 0x28c400082a71892 0x211c41f88491402)) (q (w 0x120448c86ed1082 0x223a00ec0050a42 0x23a40ea8d0703de 0x294021856d2016) (w 0x24640038f910a42 0x1d4488801d1236 0x22a40048c1d0072 0x7448d858f000a))))) (q (q (q (q (w 0x307445480750072 0x7600280091222 0x23a2011c9af031d 0x356c4608d7f1c66) (w 0x235c52a80230c7e 0x44d189e715b2 0x2104423883f1402 0xf400289190dda)) (q (w 0x244445480bd0f5a 0xd41f588088047 0x22a401380e5043a 0x275c17688d6804f) (w 0x8c48d80270f5a 0x244548919003a 0x3a82004c04f000a 0x220c0d3887d0376))) (q (q (w 0x16f470b812d077a 0x1a40c980770b7e 0x874185851301fe 0x7600282eb01ca) (w 0x86c25880370abd 0x16c469c82a30fc6 0x20043a186cd0d9e 0x223c48d8d591a7a)) (q (w 0x244c1c781bf0482 0xa9c56c870111ae 0x28b450087bd0002 0x18ec39686ed1082) (w 0x24644548b1511d2 0xa7c00e4001800a 0x21c486854d11f6 0x40728035043a)))) (q (q (q (w 0x2448a8b1511d2 0x600289191152 0x21543ac858f0381 0x6fc46b82831ca2) (w 0xd0c69e8051111e 0x18ec4748001183a 0x22a448c8915162a 0x2d02000c0050012)) (q (w 0x264b78233146a 0x2002000c001009d 0x38c2e58b33041a 0x6d42458cc8803b) (w 0x83412b85cf0d72 0x1e2459a8841145a 0x1d3a011c6ed108e 0x35543a186571c66))) (q (q (w 0xa8c675856f0046 0x1c04071883f13ce 0x18ec37688411402 0xec62040238e5a) (w 0x6c0f4839107a2 0x1e3c3e087e50ae6 0x16cc6ad80090ec6 0x18ec00e86cf0b5e)) (q (w 0x1a046f8402781c6 0x61201ac6291f22 0xf447308d4503ea 0x26346aa877d0512) (w 0x26044f38841145a 0xb5201bc6ed107e 0x1dfc25889491862 0x243a987d50e62)))))) (q (q (q (q (q (w 0x1b3436785b11ab6 0x18ec1068e0b0e6e 0x2cd442087bd145a 0x279c1eb8981108e) (w 0x1cb42b786ed107e 0xdc71980088073 0xa8c2b78039131a 0x279c1eb8847166a)) (q (w 0x280438080e3107e 0x1cb431d86ed1082 0xde11a8ce48013 0x2c6201ac5f10069) (w 0x73a01cc6410ade 0x279c08d87430716 0x1c7a01dc6ed107e 0x325c52a8c49187e))) (q (q (w 0xe040e7403d9402 0x20fc4f38841007a 0x8342e5403d8dda 0x2c5a021c6470e02) (w 0xa41c5879b01ba 0xa652a8e3d066e 0xf346ab898b014d 0x212439e80290202)) (q (w 0x16b45168a010086 0x268c71e88411892 0x1bb441f89e7108e 0x116323833c8053) (w 0x197a02ac0051139 0x144404059800a 0x18e00288ce80bb 0x2ef2034c0050685)))) (q (q (q (w 0x1427a406b800a 0x1d6002895e80db 0x7a03bc005035d 0x65411f4005800a) (w 0x1d0a00fc19d007e 0x82a01fc3791c12 0x374c2c981d507de 0x4c4290900b107a)) (q (w 0x1fe1c08d8c80f3 0x156a039c19d00e5 0x132c0d68d2500a6 0x331a029c98d0ade) (w 0x15c4656401b8036 0xa94000405380a6 0x20e06c8b7a8103 0x10c58c8f8b0e01))) (q (q (w 0x210451685ad1402 0xf40c740938dda 0x111c7c8409b91ae 0x68418c80970c52) (w 0x26c48d40978002 0x28204dc0331222 0x3e4418c81a10302 0x2104624803d0126)) (q (w 0x1de448a80010dda 0x244448d88d70136 0x1c0c04188c0807b 0x235c62c863f0702) (w 0x268c4f3804314aa 0x20fc5168a010f72 0x16b43768841108e 0xcc48d8911007a))))) (q (q (q (q (w 0x23a41e18d56807b 0x10c46b8c59066e 0x28b450089a313ce 0x1bb44208847107e) (w 0x288a041c03d0b5a 0x246c01e8083201e 0x2df441f403d8066 0x2041c6ed1182)) (q (w 0x4c420f40939e1e 0x10c6aa409b8002 0x1e43d6409d8102 0x1e601e8449014a) (w 0x28047c88a3d11ad 0x29f401e800700f2 0x27e2c780a480f3 0x27203cc0790065))) (q (q (w 0x16b439687010ae2 0x28b450088db1d06 0x14401c86ed1082 0x8f2050c079007a) (w 0x27c00080d700fa 0x56c55a40a3807a 0x4098832f07d6 0x23041448c1e814f)) (q (w 0x1bb4420858f15f6 0x1c6405389150142 0x2f42058079007a 0x29a448a403d8146) (w 0x210450088e911ae 0xcc03c803d0dda 0xa4c0dc8148807b 0x400180798002)))) (q (q (q (w 0x7dc53240a1807a 0xa051c00117aa 0x401e80a101ae 0x64c18d81328143) (w 0x22c48d40a98002 0x5ac48d408b91d2 0x3c5401840ab91d2 0x18412c40ad937e)) (q (w 0x3a9c088846f015a 0x17bc1998011103a 0xc030c0010a42 0xa056c001007a) (w 0x2b401e850f1da6 0x139402c40b78002 0xccc00881dd0946 0xc02cc0010a42))) (q (q (w 0xf42f780ad016e 0x22e050808b0002 0x2864748ec111ad 0xf429080210115) (w 0x246c67588d68043 0x654024408b922a 0x23c01e832f0526 0x22c37640ad8002)) (q (w 0xc01080ad0117 0x9a056c001007a 0xa7c056402787ae 0x279c05540ad807a) (w 0x2ae05686ed107e 0x2aa050cf910141 0xd42055c03d07f6 0x33c46581df0512))))))))) (q (q (q (q (q (q (q (w 0x3a0c37e863b0c42 0x2ac09c40b78c52 0x1eb2010c0ad0042 0x2b601080ab831e) (w 0x7f40068501165d 0x40242dd861f0c42 0x1a0418c81a10eb6 0x1bb2006c001007a)) (q (w 0x1c00680bb877e 0xfa435f83b8801b 0xc6409788a315aa 0xea4287803d0b76) (w 0x2ec000800d0c9a 0x843d6400d800e 0x252a006c00d0177 0x33ac48d40c39d0e))) (q (q (w 0x20fc4f380ad0186 0x235c12080c38dda 0x31e01e800d080e 0x85400586950575) (w 0xc640db826713f2 0x235a064c0010b76 0x16c03380c90186 0xf40068021018e)) (q (w 0x2ec01e82410002 0x279c65c88e8801b 0x3437688d7107e 0x30e00380bb9236) (w 0x2da045c08b0159 0x9742dd87ff07f6 0x2a7c46b40ad8d26 0x28043dc80bb015a)))) (q (q (q (w 0x3406186ed1082 0x2ccc04e400d807a 0x1c0407188dd0b5e 0x1ba04ecf911dde) (w 0xd0400a81291fb2 0x1c041b989f714ca 0x8437688411402 0x17c4196800d1f22)) (q (w 0x840448001007a 0x1eb413a803d0be2 0x20c48d406f8042 0xf4001801715ee) (w 0x21045008a2d013a 0x102c010806f0dda 0x843d68001001a 0x86045800d0142))) (q (q (w 0x86010829f0079 0xcc010800d0141 0x540b2800a801b 0x64c792808701f2) (w 0x2005c0010636 0x340407940218006 0xa4c08b858d0002 0x72c3ec403d8002)) (q (w 0x47420483a90a3e 0x4098880913ee 0x230417f887280df 0xbac01e806f0107) (w 0xc4c441403d801a 0x114c05c406f913e 0x339464c86431146 0x24c0098c050b1a))))) (q (q (q (q (w 0x2f400085911dda 0xf400682eb0126 0xef406287d88113 0x10c421783730752) (w 0x2cc0428b9104da 0x23c09880170117 0xf40448c070336 0x226000800d05d6)) (q (w 0x4044807d0f59 0x1eb204ec089014a 0x93474f40a1811e 0xea47d08a651fb2) (w 0x2b1403940ad8002 0x22405240b38262 0x3417580b3016f 0x2860508c068167))) (q (q (w 0x274044800d0166 0x25c08540b38002 0xaf204bc2171a7e 0x326403284f91376) (w 0xea44518077031a 0x1de00080050526 0x198c3118c831ef5 0x41b9841d02de)) (q (w 0xfa47788d5c8173 0x1dc26c80b90856 0x4c4562862900ea 0x1d6002856d05d6) (w 0x3c43ac80b916ad 0x1c7c1de81ad0856 0x213c25289e70ee2 0x1bfc4aa88d710aa)))) (q (q (q (w 0xbac0e0809700ea 0x142b68131001a 0x22404e891b2016 0x2dc04487ad0166) (w 0x34044809d0142 0x23e2002c0330002 0xb4474400f801e 0x4002870f001a)) (q (w 0x2940008091005b 0x1c3c3d6402d805a 0x1de80e88e880eb 0xb6002800d005a) (w 0x440e85fd0161 0x1ee03d88e88113 0x16002802d001a 0xb602a831300b9))) (q (q (w 0x1634000829300e1 0x1c403c87ac80e3 0xc002800d05d6 0x84a038c001000a) (w 0x3cac792800b0b4a 0x2db2005c0010152 0x2c1318c4d017e 0xa4c002800d05d6)) (q (w 0x3b2a005c00100e2 0x13dc08c897b0372 0x64c7958f250b4a 0x414985f10152) (w 0xbac002800b00ee 0x172005c00d00e2 0x18a02ec06305fe 0x22a02ac05505fa)))))) (q (q (q (q (q (w 0x23c00b80550262 0xbac01e8c070336 0xf6000800b001a 0xea45d4811d137d) (w 0x9d42f8880913ee 0x2c6c38040558002 0x28c5ea83730cc6 0x4a43ec4035806a)) (q (w 0x1b2c4df80ad09ce 0xd400a810f0d92 0x9d402a894f00ba 0x1400682eb0be2) (w 0x3405080010016 0x16000803d0016 0x3b4c030850f00b1 0x1ea00ac0010be2))) (q (q (w 0x1600680050016 0x403e80930f59 0xd600280688017 0x401a800b0005) (w 0x1bfc03f8e1a8017 0x2c1ac403d992e 0x1ae43388bd08017 0x15bc11384890d62)) (q (w 0x18ec37f87010702 0x63c040837f11f6 0x218c5a28a01166a 0x2454005886110be) (w 0x1f40d2840b11ae 0xcc48d8001000a 0xc000807d0f5a 0xd5a005c001006a)))) (q (q (q (w 0xb6016906b0626 0x31644b780450079 0x2e0201ec07f18a2 0x33245e786b90356) (w 0x18ec37f856f0e8e 0x218c5a28b35111e 0x1cc03f803d10c2 0x13ac017800b06fe)) (q (w 0x120446b8005122a 0xa4c02480930f5a 0x401a800d05d6 0x6c029871e807b) (w 0xc540e08c510c76 0x1d3c4b787b30fae 0x1dc4628819518b2 0x21544278b4513ce))) (q (q (w 0x245446b8481007a 0x254002840b0f5a 0x12427580930592 0xd400682eb0526) (w 0x246c01980010102 0x11e4285814c8037 0x109a017c05b005e 0x2bc45df812b0572)) (q (w 0x21401780010062 0x23404d80b5015e 0xd4025813100ce 0x16c00b800d05d6) (w 0x14005801b011e 0x6c04787ad0002 0xc016401b8002 0x14006801b00de))))) (q (q (q (q (w 0x223a005c0010016 0xc4c439401b8926 0x3043d6402d911e 0x2c0028035010e) (w 0xbe006800b00f6 0x3c035831100d9 0x2c01780050006 0x2c03b8001001a)) (q (w 0x160538003801a 0xc1498a5916bd 0x1600280a50002 0x403e8bf30005) (w 0x1600680050106 0xc006823d0035 0x3bb4250400b800a 0x10a41d4851b014a))) (q (q (w 0xa7c0a5815b00ae 0xfac00982eb1706 0x14006800b180e 0xc5f980010006) (w 0xc0128000800b 0x1dc006800500f6 0x202c001c005001a 0x88404740058002)) (q (w 0x4001800501fa 0x1d340428b908017 0xe543d681310136 0x2c00b80010006) (w 0x6fc0014005800a 0x1c0404080268017 0x1ee459a89e71302 0x211c41f8a2d1402)))) (q (q (q (w 0x1bb4396863b1082 0x246c00d89151182 0x2c00182210816 0x8a006c001000a) (w 0x204447891b0036 0x8840068915001f 0x4002800b0006 0x19409281d0801b)) (q (w 0x26ec12782bd084e 0x1444fe83e50842 0x4e000832f072a 0x2c009800d0065) (w 0x62002c003000a 0x3600a818f032a 0x2aa009c02b0039 0x2245dc400d801a))) (q (q (w 0x128c40e843b002a 0x462fe80110a42 0x244200ac0750001 0xd8c01f40178052) (w 0x13477789130ae2 0x28044f38d95002e 0x23a43768841107e 0x1ab400287ad00f6)) (q (w 0x4448d8015034a 0x9c2006c033001a 0x17bc0dc826507e6 0x3e4400987008023) (w 0x3bba009c003003e 0x28b45008013003e 0x4e00186ed1082 0x4a008c0110001))))))) (q (q (q (q (q (w 0x4e006800500ee 0x1447480410dd9 0x1400acd811182 0x3400980179236) (w 0x8bc07b803a8027 0x15bc44780771222 0x38cc19b401991d2 0x8444d189e70037)) (q (w 0xe2c4208847107e 0x24443768b19162e 0x1400c807711d2 0x3400180111236) (w 0x4600680170026 0x43d680bf19c9 0x1400680150022 0x23a2006c0331236))) (q (q (w 0x26a40014011822a 0x10cc4c3400d801a 0x382c5e1828d1492 0x2304488891314a6) (w 0x28b43e989a3111e 0x2104423856f0ae2 0x3e445ab86ed1632 0x5619980008027)) (q (w 0x58a00bc3950001 0x20477f401d8102 0x605f8000803f 0x8a004c0810011) (w 0x360458c40238102 0x1440344025800a 0x46724027801a 0xae0068b8e8003)))) (q (q (q (w 0x263400f824303e9 0x268c4c0804309de 0x1cdc5168a01166a 0xbe44208847107e) (w 0x230409b8c1d1222 0x15bc2b888e9122a 0x4da00fc00d000a 0x7c37f8855144a)) (q (w 0x63c00281a5005f 0x2af2018c02b0002 0x294c27781b30916 0x1e244d18b490b92) (w 0x96c5168a01166a 0x211c48a8c1d1222 0x1bb4474801f1082 0xac0188d81004a))) (q (q (w 0x40c78005001a 0x242c7891a8063 0x447488c105f2 0x1448a81a50ba2) (w 0x260c7800d0062 0x2448a858f001d 0x6006818f0002 0x1a2004c00d1229)) (q (w 0xc023800f801a 0xc401780268063 0xbe0158005034a 0x19ac018c54d1991) (w 0x24445168b350d72 0x211c12d8099121a 0x15bc2b888e91082 0x11c0129019003e))))) (q (q (q (q (w 0xc0138009001e 0xac0008005001a 0x3543d6400d805e 0x3400a8001000a) (w 0x1dd400e85ce801b 0x38cc7c58233099e 0x7d43808d950e3a 0x28b450089e71302)) (q (w 0x100458c8841107e 0x246c460801105f2 0x694028800511d2 0x3e004802b001a) (w 0x1c046ca822b1f15 0x21044238a01166a 0x1dc44786ed1632 0x24007800511d2))) (q (q (w 0x2432007c0090c76 0x8c44740118002 0x24002800d00ee 0xc023891b001e) (w 0x34e44a48e4a801b 0xbe43ed89690472 0x26044238b35145a 0x28043808389107e)) (q (w 0xc200ac4011082 0x545758b4909e2 0x2cd451680010382 0x1dfc3bb8743108e) (w 0x280438083890e8e 0x2401c84011082 0x230417c8b190ae2 0xac00888e9001a)))) (q (q (q (w 0x6019800f000a 0x246c48883110051 0x1ab4000887311d2 0x16034800b034a) (w 0x160028001013d 0x260018017006d 0x246a005c0191235 0x23a41c589110036)) (q (w 0x20fc4f388471346 0x2c6410886ed1082 0x4131800b162e 0x294004818f000a) (w 0xf52004c0690002 0x240028001005a 0x4c4eb81c08013 0xc0038047180e))) (q (q (w 0x2402880050002 0x13bc2a98a08800f 0x24544398911111e 0x2cd44d18b8f11d2) (w 0x1bb442088471402 0x1400086bd04c6 0x17a005c0070012 0xc0048047000e)) (w 0x401080050016 0x4f0066 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h42 h44 h50 h52 h58 h59 h61 h64 h106 h111 h112 h114 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2439571 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,Z1582,(R Z2694 u114 114)⟩,⟨⟨Z504,Z4030,Z504,Z504⟩,(R u57 Z1220 57),Z1799,Z2833⟩,⟨⟨(R u7 Z694 7),Z4107,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z916,Z1491,(R u112 Z2371 112),Z3505⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3806,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z1625,(R Z2748 u125 125)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R u121 Z1260 121),(R Z1850 u108 108),Z2853⟩,⟨⟨Z751,Z4127,Z751,Z751⟩,Z1406,(R u112 Z2054 112),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨(R Z949 u67 67),Z1514,(R u112 (R u111 Z2463 111) 112),Z3566⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3859,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u65 Z1679 65),Z2767⟩,⟨⟨Z599,(R (R Z4066 u42 42) u106 106),Z599,Z599⟩,Z1318,(R Z1900 u69 69),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z821 65),Z4159,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1422,Z2185,Z3352⟩,⟨Z984,Z1537,(R u121 Z2531 121),Z3599⟩⟩,⟨⟨⟨Z450,Z3883,Z450,Z450⟩,(R Z1187 u8 8),Z1752,(R Z2805 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4087,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1370 u123 123),(R u70 Z1947 70),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R u50 Z863 50),Z1460,(R u111 Z2304 111),Z3425⟩,⟨Z1013,Z1562,Z2632,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),Z1586,(R Z2699 u114 114)⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,(R u57 Z1229 57),(R u44 Z1810 44),Z2837⟩,⟨⟨(R Z709 u47 47),Z4111,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1390,(R u71 Z2003 71),Z3201⟩,⟨Z925,Z1496,(R u112 (R u111 Z2411 111) 112),Z3512⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3827,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1113 7),(R Z1635 u128 128),Z2753⟩,⟨⟨Z570,(R (R Z4052 u42 42) u106 106),Z570,Z570⟩,Z1280,Z1860,Z2857⟩,⟨⟨(R u112 Z775 112),Z4131,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1410,(R u57 Z2078 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z953,Z1519,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3572⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3864,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),Z1687,Z2777⟩,⟨⟨Z616,Z4072,Z616,Z616⟩,Z1322,(R u6 Z1912 6),(R Z2910 u128 128)⟩,⟨⟨(R u65 Z830 65),Z4163,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1427,(R u111 Z2214 111),Z3376⟩,⟨Z990,Z1541,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4015,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1194,(R Z1768 u3 3),Z2811⟩,⟨⟨(R u70 Z667 70),(R (R Z4091 u42 42) u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1374 u123 123),Z1952,(R (R Z2998 u106 106) u114 114)⟩,⟨Z882,(R Z1476 u125 125),(R u111 Z2317 111),Z3469⟩,⟨(R Z1027 u5 5),Z1566,(R Z2645 u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨Z187,Z3784,Z187,Z187⟩,(R u6 Z1077 6),(R Z1609 u64 64),Z2713⟩,⟨⟨(R Z525 u67 67),Z4038,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1235 57),Z1832,Z2841⟩,⟨⟨(R u111 (R u71 Z721 71) 111),(R (R Z4117 u42 42) u106 106),(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1394,(R (R Z2033 u8 8) u48 48),(R (R Z3206 u125 125) u128 128)⟩,⟨Z931,Z1502,(R u112 (R u111 Z2415 111) 112),Z3521⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3833,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1122 7),(R Z1639 u128 128),(R u50 Z2758 50)⟩,⟨⟨(R Z577 u108 108),Z4058,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1294 u58 58),(R Z1875 u5 5),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u112 Z784 112),Z4137,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1414,(R u121 Z2102 121),Z3320⟩,⟨(R Z975 u52 52),Z1525,(R u57 (R u50 Z2496 50) 57),Z3579⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3874,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1163,(R (R Z1715 u2 2) u42 42),Z2787⟩,⟨⟨(R Z628 u69 69),Z4076,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1344 u59 59),(R u6 Z1924 6),(R u57 Z2928 57)⟩,⟨⟨Z840,Z4167,Z840,Z840⟩,(R Z1450 u61 61),(R u44 Z2233 44),Z3384⟩,⟨Z995,Z1547,Z2594,Z3619⟩⟩,⟨⟨⟨Z480,Z4020,Z480,Z480⟩,Z1202,Z1777,Z2815⟩,⟨⟨(R u70 Z674 70),Z4097,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1378,(R u7 Z1968 7),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1480 u125 125),Z2339,Z3486⟩,⟨Z1035,Z1571,Z2680,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3792,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R Z1613 u64 64),Z2729⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,(R u121 Z1252 121),(R Z1846 u108 108),Z2846⟩,⟨⟨(R u71 Z729 71),(R (R Z4121 u42 42) u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1402,(R u112 Z2045 112),Z3211⟩,⟨Z939,Z1510,(R u111 Z2422 111),Z3547⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3840,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),Z1661,Z2762⟩,⟨⟨Z584,Z4062,Z584,Z584⟩,Z1312,Z1884,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4155,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1418,(R u121 Z2109 121),Z3333⟩,⟨Z979,Z1532,(R u57 Z2503 57),Z3591⟩⟩,⟨⟨⟨Z427,Z3879,Z427,Z427⟩,Z1178,(R (R (R Z1744 u66 66) u106 106) u114 114),(R Z2800 u114 114)⟩,⟨⟨(R u6 Z642 6),Z4080,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1354,(R u70 Z1940 70),(R u121 Z2934 121)⟩,⟨(R u50 Z854 50),(R Z1454 u61 61),Z2283,Z3408⟩,⟨Z1001,Z1553,(R (R Z2618 u52 52) u59 59),Z3633⟩⟩,⟨⟨⟨Z493,Z4026,Z493,Z493⟩,(R Z1212 u72 72),Z1789,Z2820⟩,⟨⟨Z682,Z4101,Z682,Z682⟩,Z1382,(R u71 Z1988 71),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨Z902,Z1486,(R u112 Z2359 112),Z3495⟩,⟨Z1045,Z1576,Z2690,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3756,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1060 6),Z1583,(R Z2695 u114 114)⟩,⟨⟨Z506,Z4031,Z506,Z506⟩,(R u57 Z1223 57),Z1800,Z2834⟩,⟨⟨(R u7 Z697 7),Z4108,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u111 (R u71 Z1999 71) 111),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z919 u3 3),Z1492,(R Z2380 u106 106),Z3508⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3817,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z1627,(R Z2750 u125 125)⟩,⟨⟨Z558,Z4049,Z558,Z558⟩,(R u121 Z1261 121),(R Z1851 u108 108),Z2854⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4128,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1407,(R Z2060 u72 72),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R Z950 u67 67),Z1516,(R u112 (R u111 Z2465 111) 112),Z3568⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3860,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u65 Z1682 65),Z2768⟩,⟨⟨(R Z601 u5 5),Z4067,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1319,(R Z1901 u69 69),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z824 65),Z4160,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1423,(R (R Z2196 u47 47) u59 59),Z3372⟩,⟨Z985,Z1538,(R u121 Z2532 121),Z3602⟩⟩,⟨⟨⟨Z453,Z3884,Z453,Z453⟩,Z1190,Z1754,Z2806⟩,⟨⟨(R u6 Z653 6),Z4088,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1371 u123 123),(R u70 Z1949 70),(R u121 Z2973 121)⟩,⟨(R Z866 u2 2),Z1462,(R u111 Z2306 111),Z3443⟩,⟨Z1019,Z1563,(R Z2641 u123 123),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3778,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1071 6),Z1587,Z2700⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,(R u57 Z1231 57),Z1812,Z2838⟩,⟨⟨(R u71 Z714 71),Z4112,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R u111 (R u71 Z2004 71) 111),Z3202⟩,⟨Z926,Z1497,(R u112 (R u111 Z2412 111) 112),Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3828,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R Z1636 u128 128),(R u50 Z2754 50)⟩,⟨⟨Z574,Z4053,Z574,Z574⟩,(R Z1291 u58 58),Z1866,Z2858⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,Z1411,(R u57 Z2080 57),Z3317⟩,⟨Z962,Z1520,Z2488,Z3574⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3866,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),Z1693,Z2781⟩,⟨⟨Z622,Z4073,Z622,Z622⟩,Z1327,(R u6 Z1914 6),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1428,(R (R Z2220 u108 108) u123 123),Z3378⟩,⟨Z991,Z1543,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3614⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4016,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1196,Z1773,Z2812⟩,⟨⟨(R u70 Z668 70),Z4092,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,Z1958,Z3052⟩,⟨(R Z892 u66 66),(R Z1477 u125 125),(R Z2327 u125 125),Z3472⟩,⟨Z1031,Z1567,(R Z2646 u123 123),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3786,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),(R Z1610 u64 64),(R Z2721 u61 61)⟩,⟨⟨(R Z526 u67 67),Z4039,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1246 121),Z1837,Z2843⟩,⟨⟨(R u71 Z723 71),(R (R Z4118 u42 42) u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,Z2038,(R (R Z3207 u125 125) u128 128)⟩,⟨Z933,Z1505,(R u112 (R u111 Z2416 111) 112),Z3524⟩⟩,⟨⟨⟨Z368,Z3835,Z368,Z368⟩,(R u7 Z1124 7),(R u1 Z1644 1),(R u50 Z2759 50)⟩,⟨⟨(R Z578 u108 108),Z4059,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1295 u58 58),Z1880,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z786 u72 72),Z4138,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1415,(R u121 Z2104 121),Z3321⟩,⟨(R Z976 u52 52),Z1526,(R u57 (R u50 Z2497 50) 57),Z3581⟩⟩,⟨⟨⟨Z417,Z3875,Z417,Z417⟩,Z1168,Z1720,Z2788⟩,⟨⟨Z633,Z4077,Z633,Z633⟩,(R Z1345 u59 59),(R u6 Z1925 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z845,(R Z1451 u61 61),(R u44 Z2243 44),Z3385⟩,⟨Z998,Z1549,Z2607,Z3620⟩⟩,⟨⟨⟨Z481,(R (R Z4021 u42 42) u106 106),Z481,Z481⟩,Z1204,Z1778,Z2817⟩,⟨⟨(R u70 Z676 70),Z4098,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1379,(R u7 Z1971 7),(R (R Z3100 u123 123) u128 128)⟩,⟨(R (R Z897 u66 66) u114 114),Z1481,(R (R Z2351 u42 42) u48 48),Z3488⟩,⟨Z1039,Z1572,Z2681,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3801,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),Z1614,Z2736⟩,⟨⟨(R u44 Z542 44),Z4045,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u121 Z1255 121),(R Z1847 u108 108),Z2847⟩,⟨⟨(R u111 (R u71 Z730 71) 111),(R (R Z4122 u42 42) u106 106),(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1403,(R u112 Z2048 112),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨Z942,Z1511,(R u111 Z2425 111),Z3550⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3841,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u65 Z1670 65),(R u50 Z2764 50)⟩,⟨⟨Z587,Z4063,Z587,Z587⟩,Z1313,Z1886,Z2889⟩,⟨⟨(R u1 Z806 1),Z4156,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1419,(R Z2112 u106 106),Z3335⟩,⟨Z980,Z1533,(R u121 Z2525 121),Z3593⟩⟩,⟨⟨⟨Z433,Z3880,Z433,Z433⟩,Z1181,(R (R (R Z1745 u66 66) u106 106) u114 114),(R Z2801 u114 114)⟩,⟨⟨(R u6 Z647 6),Z4084,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1356,(R u70 Z1941 70),(R u121 Z2942 121)⟩,⟨Z856,Z1456,(R (R Z2297 u47 47) u61 61),Z3413⟩,⟨Z1002,Z1555,Z2623,Z3635⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4027,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1213 u72 72),(R Z1794 u67 67),Z2821⟩,⟨⟨Z686,(R (R Z4102 u42 42) u106 106),Z686,Z686⟩,Z1383,(R u71 Z1991 71),Z3158⟩,⟨Z905,Z1487,Z2363,Z3496⟩,⟨Z1048,Z1578,Z2691,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z1584,(R Z2696 u114 114)⟩,⟨⟨Z507,Z4032,Z507,Z507⟩,(R u57 Z1225 57),Z1803,Z2835⟩,⟨⟨(R u7 Z700 7),Z4109,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u71 Z2000 71),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z921 u3 3),Z1493,(R u112 (R u111 Z2409 111) 112),Z3509⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3823,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),Z1630,(R Z2751 u125 125)⟩,⟨⟨Z561,Z4050,Z561,Z561⟩,Z1269,Z1852,Z2855⟩,⟨⟨Z771,Z4129,Z771,Z771⟩,Z1408,Z2064,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨Z951,Z1517,(R u112 (R u111 Z2470 111) 112),Z3569⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3861,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R u65 Z1684 65),(R u50 Z2770 50)⟩,⟨⟨(R Z602 u5 5),Z4068,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1320,(R Z1902 u69 69),Z2908⟩,⟨⟨(R u65 Z826 65),Z4161,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1425,(R u111 Z2207 111),Z3373⟩,⟨Z986,Z1539,(R Z2537 u114 114),Z3606⟩⟩,⟨⟨⟨Z459,Z3885,Z459,Z459⟩,Z1191,Z1760,Z2807⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1372 u123 123),(R u70 Z1950 70),(R u121 Z2976 121)⟩,⟨Z873,Z1468,Z2311,Z3446⟩,⟨Z1022,Z1564,(R Z2642 u123 123),Z3663⟩⟩⟩,⟨⟨⟨⟨Z161,Z3780,Z161,Z161⟩,(R u6 Z1074 6),Z1589,Z2703⟩,⟨⟨(R Z521 u67 67),Z4036,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1232 57),(R u44 Z1814 44),Z2839⟩,⟨⟨(R u71 Z717 71),(R (R Z4113 u42 42) u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,Z2011,Z3204⟩,⟨Z928,Z1499,(R u112 (R u111 Z2413 111) 112),Z3517⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3829,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R Z1637 u128 128),Z2755⟩,⟨⟨(R Z575 u108 108),Z4054,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1292 u58 58),Z1869,Z2859⟩,⟨⟨(R u112 Z778 112),Z4135,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1412,(R u57 Z2081 57),Z3318⟩,⟨(R Z973 u52 52),Z1522,(R u57 (R u50 Z2490 50) 57),Z3575⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3868,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1156 71),(R u50 Z1696 50),Z2782⟩,⟨⟨Z625,Z4074,Z625,Z625⟩,Z1330,(R u6 Z1920 6),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z834 65),Z4165,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1430,(R u44 Z2231 44),Z3380⟩,⟨Z992,Z1544,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3615⟩⟩,⟨⟨⟨Z474,Z4017,Z474,Z474⟩,Z1198,Z1774,Z2813⟩,⟨⟨(R u70 Z670 70),Z4093,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1376,(R u7 Z1962 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1478 u125 125),Z2329,Z3477⟩,⟨Z1032,Z1569,Z2678,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3787,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R Z1611 u64 64),(R Z2722 u61 61)⟩,⟨⟨Z527,Z4042,Z527,Z527⟩,(R u121 Z1249 121),Z1841,Z2844⟩,⟨⟨(R u71 Z726 71),(R (R Z4119 u42 42) u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1396,(R u112 Z2042 112),(R (R Z3208 u125 125) u128 128)⟩,⟨Z935,Z1508,(R u112 (R u111 Z2418 111) 112),Z3545⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3837,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u1 Z1647 1),(R u50 Z2760 50)⟩,⟨⟨(R Z579 u108 108),Z4060,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1306,Z1881,(R Z2882 u52 52)⟩,⟨⟨(R u1 Z795 1),Z4153,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,(R u121 Z2106 121),Z3323⟩,⟨(R Z977 u52 52),Z1528,(R u57 Z2499 57),Z3585⟩⟩,⟨⟨⟨Z421,Z3876,Z421,Z421⟩,Z1172,(R (R Z1742 u66 66) u114 114),Z2793⟩,⟨⟨(R u6 Z635 6),Z4078,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1346 u59 59),(R u70 Z1935 70),(R u121 Z2932 121)⟩,⟨Z847,(R Z1452 u61 61),(R (R u44 (R Z2245 u42 42) 44) u48 48),Z3386⟩,⟨Z999,Z1550,(R (R Z2615 u52 52) u59 59),Z3627⟩⟩,⟨⟨⟨Z484,Z4022,Z484,Z484⟩,Z1207,Z1780,Z2818⟩,⟨⟨(R u70 Z677 70),Z4099,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1380,(R u7 Z1974 7),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨Z898,Z1482,(R u112 Z2357 112),Z3489⟩,⟨Z1041,Z1573,Z2682,Z3732⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3803,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),Z1615,Z2745⟩,⟨⟨(R u44 Z543 44),Z4046,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u121 Z1257 121),Z1848,Z2849⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z4123,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1404,Z2049,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z945 u67 67),Z1512,(R u111 Z2427 111),Z3563⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3854,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u65 Z1673 65),(R u50 Z2765 50)⟩,⟨⟨Z590,Z4064,Z590,Z590⟩,Z1316,Z1892,Z2891⟩,⟨⟨(R u1 Z809 1),Z4157,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1420,Z2170,Z3339⟩,⟨Z981,Z1534,(R u121 Z2528 121),Z3596⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3881,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R Z1184 u8 8),Z1746,(R Z2802 u114 114)⟩,⟨⟨(R u6 Z648 6),Z4085,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1360,(R u70 Z1944 70),(R u121 Z2943 121)⟩,⟨(R u50 Z858 50),Z1457,(R (R Z2299 u47 47) u61 61),Z3415⟩,⟨Z1003,Z1558,Z2624,Z3642⟩⟩,⟨⟨⟨Z501,Z4028,Z501,Z501⟩,(R Z1215 u72 72),(R Z1797 u67 67),Z2823⟩,⟨⟨(R u7 Z688 7),Z4103,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1384,(R u111 (R u71 Z1993 71) 111),Z3178⟩,⟨Z907,Z1488,Z2365,Z3500⟩,⟨(R Z1051 u69 69),Z1579,Z2692,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z1585,(R Z2697 u114 114)⟩,⟨⟨Z510,Z4033,Z510,Z510⟩,(R u57 Z1226 57),(R u44 Z1804 44),Z2836⟩,⟨⟨(R u7 Z703 7),Z4110,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1389,(R u111 (R u71 Z2002 71) 111),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z924 u3 3),Z1494,(R u112 (R u111 Z2410 111) 112),Z3510⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3826,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,Z1634,(R Z2752 u125 125)⟩,⟨⟨Z567,Z4051,Z567,Z567⟩,Z1274,Z1854,Z2856⟩,⟨⟨(R u112 Z772 112),Z4130,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1409,(R u57 Z2076 57),(R u111 Z3257 111)⟩,⟨Z952,Z1518,(R u112 Z2476 112),Z3570⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3862,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1152 71),(R u65 Z1685 65),(R u50 Z2771 50)⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,Z1321,(R u6 Z1909 6),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z828 65),Z4162,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1426,(R u111 Z2209 111),Z3375⟩,⟨Z989,Z1540,(R u50 Z2548 50),Z3610⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3886,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1193,Z1763,Z2808⟩,⟨⟨(R u70 Z664 70),Z4090,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u70 Z1951 70),(R u121 Z2979 121)⟩,⟨Z876,Z1471,(R u111 Z2315 111),Z3465⟩,⟨(R Z1025 u5 5),Z1565,(R Z2644 u123 123),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3783,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),Z1608,Z2707⟩,⟨⟨(R Z522 u67 67),(R (R Z4037 u42 42) u106 106),(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1234 57),Z1828,Z2840⟩,⟨⟨(R u71 Z720 71),(R (R Z4114 u42 42) u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,Z2017,(R (R Z3205 u125 125) u128 128)⟩,⟨Z929,Z1500,(R u112 (R u111 Z2414 111) 112),Z3519⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3830,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),(R Z1638 u128 128),Z2757⟩,⟨⟨(R Z576 u108 108),Z4057,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1293 u58 58),(R Z1874 u5 5),Z2863⟩,⟨⟨(R u112 Z781 112),Z4136,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1413,(R u57 Z2083 57),Z3319⟩,⟨(R Z974 u52 52),Z1523,(R u57 (R u50 Z2493 50) 57),Z3577⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3873,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1158,(R u50 Z1705 50),Z2783⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1336,(R u6 Z1923 6),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z837 65),Z4166,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1440,(R u44 Z2232 44),Z3382⟩,⟨Z994,Z1546,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3616⟩⟩,⟨⟨⟨Z478,Z4019,Z478,Z478⟩,Z1200,Z1775,Z2814⟩,⟨⟨(R u70 Z673 70),Z4096,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1377,(R u7 Z1965 7),Z3093⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1479 u125 125),Z2337,Z3479⟩,⟨Z1034,Z1570,Z2679,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3789,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),(R Z1612 u64 64),(R Z2725 u61 61)⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,(R u121 Z1251 121),Z1844,Z2845⟩,⟨⟨(R u111 (R u71 Z727 71) 111),(R (R Z4120 u42 42) u106 106),(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1400,Z2043,(R Z3209 u125 125)⟩,⟨Z937,Z1509,(R u111 Z2421 111),Z3546⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3839,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u1 Z1653 1),Z2761⟩,⟨⟨Z580,Z4061,Z580,Z580⟩,Z1307,Z1883,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4154,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,(R u121 Z2107 121),Z3331⟩,⟨Z978,Z1531,(R u57 Z2502 57),Z3589⟩⟩,⟨⟨⟨Z424,Z3877,Z424,Z424⟩,Z1176,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2794⟩,⟨⟨(R u6 Z641 6),(R (R Z4079 u42 42) u106 106),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1347 u59 59),(R u70 Z1938 70),(R u121 Z2933 121)⟩,⟨(R u50 Z849 50),(R Z1453 u61 61),Z2276,Z3388⟩,⟨Z1000,Z1552,(R (R Z2616 u52 52) u59 59),Z3632⟩⟩,⟨⟨⟨Z490,Z4023,Z490,Z490⟩,(R Z1210 u72 72),Z1786,Z2819⟩,⟨⟨(R u70 Z679 70),Z4100,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1381,(R u7 Z1977 7),(R (R Z3102 u108 108) u123 123)⟩,⟨Z900,Z1485,(R u112 Z2358 112),Z3491⟩,⟨Z1043,Z1575,Z2683,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3805,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),Z1619,(R Z2747 u125 125)⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,(R u121 Z1258 121),(R Z1849 u108 108),Z2850⟩,⟨⟨Z745,Z4126,Z745,Z745⟩,Z1405,(R u112 Z2051 112),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z947 u67 67),Z1513,(R u111 Z2434 111),Z3564⟩⟩,⟨⟨⟨Z391,Z3858,Z391,Z391⟩,(R u71 Z1144 71),(R u65 Z1676 65),(R u50 Z2766 50)⟩,⟨⟨Z596,Z4065,Z596,Z596⟩,Z1317,Z1895,Z2898⟩,⟨⟨Z814,Z4158,Z814,Z814⟩,Z1421,(R u44 Z2172 44),Z3341⟩,⟨Z982,Z1535,(R u121 Z2529 121),Z3598⟩⟩,⟨⟨⟨Z448,Z3882,Z448,Z448⟩,(R Z1186 u8 8),Z1749,(R Z2804 u114 114)⟩,⟨⟨(R u6 Z650 6),Z4086,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R u70 Z1946 70),(R u121 Z2944 121)⟩,⟨(R u50 Z860 50),Z1459,(R (R Z2302 u47 47) u61 61),Z3417⟩,⟨Z1004,Z1561,Z2630,Z3644⟩⟩,⟨⟨⟨Z503,Z4029,Z503,Z503⟩,Z1216,(R Z1798 u67 67),Z2824⟩,⟨⟨(R u7 Z691 7),Z4104,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,(R u71 Z1994 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z913,Z1490,(R u112 Z2369 112),Z3501⟩,⟨(R Z1053 u69 69),Z1581,Z2693,Z3743⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
