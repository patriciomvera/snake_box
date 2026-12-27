import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2475975 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 127007486189767) (lf 13355938164705535475754)) (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (lf 11879702701) (lf 7449731143) (lf 9372026984762365821102)) (node (node (lf 101165808402568) (lf 17046757502) (lf 101165808402568) (lf 101165808402568)) (lf 1515701) (lf 8120885321) (lf 141304358887647)) (node (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (lf 17114325151) (lf 1144036915530088654) (lf 3227943))) (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430763) (lf 128106595131529) (lf 7584194605)) (node (node (lf 1712273) (lf 13422862408) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 1946378261) (lf 14630920282) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 14832853147) (lf 3187075)) (node (node (lf 774711505958748292) (lf 131954818023496) (lf 774711505958748292) (lf 774711505958748292)) (lf 17248526497) (lf 811075) (lf 3391797))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 129206509461699) (lf 1957999)) (node (node (lf 46732801187861) (lf 17046683653) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 102157552558725185994768402) (lf 140754200363192)) (node (node (lf 14832345237) (lf 109962437656616) (lf 14832345237) (lf 14832345237)) (lf 11658900734477227884572) (lf 68725718556701) (lf 3195149)) (node (node (lf 127004935774371) (lf 136353804124246) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 13208364209366475784230) (lf 3178813))) (node (node (node (lf 1417361) (lf 3506553) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 14027432133) (lf 69826438291503)) (node (node (lf 12282224791) (lf 14227767303) (lf 12282224791) (lf 12282224791)) (lf 31339772813353) (lf 120960574849172) (lf 208915598639164)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (lf 34638576148511) (lf 6376087583) (lf 3277079)) (node (node (lf 10920724719606218145828) (lf 138554169589866) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 918844288368394372) (lf 136905372803241) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (lf 32438613270563) (lf 127008023109831) (lf 1071986469458493610)) (node (node (lf 1433759) (lf 1187845) (lf 1433759) (lf 1433759)) (lf 11879686313) (lf 14966989007) (lf 62129856946257)) (node (node (lf 50031738724379) (lf 12080783412) (lf 50031738724379) (lf 50031738724379)) (lf 16711622837) (lf 991305) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 12819341497) (lf 1144036915261587614) (lf 3424553))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (lf 3020251173) (lf 1044945627757707400) (lf 8389500973)) (node (node (lf 5570207763) (lf 14362386518) (lf 5570207763) (lf 5570207763)) (lf 33538661834789) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 4093911069) (lf 15704662122) (lf 4093911069) (lf 4093911069)) (lf 11584825526706189451290) (lf 6241869909) (lf 3260675)) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 1153025970829459616) (lf 7181459523) (lf 3359031))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709976289488486564) (lf 1679437) (lf 62129856929839)) (node (node (lf 117110136283283) (lf 1105937) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835947542) (lf 51132995624981) (lf 2072763)) (node (node (lf 4228112411) (lf 126455112319016) (lf 4228112411) (lf 4228112411)) (lf 16980091067) (lf 121510733455517) (lf 3326221)) (node (node (lf 100617059360931) (lf 128657491050586) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 130857454854342) (lf 3277119))) (node (node (node (lf 1679517) (lf 3375485) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 15906480325) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 14630469639) (lf 118209782145171) (lf 118209782145171)) (lf 1405189058262908968) (lf 12617996332616565440534) (lf 16980484317)) (node (node (lf 2214846493) (lf 138550545711156) (lf 2214846493) (lf 2214846493)) (lf 69823216672815) (lf 52232909938767) (lf 3277083)) (node (node (lf 10920724719606218129416) (lf 139654083887216) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1630279) (lf 1117024664621465768) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (lf 10994520702001000833058) (lf 1646665) (lf 62129722712141)) (node (node (lf 1187857) (lf 11275378728) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 10404368998033204142098) (lf 12483436602) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 51133398278171) (lf 17249067257)) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (lf 12819308721) (lf 778321) (lf 3195179))) (node (node (node (lf 1351813) (lf 3441003) (lf 1351813) (lf 1351813)) (lf 4094042157) (lf 58829040083011) (lf 132507057873069)) (node (node (lf 5570256915) (lf 15704342533) (lf 5570256915) (lf 5570256915)) (lf 11363464596172608782356) (lf 6107603027) (lf 203416228479026)) (node (node (lf 6241624093) (lf 16644186232) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 51133398294605) (lf 3449251)) (node (node (lf 56628540153895) (lf 131955623329876) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 195719646969892) (lf 3522871))) (node (node (node (lf 368657) (lf 3473779) (lf 368657) (lf 368657)) (lf 4228259887) (lf 7315497035) (lf 69826572574799)) (node (node (lf 117110136348821) (lf 12080021511) (lf 117110136348821) (lf 117110136348821)) (lf 101717107859607) (lf 5704818709) (lf 1925339)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 16980091061) (lf 139103053717661) (lf 3260687)) (node (node (lf 6715398561535624495238) (lf 139652607492186) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5167980613) (lf 130857387475110) (lf 3424579))) (node (node (node (lf 385041) (lf 3473789) (lf 385041) (lf 385041)) (lf 16040583343) (lf 5436465227) (lf 140203907735759)) (node (node (lf 10134659209) (lf 15704580202) (lf 10134659209) (lf 10134659209)) (lf 136901614297269) (lf 14430027926) (lf 2089087)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 12819325111) (lf 69825364451359) (lf 3211553)) (node (lf 128105521160359) (lf 56630687883331) (lf 1925227) (lf 3227987)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 5436416069) (lf 68726792478797)) (node (node (lf 663569) (lf 12214902838) (lf 663569) (lf 663569)) (lf 3557187603) (lf 1712209) (lf 141303419347177)) (node (node (lf 837756402579759250) (lf 14228267092) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 12765570287955625000986) (lf 17249050865)) (node (node (lf 95119098552483) (lf 117661166649416) (lf 95119098552483) (lf 95119098552483)) (lf 12685090993) (lf 761889) (lf 3211569))) (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (lf 7315365933) (lf 12175256455500821782594) (lf 1135039063399415980)) (node (node (lf 84672462880915) (lf 16643981317) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524820) (lf 5839151171) (lf 17181909224)) (node (node (lf 12684861595) (lf 17046839422) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 68725718605853) (lf 3178761)) (node (node (lf 88859811084653856798556166) (lf 119861129461846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033746499) (lf 1612349146651181126) (lf 3440955))) (node (node (node (lf 630813) (lf 3408249) (lf 630813) (lf 630813)) (lf 7449468971) (lf 7315628109) (lf 61030076833839)) (node (node (lf 10256777031044682629126) (lf 12482723847) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 101167352037526) (lf 120960574849172) (lf 2072701)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 1826911) (lf 3227925)) (node (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 112713432342723) (lf 136904835915977) (lf 3342661))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (lf 62125695672361) (lf 5302214727) (lf 140203773452495)) (node (node (lf 12416458901) (lf 16644104312) (lf 12416458901) (lf 12416458901)) (lf 12416639145) (lf 5839167561) (lf 210015244501054)) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (lf 12819292335) (lf 140202699612375) (lf 3424547)) (node (lf 128104447385737) (lf 113812943986883) (lf 59930564976683) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 127008023060679) (lf 13355938164705535279146)) (node (node (lf 1302663) (lf 1105925) (lf 1302663) (lf 1302663)) (lf 11879702697) (lf 7449862223) (lf 9372026984762097385646)) (node (node (lf 101165808386184) (lf 11274616849) (lf 101165808386184) (lf 101165808386184)) (lf 16711622837) (lf 696393) (lf 141304358756543)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 1004422578034032798) (lf 3309863))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 1044949476249747652) (lf 68727060930637)) (node (node (lf 1543675923) (lf 14227767301) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 114912858317001) (lf 8892402629997261095088)) (node (node (lf 4093878299) (lf 15435874321) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 14967070875) (lf 3195139)) (node (node (lf 810740302977712260) (lf 136352864600136) (lf 810740302977712260) (lf 810740302977712260)) (lf 17248428193) (lf 811043) (lf 3424565))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 129207314768067) (lf 62129856929895)) (node (node (lf 10182981046450943836164) (lf 17046741118) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638441930791) (lf 1744981) (lf 2089213)) (node (node (lf 14832607389) (lf 116559507521576) (lf 14832607389) (lf 14832607389)) (lf 12685107381) (lf 105181121517887267174711324) (lf 3244301)) (node (node (lf 100617059377319) (lf 138552827412566) (lf 100617059377319) (lf 100617059377319)) (lf 97322144410151951708749891) (lf 131407277777095) (lf 3277117))) (node (node (node (lf 1679505) (lf 3539321) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 14429708439) (lf 14228185172) (lf 14429708439) (lf 14429708439)) (lf 66524279136309) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 128654940913716) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 8523604055) (lf 3162395)) (node (node (lf 10920688686960707141640) (lf 139653681234026) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 954873085387358340) (lf 132506789159081) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3539291) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 1695903) (lf 1089553) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 16040730831) (lf 1657386792662171728)) (node (node (lf 50031738740763) (lf 12214255633) (lf 50031738740763) (lf 50031738740763)) (lf 1515689) (lf 1549304248285167688) (lf 141304359002361)) (node (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 12819341489) (lf 778333) (lf 3457321))) (node (node (node (lf 565253) (lf 3539303) (lf 565253) (lf 565253)) (lf 4094009387) (lf 1044949476249747592) (lf 110016824881924623630434348)) (node (node (lf 1812127763) (lf 14630469637) (lf 1812127763) (lf 1812127763)) (lf 33538930286629) (lf 941365585509941392) (lf 811091)) (node (node (lf 6241394717) (lf 16107044881) (lf 6241394717) (lf 6241394717)) (lf 11584834533905444192282) (lf 6241869901) (lf 3326211)) (node (node (lf 30239321546787) (lf 119860995244116) (lf 30239321546787) (lf 30239321546787)) (lf 1153025970829394080) (lf 7315677221) (lf 3408183))) (node (node (node (lf 13490266249) (lf 3359091) (lf 13490266249) (lf 13490266249)) (lf 1433647) (lf 5436448843) (lf 69826572574823)) (node (node (lf 12147990677) (lf 1187975) (lf 12147990677) (lf 12147990677)) (lf 11437233557518980268054) (lf 46734814781461) (lf 2089195)) (node (node (lf 4228112407) (lf 128654135607336) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 139103053766861) (lf 3162383)) (node (node (lf 127005338427555) (lf 131956025983066) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 130857454854310) (lf 3309887))) (node (node (node (lf 1679533) (lf 3391869) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 15906611405) (lf 140203907735783)) (node (node (lf 118209782210711) (lf 15435874311) (lf 118209782210711) (lf 118209782210711)) (lf 12416639157) (lf 122609976533143) (lf 16980353213)) (node (node (lf 1297054836638056464) (lf 139650057355316) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 69823216672799) (lf 69825364451415) (lf 3375389)) (node (node (lf 101716168335525) (lf 138555109113976) (lf 101716168335525) (lf 101716168335525)) (lf 43435608825923) (lf 1080992019110232232) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (lf 10994736874783114616866) (lf 44535120453701) (lf 8389501035)) (node (node (lf 139273) (lf 12080021509) (lf 139273) (lf 139273)) (lf 3691421747) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 120407194820755) (lf 13422362641) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 52232909905947) (lf 17249067249)) (node (node (lf 3020234789) (lf 138550948364346) (lf 3020234789) (lf 3020234789)) (lf 17248542905) (lf 778273) (lf 3244331))) (node (node (node (lf 1613957) (lf 3457387) (lf 1613957) (lf 1613957)) (lf 7315267629) (lf 58829979623499) (lf 139104396091597)) (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 11363446580124630417428) (lf 5704933443) (lf 2039929)) (node (node (lf 85837127663781805736280084) (lf 16912449553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 68725718605909) (lf 3482023)) (node (node (lf 56628540137507) (lf 136353669906516) (lf 56628540137507) (lf 56628540137507)) (lf 4765294659) (lf 1603340847549022244) (lf 3178809))) (node (node (node (lf 630801) (lf 3506547) (lf 630801) (lf 630801)) (lf 7449485359) (lf 5436448837) (lf 69826572574767)) (node (node (lf 7822230220957683957892) (lf 12080701492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 12544200348022960848916) (lf 1925307)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 16980091053) (lf 995415378645057692) (lf 3293455)) (node (node (lf 8486285992611741450374) (lf 128658296356966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5704851525) (lf 136905372803303) (lf 3178821))) (node (node (node (lf 647185) (lf 3506557) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 5436465223) (lf 140203907735727)) (node (node (lf 12416376981) (lf 16107044871) (lf 12416376981) (lf 12416376981)) (lf 12416639145) (lf 122060220711062) (lf 69826438225983)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (lf 12819325103) (lf 69825364418639) (lf 3277089)) (node (lf 128104447402121) (lf 56630687948871) (lf 61030211084363) (lf 3277139)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 128106595147973) (lf 68726792478765)) (node (node (lf 1187977) (lf 12482723845) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 7583965263) (lf 132507057856689)) (node (node (lf 981871590655615122) (lf 14362001425) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115755) (lf 12765570287955624935450) (lf 17249018097)) (node (node (lf 99517145063587) (lf 119860189937736) (lf 99517145063587) (lf 99517145063587)) (lf 17248526521) (lf 1585318752055590944) (lf 3244337))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 11879686315) (lf 12175328513094859710530) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (lf 101167217803412) (lf 5839151123) (lf 140754200363192)) (node (node (lf 10805813397) (lf 98967321215016) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 8389369941) (lf 3211529)) (node (node (lf 88859811120685952352403462) (lf 126458199326806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5570617411) (lf 1612349146651181094) (lf 3473723))) (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (lf 4228243495) (lf 14027432139) (lf 69826438324303)) (node (node (lf 10671546515) (lf 12483354682) (lf 10671546515) (lf 10671546515)) (lf 855785096552431766) (lf 14765695124) (lf 68726792364093)) (node (node (lf 12819095707) (lf 116560312827956) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 6376087639) (lf 3277077)) (node (node (lf 26940786663461) (lf 139653412798566) (lf 26940786663461) (lf 26940786663461)) (lf 117111478853827) (lf 136904835915945) (lf 3162439))) (node (node (node (lf 9961593105864873607174) (lf 3408255) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 6375989323) (lf 140203773452463)) (node (node (lf 87970997764232) (lf 16912449543) (lf 87970997764232) (lf 87970997764232)) (lf 136901614297257) (lf 8120885333) (lf 1720444884026638398)) (node (node (lf 3422871587) (lf 131953610063926) (lf 3422871587) (lf 3422871587)) (lf 12819292319) (lf 122610245099679) (lf 3457315)) (node (lf 128104984289417) (lf 118210990497987) (lf 61030076801099) (lf 3424599))))) (node (node (node (node (node (lf 286727) (lf 3391835) (lf 286727) (lf 286727)) (lf 8560118009301034123400) (lf 118211393151171) (lf 13355929156955920744490)) (node (node (lf 1433735) (lf 1089543) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 14027448523) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 11275477032) (lf 1269787) (lf 1269787)) (lf 12416622761) (lf 991317) (lf 17114718431)) (node (node (lf 11476983971) (lf 116560715481146) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 1144036915530088606) (lf 3375401))) (node (node (node (lf 73733) (lf 3408231) (lf 73733) (lf 73733)) (lf 1417261) (lf 936859236700815496) (lf 68727060930605)) (node (node (lf 1812111379) (lf 14228168788) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 132505178595533) (lf 9445818464107209818288)) (node (node (lf 6241361947) (lf 15436226662) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051482) (lf 999920078253801626) (lf 3219847)) (node (node (lf 810742502000967812) (lf 138551887888456) (lf 810742502000967812) (lf 810742502000967812)) (lf 855787295642878112) (lf 7181492323) (lf 3473717))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 1053955576194228418) (lf 69826572574827)) (node (node (lf 12147925139) (lf 139271) (lf 12147925139) (lf 12147925139)) (lf 34638441930775) (lf 5704933397) (lf 2072811)) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 121510733455565) (lf 3260685)) (node (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 131407277777063) (lf 3309885))) (node (node (node (lf 1679493) (lf 3187075) (lf 1679493) (lf 1679493)) (lf 16040468655) (lf 15906513101) (lf 110621361578709332567638062)) (node (node (lf 14429905047) (lf 14362001415) (lf 14429905047) (lf 14429905047)) (lf 66524279136297) (lf 6376054855) (lf 1711436585126035516)) (node (node (lf 8191210140627843104918) (lf 131953475846196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 8523604047) (lf 3195163)) (node (node (lf 10920724715757726105608) (lf 136355548954736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 954875284410613892) (lf 136904835670185) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 8486430125394151096454) (lf 7584194667)) (node (node (lf 1695919) (lf 1187973) (lf 1695919) (lf 1695919)) (lf 16174686381) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 50031738707987) (lf 12215001142) (lf 50031738707987) (lf 50031738707987)) (lf 16711622825) (lf 1794139) (lf 17249067261)) (node (node (lf 2751766563) (lf 128655343566906) (lf 2751766563) (lf 2751766563)) (lf 12819341473) (lf 6376104017) (lf 3522857))) (node (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (lf 7315234859) (lf 1044949476249731208) (lf 139104396091627)) (node (node (lf 5570224147) (lf 15435874309) (lf 5570224147) (lf 5570224147)) (lf 33538661720085) (lf 1080978823360118928) (lf 811059)) (node (node (lf 4093878293) (lf 16107315312) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 8389369947) (lf 3350935)) (node (node (lf 56627600613411) (lf 126458065109076) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970560958624) (lf 195720318304324) (lf 3424567))) (node (node (node (lf 7379454313395251101828) (lf 3391859) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 5167996997) (lf 62129856897103)) (node (node (lf 14295474325) (lf 11274616839) (lf 14295474325) (lf 14295474325)) (lf 11437260579116744491030) (lf 6241820741) (lf 2089179)) (node (node (lf 6375596055) (lf 131952670539816) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 139103053766813) (lf 3211535)) (node (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (lf 4899512387) (lf 127558852591782) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3416479) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 8707854109071898132676) (lf 132507192058063)) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974313) (lf 14899929286) (lf 141304224522429)) (node (node (lf 1319071) (lf 102266795671606) (lf 1319071) (lf 1319071)) (lf 11732412989545260630046) (lf 52232909938719) (lf 3440925)) (node (node (lf 128104447402149) (lf 139654620758136) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 1117020816129196200) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 10994736881380318609451) (lf 4899528773) (lf 7315742797)) (node (node (lf 270353) (lf 12080685108) (lf 270353) (lf 270353)) (lf 3959857203) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 120409073901723) (lf 13422960712) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399019) (lf 50033349713947) (lf 141304224751857)) (node (node (lf 3557105701) (lf 139650460008506) (lf 3557105701) (lf 3557105701)) (lf 17248542897) (lf 6376005665) (lf 3309867))) (node (node (node (lf 1105927) (lf 3506539) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 58829979639883) (lf 139104396091565)) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 5704933395) (lf 25233924152)) (node (node (lf 10805813403) (lf 16912621692) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 51133398294557) (lf 3547567)) (node (node (lf 56628540203047) (lf 138552693194836) (lf 56628540203047) (lf 56628540203047)) (lf 5033730115) (lf 195720318058532) (lf 3359035))) (node (node (node (lf 237573) (lf 3252619) (lf 237573) (lf 237573)) (lf 3154468903) (lf 6241755205) (lf 69826438324327)) (node (node (lf 1237015) (lf 12214255623) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 121510330671253) (lf 1794235)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (lf 16980091037) (lf 1135028616763637916) (lf 3326223)) (node (node (lf 8486322021408760414342) (lf 131956831289446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5704884293) (lf 132506789404873) (lf 3195205))) (node (node (node (lf 253959) (lf 3539325) (lf 253959) (lf 253959)) (lf 1450033) (lf 6376005711) (lf 131407411994831)) (node (node (lf 10805764233) (lf 16107233392) (lf 10805764233) (lf 10805764233)) (lf 1515703) (lf 122060220711062) (lf 210015244632158)) (node (node (lf 2885984291) (lf 119858981978166) (lf 2885984291) (lf 2885984291)) (lf 12819325087) (lf 69825364418591) (lf 3359011)) (node (lf 128104984289445) (lf 98530627489893313900199942) (lf 61030211084331) (lf 3342675)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 128106595147913) (lf 8389533805)) (node (node (lf 1319057) (lf 12483338298) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 7583965261) (lf 141303419314353)) (node (node (lf 1286173) (lf 14362484822) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 12765570287405265141786) (lf 1157564759124410608)) (node (node (lf 99517413499043) (lf 126457259802696) (lf 99517413499043) (lf 99517413499043)) (lf 12685025441) (lf 843875) (lf 3309873))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (lf 11611234469) (lf 113813212455107) (lf 1135037413930401964)) (node (node (lf 46731190509587) (lf 16912449541) (lf 46731190509587) (lf 46731190509587)) (lf 103366241058964) (lf 6107586627) (lf 17181909176)) (node (node (lf 12684894365) (lf 100066832859176) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 8389369933) (lf 3227913)) (node (node (lf 96218610196643) (lf 128657222615126) (lf 96218610196643) (lf 96218610196643)) (lf 6644359235) (lf 1612345298024710182) (lf 3506491))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 13758980293) (lf 69826438324271)) (node (node (lf 12282159251) (lf 13422362631) (lf 12282159251) (lf 12282159251)) (lf 104465886920854) (lf 14295793812) (lf 208915598770268)) (node (node (lf 14966579355) (lf 117659824472116) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 6376087631) (lf 3211543)) (node (node (lf 31338833174565) (lf 131957099724906) (lf 31338833174565) (lf 31338833174565)) (lf 117111747289283) (lf 128108608430249) (lf 3211591))) (node (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 7449731147) (lf 9372026984762366017742)) (node (node (lf 101165808402580) (lf 16912539772) (lf 101165808402580) (lf 101165808402580)) (lf 16711622839) (lf 712777) (lf 1720444884026638398)) (node (node (lf 6644129827) (lf 136351656640566) (lf 6644129827) (lf 6644129827)) (lf 17114325175) (lf 140202699579599) (lf 3522851)) (node (lf 6789194545579406164104) (lf 127007083520195) (lf 61030076801067) (lf 3473751))))) (node (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 127008023044291) (lf 13355938164155175485482)) (node (node (lf 1695879) (lf 139269) (lf 1695879) (lf 1695879)) (lf 16174686383) (lf 14027448519) (lf 1974385)) (node (node (lf 50029859676187) (lf 12080021521) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280873) (lf 8120868937) (lf 17114587327)) (node (node (lf 93469629776035) (lf 117660227125306) (lf 93469629776035) (lf 93469629776035)) (lf 9371806279240076607646) (lf 1144036915530023070) (lf 3408169))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (lf 3288703019) (lf 8560226109437932765320) (lf 8389501005)) (node (node (lf 3422724115) (lf 14362001413) (lf 3422724115) (lf 3422724115)) (lf 31339638579237) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 2214830101) (lf 15704342545) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 1810525) (lf 3227907)) (node (node (lf 810742502202318980) (lf 139651399532616) (lf 810742502202318980) (lf 810742502202318980)) (lf 1153025970829459632) (lf 6913024035) (lf 3522869))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 1053962173398221003) (lf 62129856929871)) (node (node (lf 14295408787) (lf 1187847) (lf 14295408787) (lf 14295408787)) (lf 11437260579666835947558) (lf 51132995625029) (lf 2072795)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 12685107357) (lf 139103053766869) (lf 3293453)) (node (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 13624713411) (lf 128108608413863) (lf 3211583))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 14832738501) (lf 132507192090855)) (node (node (lf 100615985488019) (lf 14362402902) (lf 100615985488019) (lf 100615985488019)) (lf 66524279119913) (lf 52232641470535) (lf 17249050845)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 8523603999) (lf 3244315)) (node (node (lf 10920724719606218145800) (lf 138554572243056) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 954875284611965060) (lf 1117024664621465800) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 58827831861283) (lf 8486466157489704943750) (lf 68727060930667)) (node (node (lf 927837191354318982) (lf 11274616837) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686377) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 10404224882845128286226) (lf 12482723857) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 2039993) (lf 52233044189211) (lf 141304358969585)) (node (node (lf 3557072931) (lf 131953878499386) (lf 3557072931) (lf 3557072931)) (lf 17248542909) (lf 6376103969) (lf 3162411))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (lf 3288703013) (lf 1663051) (lf 132507057873101)) (node (node (lf 3422773267) (lf 15436128358) (lf 3422773267) (lf 3422773267)) (lf 11363464596172608782372) (lf 5839167571) (lf 679987)) (node (node (lf 6241361941) (lf 16643981329) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 6241869853) (lf 3416479)) (node (node (lf 56628003282983) (lf 128657088397396) (lf 56628003282983) (lf 56628003282983)) (lf 1153024871049330848) (lf 195720318304292) (lf 3473719))) (node (node (node (lf 237585) (lf 3424627) (lf 237585) (lf 237585)) (lf 3288719399) (lf 6241755211) (lf 62129856897071)) (node (node (lf 14295670933) (lf 11275395112) (lf 14295670933) (lf 14295670933)) (lf 105015777091735) (lf 6241820693) (lf 2089147)) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (lf 12685058205) (lf 139103053717709) (lf 3244303)) (node (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (lf 5704818755) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 253969) (lf 3441021) (lf 253969) (lf 253969)) (lf 16040452263) (lf 1695823) (lf 132507192058031)) (node (node (lf 10805764245) (lf 15704342535) (lf 10805764245) (lf 10805764245)) (lf 12416639157) (lf 14899929238) (lf 1153060608667254972)) (node (node (lf 1319069) (lf 109963377180726) (lf 1319069) (lf 1319069)) (lf 11732696719070564040734) (lf 69825364451407) (lf 3490077)) (node (node (lf 128104984289447) (lf 139654889193596) (lf 128104984289447) (lf 128104984289447)) (lf 56630687899719) (lf 1117024664621220008) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 96218878664867) (lf 5436416071) (lf 7315742765)) (node (node (lf 401425) (lf 12214255621) (lf 401425) (lf 401425)) (lf 3557187619) (lf 8781650092566125297862) (lf 141303419363561)) (node (node (lf 120409073868947) (lf 14227767313) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 12765570287955625001034) (lf 17249050873)) (node (node (lf 3557138469) (lf 116561655005256) (lf 3557138469) (lf 3557138469)) (lf 17248542881) (lf 761937) (lf 3178801))) (node (node (node (lf 73735) (lf 3342701) (lf 73735) (lf 73735)) (lf 7315234853) (lf 58829979607107) (lf 1135039063399416012)) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (lf 103366442524836) (lf 6107619411) (lf 141303956185273)) (node (node (lf 10537361557) (lf 17046683665) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 68725718605901) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 139652204838996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5570601027) (lf 1892455) (lf 3391803))) (node (node (node (lf 368669) (lf 3375481) (lf 368669) (lf 368669)) (lf 4228243499) (lf 7315497029) (lf 61030076833871)) (node (node (lf 10256632915856606773254) (lf 12214919222) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 104465954168982) (lf 14765695172) (lf 1144052859522465978)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 1135028616360984732) (lf 3195157)) (node (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926090784102505085681668) (lf 132506789404841) (lf 3227973))) (node (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 7449747535) (lf 131407411994799)) (node (node (lf 10805747849) (lf 16643981319) (lf 10805747849) (lf 10805747849)) (lf 16711622839) (lf 712789) (lf 210015244632126)) (node (node (lf 3422855203) (lf 126456051843126) (lf 3422855203) (lf 3422855203)) (lf 17114325179) (lf 122610245099727) (lf 3391779)) (node (lf 128105521160357) (lf 98531217785703672605851654) (lf 59930565173291) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 128107132035269) (lf 7584194637)) (node (node (lf 1450129) (lf 13422362629) (lf 1450129) (lf 1450129)) (lf 3691405331) (lf 7583965257) (lf 9445818464107210014928)) (node (node (lf 2214830107) (lf 14630469649) (lf 2214830107) (lf 2214830107)) (lf 34638576050203) (lf 14967087323) (lf 3162371)) (node (node (lf 99517413531813) (lf 128656283091016) (lf 99517413531813) (lf 99517413531813)) (lf 17248526513) (lf 876643) (lf 3375413))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 129206375243971) (lf 1135039063399170220)) (node (node (lf 46732801122323) (lf 16912523388) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 6107586579) (lf 16712007864)) (node (node (lf 14832378013) (lf 102265856147496) (lf 14832378013) (lf 14832378013)) (lf 11658617006051033448476) (lf 8389369885) (lf 3178765)) (node (node (lf 100616656707747) (lf 131955757547606) (lf 100616656707747) (lf 100616656707747)) (lf 5570650179) (lf 1612349146650951718) (lf 3522875))) (node (node (node (lf 1286289) (lf 3473785) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 15906480331) (lf 69826438291535)) (node (node (lf 14429642899) (lf 13422878792) (lf 14429642899) (lf 14429642899)) (lf 1515577) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (lf 34638576148527) (lf 8523604059) (lf 3227927)) (node (node (lf 31339370061863) (lf 136355146301546) (lf 31339370061863) (lf 31339370061863)) (lf 117111747322053) (lf 136905372803273) (lf 3227975))) (node (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (lf 11216124826914660876304) (lf 6375989319) (lf 9372026984762366017710)) (node (node (lf 101165137297544) (lf 17046683655) (lf 101165137297544) (lf 101165137297544)) (lf 12416622761) (lf 991319) (lf 17249067231)) (node (node (lf 87650737709102135901454371) (lf 138550679928886) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325167) (lf 140202699579551) (lf 3211559)) (node (lf 8560118009301034123428) (lf 118211393167559) (lf 13355938164705535475786) (lf 3178841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c64d984f71381 0x27c428284ff1351 0x13fc284899893e3 0x27d606784dc93e7) (w 0x13c24fbc19b0575 0xbe408049f981ca 0x27f6398886e93f7 0x1d3403d49ff8dba)) (q (w 0x1c8c433874c9403 0x6d4501c00d00f6 0x100c2764a058366 0x28261b186f6940f) (w 0x282e3f188650fd9 0x215c506c8790f51 0x1cfa508c2c7141f 0x284e02e871f10ca))) (q (q (w 0x1c7c0064a15801a 0x285e32185ba8e3f 0x17450cc7250e81 0x1b250ec74d1437) (w 0x65c5094a1f8a96 0x13b44f84a13801a 0x288e0d882c69443 0x20a240fc733103d)) (q (w 0x1ebe3d78a259092 0x206c513c86d10b1 0x28ae2cf86069453 0x20b2516c271011d) (w 0x184c2ff482d90f2 0x18343004a2f8b3e 0x124c5164a318b3e 0x1f8c43287d2945b)))) (q (q (q (w 0x28d612682109467 0x1c9439185a10019 0x28de2ce85ae8e4b 0x1e7c51cc8791045) (w 0xb840d882b30b7a 0xcd41574a3b8526 0x289c3d04a3d852a 0x1f7e42a87de944f)) (q (w 0x1aea51fc4030b99 0x21f2520c3030e36 0x1aac2d84a4390ba 0x291e40d85b0948b) (w 0x1af2524c40309e1 0x9c1594a4b85ee 0x293e14a8a4d8052 0xc8c3dac7370f69))) (q (q (w 0x1e0642a878094a3 0x16c2529c84910bd 0x1cbc40d8a558b3a 0xfb42dc4a5790b2) (w 0x296e29686e094b3 0x297642d885d1089 0x21da52fca3910ad 0x298e42b8a6190f2)) (q (w 0x207c3d24a658dee 0x29a618386be94cf 0x291a535c7170d79 0x1e841594a478e5e) (w 0x1b2536c85910da 0x1cd43d34a6f86a6 0x29c632085ca8f4f 0x13d2539c28f075d))))) (q (q (q (q (w 0x294c3c54a758af6 0x29de17582d694a7 0x79253cc55f0df1 0x1ea63d487370f0a) (w 0x1d7253dc86d10d5 0x1aea53ec76510ce 0x2a062ed8a7f861a 0x1ac43cf88791095)) (q (w 0x2a16399878a9507 0x16ea543c2f105ad 0x1a32544c85f144a 0x2a2e43b87371082) (w 0x1bd2546c28f0759 0x10f41e44a8f8ca2 0x2a4630e8a36887b 0x1d343b2c8670ec9))) (q (q (w 0x1bda549c07b0222 0x29a254ac6f90906 0x216c35a4a978bca 0x1ad254dc7311533) (w 0x21dc39b8a9d90ae 0x1d8e4328762953f 0x216a550ca9f0df1 0xf7c26b4aa38e62)) (q (w 0x2a9e2ef86b8954b 0x299635a864b14c9 0x1b2554c30d0d7d 0x21b440d4aab8c6a) (w 0x2abe54f86f4955b 0x1ad2558c86d0f41 0xc0c35e4a6d94da 0x1f063e083409567)))) (q (q (q (w 0x1bf255ac4770de9 0x1ae255bc56f0cb6 0x9b40474ab98ba6 0x1bd453088109577) (w 0x2afe20185c8957b 0x172a560c5630df1 0xdc416b4ac3838e 0x167432585ba958b)) (q (w 0x2b262ce85bc958f 0x192c565c59d0b71 0x2b3e4fe87a2959b 0x2aaa568c37d14ed) (w 0x18cc3544aab8c66 0xac0148a5495a7 0x1cdc40c85b095ab 0x2b3c3704ad790ee))) (q (q (w 0x2b6e530881895b3 0x1bd23c4c85d0f11 0x1cd43c64add8cbe 0x1cdc4118ac88e6b) (w 0x187436e478d953a 0x2b7e1e2840c953b 0x22b2570c2931125 0x156c28c4ae395aa)) (q (w 0xcd41924ae5896e 0x1ec396875495cf 0xbfc14783a48e5b 0x2ba61a182b68eab) (w 0x2ad2539c2ff14e5 0x187436f4ab588ea 0x2bb61f785b895d7 0x20ec3e44aef8b4a)))))) (q (q (q (q (q (w 0x1f2603d836d0ea2 0x1afa578ca391031 0x21743fd4af38612 0x2bd618786bc8ff7) (w 0x1afa57bca6110d1 0x2bdc36e4af985be 0x1cdc43b86fc95f7 0x1ad257ec8190c96)) (q (w 0x2c063978aff90b2 0x22c2581c1a90b95 0xd8c5604b058c26 0x2c260d485d0960f) (w 0x17223d0cb010f41 0xffc2794b018cda 0x2c360df82d89617 0x80a587c181056d))) (q (q (w 0xa3c1d34b11837a 0x1ccc42f86b49627 0x10042e447338f16 0x2c561a882b88f17) (w 0x2c5e33884a70d4d 0x27322a6c54d143d 0x1b1c4f68a1f8abe 0x119c1f24b198d86)) (q (w 0x173433781d09637 0x2c7600f84070b92 0x19bc33680eb011d 0x101c58e85c909ea) (w 0x2c062048b00963b 0xb5258fc4031345 0x72c2e54b2185e6 0xd545374b238cde)))) (q (q (q (w 0x1cdc43b8a0894df 0xaea592c6e110d2 0xf92593c18105a2 0x1f8a594c3c708ba) (w 0x10cc50a47e390ca 0x145c084810d086e 0x2cae105820f0a32 0x198c3a9880f1079)) (q (w 0x27fc40e4b2d80f6 0xf4c598c5ad165f 0x24341be83ac9667 0x2cde30986dc966b) (w 0x16b238fc7210e3d 0xddc1d5472187a6 0x27fe4ff885a9673 0x172239fc73f00b9))) (q (q (w 0xb8c59a4b3b8bba 0x10e259ac09f013a 0x2cf6303860108a2 0x1c8a50eca1d00f5) (w 0x18342d6472390ce 0x1bda5a0c59f167f 0x184c36f4b4390fa 0x18541ea85ac968b)) (q (w 0x283c1644b478b3e 0x2d2e0d885bc9693 0x14725a6c53b0db9 0xf442d64b4f886e) (w 0x2d4e32a85ba96a3 0xd8c1d583491221 0x127c34a4b5586ba 0x2d6624f868a96af))))) (q (q (q (q (w 0x1a324fec9fd1039 0x27f45a241db83b6 0x2d762b186f496b7 0x2d7e398881d0b5d) (w 0x19145ae4b6190de 0x2d9632a85b896c7 0x20642d74b6787de 0x2dae43b873716d3)) (q (w 0x16ba5b6c59f0b5d 0x206e42c872f1036 0x2dbe3228b6b0de9 0x17425b8c1cd0b99) (w 0x2d9c4924b73839a 0xbdc4864b678ba6 0x2dde34286a496eb 0x2dbe2cf860d16dd))) (q (q (w 0xaca5bcc6450de9 0xfa42124b7b832a 0x1cdc42586b096fb 0x16740d985ba9097) (w 0x2e06072810096ff 0x2e0e04e809b05be 0x2e1607282f50201 0x21f45c3c85d104d)) (q (w 0x1eb642e87ac9713 0x6c42dd4b8b90fa 0x1794482859d171b 0x100c2ec842a971f) (w 0x16b25c8c0a10136 0x21f437a4b938c16 0x1bd2398c8270e62 0x142448a4b958c96)))) (q (q (q (w 0x2e660ca8a36972f 0x15525cdc3cb09b9 0x17c03185790d86 0x2e7e05d8b9a973b) (w 0x2e8632185a50b71 0x4025d1c4030bd1 0x26c5d2c0e505fa 0x29ec4094ba7813a)) (q (w 0x2eae28f85869753 0x2a6e3708a9b10dd 0x1bd25d6c9ff0d69 0x2ec636e8baf95ee) (w 0x40a5d9caf70dc1 0xb8c4848bb5819e 0x2ede04e809b05be 0x2ee61ae832f0749))) (q (q (w 0x21dc5ddc8791081 0x1bd45dec68b10ef 0x20403e8baa977f 0x21a25cecb9d1757) (w 0x16745a54bc19472 0x1ad430e89fe9697 0x1cbc43586dc93ff 0x24a433486a48e5f)) (q (w 0x1cdc43486dc8cd3 0x13fc49847379046 0x2f1627f891c9787 0xcd43704b9d973a) (w 0x33c1808102978f 0x2bd25e4c09d0136 0x2e744988bcb8e22 0x2b641574b9d9756))))))) (q (q (q (q (q (q (w 0x26c1848bb495b3 0x18742d64bab813a 0x2f362828918976b 0x13725e7c4251229) (w 0x183c36e4bd18176 0x205640b881497a7 0xa6c37c8b8b0591 0x20a42dc4bd586c6)) (q (w 0x1d3c03d48299092 0x2f5e3068b6c8e9f 0x211a5ecc3ef1595 0x21fc3498bdb9092) (w 0x19145de8b7897bb 0x2f861ae82d497bf 0x2e0e5db8b831219 0x24a25f1c6d31221))) (q (q (w 0x182c30986a30cce 0x24725f2c0a1013e 0x18c2aa4be79706 0x2e2437c4be980be) (w 0x1b9c5f44beb959a 0x1bd4521884e8dcf 0x16743258a438d62 0x27c04e8b5497db)) (q (w 0x2d545ba83ac96ab 0x2d5604f809d06ba 0x1fc0408ab916ed 0x24725bac0a1013e) (w 0xfa459584ed096e 0x20144178acd0c02 0x21ec42e886d104e 0x2444448b7910fa)))) (q (q (q (w 0x1914306859f118e 0x245424f8bbe8123 0x191404889250bb2 0x24a45ba892d0c1a) (w 0x1b1437486b91222 0x149c378855f0d92 0x1b9c5f48921173a 0x1ba636189388123)) (q (w 0x24a2048cbe90122 0x190432a86a50c5a 0x2472316c0a1013e 0x16e41f484ff09da) (w 0x1bd443e885d104e 0x1ba42af862d1113 0x16745f48921173a 0x231e0488931124a))) (q (q (w 0x231a5baca630de9 0xf6c20746e78dce 0x232c040842b085a 0x2f0a463c0a10136) (w 0x100c5cb4b778122 0x2ddc48e8b9789da 0x2444988b9d0dce 0x24545038bc48dcf)) (q (w 0xfa42764b778a12 0x16743258888977f 0x1ba42af8b77124a 0x24449886e7125a) (w 0x2465ce892117d2 0x1b9e04885471799 0x13ba444c6d11251 0x1874390492181ca))))) (q (q (q (q (w 0x187434547218b3a 0x2f0e366809096ef 0x22223d8c7cf0f61 0x217443e86f70caa) (w 0x155c5db86b510b6 0x24e4048805f00c6 0x1b54488485b9786 0x249442d890c976f)) (q (w 0x216c1b18bb690b7 0x24345e189390122 0x216c5ce8b9690b7 0x216c5ce892090b7) (w 0x2b32373c91d0dce 0x24e242dc61d0e6e 0x2e9c4984b978d9a 0x155a5cec91d0dce))) (q (q (w 0x2aca5dbc05f00c6 0x2eac4984bc38e36 0x2ae25e2cbb70dce 0x24b44928bcd8e36) (w 0xcd459286450caa 0x1b544948911172e 0x1c4435e4b258da2 0x2f145928908972f)) (q (w 0x1b9c49880910a4e 0x1b9e5ce890d126a 0x242414c82910fd 0x1b9e3738b258d8e) (w 0x1b7240ec85d1039 0x130c2ab4b6196c2 0x2e76592806300be 0x24e42b18afb16f1)))) (q (q (q (w 0x1b3449a892d0c1e 0x2c9437380910a4e 0x2c9635c871b1252 0x176448a84fd0dcd) (w 0x1cbc4214b25964a 0x1b44048472f8d16 0x21743fb4b25964a 0x222632188888fef)) (q (w 0x2f162938a9d1269 0x26c1f483ef179d 0x21ac5e24bcf8142 0x16742dc882510da) (w 0x2cc25e2cb25124a 0x18745e28bcf0796 0x2c9449289350b3a 0x249444485270dce))) (q (q (w 0x231a444c091164a 0x1cdc5b34bc58bbe 0x18f434286130d46 0x1b3436889391252) (w 0x18404080630b3a 0x2494050809f00fe 0x138c5e28915126a 0x2edc59286e70a4e)) (q (w 0x1cde444892d0122 0x1cdc2a38b9d1231 0xa5415740918122 0x1d4441d87608e6f) (w 0x1b9a06bc07b01ae 0x1b9e048893109fe 0x1d86017803309bd 0x22262dc8af10b59)))))) (q (q (q (q (q (w 0xaba222c3c70889 0x21943a54af194ce 0x16742cf89d28e97 0x6545788b98964b) (w 0xa54149896c95e3 0xbc01984dc96cf 0x2aee0218aba973b 0x12aa426c84d0d61)) (q (w 0x1b3c4c44bb788ca 0x1b3436a8994978b 0xdec07082d6979f 0x190c307868a97d3) (w 0x10742784bef893e 0xe6c1c782d497e3 0x15442a7806c97e7 0x2fde51382ae97eb))) (q (q (w 0x1be25fccbbd1411 0x13ba2bac36b0aea 0x18ea5fdc15f02c6 0xb725fec06900ce) (w 0xd8c1924bff839a 0x1b144d74c018536 0x217441385ba9807 0x30160e382d4904f)) (q (w 0x16bc2da85a107ad 0x1f6e43287da980f 0x18de31b806b0c71 0x18e636f8a7b1085) (w 0x26c2604c59d0b75 0x17943604c0b8c3a 0x208e5dd8822981b 0x12642124bbb8d16)))) (q (q (q (w 0x30462f286be981f 0x13b2609c1a903f9 0x15642764c1587f6 0xfa460cc6f5182f) (w 0x307632a86f49837 0x6241034c1f8abe 0x21b443586de9843 0x309657b86de9847)) (q (w 0x402613c52d0db9 0x60c0d24c298096 0x30b62f289f09857 0x1f52609c1891825) (w 0x93c16347d590ce 0x21543eb4c2f84a2 0x1741eb87430faf 0x17450c87989863))) (q (q (w 0x14b45e94a1984f6 0x1c8e391800c9867 0x2f4a59dc4031675 0x1a2a61acb7915ee) (w 0xc3435e46398c72 0x30e62f086c0986f 0x2dda61dc4fd132d 0x2d72423c849108e)) (q (w 0x1a9a5dec49f177a 0x26aa232c6a108ca 0x14244cb4c3d8a5a 0x310630786de987f) (w 0x21ae436886b15d5 0x2a6642e82e31531 0x1d1e02e880f0e8d 0xac2621c61d16ad))))) (q (q (q (q (w 0x159c37c4c45825e 0xb1a624c36b188f 0x172625c25f04ba 0x1b7419e833b0a7a) (w 0xcf43704c4d8dbe 0x1ea628c53f189f 0x18c4036474b8e96 0x308c42c46318c5e)) (q (w 0x186c30c805c9847 0x1d344338741189a 0x1d06628865b00f6 0x1e8a3a6c86d105d) (w 0x12c08147a390ba 0x20ce4248832905f 0x1a2a626c04b0409 0x122c35444138826))) (q (q (w 0x12243534c538d42 0x5bc1d74c55892a 0x316620485d098af 0x2ca25a1c6451685) (w 0x11742224b298066 0x68e01881a2888b 0x6920d0c0310341 0xcc1f341a58062)) (q (w 0xf8601983e087cf 0x74a1f2c03307c9 0x10c0eb41d38086 0x75602181d483af) (w 0x3b20d3c031034d 0x10c0e840ed8082 0x28b60228a2c83a3 0xa4251ac2271469)))) (q (q (q (w 0xbc0694291813e 0x12b605084ac81a7 0x132255c0a10955 0xcc1f1404d807e) (w 0x1036022840c87c7 0x103a205c0450815 0xcc58d440f808a 0x2b7e0228ade9637)) (q (w 0x2ba25dbc0a1176d 0x8f46154ae98606 0x128604c84a09857 0xf5a012c0250091) (w 0xf41fb40498056 0xfd601e83f487af 0x6da0ddc03b0375 0xec0dc41b78076))) (q (q (w 0x9ee04b827a8373 0x5aa061c0270185 0x25c13f416b812a 0x9f604b827c84ff) (w 0x2cd206cc03901b1 0xbd45f443f785be 0x316e1888c28966b 0x2bba606c3111819)) (q (w 0xec5024c5d8c86 0x2c7600c8b1c940b 0x2d82444c59d1111 0x1c9c0064b618c3a) (w 0x1ca6394800c8e4f 0x172006c72b0019 0x1d0c02e472b8e8a 0x1763a4805c8e87)))))))) (q (q (q (q (q (q (q (w 0x1ea3a2c75100f5 0x1db4099407b8ea6 0x1d463b781328e93 0x5fa099c76b0265) (w 0x1df40bf47538eea 0x1db63bc817e8ed7 0x5fa3b7c77702fd 0x1f441e1417f8ef6)) (q (w 0x1dd63f884c08787 0x13023bbc7f50981 0x214435844c18fe6 0x1dee42786b08ef3) (w 0x5fa358c8530d61 0x205c404417f9092 0x1d4640b87508efb 0x1daa3dfc7cf0f7d))) (q (q (w 0x21e4401476b8f9e 0x1d4e43c87528f9f 0x20123dbc86d0f6d 0x21b43b747d190da) (w 0x1fc6436884c8edf 0xf0a3b6c85d0ed9 0x21743bd43c390ba 0x1e3e432878e8ef7)) (q (w 0x1e423abc8670ead 0x219c3f2479190ce 0x1cf642a873c8fcb 0x1d7a3acc8550eb1) (w 0x2154393475f90aa 0x1dd642a87748e4f 0x1caa394c83b0e51 0x20ec3a2472b9076)))) (q (q (q (w 0x1fa640787e88e8b 0x3203dc80f00f5 0x1f3402e400d8f9a 0x106020802080bb) (w 0x82043c0870041 0xd401047cd9106 0xfe01f8020806b 0x82021c0430041)) (q (w 0x20c0104045808a 0x21604280208107 0x823f9c8c90041 0x236c01047f59196) (w 0x201646780209007 0x82404c8ed0041 0x237c010480f91a6 0x20ee4788020902f))) (q (q (w 0x82424c9010041 0x23f4010484d91f2 0x214646b8020909f 0x82429c8e30041) (w 0x23d4010485591ce 0x5600a808e8043 0x23a00bc017011d 0xdc01240198032)) (q (w 0xb402640258126 0x23e0188c2a809b 0xd2011c0230f99 0xb401f4035910a) (w 0x1f3644587f2807f 0x200a3f9c88d0fe9 0x224440247f5913a 0x201645788089007))))) (q (q (q (q (w 0x205a404c895101d 0x22cc41d480f9142 0x20ee4618848902f 0x213a424c8bb1099) (w 0x2264428484d917e 0x21464528852909f 0x82429c8a910a9 0x64c51b4021916e)) (q (w 0x2176296898890ab 0x1b72432c5d90d7d 0x90c0d0485d90ba 0x324433c2bb0572) (w 0x21e60ca8a3c90db 0x220e02280430ba1 0x1b7a442c0690231 0x187443c888b959e))) (q (q (w 0x13fc4b3488d866a 0x6c436489192ba 0x228627f885290db 0x1b7c19a852d12bd) (w 0xb5a454ca9d114b 0x50426b48b381d2 0x229436e48b789ba 0x14b44dc485d90ba)) (q (w 0x22a630e88a8914b 0x253c4c8888d12cd 0x22ec498806c9193 0x13604d804c9197) (w 0x1092467c3db0849 0x20c2c448d387be 0x22c2c048d7810e 0x170c27845818b0a)))) (q (q (q (w 0x161c04481610d06 0x26022c2c581092a 0x170e4a989db1696 0x2772341c3630df1) (w 0x16b246dc61d0c26 0x184c2d648df8b3e 0x278a473cb2511c7 0x190c2ff48ed91be)) (q (w 0x25ec5bc897891e3 0x278a47cc68311eb 0x23b647688fd8c26 0x2d4a480c52d1391) (w 0x1042784b4b8b4a 0x17542e44b53808a 0x317e5a289de9857 0x25f44c8868313d9))) (q (q (w 0x72e0e585d098c3 0x318e135826f030d 0x2502632c52d13a1 0x184c4bc4c678a12) (w 0x3441a782b898d3 0x127424d8a1c98d7 0x1224248842a98db 0x15f42bf801898df)) (q (w 0x31ce29689cc98e3 0x31d626e83c509e1 0x274263bc29b058d 0x26e263cc9c50ab6) (w 0x31e663c855f0ac6 0x31ee49d82e31279 0x31ec17282e712a9 0x280a63ec6b518f7)))))) (q (q (q (q (q (w 0x1d945004c7f8b46 0x31fe2d08c7e9903 0x320e4af855b12b9 0x26b2642c59d1375) (w 0x1cac3b94c878b3a 0x1fc443d4c8982d6 0x1d3a646c6831917 0xd9406b4c8f8ebe)) (q (w 0x32462d383d681af 0x324e4ad84f712b9 0x261a640cc81021d 0x180264ac98509ee) (w 0x325e3e7882d1656 0x1fc264cc4f71385 0x176435c4c9b852a 0xd8c3628978993b))) (q (q (w 0x328636289e2993f 0x252a651c7590e85 0x43450a4ca58d8a 0x271c2e986ba994f) (w 0x25d432a89cb05ee 0x1aee34186f516f2 0x1ca606187290eb5 0x13fc654c6c513bd)) (q (w 0xb9c35a4cab8b3e 0x7341fe8044995b 0xb5c16a8c2b01ba 0x19544f289d705ea) (w 0x22ec3208ca916f2 0x32b463084fd1346 0x1bd442588570626 0x1fc443d86f906ba)))) (q (q (q (w 0x253a657c295096e 0x254a657ccaf09fe 0x215c65789ed195a 0x32be14a84b71096) (w 0x32c61b383651439 0x196c30a86170666 0xabc659c6f90dea 0x2ac453089c90b5e)) (q (w 0x216442b86c5155a 0x27340ca82e7195a 0x22ac474891f128e 0xa546558caf13a2) (w 0x286a655c89118f2 0x32be2d78a010c2a 0xd9c1b2859f0cb6 0x1bd44de83330662))) (q (q (w 0x298436282af0df2 0x216442b8aad1562 0xb9c6568195052a 0x229c48d88e512ba) (w 0x32ac4e089c5128a 0x13fc4e14cab98f2 0x2bd465589eb196b 0x32de24384aa9957)) (q (w 0x23e265cc6c513a5 0x19545214cbb85ee 0xd8c1644a438b4a 0x30c3ac8766997b) (w 0xd8c5114cbf8222 0x6c45c58c769983 0x2e2e341836305c2 0x13dc61d4cc392fe))))) (q (q (q (q (w 0x33163f1873e9877 0x331e4ee849f133d 0x280a664c2f712dd 0x332e25f84bd0216) (w 0x6ea666c1b11695 0x333e0f481e702e6 0x33461988191055d 0xbd4669c0e505ad)) (q (w 0x12540b0858699ab 0x335e5038a49157e 0x33660d781ad1405 0x336e2d484bd0fe1) (w 0x2ec2cf8b9b0b61 0x2ab455882b31942 0x65417386b510b2 0xaca5cdc29512a6))) (q (q (w 0x2ab455885b1173e 0x337657a89ec973f 0x2e6e4b589ef1736 0x337e35a8b9f10b1) (w 0x2e7a670c5d519ad 0x21642cf8ce3832a 0x339617382950d6a 0x6542cf8295173d)) (q (w 0x124459a858699cf 0x25f4072892109e2 0xb7c17086bd19d3 0x339e6728ce719d7) (w 0x1a92676c27d03d1 0x32ec5558cef851a 0x13b40b085870912 0x2fd41f083c518ea)))) (q (q (q (w 0x1af42a8854f0122 0x33a426d8b9d09ba 0x1a0c14a82b30176 0x33ae67586f50c82) (w 0x33c649188eb1439 0x1aec28d8ab90212 0x135c35e85271976 0x17cc01583cb19d2)) (q (w 0x16bc2d886150c2e 0x1e943cf881f0f9e 0x6542cf85f119d6 0x1be41b283670d06) (w 0x1aee37a86550cb6 0x32ee4f28ce113ad 0x32ec64e8aa713a9 0x21ec37a86550d76))) (q (q (w 0x33940ca8b6f19ce 0x127c322868a8d77 0x266c4e5860d1977 0x2d944e38a071572) (w 0xb7c5cf88251086 0x65427686bd07d2 0x15642af89cd0b3e 0x1aee14a8ce50d76)) (q (w 0x29842d78cb30e6d 0x216442b8aad1562 0x6542cf82e70d6a 0x276417b8cc29967) (w 0x32cc4f58ab90d7a 0x24cc47d8b6f13ce 0x273c2af8195117a 0x1aee5cd8cab0d76))))))) (q (q (q (q (q (q (w 0x1ad41f489f918f5 0x21f45c38aa30b72 0x330e2af86550dea 0x24f435a8a630d05) (w 0x3945244a6398f6 0x25245318c6719c3 0x330e2af859f1986 0x35465e82fd1279)) (q (w 0x2e1c2dc83e909e2 0x195437a887d0f5a 0x339616f859f052a 0x2f7e306849f17bd) (w 0x327455c8941129a 0x253c35e8ce51292 0x1aec4a3855f1986 0x254235dcb9b1956))) (q (q (w 0x327a661c6bb194a 0x2e7c43d86f905ee 0x65414a86bd05be 0x25fa672cca90b3a) (w 0x2e2c67289eb1496 0x23416881d099cb 0x5842c285870ba2 0x7c1e28c7509da)) (q (w 0x136c26e854f07c2 0xb7c55882b30176 0x1be45258c9e8b0b 0x2ae435e858510f6) (w 0x65414a86b9193a 0x27aa2c2cca91972 0x1616672858515ea 0x273c63ac6c51391)))) (q (q (q (w 0x16162c28c9f8abe 0x32e6315805d106d 0x33960ca859d173d 0x149c355851918e9) (w 0x2ec3e884db173e 0x6541738ab10566 0x149c355851898eb 0x2ec3e884db173e)) (q (w 0x273c673cab10566 0x298437c831718ea 0x216455882af10ae 0x65417382950d6a) (w 0x1aec6618585193e 0x1c9a2c2cb9b1956 0x336c3f886bb897e 0xc745a7872698eb))) (q (q (w 0x1f4463a86af0546 0x6a417a82d4969f 0xa840c6820f0ede 0x255432d874f169e) (w 0x1bd41ae836706ca 0x215c53086f90d06 0x241c468889310b2 0x1cc45b24b4f8b3e)) (q (w 0x29241f489610caa 0x14244ac80e509e2 0x259c5a786b518f6 0x157c49d859f15ea) (w 0x2d3c3628962969f 0x2e6c2c2896912be 0x35427745859956 0x14144a74b4f8ab2))))) (q (q (q (q (w 0x327e4a18af51737 0x166c22584710875 0x343b887eb02d6 0xf042cf85a30e46) (w 0x145c084810d0216 0x14a42af877b0a32 0x22e447b89cd0962 0x21f414a8af51366)) (q (w 0x220440a887b0fa2 0x2bd466a8c609987 0x33a637c835d0626 0x2732675ca670565) (w 0x330c674855f15ea 0x228c6598c029987 0x327c4da88e1122e 0x1aac26585b09807))) (q (q (w 0x141460144cb8566 0x327e14a8cd09807 0x14144d54cd185ce 0x330c601855f19d3) (w 0x27b2601c5851956 0x26dc57a8cab8a0a 0x2822601c5851806 0x199c2e44cc38c8a)) (q (w 0x33d620185d519e7 0x259a67bc5a10875 0x300c4ad8af50a0a 0x151c26d45858b0a) (w 0x2a4e12c8a929807 0x150e02e880d0a85 0xac4406c0bb09b5 0x65439b4cf98f46)))) (q (q (q (w 0x33f60ca85b499f7 0x1e860ca87a10e6d 0x32ba67fc16b0b35 0x1802657c59f0cba) (w 0x12743454d018c2a 0x1b444f0461f8c3e 0x24cc47d8cb31a07 0x442659c9eb117a)) (q (w 0x1e441098329014a 0x32cc4a84d058eca 0x2824490897e9967 0x341e4e1885714c2) (w 0xccc6838caf1a05 0x24cc47d81950f42 0x2ac46688aad117a 0x27ac17386b510b2))) (q (q (w 0x15942b3855912a2 0x4841924caf8ac6 0x32bc6594d078562 0x6400a8042995f) (w 0x34260ab83aa9967 0x2bd43638caf13dd 0x3041584caf8b0a 0x1dea685c2950666)) (q (w 0x9dc6364d0d895e 0x26f2687c68d0d16 0x2e9c48e4d118b3e 0x24844be4ba7921a) (w 0x312c64780d89a27 0x96450e4c8f8592 0x94c12e81e09a2b 0x34660dd81e09a2f)))))) (q (q (q (q (q (w 0x7a268dc59f13bd 0x27c268ec093012e 0x32ca68fc4c319a6 0x2da2690c1cd0812) (w 0x1e1c0f04d239096 0xb245a786f89a4b 0x25fa693c7ab10f6 0x15642778d2701ca)) (q (w 0x298456086f91386 0x35a694c79f1562 0x61410f40d786ce 0x2e562b18b94843f) (w 0x34ae25984b50e45 0x1c9267cccf910f9 0x100c2e847258b46 0x34be2ea8abe9a5b))) (q (q (w 0x2592698ca4b12a9 0x2582699c9630c8a 0x258a69ac9650c96 0x1b1c4b44d378b3e) (w 0x347a2c2c585195e 0x14144be8caf85ea 0x21e268fc36306ba 0x34ee4378d398f46)) (q (w 0x34fe29d8d3d978e 0x4426a0caf51a3d 0xa5468582b1017e 0x342c1708d129a17) (w 0x23dc4978a010eca 0x143419a89f10a0a 0x2f1c43787a30986 0x15645cd8d0b8a76)))) (q (q (q (w 0xad25cdc5650ace 0x350e0ca8d138182 0x2e6a6a2c5fd0425 0x1bdc37c825915ea) (w 0x1ed453083250646 0xcd429d8bc710d2 0xb9c3d04d47852a 0x8b4528879e9a93)) (q (w 0x2fc15a4a51993e 0x15c0c881111a97 0xc8c0be85fd0426 0x1e8c3bd87b5064a) (w 0x353614a886f10d2 0x1ee26a7c6290e7d 0xcd412c83231a72 0x34e443e4d51852a))) (q (q (w 0x35046a34d538df2 0xb9c66e4d418b0a 0x35044a98d3f1a8f 0x2a140f04d3f8b0a) (w 0x327c11981bb0f4a 0x1cac0058add0322 0x1da43c087750e8a 0xd9c05881110ece)) (q (w 0x13023b3c36506c6 0x84c260c0070016 0x8b43a3872b0f2a 0x1bd43a087670652) (w 0xd941b382950b16 0x14f419a86df18a2 0x1d9e43e87b9178e 0x1cac05287690221))))) (q (q (q (q (w 0x1dd614a8c9f0562 0x9f400381951a31 0x1da456e86510222 0x1cac3bf87991402) (w 0x1e9454286291436 0xd8c1b383350eea 0x21e268cc6f506ca 0x1e54109817d1506)) (q (w 0x3464194822d0e8e 0x1d9c2c586f50e82 0xd941b3850d052a 0x14f419a86df18a2) (w 0x1d9e43e87b9178e 0x23da541c7a11171 0xcd454187670f42 0x1e640128cec8ecf))) (q (q (w 0x1e9450d8a850e76 0x23240ca88790c52 0xd9418984ff09fa 0x14f419a86df18a2) (w 0x13fc47b4799978e 0x1e6427f88b89193 0x1e8449747678ece 0x34e43b34799866a)) (q (w 0x17f419447678f32 0x30c05480a50ef6 0x1d14500875b1a0a 0x1e6607280fe8bfb) (w 0x26a23b3cd3b0ecd 0x84a541c9711242 0x16a42ff45f78bee 0x286c68284310c32)))) (q (q (q (w 0x1bcc3a78a010e4e 0xd9c14a83350aca 0x2bd43b3443186ca 0x158c49089c08b53) (w 0x64415a46198ab2 0x317e3688c5e99db 0x19544eb4d19866a 0x350628f89209a73)) (q (w 0x17f43ad80070185 0x1b444ef45fd8e8a 0xad26aac6f50cb6 0x35542fe8d57832a) (w 0xd941b3850d052a 0x1bd43d1892f11ee 0xb9c1b1897d0c32 0x35545004d5980b6))) (q (q (w 0x152403682251436 0x24c445d88b90a8a 0x356e30c892f11ee 0x20360ca880d0569) (w 0xd941b38d591ab5 0xb9c1b1897d1366 0x356e30e8c069ab3 0xad4093859b0942)) (q (w 0x1cb43ec87ef032a 0x270402c84fd1aaa 0x20342938d411ab2 0x1e8c3da8a61102a) (w 0x21bc4348873103a 0x24bc4be86191a32 0xcd44d988b911ee 0xd941b18367052a))))))))) (q (q (q (q (q (q (q (q (w 0x161469f85a905ce 0x16142d482df0d7a 0x334c4a245a99a7e 0x356617a8d1989fe) (w 0x35761b1893d06ba 0x15642b189211289 0x3586525894e9abf 0xd8c2d4893d1aba)) (q (w 0xcd46a489b28b53 0x328e65180c29ac7 0xc92528c29514a1 0x21ec3d187b70eea) (w 0x28046a886f710fa 0x1b7c29e8a511436 0x159c14a8335178e 0x29ec6934d518aca))) (q (q (w 0x158c6a889a91acb 0x245c451850d052a 0x14f43ba4d6791c2 0xb245e38325028e) (w 0x1e8c3d68a7b0f6e 0x359c37c887d10f6 0x228c2868295066a 0x1ed46834775922e)) (q (w 0x314443788690f46 0x358e57a8d629a0f 0x354c6b3c58b178d 0x2942b38cbe9aa7) (w 0x298415883250df2 0x21bc43487a30f6a 0x143414a83351aa6 0xa5419a8d06997f)))) (q (q (q (w 0x1eac3db83249a0f 0x23543b482c90222 0x354439580030072 0x2f1c29e8d07052a) (w 0x159c19a86df14a2 0x359c67c86f894a3 0xa5419a8bc70a4e 0x25f267ccd631a76)) (q (w 0x34ee35e86198c32 0x30a6a9c0171091 0x1d640ca82b5014a 0x1af445c892f0e86) (w 0x314436f853d045a 0x29ec14a8335178e 0x1e8c3db83250646 0x34ec37c887d10f6))) (q (q (w 0x33e416f82e105ce 0x345267cc295066a 0x1cdc19186f7046e 0x215c55887b714c2) (w 0x2a4a68ac29510b2 0xc9419186f7014a 0x1e8c3da8a610562 0x15946b3886f10d2)) (q (w 0x240c14a83350ace 0x84a549cd07119a 0x1da40888b4500ee 0x14f43a3872b0f2a) (w 0xc8c1148175014a 0x1cdc1588bc7064a 0x21ec3d18a7b0f6e 0x341c54986f910fa))))) (q (q (q (q (w 0x223c4818295066a 0x358e35e894e9527 0x6400a80171005 0x334c2bd857706f2) (w 0x31ec27f89451242 0x358c6b4c2df120a 0x16a467c8a9305be 0x16a669f850d0b0a)) (q (w 0xc92549c3350f41 0x2a4c66e4cf9824a 0x33762d4858512a6 0x51e0a380ab0221) (w 0x16a44a98d4719b9 0x11f41e08a028b53 0x145c3bd818b017e 0x12c439b82b10dea))) (q (q (w 0x1e8c3e78a610abe 0x273445c88f7125e 0x2f1c282886f10d2 0xd9c14a83350a76) (w 0x1e844d94cdd86ca 0x3266ec33519ba 0x10ec3f5805d118a 0x35ae2968d3c9a7f)) (q (w 0x29842828a1f0df1 0x287e29d8bc710d2 0x2f1c6b6caf70df1 0x27326b7c52d0abe) (w 0x25d26b5cd6b1526 0x21d45e3852d1496 0xd8c6b588790f4e 0x21d46a886f89ad7)))) (q (q (q (w 0x21e43cf87a714c2 0x35bc45588e9123e 0x16a42c28d6b1a0e 0xc9428786f89aa3) (w 0x216442b87b714c2 0x24f46ac8d608a1f 0x251c6b7835d06c6 0x35462d485851aa2)) (q (w 0x10ec0b5844b0b35 0x1cb43a287eb0ee6 0x11f42fd83c10212 0x205428b85190dea) (w 0x21cc3bd87cf14c2 0x157c5e3886f10d2 0x31cc47b892f0962 0xd9c14a89b3139a))) (q (q (w 0x14ec61e444b86ca 0x1f7c64884e8987b 0x28043a780d70e46 0x146423e83c1021a) (w 0x12dc27e877b0a2e 0x298437a8cd31382 0x21bc43487fb0f9e 0x23dc497897d178e)) (q (w 0xa544e68c731172 0x34ec1b2836706ba 0xb8417385850b52 0xb7c35e8d5105be) (w 0x292c4e640d79aa2 0xb9c06b8d6f12ea 0x35442d4858505c2 0x358c16f8d1881af)))))) (q (q (q (q (q (w 0x35bc1ae8363127a 0x354416f80d7128e 0x271206bc5a90b0a 0x319469e43c189fe) (w 0x35c4a98d4712a6 0x255206bc5850b52 0x1b444b145a998ee 0x6400b88089923)) (q (w 0x12aa69dc909002a 0x140c4ac4d4788b6 0x11f463f877a9aa3 0x146428b810d063a) (w 0x31fe43788690f9e 0x28460d88a110d69 0x14244ac8a0712c2 0x255463d829b06c6))) (q (q (w 0x15642b1895d1242 0x334c4484d599276 0x25541ae82f51ac3 0x35646b1c6830df2) (w 0x18a436f4d5992ce 0x25aa6b8c3371ad7 0x34ea6acc0d71ab2 0x24841bc837b0aee)) (q (w 0x224416f8c7b1ac2 0x21f455189670d6a 0x32f26acc0d71ab2 0x18a442a4cbd8536) (w 0x34c63418d309ae7 0x258455c8a9d12c9 0x25541b18c770362 0x29ec35e82df05ee)))) (q (q (q (w 0xd9c1b28a009aeb 0x35e60a38c009aef 0x358a6accaf51ab1 0x34ea6bdc95f0abe) (w 0x13c41bc837b0922 0x31ec6b0892101ca 0x35f635a889105be 0x259c6bd887d1546)) (q (w 0x257c2af8d309af7 0x21ec3d68d749a63 0x14b46bd8d3110fa 0x25ac49d8d5912be) (w 0x27c206bc58501ae 0x2dea2c2c5591242 0xd746574d318176 0x27c26acc6f9195f))) (q (q (w 0x192c4cb89ad19c2 0x26cc38c89b10a12 0x161437a8d59136a 0x14144a1458581ae) (w 0x286a6bac94f1ab3 0x2c7c2764d7b8c3e 0x279432589d70a06 0x25f44e08a090e32)) (q (w 0x158c2ac850513d6 0xb240518b7a963f 0x215c5588a0d191e 0xd8c50486b510b2) (w 0x23844d9897105ce 0x159c14a8b1f122e 0x2c7e6ba85630aca 0x31845bdc50512e1))))) (q (q (q (q (w 0xc4c2c28b1f0d06 0xccc622458581ae 0x25ec49089be963f 0x2c7e14a8b1e988b) (w 0x31861b187191889 0x271a6bacd3109b5 0x248450389751982 0x28343638c791336)) (q (w 0x1ad42ac829510ae 0x1b1c4a34cc185ce 0x14242af8cc11aff 0x1ad45078c769983) (w 0x25fc4ec83630362 0x26941738921140e 0x142466089511386 0x25ea507c5630ab2))) (q (q (w 0x8cc13d4cc18e32 0x360624f868b0d26 0x283c6c1cb1913d5 0x318627f8c60941f) (w 0x166a6c2c1c905a9 0x31b450d816b0a56 0x362636289bc9b0f 0x3624503892112ed)) (q (w 0x192c5bc868309fe 0x24844b74d8b8dea 0x1a0c6c5850913e6 0x283c37c80d718c2) (w 0x362e0ca81e498c3 0x1dca6c6c0370076 0x16026c7c16b0e8a 0x1a0c66086c719aa)))) (q (q (q (w 0x283c63086f906ba 0x151c6ba4cc181ae 0x21645588d91852a 0x23526c9c2e70d6a) (w 0x31b467f4d9599aa 0x361c66a897499ff 0xd746bb87450ee6 0x242a6c3c36506ce)) (q (w 0x35241998d8719aa 0x33446c985811b2a 0x21845588815149e 0x330432886b510b2) (w 0x1bd434182e718c2 0x161450786f906ba 0x25345bc8ca48b03 0x283c06b85810e32))) (q (q (w 0x13fc66989c28b03 0x1a0c4bf86f906ba 0x1a0c2c0897f05ea 0xf5c2744581941e) (w 0x2606180090146 0x1c644f28b791951 0x35c507858113d6 0x161608485188b03)) (q (w 0x283e43e8aa31959 0x27aa2a1c4590a85 0x2a8c3638951195a 0x1602527c58110fa) (w 0x12442c34a0f941e 0x39466984f106f6 0xb7c27f89451242 0x293c50786b514c6))))))) (q (q (q (q (q (q (w 0x293e2c0887d1546 0x277a531ccad12a1 0x2dbe362819516de 0x4022c2c52f0b09) (w 0xbd40728cd3072e 0x253c5b789e498c3 0x27e25b7c0d70e32 0x2dbc4f54ca587d2)) (q (w 0x283c6bf4a4f949e 0x2a8c5318a4f0abe 0x293c6c1858110fa 0x130c3b38cbe8b03) (w 0x283e26187671a0e 0x1d9a527ca930b01 0x34523b3ccdd1a3e 0x29ec5e386df0a7a))) (q (q (w 0x1ad4683833510b2 0x357437c8a950ace 0x293c466888f1206 0x3462527ca9f0b02) (w 0xb9c6b44a6386ba 0x251c5318d6e9527 0x31ec16f85811526 0x2e6a527ca4f05ce)) (q (w 0x31cc69e4a6384b2 0x1be2507c94f141e 0xc9419186f714c6 0x2f1c43487b514c2) (w 0x1d9c4d98a1f0a76 0x253c19a8295141e 0x21bc3d1880c8ecf 0xcd414a852718be)))) (q (q (q (w 0x283e527894f0b02 0x16409384a10b35 0x35543a585fd0fda 0x89427e8195056a) (w 0x15246a088cb1382 0x1ed440a880d0a8a 0x21bc43488730f46 0xd9c1b28a0f178e)) (q (w 0xcd414a86f90dea 0x24bc47b871d0d0e 0xb8430c84c312fa 0x160406b86d90ece) (w 0x17f62868a4f129e 0x1e8c406c2951019 0x2f1c293833510fa 0x253c2fe887b14f6))) (q (q (w 0x31fa2feca4f0b02 0x270437a88cb896e 0xd944348cd314c2 0x35bc5e3835d06ce) (w 0x18642fe89cd18e6 0xb7c49788f71172 0x16043b382e112fa 0x342a2feca4f129e)) (q (w 0x2a542ac856704b2 0x1be437b83250646 0x1ed419a8295195e 0x14ec5e3886914c2) (w 0x27342258d6e941f 0x25f42fe89b3141e 0x293c4a7876705c2 0x1c5c4bf444b8b02))))) (q (q (q (q (w 0x340a2fec2f70b03 0x1c6c38b89e716f2 0xf1420d83e08ecf 0x287e49089c2941f) (w 0x15642b1871712fe 0x26923b3c3630ece 0x2194527c9c309fa 0xd7432589d919a6)) (q (w 0x2a4e1b18a6392fe 0x2c7c5b7c5431a1d 0x2e6e64f8295149a 0xac439b818b1a09) (w 0x286c1d28611065e 0x166c3b8827502ce 0x31b467f8d0f0d26 0x184664f8295149a))) (q (q (w 0x2e6c308833319f5 0xd7428684c31526 0x24cc47d836506ce 0x15642b18a1e8c23) (w 0x17f44f38611143f 0xd8c6c8897f0e36 0x21ec3db887d0f46 0x220440a887f17b6)) (q (w 0x184606b844b0ece 0x293614a833119d9 0x149c5b784db0176 0x1dc25b7c50d0986) (w 0x24cc47d8cff1af6 0x18843464b9b917a 0x2dbc5cd4c5f84f2 0x317c45e893311f6)))) (q (q (q (w 0x219452a89d896df 0x166c1e5849f134a 0x2ec097812709ba 0xa545b78333056a) (w 0x2a4c50f819505be 0x1b1c4bf871b13ce 0x2f6c40a861105be 0x21fc440881d0f46)) (q (w 0xd8c1b2876710fa 0x184622580d706ce 0x1c9410980a50655 0x6545cf82b30b46) (w 0x194c3228a010f22 0x1edc64f871b13ce 0x25fc1708d271a52 0x15642b389c31242))) (q (q (w 0x1be456086f7152a 0x22f449988fb052a 0x219467289d88ecf 0x279c3228d029527) (w 0x270c0b38b8096df 0x2e6e24f84fd0b36 0x2e6c3458b1f0a85 0x2dbc02689a5093e)) (q (w 0x130c14a8c9f1526 0x279c45e89330a1a 0x12ec1fa4a93943e 0x1f4c24d87db0e3e) (w 0x77c0d680490d26 0x2b1c3f885b10766 0x27642ce8beb0c3e 0x23ec261841110ca)))))) (q (q (q (q (q (w 0xccc67c41df917a 0x127c5cd868b0a86 0x6540ef804d134a 0x287c5498b6f18be) (w 0x24cc28684c3052a 0x150e4f387b7117a 0x21940268d3101fd 0xb1c06a81b113b2)) (q (w 0x150c4bf82e10592 0x2f6c40a871b061e 0x20743d187ad170e 0x21f443d887f1102) (w 0x35c30886c70ece 0x12b22a1c44b052a 0x16743bd4611890e 0x14ac3954767896e))) (q (q (w 0x30c0b3875b0b36 0x2ec051833301f6 0x35414a82b30e6e 0x112c38b80d681f7) (w 0x1be453186f48fb7 0x1c6c4f3855f0d06 0x1f6c06b89cf061e 0x2762531c44b0a86)) (q (w 0x334c43289c30ece 0x273c1ae836312fe 0x192c0ef8b9e8ecf 0x21944ec81950b3a) (w 0x279c2af82950ece 0x35c4e7830f0e36 0x21ec22585430fb6 0x2f6c43e8b87103a)))) (q (q (q (w 0x270a0efca6310fe 0x3fc4bf80e509fa 0xacc07d80bb0592 0x22f44998295193e) (w 0x25fc1b182e1032a 0x127c27e89c318c2 0x20540ef804d134a 0x21f444087a30f5a)) (q (w 0x1c6c4f3830f14c6 0x157c22584c301ae 0x3ee2a187db139e 0xfd20efc3bd07ad) (w 0x39c16b43bd8fba 0x73c42680e79966 0x172c1fe8401039a 0x24d445f85d90b92))) (q (q (w 0x150e28189a487af 0x190432589d907ae 0x1bd41ae897f0bfa 0x1c6c4f386f90d06) (w 0x17f62ec8abe87af 0x192c4ec84030a85 0x287c4bf84ed1412 0xf5c2ac85631386)) (q (w 0x32621ebc71b13ce 0xd741b1897f19a6 0x1f6e18788648ecf 0x1fc425789f91385) (w 0x25fc5f5859d07d2 0x1d9c3ed89d91716 0x21ec2a1830f052a 0x100c56689d88ecf))))) (q (q (q (q (w 0x1c6c4f384ed07d2 0x15642b189c30a86 0xf5c43e8b870ece 0x1c5c4da871b13ce) (w 0x3ee22580d701f6 0x35c07d871712a1 0x14f46a740fb8896 0xcd45e38c510dbe)) (q (w 0x12e4313804887af 0x20743bd8b990b62 0x1d2c3ea83d710de 0x2b740ca859d1aee) (w 0xa54208886513aa 0x1be41b283670986 0x26822a1c92b116a 0x150e2a1876789fa))) (q (q (w 0x25ec2a18cd3137d 0x150e37c835d0d06 0x16c02c85a31a09 0x1ed460385af056a) (w 0x21bc434881d0f46 0x1f540ca861d07ae 0x22b44918d770e96 0xcd414a841110ca)) (q (w 0xf5e1b283670986 0x220619a886f15d5 0xad42d786ab0011 0x1f8427e81950c3a) (w 0xa546bb872d0eae 0xd941b384c3066a 0x287e27e8912917f 0x16427e81951ab5)))) (q (q (q (w 0x35dc45f87d500aa 0x14341eb84c3143e 0x22043fd87a3103a 0x2de437a86510c96) (w 0xc3c38d85430df2 0x225c66988a680ab 0x22fe19a8aea9103 0x220405d8a4d1435)) (q (w 0x287e293853d09b6 0x298e2cd849f0a15 0x1ffc2618d8f143e 0x62c1094a938e96) (w 0x49c08f82b50652 0x298c575c057052a 0x1e443ff8a930a7e 0x130c19a8d770e96))) (q (q (w 0x1ffe1b2836706ba 0x1ffc4858cd31235 0x21cc3d187b5102a 0x15445f886f10d2) (w 0x1acc2a18b790ca2 0x1be41ae86f50e36 0x239202ac683061e 0x334c46e854389fa)) (q (w 0x235432588eb10ca 0xd74187805511e6 0x1c6c37c86830dea 0x1ffe04c8c6c80ab) (w 0x29ec5e385271019 0x15443e887b0f46 0x112c06b80fb066a 0x21ec53d88a880ab)))))))) (q (q (q (q (q (q (q (w 0x1bd446589be901b 0x21a44bd8a6119a6 0xd741b3836306ca 0xc3c2968d6f178e) (w 0x23cc45a892b1396 0x112c07d80550e36 0x247c65848cb81ae 0x14f429686251156)) (q (w 0xc4c5e38c5110ba 0x266c27e88a490bb 0x14b44ba83d719a6 0x13f44dc4a6386ba) (w 0x25d41eb8cd31336 0x2542cd43d786ba 0x33dc28b4a938132 0x127428584b70ef6))) (q (q (w 0x363a285c59b093e 0x1e443f2850b15d6 0x142e3a28d771002 0x205453183d71526) (w 0x21cc3d187b50f9e 0xa5442e886f10d2 0xc3c26183350d66 0x1a0c22580fb00aa)) (q (w 0x1be41b2836716f2 0x232c37a864b0ca2 0x21bc3fd84e887af 0x14b44728bc7096e) (w 0xf401c88e91b2a 0x1be4341835d07ae 0x232c40680fb00aa 0x1a4202ac0fb00aa)))) (q (q (q (w 0x9e431287a517b6 0x2006490891a87af 0xf5c50f480d9216 0x1bcc2b28d771962) (w 0x14fc29e8559101a 0xd742b188810b1a 0x248447243d786c6 0xa415a485d91aa)) (q (w 0x18943464881804e 0x2e644dd48cb84f2 0x25da50fc99910ca 0x24844b788651732) (w 0x1564345849f143e 0x20745ed861d0ac6 0xf5c5e3886f10e2 0x1bcc1878c4510ba))) (q (q (w 0xf5e2b1855906c6 0x24841708d6514a1 0x22d449589bf188a 0x158c2af8559052a) (w 0x2945268212943f 0x62c15a4a51800e 0x44402b81210426 0x1d143ca876914a2)) (q (w 0x1bdc329864500f6 0x1ed453083250646 0x2f1c43788690f46 0xa54406885d0b16) (w 0x159c2af8559066a 0x51a528c5630aca 0xc9405280d914fa 0x1eb43da82b10592))))) (q (q (q (q (w 0x341c43788690f46 0x287c52882e11ace 0x1c6c19a829507ae 0x1542b185670abe) (w 0x15622580fb01ae 0x197c1f6882915b9 0x1b7c29d8c0a87af 0x20a619a83ed978e)) (q (w 0x14ec65886511361 0x14ec5494a1f8a7a 0x14fc50f4a51922e 0x1a240ca8c06943f) (w 0x13f402c8aeb0b36 0x1dcc66989a919fe 0x35dc3a287910faa 0x25c44d88b790ca2))) (q (q (w 0xd941b1836706ba 0x16637a82951102 0x35dc0b584770b35 0x13143bd87250ee2) (w 0xd9c0ca82b5017e 0xa5419a87a31102 0x287c02c8d430dea 0x1e8c44087b5103a)) (q (w 0x1bd414a833510de 0x2054528886914c2 0x2202cc82910e6 0x30c4d484bb09fa) (w 0x1cb43ab87e119a6 0x26c4328864b1aee 0xd9c1ae853b12e2 0x220b5c36506c6)))) (q (q (q (w 0x30c24f89a90976 0x1d5c3f0859b19a6 0x192c6bb872d1b1e 0xd744b889b10ca2) (w 0x261b2836306ce 0x26844df8ce113a9 0x11de328865f12f6 0x9e410481bb03c5)) (q (w 0x9425083290c96 0x1cf43c0859b0222 0x1d3c6c787650fde 0x140c23b8d770e5a) (w 0x5ac00480bf09ee 0x15c02d8191149a 0xd9c19a829500b2 0x1e8c3c4836506c6))) (q (q (w 0x1bd43da886f0ff6 0x2054528886914c2 0x33f2004c82910e6 0x18740ca82b509a2) (w 0x207400488e111e6 0xa5419a886f0f46 0x194428540099052 0xd9c14a89b116f2)) (q (w 0x16637a87a306ca 0x1acc02c84b118fd 0x1f3c3da836506ce 0x1e8c4408873102a) (w 0x298437a829510de 0x17f4472405990d2 0x140c47584e911ba 0x23844798acd0962)))))) (q (q (q (q (q (w 0x14b402c803d0072 0x1bd43208a510012 0x1fec5c38a61102a 0x20a4437886910e6) (w 0xac2004c335061e 0x14ec5414059959e 0x5f4262877a82d7 0x220443888330862)) (q (w 0x444194886f0f46 0x35dc3b2855f017e 0xcd41b380c10aca 0xa545e388690f6a) (w 0x9e42c886908323 0x1bcc6ab81910c4a 0x21bc3d1887117b6 0x311414a8335178e))) (q (q (w 0x21741b185590ac6 0x158c0b58a83101a 0xd8c38d80090ab2 0x21ec53d83ec8013) (w 0x1dd20b5c3350df2 0x26ac54182e11a0e 0x5ac2b185591ade 0x4440c58d128323)) (q (w 0x1da46a684b51a56 0x1ec3a28a010f2a 0xc9443787a31102 0x21a43da832304b2) (w 0x248446a418b852a 0xe401d88e5059a 0x20341708d268413 0x1bdc104818b1236)))) (q (q (q (w 0x21a453d87ad14c2 0x64429d8bc710de 0x15642b385650ac6 0x35bc19a829502d6) (w 0x35c02a80090e36 0x252a004c0fb0896 0x25345bc80558da2 0x62e435887a82d7)) (q (w 0x2534296894702d6 0x65c13d869482d7 0x250451e849f0c3a 0x1e5c3d9886505d2) (w 0x1944325874b1292 0x1e8c5ed8a610dea 0x2f1c437887110d2 0x1c6c4a68d5f02d6))) (q (q (w 0xd8c1b2893d05ee 0xcd435980d706ce 0x24466890301f6 0xcd40c5416b8896) (w 0x1bdc32280548317 0x1566b789470316 0x5ac02a871b1299 0x2407d844b01ae)) (q (w 0x6546a587248013 0x3ee0be85f680ab 0x2ec6018ce713a1 0x5ae55881950566) (w 0x2e7c0bec59d13b5 0x28c06c418b940e 0x1b145a089e28147 0x2ec55684df0796))))) (q (q (q (q (w 0x2ac414a81950566 0x64617386b510b2 0x1ca2104c0bb09bd 0x2e7c08685a10b46) (w 0xccc36389d102d6 0xa540ca87a10566 0x27bc26188ff1182 0xb9c35a88591562)) (q (w 0x5ae00489ed12a6 0x62c12cc509134d 0x6540c8854718f2 0x1ad442c816b0ab2) (w 0x27b4173829513d2 0x1c6400489ef12a6 0x5ae00489ef01ae 0x5ac0c5c505136d))) (q (q (w 0x27bc38b800913da 0x35220b5c00901ae 0x20542cd4191866a 0x2ea42cd42e982ce) (w 0x190458181e287db 0x943a188cb04f2 0x269c39d87270bb2 0xf5402a80c1017e)) (q (w 0x2ec26e89b707a6 0x276c1e585a10b46 0x2e6467e85af056a 0x20743c487a317b6) (w 0x187436f886f10e2 0x27b438d89e9032a 0x254c0b583350322 0x2446088ff126e)))) (q (q (q (w 0x257a02ac0d7052a 0x25aa0b5c55f0d8e 0x215c530816b1ac6 0x259c6be805512d6) (w 0x11741f0416b80aa 0x6b42dd4431878e 0x33544aa41ad8b4e 0x25a2225c35d06c6)) (q (w 0x25720b5c05502d6 0x2e1c566447789fa 0x1bda26fc6f710fa 0x1c5c0b5450b97ba) (w 0x5ae02a80d712d2 0xcdc331861b0dbd 0xd9c3968cb1107e 0x2cd465945a786ca))) (q (q (w 0x11bc2e581cd039e 0x17543208909112a 0x15c02d85a68bef 0x1e040128ccf04fa) (w 0x1d2c3a787390f2e 0x234444989610bee 0xd941b38687120e 0x16e4ac836312aa)) (q (w 0x6a416d80e51121 0x8bc13e45a792aa 0x942d381e703ca 0x197c3a587390f2e) (w 0x29ec54282f500b6 0x234435a885910be 0xd743438967120e 0xd8c4aa836506ce))))))) (q (q (q (q (q (w 0x169e16f8d6080b7 0xd8c4aa835d00b6 0x259c2d386b480b7 0x298402d86f48b4f) (w 0xd7449d85a710ae 0x259c284836312aa 0x13d4074880880b7 0x17542018b1d16e2)) (q (w 0x8dc36f45a79212 0x158c225895c8bef 0x35f44b3405b80b6 0x1be443e8aa30897) (w 0x87413945fd80b6 0x34ec0e4828706f2 0xffc07480eb1012 0x258c27684ef07f6))) (q (q (w 0x19042d389610caa 0x6c45038960843b 0x8744aa8c7b18ee 0x215c5068a610dee) (w 0x8764b3893b0896 0x874225c50912b1 0x17f42ac856312ba 0x35c4b3871d00b6)) (q (w 0x5ac36c805512d6 0x1004073804280b7 0x17240e681cf07fa 0x192c4b085d90b96) (w 0x39e48488950c82 0x2a7429f861d1a1d 0x21fc53d8bdb1196 0xbdc07386f510f6)))) (q (q (q (w 0xd741b3836312aa 0x39e48388d11126 0x219416f82f70b51 0x25842ec85cb0352) (w 0x28da10ec6410c96 0x76e563861d03b6 0x2f6c10e87db12c2 0x21fc40e87ad170e)) (q (w 0x256407386f910fa 0x87631286de81cf 0xbdc66945a7866e 0x259407384fd12ba) (w 0xd7449d816b00b6 0x1544b5836312aa 0x258c36888a88b53 0x1be443d8a7b0c8a))) (q (q (w 0x21fc5ed8b7712ca 0x39c24f85a90df2 0x259402d896b1276 0x2022073c16b00aa) (w 0x3ac0748d3b1b0a 0xd741b1895505ee 0xfec4b0864b09be 0x13bc1f4840307fe)) (q (w 0xce437044df89da 0x188c36e45a98a7e 0x169c2d4873f0a7a 0x17f442388708bfb) (w 0x224c1b286f30e96 0x15942b3890711a2 0x9dc285461b893e 0x191464842778ca6))))) (q (q (q (q (w 0x17f44348a610dee 0x127c30d82770e96 0x257c4ae84df12b2 0x157c2b385650ac6) (w 0x24ec4b280e70ab2 0x25ac48388d11126 0x39e02d816b00aa 0x39a0b5c5d30d7d)) (q (w 0x16e06b805b0e36 0x2d0206bc6d1139d 0x13ec4d840e78796 0x137e2d287f084ef) (w 0x142e3a587390049 0x347230dc6450ded 0xf4c5a04689832a 0x1ce632986f68e53))) (q (q (w 0x25c349473b86ca 0x207c3bc47578132 0x1dc656d8b788ecb 0x192c4e947739682) (w 0x2f5a3bac6f516f2 0x1ece40e87a1832a 0x135a3f7c4f91349 0x42406140e781ce)) (q (w 0x1efc43a47fb821a 0x21a43e78516901b 0x14dc29c8cb09053 0x136c2938bc6907f) (w 0x187434a484794f6 0x84a42ec099012e 0xac2435c1750452 0x12c428c4881944e)))) (q (q (q (w 0x25061e582089153 0x135a50fc56f0de9 0x124c56f4a278796 0x293633385ca8927) (w 0x294600b80190081 0x10a250bc5a5142d 0x53c5004a638096 0x208c3464a7d88fe)) (q (w 0x187412d8251158e 0x149c26b48238c96 0x1b74541c3cb122e 0x207453d85ad0e42) (w 0x18743ab88451086 0x286c53e47218b3a 0xf44098882314fb 0x1b7436f86f7046a))) (q (q (w 0x298451b85ad15aa 0x210c420881d14f6 0x192c2ce861d108a 0x105c3454a93807a) (w 0x1c84325861d1526 0x104c2d644178c96 0x21f443f881d17b6 0x167430e84170dea)) (w 0x4138c96 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,9371756729744878952501),(6,15089733908562725355524),(10,927837191354343568),(11,927837191689978000),(12,927848737300267152),(16,1080970574069645424),(17,106663500726277),(18,17717329929),(26,106663500726279),(31,106663500726409),(32,873787398286360708),(33,873790147803627652),(34,896322989347455108),(36,11953868503918762827842),(38,13423149193),(42,1144013272673378357),(44,14056689230934203318292),(45,139650057699387),(46,15089778950057228369924),(61,14942214005766452543494),(65,873787398823231620),(66,873794545850138756),(67,932351786366419076),(71,12080996517),(72,16711917713),(81,1252047977422446613),(97,1243039678521843730),(105,954862087519248530),(107,138554236698714),(108,1252047977422446610),(115,1603402427918065771),(118,963870386419851410),(125,10994750414719189090347),(153,124522753891449939326877716),(163,1270064574820999191),(181,136905372786872),(190,139653412798563),(191,128451984121095870547787811),(197,139652204839033),(200,563016477834649641),(208,94569275629730),(209,98967322140834),(210,98967590576290),(211,98967590600869),(214,1612349146650714147),(219,10846928735012546469922),(220,10847144907794660253730),(221,10847144912193109418018),(229,1071983718196175011),(232,819750800968704162),(233,1035923583082487970),(234,1035927981128999074),(235,1035927981531652258),(237,7464813206811027029998218232258601),(239,12027736557651680100423),(260,120960574849045),(270,1711436585461317677),(271,837765199746654375),(300,139651399532665),(315,1080980466922553431),(317,1369121227842879528),(318,1369155862660497452),(319,1369155862660481064),(328,1080961229026328744),(372,1932132757136965712),(478,14462634706242028232770),(480,139652339056761),(481,127243058445614023782727747),(491,4685936919366223913033),(496,112163609419970),(497,116561655931074),(498,116561924366530),(499,116561924391109),(502,1715923141249335328),(506,12027664488512367419458),(507,9445881463366983557173),(517,963883583378350274),(518,1035941177416278210),(519,1035945575865442498),(521,4686036006804967202887),(536,13624737989),(542,932357836096700611),(546,128656686538949),(549,109963243364404),(562,9445818464106941358256),(571,117659824365620),(585,1076486768202145989),(592,12396716465226540220488),(597,114912791199944),(598,131955422773452),(608,14757800630218742456355),(613,881506398395621404264207106084),(623,1878059875398467634),(645,23576710020813959689478150),(647,933445176447453751115191377970),(673,14361894919),(678,9335047917222749143172),(698,1720444882482815007),(704,1157562005646704694),(706,12765570287405265018909),(723,1711436585461309485),(724,208915598368797),(737,108208232837426736717086790),(763,1711436581904424997),(766,117279824591127128993562628),(776,131955422757063),(780,1116962534630088758),(781,1720444884228071486),(783,202317723713613),(790,77380587593284797527351399),(792,8892398125842777112708),(795,138554573168874),(796,4612194985665668710460),(820,633902378027508740759324074090),(833,1720444882952609847),(836,1333096279584350225),(856,235302065684530),(861,119989245278008415965200388),(883,1810577),(884,16979730558),(911,14351864145614343290884),(913,14499438098204019703812),(914,1769969080590188548),(915,14647012050793696116740),(916,1603343596932210761),(917,14794631044877875544068),(918,15089787958356128956422),(919,4612194985665668808784),(920,197370860912734),(921,19932323896),(922,3547433),(923,11363464597822077575204),(924,1720444884227702831),(925,1720444884227678255),(926,3252489),(927,14315015698961427202052),(928,517250301749835605489713145393023891324932),(929,14610163604140780027908),(930,14794640053176776130566),(931,14942204997467551956996),(932,126940605530679197676290068),(933,14351918195407746891782),(934,3416427),(935,14610172612439680614406),(936,129660688624812113319378964),(937,124825206662251983023669283),(938,8892186430823445373088),(939,202317723713553),(940,3252501),(943,3252503),(944,14765695109),(945,3186971),(946,196269402898482),(947,131954818023511),(949,130869835760325128897200163),(950,127243058301481241373081635),(951,126034132481866612198375459),(952,1607854893543809118),(953,572019282264440900),(954,14094366441079263076446),(955,123313754401981196552126482),(956,233103042428978),(957,231453774987314),(958,3514715),(960,3252519),(964,3449129),(965,1071984270166843593),(966,544992184458739750),(967,3186987),(968,3219755),(972,968375087236546696),(976,1603343596931948585),(977,3449141),(979,3547445),(980,11474127037969012654088),(982,3449143),(983,2941239),(984,3547447),(985,1896077572711030825),(986,3383611),(987,3416379),(991,3547451),(992,14315231881091403317276),(996,193137688850243785514731831302),(998,106663500726289),(999,3383643),(1000,3416411),(1002,3219781),(1003,3252549),(1005,16711999689),(1007,3252551),(1009,3187019),(1010,3219787),(1012,3318091),(1015,1135017065582354517),(1016,229254751731762),(1017,106663500726417),(1018,873800593164091450),(1019,3449173),(1021,10183012602437211217941),(1023,279798931323641768027426439172),(1024,122058072309777),(1025,873790697559441448),(1026,1035934577795940454),(1028,873797294629208116),(1030,3121467),(1031,900826588974825544),(1034,3514721),(1035,1053948976305422442),(1037,207265190395940),(1038,3449189),(1039,3481957),(1041,4686036006804967120943),(1043,1896075923175522342),(1044,14056842373115293614154),(1046,3383659),(1047,905324691513933972),(1049,3481963),(1053,1144020968852832382),(1055,172884213469760300553041749172905796747268),(1059,15385543905566645510197),(1060,1116999371088609400),(1061,227055728476210),(1062,1135013769598091388),(1063,873798394140835894),(1064,954869784503271508),(1065,963876983758012502),(1066,1603340847884378153),(1069,4686036006804967358534),(1070,202318529044497),(1074,136904701452472),(1075,828761848514101396),(1077,1342130966160039973),(1078,959367887847751827),(1083,3137905),(1084,11363757331797856657449),(1088,13909115278344526905364),(1089,8781690617263169880196),(1090,923340188796805266),(1092,495455339551440964),(1093,169882935984188),(1094,4612194957624632320041),(1096,136353804615732),(1104,963876983758012537),(1106,981902374900310102),(1108,12765570287955625025562),(1113,968378385838825619),(1115,14295793821),(1119,1711436585461309493),(1123,8560325195777567170705),(1124,16643710983),(1125,13577366650333440614441),(1127,7859249834636969795720),(1129,7859249836836194402440),(1131,76775017757262810811875460),(1133,131957099831405),(1135,195720318378052),(1137,1603350194002083908),(1139,13135135749246232125508),(1142,13135225823437870047300),(1144,109411956125732189210689610),(1146,115461271264294843655634998),(1148,115461271264294843655635003),(1150,1144042956669296749),(1152,1053962167961600093),(1168,14899929271),(1184,120960573808661),(1272,16644751572),(1273,14362935417),(1274,14295793845),(1275,828761848581218452),(1276,14430027959),(1277,824251651279995016),(1278,3121509),(1279,563016481458847800),(1280,14462598659850004201478),(1281,1582191371073917402547305542893572),(1282,2089281327771555914135819929124868),(1283,127008492937417),(1284,1720444884026351671),(1285,2761035),(1286,3383607),(1287,128106796474565),(1288,36573806351875683616440361),(1289,12629004730223369785420599748915675140),(1290,1541626551262151142884897198227460),(1291,1612350796187099174),(1292,188181697009966716149051817988),(1293,14499483139698522718212),(1294,1582216129875072045039775274549252),(1295,1720444884026613839),(1296,136354341748934),(1297,93695551328666912121307177),(1298,3481959),(1299,14765695045),(1300,3088741),(1301,1630363545428901930),(1302,1076469725167599760),(1303,1630371791967707210),(1304,1630365194897940522),(1305,2711877),(1306,1342104578082299938),(1307,195720318345252),(1308,3383655),(1309,255045269358160792482652389396),(1310,11363757331797856657444),(1311,1044962121573015718),(1312,136905372795061),(1313,4685954936513512489010),(1314,195718640336932),(1315,229254751617060),(1316,127008023060630),(1317,17181909175),(1318,1085496718383702182),(1319,138552828035196),(1320,62266099888742817472839812),(1321,3088681),(1322,195719982514212),(1323,207264854605860),(1324,13208364209366475857993),(1325,208915598630972),(1326,3088753),(1327,3088743),(1328,3383679),(1329,1044945627757707433),(1330,4686017992406457630776),(1331,2924853),(1332,136904768397481),(1333,16980582584),(1334,4464364296557258113044),(1335,1139522868595523716),(1336,127558852329583),(1337,9445818436615727816864),(1338,986406529182982294),(1339,104465887043734),(1340,210015244476478),(1341,3416445),(1342,15786124088882281375166486836223721476),(1343,140754200363177),(1344,140754200354985),(1345,51132928401425),(1346,3481897),(1347,1121500773102297238),(1348,1697917539571220518),(1349,1724940787072729136),(1350,9445818437715440771232),(1351,1720444884227965007),(1352,1603350194404778020),(1354,210015244378174),(1355,136902688022697),(1356,231455318270005),(1357,563016480049299512),(1358,208915598811228),(1359,25703686200),(1360,572023679438274616),(1361,3449209),(1362,120960574922953),(1363,140754200436937),(1364,16712007849),(1365,9335137999109827461252),(1366,3416421),(1367,572023680512278584),(1368,3416373),(1369,17181909173),(1370,210015244394575),(1371,14093884488296753127486),(1372,140754200436967),(1373,927846537807249552),(1374,194072326029406),(1375,1071984270166909129),(1376,210015244443710),(1377,1071984270166646953),(1378,102816686727318),(1379,1612358493171146790),(1380,196819494158374),(1381,196819964190790),(1382,1612358493171146822),(1384,140200014946454),(1385,77380587593332631719747760),(1386,23891599365),(1387,210563053944868),(1388,37782326334113491792052260),(1389,3137893),(1390,1720444883556876367),(1391,1035941177416278213),(1392,98959737905157),(1393,23892639749),(1394,1558296054712688666),(1395,94905288805022433649508378),(1396,136901748498596),(1398,13208364209366475923529),(1399,13208364211565834723401),(1400,32644797429120939409686569),(1401,16712007861),(1402,2097401),(1403,3137917),(1404,16712007737),(1405,210564866211932),(1406,13171547287910615859262),(1407,27918278712),(1408,1085495069049020623),(1409,130857454854183),(1410,128651249950725),(1411,1720444882482847799),(1412,130857387474983),(1413,999917328669417622),(1414,828762948092846230),(1415,846777897163481251),(1416,70124486727690471777525896),(1417,9445818437715709329577),(1418,139100570427540),(1419,77380661380308926490812592),(1420,139104864895071),(1421,121510263562434),(1424,104465886945446),(1425,1085495069048692899),(1426,15705358435),(1427,6752323574330410852500),(1428,14228742341),(1429,470968576149796767899684002923542193684484),(1430,2271904730338006148787891343589382),(1431,196271215050844),(1432,563009333626634308),(1433,4612172461069388390473),(1434,1499295),(1435,208915598762076),(1436,9445881487010913714336),(1437,1071983719337238697),(1438,7343049350197241128486661276581930),(1439,1603343596932317252),(1440,195720653922372),(1441,1891581670068150334),(1442,208915598762044),(1443,195720251088973),(1444,13909124285543915864086),(1445,1612358492768493606),(1446,208915598770261),(1447,14429184023),(1448,1603340847549096009),(1449,968380583385383044),(1450,9445872513343944646719),(1451,1657386792527667248),(1452,1657386792662171721),(1453,196271215042620),(1454,210015244632151),(1455,231454446207012),(1456,563012082405703716),(1457,1720444884228071511),(1458,13208440772759500111942),(1459,102266795630643),(1460,226506643882020),(1461,210563725279268),(1462,195720318378020),(1465,1071983718196240547),(1466,207266465562718),(1467,1657393389933281360),(1468,1720444884228071518),(1469,116560447348790),(1470,936859236566106183),(1471,1612349146650828835),(1472,968375087236645000),(1473,968391027604791353),(1474,118209782218888),(1475,3449191),(1476,3137895),(1478,13208364209366475661353),(1479,886440332357691329089626759223),(1480,1121523315238314129),(1481,195728975347780),(1482,1720444884228038743),(1483,17114800312),(1484,1603340847884443689),(1486,1745029),(1487,126038375449184045097173028),(1488,1612350796187099206),(1489,74962256302719313584382120),(1490,1121514516997472392),(1491,136898929147958),(1493,136903493329041),(1494,563016481123303480),(1495,209465488818270),(1496,4686036005156035477596),(1497,210564866080828),(1498,1603350194404737092),(1499,130306155331784),(1500,828759099197349949),(1501,1616854396015837264),(1502,4685981961960506974281),(1503,14899929159),(1504,3121511),(1505,16712081589),(1506,140202363011130),(1507,1711436584052023349),(1508,14295670929),(1509,2089209),(1510,16712081639),(1511,14697873466),(1512,14295793685),(1513,1711436585461702748),(1514,4685896365526550503446),(1516,1612349146651091017),(1517,3481969),(1519,572019282264440905),(1520,101167352037439),(1521,15771770938),(1522,8892375605644878651501),(1523,959346443343806521),(1524,12349530271),(1526,4685981958111276711986),(1527,13577366650333239763017),(1528,1049456924167422089),(1529,141299929243814),(1530,9335047913924214259844),(1531,13909115278344526905380),(1532,38387564232380472663433271),(1533,14429970591),(1534,131957302050973),(1535,1040435979809480854),(1536,11585127268431583174682),(1538,1040435979876753577),(1539,881511234947454604767563907076),(1540,196819964190758),(1542,140754200109225),(1543,905332389907071057),(1544,136902688047273),(1545,6789194545577391874085),(1546,122060220735683),(1547,14430027871),(1548,1720493268444110958),(1549,1720493263679242311),(1550,1720444883825385566),(1551,1720444883825385563),(1552,8560118009301033877541),(1553,207266331328572),(1554,210564866211900),(1555,208915598770267),(1556,905324691513933974),(1557,1085498367583789254),(1558,1049456375150223529),(1559,11437233557518980358191),(1560,1703910595355922394420617379184644),(1561,1711436585461702747),(1562,4686036006805235810396),(1563,17181909161),(1564,1153058409979248809),(1565,14228717655),(1566,119860995530845),(1567,116561655308372),(1568,1711436585461702716),(1569,1657393389932978224),(1571,210015244238879),(1572,210015244181535),(1573,11437481256048577101871),(1574,8560194574893215719590),(1575,1711436584051974173),(1576,208915598319645),(1577,9445818463007429746864),(1578,9445818460807802511536),(1579,1153024871049330845),(1580,1071983719337287846),(1581,1121506819476553878),(1582,13208377722364716834889),(1585,131403384914083),(1586,1144034160576274525),(1587,109962438058024),(1588,1053942376752324662),(1589,117110337872029),(1591,1044957722989633672),(1592,9408843898519362584720),(1593,1117012562744901725),(1594,8458747761456320805109107349569540),(1595,11437260581316170539046),(1596,139652608213087),(1597,819754099503210553),(1598,1693453527530406009),(1600,1582171564033141253508066162376710),(1601,981902378591313972),(1602,126458199302230),(1603,126458065084500),(1604,22971214034791723016781828),(1605,210563054059570),(1606,38387010757986372278476850),(1607,3456766605433942619774236396823993001365864454),(1609,117661972725812),(1610,117661972774970),(1611,37726237701609613682603340368872850858710633857028),(1613,1878054926186668085),(1614,140754200355017),(1615,11363460092572981370921),(1616,139654956302442),(1617,207996897813956154959459385348),(1618,14429904967),(1619,123875410563966681466545386598760192196612),(1620,139104864895082),(1621,139654620758101),(1624,21103076649220553042591711637287256068),(1625,62266099929281262238433412),(1626,138552827412601),(1627,114912656949447),(1628,2515296122368746694291070814126084),(1629,13577375657532561645641),(1630,11437553315291949621270),(1633,14093884491596361588791),(1634,12212086874558538317828),(1635,1080992566852010065),(1636,1121506270793760822),(1637,15121652085187000624538223610226065412),(1638,13208440772759499759657),(1640,11363739317399145783337),(1641,118210252177591),(1642,14429962423),(1643,9371990951566226677961),(1644,17115392637100354808231985657279463428),(1645,1878059874593038386),(1647,64379764447928394629660708),(1648,127008023060663),(1649,126038375449184045097173033),(1652,119860995498074),(1653,13171227499348166475796),(1655,9445818464107209818285),(1656,4665206772184756009858194104090628),(1657,1085496718383702214),(1658,1085496718316462281),(1662,1603340845535633449),(1664,13355938164155175510058),(1668,9445737372922416595103),(1670,1896069325031907378),(1672,128657222557782),(1675,10920972421984172711972),(1676,7010591510957655007272),(1677,136355146301539),(1678,1333096278779002897),(1680,4685768992811240399326955795775620),(1681,486442641329111076),(1682,15347943297296510533668),(1685,14499523693536048365572),(1686,1071983719337238694),(1687,1085498367583903945),(1689,8855491096657959706676),(1690,8855473082259450224692),(1691,128654940856372),(1692,9150620958301275152491),(1693,927840490963058740),(1695,17613853160288775911932482322849480708),(1698,90069069184355891866329122),(1699,114912791191752),(1700,544968544220520489),(1704,109963243069492),(1705,614080526323379183558149144696),(1708,116559507824680),(1717,208915598377005),(1718,209465488687166),(1719,4686035994707587719221),(1720,208915598368813),(1721,1603350193733214249),(1722,93095405637016389167759401),(1723,118479416146543790858043398),(1724,6369374852115496924540640952549399),(1728,111232391533909935412068392),(1730,855785096552505507),(1732,139102583078998),(1733,10920724722354997215240),(1734,1333096279584350215),(1735,23575750731575332442341382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475975,get4 s2475975 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475975 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115412781311431 0x1b7c3ab868d046a 0x2b5456381db0dba 0x29ec5ed8a370b5a) (w 0x21ec43f881d170e 0x192c2ce861d10fa 0xecc2b183f483b7 0x163436e441788fe)) (q (w 0x105c2d6881f10e2 0x1d5c345872d0fc2 0x208c0a7859d0c3a 0x11fc209803d0dee) (w 0x105e32581db0dea 0xb52390c03d14f9 0x1334024482385e2 0xfd253ec4550faa))) (q (q (w 0xecc53e87dd09ca 0x207453d85ad0dba 0x11fc20b88451086 0x1bd42ce861d0826) (w 0x1a2a1d9c64b03b6 0x216c5c388450b1a 0x76c37a83b30b72 0x76e30e859d0c96)) (q (w 0xece2d182970fe1 0x2f82209c33b1ad5 0x63c50944178352 0x1d963b285ac90b7) (w 0xaba509c44d0091 0x2a4e2d78a7d8d5a 0x210a567c81d0f46 0x297435a4aeb955a)))) (q (q (q (w 0x26da58ec68b14bb 0x1fc43d54b1f89ee 0x2dc61e2840e96df 0xd661ab835900d9) (w 0x2e2e03480670c79 0xc245cdc0cf0571 0x2f5e0cb8b6c9753 0xd5c3778245056d)) (q (w 0x2f76425886886af 0x2fae1ea83cf1429 0x184621486110859 0xce019802d00ca) (w 0x1962ed81db1009 0x1b7a457c5d9115d 0x222c1584c0390de 0xbc01687989117))) (q (q (w 0x302e14782068f33 0x1ad25cecb9d10a1 0x31160ca881b9036 0xb601680311815) (w 0x2e72605c8a11091 0x1d844284c5f8a0a 0x3c293853b0ec3 0x1bda630c0130022)) (q (w 0xb6a636c3691896 0x1bd263fc1c306f2 0x311a648c6510aca 0xc0c15d4c4786ce) (w 0xb9454486b49933 0x1f0c19f4a898362 0x3c62f4cad8e56 0x212462fc0130022))))) (q (q (q (q (w 0x440078bcb195f 0xed421c4cbf8026 0xaec1c482bc9983 0xc418082ba999f) (w 0x1940104cdd805e 0xc3457a871b0d7e 0x202402a8c5f1176 0x4c008800f19ba)) (q (w 0x19665f88c3113a 0x3c29384cf0ec1 0x2bd2267c0130022 0x19442687618e2e) (w 0x19600780110026 0x4400780131739 0xb6185802c9013 0x440078065195d))) (q (q (w 0x1c6458940658026 0xd0439587c2913b 0x2c4e364884c8f87 0x19400780110026) (w 0x3c4ff802098bf 0x337617180130022 0x142440785e30059 0x33740098011001e)) (q (w 0x872016cc5f1132 0x3184016421d8676 0x133c159402d98be 0xa4c35a88591562) (w 0x205a267c2e3032a 0x4400786130da6 0x216453d86dd0026 0x133e26782e30d6a)))) (q (q (q (w 0x33f462fc4550db9 0x53437c4c618c4e 0x2c4a0a6c36b0592 0x4c008800f099e) (w 0x133e32d874a86d7 0x3c016836b1005 0x19444c80130022 0xdae0e885d0805b)) (q (w 0xaf2401c6451461 0xc401688950686 0x1b02016c065005e 0x22ba017c71b0bbe) (w 0xbc010803303b6 0xc3c0098011001e 0x3c0088503101e 0x22ec65f88c30026))) (q (q (w 0x3c0098b9d005a 0x440098b130022 0x1fd2016c065001e 0x176c35f402f8d92) (w 0xce3c081b88063 0x1a4a032c47f0b71 0x12d43f847f5893e 0x9b40e94895853e)) (q (w 0x22be0728ac49133 0x1e6401648bb85ea 0x230e607880e8f33 0x1bda589c56b0df1) (w 0x1a7438e4b9d8caa 0x82607c3a9074a 0x3ac16e4cbf83b6 0x33962b886f899bb)))))) (q (q (q (q (q (w 0x1e62673c56b16f1 0x3c27b885305fa 0x202401680130022 0x4c008800f195e) (w 0x63c14b82b2801f 0xbcc1b88c048023 0xb60c68a148027 0x345c2dd47998326)) (q (w 0x21540164809835e 0xf3c42d402d946e 0x127c5fc485587aa 0xaf418381a090b7) (w 0x10644614a158572 0x2f6c2d6868b0796 0xfc43e887f103a 0xba461c00f008a))) (q (q (w 0xb7c16d884f06c6 0x1bdc1ae80430082 0xbe00788170c8a 0x10e451a82a318e9) (w 0x1d3c3f587950e46 0x95c396807b1402 0x1a340ba8453076a 0x16bc2d685ff1462)) (q (w 0x2ad4556874d17b6 0x1ad458e885910be 0x2de437b814f005e 0x8c2cf86371186) (w 0x191430580350f9a 0x1ad2011c021102e 0xbe171829317ee 0xe9c36182d9070d)))) (q (q (q (w 0xd638c83510d92 0xa3c14681a1056d 0x10c0208085006a 0xc0400783510106) (w 0x1b0c3648386806b 0xd4418083a68f9b 0x21417587cc909f 0x230e007884f0106)) (q (w 0x213c04180850f99 0x10446182d9001e 0x2122427c00f0086 0x20ec0fa8a7f0046) (w 0xd5c3618291056e 0xd4404286ef0d8a 0x8e007884f006a 0x118c2138503101d))) (q (q (w 0x1b40fa88511636 0x9040a0829117ea 0xfc3f982b70572 0x8c0078045010a) (w 0xc04427803506a2 0x161c27a88a08047 0x10402280870d8e 0x7f201ac00f0106)) (q (w 0xd442441f58512 0x8e011870d0e2e 0x1bd201ac1390231 0x14ec61841398ad6) (w 0x1b7462883b70a7a 0x1b21abca7b0fe2 0x3c2a6406d801e 0x15360078a6e884f))))) (q (q (q (q (w 0x18c23f9c00f1555 0x3c5fa4631801e 0x220e0078882909f 0x2d4a022c00f0089) (w 0x3c02148c3801e 0x21e00780868087 0x20a020c00f0081 0x3c46b4083801e)) (q (w 0x216007808491af 0x3482537c00f1965 0x3c5284a7f801e 0x3e007835894a3) (w 0x2d021acc64312c5 0x16d2555c6b51452 0x1aa25a9c02b0052 0x2d425fac719051e))) (q (q (w 0x7142e54b518c4e 0x4946404bf78bae 0x49628e85170292 0x1b540a881350231) (w 0x12f435d41358a4a 0xe1c045868082a3 0x16ac3f846bb84e2 0x188c19c873e98eb)) (q (w 0x29a2640c6dd0dc2 0x94439c4a698bb6 0xb6444c82d68e73 0x2654666898c995f) (w 0x18342ff4cb392da 0x33de14786a099db 0x24b267cc2eb0571 0x10b267dc93503b6)))) (q (q (q (w 0xaca5b8c42b16e2 0x136a67fc5b10d5a 0x2cc0764d03819e 0x1bea682c1030202) (w 0xd6a683c3690ca6 0x2ce2685c3ad06ee 0x19a259cc09f013a 0x28404f860b0c26)) (q (w 0x343e29d8b328cd3 0xf4c3458aeb0b59 0x29ec5e94d13893e 0x34565f7853b1086) (w 0x1cc25e9c53b17a5 0x14cc36e4d1f8ac6 0x184c59788e69a43 0x349e30e8b30965f))) (q (q (w 0x16ba694c6270db9 0x7c416b4d318c26 0x120c3454d3d85ba 0xbcc602447588ea) (w 0x350e1b486f69a83 0xbf435f4d4b8ca6 0x353e2a086e09a9b 0x14de29c85371435)) (q (w 0x2ec15880cf1211 0x35562f28aa89213 0x6942ed81d703f9 0x13c407980cf0d7e) (w 0x136c1f0801f078a 0x1fc030806309ae 0x18e048809f0136 0x24c26abc4f71239))))))) (q (q (q (q (q (q (w 0x6040d24d5b8a0a 0x209a6aec207040a 0x1c5431648278362 0x682316c64b125a) (w 0x14b459b47158302 0xcbc0c482b69abf 0x167c5a285af1ac3 0x174c5f24d638c26)) (q (w 0x24525f2c61d125a 0x1a9c30585df1a1e 0x24b449a871b0d4a 0x27c320864b0c5a) (w 0x1bda050c59d0142 0xd74197862d9766 0x27c04e83ad075e 0x14ec496871b061e))) (q (q (w 0xe1a050c0a103b6 0xeb41d783491496 0x24d438b809f013a 0x1bc403f807d0142) (w 0x2e446ab40a1861e 0x2844928503122a 0x2a9e38d8aa68143 0x158c5c78b890df5)) (q (w 0x231e492891d118e 0x1af4079841b09e1 0x231c35c84db09ae 0x1c5c5aa8a4b121a) (w 0x24b40ed864b126a 0x2443ed8925154e 0x33ea463c0a11232 0x249457a87170e36)))) (q (q (q (w 0x1ea63d482ca924b 0x2d560508bab1231 0x65467e82e119d5 0x2e9c0318293120a) (w 0x135c05d83cb170a 0x27404d891d09b6 0x1fc03e8d3b0122 0x1545f140638102)) (q (w 0x1bc418786bf0bb6 0x20403f807d1a76 0x18c5de86451252 0x2d5449a892d17ca) (w 0x249457a87170e36 0x231c48a80a11232 0x2462031cd5b00ab 0x18e03180919792))) (q (q (w 0x1ad427f8be71231 0x154050c9310a0a 0x24245dc82c8918f 0x26c080810301aa) (w 0x2412164c09f013a 0xa4c164830b1aea 0x24745c28b83121a 0x141427f86e71232)) (q (w 0x154498809d0136 0x1fc03e80631a76 0x283442c8ab10102 0x302202ac8c710ae) (w 0x18e33086f704b6 0x16ba04dc37d1641 0x349a0b9c5a302e6 0x231e1e982c98a76))))) (q (q (q (q (w 0xf92484c2930595 0x1543744915803e 0x24441978b388dd3 0x167451385ac923b) (w 0x1874334892c924b 0x2a4a334c0551272 0x20ba494caad1562 0x34a549c305019e)) (q (w 0x6fc16a4b398036 0x21e448e86de96ab 0x29ec33480551272 0x342c1d746699562) (w 0x27c04e806100be 0x24143348afe923b 0xfdc49a891d0616 0x20403f807d1a76))) (q (q (w 0x2421fbc0551272 0x1ba41fb80918a0a 0x15449c87131262 0x24449843f7925a) (w 0x21bc54c890c8123 0xcd41d286df06fa 0x18402f891106b6 0x15449c809f013a)) (q (w 0xfdc49a861d1262 0x1fc03e80911a76 0x308c050405f8102 0x17c1bb83a5065e) (w 0x15449c809f013a 0x17e1fb89350c3a 0xf2c05d84d91231 0x27fc67e82b30a76)))) (q (q (q (w 0x21643738aad1562 0x24340ca82930142 0xb7c18582f5120a 0x18740488d3b00be) (w 0x1f4040893507ee 0x24e4361893100fe 0x299c39b405f80aa 0x186170819519fa)) (q (w 0x343a03ecaf500bd 0x1c4403e407f8b3a 0x15602a893900be 0x29c202fc7110d71) (w 0x8c40f0407d8352 0xcd436f4081846a 0x33c18282ba8123 0x27e2b28adc813b))) (q (q (w 0xb62050c3351115 0x31da1bbc0e505de 0xdf416a43f786c6 0x5c537466985d6) (w 0x1ba602a8aba8dcf 0x220a39bc0c70171 0x15400a8019002e 0x20123c5c78b120b)) (q (w 0x15400b80150032 0x10a4243842c900b 0x87e133821e921b 0x284a07dc22d01f5) (w 0xbcc63f422d876a 0x24663378bf69223 0x33b248ec5a516c9 0x22b4678492d8b3e)))))) (q (q (q (q (q (w 0x25604a8d8e9263 0x336249ac2e71889 0x1bc400449398076 0x284e152805a8013) (w 0x1e6242ac02910a9 0x1bc402d47998052 0x2a662ce8b3294df 0x19fa55dc1d900b5)) (q (w 0x2f5a33ec67d011a 0x17c4473467f8c2e 0x26152800891cf 0x2aea537c1d914dd) (w 0x30f436e4abb854a 0x1b9e02a86e69667 0x12c1034b6584de 0x28b60af8a2c9707))) (q (q (w 0x10a4215846107c9 0x6400a884c971f 0xb52426c055002e 0x38c2774b918386) (w 0x121422d84ac974f 0x25941ac89609757 0x2ee62ce85ac86b3 0x2f2602a801514a1)) (q (w 0x263a5ebc0b70231 0x65449f4be38c3a 0x2f765ee86dc97cb 0xa6c4aa4be7895e) (w 0x167c4714bf792ae 0x73c17b82d491c7 0x97c23e8b2c9847 0x1f3c37c86f50a2e)))) (q (q (q (w 0x19544444c4594c2 0xce42ca875098ff 0x10e408680bd0b0a 0x1f946958723146a) (w 0x9343ff8a010f22 0xf3c0ba82290936 0x2d1c2d7868b0d1a 0x21cc309859f1a4e)) (q (w 0x1f3c5ed886f103a 0x20cc5188a2f10d2 0x2f629d8b3710e2 0x1bf2114cbaf166d) (w 0xd8c2cac7f110f6 0x1ffe1e988888ea3 0x34fa66cc1c10405 0x70c5904ceb8242))) (q (q (w 0x33c60ed896499db 0xb3267dc05b12ad 0x2822166c3630536 0x12146a34d0b90f6) (w 0xe041bf8d3a9a1f 0x34ee24d868a9a57 0x313269fc1db12d1 0x19544b14d478bc6)) (q (w 0x356e1ff84ec9aaf 0xb725ebc15917ad 0x177451f4d6581d2 0xc3438d8c38947f) (w 0x289443f8b949873 0x1af438b8d3e972b 0x2e5c4b58c3912ca 0x34fe186803112c2))))) (q (q (q (q (w 0x1bee37d8b891811 0x8c4096874b0f81 0xabc15984810296 0xb1c165880903c2) (w 0x1cd43d38c090b7a 0x20644108a39141a 0x6c42ce81950b62 0x28b42e5423185c2)) (q (w 0x1cd602a82d90b9a 0xae23e0c53b166d 0x359e0658a2d8602 0x35a61238245057d) (w 0x15f400b8c711091 0x2a62424c0550afe 0x15f400a4a998c26 0x212602a88490afe))) (q (q (w 0x31c6248849516e5 0x354e02a80191aa5 0x6926b5c2f919a5 0x167c6984d758486) (w 0x1b0c36389d09a63 0x35f609e8b9a9af7 0x1542a4854500d9 0x2e0617c8b809aff)) (q (w 0xaba6c1c4010b9d 0x361e0cb8a370472 0x1b26c7c2391959 0x154213406d80aa) (w 0x153602a854c884f 0x18c23f9c0550fe5 0x154427463180aa 0x6602a8018909f)))) (q (q (q (w 0x5a00ac0550029 0x15453f401780aa 0x294602a8a5094ff 0x136a007c055001d) (w 0xaec63d4055818e 0x2a545964d9185be 0xdc416a4b2d8dee 0x36562198a1c9b27)) (q (w 0xd161a3834500d9 0x1d2c50085371901 0x169c37c8a950ae2 0x298439d885914f6) (w 0x1d2c640434790ae 0x14de1b385a7107e 0xd1c29b8651143d 0x215c53d8a610e76))) (q (q (w 0xc64300434790b2 0x21f443d874d0ef6 0x169e0cd82b68a6f 0x1cc632a87311695) (w 0x21e241fc1cf05a9 0x71c04d4a1f94ce 0x32060df804294cf 0x365e2f282fb0d7d)) (q (w 0x1b26ccc0cd00d9 0x9226cdc34f069a 0xb626cec69d0d32 0x32c15c4d9f838e) (w 0x368e2eb8bf49b43 0xa42267c65d099d 0x2af42cd4da584c2 0x19e433d8bc8957b)))))))) (q (q (q (q (q (q (q (w 0x36a612082909b4f 0x1e2e2e581cf0f15 0x13d26d5ca7b184d 0x214a6d6c1cf14fe) (w 0x214e00c8015002e 0x101c20480150089 0x19b43378bc89b5f 0x19dc33a8bc89b63)) (q (w 0x36ce00b8dae8cef 0xbac1bc8bc905b1 0x8826dac37b0dd2 0x6441d42218512) (w 0x98c352483b802a 0x175c39a8d409b6f 0x17426dcc1c705e6 0xde46d94dbb880e))) (q (q (w 0xb726d9c40906f6 0x33726dec0eb06f6 0x36ec0204dbf870a 0x36fc16e8d651b4e) (w 0x36ee20380449acb 0x7f233cc6791b05 0x70c16d4d838506 0x370619a8c409b7f)) (q (w 0xb6e07282f505b5 0xcd4048880d0649 0x359427581ca901b 0x1c1448281cf05ba) (w 0x1c1e2bf857d0e0e 0x29242bf857d1791 0x4246534d65940e 0x1ec3e5836e994f)))) (q (q (q (w 0x370e0718bc886df 0x366a6e2c19f057d 0x66c66c4dc788ce 0x1b46cd8da099b3) (w 0x372622d83c89b43 0x8126e5c2f5074d 0x20ea6e6c28f0bae 0xd84500483b802e)) (q (w 0x297c35a435f86be 0x1ac1ad4a5f9812 0x2d044de4dcf80d2 0x1dcc4d84dd1937e) (w 0x27826e9c9b7135e 0x37564f389ef0ee6 0x27c26ebc305056d 0x236c2da4dd98aee))) (q (q (w 0x37763228bbc9bb7 0x1be46efcadb0b59 0xf061e089ec9bc3 0x378e43e881d0b69) (w 0xa241244de58df2 0x37a62cf89349bcf 0x27126f5c5631381 0x1cc44ec4b1f963e)) (q (w 0x2c7a6f6c9ef13c2 0x2b6c5b14de19bc2 0x270c4f0860d0b5a 0x26826f7c9e713de) (w 0x27726f8c9d507de 0x37ce4f489d50e62 0x27844ec8b9518b9 0x26fa6fac9ef1386))))) (q (q (q (q (w 0x26ea6fbc9e90ac6 0x37ee0ed8df98ac6 0x37f64f785631385 0x25ec32a81b10df5) (w 0x27a44ea89dd129a 0x8c614982309bff 0x27744df8df118fd 0x31fe46d89e913aa)) (q (w 0x276c4768aeb17dd 0x1dd25f7c9a713c6 0x236c63f8bef1bbe 0x37d44f34ddf964a) (w 0xc1c2d34df1934a 0x37d66ef8df08b4f 0x25aa700c1b10e61 0x27b44a988fd126a))) (q (q (w 0x20742d84e0393de 0x34e669c89de9c0b 0x27ac5ce8adb11cd 0x24d2703c9df13ae) (w 0xc045cd4e098c26 0xe4c1c886a49c17 0x277c47189ea8723 0x383e4f98e069c1b)) (q (w 0x38464d384fd1389 0x239c4b181951295 0x21f437c4e138b62 0x38545928e049c2b) (w 0x38566ec85249c0b 0x7c1f280690232 0x1b540458b290036 0x37bc46d8de09c2f)))) (q (q (q (w 0x149459285590aee 0x378636686d10d8e 0x46470b85df0bb2 0xf9459483e300d2) (w 0x7c00d835d0796 0x13b270bc6d50116 0xbac15b4e198836 0x2a2270ecd9b1c37)) (q (w 0x25fc4ec86430b4a 0x27ac4f389e112a2 0x38862d285ba9c3f 0x3fc080813b01a5) (w 0x258c62e89589c47 0x182712c96112ba 0x33f449f4e27866a 0x2782714c8db0122))) (q (q (w 0xa545734e2b9682 0x38b646d85ac95cf 0x38b4715ce2b13cd 0x383e70783c09c5b) (w 0x255c4ca8be51c09 0x1c6c35e4e2f80b6 0x383c6fa83911c63 0x15642bb849518e2)) (q (w 0x46429286d10d8e 0xf84034845d08c2 0x7c00d835d0796 0x1b5404686cd070e) (w 0x8840fe4e0f8116 0x13f44e04221830e 0x264a719c9f31346 0x2e547124e3580b6)))))) (q (q (q (q (q (w 0x25844ae896b12ca 0x4de09b81189c4b 0x2dcc638848f0a49 0x3440ce806c891f) (w 0x13fc4c34c719c3a 0x1b1c1e08e0700b6 0x366271cc5e31c6f 0x6fc17982210332)) (q (w 0x366671c85e88443 0x262c71dc1db131d 0x38d471ec05b132a 0x8846cc85df1c7f) (w 0x31c436384ed0443 0x15dc1104d9989b6 0x4dc2478c711b32 0x22c00d86c709b6))) (q (q (w 0x38244c64221811a 0x123e0048993127e 0x2341c3835d0441 0x106c1ef86d10116) (w 0x385c3668e0f0842 0x61a110c3cb0daa 0x366600b86e904d2 0x383e0b1815b0a49)) (q (w 0x7c1f14d999b32 0x66c55985e89c2f 0x390461681a69c83 0x1c0c2bc86a50396) (w 0x149400b826304e2 0x27b22bcc01b0232 0x298442f86f90d6a 0x27b2381c819103e)))) (q (q (q (w 0x1be40c54e079c0e 0x16c440c8a611c83 0x39167038e438ab2 0x3912723cb250312) (w 0x72c7234e45964a 0x1f044f14e47802e 0x1dd4724c9ef136e 0x206440f8a6110e2)) (q (w 0x17942ef8dff0b62 0x72c59283791c8e 0x9c40c4835d0d8e 0x1be26ffc559002e) (w 0x15e46ff4ad795ae 0x6c08c85250da2 0x383c0348d9900d6 0x7c1e583e51652))) (q (q (w 0x88470b841f0836 0x37dc3258df88af3 0x26426ffc6f90dee 0x285a707c05b18fa) (w 0x23b40d888191472 0x276c4f189e91302 0x333250bc95313de 0x6247214e179712)) (q (w 0x278430689e69c87 0x20747164e4791b6 0x392e37c8e2d90fa 0x15e2726cb25142e) (w 0x62452345798daa 0x69c1c78e0a948f 0x98c13885d70d4a 0x25ac19a802e9c9f))))) (q (q (q (q (w 0x2f3c4f6898113de 0x1dcc4f34e518d8e 0x21f440e8ddb13c2 0x7dc16c8e510df2) (w 0xd7472785ef0336 0x393e363818904da 0x393c2ed80cf034d 0x72c20584eb09b6)) (q (w 0x366408c85250ab2 0xf84034806b08c2 0x15e400f801b0796 0x111436682710112) (w 0x106c0e54e4f8442 0x3942727c2711c9e 0x17b40cd837915ae 0x6242ac8b2506ba))) (q (q (w 0xcbc5d4896a9ca7 0x207c4388b450122 0x278c4f78d310c26 0x38140c486c7179e) (w 0x394c0c4855906ba 0x1a408c85251b32 0x7c00d83cb07c2 0x111436680890af2)) (q (w 0x136a5e7ce4f0442 0x39426ccc525026e 0x381656b8379019e 0xd740c48559164a) (w 0xb8c5554e5189b6 0x394e4f189e91302 0x393c36683cb1ca1 0x6c11084451b32)))) (q (q (q (w 0x2241368269030e 0xde450b4e518af2 0x2c941ae8ad69cab 0x177c3638e550ab2) (w 0x61c0c48e510bca 0x11147278bcf1b32 0x15e4110801b0796 0x1b34134826d0112)) (q (w 0x1b4422245798da2 0x2b5e0b1815b0a4a 0x88456b8579002d 0xf141f142218daa) (w 0x13ec4d745798836 0xe3c23086a4979f 0x366613182711b36 0xada727c5791441))) (q (q (w 0x107c1c88e439c86 0x2c941ae83cb0bda 0x394417f8e429ca3 0x1b1c1ae83cb1c0e) (w 0x9b413885d1164a 0x36666cc86cd0af2 0x390e20f846107cd 0x22126cccd991c9d)) (q (w 0x39461f183e7003a 0x26ba72bc8ed13dd 0x38da72cc99f0a0e 0x149472885e309da) (w 0x1b342bc8b290796 0x396e366818a9c6f 0x396272ec5051369 0x397470788e70bc6))))))) (q (q (q (q (q (q (w 0x1be443e881d1546 0xde471b85591cb6 0xd741e58e071b32 0x9c42e886cd0112) (w 0x3666363857904da 0x38de1ae8e451441 0x1be2722c1db13c9 0x396c5308dff182e)) (q (w 0x7f416f86b510ae 0x10847038e370312 0xf2c6cc85e70bd2 0x1744366826306ba) (w 0x1b1c2bc826d04e2 0x276c47e807e9b33 0x38de4db89a713de 0x98c721871b0d49))) (q (q (w 0x1b7a72ccd9904e2 0x2cfc4f34e5b91b6 0x37ec6fb4e5f93c2 0x285c730cb251bde) (w 0x39442f284ed1c9a 0x15e459483cb0a4a 0x2c947258e369cc7 0x156472685e51c6f)) (q (w 0x39641bc83cb1cc6 0x1b3436385d11b32 0x9c4044857906ba 0x2d409b4d9984da) (w 0x27b4729896a826f 0x271427d89ec9c97 0x277c59f89e49ca7 0x21f440e8dd109f6)))) (q (q (q (w 0x1a9259fce530df2 0x175471c4e598e32 0x230c59f8e398d9a 0xf8c42888170b3e) (w 0x376400c80151b6a 0xe1c2ac835d0796 0x38ba40bc6cd02c6 0x1a940d0838b056e)) (q (w 0xd7438d85e10ba6 0x167c463485185ee 0x278c4d389ef13d2 0x167c6f748c7936e) (w 0xadc67d4b3f93c2 0x29ec7148e5b065e 0x21f443d81a1103a 0x2cfc71b86f90bb6))) (q (q (w 0x15dc24a8851118e 0xf8c1f3801900d6 0x1564721835d0796 0xe1c110881705ee) (w 0x1b34594852502c6 0x37845e448519b32 0x177c2ec85e5195e 0xe1c40b82f710a2)) (q (w 0xd741e5852502c6 0x1b346cc8b290442 0x21461758866902f 0x6400a888507c9) (w 0x37862828984910b 0x19f2714c5231441 0x125c71485df0bb2 0x56c2918e51110a))))) (q (q (q (q (w 0x15e459486cd102e 0x148e3638d991c86 0x21f455186b51c19 0x1c0e3818e570df2) (w 0x269c40c8a3918b9 0x27a472b89c513b6 0x32ac4db481793c6 0x8600a8020910b)) (q (w 0x235a1b5c5db06d5 0x68c1244d999186 0x148e36a85228347 0x383620f84610955) (w 0x26344c88aab131d 0x278432a89d89c53 0x255c3098de89c5f 0x26344c98991127e))) (q (q (w 0xf142054de980b6 0x149409b84da8817 0x23404484451cc7 0x22c56b4e658a46) (w 0x399e16f870295af 0x112205c41b0815 0x13b45e480e9080a 0x39ae1bc8e6989de)) (q (w 0x10c404380c91c71 0x4dc2928445078e 0xd7473584db0796 0x1c6c5254e6b95ae) (w 0x13c2735ce6b1cdb 0x38cc2bb8daf1792 0x230a6d7c5d30baa 0x39be2bb8019002a)))) (q (q (q (w 0x39c6681848f1121 0xf0470389f30bc6 0x36bc7378e6d164a 0xd741e583791cd6) (w 0x1b342918ad70442 0x1140648de89b5f 0x175c26d85d1078a 0x7f40c48e049bd3)) (q (w 0x2b7c2f684f101e2 0x9b4046835d0796 0x212702cb2504c6 0x106c1ed84f10166) (w 0x37a426d8e051cd7 0x2342c4826d04e2 0x1c6c2ac8ad7070e 0x399470683910d4a))) (q (q (w 0xe1c046827104c6 0x148c56b82211b5e 0xb8c4b54daf8d9a 0x355c4b04de99302) (w 0xde456b8e689aaf 0xbac02d8e289c0b 0x158c3b94e7385be 0x39d64c68987131e)) (q (w 0x1774739886d00b5 0x11141e38431010e 0xf0473a8e630796 0x10c47314e778796) (w 0x2b5c7028e770bb2 0xf047168dfe9c0b 0x2cc6574dff964a 0x10c404385e51c5b)))))) (q (q (q (q (q (w 0x398c26d8445078e 0x38147348dff05ee 0xde456b835d0796 0x38161bc8e6e888b) (w 0x39d42ee8d0300b5 0x39a66ff83c11c66 0x16c5f2cbe512ad 0x20742da8189056e)) (q (w 0x176c70886f910fa 0x39be723835d0bb2 0xf6c2f28e2d11ad 0x292c1c78e6f1bea) (w 0xf2c73482f709b6 0x2b5c702855906ba 0x14244f64445888a 0x3dc26d48d7934e))) (q (q (w 0x62419781fd075e 0x29ec7338ddb1cb6 0x1be443e887b103a 0x9b41ae85ef11ae) (w 0x375438e838704c6 0xf6c02a80849bb7 0x11141c383cb1bb6 0x36ea02ac55915ae)) (q (w 0x4dc2e884eb0e6e 0x2fbc4f4473789b6 0x6246f28bef93de 0xc3427880f103fa) (w 0xf2c39b85eb15be 0x9b435d8e4706ba 0x162426d855904c6 0x136c7358387011a)))) (q (q (q (w 0xe1c046858900aa 0xe1c7328ad7088a 0x8843668daf088a 0x156363852315ae) (w 0x1bf2110c3db1c65 0x1b5402a44458caa 0x148e5c4891c80ab 0x1cde4c3800912b9)) (q (w 0x278c4f48dc112d5 0x36be537895095af 0x117415d81370a49 0x25aa6e0ce1d05d6) (w 0x36bc4c94d339a66 0x27b4537894e9b5f 0x1a044824ddb9322 0x262c659893e920b))) (q (q (w 0x265456b89ee9967 0x203614a880c95af 0x269c4f48d1513b5 0x34564f189ef136e) (w 0x25fc4ec8ccd12a1 0x37a435a4de593c2 0x39144eb4df593da 0x152702c9ed13d6)) (q (w 0x1b7472f40558da2 0x27aa70ecaad14f6 0x38b64da89c309f6 0x391c598cb251661) (w 0x28e41bc8de49c8b 0x39144f78e5f1032 0x2c9472785df0bca 0x149c138826d0ba2))))) (q (q (q (q (w 0xf9c2bc83cb0d9a 0x26f2727c05508ce 0x2cc430989af09f6 0x39962ea835d1c0e) (w 0x174400c837b03a1 0x395c37b8641092e 0x21a42ee881d14c2 0x391c36e8b3110de)) (q (w 0x38b400f835d1cca 0x399627686cd0a4e 0x37be5928e451bdd 0x3994733c5df0bb2) (w 0x1b3429384ed1c9e 0x15e47218b1b07ce 0xf2c02a84671652 0x1c0c16f81029c9f))) (q (q (w 0xd742ab8141027e 0x2bf44ec45578ab2 0x2c9472289e71cbe 0x177c2f285d91caa) (w 0x1564293835d0aae 0x37642bb8e668aaf 0x393c0b185570032 0x2c6c29383cb0d9a)) (q (w 0x15423383e70842 0x2bf638b8a4a8aaf 0x27922abc6c70aad 0x38726ecc9eb1a4e) (w 0x1b7465a4e1d9c8e 0x37642d6881f10e2 0x17445924e459c8e 0x395604683869c9f)))) (q (q (q (w 0x33bc1c883971a09 0x366c7054e659c8a 0xde47278e649ccf 0x393e13682710112) (w 0x2241cb83931a09 0x1084727837915ea 0x151c29383cb07c2 0x119c50784ed1afe)) (q (w 0x1542ab808d1c1a 0x393e38d8cee8727 0x2cc67238b311be1 0xf6c2e88e331c9e) (w 0x9c41368e0d0726 0x35fc29383cb011a 0x155c36684ed0a8e 0xe4e02a8467141e))) (q (q (w 0x383650784ed1c65 0x33e2727c05508ce 0xd741e58e391b36 0xe4415c4e3988ce) (w 0x38e41c3808b0d0a 0x381c24788911b36 0xd742ea85e3164a 0x151c1e0839309aa)) (q (w 0x119c50784ed0796 0x393c20f86cd00aa 0x39cc15c43918aae 0x17440ce80429c73) (w 0x57c0ad8ccf0172 0x366c71c83870d76 0x37fc73a85dd00b6 0xf0472783db0722))))))))) (q (q (q (q (q (q (q (q (w 0x35fc26a835d0796 0x155c36684ed0a8e 0xe4c02a8467141e 0x263459789928723) (w 0xe240d14b2f80b6 0xa3438d86bd1566 0x68a1c4c2230bc2 0x292c4288395071e)) (q (w 0xe5435d836a872b 0xe2459882230bb6 0x149c1e583e1003e 0x13b42a38d7f09aa) (w 0x119c50785570d9a 0xe261c8839300aa 0xc0c1c9cd9b0571 0xe242f285d9165e))) (q (q (w 0x119c29383cb0722 0x1542ab854709aa 0x9c46db43898d9a 0x15428f838884e3) (w 0xe2650784ec80ab 0xaea02ac6d100a9 0x22c72a439185de 0x26dc004895a872b)) (q (w 0x14244d24557930a 0x2cc602d89948d77 0x2f22667c7111565 0x2ab46e84db78aee) (w 0xf826e8c8590ac6 0x2ed44f74e398bc6 0x14244b74bb593d2 0x277c2cf8dd89c9f)))) (q (q (q (w 0x9a413182489bb3 0x39562ef83e084d3 0x36de2768db709e1 0x277202ac6d500a9) (w 0x274a732c9d50caa 0x3996732864b0c8a 0x277c0c48d910d69 0x1a92734c8e70b62)) (q (w 0x6544b44e6b850e 0x13d42e382dc9cdf 0x1a4233852517ae 0x34f421883e10bda) (w 0x10c4233852517ae 0x39ce70c83e100d2 0x26444be83631c0d 0x14945eb84ee9c0f))) (q (q (w 0x27c273cc4671cef 0x44c00a4e7b9a06 0x17140e78043092e 0x7c42f68bff0b8e) (w 0x11845eb82dd05ae 0x10c41f0852500d2 0x7c670c89f08227 0x32402042dd87c6)) (q (w 0x2642064ca7718e2 0x123e448805b091e 0xf7c26d8b250192 0x44c1e085d50bc6) (w 0x237a064c2dd1ce6 0x2632089c97918d2 0x13bc719449791c6 0x171e292806917ae))))) (q (q (q (q (w 0x27844bf86551411 0xf82471c99313b2 0x381a2e3c4310b8e 0x386459283c11ce2) (w 0x3242e385d50bc6 0x1b3402a83cb05ba 0x2c94733848e8193 0x38e427685d50782)) (q (w 0x119c58d8a0f07c2 0x2cda064c6cd0192 0x278c4f78e5713fa 0x44c1b1849685bb) (w 0x264c1b1897e892f 0x31c628489828b8f 0x340c71cc05b1322 0x38ca738c3e30a3e))) (q (q (w 0x125c37c4e739ad6 0x215c5568a6111c6 0x373c6074e7d90b2 0x136c68184f101de) (w 0x381c73e86b505be 0x38cc2bb840d1ce6 0xf8c46b8e710bae 0x147c2ac83cb07c2)) (q (w 0xf0473d848e9ce3 0x123e592851f13f2 0x27b47018d030315 0x21f440e8e689c07) (w 0xe7435286410dea 0x156408182b90742 0xe7635a82df164a 0x44c47382e51295)))) (q (q (q (w 0x2d141b189789cd3 0x28e443886f91966 0x39a440c881f14c2 0xe740778c0f065e) (w 0x27c416f8e5d09e2 0x39f470786b51a06 0x2c942478e031c0e 0x106c20f85d50bc6)) (q (w 0xf2c28f8e710842 0x1b34064855900aa 0x2f246c288c28193 0x15dc2bd84f11166) (w 0x21645568496891f 0x361638186b50b8e 0x1a0c701cadb11bd 0x277c4f5897d0c26))) (q (q (w 0x2f2416b4e0f9322 0x32636380c89cd3 0xb5402081c91791 0x2d9c5fb41c985ae) (w 0x295e52b86b496cf 0x230a508c3631421 0xca25fbc4f10166 0xb9c52b4e71866a)) (q (w 0x24fc5f289571316 0x32252bc05b1322 0x385400b40c98da2 0x220c08c81cb1c2b) (w 0x207424b8e569ce7 0x375438186df10de 0x21444f88e190ab2 0x219c15e82df065e)))))) (q (q (q (q (q (w 0x17bc72383cb0342 0x15ec70c470380d6 0x6c7398e7b93e2 0x1a45948b1b0e06) (w 0x17a42f7841b07ca 0x39ec09b8e149ce7 0x2ca458d88830396 0x2fdc4f84e158836)) (q (w 0x17a47398e150036 0x38a270ac5ef0836 0x7346ed805b1b22 0x39d2714c88301a6) (w 0x3642739c3c100b6 0x392c6ed8d8517ee 0x3864278855901d2 0xf2c714801b1ce6))) (q (q (w 0x106c2e8871500d2 0xf9403585e90bde 0x7c42f74e159c2a 0x22146f186f49c53) (w 0x391c6cc81870312 0x1c0a6ccc3cb0ab2 0x13c46cc801b0166 0x1a04044826b0b12)) (q (w 0x17bc20d8e29092a 0x38542e2864107ca 0x37c02047038bd2 0x15dc4828c631b33) (w 0x106c70c84f10af6 0x1cda6f1c5e90bde 0x376c2ab8e5309f6 0x385438181a71bc6)))) (q (q (q (w 0x220a2abc3e500d6 0x374435a470396e6 0x36445b9cd851107 0xf046058703033a) (w 0xb445b947039bb2 0x1c0c43680b905be 0x2e66ec83c10ba2 0x6740c3823f0579)) (q (w 0xb7c4418aae847f 0x19042e2823f10ce 0x35fc2908dd90172 0xf04681852709aa) (w 0x106c2f483cb1c32 0x340a05cc5570bde 0x2e62ab80b90a3e 0x90c07980ef181d))) (q (q (w 0x2fdc0e58c63034e 0x15dc28f8bc909b6 0x39cc70c84f10af6 0x17bc20d85e90796) (w 0x15436680b90aae 0x141470340b98192 0x3ce2ac8dd3110a 0x3cc179848f13e1)) (q (w 0x76c4d640f39442 0xf2c07941a79362 0x1b341f185dd0af2 0x1a040e085d081e7) (w 0x22c044840b0106 0x136c73184ef016a 0x3cc2928bd70a4a 0x1a436685e70862))))) (q (q (q (q (w 0x39469e40b587c2 0x373c14183a68397 0x383c6c282df1a06 0x15ec2bb89050396) (w 0x125a0e5c5590e3a 0x72c719423f95b6 0xf8405a88d70bce 0x2d607986cd0796)) (q (w 0x34f459080b31901 0xb460ed897a8397 0xd8c0e589770b8e 0x72e6ff83c11cea) (w 0x1b40cc8217030d 0x2cc52881bd019a 0x13c42bd857717ee 0xf7c26d81cb09da))) (q (q (w 0xf2c05a841b0bba 0xada05ac0f30d9a 0x21ec60c40f3833e 0x2c947328e451c3a) (w 0xb7450783e10bba 0x1b3405a852708ce 0x32402a83cb0172 0x19ec0e285d0816b)) (q (w 0x3264fe80908173 0x72e4c78bc712c9 0x61a10bc30b01fd 0x32fc41d440b8332) (w 0x106e4268805002e 0x106a0bec17d1769 0x6640fe441b802a 0x262c3418976891f)))) (q (q (q (w 0x25ec341898e8a43 0x26d22abc5210c96 0x1b4405a41a7834e 0x25e43b9897a816b) (w 0x2ce05980408b8b 0x25f233dc8810d69 0x1b1c05a47038536 0xc9412b8212816b)) (q (w 0x8cc34548818652 0x52408842338d26 0x24162b189869107 0x284614d82e51421) (w 0x263a510c0cd09b5 0x155c37a4a5196f2 0x2b6e0ac85248aaf 0x2b6a5b9cdeb13d9))) (q (q (w 0x14ec4c24adb82c2 0x2dc0204bb59326 0x26340048962816f 0x263c004896497af) (w 0x23e4528898c97ef 0x302e307868c94a3 0x30664c5809112c1 0x25e2631c5051359)) (q (w 0x28464c6894b1422 0x238e6f28b8911c5 0x32064d6853b13b1 0x30ec4cc85031351) (w 0x30ee30e8e269353 0x207453087751cad 0x37cc72d886f10d2 0x156419786d1167e))))))) (q (q (q (q (q (q (w 0x1c546e08cd3056e 0x2a1c4118adb0352 0x2ca61818b290796 0x27a44db859d0591) (w 0x32ca164c9ef13b6 0x2e1c53081131412 0x32fe4378869103a 0x242c46a85651961)) (q (w 0x282447c86f7112e 0xcdc2d6881914c2 0x396c36e8bb50262 0x2c944718e65197e) (w 0x1ac59486d11c8e 0x1541e582c90892 0x177c1f28b1b0d9a 0x2d41f185d90bca))) (q (q (w 0x177c2f285d91c7e 0xf8e36680b507c6 0x254c4b58c3b1301 0x23e64ca89ef13d2) (w 0x2f5a58dc81d11bd 0x23e4594ca511c06 0x32fe68183e29877 0x21404380830835)) (q (w 0x13546bf82bf033a 0xc0c6cd886d197e 0xf7c05a85e50d9a 0x2d42f28e3f07c6) (w 0x119c681486d8d9a 0x37ec6ef4cbf87c2 0x2fbe5f78df118fe 0x13c46c8c0ef0749)))) (q (q (q (w 0x15dc20d840d0506 0x1b445f78e770af6 0x373c2f5830d09b6 0xf840348467197e) (w 0x1541e5886d0862 0x103605a83e30d9a 0x1034436c71b15e9 0x19144c6440d816a)) (q (w 0x44c24b86f71802 0x21a440e8a610f6a 0xe9419786df10de 0x4d408280890522) (w 0x15646fb85251cc6 0x396c6b085b48227 0x21f443d881d14f6 0x176465f413594a2))) (q (q (w 0xb540e680b2892f 0x2ca265fc2f705ae 0x44c4c94d618ab2 0x23e4723805b1652) (w 0x44c6b08e768227 0x32fc47c830f018e 0x125c26d86d11c8e 0xf84034806b08ce)) (q (w 0x17642e985db0862 0x1541e583e3081a 0x26ea089c6cd016a 0x1b1c08943e389ee) (w 0x26b427d89ba8227 0x10c60318a1c881b 0x396a24bcb5b11cd 0xd0c70548f994f6))))) (q (q (q (q (w 0x2d6e36a81129653 0x32fe4f3864513dd 0x2eba6b0ce6f12a1 0x86c0c34dc19cca) (w 0x124424a85d0830f 0x2de43228a8a9ba3 0x37662bb8e329517 0x377e4ef849713d5)) (q (w 0x378e03683df13e1 0x37ae33987131cd5 0x27ba6f8ce650de9 0x252a6fbc9e3092e) (w 0x397a6fdc9490caa 0x21ec40e8a7b1cb6 0x37dc73286f510fa 0x2e545764df7964a))) (q (q (w 0x267c4de89dd1cca 0x26c26ffc9d313c6 0x12543524e0389ee 0x125c4b14e078912) (w 0x14ec5d8449792d2 0x27943b888de9c2b 0x277c4f2860d13be 0x256c0ca89429c3b)) (q (w 0x167c3228d129c4f 0x235c6c28e0e9c53 0xa3c1d282df05e6 0xbac71c4e458bda) (w 0x392e46b82df1b0a 0xbac46f8a1f12cd 0x277c4a78e0f0c26 0x235c725899113d6)))) (q (q (q (w 0x303c16f8e450bae 0x178c1808a56943f 0x15646078a1f0baa 0x25e43988976943f) (w 0x125c0fe82e30352 0x3bc722832f1aea 0x136c2788d0301e2 0x33b47078d8505be)) (q (w 0x38cc2bb857b0032 0xf1400f85ed051e 0x1b4436688d70ab2 0x399c71c44978796) (w 0x1b341ee84970bae 0x303e2828c3e892f 0x15ec00c8ced1c1e 0x15642f68e331bb2))) (q (q (w 0x30fe36886cd11ae 0x141463382e512e1 0x17440e78e0f1b0a 0x15dc2bd80190cde) (w 0x125c61f85d71c66 0x1b3446b8559078a 0x1b5402a83cb0da2 0x3bc1ce449796b6)) (q (w 0x156470788e31cfa 0x287c4fc888514ae 0x1546cd89f109e2 0xf6420f8421078a) (w 0x17542f18a5707b6 0x125c1e586cd0da2 0xb521cec6d516b6 0xcbc72d441f85de)))))) (q (q (q (q (q (w 0x21ec16f8a7b074e 0xf2c70e86f5155e 0x7142e8864104ca 0x38cc2bb857b0032) (w 0xf142f385ef11ae 0x1c741e585591baa 0x22142828e1c84cb 0x9941ed85591ba6)) (q (w 0xf2c36686d1073a 0x9963638b5b00aa 0x39421cec6131319 0x38ca210c13709b6) (w 0x14942108adb14ea 0x10861e386d5078a 0x99421083db03e1 0x167c4f0426596b6))) (q (q (w 0x24fc700896c8843 0x1b4402d898d1316 0x1bc435e8a4b0606 0xc0c59844978ab2) (w 0x1c6c24b86cd0d7a 0x1b5413285d30bc2 0x235e1978df6892f 0x20747238b250b59)) (q (w 0x285c1e58df110fa 0xf1400f83cb06d6 0x287e2ed8bee942f 0x295e4d085031361) (w 0x27844d28e291369 0x361629d8970987f 0x2e426e9c5e51351 0x12543404b9185f6)))) (q (q (q (w 0x36de2bd8db69bab 0x2f5c5fb8ddd1305 0x391c598805b0e6e 0x287c6db8d030e6f) (w 0xf141e583db1b6e 0x15dc2bd80189663 0x74c4118e3c9b6f 0x7c50b89a90bb2)) (q (w 0x374c411c3cb167e 0x15646ea8b311b6e 0x2cc67238c3a942f 0x2cfe27880e51a06) (w 0x235c18682831b21 0x136c2788b3f0bb6 0x15641e283cb0b12 0x235e50b8089011a))) (q (q (w 0x2cfe7238c3f13cd 0x308c59883030269 0x17ac4638b3f1c8e 0x8fe11f8df0826b) (w 0x2cc64638b3f1c6e 0xf2c09a85db1722 0x393411f88e2826b 0x176427882c901ca)) (q (w 0x235c2c481350bca 0xf2c50b808d0112 0x1b4413283c500aa 0x1b5424b855916b6) (w 0xbdc16b41358d9a 0x22456d868106d6 0x8fe2f58e630116 0x4dc01a80671429))))) (q (q (q (q (w 0x287c11f40358232 0xf141e583db09da 0xf1c366801f0daa 0x2a1c1b5411990da) (w 0x2cc209bc5eb0e6e 0x4dc2ed8d3d1cc2 0x22456d868114ea 0xf2c72888c70116)) (q (w 0x22441141378d9a 0xb2471f8e61006a 0x17942ec8e190cfa 0x1b344368119026e) (w 0x1b1c09a85250daa 0xf1c1e282650da2 0xf2c5ad801d003e 0x15628f803580aa))) (q (q (w 0x27ac4c883351bbd 0xb94727411992ce 0x1adc1d2413598ce 0x6c46f941378756) (w 0x8fe4a689d512f6 0xf9a132c5df07cd 0x88405a42c98bb2 0x10427940b58daa)) (q (w 0x14244cf436b808a 0x119c1c480b4878f 0x219a05ac03500aa 0x1b5459783898612) (w 0x178472a801f0da2 0x135423385270796 0x2d605a80350a8e 0x1b5408983db17dd)))) (q (q (q (w 0x2d450784ed0da2 0x151c02a84670796 0x277a05ac6cd006a 0x265a24bc9bd179e) (w 0x2cd4734451f893e 0xf9c02a81f08cfb 0x2d401a81f188ce 0x1b442938dee8d03)) (q (w 0x1a0470c82650796 0x2d401a846707ce 0x2d636386cd00aa 0x1b74132cb1b10dd) (w 0x17547238e2d092e 0x13b411083cb07ce 0x1b4436a8113078a 0x15401a84670a4e))) (q (q (w 0x151c0f84113816a 0x1cda089c0350226 0x1b3436886d50712 0x13542a384ed003e) (w 0x176c1648a0f07c2 0x2d408985d90ba6 0xd601a846700aa 0x1564eb891d13bd)) (q (w 0x44e3a5879704f9 0x354a0f8c33b0dc1 0xc046d04221802a 0xe2653d8c408593) (w 0xf221e2c3e91741 0x2bec37b43e187f6 0x125e25286a487cf 0x9ca340c6710e11)))))))) (q (q (q (q (q (q (q (w 0x24f239bc673050e 0x284432a8a091576 0x208c55d89489047 0x2554666893a9047) (w 0x32cc411896312c2 0x217c42b8a2514c2 0x1f946bb482398fa 0xcd414a832291af)) (q (w 0x256c171897091c7 0x2564171896e941f 0x1ad450ac5091423 0x21145c3891c942f) (w 0x26fa23ac47508fe 0x374020427784ee 0x2a1e419887e943f 0x2b6e4c78a0912f5))) (q (q (w 0x2bee4ee8cc70d15 0x2c6e4c586551319 0x25fa597c505135d 0xfec022485b90b6) (w 0x21ec29b83889663 0x14de0ca8d308713 0x137a411c6d51045 0x389c5f28319098e)) (q (w 0x34c459b8b450c02 0x29ec3a686131c26 0xb7c5f04319955a 0x2d2c35a8b9d0352) (w 0x131e412885910f6 0x2c9432a86d50632 0x38244b043199046 0x2c9418c88239292)))) (q (q (q (w 0x2aec3e44319965e 0x2aee5ce847f029e 0x24725adc3e9182d 0x1954412887b1836) (w 0x1740398cc09723 0x8b43e987d90fc6 0x28bc22a82350262 0x34c456a8b37168a)) (q (w 0x2ab453d874d1c26 0x251449a895c979f 0x2e4448e86f509ca 0x184c5e7882510f6) (w 0x2c94208850d0caa 0x208e59288230986 0x2ac443c86d51319 0x252c17386b510b2))) (q (q (w 0x17b418c882312c6 0x298455d891c8633 0x215c0d781b1144a 0x1ad45578a5f10be) (w 0x2544717896905ce 0x23ec49989d913c2 0x2d218cc6c70632 0x28aa411cd9b08d2)) (q (w 0xa8c18d89390772 0x139c1dd83f490f3 0x21e43f844e788fe 0x1f2c3ef836d09ce) (w 0x6bc01d807b0e9e 0x53c23f874d0362 0x24cc1758d6290f3 0x6c455788791216))))) (q (q (q (q (w 0x2b5453d865514be 0x289448e8859155a 0x215c5308b9d10be 0x358a43cc6c70d6a) (w 0x131c55dcaad14f6 0x270c4908de4898f 0x24740ee84e51a62 0x181a56ac5591696)) (q (w 0xfd43bc83b90636 0x1f2c3ef836d09ce 0xf40a7807b0e9e 0x1f943ee431b88fe) (w 0x34041dc83f50872 0x139418d82571456 0x162c59b431b88fe 0x25fc4908dfc8f97))) (q (q (w 0xb942ac8a7b0f96 0x207c416831a8f97 0x24745ce8ad51032 0x14343e5882510f6) (w 0xb9432a8b250822 0xf2c4fa8e5c8637 0x77440e8d310b62 0x195437a873110fa)) (q (w 0x242c263893283bb 0xb7c59281dd0636 0x104443c86c705ca 0x4c439041dd964a) (w 0x18c5ce823508aa 0x239c59b8b45123a 0x29ec5128a611a62 0x216442f8857155a)))) (q (q (q (w 0x139427689448637 0x2aec412891d07d2 0x254418d86b505be 0x1b1c2ac8903111e) (w 0x11e46628cc0898f 0x28bc22a82350262 0x8a469888e7168a 0x1d3453d887d103a)) (q (w 0x2542272c6f510f6 0x2e1c48e84e50d8e 0x240c26386f510fa 0x143432a81dd111e) (w 0x33020eec3190bda 0x159c26744c788f6 0x1cfc3f584c7145e 0x8d422a813100ba))) (q (q (w 0x34c44738b37168a 0x248c5568a7b0e9a 0x37e2390c8ad11d6 0x1ad417289771242) (w 0x1b1c4ec47cb8ab2 0x1f2c42c872110f3 0x27d44d647218a1a 0x239c59b83cb099a)) (q (w 0x27d2266caad14f6 0x334c2068e0b1046 0xb7c172835d12ee 0x216443d86b50df2) (w 0x10342668878881b 0xc640ee89490e42 0xf5431385ac83bb 0xf2c5c980b4881b)))))) (q (q (q (q (q (w 0x1c8629e8d28899b 0x216455684cd13e9 0x27d44118b9a899b 0x133435a82df0f97) (w 0x2c9418c81dd165e 0xc6619e8d4e83bb 0x133601e803b0b79 0x2ab43138c5f1771)) (q (w 0x1984604482394f6 0x1b440ee41af835e 0x36d445981c883bb 0x72617583ff07f6) (w 0x1bdc128825b03c1 0x1fb425042519a2e 0x1fb62d48cb084b7 0x2872239c4730b71))) (q (q (w 0x27f45a6487998a2 0xb2447cd730c52 0x103459b83cf0a82 0x2ab453d889511ce) (w 0x184c2ce8ccd104a 0x2d2c20b8b9c881b 0xbac55d882510f6 0x275c4ef840d12fa)) (q (w 0x105e45c88f7125e 0x105c4b380c91731 0x253c4eb86d51322 0x26cc4f589df0c26) (w 0x1bd45c480548193 0x195449788b909ca 0x2e4220bc9d713be 0x135c2938b3714f6)))) (q (q (q (w 0xaca44ac9df16e6 0x386444a44d189a2 0x105c2ac80c916e6 0x17b428689eb0da2) (w 0x32636381dd13ae 0x285a0eecc510861 0x178c60748959242 0x159c43c4a178192)) (q (w 0x16a450e48798aca 0x208c03185650ace 0x23bc45889d3131a 0x289442c8a7b124e) (w 0x2b5642b8a6110be 0x258c411806310f1 0x249c47788b113a6 0x217c512885914f6))) (q (q (w 0x2b5243cc85714c2 0x216453d898d1ae2 0x2b5417f8d6295ab 0x2b5642c8a7b155a) (w 0x29ec4c68d7110f1 0xc54487487990b2 0x195418d8b9d0c02 0x2d1442b8a610e9a)) (q (w 0x2ab43098b5314f6 0x21e43098c1910b2 0x216453d86d515aa 0x2254719431b964a) (w 0x38342ac85e313ea 0x156406485e300d6 0x2d4234863c90f3 0xc6c43c8d7f09ae))))) (q (q (q (q (w 0x1aec50b86d10192 0x25f218dc0c90bc6 0x28240d4835d05aa 0x209443d8b4b0dee) (w 0x1b544c882ff1576 0x18f64eb865513d6 0x21e633f89fd0825 0x1bdc23f88d70871)) (q (w 0x20cc53080550bfe 0x21bc4388869170e 0x46404883d1079a 0x18f44b386d51322) (w 0x1b444ef86130caa 0x275c4d189eb0b3a 0x143418d88f7125e 0x1fb202ac0c90bc6))) (q (q (w 0x63c44041199ae2 0x1bd427285228637 0x227c489899f0caa 0x1bd432a83c689cb) (w 0x239c20a891c8a47 0x21f440e8b87078e 0x15436884e50a46 0x139628680c90bc6)) (q (w 0x178c27285091339 0x3242f186bb0192 0x32420b89ea8193 0x15628680550da2) (w 0x3262d884570c55 0x105e2a682f31139 0x13964c3829512b9 0xd741b1841712f9)))) (q (q (q (w 0x1563638054882f 0x148e17f819f03f9 0x2ab455884cb0fe1 0x18d41a986ee8997) (w 0x18ae14a884a86a7 0x165231ec1631a11 0x6746ce47ed86ba 0x178c12c421b8436)) (q (w 0x221602a8884912b 0x33c1808d690169 0x340c02d8d7f13ea 0x221436a899500b6) (w 0x1544f6889500aa 0xebc0b787f280ab 0x30a05ac7190dde 0x76c4e148858152))) (q (q (w 0x76c4da4895937e 0x318c28288d79362 0x2b563688e64942f 0x215c53086d11be1) (w 0x23e04781fc9723 0x2dd25c9c1bd1b05 0x1b443ba4b758c96 0x2f3e4ea885714c2)) (q (w 0x27d46818dc71c15 0x26c250bca1717c3 0x104c0ee4bef97c2 0x29ec4118a2514c2) (w 0x1ad442c885f10ae 0x159c490897b05c6 0x22d449585590aca 0x5c02241dd91e6))))))) (q (q (q (q (w 0x13c4488801507f6 0x3945c281570aee 0x1ad4171897b1242 0x279c02581dd1722) (w 0x24c20eec96513aa 0x29ec53084131a96 0x216442b853d0a7e 0x159c17186b513fe)) (q (w 0x76c4b089770aca 0x2b3427387f09723 0x217c3a78a250fbe 0x297c35a81b510b2) (w 0x15942b382e30526 0x25a44bf859d0c96 0x2e4447d893313b2 0x2e4620885591242))) (q (q (w 0x15dc2bd89111009 0xb8c4bb892101ca 0x76c4b08bcf0d6a 0x20145ba89d8900b) (w 0x381450b81dd1722 0x2dd602a85e90bce 0x15dc2bd89111099 0xb8c4bf892101ca)) (q (w 0x20144b48b750d6a 0x381450b81dd1722 0x77602a85e90bce 0x2252402c4ff1375) (w 0x38140ee880509fe 0x35a46bf41dd80aa 0x14145f089b6900b 0xaa41ab484d9c0a)))) (q (q (q (w 0x65c154ca7b0dbe 0x2164556817d1522 0x187446089370822 0x16742f3884d12d6) (w 0x1544f489ef13b6 0x244441d417d83ba 0x248407285770af6 0x21340be8df50782)) (q (w 0x1560ee80550bd2 0x334c2bb857b0dd1 0x26c20bec92106ee 0x6140eb41dd8a0a) (w 0x1b1c02a426784ce 0xd5e05f885480ab 0x193c604824f0d19 0x152127ca2517b6))) (q (q (w 0x7e408140558d9a 0x1cda0fcc305057e 0xc2c1d645e786fe 0x86e1a5821a8e6f) (w 0xd2e339837f0e11 0xe9241dcbe30db9 0x320454e484d8512 0xbfc1c9485593aa)) (q (w 0x2a766e184ee942f 0x2dd60aa815f0201 0x2582478c5a511e1 0x127434a4b918b3a) (w 0xbcf8092 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,92367500042293),(6,15089733908562725355524),(7,139101912670389),(8,1387139475112747028),(9,127006143865001),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,72543150109230114912059504),(17,1139517370500661394),(18,17717329929),(22,484580037162635844347011856612615077806084),(23,544968543952085028),(24,136904701313193),(25,14647174186978827886626),(26,129758010237125),(31,106663500726409),(32,106663500767378),(33,106663836401810),(34,109414427410578),(36,11953868503918762827842),(38,13423149193),(42,136355080093915),(44,14056689230934203318292),(45,139650057699387),(46,15089778950057228369924),(47,17114800360),(48,32643506157037429142757417),(49,1720571878760570927),(50,13208364209366475989071),(54,13691617436),(61,14942214005766452543494),(62,127558851878951),(63,563009333962121289),(64,10920747242002669969446),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,55617229322867031479206024),(72,1711436585125765173),(74,2877899259225504448518),(77,140200014848166),(78,117110136447140),(79,210015244574799),(80,37782916625420250870333460),(81,1252047977422446613),(89,106663500767381),(90,9335137989766126436528),(91,106663500800151),(92,1148544911861473449),(94,2535581008154745324392071835992068),(97,1243039678521843730),(100,7383678546518012194749183076696100),(105,954862087519248530),(107,138554236698714),(108,1252047977422446610),(115,1603402427918065771),(118,963870386419851410),(121,846777897163530409),(125,1342132618984276011),(137,277322144661395775843974905862),(140,63140905975311754404091089074960515076),(146,3858156880637391879129872562009310750438457350),(153,124522753891449939326877716),(154,900819992307507257),(155,9187527991886756577440),(156,1720444884026613847),(163,1270064574820999191),(166,115463853326510728799469599),(168,14647124667723489001476),(181,136905372786872),(185,195720317820963),(190,986406528243654837),(191,128451984121095870547787811),(195,842268249215500451),(197,139652204839033),(200,563016477834649641),(208,94569275629730),(209,584364524697841972512619298978),(210,98967590576290),(211,9298240003518248247380),(214,1612349146650714147),(215,1612358492499599401),(219,10846928735012546469922),(220,10847144907794660253730),(221,10847144912193109418018),(228,7933005284633898033310),(229,114856808138313647308800092),(232,819750800968704162),(233,1035923583082487970),(234,1035927981128999074),(235,1035927981531652258),(237,69827377897575),(238,131955623403632),(239,12027736557651680100423),(248,1711436584051974189),(250,6789181034780524052616),(252,8597029514595741728916),(260,120960574849045),(267,92918800089224),(269,77682376290324982141395107),(270,1711436585461260333),(271,102266125508775),(272,1117005968963780728),(276,4686036005155968368732),(278,1459212463790161989),(280,2515273827054778924394453972156422),(281,1657386792661942317),(287,628946084140262211876436181086),(295,1914091971288031279),(296,115463336817676664395079716),(300,139651399532665),(301,14315177848892333588552),(306,209464213725252),(307,126456052408487),(308,8707723493685574607012),(312,9445818463005819003055),(315,1080981572541161584),(317,1369121227842879528),(318,1369155862660497452),(319,1369155862660481064),(328,1080961229026328744),(340,567611759402302391572713949962158676770820),(356,13691691180),(358,11437553315291882373142),(360,8855256880340144021558),(365,118210252169382),(366,9372081025201866506308),(372,1932132757136965712),(396,1711436583582212125),(397,52178243255081260602010120081843200026),(418,13691756731),(419,7646782895129759473395760938139652),(421,1153061708514443439),(425,1153060609002799277),(427,210470662604424519480112185350),(428,8855491124149307170868),(431,118477608298068373619736582),(437,999917327796682898),(439,311984466277931287501548421126),(443,118209782390950),(452,7768472397364624291697602515845179),(456,100617461989524),(457,112162535547028),(458,1144028117624897718),(462,1053944575775580218),(473,229253677752355),(478,14462634706242028232770),(480,139654621479038),(481,127243058445614023782727747),(482,1612398075589779559),(483,128656283213930),(491,4685936919366223913033),(496,968384984049549507),(497,126458199326805),(498,116561924366530),(499,4686036005156035461182),(502,1715923141249335328),(506,12027664488512367419458),(507,11437553315291949621286),(517,779216205366214819),(518,313080881597262622683628910436295968342020),(519,1035945575865442498),(521,208915598319661),(523,5132063720828665830416649881641019),(525,628949711139081997844359790750),(527,104465887043750),(528,138554169589859),(531,139103053766828),(536,4259929638372363518329334689455885696635027460),(542,932357836096700611),(546,14093884488297558556734),(549,109963243364404),(562,9445818464106941358256),(569,13208364209366475874383),(570,38387564223372725196677199),(571,117659824365620),(583,55617081735402543207702664),(585,1076486768202145989),(587,77380144857966262764544176),(592,12396716465226540220488),(597,114912791199944),(598,131955422773452),(608,14757800630218742456355),(611,12175278980096028401733),(613,126034132639500296744484900),(614,196819494387719),(615,117572721930475793989894150),(616,93090424367598141247471652),(623,1878059875398467634),(626,963872586918969395),(627,1468225710895726663),(645,23576710020813959689478150),(647,933445176447453751115191377970),(655,954873079749312593),(656,115460902113240587350884446),(657,6678514083336373452936),(667,1603350194001715241),(673,14361894919),(678,16980213949),(683,115461271246282647860666462),(698,1720444882482815007),(700,128107333345477),(704,1157562005646704694),(706,12765570287405265018909),(714,38387453497865138430525490),(723,1121499673456353443),(724,208915598368797),(737,108208232837426736717086790),(738,72544183072829204031111222),(739,9297996782744386895935),(755,1148550407876067494),(763,1711436581904424997),(766,117279824591127128993562628),(776,8855482102657811251336),(780,1116962534630088758),(781,1720444884228071486),(783,202317723713613),(789,1860040527677186101),(790,4686036005154961473596),(792,132507057873052),(795,138554573168874),(796,4612194985665668710460),(798,1153044112771252383),(820,140200014946470),(827,1076489519061254295),(828,9408884439712907468966),(829,4464382312605236477972),(830,927845989192491182),(831,195720250826797),(832,9445881516150320914622),(833,1720444882952609847),(836,1333096279584350225),(856,235302065684530),(861,138551887888505),(883,113261375971486),(884,113262516822174),(893,4685968447312394436646),(897,1116992771199557683),(899,1148544913539522743),(906,94569275646117),(911,14351864145614343290884),(912,25502392397),(913,14499438098204019703812),(914,1769969080590188548),(915,14647012050793696116740),(916,1603343596932210761),(917,14794631044877875544068),(918,15089787958356128956422),(919,4612194985665668808784),(920,572015983461122086),(921,19932323896),(922,8560329686730864517286),(923,1153025970024030368),(924,1720444884227596335),(925,1720444884227678255),(926,3252489),(927,14315015698961427202052),(928,517250301749835605489713145393023891324932),(929,14610163604140780027908),(930,14794640053176776130566),(931,14942204997467551956996),(932,126940605530679197676290068),(933,14351918195407746891782),(934,3416427),(935,14610172612439680614406),(936,314470019054511214022663528498),(937,124825206662251983023669283),(938,8892186430823445373088),(939,202317723713553),(940,3252501),(943,3252503),(944,2072825),(945,3186971),(946,486442641329258546),(947,131954818023511),(949,130869835760325128897200163),(950,127243058301481241373081635),(951,126034132481866612198375459),(952,1607854893543809118),(953,572019282264440900),(954,14094366441079263076446),(955,123313754401981196552126482),(956,233103042428978),(957,231453774987314),(958,3514715),(960,3252519),(964,3449129),(965,8781695141206379913374),(966,544992184458739750),(967,3186987),(968,3219755),(972,188186834760201105790816354310),(976,1603343596931948585),(977,3449141),(979,3547445),(980,138665908974841367788668502024),(982,3449143),(983,2941239),(984,3547447),(985,1896077572711030825),(986,3383611),(987,3416379),(991,3547451),(992,208915598762069),(993,307032101584110996091390001156),(996,193137688850243785514731831302),(997,8597218686673765204149),(998,1139515721300426910),(999,3383643),(1000,3416411),(1002,3219781),(1003,3252549),(1005,16711999689),(1007,3252551),(1009,3187019),(1010,3219787),(1012,3318091),(1014,57730893855043106707750962),(1015,1135017065582354517),(1016,229254751731762),(1017,139104396091548),(1018,1657386792661884976),(1019,3449173),(1021,10183012602437211217941),(1023,4058770141606411051078),(1024,122058072309777),(1025,1630372891680661546),(1026,71637009259452786955165844),(1028,886454532439454422123831173156),(1030,4612172441275964235802),(1031,900826588974825544),(1034,3514721),(1035,5152356033651507408390972999974980),(1037,544994935116857380),(1038,3449189),(1039,3481957),(1041,229256563843149),(1043,15532653962653879164969),(1044,14056842373115293614154),(1046,3383659),(1047,905324691513933972),(1049,3481963),(1053,14020606462192798892090),(1055,1040435979876753583),(1059,15385543905566645510197),(1060,9408956492909435535480),(1061,227055728476210),(1062,7010609525906256240800),(1063,139103053717676),(1064,824258248886730900),(1065,963883581633183830),(1066,114857251103393289845317734),(1069,5111617868682490899516765151764539),(1070,202318529044497),(1074,136904701452472),(1075,828761848514101396),(1077,1342130966160039973),(1078,2040049),(1083,3137905),(1084,68726657818669),(1088,6369414459848786694579663816376346),(1089,10404369016175146000402),(1090,1243039682212888597),(1092,495455339551440964),(1093,37782916629923850497703956),(1094,4612194957624632320041),(1095,563006583974764585),(1096,136353804615732),(1098,9298239994716450775126),(1100,1035932928931324066),(1102,9335137973273452019881),(1104,963876983758012537),(1106,981902374900310102),(1108,12765570287955625025562),(1111,118210050850999),(1113,968378385838825619),(1115,14295793821),(1117,14429937847),(1119,1711436585461309493),(1121,118210520432786),(1123,76776087785534669865943166),(1124,16643710983),(1125,13577366650333440614441),(1127,7859249834636969795720),(1129,7859249836836194402440),(1131,9298239993616939147348),(1133,131957099831405),(1135,195720318378052),(1137,11585118262331840045098),(1139,1603407919570575428),(1142,13135225823437870047300),(1144,13355951675504417628234),(1146,115461271264294843655634998),(1148,1878133001713328188),(1150,1144042956669296749),(1152,1053962167961600093),(1154,963872583362273338),(1156,11437233557519181594646),(1158,1044948926493917320),(1160,100617059377302),(1162,116561924366499),(1164,132506654728361),(1166,1612358492768493638),(1168,14899929271),(1170,1603402427918024807),(1172,15385070979222629425188),(1174,1630365194897940554),(1176,569483248557709473859642834972),(1178,544994935116832809),(1180,2089281327771039405301756061679620),(1184,120960573808661),(1236,14363033800),(1272,16644751572),(1273,14362935417),(1274,14295793845),(1275,828761848581218452),(1276,14430027959),(1277,824251651279995016),(1278,3121509),(1279,563016481458847800),(1280,14462598659850004201478),(1281,1582191371073917402547305542893572),(1282,2089281327771555914135819929124868),(1283,127008492937417),(1284,1720444884026351671),(1285,2761035),(1286,3383607),(1287,7822239241349198676025),(1288,7379517383580169338937),(1289,139649251500085),(1290,900819993112813625),(1291,112162334122132),(1292,188181697009966716149051817988),(1293,14499483139698522718212),(1294,1582216129875072045039775274549252),(1295,106664910143639),(1296,14765695133),(1297,93695551328666912121307177),(1298,3481959),(1299,14765695045),(1300,3088741),(1301,1630363545428901930),(1302,12617949332),(1303,1630371791967707210),(1304,1630365194897940522),(1305,2711877),(1306,1342104578082299938),(1307,195720318345252),(1308,3383655),(1309,255045269358160792482652389396),(1310,11363757331797856657444),(1311,1040449724912836774),(1312,136905372795061),(1313,4685954936513512489010),(1314,195718640336932),(1315,229259248156740),(1316,127008023060630),(1317,17181909175),(1318,1085496718383702182),(1319,138552828035196),(1320,115461271264297046370148446),(1321,3088681),(1322,195719982514212),(1323,131955624050800),(1324,13208364209366475857993),(1325,208915598630972),(1326,24764162104),(1327,544996034964029478),(1328,3383679),(1329,1044945627757707433),(1330,4686017992406457630776),(1331,140203236188329),(1332,136904701288617),(1333,16980582584),(1334,4464364296557258113044),(1335,98964569808937),(1336,127558852329583),(1337,9445818436615727816864),(1338,986406529182982294),(1339,104465887043734),(1340,210015244476478),(1341,3416445),(1342,11363640238757300838436),(1343,69823399079013472785457310),(1344,140754200354985),(1345,51132928401425),(1346,3481897),(1347,3137899),(1348,4464607518428148195369),(1349,4685981960860928294960),(1350,9445818437715440771232),(1351,1720444884227965007),(1352,1603350194404778020),(1353,959377233696596128),(1354,210015244378174),(1355,136902688022697),(1356,4612167960218540089417),(1357,563016480049299512),(1358,122060220776622),(1359,25703686200),(1360,572023679438274616),(1361,3449209),(1362,120960574922953),(1363,16712081609),(1364,16712007849),(1365,544997684500004920),(1366,3416421),(1367,572023680512278584),(1368,3416373),(1369,17181909173),(1370,210015244394575),(1371,14093884488296753127486),(1372,140754200436967),(1373,1878102211830980715),(1374,4685968442364458041376),(1375,1071984270166909129),(1376,210015244443710),(1377,1071984270166646953),(1378,102816686727318),(1379,1612358493171146790),(1380,196819494158374),(1381,196819964190790),(1382,1612358493171146822),(1383,15532644931812305838116),(1384,140200014946454),(1385,77380587593332631719747760),(1386,1080990369103994991),(1387,940911205944674543591455359102),(1388,37782326334113491792052260),(1389,115461271048122061541998702),(1390,1720444883556876367),(1391,1035941177416278213),(1392,98959737905157),(1393,23892639749),(1394,1558296054712688666),(1395,11585118262331840045082),(1396,136901748498596),(1397,3023205),(1398,13208364209366475923529),(1399,13208364211565834723401),(1400,32644797429120939409686569),(1401,16712007861),(1402,2097401),(1403,3137917),(1404,16712007737),(1405,111230030895653536008077418),(1406,16980582583),(1407,27918278712),(1408,1085495069049020623),(1409,130857454854183),(1410,128651249950725),(1411,1720444882482847799),(1412,130857387474983),(1413,999917328669417622),(1414,828762948092846230),(1415,846777897163481251),(1416,70124486727690471777525896),(1417,1720444882751512638),(1418,139100570427540),(1419,77380661380308926490812592),(1420,139104864895071),(1421,8634112156673470488634),(1422,4464621033075992297528),(1423,139652339761278),(1424,104465886945446),(1425,1085495069048692899),(1426,15705358435),(1427,6752323574330410852500),(1428,14295720117),(1429,470968576149796767899684002923542193684484),(1430,63473212942080005790860637184259653638),(1431,128657088520298),(1432,968384434159239314),(1433,1711487719396319340),(1434,1499295),(1435,208915598762076),(1436,954862087989067925),(1437,1071983719337238697),(1438,7343049350197241128486661276581930),(1439,76171182126835893051318396),(1440,195720653922372),(1441,1891581670068150334),(1442,208915598762044),(1443,195720251088973),(1444,13909124285543915864086),(1445,1612358492768493606),(1446,208915598770261),(1447,14429184023),(1448,1603350193397932105),(1449,23891640325),(1450,855785096552456355),(1451,1657386792527667248),(1452,1657386792662171721),(1453,14429184071),(1454,210015244632151),(1455,231454446207012),(1456,563012082405703716),(1457,1720444884228071511),(1458,131405465313438),(1459,102266796671027),(1460,226506643882020),(1461,210563725279268),(1462,195720318378020),(1463,170980635459634),(1464,70126184003807081819349128),(1465,1144050659156230239),(1466,105015709786248),(1467,1657393389933281360),(1468,1720444884228071518),(1469,116560447348790),(1470,936859236566106183),(1471,1612349146650828835),(1472,968374536541307016),(1473,8560194574893215719588),(1474,118209782218888),(1475,3449191),(1476,3137895),(1477,138554371817629),(1478,13208364209366475661353),(1479,8560244123836442230920),(1480,126455917600820),(1481,6789190041979644567688),(1482,1616862092798517335),(1483,17114800312),(1484,1603340847884443689),(1485,117110606332085),(1486,1720444883825385534),(1487,126038375449184045097173028),(1488,1612350796187099206),(1489,74962256302719313584382120),(1490,1121514516997472392),(1491,14899929247),(1492,136903493386421),(1493,16107839691),(1494,563016481123303480),(1495,209465488818270),(1496,4686036005156035477596),(1497,210564866080828),(1498,1135023666812919866),(1499,130306155331784),(1500,195720318345284),(1501,1616854396015837264),(1502,4685981961960506974281),(1503,14899929159),(1504,3121511),(1505,16712081589),(1506,140202363011130),(1507,1711436584052023349),(1508,113261375897751),(1509,2089209),(1510,16712081639),(1511,7464728953445410921605874303123504),(1512,14295793685),(1513,1711436585461702741),(1514,4685896365526550503446),(1515,8633913994994082898026),(1516,1612349146651091017),(1517,3481969),(1518,4612172461069388365874),(1519,572019282264440905),(1520,1745077),(1521,1080966173539803194),(1522,837768498012176421),(1523,37782916801080429829070898),(1524,12349530271),(1525,1724175665335251888982071854546948),(1526,4685981958111276711986),(1527,131953542955092),(1528,1049456924167422089),(1529,141299929243814),(1530,9335137998565172445353),(1531,8855274923878597517424),(1532,38387564232380472663433271),(1533,14429970591),(1534,131957302050973),(1535,1040435979809480854),(1536,11585127268431583174682),(1537,230905831325756),(1538,1040435979876753577),(1539,881511234947454604767563907076),(1540,196819964190758),(1541,13577366650333441122352),(1542,140754200109225),(1543,14228717689),(1544,136902688047273),(1545,6789194545577391874085),(1546,122060220735683),(1550,1720444883825385566),(1551,1720444883825385563),(1552,8560118009301033877541),(1554,210564866211900),(1555,208915598770267),(1556,905324691513933974),(1557,1085498367583789254),(1558,1049456375150223529),(1559,11437233557518980358191),(1560,1703910595355922394420617379184644),(1561,1711436585461702747),(1562,4686036006805235810396),(1563,17181909161),(1564,16712081577),(1566,119860995530845),(1569,1657393389932978224),(1570,4605276765550311644441555680910001317462802438),(1571,210015244214303),(1572,210015244181535),(1573,11437481256048577101871),(1574,8560194574893215719590),(1575,1711436584051974173),(1576,208915598319645),(1577,9445818463007429746864),(1578,9445818460807802511536),(1579,1153024871049330845),(1580,1071983719337287846),(1581,1121506819476553878),(1582,13208377722364716834889),(1584,14021128846211247677481),(1585,126458065264742),(1586,1144034160576274525),(1587,109962438058024),(1588,1053942376752324662),(1589,117110337872029),(1590,115463853326510728799469615),(1591,1044957722989633672),(1592,109963646017594),(1593,1117012562744901725),(1594,1878060973500547109),(1595,11437260581316170539046),(1596,139652608213087),(1597,819754099503210553),(1598,1693453527530406009),(1599,5152326321277028183824546329919556),(1601,981902378591313972),(1602,126458199302230),(1603,126458065084500),(1604,22971214034791723016781828),(1605,210563054059570),(1606,38387010757986372278476850),(1607,3456766605433942619774236396823993001365864454),(1608,210015244656719),(1609,117661972725812),(1610,117661972774970),(1611,37726237701609613682603340368872850858710633857028),(1612,136901345706132),(1613,1878054926186668085),(1614,140754200355017),(1615,11363460092572981370921),(1616,139654956302442),(1617,207996897813956154959459385348),(1618,14429904967),(1619,15121510078609214046209153087049875460),(1620,139104864895082),(1621,139654620758101),(1622,188185324230183448801647394820),(1623,8486331036854419472534),(1624,21103076649220553042591711637287256068),(1625,886441843551989962457528729658),(1626,138552827412601),(1627,114912656949447),(1628,2515296122368746694291070814126084),(1629,13577375657532561645641),(1630,11437553315291949621270),(1631,9372081028500267327595),(1632,12175256455500821782597),(1633,14093884491596361588791),(1635,1080992566852010065),(1636,1121506270793760822),(1637,15121652085187000624538223610226065412),(1638,13208440772759499759657),(1639,17114800309),(1640,11363739317399145783337),(1641,118210252177591),(1642,14429962423),(1643,9371990951566226677961),(1644,70126220762172394527023240),(1645,1878059874593038386),(1646,968378385771577503),(1647,64379764447928394629660708),(1648,127008023060663),(1649,126038375449184045097173033),(1650,1720444882751307807),(1651,14093884491596361850967),(1652,119860995498074),(1653,144292685089085652270550895188233391587332),(1654,104465886994601),(1655,9445818464107209818285),(1656,8855247873140889280564),(1657,1085496718383702214),(1658,1085496718316462281),(1659,9445818464107210014889),(1660,103366375415956),(1661,1144016572014460980),(1662,1603340845535633449),(1663,107605761446326966176481300),(1665,14765695157),(1666,7896035225945421103240),(1667,14093884491595489140783),(1669,1873567271356948535),(1670,1896069325031907378),(1671,14027415752),(1672,128657222557782),(1673,4169459615997574684745),(1674,628949711139100025438216978558),(1676,7010591510957655007272),(1677,136355146301539),(1678,1333096278779002897),(1679,197370860912727),(1680,1711436585126027349),(1681,486442641329111076),(1682,15347943297296510533668),(1683,563012082405703748),(1685,1148531167496405044),(1686,1071983719337238694),(1687,1085498367583903945),(1688,195721459228708),(1689,9372026982009962094644),(1690,8855473082259450224692),(1691,128654940856372),(1692,9150639029325103300719),(1693,1657386792662171727),(1694,1049443179064270998),(1695,136901278638132),(1696,127006345191593),(1697,1720444884026318895),(1698,90069069184355891866329122),(1699,8892235968219987648678),(1700,544968544220520489),(1701,1720444884227645487),(1702,16712007863),(1704,109963243069492),(1706,16711753897),(1707,8634112153374935605300),(1708,116559507824680),(1709,122060220784841),(1710,70124486750212318741995656),(1711,208915598762075),(1712,1135006073419169829),(1714,1148544913002537134),(1715,12617949341),(1717,118210252169385),(1718,209465488687166),(1719,4686035994707587719221),(1720,208915598368813),(1721,1603350193733214249),(1722,103915929772194),(1723,118479416146543790858043398),(1724,6369374852115496924540640952549399),(1725,16979574874),(1726,959367887847694493),(1727,121510733455532),(1728,111232391533909935412068392),(1730,954863184950042678),(1731,107605761603952953134563373),(1732,139102583078998),(1733,10920724722354997215240),(1734,1333096279584350215),(1735,269893900405549592242462785540),(1737,102816686727334),(1738,145655974592827369775372087065332959723524),(1739,136902688039081),(1740,118210520432791),(1741,13691756725),(1743,1040432681274646678),(1745,9335137998565105336489),(1746,1080961228892078247),(1747,1148549312122437783),(1748,1080961229026295973),(1749,229256563884123),(1750,69823657405488098287272086),(1751,9297996781647626756220),(1752,1085498917339250839),(1753,1040449724778799287),(1754,113262516953269),(1756,132506654793897),(1757,1040449724778561682),(1758,118209782268063),(1759,7010591510958125162646),(1760,14057499976735543779422),(1762,6936804533563641110676),(1764,941365035351441603),(1765,1153025970829451440),(1766,8892371076208338976904),(1767,1135019818724311220),(1768,127008559980710),(1771,103366241099940),(1773,9372062984418702459000),(1776,116560715784250),(1777,9150548941394335334556),(1779,8707709974640019710116),(1780,9371765743541136859193),(1781,1148550411970019503),(1782,76776087758510867172016166),(1784,14094393464882962882654),(1785,76775645036653097337471014),(1786,13873095594086592053374),(1789,8634112146777865838632),(1790,1144052858179518559),(1791,628946084140262229470769660002),(1793,131955623329879),(1794,9372081032906099441784),(1795,9445818463006825767088),(1797,14295728309),(1800,139652339662974),(1802,4686036005156035477589),(1803,14130777976444977340457),(1805,103366375415972),(1807,623996742056138889707432247420),(1808,1612349146919657510),(1809,7822248248550400082056),(1810,628946084140262229470770266164),(1811,954862088324022309),(1813,13135216819544397938756),(1815,9298212981914779746415),(1816,16712081592),(1817,16644751560),(1818,9372080998817211940988),(1821,8855274894738653503546),(1822,76775645018614514136187005),(1823,76776087785532469097693352),(1824,14094456503175803027518),(1825,128107333427397),(1827,138554573144173),(1828,14020669548878781644926),(1836,9335137999664952508592),(1837,1711499815500619836),(1838,138552693194873),(1842,1080992568865448047),(1846,16712081591),(1848,94905288791508336031121434),(1852,549711574064356043685140840604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475975 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9a60bcd0d1381 0x3041ab4be78a76 0x3066170896686af 0x26da60dc5df1351) (w 0x269a611c9af0caa 0x25aa61dc99f0caa 0x1fbc4e14c3f9aae 0x2efe5df87fe8fdf)) (q (w 0x15438d8af500a9 0xb360d882cc9883 0x269a021c1810085 0x13dc46b4c5f8a06) (w 0x33166208c81912a 0x331666286cd163d 0x205a680ce3b1329 0x205e4db89a707a6))) (q (q (w 0x235c4d083d318fd 0x72240bc81703b6 0x17ac27684ef01d6 0x10344bd41c99882) (w 0x23cc49589b1129a 0x10364ee89e9116a 0x278c2e18bc10f81 0x72420681db136e)) (q (w 0x331436884ed07d2 0x1fc4d041c99882 0x1fe68a81db11ae 0x7242f286d11c8e) (w 0x7263668c4100aa 0x1ec449082cd12fd 0x3541f48acb1056 0x264c4a884ef09da)))) (q (q (q (w 0x331436689ef0c96 0xb360e48c4113ce 0x26943688e47177d 0x26d432582cd0bca) (w 0x1b340e489ef13ce 0x7266208055198a 0x25344bd8e1715b5 0x5c01042cd93ba)) (q (w 0x18dc01a89f48043 0x724620840d8da2 0x399432189e28393 0x7246208e3e8f83) (w 0x18fe235863e95b7 0x27ba3f7c7ef1369 0x75a5dfc9e70c96 0x1fc59f4c7f84da))) (q (q (w 0x1b8a03fce471a2a 0x140c4d04b3f90d2 0x1fbe40b87ee998b 0x26d44d28bbf0ffd) (w 0x310436887ee902f 0x1fbe02a8adb0bca 0x26c44d08e650ffd 0x1ffc4d34d0993d2)) (q (w 0x34240ed87c1136e 0x1b441f48e47102e 0x179462087ef09da 0x1fbe366805515b6) (w 0x27a44d08e6515dd 0x2f644d347ff937e 0x1ffc0ed87c1138a 0x3894048886f170e))))) (q (q (q (q (w 0x1b445928e471bfe 0x1ffe0e48c411a02 0xfbe1f78b951599 0x279c4d289ef1386) (w 0x1ffe3668c410ffe 0x205e01a86d10c6d 0x1ffc2f286cd1c7d 0x1ffe02a81c91882)) (q (w 0x2e1c15a8c130b79 0x1b7419a886f0f46 0x2efc42d4adb9a02 0x264c4f389a513de) (w 0x2d9c69f828915b6 0x2ec490831101e2 0x135c26e85271afe 0x18dc5928e47006a))) (q (q (w 0x72462085eb0da2 0x1ffc27683e909de 0x38fa3f7c0550fde 0x72462087ef0bca) (w 0x26b20e4c6cd00aa 0x24844dd47ef87c6 0x29845048b6312ee 0x183c4d68b4d10d2)) (q (w 0x1b444e98e6513b2 0x262c62089d513b6 0x310420686cd0392 0x127c56a868a881b) (w 0x1794438899d17b6 0x10344b080090122 0x27544c580550c3a 0x31040e489d913b6)))) (q (q (q (w 0x399416641c98d9a 0x72636381c8859b 0x258a206c0e9195d 0x72436047ff8c1a) (w 0x7260e486be90b7 0x216a56ac2f10d7d 0x2c7a42dc30f0e36 0xc3471f4adb9902)) (q (w 0x216c0e48aef8606 0x1c4436041c98d9a 0x26c444689428d83 0x235c4db485b92b6) (w 0x1aa462984aa91af 0x2f663068d12972b 0xb364f482cd13a9 0x267222fc45f0c75))) (q (q (w 0x304e4ea89d317b2 0x22020e4c6c70391 0x158c60e4c41814a 0x19640da8e209903) (w 0x2e0e1858b829a13 0x2c52660c44d1981 0x11342634d0d85d6 0x33b61bc8cec898f)) (q (w 0xd4a1a5c7130695 0x73c53f43538e32 0x29fe14a8e70839f 0x148a3e0c5b70f81) (w 0xbbc0be45238512 0x28862a48a2082fb 0x29ba050c2950141 0x6420d4a6f854a)))))) (q (q (q (q (q (w 0x44e04b81128837 0xb2603cb53180d 0x1a1c3e0402d96a6 0xd3e1a78d668f83) (w 0x85a206c01b0819 0x183c1c442178096 0x1d0632e87408713 0x28da154c0290551)) (q (w 0x2b4a310c621032e 0x7244f84ad38952 0x6400b880e9a27 0x55c62d480f802a) (w 0x1794637858902c2 0x1b3402d89a90096 0x316e64a8d13054a 0x264a64acaf70d05))) (q (q (w 0x2edc3504d139a02 0xbe46df4bb78d4e 0x316e62d89f09a2b 0x2b6a520cc1b1481) (w 0x324c6678a410d8e 0x1fbe4f88c5b0fde 0x81c101826103ad 0x2b6e14d8c8c9483)) (q (w 0xb444bf4c1b8b3a 0xf8c27b889485a3 0x31720d3cb1f034e 0xf8e321849f1776) (w 0x1c9a46bc8d71359 0xd7437d4bbb853e 0x16602c86e098b7 0xb623f7c6d50fdd)))) (q (q (q (w 0x3945864c5d8dd2 0x25e4306897a961b 0x324e3ff8964991b 0x231c03f8e651825) (w 0x388a03fc8d7164a 0x5f407282fd081a 0x39417e86bf17e2 0x1036281896e82fb)) (q (w 0x12b242ac85513b1 0x2fc6215842908c2 0x258a609c0eb1791 0x37c2784d178c26) (w 0x70c1024d299186 0x334a142c2851a9f 0x317607282fd18ba 0x28726a9c1d70409))) (q (q (w 0x22c645888ef124e 0x37b2611cc231359 0x27644a8897f0362 0x359e6e086dc9ac7) (w 0x260443787c1104d 0x359c36e89db12a6 0x209e11f8d630a76 0x25844b58cf112d1)) (q (w 0x1b44363807e99e3 0x2eac1e4407f90da 0x30440be88269757 0x1b1c46b8e4715de) (w 0x1b4403f8aa7164a 0x1fbc36a81c90ab2 0xb444bb407f8d9a 0x22544dd417d9302))))) (q (q (q (q (w 0x4ee09d83ae8393 0x692168cd131315 0x309437c47ef848a 0x22562d28600904f) (w 0x3132577cc3b1339 0x1722612c5e50622 0x26a261dc5cd16ca 0x2a1c37b4c4d8bb2)) (q (w 0x1914306859f0bfe 0x358e6dd89a89a27 0x35a624884950b91 0x5a5d9cbb30de9) (w 0x2bac3944b239646 0x2f662cf8bd89aff 0x1a2a6c1c30910c9 0x127c3d08aeb95d6))) (q (q (w 0x36765128ac89b23 0xc244fa80350d7d 0x340c0678309100a 0x222e5e8888a900b) (w 0x2a425e8c13f09b5 0x88c0d14da1903a 0x88e0e285ce8347 0x173e4ef861313d5)) (q (w 0x92250ec3d11439 0x7ae14483a503d6 0x9264b4893512a1 0xafa68ac3831a29) (w 0x67c1034db7819e 0x190c3454dbf8516 0x1abc1924dc1893e 0x220e44183289b87)))) (q (q (q (w 0x2dda2fec74b0bf9 0xe846824dc7893e 0xff41e4439b8736 0x8b45198cc09a0b) (w 0x37563a688949ba7 0x2762614c30b1851 0x37664f089e711e2 0x27625e0cbc11591)) (q (w 0x1a244814ddd9596 0x12c1424ddf920e 0x175402a428585f2 0x37be02582009bcb) (w 0xe9a33cc1c70cf1 0x1a8207cc3ab01f2 0x147c4d84df7851a 0x88e2ee82228a3f))) (q (q (w 0x366c123813d06b5 0x4f61d383ad068a 0x1812123c3d31345 0x6d4604435b8422) (w 0x25ec171896487a7 0x2e0c0c081d69bf3 0xf4e32783d29bff 0x1cda42dc85b1309)) (q (w 0x23e442c473782da 0x2c0c16348f98d6a 0x380608888809607 0x26ca010c0190041) (w 0x33041ad4247848e 0x38261718aae86b7 0x1702706c5091341 0x24b22e0c3e90352))))))) (q (q (q (q (q (q (w 0x2844b34e0f8c8a 0xc403f40a19322 0xc440184e138622 0x387625889d09c33) (w 0x3441848d7d0205 0x30140e3873481a3 0x103c00e80ec9afb 0x66c0df8202881f)) (q (w 0x2712711c04101da 0x2242074e258392 0x1b2207c1d7011a 0x1184714cd9b1b8a) (w 0x20bc215842902de 0xe92716c30b0096 0x22414182050dd2 0xb4c0eb4e37811a))) (q (q (w 0x38de71b8205074a 0x7160e282830409 0x38e66cd884d00d9 0x32c215842908c2) (w 0x5b4041882f07fa 0x12c66c80db02be 0x3b206dc5dd0616 0x3142458ac3157e)) (q (w 0x2f242008e2d0856 0x12c2ee81c501b6 0xa2471b40db8616 0x2cc1ec8d9b00da) (w 0x388c1ff8b8e82bf 0x7c0cd8b11002e 0x2b0e1418d4e8917 0xfe41fd8bc901da)))) (q (q (q (w 0x122c059815f0852 0x33c06280cb01de 0x3b606d830b0096 0x37c1fd84eb06d5) (w 0x8140cd81c3081e 0xc2c02582831706 0x378a0afce2d01b6 0x6c06e8a41033e)) (q (w 0xfe42438e23085a 0x2a5c0af8bc907fe 0x3b44178e2d02de 0x37606d830b0096) (w 0x38c5498a9713e1 0x389206ec0dd02da 0x1b040d340ed89ee 0xd446eb415f93e2))) (q (q (w 0x30b406e41a78336 0x340c2338a16881f 0x103c245c0cf09ba 0x1b062be84ec881f) (w 0x285e46b85051c09 0x2a4e5c98bc90d82 0x38e41ec80b30336 0xc2c025882f0196)) (q (w 0x179406d80e30bc6 0x103c5f080dd0af2 0x27de4fb80408167 0xf640eb852300d9) (w 0x27de04689f7003e 0xf64020819b1725 0x5bc4fb8bc91c52 0xc2c02580b301de))))) (q (q (q (q (w 0x38c07280df01b6 0x366c15b40b3881e 0x2f241ff84250946 0x27de020819b1726) (w 0xc2c06580ef1c71 0x20bc0b78e289623 0x10946e4830b1622 0x12c05989f707f6)) (q (w 0x103c07180df0616 0x116c24284468167 0x20ba223ce430792 0x121618580cb02de) (w 0x67c291826903ad 0x10941ec8d9b00da 0x12c00f83fb088e 0x36c06e85e500aa))) (q (q (w 0x121420780e517c2 0x66c2bc8a92888f 0x18dc223804113ee 0x37c2f1830b0096) (w 0x36c2078be101c6 0x111e05980dd0bca 0xdfc5e483ff0d81 0x1b0636983868af3)) (q (w 0x1041ec843f07c1 0x7f4291819b00da 0x15e4360828304da 0x1214072830b0096) (w 0x111c20780e301be 0xf6403640b38166 0x12240eb84250a46 0x3940258587011a)))) (q (q (q (w 0x1041fd86c301c6 0x121405980df034e 0x3742f28055081e 0x1041fd84ed01b6) (w 0x103c06f80b3034e 0x10942f18baa8167 0x2e0a06dc3d90852 0x1b40cf8289185a)) (q (w 0x69c01184f301b6 0x3fc06280cf090a 0x376025830b0166 0xd4407c871713e1) (w 0xfe400c828307f6 0x33c0d3802302da 0x12c18580ff018a 0x27c207cc0b31852))) (q (q (w 0xfec07c86e9184a 0x5b41fc80190506 0x33c0d380231852 0x12c18580ff018a) (w 0x162206ec0dd0166 0xfe407cc5830d9a 0x67c6eb41d787f6 0x3740eb80db00da)) (q (w 0x12141a881a70046 0x12c18580ff018a 0x8e0598c2902da 0x5a06dc4f101f1) (w 0x36a06ec19b1726 0x2cc40598c2902da 0x3fc06280f901ba 0x30a40b6804b0616)))))) (q (q (q (q (q (w 0x141446b40db8166 0x285c2be89f0834f 0x31bc2f185dd0bca 0xc2c07f80cf01b6) (w 0x36e01180b30096 0xc2c07f80cf13e1 0x354a0ebc0b30096 0x30341cd83a30b4e)) (q (w 0x12c0eb85e51b2e 0x2cc614816d0616 0xa245c141d7811a 0x10ac251806d033e) (w 0x121402585dd0802 0x36c0598b0b03ae 0x13cc1fd836a83af 0x1b4254815e86d7))) (q (q (w 0x24445b88a41033e 0xdac02283fd0032 0x36c0eb816d01ba 0x31424280cf0046) (w 0x30a4025830b01fe 0xdac0678c2d0166 0x30a40b681d701ba 0xc2c07f80c501b6)) (q (w 0x1b2011c0b30096 0x10a45f884611b7e 0x2e3a0afcc2d16e2 0x33c2ee81c50032) (w 0x5b4025830b01fe 0x8c0eb80b31852 0x3741b5802302be 0x3140b680db03ae)))) (q (q (q (w 0x3fc2428c29019e 0x8e059830b0096 0xc2c0258dff0409 0x2e0c0e081a48167) (w 0x8c147830b1b9a 0x2dd40f540db8096 0x36c122823d0486 0x37345c186e702da)) (q (w 0x12c18581c5051e 0x37638b8ab281b7 0x1bb400783df09c1 0x380a007cba9019e) (w 0x57e17e8867019e 0x33c15d804317e5 0x7c7018ba91496 0x10e17e815f0036))) (q (q (w 0x27435f81ed17e5 0x27617e8ba91496 0x268404e84f91361 0x26d2021c0431aaa) (w 0x27661e89cf0a52 0x2b3a0afc81d1249 0x28fa0cfc1950c3a 0xe5c66941a5838e)) (q (w 0x1b144f741c5974a 0x7ae36489ee83af 0x30da079c0f300d9 0x2b344c541ed8e2e) (w 0x48c6c7436b931e 0xe6e36e86e108a2 0x1bd204dc1c30135 0x27220e1c9ef177e))))) (q (q (q (q (w 0x27ba1d1c9cf0c26 0x31a44bf43e191fa 0xff62e98af287f3 0x270a207cd8512fd) (w 0x31944f74429914a 0x27bc2af89ce887f 0x12161068322888f 0x261a270c0670aa9)) (q (w 0x2b3c60144f98daa 0x340c23385548a47 0x346068880513ea 0x24da2bccd1f15d9) (w 0x17fa2c1c91f0d9a 0x36c22c4c4350cae 0x169e5248d2f01c6 0xe92360c71701a1))) (q (q (w 0x58427846e79b52 0x30ea452cd691876 0x10247ec4eb02c2 0x10607180df1646) (w 0x24964db853b13dd 0x1145e484f11141 0x88400b8019002a 0x2e5c535841a8443)) (q (w 0x106e343822110ca 0x2fc2450caf50441 0xfc20d88a10d6e 0x5c00c8015008a) (w 0x214a01fc6870442 0x5c00a88c309fa 0xfe01f880f0032 0x214c55384fd101d)))) (q (q (q (w 0x5c00c82211186 0x5601f8021002a 0x80200bc5590d05 0x11fc2df40198476) (w 0xfda010cadd0cbe 0x1f0a01fc2e50362 0xacc157812d0472 0x806306899e808b)) (q (w 0x2fc2110c61d184d 0x20c00a423b98de 0x52041c087010a 0x14b43974085870a) (w 0xc2c5464087893e 0xc041a883a88837 0x16fe2ed800888ff 0x1f0e37a825f0df1))) (q (q (w 0xe401d890911a9 0x15fc2be8014901f 0x22860718a4890a7 0xe0c1c286790029) (w 0xabc0968ca2870b 0x460c780070022 0xfe66687af007d 0x137423381430aa9)) (q (w 0x1ebe2588bdc8cf3 0x32f2461c18103a1 0x10dc09249f7969e 0x49614e829f0e4e) (w 0x36ea14fc9f70d05 0x13bc06f80e31646 0x334a06fcb0109da 0x88c00a49f785de)))))))) (q (q (q (q (q (q (q (w 0x88e2be857f0806 0x285e4f58bb313d9 0x1e3251fc4011855 0x2e46b24a418362) (w 0x19b400a40b98806 0x87c5264a498cde 0x265210fc6d30c12 0x116c10f4a8d8da6)) (q (w 0x199c035862f0d46 0x116e36e89ee843f 0x2a4e36e856b1929 0xbfc6358d9b01e5) (w 0x11a423584d681e7 0x7fa576c0f308d7 0x27920ffc5d7051e 0x358c1e44b118c8a))) (q (q (w 0x20c31d845f08d2 0xadc06282450336 0xbfc0118351162a 0x4fc05a419b95da) (w 0xa3c38c87f314e6 0x66a22fc35105fe 0x520cdc45f0d8a 0x35a461d445f86ea)) (q (w 0x2bb612281a08c77 0x2c72452c8a509d9 0x23f42764b1d8c1a 0x6420548fd89e2) (w 0xdfc00a40198332 0x20a461341998702 0x1bda414c52d0817 0x2762591c66106ca)))) (q (q (q (w 0x159c2fe41c38386 0x2cc62af8bb08bfb 0x266a09cc64b0271 0x76c4ce4b4f8a06) (w 0x28d25b8c9a1134a 0x18345458a311656 0x1c9c3c987e70876 0x145c3ab80af08f2)) (q (w 0x1f443a68bdb1152 0x1bd40bd887b10fe 0x192c566877b099a 0xac5c384b1158e) (w 0x5ee2ce83cf07aa 0x13721eac52913a1 0x19d462c4b7588ce 0xa6c5b78c76974b))) (q (q (w 0x16742d181b896df 0x1934239868a9763 0xbf407282d888e7 0x2ece0d481b11302) (w 0xa425e4c77d0f79 0x98e1d483af04c6 0x1fcc34d813b0571 0x1b344b5413b86a2)) (q (w 0xa464ae8c830ac6 0x2fe234dc77d1069 0x184c4a5495d8c8a 0x1a8c1cf869e97e3) (w 0xb7c1b88d18873f 0xdf468c4c0398f6 0xb7c601893f00b6 0x2d7c4224c0398f6))))) (q (q (q (q (w 0x1ec2b884c696bf 0x11ec10887950fd2 0x281c24a88fc8fd3 0x1a8247ec5d90806) (w 0x1112130c26f04c2 0x38744db444586c6 0x22c0448684981b 0x30ae0a88742984b)) (q (w 0x27423fecd9d0ff9 0xd4a616c9c5096e 0x19e03580670aa6 0x30ee4e384b11359) (w 0x5261ec55f1355 0xa543584be997d2 0x316621a8d948d63 0x8fe4e5855f047d))) (q (q (w 0x35ba1eac3d5136d 0x140c5b84c6986c6 0x31de1e5877298d7 0xf8e4d383e313b5) (w 0x13b2641c4070b91 0x23f455f4c958aee 0x1a2c24f8dd291fb 0x1d344228abf9bb2)) (q (w 0x2b344448825170e 0x156423a84ed07d2 0x38bc4f084c30a1a 0x279c4ec86cd13de) (w 0x11cc55f4acd8d8e 0x21fc5c3874d17b6 0x1dd43b9887d10f6 0x279c4ec8e2f13c2)))) (q (q (q (w 0x2afc5668dfc957f 0x1b344f784c30a1a 0xf8c4f44abf8d8e 0x2c9455f43e393c6) (w 0x275255fc6c71c8e 0x39945b88579177a 0xf8e7238b2507c6 0x275460e8b5b1239)) (q (w 0x39945b88afb16b2 0x37044d345799c8e 0x15e44f189e913b6 0x21a45c38bdb14c2) (w 0x149c36e886f10e2 0x2afc1f18e2509ae 0xd436686c71c8e 0x1b1c31b8aa90bca))) (q (q (w 0x17ac1f1ce191c26 0x158425f85848af3 0x1d2c38f805d146a 0x2afe3e987d90f1e) (w 0x23f2566c6d107c5 0x13ac5ff48fd8bb2 0xb4c6d64afb9b76 0x36cc1bd85cd0c76)) (q (w 0x24840b18c5c8b9b 0x2bea5adc9f90812 0x24844fc8b5b1166 0x1b4c4ee48b385fa) (w 0x1e9440f853715f7 0x119c09f855496b7 0x2ec26d84dd0206 0x279c1498b5b0566)))))) (q (q (q (q (q (w 0x654459897b05c2 0x27a45fb8a570daa 0x2534187804d14d6 0x295a5adc9651c32) (w 0x2acc534804d0d82 0x23f43888a5796b6 0x1b0c52b46b98d72 0x1b3c4c74a6991fa)) (q (w 0x14dc41087a7147a 0x25944ee82e1032a 0x22cc4bd8ab30d96 0x176c4a688fd14ae) (w 0x1c4453489e70d72 0x348a35cc8fd14ae 0x198a47ec293032a 0x268203cc07700f2))) (q (q (w 0x26fc18784fd10ca 0x1f2c03f46b98d72 0x3945628e3e8f97 0x37ca51ec30f14d6) (w 0xdc416a81a90da6 0x28f44df856b1c7a 0xc3c53589e713d2 0x28f635c8d97054a)) (q (w 0x334c657838f161d 0x10c4df80e506ee 0x28f44b28a4b1aaa 0x10e18786b91796) (w 0x28f656d84b117dd 0x28f452bc6d31a01 0x279c2ce855f047e 0x143435c89d514d6)))) (q (q (q (w 0x2594011804312f6 0x8fe1878b9713d2 0x28f60d882e11b15 0x5340d780210225) (w 0x1eac412887b03c2 0x30aa089c1b10f0e 0x1fc42658c610022 0x44c5568a7b1562)) (q (w 0x65456c833b067a 0x16746aa894d05c2 0xa4c49588f3116a 0x10c4bd8b9713d2) (w 0x8fc18786b913aa 0x2bd438b89e70a5a 0x840a6850a8087 0x6c41708a3d035e))) (q (q (w 0x21ec41287ab0f0e 0x8fe6aa894c8043 0x275449588f30042 0x272c36689e90822) (w 0x259414986b90086 0x272c35c807f100a 0xb8467140218086 0x8fc285c2930b3a)) (q (w 0x20144b289d50042 0x10c4e586b900fe 0x29ac36a8e3e8043 0x2014010897b1b2e) (w 0x10c4e586cd00fe 0xb62010c6b9061e 0x26fc07281c503e6 0x1ae42f5830f0ece))))) (q (q (q (q (w 0x10e4bd8a4b0042 0x272c0e2c52d1661 0x279c2bc8e471cca 0x27546348a5683e7) (w 0x25945e589e90d72 0x8fc36889ca847f 0x27a401086b903e6 0x10e02189e71796)) (q (w 0x33c7148b751a05 0x1ae42f5830f0086 0xc3c35f40438042 0x29ec59b8afa83e7) (w 0x1be46b7887b1a02 0x4dc2af896506ba 0x50c0fd89cb03f2 0x136c08185270a92))) (q (q (w 0x17ac02180cd02de 0x27a43b089e703e6 0x1ae44ea830f1796 0x33c1c840438042) (w 0x7e63608ab2826f 0x8466241fb809a 0xea2010c0431362 0x1c44525404386ba)) (q (w 0x70e22381c2847f 0x2d6235cc04b13f5 0x6c08d46c190ee 0x46e00e811a8037) (w 0x20a00ec01d01a5 0x31404140d3822e 0x31e0638082818b 0x1622041c0e90105)))) (q (q (q (w 0x15e402a40e98b4a 0x105e3b08416822f 0x35f2239c59d08e5 0xd7c242457985e6) (w 0xa6c39387230e9e 0xa6405f82b2890b 0x10c641184308b13 0x1d9e1be82f3074d)) (q (w 0x29ac4c98e311a01 0x1cb243bc98b061e 0x1b1c4c448b5820e 0x295e368898893f7) (w 0x289a43bcbcb10ed 0x15cc5474a278a4e 0x295e52b898c8ae7 0x130c29489fb1769))) (q (q (w 0x135c40b86be93f7 0x1b642968989061e 0x1a1c4fd89850a4e 0x205c3b08992902f) (w 0x263c5e68876902f 0x360c0fd4817902e 0x21dc534ce1913f7 0x33f40a68a1c951f)) (q (w 0xcf440e87ad14c2 0x194c43788690676 0x1cbc41d8ad90ca2 0x264c5f28be3093e) (w 0x265438d8717131e 0x243c46c8bcb15ea 0xb845b388171136 0x24fc547895712da))))))) (q (q (q (q (q (q (w 0x1f6c4c188771c32 0x13f44c1481790ee 0xbf44598865130e 0x260a40bc877102e) (w 0x261443b85d90a06 0x264240bc1f3102e 0x1a8a41dc8171bc2 0x21de2eb828f1a1e)) (q (w 0x53246cc65f14b1 0x15250ec2e30526 0x1cd416a4a8f8bba 0x2b7432f806495f7) (w 0x2dc0ac811a80cb 0x2dc0ac801a816f 0x1754253869e8037 0x46e146806c816f))) (q (q (w 0x391c5e185090b9d 0x27dc65a4159934a 0x2f0c2e7837d0cbf 0x32d42e74add9c8e) (w 0x394587ce471786 0x125405b8dec9663 0xddc58581a90ab2 0x391c3058b31161e)) (q (w 0x27da0accadd02b2 0xdec00a4add9b6a 0x2b7465a437986f2 0x391c5e185cf02b2) (w 0xe3c5cd8e5c82b3 0x2f0c2e781590cbe 0x173a0acc2df1c8e 0x5641fc82e51786)))) (q (q (q (w 0x173a0acc9511c8e 0x25a41bdc2e710da 0x566723895102b2 0x26ba32fc613133d) (w 0xdec68b4b0f8c26 0xdee0ac8e4717e2 0x2cc61bd8bc31c8d 0x274a5adc6131379)) (q (w 0x184c31489270862 0x2dd61ef84dc924f 0x2d6c59884ff0b9d 0x2c2c2f64bb582b2) (w 0xada5decc531c0e 0x2b740728bbd0716 0xddc4fb88990302 0x2ef41c782b6977b))) (q (q (w 0x27dc1bb88990302 0xb7c723860b176a 0x2cc42e782e507f2 0x22661bd815917e2) (w 0x2ed60728db309e1 0x173c17283f91132 0x27c40ac8bf11662 0xdec16f838f1736)) (q (w 0xe2c24b438f9662 0x141c587438b9b36 0x2dc32f838b1736 0xb7c3058db5071e) (w 0xfe41bd8b351492 0x2fc459885cf05ca 0x2de723889902b2 0x5451f85010cbd))))) (q (q (q (q (w 0x2dc4fb883f16b6 0xfe444c8b351492 0xdec59885cf05ca 0x391c16f815917e2) (w 0x56652486a2816f 0x10620384090081 0x205a1bdc4630955 0x2dc54d438b80b6)) (q (w 0x184c4e9438f8db2 0x1a846298684892f 0x10141ee843c8d0b 0x2d540758083002a) (w 0x3cc67682f314ee 0x1016284865e87bb 0x28fa21ec37905ad 0x73c16d48998cda))) (q (q (w 0x73e59a8bb513f2 0x197a51fc19504a1 0x13fc2848b5b1a5e 0x2cc646d8a4911b6) (w 0x14245ad88a10cbd 0x173a32fcb3109fe 0x1b6446d865f1572 0x197c2e788db0e36)) (q (w 0x125e24b865f8db2 0x2d6a450c539189d 0x37ac4298ab989fe 0xeaa598c8db0c16) (w 0x1ad4197886105d2 0x1a842f180b7071e 0x2d6c42982870ce6 0x1264244819909fe)))) (q (q (q (w 0x1c4c30585591662 0x1b341d1852d11b6 0x1d545f842e98db2 0x13d41fc8153171a) (w 0x16e40d483e91b7a 0x5438486410b76 0x197c59286d90332 0x236c1a58713092e)) (q (w 0x2f1c1978d171ab6 0x217c53d8a250dc2 0x1b341d1852d10b2 0xba4367839d0db2) (w 0x178c49080b282a7 0x54c35a80b7051e 0xba41a5865f0db2 0xfe20a9cab911b6))) (q (q (w 0x311c624839d1176 0x2f8468b8c51124e 0x197c5828505161e 0x27c53d84ff16b6) (w 0x1b640a983e1092e 0x215c5128a61099a 0x197c592885910be 0x55c00a4153892e)) (q (w 0x2e141428c6f0333 0xb8c1fc82e99242 0x178c5f0804b1a2e 0x1ad428280b7161e) (w 0x2d6c36c88db02a6 0x12c174415389fe 0xfec1ed8a6285d3 0xe7606380fe871f)))))) (q (q (q (q (q (w 0x236a0a9c1530809 0x1b640a985cf10da 0xe8e0ca87a882a7 0x16e21d5c2ef1735) (w 0x2a7212ec5bd04ba 0x32021fcc8531ab6 0x289c36e440590f6 0x125e5568a7b0b5a)) (q (w 0x21bc43e8c490e81 0x1a8623084d68cbf 0x654159829311e9 0x279c40189e08eab) (w 0x200e36989e08f53 0x2b1a0f8c52d03e1 0x1d3a09cc1391712 0x31022b4c5690ada))) (q (q (w 0x28622b6c0c3000e 0x1a2c34a822f04a6 0xcec2fb8a7c84a7 0x236e519843a8bef) (w 0xdaa47aca7b0441 0x289453085c31412 0x27621b5c85f10ae 0x1b1c4634927977e)) (q (w 0x20146994a278d9a 0x149c5138b61032a 0xf8c4a986c713de 0x276c2ec89e30b3e) (w 0x28ce36689e90f82 0x18dc01a84d7144d 0x1f044ed85d90d8e 0x289e51986cd13d2)))) (q (q (q (w 0x27644f3864313c1 0x14dc66783589467 0x271c110886f103a 0x190c4ed89490d9a) (w 0x17645198e650bca 0x2e6466789629293 0x2724110886f103a 0x274c2f2894b0d9a)) (q (w 0x39944a489e30bb2 0x8472385d91466 0x28ce5cb89da9293 0xc345198b970f81) (w 0x25240108e650bd6 0x1f063e089da9467 0xf2c0ca89f51a65 0x319446382dd16c2))) (q (q (w 0x25242ed89e912a6 0x8216eca330b3e 0x2f2c16e88c78c8a 0xb745e58cbe85bb) (w 0x2ec170875485bb 0x7e4081897912c6 0x26bc4de81671166 0x205428184fd0b36)) (q (w 0x21a443987a314c2 0x331c36e855f10de 0x267c02689e31202 0x2f2c18789c91296) (w 0x176c4a482dd13c2 0x2f5a16eca331c8e 0x1b344f188050daa 0x25244cf8503135e))))) (q (q (q (q (w 0x231c16e8a330bb6 0xb763b082dd144e 0x176e4e586451391 0x9e613c862516ad) (w 0x281a16ec2dd03e5 0x1d844f742238446 0x27a45e989ee8eab 0x2092439c9e30ec2)) (q (w 0x3c55948c78a16 0xc4c5798ad6801f 0x1fac21c800b146a 0x1d1c02e849b0f2a) (w 0x28c44658c0b0d16 0x2ab44168843145e 0xf2c01a88df1032 0x14f41f1895309ae))) (q (q (w 0x2cdc4e885270a7e 0x230416e86370442 0x27bc30789b7126e 0x278c4f488730ec2) (w 0x7b404389ee806b 0x18344e88c11134e 0x278c4f482dd07c6 0x2d644f44307860e)) (q (w 0x30342b08c9687c7 0x1afc2ec807f13a2 0x23fc4db8925017a 0x167c30689371182) (w 0x2afc11640bd93de 0x126c05e84c31ba6 0xf8c605868b134e 0x11345748817041a)))) (q (q (q (w 0x6240c68193076a 0x27bc69888ed0606 0x1834518892d0ec2 0x27a416e830712a6) (w 0x24dc46088ff13c6 0x20cc5ed886f103a 0xd443487cf10e2 0xd43d9886e817b)) (q (w 0x2f44b589e313d2 0x2f46aa8952817b 0x2f41f189a6817b 0xd44388bdb05ba) (w 0x278c4f489ef0c1e 0x1b4c40b40358ec2 0x21b44f48035111a 0x25ac4a9898105c2))) (q (q (w 0x13462f89b703f2 0x6542858d24817b 0x1d52183c1b105c2 0x1c6c2f540bd817a) (w 0x2f452588b31a9a 0x1b4401a40bd9c22 0x1fa1f1c0bd154e 0x309c1e589d113ea)) (q (w 0x276c40c88691772 0x201461647558c3a 0x27145f3884b136e 0xb445a87ea90e7) (w 0x1134057881d0876 0x20a428c8d2710de 0x274463c843f0442 0xfcc1f8864f07c6))))))))) (q (q (q (q (q (q (q (q (w 0x24dc47f85bd1812 0x28e42f889c512a6 0x1d5443986af0f9e 0x1b144f789e90c3a) (w 0x276c2ce8aa7006a 0x2ea458f402d817a 0x6c44c08a4b17e6 0x276c4a9802d0352)) (q (w 0x1c8c1518816805b 0x6240c687dd15d2 0x20742408a9107ea 0x21bc2de8c09079e) (w 0x2ccc51c884b1a4e 0x1d544db8c0d07aa 0x23fc5d98be10f96 0x276c2ce84111182))) (q (q (w 0x187418186bf09c6 0x2a9c4f480dd13de 0xf566d0886e815f 0x254c05e80af0059) (w 0x2f2016c0bd1b06 0xf5411040af8fb6 0xf5436889d087ab 0x2bc4ed8953032a)) (q (w 0x25ac553803513d2 0xd40eb80bd005a 0x3482016c0bd154e 0x157c4e540af95ee) (w 0x111c0ed89c6817b 0x21f205ec0bd0abe 0x27640e1877302f6 0x359c4f389e1139e)))) (q (q (q (w 0x2f404e88d71c8e 0x2bcc2ec807f0ec2 0x29c67541d7805a 0x187c0c983b908f2) (w 0x6b426985190a2e 0x1f445ed8a551bba 0x1fdc5c3877b02f6 0x21f443d887f103a)) (q (w 0x249c0e184b10b3a 0x25444f389cf13b2 0x29439240a7917a 0x10ea052cd2709a6) (w 0x1f94052844d079e 0x1f0c32881491402 0x21bc3fb86f50df2 0x187436e886914c2))) (q (q (w 0x21a43e780a58a32 0x248c47586dd0816 0x187461d89c7115a 0x29c010807f03b6) (w 0x27405e81d70be2 0x176403f876111ae 0x1372053c02d15e6 0x29bc4c441d7818e)) (q (w 0x19f21f1c94712be 0x24440cc43f3907e 0x254c1ff804b1702 0xb9c49080e513f2) (w 0x26dc5f0896b1bea 0x142428283c1134e 0x94a0ccc9ed0d6a 0x3144698853d0b2e))))) (q (q (q (q (w 0x230436889e30dba 0x309c4e88aad126e 0x27bc30e8a7b12d6 0x14fc37244d383b2) (w 0x31846184597867a 0x24d417385a10bee 0x165c269895319fa 0x27b449b88c112d6)) (q (w 0x29ec55689ef0c3a 0x217c5ed88591562 0x104426189e90332 0x134e4f6825917c2) (w 0x29ec269892508b5 0x27bc30e819910b2 0x100c02a419993d2 0x2a6a22dc425085a))) (q (q (w 0x14ec5e344d38a72 0x211c48b459794f6 0x175c67b45978b2e 0x5443c988808b43) (w 0x1fc4368891f0a22 0x1b845a281530b56 0x221c3db8a7b0122 0x14415a818f118a)) (q (w 0xcd414a85970176 0x76c49b45979562 0x1b9603b81108bef 0x29ec04886cb02a5) (w 0x5440ba8a7e8eab 0x19c433e47938a22 0xbd41be834b0e12 0x23dc45c8a028ce3)))) (q (q (q (w 0x1f2e43588e28cfb 0x1edc14a879318e9 0x29ec19a86e10122 0x2b9c37280fa8f27) (w 0x1fc4088814911c6 0x1edc14a84c9017e 0xc6419a86e10122 0x15b4440853314f6)) (q (w 0x1d1c3b4875b0f2a 0xa5420983b30e56 0x116401385970f6e 0xcd4370812f0122) (w 0x2ac419a82b514f6 0x29ec04881530be2 0x104c39540fb852a 0x24422c85970eb6))) (q (q (w 0x30c53d83350dc2 0x9c07d84c90152 0xad453d86e1025e 0x30e5588295066a) (w 0x165c29c87930e85 0xcd437084590052 0x30c53d8091046e 0x296c5a28e0081f7)) (q (w 0xe0018075000a 0x44403b81490f95 0xa545a288810162 0x1e5439587690f6e) (w 0x11642cb80290e8e 0x24411b83350dc2 0x442002c0c314f6 0x5d4191832906ce)))))) (q (q (q (q (q (w 0xc07d8005000e 0x1da43ca85ab0fe2 0x1edc14a872b0e8e 0x30c11b80290b2e) (w 0x24419a86e108b2 0xcd4370853f14f6 0x1444002400394f6 0x1edc4718ae702ea)) (q (w 0x29ec19a86e10186 0x2c653d85a880eb 0x1400381751105 0x16ac3b487f100ea) (w 0x1b8411b84590e56 0xcd414a8a5b0122 0xa42cb87b714f6 0x19e2002c0b10186))) (q (q (w 0x33c5cd8d03100a 0x30e401640758622 0x26dc6aa8c5e8163 0x158428d40c3805a) (w 0x1f8c3a5843b020e 0x8bc129827b0f2e 0xf3442187cf16ae 0x21a4327864d07a2)) (q (w 0xf540438d27092e 0x24dc4e8843f0442 0x17c40ec88c111fe 0x7b44f7861d006a) (w 0x17944d3849f0b3a 0x27a401680c31552 0x2c401a86d10162 0xb60168e1913b6)))) (q (q (q (w 0x9ea01ac9b71956 0x19dc16c40b18e72 0x33c48b40c38ba2 0x141448b40fb89f6) (w 0x41e0ec8ddf019e 0xd8c35a850f1535 0x24dc14d891f1266 0x1b2c48786d10d8a)) (q (w 0x41c15e832f0da6 0x7646ef8d1d0312 0x14041bb891a820f 0x19da088c5d51226) (w 0x100c2e884f101d6 0x246c07d8390825f 0x242c08885ef025e 0x347408381a90312))) (q (q (w 0x217c5428ddf03ce 0x25c04986b30d6a 0x1b1449940fb83b2 0x377c3c4884510ba) (w 0x3ec49785d31256 0x34448b410783b2 0x13408386c50a06 0x3ec49785d91226)) (q (w 0x1b4c48740d183b2 0x14145f0891681f7 0xb9c088c907020f 0x884368891e825f) (w 0x18745ab884314f6 0x174c2ec892b1226 0x25c499812f125e 0x1a22068c6c501a2))))) (q (q (q (q (w 0x24bc17382378e66 0x1ad45298d1c84a7 0x34452642bd85ce 0x25c04981e28633) (w 0x165c07d43b3832a 0xc640d483b30f0e 0x3ee48386c51266 0xb840d48afb1215)) (q (w 0x1e2434481e305be 0x34404b8093108a 0x187434a8907032a 0x25c04c80fb1256) (w 0x24ba07dc6c51266 0x3ec5798319820e 0x54c5d640d181a2 0xb746bf869281f7))) (q (q (w 0x5ac48989171256 0x2641848865019e 0x13c03788b1012e 0x144039805300e2) (w 0x32640688107125e 0x21120b5c107125e 0x24ac16e86910f66 0x1bc45880970132)) (q (w 0x1cc0298071009e 0x184c5e680d100a2 0x1c4027806f1162 0x241c028807300a6) (w 0x24ca184c0d102d6 0x94c18483b38ec2 0x1a3a0b5c16b120e 0x24ac16e860d16be)))) (q (q (q (w 0x25c04c8af90ba6 0x22c42cf816b0312 0x1c4027806f01a2 0x94e028807300a6) (w 0x1e1c5568d310765 0x13c03788b11a3a 0x144039805300e2 0x3440b5818904a6)) (q (w 0x241a129c31901a3 0x5ac0c48253057a 0x24da068c0d1125e 0x23d4421416b8d9e) (w 0x25c04c861d0d2a 0x21b449586f10b06 0x14c06889310bee 0x1c40288073009e))) (q (q (w 0xecc436892b00de 0xaf6361893684a7 0x24bc0c886cf121d 0x242a184c93704a6) (w 0x79c0d481b10cd2 0x34449880970126 0x144039804f00a6 0x2a1449b806f00e2)) (q (w 0xc66184890710be 0x13ec0c48137122d 0x3940d4891b03c6 0xb944858ad10cd2) (w 0x2a1418489070632 0x24bc04b809310be 0x1ad20f1c93704a6 0x94c49781e3025e))))))) (q (q (q (q (q (q (w 0x78c15e893283c7 0x94c11b892e83c7 0xaf61a88e1a846f 0x1bf42ac856b1001) (w 0x2d2c0d482d506ba 0x34743c28a611472 0x247c17582bd0312 0xfc48586550d8e)) (q (w 0x34449886c9121e 0x1b144588253125e 0x13c0378237120e 0x144039805300e2) (w 0x29743ab403f83c6 0xb6c27f891a846f 0x6c448581a906ba 0x1ad442f8a8503ce))) (q (q (w 0x25c0498253125e 0x13c02980d11262 0x1bc038805100e6 0x1ad442b8a611582) (w 0x78e0f18253125e 0x22bc4838191121d 0xbd40f1891b06ee 0x79c0d8890b0352)) (q (w 0x24cc35a885f150a 0x24c129892f007e 0x14c0688931012e 0x1c40288073009e) (w 0x94c497812f00de 0xa240df848e807f 0x346144848e8127 0x27e402583fb0739)))) (q (q (q (w 0x244c48b80e5161a 0x13fc28485051236 0x41c48382e31216 0x41e16f803f1206) (w 0x13c4490849106f1 0x246c097c0e51ad6 0x78e01f890309fe 0x244a0f3c1070d69)) (q (w 0xc2c6a342538a12 0xa3c284891305b7 0x2994495803f1206 0x41c361893706c6) (w 0x442184c1e31216 0x24cc0f38859000a 0xa3c16d41118612 0xb6e01f890303cf))) (q (q (w 0x2f6c349864b02d5 0xb6c49586b510be 0x25c04c8111121e 0x17742e54097820e) (w 0xfc48180971246 0x19040838236812f 0x94c16d892b012e 0x243c1fb8936812f)) (q (w 0x78c48586d30d96 0x215c50680970352 0x24ca04cc1070d6a 0x24dc2c186c31abe) (w 0x242c083890f07ee 0x29ec04b81a903c6 0x1c4039804f1162 0x25e028805300de))))) (q (q (q (q (w 0x2cdc2d68d211505 0x1b2448f893302a6 0x22c42cf80970daa 0x2ab453d8a0d0132) (w 0x41c35a885910ae 0x1bc0388073009e 0x24ba04bc05100a6 0xfc48180970622)) (q (w 0x240c04b892f0062 0x7b44974099807e 0x41e01f8903012e 0x14c04c81db1261) (w 0x1c40288073009e 0x30e4495404f80de 0x240c04b892f009e 0x13e0838933007e))) (q (q (w 0xc340278b97126d 0x25c497803f1206 0x2edc24386a6807f 0x1463b089cc809f) (w 0x2eea029c5e319ed 0x1d8447d406f853a 0x23cc4668b990c3a 0x76c47d407190da)) (q (w 0x237455386c711e6 0x232436688ff09fa 0x156c3fe84e880e7 0x12dc01d8039007a) (w 0x2342039c07311d2 0x2f041104097901e 0x1c3c47488fb11e6 0xec01e86cd0e16)))) (q (q (q (w 0x76c38b88fa8133 0x23ca04cc09911fe 0x26604c81078e36 0xf601d803d0f19) (w 0x2392088c09911ee 0x23544668073025e 0x23dc08882e305ce 0x2f8447041118132)) (q (w 0x142446e416b8a0a 0x2640b588f683c7 0x334a04cc11111a2 0xb7c4fc83ff06f2) (w 0x78c03988e5007a 0x233401181e280e7 0xf417182e511a2 0x214a01ec07311aa))) (q (q (w 0x1ce07284ef1222 0x334a088c57d0d01 0x23da0b5c2f506fa 0x264559803d807a) (w 0x26435e41e391a2 0xbec4074099807a 0x1ec401e809905be 0x1c40f184cd1056)) (q (w 0x13344128aad03c6 0x363201ec59d007a 0x1e240fc88d105c2 0x309c281886f11c2) (w 0x23ac45988d50c3a 0x125c4704071807a 0x32ec2cf8bd91086 0x187434388ef05ba)))))) (q (q (q (q (q (w 0x13403888e90da2 0x1c4447f87db11ba 0x23ec01e88eb03b2 0xf470c88ea809b) (w 0x26620188a480e3 0x41c02680711199 0xb841d1404d8e2e 0x23441498a81119a)) (q (w 0xe44598ab311aa 0x23ac026803b006e 0x237201bc543007a 0xf447580370fb6) (w 0xe62ee8098806f 0xee01b850911ed 0x238401b850511ed 0x2cd4524878a809b))) (q (q (w 0x41e383892080e3 0xbe42ee838505a9 0xe446e41e3838e 0x23220fcc8e50a12) (w 0x13fc0fc4237806e 0xdc47b803d11d6 0x94e1a5801483f3 0x23da01dc03b11b9)) (q (w 0x25a16ac0370d6a 0x8dc4728be119c2 0x23ac16a8857141a 0x25e01d804d007a) (w 0x2f840fc8ce118f5 0xdc47b803d11d6 0xee02680970076 0x23dc01d84ff11c9)))) (q (q (q (w 0x2dd46cd4037806e 0x282201dc0cf1c16 0xec6ac403d8c82 0x2de4052404d8046) (w 0x1b744348a610f9e 0x14cc258861d0816 0x2dea04bc03f006e 0x1365f0804d05ca)) (q (w 0xd44052ce0b16f5 0x2a6c19780a483f3 0x2960fc897f009a 0x2942938d03081d) (w 0x48c0a340a583f2 0x27c20a3c3230656 0x17a201dc6b30076 0x8de24a81f98ba2))) (q (q (w 0xb5604683950dcd 0xb341b58e650f81 0x13b41f484030d6a 0x58c1d242cd8b0e) (w 0xb340448ba71b52 0x1b2436282b705aa 0xd44052804d0602 0xb36011803b0d86)) (q (w 0xec361858709dd 0xc0458a80ef02da 0x8dc63742d5859a 0x2341ff8b0b1186) (w 0xadc07b80ef05aa 0x8c18086b3162a 0x8de16683510076 0x109427783ff0b0d))))) (q (q (q (q (w 0xb360b680f701de 0x11fc1388bfb0f99 0x12a43778467059a 0x19c15c82c90c66) (w 0xc0436182370e32 0x1b1c1a8803b17c2 0xb2654f8556846f 0x13c46f080d517a9)) (q (w 0x100c35986cd0332 0x1342ac86d50592 0x66401d8be1014a 0xb2611b86b30d9a) (w 0x1b345f08403034d 0xb24276803b046e 0x3bc15c41a78076 0x3bc27842cd89e6))) (q (q (w 0xc046cd82b905ab 0x10ac07a84f085b7 0xb6e6f282db0952 0x11943208aaf0069) (w 0xd615c86cd0742 0x3d422d845d1cf1 0x12a401a855909de 0x5bc5f0804d0602)) (q (w 0xa1c3598de50daa 0x5b401d83ff002a 0xada01ac3010726 0xc266cd806d033a) (w 0x1b44351803d1965 0xc24254845b08d2 0x215c5128a610b86 0x3dc06286b510be)))) (q (q (q (w 0xffc00a8287006a 0xb6c1f4840307f6 0x5b40d38de50daa 0x134011830102de) (w 0x1acc366803b014a 0xcac1158d44806b 0x2ac3ca87f11802 0x120c647807b015a)) (q (w 0xd8c65e8c6d029a 0x1edc14d8a090d06 0x24fa01ec03f006e 0x323a055c98b1482) (w 0xf40a68483000e 0xa6c504868306c6 0x298450685c30156 0x216442f8857144a))) (q (q (w 0x2ae01f80370d6a 0xfa421580f109e1 0x379436684e30156 0x216207bc4a90d66) (w 0x2c9435a82bb148e 0x13418083cb0da2 0xb6e1f480aa834f 0x8c07b81a70846)) (q (w 0xec27180a5009a 0x12a43598de50d9a 0x3de36a803b0b4e 0x3160628d9901f9) (w 0x13b41f484030155 0x1c7416482630686 0x8c180806b01ee 0xec27180a5009a)))))))) (q (q (q (q (q (q (w 0xd411b86b30d9a 0x100c36a80aa81ef 0x294026802307d2 0x69e366803b09c6) (w 0x29ec659803d1c91 0x298442f8a2510b2 0x98e35a8857141a 0x2d22184c0e314e9)) (q (w 0x98c06a86b5053a 0xe941ae86d109e2 0x13b416485a7050e 0x138c052804d0046) (w 0x325400a86d517c2 0x8dc36681a70612 0xd407b8d9b0076 0x10c37c40358602))) (q (q (w 0x10e35981990e3a 0x3de1d4869d0749 0x10c07b835d1c81 0xa046d281f88087) (w 0xea41d280f70e02 0x1564021885306fe 0x298427683010d66 0x13401186b510ae)) (q (w 0x3de11b803b17c2 0x9a41bf86990e39 0xa040ce83a5075e 0x38c065801500da) (w 0x107406281010206 0x1acc07b83fb07fe 0x31611b803b0602 0x86c10c81d504e5)))) (q (q (q (w 0xfa41ff80ab002a 0x3de34b85d509c6 0x69e196801b09e1 0x1fc20eac2d5057d) (w 0x7e614d8683181a 0x2c940fc81a71965 0x12340ea823d0c12 0x3dc16685590b0e)) (q (w 0xc0434c83970d2e 0x5b40b780a50046 0x217c5128859006a 0x2f8435a885714c2) (w 0xa342ea804d0076 0x7541228e0681ef 0xb6a0d3c3ff059a 0x161c00a82cd06e6))) (q (q (w 0xa3407b83a7034e 0x13401183010baa 0xd401d84e3014a 0x2e8c16640f782da) (w 0x75412083a6834f 0x161c37c83ff06ba 0x66438e81a70ab2 0x1ad442b8a6101ee)) (q (w 0x13401183010d66 0x5b401a82370076 0x75637f83a681ef 0xc04429828106fe) (w 0x94a0fcc16f00da 0x7e427681a707fe 0x5bc0b6806d01ee 0x8c18086b3018a))))) (q (q (q (q (w 0x3c415c40c58076 0xd2c1f284ad085a 0x305427783ff002a 0x2f8418084ed174e) (w 0x108c48a81a081ef 0x32c07e82bf09d6 0x1c4c14084ad00da 0x8c18083a9074a)) (q (w 0x214c1bf857d17c2 0x13c407a823a834f 0x1b414081d481eb 0x214c1bf81a702de) (w 0x1c7207bc30101ee 0xea41d280cb0236 0x13ac0b6816301fa 0x1c72065c3010b0e))) (q (q (w 0xdcc1d483a5050e 0x2ac27780e3002a 0x46e35984e30602 0x3bc6cc819d057d) (w 0x46c0b7806d09de 0x100c1fd83ff0196 0x8c18086b307d2 0x3dc11b80a5009a)) (q (w 0x32e01d8035018a 0x46e06584ed0075 0x161c63780f11459 0xd406280f701c6) (w 0xec278811b0076 0x391c5d640c58196 0xdcc19640cb9c3e 0x100c1ff80ab002a)))) (q (q (q (w 0x2e9c276801b07d2 0x294026802309de 0x1a401a803b09c6 0xd2c065401b818a) (w 0x100c1ff86cb002a 0x1acc00d84ed174e 0xd404e804d0046 0x60c01d8be1046e)) (q (w 0x5b407180fc8037 0x2534548895081ef 0x2a1413a885503d2 0xe940238aad14f6) (w 0x3d411d885910be 0x11e35985e90d6a 0x174407187050b0d 0x3d620184f11ba2))) (q (q (w 0x214c1bf85e7008d 0x3c40218b8e808f 0x215c53084f101de 0x10e2ac80470d6a) (w 0x161c1ba815d0659 0x1b2c06540478156 0xffc02388530bce 0x28b407a804307d2)) (q (w 0x7c0c181810036 0x13401183010d66 0xd404e84e3014a 0x62401d8be1046e) (w 0x31403580230342 0x397200dc301056e 0x6c197809d1536 0x2f840268237006a)))))) (q (q (q (q (q (w 0x261461e86828037 0x306c4be401f92e2 0xd64f6899113ae 0x264201dc52113b5) (w 0xfc50240438e06 0xdc01f8b2a808f 0xfc01b8740809b 0x2ae01f8938814b)) (q (w 0x286a062c03f0e7d 0xfc3a140cb807e 0x17601f805c81e3 0x1caa07ac03f0e8d) (w 0xfc03d40fd807e 0xfc3a2407b806e 0xfc396411b806e 0xdc3a5415d806e))) (q (q (w 0xfc3a74183807e 0xfc50041a1806e 0xdc38f41a7806e 0x7a601b872683ab) (w 0x7e601b803f1995 0x3210cc0370e45 0xfc647400d806e 0xdc04a421b806e)) (q (w 0xfc01b8cb0812b 0xdc01f8d76846f 0x94e01b87248477 0x98e01b803f0f31) (w 0x325a0a8c03702a1 0x3112134c037007e 0x363a139c037007e 0xdc1184281807e)))) (q (q (q (w 0xdc1a34231807e 0xfc2674287807e 0xfc65342b7806e 0xdc1af42bf806e) (w 0xdc59642c9807e 0xdc1b742cd807e 0xfc15442d5807e 0xb6e01f8cac8553)) (q (w 0xc2601f803706ad 0x46601f80370231 0x2862188c03f1971 0xfc0224319807e) (w 0xd0e01f839a808b 0xd1e01b803f17d5 0xd5e01b803f0bf9 0x492008c03f0021))) (q (q (w 0x1fa2092c03f006e 0x10c21afc037007e 0x1f221b5c03f006e 0x44a1b7c037007e) (w 0xdc62c4113806e 0xfc242437f807e 0xfc55f4385806e 0xfc32f4393806e)) (q (w 0xfc2b44397806e 0xfc644439b806e 0xfe01f867c8743 0x31201bc03700dd) (w 0x754062406f8306 0x145c34183428747 0x201c437887d0a32 0x253c60c897c8687))))) (q (q (q (q (w 0x14bc07843b398f6 0xfee28e851b02a2 0x2732205c58506fd 0x27045b9855b0d9a) (w 0x1076021884a881f 0x108e389837d0e11 0x10ae0728d151091 0xb6416b81a918b5)) (q (w 0x10fe58889de8863 0x116e4f68a5f13b5 0x25e222ec1530db9 0x11964ef896305c6) (w 0x23c221fc2dd087d 0x2e1c3a685b908f2 0x11d437a887d10f6 0x2622234c5a50c96))) (q (q (w 0xe0c04244758d92 0xe0e3f281a6810b 0x66c377854f01e5 0xc146e2419b86a2) (w 0x11e603584e0860b 0x33c42786ed0609 0x11fe3608c1e860b 0x682241c363102d)) (q (w 0x83c0ea44858fbe 0x834105837e890f 0x123e70b8444891b 0x6da254c54d1bcd) (w 0x3642264c1a10f02 0x183c5ac44cd8c1a 0x133e4e489cb05ba 0xb2270ca090991)))) (q (q (q (w 0x13ae4e581db0e22 0x13ae2758e19138d 0x30e427581ed139d 0x1cf40d041ed986e) (w 0x143e36483e289d7 0x14864cd87db138d 0x2d3a089c4cb0225 0x140c29044cb954e)) (q (w 0x273c26589cb03b6 0x1acc02844cb805a 0x7b402d40518996 0x1c5c36488171566) (w 0x167c24b88428997 0x187434389c9099e 0x133e32881a6892f 0x7b402881fb1355))) (q (q (w 0x76c4e3830310ca 0x148601684cb139e 0x26ac4cd86d3092d 0x1f6c26589cf00a2) (w 0x132c4e781db138e 0x7b429083e3005a 0x21b44e54051805a 0x7b65e5805180a2)) (q (w 0x521f1c2f9105d 0xbe40b684979586 0x1acc4f98a8f0096 0xf7c251842c8997) (w 0x80c12082048947 0x40b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1878070871990951989),(2,229256563482677),(4,92367500042293),(6,1842008533760098308),(7,1139547609218228405),(8,6247190154822971281194417232568324),(9,127006143865001),(10,13825851550),(11,1720497661725335607),(12,8560068465856640999560),(13,110513133887609),(14,954870335467126933),(15,115460459508478611347726420),(16,16712073328),(17,13490364585),(18,17717329929),(22,17047691390),(23,544968543952085028),(24,136904701313193),(25,14647174186978827886626),(26,628948501844129330158283505746),(27,1787965339641208836),(28,127008023060649),(29,115461787755116711727906910),(30,8458710684609197477786517288443938),(31,614054530138126393590352691218),(32,8892375605649576878231),(33,1116994974384062515),(34,51177793126404014208789262432135839748),(35,255039224581488759049782706180),(36,11953868503918762827842),(38,7017978670445036409790575547867140),(39,77380144857964063271477424),(40,139654688620634),(41,9445818464107209760937),(42,136355080093915),(44,37782326334113491792052244),(45,139650057699387),(46,1842014031989407748),(47,17114800360),(48,32643506157037429142757417),(49,1720571878760570927),(50,14094924830806597451855),(51,1139543211507351725),(54,13691617436),(55,23576857594774246886965252),(56,1085495069048905911),(57,140202162446505),(58,1135044009590694057),(60,13503521126143666995231),(61,222656339492894),(62,127558851878951),(63,136904634491092),(64,10920747242002669969446),(65,968380584794800279),(66,140201558532279),(67,4612194985665668800585),(71,55617229322867031479206024),(72,1711436585125765173),(73,6789226072976022331528),(74,351306061917175836),(75,38388006967741344731799556),(76,127558852731081),(77,140200014897321),(78,138553096568925),(79,210015244574799),(80,614074481177551579073395228692),(81,1252047977422446613),(82,940872817863847750213086461956),(83,76775977105058132242374824),(85,255039224581425708654999519236),(87,1724947384008138837),(88,115463631965613179963539496),(89,70126183945245990998884521),(90,9335137989766126436528),(91,1135035760232996921),(92,1148544913002537129),(94,76776087785532471244742751),(97,71032915189935411398230174),(98,1747438439814627332),(99,117111008805013),(100,7383678546518012194749183076696100),(101,1769956437951479812),(104,6789181034780524044424),(105,986394983572717723),(107,138554236698714),(108,1252047977422446610),(109,8892375605648972914857),(110,16980582581),(111,1085495069049077975),(115,1603402427918065771),(116,13355929156956256428111),(118,9372081028507381710933),(120,1783467236833591300),(121,117111680049321),(122,1823999633479925764),(123,118209849319572),(124,122609909481630),(125,1053911040402358328),(126,1805985234970443780),(131,140203236450487),(136,9445881516149851152574),(137,1416249783722873482257833098845181039866093604),(139,8855491125801930940616),(140,940872817863699114383624331268),(141,220457316237342),(146,36267367550848847772746870389987736727366463242244),(151,14429905065),(153,124522753891449939326877716),(154,900819992307507257),(155,117110270763172),(156,4685981958111075426342),(157,77380587593335382176366773),(158,77380550681814691420242096),(163,777511577262194832877031866391),(166,115463853326510728799469599),(168,1787979085415464964),(169,15704498285),(172,72846488539946319787458718),(174,224855362748446),(175,1896136403697107047),(181,17114521783),(185,195720317820963),(189,8539208914063286591853024137355333),(190,9372081028507381448758),(191,128451984121095870547787811),(193,213860246470686),(195,842268249215500451),(197,139652204839033),(200,563016477834649641),(204,1144052860462170238),(205,9445872503452903841961),(207,127244054709397895025958953),(208,217708537167902),(209,39216972425023949205077171292744253602),(210,1040449724912951465),(211,215509513912350),(214,1612349146650714147),(215,1612358492499599401),(219,10846928735012546469922),(220,10847144907794660253730),(221,10847144912193109418018),(225,115461787854225593566183548),(226,572025879535648859),(228,9298240003518382465110),(229,114856808138313647308800092),(231,15503909047),(232,819750800968704162),(233,1035923583082487970),(234,1751936541212688388),(235,117111143284898),(237,69827377897575),(238,131955623403632),(239,12027736557651680100423),(241,1148544912062865577),(243,132504641413286),(244,1787965338231652356),(245,139650527117436),(246,16711893082),(248,1711436583984865325),(249,2040040),(250,6789181034780524052616),(252,225330175238654026754770034692),(253,1121513418626867368),(255,8892371076208338976932),(256,1053952271551668296),(258,8560118007651766681736),(260,120960574849045),(267,110512261218452),(268,1769950939722170372),(269,51509836397080758508655971241354838034),(270,1711436585461260333),(271,8892389116999288594608),(272,208915598811227),(273,9408911461311208562857),(276,4686036005155968368732),(278,1459212463790161989),(280,37480500743609352773345321),(281,1657386792661942317),(283,314460346836157933512206548996),(285,1765480878152605755),(287,17114800311),(291,1117009269243183173),(292,76168968220261088685293666),(295,1914091971288031279),(296,115463336817676664395079716),(297,216060678782980),(300,139651399532665),(301,14315177848892333588552),(302,1612345298024710191),(304,9445818463007429484711),(305,2804202359321729925138),(306,209464213725252),(307,126456052408487),(308,562164749229097570219685738814962668101636),(312,9445818463005819003055),(313,68623971425746554798507030023783464990),(315,1080981572541161584),(316,13577366650330957586473),(317,1369121227842879528),(318,1369155862660497452),(319,1369155862660481064),(320,32946032764349315459284996),(322,8892375589154754781353),(323,113945944534685603877838852),(328,117659824545844),(335,115463853722866528939343927),(340,8458074322377180927585273235472421),(347,1751970081485447198),(350,139100503318692),(351,225328059175747842285173432324),(356,1765453939111059511),(358,945824577541351404649922805790),(360,9372081028507381481530),(362,4648930821983982436382),(365,22971841336692315527544836),(366,136905305702511),(372,8892375596852544200873),(386,9482765986102764806313),(387,7858776876402015076393),(388,382843905034723349),(392,307042983687591149205452980228),(396,22971398560786952654913540),(397,52178243255081260602010120081843200026),(417,69787045954241170062310506688334430212),(418,13691756731),(419,25692219515670119061798916),(421,140203907596463),(423,1482909),(425,139104395952301),(427,7707630123940714502692449447952388),(428,8855491124149307170868),(429,33070154573203964195338958588485237834499903291426),(431,2576101250941131395784070798860322),(437,567654465922341199449848743887566182514692),(439,2877975834164675854366),(443,118209782390950),(444,13825990839),(445,121510062309576),(447,264946674236686412472698241028),(449,181974409265182),(450,427412432859333708665878816354712972050436),(452,948299853193923863182257569851),(453,1144051207033487528),(455,8560257641232595443881),(456,100617461989524),(457,3858471301544345691677519588121253200085139460),(458,1144028117624897718),(459,1039908021006678172205150806020),(461,1783477685348655150),(462,7859186774893921484936),(463,8892402629997261095101),(464,2804103275731411501060),(465,22972025741072761161400324),(469,117110606323893),(473,1116992775226982457),(478,14462634706242028232770),(480,139654621479038),(481,127243058445614023782727747),(482,1612398075589779559),(483,128656283213930),(489,1612350795918270511),(490,563012082741239844),(491,4685936919366223913033),(494,7933059322881624154281),(496,1144052859521712237),(497,905324141758120084),(498,116561924366530),(499,4686036005156035461182),(502,1715923141249335328),(503,572019281995948105),(505,1040444776372437175),(506,12027664488512367419458),(507,11437553315291949621286),(508,140202162593966),(509,7017946483096730252800011519868932),(510,136905372786869),(514,1873567271155982423),(517,470968576149794289299264083614695965310980),(518,109963377287222),(519,136353804124255),(521,208915598319661),(523,626470505186066960744297521211),(525,1153054008510062752),(526,124830741298040616528920658),(527,104465887043750),(528,138554169589859),(529,1148550412104351927),(531,139103053766828),(532,1135026967226851414),(533,77078171589914096511033464),(536,55617339886213690209132638),(542,113262047191190),(543,1080992561953177711),(546,115457101728133599696740407),(547,1144052858447954015),(549,109963243364404),(557,76775940166486703441641510),(558,208922913775708),(559,113262516986030),(562,9150639002940380889145),(564,4685981960860928368719),(565,15906545869),(569,13578415989046484197455),(570,139102851383354),(571,117659824365620),(572,138553297944749),(575,314470926191660846905205416009),(577,1121498570319978551),(578,179775386009630),(579,117571983858024474969522180),(581,14295670953),(582,264946674236744958718098243588),(583,38387342839918692766507049),(585,1076486768202145989),(587,70125298424969808561029256),(592,12396716465226540220488),(593,8560248630735074304136),(596,76473265872657529357803684),(597,114912791199944),(598,131955422773452),(608,14757800630218742456355),(611,1486240109874995269),(612,23576045938032805247467550),(613,66196584758206634898235513),(614,4169459615446140887081),(615,14462819373070820950046),(616,93090424367598141247471652),(617,4612231004014105788445),(623,1878059875398467634),(624,63473212937119781566489762449450090526),(626,963872586918969395),(627,1468225710895726663),(629,145690525548574),(636,120410885242938),(645,15385543880822936215593),(647,9335034384983121715290),(655,1080980472223924305),(657,4612172440176251281444),(667,1603350194001715241),(678,16980213949),(697,1720444884227907663),(698,1720444882482815007),(700,127558852468905),(704,1157562005646704694),(706,12765570287405265018909),(708,11363577186163292930067),(714,38387453497865138430525490),(720,9445818464107210006697),(723,132506655056073),(724,208915598368797),(735,9187528014422650347573),(736,13208765064918489423970),(737,108208232837426736717086790),(738,72544183072829204031111222),(739,9297996782744386895935),(742,1044962121572933815),(743,1135043461243666541),(749,8855491117548680634458),(776,8855482102657811251336),(780,1116962534630088758),(781,1720444884228071486),(783,202317723713613),(784,1603343596663513133),(789,1860040527677186101),(790,4686036005154961473596),(792,132507057873052),(795,138554573168874),(796,4612194985665668710460),(797,1044962122109862046),(798,1153044112771252383),(799,1135039063399309484),(820,140200014946470),(824,1153061708514443447),(829,4464382312605236477972),(831,195720250826797),(833,1720444882952609847),(834,5192925804921273150664215358734510),(845,2974043),(848,120960574955725),(856,1927594522087743541),(860,905324141758120086),(861,138551887888505),(864,1724940787072729161),(884,113262516822174),(893,4685968447312394436646),(906,94569275646117),(912,25502392397),(916,1603343596932210761),(919,4612194985665668808784),(920,572015983461122086),(922,8560329686730864517286),(923,1153025970024030367),(924,1720444884227596335),(925,1720444884227678255),(932,126940605530679197676290068),(934,3416427),(936,314470019054511214022663528498),(937,124825206662251983023669283),(938,1878141240735129653),(940,3252501),(943,3252503),(944,2072825),(945,3186971),(946,486442641329258546),(947,9445881487010645278889),(949,130869835760325128897200163),(950,127243058301481241373081635),(951,126034132481866612198375459),(952,1607854893543809118),(953,572019282264440900),(954,14094366441079263076446),(955,123313754401981196552126482),(956,233103042428978),(957,231453774987314),(958,3514715),(960,3252519),(966,544992184458739750),(967,3186987),(968,3219755),(976,1603343596931948585),(977,3449141),(979,3547445),(980,109417084915129651878133802),(982,3449143),(983,37782916801080430097506354),(986,3383611),(987,3416379),(991,3547451),(993,210015244501039),(998,1139515721300426910),(999,3383643),(1000,3416411),(1002,3219781),(1003,3252549),(1005,16711999689),(1007,3252551),(1009,3187019),(1014,57730893855043106707750962),(1015,130304208838818),(1016,229254751731762),(1017,139104396091548),(1018,1657386792661884976),(1021,10183012602437211217941),(1023,1053941276435390516),(1025,138551015473258),(1026,136903896244405),(1028,886454532439454422123831173156),(1030,4612172441275964235802),(1034,3514721),(1035,16711630906),(1037,544994935116857380),(1038,3449189),(1039,3481957),(1041,229256563843149),(1043,4686036004055584063548),(1046,3383659),(1047,905324691513933972),(1049,3481963),(1053,14228602938),(1055,1040435979876753583),(1061,227055728476210),(1062,7010609525906256240800),(1063,139103053717676),(1064,824258248886730900),(1065,140202699579566),(1069,594275298788421643018084974648),(1074,136904701452472),(1075,828761848514101396),(1077,1342130966160039973),(1078,2040049),(1083,72846562344937012799799465),(1084,68726657818669),(1090,1243039682212888597),(1092,495455339551440964),(1093,527421698712905554112838803506),(1094,4612194957624632320041),(1095,563006583974764585),(1096,136353804615732),(1098,13355938164705535516714),(1100,132506654990537),(1102,9335137973273452019881),(1104,1711436583984865309),(1106,127558852731078),(1108,12765570287955625025562),(1113,136904701567159),(1115,14295793821),(1117,14429937847),(1119,1711436585461309493),(1123,13245721568272628228137),(1127,7859249834636969795720),(1129,7859249836836194402440),(1131,9372081028507381694548),(1132,13208440770560141156425),(1133,11990861072357764194370),(1135,195720318378052),(1137,11585118262331840045098),(1139,1603407919570575428),(1142,13135225823437870047300),(1144,13355951675504417628234),(1146,229256563925083),(1148,8855491066420986871864),(1150,3984938117768413618217),(1154,963872583362273338),(1156,11437233557519181594646),(1158,1044948926493917320),(1160,100617059377302),(1164,132506654728361),(1166,1612358492768493638),(1168,14899929271),(1171,9372081028507380973679),(1172,15385070979222629425188),(1174,1630365194897940554),(1178,544994935116832809),(1184,120960573808661),(1198,38387564223372723652878391),(1236,14363033800),(1272,16644751572),(1273,14362935417),(1274,14295793845),(1275,118210252169397),(1276,14430027959),(1277,1121523315103932584),(1278,3121509),(1279,563016481458847800),(1283,127008492937417),(1284,1720444884026351671),(1285,2761035),(1286,3383607),(1287,7822239241349198676025),(1288,7379517383580169338937),(1289,139649251500085),(1290,900819993112813625),(1291,628949711433734454281432170556),(1294,115463853326546462927396895),(1295,106664910143639),(1296,14698586269),(1297,93695551328666912121307177),(1298,3481959),(1300,3088741),(1301,1630363545428901930),(1304,1630365194897940522),(1307,195720318345252),(1308,3383655),(1309,255045269358160792482652389396),(1310,10920936392637800587272),(1311,115463336817676664797782057),(1313,4685954936513512489010),(1314,195718640336932),(1316,132507192058014),(1317,17181909175),(1318,1085496718383702182),(1319,138552828035196),(1320,115461271264297046370148446),(1322,195719982514212),(1323,102261695660090),(1324,13208364209366475857993),(1325,208915598630972),(1327,544996034964029478),(1328,3383679),(1330,4686017992406457630776),(1331,140203236188329),(1332,136904701550773),(1333,16980582584),(1334,4464364296557258113044),(1335,69822948220969),(1336,127558852329583),(1337,9445818436615727816864),(1339,104465887043734),(1340,210015244476478),(1341,3416445),(1343,11585118260682169860122),(1346,3481897),(1347,3137899),(1348,4464607518428148195369),(1349,4685981960860928294960),(1350,139653748342842),(1351,1117020815391006889),(1352,1603350194404778020),(1353,314474552895260648106686373943),(1354,210015244378174),(1355,136902688022697),(1356,4612167960218540089417),(1357,563016480049299512),(1360,572023679438274616),(1361,3449209),(1362,120960574922953),(1363,16712081609),(1364,16712007849),(1365,544997684500004920),(1366,3416421),(1367,572023680512278584),(1368,3416373),(1369,17181909173),(1370,210015244394575),(1371,14093884488296753127486),(1373,1878102211830980715),(1374,4685968442364458041376),(1376,210015244443710),(1377,8560118013149727498376),(1378,102816686727318),(1379,1612358493171146790),(1380,196819494158374),(1381,196819964190790),(1382,136905305579689),(1383,15532644931812305838116),(1384,140200014946454),(1385,77380587593332631518388400),(1386,136904768413877),(1388,37782326334113491792052260),(1389,4685914399168258334775),(1390,118211325911221),(1391,1035941177416278213),(1392,98959737905157),(1393,23892639749),(1394,1558296054712688666),(1397,1607847196761096272),(1398,130303403532450),(1399,9371999958214516793416),(1400,32644797429120939409686569),(1401,16712007861),(1402,2097401),(1403,3137917),(1405,1044962119492493478),(1406,16980582583),(1407,27918278712),(1408,1085495069049020623),(1409,767594764003532456677125578802),(1411,1720444882482847799),(1412,130857387474983),(1413,999917328669417622),(1417,1720444882751512638),(1419,77380661380308926490812592),(1420,139104864895071),(1421,8634112156673470488634),(1422,4464621033075925188664),(1424,104465886945446),(1425,1720444883556589615),(1426,15705358435),(1427,6752323574330410852500),(1428,14295720117),(1431,128657088520298),(1433,1711487719396319340),(1434,1499295),(1435,208915598762076),(1436,954862087989067925),(1437,1071983719337238697),(1438,7343049350197241128486661276581930),(1439,1855551773201891388),(1440,195720653922372),(1441,1891581670068150334),(1443,195720251088973),(1445,1612358492768493606),(1446,208915598770261),(1448,1603350193397932105),(1449,23891640325),(1452,1657386792662171721),(1454,210015244632151),(1455,202867143884836),(1457,1720444884228071511),(1458,131405465313438),(1459,102266796671027),(1460,226506643882020),(1461,210563725279268),(1462,195720318378020),(1463,29621708125842119395303462),(1464,9298240003517442941000),(1467,1657393389933281360),(1468,1720444884228071518),(1469,116560447348790),(1470,936859236566106183),(1471,1612349146650828835),(1473,1044945626281091236),(1475,3449191),(1477,138554371817629),(1478,13208364209366475661353),(1480,126455917600820),(1481,6789190041979644567688),(1482,77380144848956864285180080),(1483,17114800312),(1484,1603340847884443689),(1485,117110606332085),(1486,1720444883825385534),(1487,126038375449184045097173028),(1488,1612350796187099206),(1490,1058472920455176358),(1493,1080978822823182531),(1494,563016481123303480),(1495,209465488818270),(1496,1324112719359836199),(1500,195720318345284),(1503,9372081028500267327591),(1505,16712081589),(1506,140202363011130),(1508,2842939),(1509,2089209),(1511,7464728953445410921605874303123504),(1512,117108794171540),(1515,8633913994994082898026),(1516,508967238213738569),(1517,3481969),(1518,4612172461069388365874),(1519,572019282264440905),(1520,1745077),(1522,837768498012176421),(1523,4612172461069052846130),(1524,113262047191214),(1526,4685981958111276711986),(1529,141299929243814),(1530,9335137998565172445353),(1531,8855274923878597517424),(1532,38387564232380472663433271),(1533,14429970591),(1534,131957302050973),(1536,11585127268431583174682),(1537,810740300024061992),(1538,1040435979876753577),(1539,107606351922296704683540516),(1540,196819964190758),(1541,13577366650333441122352),(1543,14228717689),(1544,136902688047273),(1545,968387181864665239),(1546,122060220735683),(1547,127248593063336578107744306),(1550,1720444883825385566),(1551,1720444883825385563),(1552,8560118009301033877541),(1553,9371999958215322099796),(1554,1144045712696983711),(1555,208915598770267),(1556,110512261300374),(1559,11437233557518980358191),(1561,1711436585461702747),(1562,4686036006805235810396),(1564,16712081577),(1567,9371999958213174616116),(1569,1657393389932978224),(1571,210015244214303),(1572,210015244181535),(1573,11437481256048577101871),(1574,1121524415823790292),(1576,208915598319645),(1577,9445818463007429746864),(1578,9445818460807802511536),(1579,1153024871049330845),(1582,1121514518541164702),(1585,126458065264742),(1587,109962438058024),(1588,4686035994707386359861),(1589,9298240003517442941013),(1590,115463853326510728799469615),(1592,109963646017594),(1593,1117012562744901725),(1595,887278953164529758),(1596,139652608213087),(1598,1693453527530406009),(1599,1035932929870848162),(1601,1071984270166909123),(1602,126458199302230),(1603,126458065084500),(1605,210563054059570),(1606,1080992565644075062),(1608,210015244656719),(1609,1080992565509857332),(1613,1878054926186668085),(1614,140754200355017),(1615,11363460092572981370921),(1616,139654956302442),(1618,14429904967),(1620,139104864895082),(1626,138552827412601),(1627,114912656949447),(1630,11437553315291949621270),(1631,9372081028500267327595),(1632,1486237360290619461),(1633,14093884491596361588791),(1634,131954818023509),(1636,1121506270793760822),(1640,11363739317399145783337),(1642,14429962423),(1643,9371990951566226677961),(1645,1878059874593038386),(1646,968378385771577503),(1647,64379764447928394629660708),(1648,127008023060663),(1650,1720444882751307807),(1651,14093884491596361850967),(1652,119860995498074),(1655,9445818464107209818285),(1656,9372081028507381432372),(1657,1085496718383702214),(1658,1085496718316462281),(1659,9445818464107210014889),(1660,103366375415956),(1661,1144016572014460980),(1662,1603340845535633449),(1663,107605761446326966176481300),(1665,14765695157),(1666,1040442578087477443),(1667,14093884491595489140783),(1668,1612347497383387183),(1669,1873567271356948535),(1670,139100503318676),(1671,14027415752),(1672,128657222557782),(1673,572019282264277054),(1677,136355146301539),(1680,1711436585126027349),(1681,486442641329111076),(1683,563012082405703748),(1684,118210789130402),(1685,1148531167496405044),(1686,1071983719337238694),(1688,195721459228708),(1689,9372026982009962094644),(1690,8855473082259450224692),(1691,128654940856372),(1692,9150639029325103300719),(1693,1657386792662171727),(1694,1049443179064270998),(1695,136901278638132),(1696,127006345191593),(1697,1720444884026318895),(1700,544968544220520489),(1701,1720444884227645487),(1702,16712007863),(1704,109963243069492),(1706,16711753897),(1707,8634112153374935605300),(1710,70124486750212318741995656),(1711,208915598762075),(1712,1135006073419169829),(1718,209465488687166),(1720,208915598368813),(1721,1603350193733214249),(1722,103915929772194),(1724,6369374852115496924540640952549399),(1725,16979574874),(1728,111232391533909935412068392),(1731,107605761603952953134563373),(1732,139102583078998),(1737,102816686727334),(1740,118210520432791),(1741,13691756725),(1743,1040432681274646678),(1745,9335137998565105336489),(1747,1148549312122437783),(1749,229256563884123),(1751,9297996781647626756220),(1755,959370087072440484),(1756,132506654793897),(1761,11584929111147557642266),(1763,1657393389933281353),(1765,1153025970829451440),(1767,1135019818724311220),(1769,3320792278522405650501),(1770,15385080012813586194474),(1773,9372062984418702459000),(1774,13209003790334295916614),(1780,9371765743541136859193),(1782,76776087758510867172016166),(1783,8560194570494699421860),(1784,14094393464882962882654),(1786,13873095594086592053374),(1787,9445818464107210014893),(1788,8855256909476933795897),(1789,8634112146777865838632),(1790,1144052858179518559),(1794,9372081032906099441784),(1795,9445818463006825767088),(1796,4686017990756586151989),(1797,14295728309),(1798,131954818097264),(1799,1630372891680661578),(1802,4686036005156035477589),(1804,16711999657),(1808,1612349146919657510),(1811,954862088324022309),(1813,13135216819544397938756),(1815,9298212981914779746415),(1817,16644751560),(1818,9372080998817211940988),(1822,76775645018614514136187005),(1823,76776087785532469097693352),(1827,138554573144173),(1836,9335137999664952508592),(1837,1711499815500619836),(1838,138552693194873),(1842,1080992568865448047),(1846,16712081591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475975 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8140df8a1f0739 0x128c036890d07b6 0x1ae20dfc04b05f2 0x6fc265801501c2) (w 0x27c45108a8f1586 0x1acc4f9804b05f2 0x3840b681008483 0x27cc070c04b05f2)) (q (w 0xbe40df84968203 0x2f441f1439d8096 0x1acc4f989f1019a 0x27cc080839c87c7) (w 0x4061f186b313e2 0xbe407f8093143d 0x125c04980c6892f 0x27c41ef83db00da))) (q (q (w 0xf8c359804b05f2 0x18346c443e393e6 0xe4c1164497937e 0x23c444a861f0d1a) (w 0x126446744a38c86 0x210c5d0868b07d2 0x1f62265c643104a 0x12fc0c7822d001a)) (q (w 0x137c5dc8a3711e2 0x26f42658aad0e9a 0x125c36484e50d8a 0x26e445384110762) (w 0x24c0eb43b1937e 0xbe426b884f0762 0x1f4c5e740938096 0x12fc3cd81d504f6)))) (q (q (q (w 0x2f6c1278151097a 0x65c0c782a70ef6 0x27fc693886f10e2 0x10a430e822107aa) (w 0x33c44880931386 0x27c445384110a0a 0x9044dc81d90d66 0x26fc2ee8c851376)) (q (w 0xf8c4f981010bc6 0xf8c35989f109ba 0x40624283f48127 0x50c0ce83df00d9) (w 0x2e6c1c8886709ba 0x50e68182ef019e 0x2ab429b86d31379 0x64435a898710b2))) (q (q (w 0x75617389c3033b 0x1b244e28009130d 0x22444a281d50d86 0x27c44f980930286) (w 0x31e46f840938d66 0x177436186c5138a 0x26e411089c3151e 0xacc0ca8945151e)) (q (w 0x215c53d8ab114c2 0x1acc4df86b510b2 0x2ec4b9829305c6 0x1204275414389ba) (w 0x24245c680250296 0x209461781e51446 0xc1c51d87870f56 0x32140d881950a16))))) (q (q (q (q (w 0x178c2ea89451376 0xa4c17184110286 0x50e26e80bb12e6 0x25140eac19514d9) (w 0xacc0c48b8283af 0xa4c35a88591562 0x12b40f2c28b05c6 0x10b4486846300da)) (q (w 0x12c26b88b70286 0xb8c26e80bb03ae 0x270a0a1c9730526 0x29ec11081d78d8a) (w 0x2aac35a89bd10b2 0x178c54789bf1372 0x9061e582e30d66 0x2ab45dc861d03ad))) (q (q (w 0x2aac35a89bd10b2 0x75e17183cb137e 0x4fe09f830b105d 0x1b4183c0cd09b6) (w 0x9041ef81d703ca 0x16419a84f883af 0x149c14989c308f2 0x36c2538bf483cb)) (q (w 0x26ec12081e50c6a 0xb8c183806d03ae 0x620f2c3df12e6 0x79426d80c70382) (w 0xf6c1ef830700da 0x75c4dd82410096 0x61c4c3401992e6 0x31c4e181c1066a)))) (q (q (q (w 0x80a0c3c4db0d8a 0x85a0f2c04b0616 0x6a4101c90901aa 0x6240c384d503ca) (w 0x2ab45588a0d19fe 0x26f442c885700da 0x2aac35a83070cf6 0x75c4dd8019137e)) (q (w 0x25cc14982e30482 0x661ed83df0796 0x1ad442b8a0d0405 0x8120c3c2e30352) (w 0x12c4b981870616 0x4fc03641878bba 0x136c09fc3df030e 0x28c3af81a0830f))) (q (q (w 0x242462584810296 0xa4c2de8a5f058e 0x215c506885f144a 0x270a051c2e30d6a) (w 0x37bc145884f1536 0xab429380a30352 0x16c40c4801909b6 0x321435a8859155a)) (q (w 0x25cc17181871376 0x620a5c5e30796 0xc2c0fa41878176 0x6240d489c3109e) (w 0x2ee42d880a30c3a 0x136c09f89bb190a 0x2ab41e5804b0032 0x52c4df86b510b2)))))) (q (q (q (q (q (w 0x50c4b982e3030e 0x640ce89448033 0x3442051c97305c6 0x28c4e18cdf0d8a) (w 0xb8c00c8945032a 0x224200cc9730526 0x27cc04980190036 0x16d200cc6b313e2)) (q (w 0x62049c6b51452 0xb9c0ea401989fe 0x4fe2a887f28147 0x50e4f18aab13d1) (w 0x281c201857b0c75 0x31c6cc80fe8297 0x61e1808db681ff 0x17220cec3810e6d))) (q (q (w 0x13e14785d7009e 0x156c01686cd03d9 0x3041d141d58ac6 0x50415c40bf817e) (w 0x74a0ebc06d1b36 0x1b4c4c941d38302 0x7d610c83bc83cb 0x210c5658b7f08e6)) (q (w 0x1b3c4c94203904a 0x9063698dae840b 0x1bd4145c6d3087d 0x1acc43d86d5088e) (w 0x16c4c981f30ba6 0xab64fd8bcb13de 0xab45cf86d30841 0x35845e5805b1326)))) (q (q (q (w 0x25a4149895105c2 0x25a2156c97f13f6 0x21fc0e188050a16 0x279c5638825144a) (w 0x27640d88af50e36 0x2f2c4f7897f055a 0x35c6f642ad92a2 0x6a44e18dfd0272)) (q (w 0x2f2c4f78d931176 0x276473689e705fa 0x2fcc593843081af 0x33c5cd844710ce) (w 0x249c06b8e3f100a 0xbf45e589ef13b2 0x35e1568e6d1496 0x35c2ec88b3149d))) (q (q (w 0x1ba206bc2ad1a9a 0x4e624882d902c6 0x24844fc849118b9 0x355452782ad966a) (w 0x9ea16cc0d70573 0x2dfc0a887f50f36 0x1dec5ed862107a6 0x21f443f881d170e)) (q (w 0x279c45e80510386 0x27642ce8bcb124e 0x1d44b48acd0526 0x26942f082d912fe) (w 0x7646aa8aa91c32 0x231c5c6407581ae 0x60c12d40d78b3a 0x140c4da425b956a))))) (q (q (q (q (w 0x205a13dc9a500ea 0x12c43bd42d99426 0x70c2ce805110fa 0x1d44da89d900fe) (w 0xae44bf82931796 0xae613d8a9712d2 0x358440e817b14a9 0x14404e887d014e)) (q (w 0x1fc0e180bd0572 0x27bc4f387db13b2 0x9ec03a89b51796 0xa4c6a6897e813b) (w 0x2f613d809d0bbe 0x2742ef8af312d1 0x2f605e817b84f6 0x38d405e8a431005))) (q (q (w 0x14425889d913de 0x1fc5e58447136a 0x35540bd82a500ea 0x1c6c64e405184f6) (w 0x14604e805104f6 0x840ed88ad012d 0x130c03f81ed0abe 0x1b4c22e4075805a)) (q (w 0x1d65538074813b 0x1d205ec6d302a5 0x10dc01b40758fb6 0x5ee12d859a806f) (w 0x21ec53d86d108b9 0x1d46a841c38a76 0xb42df81f284b7 0x1fc36a881704b6)))) (q (q (q (w 0x2824206425b8986 0x96c1fe86d105ba 0x1fc36a88170386 0x1fe03a802d0986) (w 0x70e16e8baf08b9 0x21ec53d82211989 0x25bc369848284b7 0x70c12d86f90a06)) (q (w 0xb42af853b07fa 0x140c44f809684b7 0x9ee016855f198a 0x343c0e881850c11) (w 0x199c526869f04c2 0x1b7422e860b1872 0xe2a0c2c71b0ba6 0x4920e8cc390da6))) (q (q (w 0x17ec0d0877b15c2 0x1be43e1827308fa 0x10346248683038a 0x1f3c28b81d102a6) (w 0x614437886914c2 0x16dc12d827b0d0e 0x157c25880750a76 0x496016807f03da)) (q (w 0x1bd4369850315dd 0xb42af8683102e 0x2b6c149833e830b 0x3d42ce87c50ef6) (w 0x8e4281889f133a 0x145c28c84510246 0x29ec3e886dd0dc2 0x14ec0c2887d10f6))))))) (q (q (q (q (q (q (w 0x1034016855f0962 0x1d403f81ed024a 0xb44598c6a80eb 0x1d436c82fb1822) (w 0x1d445d838a80ff 0x22cc03a407f80fe 0x29c2f58ad4824b 0x29c6088c6a814f)) (q (w 0x130c03f82f1024a 0x1fe03a802d0db2 0x1d2053c6d901d9 0x130c03f8c4d1a9a) (w 0xdba03fc07f014e 0x1f0c04f85190292 0x157c53087cf0df2 0x1fc7368074814f))) (q (q (w 0x11f439740759796 0x13ac012407f88e2 0x3b600e8d98804b 0x109a092c1e90fcd) (w 0x15638c80551bee 0x4fc597865518c5 0x61673287611a72 0x258a0e8c50915dd)) (q (w 0x182c5928935069e 0x1c642a6806d0dde 0x2458d423986a6 0x1bbc1a883491aae) (w 0x76411c825b8c66 0x39943b08d390e32 0x74602981d08473 0xc2c05a854d0c66)))) (q (q (q (w 0x8e46fd80b5851e 0x34e437887190c82 0x2d211cce650ec2 0x34e438c86410de2) (w 0x96a05ace650ec2 0x258212dce650e32 0x182c5928935069e 0x96c2a6806d0dde)) (q (w 0x34e438c80b51bf6 0x2d673283530ec2 0x2d605a86550471 0x2c6c72c828f0011) (w 0x15341a48d5708c6 0x614732864106a2 0x153c2828c228473 0x1d8469c86f1016a))) (q (q (w 0x75c705806684b7 0x1b2458d40678602 0x96c0338d570012 0x8e4320818500aa) (w 0x7447328761016a 0x34e438c86410de2 0x2d40c28e650ec2 0x19e1858c5680ab)) (q (w 0x2d621985310a2d 0x6160df82850029 0xe120dfc07b0f39 0xc94471810b041e) (w 0x1dec3da84bd097e 0xcd4371886f10d2 0x128a0e8c8b912ce 0x8e647880e9086e))))) (q (q (q (q (w 0x1af44b880750b01 0x349c4bf425b861e 0x137429383050796 0x25ec4bb859d1a06) (w 0x7cc35b85e10062 0x98612d80cf15ea 0xaec4bf818907a9 0x25dc2ef800f12f6)) (q (w 0x25d413089fb03f6 0x1adc12d80cf100a 0x5f2007caf503e6 0x2f2c0f986b714d6) (w 0x13320fdcaf50e36 0x1c6c4bd897905ba 0x1f6c4b7893d15ea 0x7ee0fd800f12aa))) (q (q (w 0x2f2c0fd86d305b1 0x5f2007c00f12aa 0x2f2c38d800f0062 0x2bd40f986b714d6) (w 0xc61e685ac801f 0x1674564825d0991 0x33dc0aa8a4883f7 0x55614783a714e6)) (q (w 0x1cd212dc6670d45 0x14244cd425d85a6 0x9ee0f689cd04c3 0xa160b9829d058d) (w 0x2732019c0330341 0xa764d581ed0a0a 0x16bc15cc2ab0dbd 0x6162f181848577)))) (q (q (q (w 0xb4e18380e10739 0x64072891107f1 0x17744e381db13a2 0x3840c289cb05a6) (w 0x25d44e6827b060e 0xb8c4a3829d03da 0x7b44e6895f05ce 0x1674032836a81c3)) (q (w 0x98401180e0830b 0x62130c1ed139a 0x4dc428818106ee 0x33a40f689cd019e) (w 0x9844a382e512ea 0x38607081ed139a 0x9860f686b51399 0x273a16cc6270195))) (q (q (w 0x188c03742e18d8a 0xbc61b9845e85cb 0x2f12130c0e104c1 0x257c13088590eaa) (w 0x1442c826085f7 0xa4c63642fd9312 0xc3e17a83f2860b 0xcfe0f68aa11399)) (q (w 0x266a1a9c32f0755 0x27342848019140e 0x162c36e437383da 0x272415b86f48703) (w 0xe7609789468723 0x7b44e686b505ce 0xef64fc89748763 0xef4490849115b9)))))) (q (q (q (q (q (w 0x6c13d43bd92ea 0xef416081ed139a 0x9ee0f689cd0032 0x27341dec8bb0031) (w 0xf4e624897503da 0x314404f841306d6 0x215c53d8a2514c2 0x2744130885910be)) (q (w 0x9ec4af88ab0d9e 0xbf613d895f05fa 0xb8c173839d12e9 0x9ec4af86b5073b) (w 0x27321f1c1ed139a 0x9ec4af81ed073a 0x311c04f84e0873b 0x35ec32a8b4b1646))) (q (q (w 0xe7466f8195031e 0x217c42b8a2514c2 0x167417e89cf07c6 0x262414a81ed139a) (w 0xa7400c827b12be 0xb8214ec1ed139a 0x1b2414e89c905fa 0x350214ec2fd139e)) (q (w 0x71e0e38ba506f2 0xa744e3855906e5 0x49e09382b085c3 0xbf614e8373138d) (w 0xe760f684ff1399 0xb8c55183b112e9 0x257c5bc8aaf10fa 0xec60f689cd04f6)))) (q (q (q (w 0x27240e38e0912e9 0x9ec4af82e10762 0x1b0c0f689cd13a2 0xe744dc829d138e) (w 0xb8436285da85c3 0x143c34386c313a2 0xb8636189d104f6 0x9ec1cec05b08e9)) (q (w 0x58c0ab841b0d86 0x31520abc71905fa 0x161c1ce828f0bae 0xb844e5871902ae) (w 0x271c17e86c304f6 0x9ec17d4157853a 0x69a170c157139e 0x31444c480cb07a6))) (q (q (w 0x1453084130e42 0x216442b825f14f6 0x22ac130833f155e 0x3844e6827b12be) (w 0x11bc0f68157139e 0x156417089d10b0e 0x314369839081c3 0x22ac390841318a2)) (q (w 0x29ec07081450ab2 0x144c4885714c2 0x55c4e7826110b2 0x620a2c27b12be) (w 0x27340a289d10afe 0x1bd2070c1ed01c2 0x215c53d8a61014a 0x1e437a40a590b2))))) (q (q (q (q (w 0x15940d341458ace 0x3841b940a5814a 0x7a2070c29d138e 0x343bb41578532) (w 0x9861ff801483db 0x2c2a13dc213028d 0x27dc04280e50afa 0xf4003821a810b)) (q (w 0x2cf2003ca950536 0x2e0db81790016 0x180a01ec64d1a75 0x1e3c3f182111982) (w 0x10dc21983a28437 0xa7601689ec8533 0x8e2170c8171321 0x1d446b417382e6))) (q (q (w 0x1dc429b42fb80a2 0x14b42af81c285fb 0x1b5407041c3805a 0x1b240e18050867f) (w 0x70e19f86cf0da6 0x70a1b9cb7f0471 0xe5c5ae41c390da 0x1d84028439190fa)) (q (w 0xec636880e0873b 0xf5a193c10b064d 0x1b0c14e43d38aca 0xf8e36380e087af) (w 0xff6300848d0bfd 0xfee1fd852b0a35 0x2682206c6cd01c1 0x9a440c42018402)))) (q (q (q (w 0x10a615f83fa884f 0x20141978a5b01c1 0x1f6c2f28e3d1c16 0x1d840288bcb0386) (w 0x7ce57a871b03e6 0x7cc4ac8a6916e1 0x1be443d8a7b000a 0xb4028871b06c6)) (q (w 0x3c5e5876115ea 0x7ce0ea81c3102e 0x2bd4016871b16e1 0x29a402d442d9796) (w 0x10b40e188171796 0x7cc57e842d1c32 0x10ce30e81c4885b 0x43418e825317b9))) (q (q (w 0x1f3c56085190476 0x8846d5886910f6 0x192c32888ad0c3a 0x205c25b852d0866) (w 0x75602881d50386 0x304411f880500b5 0x8ee17b81c3102e 0x8ec07081d50041)) (q (w 0x219457e823f005a 0x7cc17b842d154e 0x1af4186800883ab 0x7ce0e1881712b2) (w 0x266416f829f1991 0x1443d87ab03aa 0x25640f9871700a2 0x2dc20eac1c3102e)))))))) (q (q (q (q (q (q (q (w 0x1afc0e188170b7e 0x7cc38b871b03aa 0x15941ab41d592b2 0xb453481d483e7) (w 0x7545e180dd16e2 0xe2a0eacbcb005a 0x2f846aa823b8386 0xbea0eac1d51796)) (q (w 0x16a11fc7db0ec2 0x205c11f8c391786 0x216a11fc1d50386 0x1b0c0e1805100ea) (w 0x1c4455985e505be 0x75411f805f0bbe 0xe7202fc23f172e 0x75402f899700ea))) (q (q (w 0x7565e5829c80bf 0x1446348d3f19f5 0x70c40b800f0ec2 0x8fe5e5802d01c2) (w 0x27e449084910879 0xab411f425381ca 0x39b427e81c8847f 0x72611f805f15fa)) (q (w 0x1d840288c6908ed 0x70c40b81c9001e 0x75411f80e100be 0x10444d441c98d66) (w 0x2b3411d41d580be 0x72643681c90d9a 0x70c40b8e1900b5 0x2d620e4cbcb0392)))) (q (q (q (w 0x2bdc00f423b96be 0x2fe416e86d11666 0xb417d88b3001e 0x147c0e188171796) (w 0x1d430e805f0822 0x3740ea802100a2 0x3e0e48bc30392 0x3a00fc1c914d2)) (q (w 0x75a010c1c91a06 0x724181802108ce 0x37423c8d028043 0x27d2016c1c9001e) (w 0x724007802d0042 0x3c3688116801f 0x17c20886bf003e 0x3e43681c90606))) (q (q (w 0x277c08681090531 0x7e00788b91322 0x14da010c6730029 0x259c619802d93fa) (w 0x3c4f589df129e 0x27ac639851680a3 0x3844e084b7081e 0x146a02fc00f0d9a)) (q (w 0x12dc5ee4075821e 0x1e34240866481bb 0x38ca087c1b316fe 0x25a208bc00f0046) (w 0x13ec45341c38a5a 0x3c4f841c99146 0x75e00785ec83ab 0x275a11fc00f0bdd))))) (q (q (q (q (w 0x3c4b3429f801e 0xb7600789b2855b 0x268a17bc00f1381 0x3c4f542fb801e) (w 0xc36007871c8607 0x25f218ec00f13c9 0x3c4ef4357801e 0xe7600788b88717)) (q (w 0x32a2216c00f129d 0x3c58c4433801e 0x111e0078890887b 0x38ca228c00f0c31) (w 0x3c1e0445f801e 0x11be0078dda8783 0x37d223ac00f1c09 0x3c60b4477801e))) (q (q (w 0x120e00785ce88f3 0x282123c00f048d 0x3c50b40a1801e 0x12360078d1a890b) (w 0xfa01ac00f0069 0x3c021403f801e 0x66600781988087 0x1072215c00f0855)) (q (w 0x3c207441d801e 0x116e007845a881f 0x11921d9c00f0765 0x3c0e84465801e) (w 0x3e0078d3883a3 0xe341800310f5 0xe2c60e8a871461 0x1246732831d053e)))) (q (q (q (w 0x367a24bc52501c1 0x300c21644cb81ca 0x137e633842c899b 0xa72270cc7105c1) (w 0xf1c1c544e59bd2 0x13ae50782dc878f 0xc0a27cca1105f5 0x153c55244fb996a)) (q (w 0xbe617c84ca8a17 0x15e2265c7130ce1 0xde4187450f8bba 0x147e72e8302861f) (w 0x36a1a3c02b068d 0x178c17440db8bba 0x2fe01380be85d3 0x2d2254c06b0951))) (q (q (w 0x7241ce40b58962 0x92612483028393 0x1c2290c2f517d1 0x52c66b40718baa) (w 0x46639081188297 0xc120aac2ff02a9 0x1a6409d430585c6 0x600080108277)) (q (w 0xe4a008c64308fd 0x110c0704393844e 0x11fe2bb80e08887 0x382292c57b01c1) (w 0x151c070452b8a96 0x45608a80e08a63 0x38229cc54901c1 0x34c07045438a8a)))))) (q (q (q (q (q (w 0x386286855281a7 0x1b5a2a2c50d0b0d 0x14342aa45478a1a 0x976167825c8a1b) (w 0x20aac5d702a9 0x2c413f4001852e 0x9fe12683928163 0x9b61bb826d13ed)) (q (w 0x2482167c1cd15f5 0x4e607289f90272 0xb8424684b716dd 0x13d21c9c2f706ae) (w 0x19040758cdd0b82 0xdf41a58423002a 0x25a40e1845c81d7 0xab40b580188697))) (q (q (w 0x1b2c361834a8847 0xd2e206885914f6 0xe9a225c44b0559 0x2e0c6ae8d2b0486) (w 0xa3c02585e3162e 0x1c4c21182df0766 0xd2c15686b50896 0x112e01c8c7c8487)) (q (w 0x10dc116817504fd 0x28c4074861f0d1a 0x1d3442285af0bfe 0x20945c38aad0fa2) (w 0x25a227acba11112 0x1a2c36188431b56 0x90c4b2840d0932 0x1b40de80d08a93)))) (q (q (q (w 0x152446788d31a52 0xd643ff84f507d2 0xfe4449840d12c6 0x12c4b086b505be) (w 0x112c5c88c7d060e 0x2564223850512b6 0xd2c12189650a12 0x34a2068c2ad0846)) (q (w 0x2b241f484251756 0x2e1c5c981fd0352 0x349c43781890796 0x25a40e1822107aa) (w 0x10345c880d10d8a 0x12c4b086b505be 0x108c2258c7d0506 0x2594284895907f2))) (q (q (w 0x111c156834b0486 0x169432b8a5881a3 0xb2c6d38b088487 0x2c7206ac0d501c6) (w 0x183418e434b8832 0x1b0c24143598716 0xf341f583c287d3 0x42c15f8151034e)) (q (w 0xc942fc820d041e 0x3c4065859f0646 0x1472106c6150c2e 0xa8414c86070642) (w 0x167c10686af0546 0x1d343e887b70c2e 0x16140848dc2841b 0xada150c7d10f6e))))) (q (q (q (q (w 0x1ba190c5f5064e 0x17cc28d810b0212 0x10a2193c65b0cba 0x181c28b820f097a) (w 0xfae0a880f08787 0xe7a211c6c905c1 0x129424a828f03ae 0xe6416b439f9c0e)) (q (w 0x75c247868506ae 0xa7c14e838b085a 0x21ec150820c8733 0xd5c222836310fa) (w 0x58c1cc8cf71a7a 0x15140448161184a 0x153428582fb073e 0xe2c1ce860b065e))) (q (q (w 0x1b24170843d0e32 0xfa414e800f053e 0x120c1ac82dd07c6 0x381c31e854482c3) (w 0x584377884f051a 0xf8c38c83e90c16 0x586241835905ba 0x227413581f70951)) (q (w 0x12ac0eb86a504e2 0x75e1468719172a 0x7de0298b6503cd 0x10b4247892106ad) (w 0xde46e541f783ee 0x9ae0218750841b 0xbdc25b820d06ae 0x167c00a81d703ee)))) (q (q (q (w 0x1b2417083e3087a 0x213c146854f053e 0x10b20ebc7190dde 0x1f3424783a70616) (w 0x1b24170843d06ae 0xa5425b87ec83ef 0xbd415682f7074e 0xbda106ce0b1242)) (q (w 0x8340fb4399896e 0x10f42cf81d7011a 0xa7c36482e107c6 0x1c64377884f051a) (w 0x123c290835683af 0x33bc25585e3085a 0x22c0448c250d0a 0x213c2a7828d03ae))) (q (q (w 0x10f438c838b0dde 0x3c14f86c905c2 0x121c1914089853a 0x1edc66d84bf018a) (w 0x75e43d85950542 0x1bf20fbc44506c6 0x83c1fd41d783ae 0x1edc106c3290bf2)) (q (w 0x14441e1439f8fa2 0x1f443a6839f0a2a 0x2ac590842c873f 0x209446c8c090352) (w 0x12fc28582fb073e 0x18542cf839d097a 0xc7c28e40ab8c2e 0x20c42c2837f0c0e))))))) (q (q (q (q (q (q (w 0x2ac358877b0efa 0x75c1ae836506ce 0xab414a81f706ae 0x22419783510a9a) (w 0x182c14f800f02c2 0x185c30a859f073a 0x10f41c583e9053a 0xb7436482e107c6)) (q (w 0xad2044c48306b2 0x181c41887a30ff6 0xc7c07e837f0eb6 0xad2055c2950212) (w 0x20743d185b11282 0x1ee4403820c82c3 0x10b40ca81610156 0xd8c1b383571b72))) (q (q (w 0x167c1ce81d706ca 0xb7414e86170c2a 0x5843dc40ab852a 0x14bc06282370642) (w 0x185c30a859f064e 0x5860ca865b052a 0xca41918109046d 0x5842d0842c83ef)) (q (w 0x17d40fb87bd0efa 0xa5405586410cb6 0xcbc3758351055a 0x185c30a839d0c16) (w 0xf8c21e8719053a 0x2ae16e86c905c2 0x17d41938bc903ed 0x105c0eb41618cb6)))) (q (q (q (w 0x75a106c29d073a 0x75e16f83a706ba 0xf0c21a85f903ed 0x1e7c41987b50f9e) (w 0x6540eb82af0f4a 0xe740b0820d085a 0xa7430b86150b3e 0x1b2417083e3087a)) (q (w 0x213c146854f0a4e 0x58638c860b0dde 0xa64515869b0a2d 0x92c0d1817102a2) (w 0xcac086810b0306 0x314170838b046e 0x1bf20b8c39d01e2 0x1df443f851b062e))) (q (q (w 0x10d451588351066 0x5c6170838b02e2 0x83c18a81510b29 0x8dc37e41a387c6) (w 0x20cc43d8607086a 0x68c0b887bb0f6e 0x10f41c5829d0b3e 0x213c146852707c6)) (q (w 0x3c415287190dde 0xe7436482e10666 0x16542d3839882e3 0x5c42eb8417172a) (w 0x10f41c5829d0b3e 0x153c36482e107c6 0x1c64377884f051a 0x42c3df832a82e3))))) (q (q (q (q (w 0xc9c15b82371016 0x3140b8865b0bea 0x18541ce81610666 0xf8c21e829d0c2e) (w 0x149c16e86c905c2 0xfa404480ab0dde 0x120c38c860b0716 0x382c156416186b2)) (q (w 0x224055816102e3 0xb74241838b07d2 0xa540b8416186b2 0xb8404480ab02c2) (w 0x120c1c582dd0d92 0xbda044c3e906b2 0x1c541bb80ab89ee 0xf8c0a080e100d6))) (q (q (w 0x33e415e86ef02aa 0xab4261871906a2 0x5861898043052a 0x7520b8c0e50155) (w 0x5c421841a38986 0x3c14f829d05de 0x24842074171853a 0xc4c02181710ab2)) (q (w 0x5860b08295055a 0xd941b3840b0a2d 0x14a43bd8595100e 0x140c17d41718962) (w 0x63c0d9876a83af 0xf8a0fbc59f041e 0x167c1ce800f02e2 0xfa40448161053a)))) (q (q (q (w 0xe2c30b848306b2 0x12c41f141618c16 0x5c62cf835715b6 0xa72106c7190b41) (w 0x33840eb417182e2 0xc5e2cf8594862b 0x5c60b883150345 0x384035871506ed)) (q (w 0xf8c0aa86ef0282 0x1c641a882bd1a1a 0x149423f801480d7 0x2240b8816082ab) (w 0x10f41c5848307d2 0x169c17d40898906 0x19b41bd41618a06 0xd241068da30dde))) (q (q (w 0x22421141718e32 0x1b3c17040898906 0x7fe18581fe8347 0xc0a106c42b1241) (w 0x101c1e443158d92 0xc8619f82e0863f 0xb5e41f8c1305ad 0xb9e15282e70999)) (q (w 0x2b22191c50509d5 0x12f425f81f583ea 0x7f45ee84730352 0x63c1538b8717b6) (w 0x167443788710312 0xa0c30e822107aa 0x13fc01c897707f2 0x1b0c4bf852d0032)))))) (q (q (q (q (q (w 0x255444b82df1bf2 0xd5c1d9804b0822 0x1fbc67b4327881a 0x2c5c1038b650302) (w 0x178c0f38713033a 0x12c16f8327051e 0x5b452443278766 0x129c0ac80b28653)) (q (w 0x2362f1828f011a 0x14144b8838f01fd 0x3fe02583570032 0x9bc059866d01b5) (w 0x5660f385e3051e 0xa3c103818101fd 0xb7c2f181e70096 0xc1c19140ff8766))) (q (q (w 0x62137c3570766 0xd5c1d983598072 0xf6459c8d9886cb 0x741f2437f87be) (w 0x32340af8b42803b 0x7436284d508ca 0xdfc036884d06ba 0x25dc1378df909ca)) (q (w 0x3fc193836502fa 0xecc02581031852 0x5ca00ec2df06ae 0x1f443a68bdb049e) (w 0x21ec43f8773103a 0x186c2af86fb10fa 0x135c2328c8d0a62 0x104444b84c30d8a)))) (q (q (q (w 0x37e419384e50c96 0x3b20afc35701fe 0xd740af40ed9672 0x135c4278225109a) (w 0x30a4081801d01da 0x9bc1d9804b05be 0xc9c1b2817d12ee 0x761ab801901fe)) (q (w 0x2baa076c01906ad 0x32342e28b410b22 0xf2c081c6c508ca 0x25dc272864b02fa) (w 0xecc07680391bf2 0x57e07f832706ae 0x13cc07784dd0645 0xffc0af84250912))) (q (q (w 0xecc076801d0096 0x40c0be401d86ae 0x37e44bb84e50c96 0xd5c1d980ed0072) (w 0x13d2081c0ff064e 0x323429884ad16fa 0x1b1426b850b08ca 0x12c20888970986)) (q (w 0x1394325859d02fa 0x25dc07f8df9064e 0xd5c1d980ed0072 0xc8c08183cb003a) (w 0x142c4b8401d86ae 0xd5c0be854d0a0a 0x7407f83270b6e 0x741b28976803b))))) (q (q (q (q (w 0x13aa00ec357142a 0x6fc05840ed8a06 0x1bcc34982330e72 0xad207fc5670aca) (w 0x314c01041038412 0x86389828f19ee 0xd8c1d2834505c1 0xd54033415f86ba)) (q (w 0x5ce0718c2880cf 0x374c116820f04fd 0x14141df8a310d1a 0x1f443a68bdb1682) (w 0x126c24e881d0ef6 0x344c43e887b10fe 0x255c1b18cc312ba 0x86a0dfc89316ce))) (q (q (w 0x5d424d87d304fe 0xed4117822d049a 0x28c4346868b0c3e 0x2d042d785051c1e) (w 0x20743e8874d17b6 0x5d643e887b10fe 0x13ac556853101cd 0x25845638505104a)) (q (w 0xb0c148855f0072 0xc4c0ba861b16f2 0x25ac449860b037e 0xecc00e82e301a2) (w 0x11946998d370822 0xb8c0688df90d8a 0x33c2073ca15003a 0x34450a80e706b2)))) (q (q (q (w 0x39e00e83b305c6 0x8265568a7b0575 0x2c1c10dc6d305c1 0xab4305820910f6) (w 0x13a2117c6370606 0x68416287df03be 0x15cc6248ac11a0e 0x77e35587f910f6)) (q (w 0x17415587d9180d 0x1b7c5a6872118a2 0x77c5568a7b0826 0xab41ce860b045e) (w 0xc7418181db0822 0x1f6402485b283bf 0x314425c805d0556 0x1fc420986df0e42))) (q (q (w 0x8be5f38aad14f6 0xe417b840f03bd 0xe40ea41df88ea 0x139436281de8467) (w 0x9be1d9801d01ce 0x383c39c818f06bd 0x28242d7867f0c02 0x2064419868d16f2)) (q (w 0x1de43b2884310f6 0x9fe14987f11096 0x383c0c781251981 0x2ab43a68bb90b5e) (w 0xe414f84690406 0x12bc25a84b305ee 0xa7a092c411073a 0x17740d48a39158e))))))))) (q (q (q (q (q (q (q (q (w 0x237c10381fd1032 0x1b41e58289048a 0xb742988aa509ae 0xa46025860b024a) (w 0x2f6c127822706e5 0x12445c387d10e9a 0x21f443d887f053e 0x1dcc5bc8a8b0072)) (q (w 0x12c425b855f05ee 0x2ff4246827f0522 0x77c1378465087e 0x182c00e83b305be) (w 0x39c18e82ad073a 0x1b2c0efc4e50822 0x9bc361863684df 0x1b2c31b41df83be))) (q (q (w 0x2a4c10d426f8d86 0x18fc08142918606 0xaae0cb80b08207 0x182c32986c11a95) (w 0x383c1af8b78856b 0x1d3453085ad0c02 0x21040c78197103a 0x2d6411d88451086)) (q (w 0x314418c423b92ba 0x1b1418184130e42 0xab41ce849f0d2a 0xae42da42bb863a) (w 0x21ec40e82b994f6 0x2ab415c42c590fa 0x1e5c15585b48573 0x19444378183103a)))) (q (q (q (w 0x210c5ac82bb0d2a 0xb146a58c490572 0x76424f86c50606 0xab4305801d0766) (w 0x77c07382fb063a 0x40a155c26f09ca 0x2c4112833b032e 0x60c43787970f46)) (q (w 0x352c62486510576 0x210c43d8b590d2a 0xa4c18e860b03b2 0x40e3628303055a) (w 0x40c53d82210761 0x91c20c86c50606 0xc7400e82ab0796 0x9bc27280e705f6))) (q (q (w 0x8ea081c3b303be 0x10fc24682b5093e 0x9bc272810308ca 0xab418e81df05f6) (w 0x39e305801d01ce 0x29c2081c13f09ad 0x156406386f50382 0x10400a84ef01ee)) (q (w 0x22945808919080e 0x21ec48e829f0bae 0xb7c2728209104a 0x1194156860b0766) (w 0x39c0818303091a 0x11ac28684d68083 0x40c5c58041081a 0xbec123845f082a))))) (q (q (q (q (w 0x81a020c3cb01ce 0x12c2f18d5d048a 0x1b742af8d6c81ef 0x57c26c85270a72) (w 0x18c4272816f019a 0x7402086cb0c5e 0x91c08183030c16 0xb7c1d9828f01ee)) (q (w 0x19a020c0e70796 0x19e14787f30e32 0x1bd2066c0dd05ed 0x298443883970702) (w 0x237c40c881f103a 0xe74305801d08ca 0x13940208303055a 0x3761d980e700ce))) (q (q (w 0x86a081c55f0761 0x57c0818827066a 0x374317863102de 0xb7c147860b003a) (w 0x19c2728303055a 0x309a06ec3b301ce 0x1034365846504ca 0x182c181804101ba)) (q (w 0x1061d980e700ce 0xb7c14780f71429 0x10602083b301ce 0x6fa06ec03919e1) (w 0x2e442328c930d92 0x25ac6fc80390d8a 0x104400e82e301a2 0x39e50a80190766)))) (q (q (q (w 0x13e4081c15900a5 0x10407387190a12 0x31c10b40e78766 0xe3c5c181811b32) (w 0x142427c85e303ce 0x31e1d9828f0032 0x37427c413f8646 0x39c09f80190a12)) (q (w 0xecc00e82e301a2 0xecc1ac8a1481bb 0x39c0638d3481cf 0x3444b5832301ba) (w 0x1bda063c01d05c6 0x23206ece210586 0xbea045c0db0116 0x9d43fa408d89fa))) (q (q (w 0xcbc43f83af17b6 0x36e32584850dea 0x10245d281ef1149 0xea41d782e105e2) (w 0x252073c32f066a 0x194c3288a611892 0x39c370848510d2 0x30d41c580db053e)) (q (w 0xc740b383030b32 0xe8206dc30d05f6 0xda41f386230c4a 0x159c2b280950ca6) (w 0xc741ce80db0b1e 0x2c462140958606 0xbec2b2807b0f3a 0x36e18e8a611a96)))))) (q (q (q (q (q (w 0xb8406d828b0909 0x21a45ed87b51802 0x5a4095811f10e2 0x25402b833d18a2) (w 0x25617b830303b2 0x36e628853f07d9 0x87436e8c4905c9 0x194c3288a7b14c2)) (q (w 0x166c55e88131022 0x133c37a40e781b6 0x133a08fcd4b1892 0x14190412b8ca6) (w 0xc74181811f10f6 0x209c1b18320827f 0x4fc065833b0c4a 0x36c073853d0a5a))) (q (q (w 0xbec24f8303073a 0xec421f40db863a 0x4540b240e78abe 0x2f6c53080fe822b) (w 0x3144316887110d2 0x188c31280cb067a 0x127c1ce81d90e5e 0x36c073831d05f6)) (q (w 0x7404682df012a 0xab418184e50766 0x189431c40ff818e 0x14fc29e80cb0676) (w 0xbec24f839d01fe 0x25406d80e7063a 0xecc00e808d05be 0x31c156830309ca)))) (q (q (q (w 0xc746e382fa81ff 0x69c6a5887f17b6 0x159c2b280e701fe 0xb7c046809501b6) (w 0xc7400e82ad0766 0x25627280c70606 0xd8431584bf0709 0x63c1e682bf101a)) (q (w 0x237c43c864716a2 0x1b2c232848d1a62 0x254206839d003a 0x21bc40e82fb066a) (w 0x187404888690f6a 0xab41708303063a 0x2542068087018e 0xc0c18e861d05f6))) (q (q (w 0x21e04a86cf018e 0x2244ae40958d86 0x127c00e86c508ca 0x1b24170831d05f6) (w 0x25427280c7010e 0x1b0c4ae84e4810f 0x7436284650112 0x1bbc1a482e1063a)) (q (w 0x2560208499018e 0x20c45c383c50849 0x1b14232808911e2 0x21c025831d053e) (w 0x11b421780c70766 0x21c1198041012a 0x8cc1d940958766 0x12bc556820281b7))))) (q (q (q (q (w 0x1d945dc84b50966 0xe7423280890c86 0xc7400e82ad0526 0x16740438411018e) (w 0xf2c06d829f0d8a 0x21c06384eb012a 0x4ca04ac087154a 0x15841fe85930666)) (q (w 0x82c026801f017e 0x12c41ce82e1041e 0x1b2421b80890c02 0x212c403883111e2) (w 0x22432185a50ef6 0x74156829308ca 0x14ac25885270892 0x31c14f854f09d6))) (q (q (w 0x254063831d0d8a 0x21c04a854f0466 0x2fb414f40958766 0x13ac258855f01b6) (w 0xab4149854f0a56 0x31c043831d003a 0x2fe04a870d09ca 0xb72047c267011d)) (q (w 0xb7206dc4af154a 0xf8c5f684b10a16 0xc7400e82ad0526 0x25438684e5010e) (w 0x31c21e80c7053e 0x123421f827e81cf 0xab400e84650112 0x2de207fc0c7063a)))) (q (q (q (w 0xa4c232848d1916 0x4ce00e80c7055a 0x1c34272831d0d8a 0xbdc06d840f012a) (w 0x2fc1d980e70072 0x20ba04ac0c7010e 0xf8c070816f0282 0x2541d9808705be)) (q (w 0x2245b58774817f 0x36e18e80390d8a 0x12dc0998adb0435 0xc7400e80db05ee) (w 0x1b0c27285310abe 0x31c1d98087017e 0x36c362848c81b7 0x213c06384a90312))) (q (q (w 0x36e1d98041017e 0x8f404785dd1705 0x2fc427828901b6 0xecc043804b05be) (w 0x119463b84d6817f 0x31c18e86c5087a 0x2fc377870d09ca 0x36e02080950a9a)) (q (w 0x3fc18e84b10249 0x1194044848d087e 0x21c06382ad003a 0x1bbc38684e50766) (w 0x10404a854d017e 0x2fb204ac0db09d6 0x1b1404a40bf8962 0x36e29683b0812b))))))) (q (q (q (q (q (q (w 0x187406d82910761 0x254181831d003a 0x11d206dc0c705ee 0x21c1d980db0072) (w 0x36e06380950de2 0xbdc5ae822f10f5 0x10fc23a848d0072 0xecc37880db0112)) (q (w 0x741568293073a 0x25418180870822 0x1b2c24640db818e 0x1034181852d019a) (w 0x12fc0d481f4819b 0x63c5ee83b703fa 0x16745dc84730312 0xfe414f828307aa))) (q (q (w 0x2f6c06684e30072 0x21bc438881d170e 0xe7416f861d0442 0xc7400e82ad0526) (w 0xecc043804b0822 0x103404a83030a5a 0x21e06380db053a 0x13ba04ac16d02e5)) (q (w 0x146cc887b002e 0x1b4c1708c690886 0x1468540178c12 0x13ac2ac8e14819b) (w 0xcb4069838f182a 0x3c0e280cd05c2 0xc0c6ba80170112 0x31fc389871909ca)))) (q (q (q (w 0x2cc5c18267037a 0x178c0ac81e700a6 0xab4020801d0116 0xecc043828f018e) (w 0x209443d80dc80a7 0xab400e85a50412 0x3c14f808908ca 0x31c18a84e5018e)) (q (w 0x1bbc1bd827081a7 0x1c641c68395070e 0x300408583fc81b7 0x21ec3db874d0542) (w 0xd8c2d2855f088a 0xe7419783e301bb 0x13940078089003a 0x31c1818465053e))) (q (q (w 0xe9c0b680da81c3 0x10416f80e1075e 0x1c6417083b3051e 0x33404380c70606) (w 0xab400780d305c2 0x13940638053003a 0x157c258831681a7 0x56c26b849709d6)) (q (w 0x343c230846302c6 0x2e5420d86411492 0xab414985a10d52 0x175c2328053051e) (w 0xecc020808701a6 0x139406382e106c6 0x118c65b40e1803a 0x1a8c43b85c9092e))))) (q (q (q (q (w 0x209c32081050ab2 0x33419a880d18d2 0xa3c15687190606 0x382073c3630bae) (w 0xb8407385a10652 0x2242728053003a 0x10404380d3018e 0x175c06f40e18766)) (q (w 0x12242a2833e81cf 0x5b452486a301ce 0x1722073c5d7051e 0x135c07640ff8812) (w 0x3fc255846308c2 0x175c17d828f0d46 0x21c02980d3018e 0x452076c3b30082))) (q (q (w 0x714071837502aa 0x3b43208a490cde 0x3840b8830301ce 0x1041d9808901a6) (w 0x13940298087018e 0x87c65b825a81a7 0xa3c2eb80e199e6 0x1dec5bf83ea81c7)) (q (w 0x21f45c3859d0c4e 0x39e2af81c50dea 0x1dec0a881b30edd 0x854624887d10f6) (w 0x3c40658795034e 0x27f45a840ed81ea 0x6cc3b640ff8e42 0x5443308215031e)))) (q (q (q (w 0x3d407880e70f2a 0xa4c2ce877b18d2 0x18a40cb85ae81cf 0x167407f881d01ce) (w 0x31243e1806e81cf 0x39c437887d03e2 0x157c2ce80ff07a6 0x1d4c3c8821481cf)) (q (w 0xfc0d38047031e 0x298425f84bd1892 0x21bc43486610ef6 0x15c19e88a1090a) (w 0x14b42af8c6901ce 0xf4c1818293073a 0xab400e83b10b3a 0x1b142f884e505f6))) (q (q (w 0x14c06980e3053e 0x31c1d98041010e 0x34e296840c808f 0x7dc25f84bd0709) (w 0x21d41b0877b0f6a 0x1b8c0e8886f10d2 0xcd4412824301a6 0xc0c246829f000a)) (q (w 0x8417086c30bae 0x67436784650112 0x11c20686cb0e26 0xe74020805305f6) (w 0x7406382ad0526 0x11e1d98087051e 0x67401085e308bd 0xa010c28f0e26)))))) (q (q (q (q (q (w 0x21c01084e50ad6 0xecc020801d055a 0x14e063804705ee 0x3144390809f01d9) (w 0x92c0c482250722 0x178c05982071aba 0xe7416f845f0096 0x21c01084e5051e)) (q (w 0x21bc02983b30082 0xbdc25b877b10fa 0xab400e8293008e 0x117a010c5b7018e) (w 0x11c010829f0116 0x31c1d98041010e 0x1694369838a8043 0x8422f808b053e))) (q (q (w 0x31c020805305c2 0x8602383b3010e 0x1c64081804708bd 0x31c02080210606) (w 0xc82010c3b3010e 0x40c38c83030006 0x1034272840f08be 0xab404380470042)) (q (w 0xecc00e8041018e 0x8629987ae803b 0x1814300865b0871 0x9541dc81008083) (w 0x1942ff88950ace 0x30742d28e21123a 0xe2c14e829f001e 0xf6c68240478112)))) (q (q (q (w 0xbd4129845e80a7 0x2aba043c54f154a 0x1a846d1405580aa 0x21c063805b00aa) (w 0x1bbc1a886c30d8a 0x153c38c80690fe6 0x1b2427083e30abe 0x1b0c12c854f154a)) (q (w 0x10b202ac54f154a 0xf2c2308da300c2 0xcbc26b80690fe6 0x22436482e1055a) (w 0x1fcc37783510d8a 0xd5c2a7871900d2 0xa7c00780dc80c3 0xcbc1f1835700c2))) (q (q (w 0x1c6403487f30dde 0x1b0c14e839d0a9e 0xe2c04486c905c2 0x232030c6c500aa) (w 0xbd412982f7154a 0x15602a854f00c2 0x1dca030c62b16d1 0x1b0c1e5829d087a)) (q (w 0x15418e854f09ae 0x2d6417d40558866 0x21e60f829c80d3 0x2361ab826b05c1) (w 0x2092063c1ad007d 0xfc063820f1baa 0x13d2063c5f10112 0xe2c044829f0c86))))) (q (q (q (q (w 0x69a069cb25073a 0x157c55740dd8ac2 0x367c2ee825c81c7 0x110402940e7980a) (w 0x3b60c7823880a7 0xff2080c50907e9 0x55a03bc0770c92 0xccc0934105852e)) (q (w 0x76411f4115852a 0xb1c3f88b031762 0x4ce1ae89f6824f 0xafc29a839b1151) (w 0x4fe1e7834703d2 0x9c0148cff1125 0x308c07140278056 0xae50584a08053))) (q (q (w 0x13c206ec55d01b9 0x2bb206ac40301aa 0xd447054141859e 0x56e17a825282af) (w 0x52a0afc4bb0431 0x157c528414b8bba 0x3ce28580f282cb 0x29841f186c902c9)) (q (w 0x7436286b510ae 0x157c2848dd282cb 0x2de47078aab1922 0x298442c874d1296) (w 0xf8a0b3c6b510ae 0x2db20b4ca510abe 0x207428483c70402 0x61c0c4816910fa)))) (q (q (q (w 0x59400d83510d92 0x59400d8c0f0d8a 0x254488826082cb 0x6204ac0e513f2) (w 0xef40b240e585f2 0x1564490890482d3 0x183428481750dea 0x2c940b4898d1136)) (q (w 0x1b140b280e51cca 0x1834173881a81cb 0x2f5c4ab8be50b3e 0x1b140b280e5077a) (w 0x4be097801881cb 0x3960b280e500b6 0xdda0b4c37907e5 0x33840b6c26d03a6))) (q (q (w 0xaf460780230032 0x3941a881650756 0x5be2ee82d281cb 0x2fda0b8c12f02c9) (w 0x3940b28171077a 0xd441d581dc82e3 0x3960b280e502e2 0x13220b2c37905ad)) (q (w 0xf425141718982 0x336c19989db00ee 0x14c44ca80390562 0x135c0f589a70176) (w 0x130c1e0850909ba 0x2ac414988c10db2 0x19fc2cf874d0fa2 0x63c3d089530796)))))))) (q (q (q (q (q (w 0x278c556860d16da 0x2f6c36281430316 0x7423b885910be 0x3944f4896b1302) (w 0x24d40978952807b 0x1b144f1859f0c1a 0xf407289e912d6 0xf6072818b02ae)) (q (w 0xfec19283330531 0x8640fc82c901ba 0x361c07484bf1a12 0x1fc466d8a2503ee) (w 0x2ac43db87d10e9a 0x216442f8863155a 0xf203bc59d0526 0x157c05f403d8d86))) (q (q (w 0x396364846e817f 0xbec24f895d0845 0x22414e831d0072 0xf41ab86c50716) (w 0xbec00883e2825f 0x862008c03d063a 0xfd439887dd0366 0x34c2af84bf097a)) (q (w 0xe2c14f8469073a 0x4420883e30112 0xd5c097829f04fe 0x22427182ad063a) (w 0x123414e838b087e 0x46261803d0d8a 0xc7417d843d17bd 0x4404a80d3807a)))) (q (q (q (w 0xf414e86c50716 0x2fc092827e8023 0xd5c1498039053e 0xbec2468089055a) (w 0xe2c00882dd17b2 0xc7414e86c5087e 0x2f6417d8095007a 0x10fc1c5801105ba)) (q (w 0xf418e829d0d8a 0x75c16e40118d86 0x44011803d017f 0x49407980d2824b) (w 0x1b0c14e86c50716 0x1cda008c011007a 0x2c0400a80df02c6 0xa3c38c85d71232))) (q (q (w 0x25408140158022 0x1c6403380bf01a7 0x19c0698c0f0022 0x13c205fc0110e32) (w 0x118407786a50926 0x153437584d709b6 0x3be38c83a7075a 0xebc56f86eb09ad)) (q (w 0xe542a280db09da 0xf8c36486c30e32 0x3bc09c80ef17f6 0x1c64033830b01a6) (w 0x18541d14067851e 0x19fc431807703ee 0x2fa03bc859155a 0x46008801500ce))))) (q (q (q (q (w 0x440ea401588be 0xa2461085b280cf 0xc1c308806d0796 0x2074185804b00aa) (w 0xbdc18e8b6310fa 0x123403385dd0022 0x5436280890716 0x5601e83d7007a)) (q (w 0x128a02ac0e708bd 0xfc43e8874d17b6 0x21fc0bc8255044e 0x1dcc2348a8b10f6) (w 0xfbc398849109ea 0x1bc42ce839d010e 0x22418e829f0c96 0xbdc1f1856b0716))) (q (q (w 0x19c26180150022 0xf41eb803d0d8a 0x105c2f18ad2802b 0xa3c38c859508be) (w 0x15ac25b86c905c2 0x3c00882f707c6 0xa54036c0150d8a 0x12346dc8157055a)) (q (w 0x5436482e10d8a 0x1b62db806c810f 0x74046807d0725 0x1b414f85d70336) (w 0x21c1ab804306c6 0xf8c17084b70ad6 0x4417b87190d92 0x19c00a86c5091a)))) (q (q (q (w 0x540088018802b 0x46008801907ae 0xbda00ac03d01ca 0x2dac5b186f70266) (w 0x10fc044838b091a 0x5415e81890d8a 0x1b0c01e831d053a 0x1b140448060802b)) (q (w 0x12dc008842d032a 0x18621183e305ee 0x12fc25e8367018d 0x212c37e81af01d2) (w 0x20645308a39105a 0xe2c14f800f1732 0x4421681cf052a 0x108c2af86c50112))) (w 0x12341eb83e300c2 0x30c6c5055a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,93090387505635191219912739),(1,4686035996356653801525),(2,229256563482677),(3,567654464948785534242700933539043928891422),(4,92367500042293),(5,4036884102509738602490587085209888001314062375),(6,1842008533760098308),(7,1053968765165699183),(8,2072745),(9,127006143865001),(10,16980508855),(11,323988030301507694695743202456634309140533),(12,1753209),(13,110513133887609),(14,12215287865),(15,579412157863798495400436187163),(16,4612172461069321281586),(17,13490364585),(18,351320356440752137),(19,1603450804214628357),(20,5152311464786966465003364249403448),(21,12212249024489444704328),(22,1715940184685977641),(23,544968543952085028),(24,1603340847549063235),(25,30830486299436118354182174),(26,76775275885572453290459218),(27,119989835609852520901795844),(28,127008023060649),(29,115461787755116711727906910),(30,16980508793),(31,36270652577777240387076114),(32,60154260318906063223797990903155015722),(33,102266796179507),(34,51177793126404014208789262432135839748),(35,7748776845391613572734397241278536),(36,11953868503918762827842),(38,7017978670445036409790575547867140),(39,9445818464106874208425),(40,76170960522688434034057307),(41,8671010163269293383875),(42,1040449174016286889),(44,37782326334113491792052244),(45,139650057699387),(46,1842014031989407748),(47,12766295455464816574538),(48,139100503310456),(49,1720571878760570927),(50,14094924830806597451855),(52,13577704424153985957996),(53,626470506366937853023292416181),(55,23576857594774246886965252),(56,132506654941367),(57,140202162446505),(58,57494830689966377311292556309455667218),(59,34437825559688977877176224089406402429325771161604),(60,13503521126143666995231),(61,222656339492894),(63,4612194984565083332683),(64,10920747242002669969446),(65,968380584794800279),(66,1148536115969843381),(68,15704457325),(69,8892393620047146696873),(70,460568705424967415047150878802),(71,569508035374402786927337349256),(72,1711436585125765173),(73,544994933103591460),(74,118210990366889),(75,38388006967741344731799556),(76,127558852731081),(77,140200014897321),(78,208919759659100),(79,210015244574799),(80,56221692002962723429613588),(81,544964695325745172),(82,7951638009809082923611800402640900),(83,1022576859644940531926141714486),(85,14362280021),(87,1724947384008138837),(88,14094681636423095124008),(89,70126183945245990998884521),(90,12765628835850292469837),(91,1135035760232996921),(92,1148544913002537129),(94,12550381677),(97,71032915189935411398230174),(98,1747438439814627332),(100,7383678546518012194749183076696100),(101,1769956437951479812),(102,4686036005152746823733),(104,17114234932),(106,767599901901300349525719179314),(107,7858808427987819995177),(108,1252047977422446610),(110,215510655131694),(111,1085495069049077975),(112,72846488553457669969084592),(113,572023680512254008),(117,7261734060373305510250631194796130),(118,18482006821439823091943128905249836891894329896100292519567364),(120,1783467236833591300),(122,1823999633479925764),(123,72846525293797038355775657),(124,122609909481630),(125,1053911040402358328),(126,1805985234970443780),(127,68726054035529),(128,12027822118897774551106),(130,1787965339506991108),(131,140203236450487),(135,498232870680948510899144528944730409910307),(136,9445881516149851152574),(137,1416249783722873482257833098845181039866093604),(138,11363460092572981272605),(139,14362779817),(140,114852638899377332426334212),(141,220457316237342),(143,14463967798672516431927),(147,38093843438654374718953128914679971847347213058094),(149,1765480880501809182),(154,900819992307507257),(155,117110270763172),(157,9335137999114995171509),(158,77380550681814691420242096),(159,3858152796584435672251392558029353611125997572),(160,71637415141849661107929253),(162,115465919361877774017806367),(163,777511577262194832877031866391),(165,1144041313375166633),(166,115463853326510728799469599),(168,1787979085415464964),(169,15704498285),(170,122609976328282),(171,16980287669),(172,1085498915326181545),(173,1761463),(174,224855362748446),(175,14499532700737450819588),(176,1085494518218686549),(178,1040449725248503991),(179,579406717955999775483310309416),(180,127007418941623),(181,17114521783),(182,8486470648443740422309),(183,1040448625401323689),(184,544466742632949346773701832364629350998046),(189,520009945263151855116157540855777828536350),(190,9372081028507381448758),(191,128451984121095870547787811),(193,213860246470686),(194,69293758047160790948467845551450456068),(197,139652204839033),(200,563016477834649641),(204,139654890127486),(206,1153061704151933087),(207,127244054709397895025958953),(208,217708537167902),(209,17113743418),(210,1040449724912951465),(211,215509513912350),(219,10846928735012546469922),(220,10847144907794660253730),(221,10847144912193109418018),(225,1135006068385734708),(226,572025879535648859),(227,1058472920454979753),(228,14363033605),(229,114856808138313647308800092),(234,1753300),(235,13422755925),(237,69827377897575),(241,1148544912062865577),(242,138554236698682),(243,132504641413286),(246,222855202075917003447540531204),(249,940872817863856750815674220548),(252,225330175238654026754770034692),(253,886396200846194710691126198302),(255,1085494515132055716),(258,140204644991034),(260,15385147566807392395317),(262,1148536114761769080),(268,1769950939722170372),(269,15771566138),(270,1711436585461260333),(272,208915598811227),(273,9408911461311208562857),(276,4686036005155968368732),(278,1459212463790161989),(280,37480500743609352773345321),(283,314460346836157933512206548996),(287,131957033337000),(288,9298217458029367910524),(289,1612347497383583817),(292,9297969753449839820898),(295,1914091971288031279),(296,115463336817676664395079716),(297,14429913271),(301,72846488553457669969150128),(305,2804202359321729925138),(308,562164749229097570219685738814962668101636),(313,68623971425746554798507030023783464990),(315,1080981572541161584),(316,13577366650330957586473),(317,3501622659608114601553775306775470912531873815),(318,1369155862660497452),(320,32946032764349315459284996),(322,107605835413450544845873187),(323,113945944534685603877838852),(332,264946674236677399775751061508),(334,17046683768),(335,15436021862),(340,8458074322377180927585273235472421),(342,12080578612),(347,1751970081485447198),(350,139100503318692),(356,1765453939111059511),(358,945824577541351404649922805790),(359,1044962119492493475),(360,9372081028507381481530),(361,1044952225028694185),(362,4648930821983982436382),(363,8523364149236147355831),(364,14499703851815465615364),(365,22971841336692315527544836),(366,14228062292),(368,12483231802),(371,92367097372725),(372,1085485721186656425),(379,14362280022),(380,127008022913193),(381,13422755912),(382,38388006967748491758444585),(385,16912449656),(386,115463853326546462927396911),(388,382843905034723349),(391,15503835319),(392,307042983687591149205452980228),(397,52178243255081260602010120081843200026),(398,16107110512),(399,1040449724980166851),(400,8053801018),(415,1531994),(417,69787045954241170062310506688334430212),(419,3136257265096450080786),(421,36574175502957978675879992),(423,1482909),(425,117110270763069),(427,12214796342),(429,33070154573203964195338958588485237834499903291426),(437,567654465922341199449848743887566182514692),(439,2877975834164675854366),(444,13825990839),(449,181974409265182),(452,948299853193923863182257569851),(453,15704457322),(462,983045),(472,1925210),(478,12550856825),(480,17047404670),(490,563012082741239844),(494,7933059322881624154281),(496,1144052859521712237),(497,2072666),(499,4686036005156035461182),(507,11437553315291949621286),(509,856682920299884805994901094404),(514,1873567271155982423),(518,2089050),(519,14362280031),(521,208915598319661),(526,15237848374478392541266),(527,104465887043750),(528,138554169589859),(531,485941499038807354403889826750246588735492),(534,11275272232),(542,16979525727),(543,1080992561953177711),(552,69827042205750),(557,9371981886635362418726),(558,208922913775708),(559,1753288),(567,1144016572014461048),(570,1144052859925217400),(572,15533122346360974778418),(575,122609976598618),(581,14295670953),(582,15704457315),(608,14757800630218742456355),(611,1486240109874995269),(612,23576045938032805247467550),(613,140203907596471),(614,98967321255976),(616,93090424367598141247471652),(617,4612231004014105788445),(623,13423149096),(627,1468225710895726663),(637,16913186940),(646,1135028615823720539),(647,127007083389097),(655,16913170556),(657,4612172440176251281444),(667,1603350194001715241),(673,121510330736730),(675,1144052859522203739),(698,1720444882482815007),(706,12765570287405265018909),(708,11363577186163292930067),(723,132506655056073),(724,208915598368797),(737,108208232837426736717086790),(739,9297996782744386895935),(742,1044962121572933815),(781,1720444884228071486),(784,1603343596663513133),(789,1860040527677186101),(796,4612194985665668710460),(820,140200014946470),(833,1720444882952609847),(861,138551887888505),(906,94569275646117),(912,25502392397),(916,1603343596932210761),(919,4612194985665668808784),(925,1720444884227678255),(932,126940605530679197676290068),(934,3416427),(940,3252501),(945,3186971),(947,9445881487010645278889),(955,123313754401981196552126482),(956,233103042428978),(957,231453774987314),(960,3252519),(966,544992184458739750),(967,3186987),(976,1603343596931948585),(977,3449141),(979,3547445),(980,109417084915129651878133802),(982,3449143),(986,3383611),(987,3416379),(993,210015244501039),(999,3383643),(1000,3416411),(1002,3219781),(1003,3252549),(1007,3252551),(1009,3187019),(1016,229254751731762),(1028,886454532439454422123831173156),(1034,3514721),(1037,544994935116857380),(1038,3449189),(1041,229256563843149),(1049,3481963),(1053,14228602938),(1061,227055728476210),(1064,824258248886730900),(1065,140202699579566),(1077,1342130966160039973),(1084,68726657818669),(1090,1243039682212888597),(1093,527421698712905554112838803506),(1094,4612194957624632320041),(1095,563006583974764585),(1100,132506654990537),(1104,1711436583984865309),(1117,14429937847),(1119,1711436585461309493),(1131,9372081028507381694548),(1133,11990861072357764194370),(1135,195720318378052),(1137,11585118262331840045098),(1139,1603407919570575428),(1142,13135225823437870047300),(1146,229256563925083),(1148,8855491066420986871864),(1150,3984938117768413618217),(1156,11437233557519181594646),(1164,132506654728361),(1168,14899929271),(1171,9372081028507380973679),(1172,15385070979222629425188),(1174,1630365194897940554),(1178,544994935116832809),(1274,14295793845),(1278,3121509),(1279,563016481458847800),(1283,127008492937417),(1284,1720444884026351671),(1286,3383607),(1294,115463853326546462927396895),(1295,106664910143639),(1297,93695551328666912121307177),(1298,3481959),(1304,1630365194897940522),(1307,195720318345252),(1310,10920936392637800587272),(1311,115463336817676664797782057),(1314,195718640336932),(1318,1085496718383702182),(1322,195719982514212),(1323,102261695660090),(1327,544996034964029478),(1328,3383679),(1330,4686017992406457630776),(1331,140203236188329),(1335,69822948220969),(1339,104465887043734),(1340,210015244476478),(1341,3416445),(1343,11585118260682169860122),(1346,3481897),(1348,4464607518428148195369),(1350,139653748342842),(1352,1603350194404778020),(1354,210015244378174),(1356,4612167960218540089417),(1357,563016480049299512),(1361,3449209),(1366,3416421),(1367,572023680512278584),(1368,3416373),(1370,210015244394575),(1371,14093884488296753127486),(1373,1878102211830980715),(1378,102816686727318),(1383,15532644931812305838116),(1384,140200014946454),(1388,37782326334113491792052260),(1393,23892639749),(1394,1558296054712688666),(1400,32644797429120939409686569),(1407,27918278712),(1417,1720444882751512638),(1424,104465886945446),(1426,15705358435),(1427,6752323574330410852500),(1428,14295720117),(1434,1499295),(1435,208915598762076),(1437,1071983719337238697),(1439,1855551773201891388),(1443,195720251088973),(1445,1612358492768493606),(1449,23891640325),(1452,1657386792662171721),(1457,1720444884228071511),(1459,102266796671027),(1461,210563725279268),(1467,1657393389933281360),(1468,1720444884228071518),(1469,116560447348790),(1473,1044945626281091236),(1475,3449191),(1478,13208364209366475661353),(1484,1603340847884443689),(1486,1720444883825385534),(1487,126038375449184045097173028),(1494,563016481123303480),(1503,9372081028500267327591),(1517,3481969),(1520,1745077),(1522,837768498012176421),(1532,38387564232380472663433271),(1539,107606351922296704683540516),(1541,13577366650333441122352),(1543,14228717689),(1550,1720444883825385566),(1551,1720444883825385563),(1555,208915598770267),(1567,9371999958213174616116),(1571,210015244214303),(1572,210015244181535),(1573,11437481256048577101871),(1576,208915598319645),(1585,126458065264742),(1588,4686035994707386359861),(1590,115463853326510728799469615),(1601,1071984270166909123),(1603,126458065084500),(1608,210015244656719),(1613,1878054926186668085),(1615,11363460092572981370921),(1616,139654956302442),(1618,14429904967),(1626,138552827412601),(1630,11437553315291949621270),(1631,9372081028500267327595),(1633,14093884491596361588791),(1640,11363739317399145783337),(1642,14429962423),(1647,64379764447928394629660708),(1648,127008023060663),(1650,1720444882751307807),(1651,14093884491596361850967),(1656,9372081028507381432372),(1658,1085496718316462281),(1661,1144016572014460980),(1662,1603340845535633449),(1665,14765695157),(1673,572019282264277054),(1680,1711436585126027349),(1681,486442641329111076),(1683,563012082405703748),(1686,1071983719337238694),(1688,195721459228708),(1696,127006345191593),(1697,1720444884026318895),(1700,544968544220520489),(1701,1720444884227645487),(1711,208915598762075),(1712,1135006073419169829),(1720,208915598368813),(1721,1603350193733214249),(1724,6369374852115496924540640952549399),(1728,111232391533909935412068392),(1731,107605761603952953134563373),(1737,102816686727334),(1741,13691756725),(1756,132506654793897),(1767,1135019818724311220),(1774,13209003790334295916614),(1795,9445818463006825767088),(1797,14295728309),(1798,131954818097264),(1799,1630372891680661578),(1811,954862088324022309),(1813,13135216819544397938756),(1815,9298212981914779746415),(1818,9372080998817211940988),(1827,138554573144173),(1837,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475975 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x182033c5a30b5d 0xfea030c15b0032 0x8640fc829901ba 0xaf2036c4bd097e) (w 0x1f6030801102da 0x44035813b0281 0x18403e82eb057a 0x1ae0308157002a)) (q (w 0x107c1d3828d0e29 0xaf41a887190022 0x1ac00c407d85d6 0x3c2138a3680d7) (w 0x140c17d8899053e 0x624246807d06f2 0xe2c044839d057a 0xf8c25885290d8a))) (q (q (w 0xb7421e829d05c2 0x55c36186c900d6 0xa200ac01500c2 0xc42014c18b0a0a) (w 0x115c5428081025a 0x8c4051885f005e 0x1ad449a8e270362 0x321c4d6829300b6)) (q (w 0x2dec451895b1286 0x1b6401485f10a0a 0x1a1c00a801d0022 0x303a014c03d0d86) (w 0x6401e80290b4e 0x167c66f402987c6 0x186004898d17ca 0x28f432b83610049)))) (q (q (q (w 0x209406b8a231012 0x2e7c4ed87870f56 0x269c0ca859f0b4e 0x26044a98ca1132a) (w 0x1b0c00e801100c2 0xf43648b670d8a 0x1b2400c850919f6 0x5400880290d86)) (q (w 0x6ac199806c804b 0xfdc64f82af0cba 0x1f3c3d38ab70dfa 0x20644108a61141a) (w 0x65414985af11fa 0x1b2417083630abe 0x44216839d07c6 0xe2c246808906ae))) (q (q (w 0xab414e8015003a 0x9636186c5004a 0x94014c01b181d 0x6ac0bf403d802a) (w 0x434085803f04c6 0x13428b8519086e 0x196c40380b50b0a 0x2343bd87790cba)) (q (w 0x12c42af804305c2 0xe741f186c90a52 0x44216801506ae 0xe2c14e803d05ba) (w 0x1b14361803d091a 0x440ab80248023 0xc1451f893c8023 0x1e7c26885b2802b))))) (q (q (q (q (w 0x25fa012c84b1032 0x30402c403d9176 0x3da030c33d0a82 0x68a035c28f0616) (w 0x1b4c044406d852a 0xb8445d835680fb 0x752040c2950526 0x22ec4b840878b4e)) (q (w 0x20ec04f836b143a 0x2984506841318a2 0x215c53d8005144a 0x26b435a885910be) (w 0x7544da88a3010e 0x14b407d40878022 0x2d6206808d8d96 0x256c4da8087136e))) (q (q (w 0x752043c0110a0a 0x256c17380bf85d2 0x21e043801d0a0a 0x13e3358713009d) (w 0x22a043c087181d 0xb82045c50f00d6 0x75405f88bb0012 0x223c0ca81128013)) (q (w 0x1e8c15940bf8b3a 0x1174012886f098a 0x6f40c480170112 0xc2c0598b83011e) (w 0x564035804b03ce 0x2fc21685e3051e 0xa7c2ce800906ae 0x14ec343829d02c2)))) (q (q (q (w 0xb740ea80810606 0x5e0088087055a 0xb8420e8335167d 0x5ac2588089091a) (w 0x5c20686cb0d9e 0xb7429d82ad03aa 0x75c00880870606 0xab200bc08705ba)) (q (w 0xa7400b801d0012 0x21c16e81d7010e 0x42c12f82d48013 0x9a428c847d11c6) (w 0x5ac207805f009a 0x1b8c43487b50f9e 0xe2c24682e1066a 0x1b2c36784b10112))) (q (q (w 0xe7400486f1081a 0xc0c16e853b055a 0x5c00e82c1010e 0x143c17340098022) (w 0x4428f4017803a 0x5e00b8c0e804b 0x2164002833f1075 0x26c44ff86b50a5a)) (q (w 0x14144da895b0012 0x14144ad80170022 0x75404a801c802f 0x14244a189ff132e) (w 0x187420689350a5a 0x26d44d88c8711ae 0x2400b850512b6 0x2ad45bb40178022)))))) (q (q (q (q (q (w 0x2b3a025c1a70256 0xd1a026c33b032e 0x1ae0ca8cfd0b12 0x67c05080130859) (w 0x1874156833d0182 0x1aa040c0110606 0x1e8c40e819500ce 0x19c287842c80cf)) (q (w 0x13428182fb0102 0xb7429d86dd10de 0xab4004831d0c3a 0x1ae00880170606) (w 0x19c21680390155 0x21bc28182fb009a 0x18430e853b0dba 0x4418183570526))) (q (q (w 0x2418e82ad00d6 0x75201cc01705ba 0xbec01c801d19c2 0xe600b82dd0a06) (w 0x2a4418486cf0141 0x349c36e886f103a 0xa7c2ce861d055a 0xc0c16e840d0a66)) (q (w 0x11e2026c31d0022 0x2e64153842d041a 0x1b74437881d1522 0x14cc14f859d0c3a) (w 0x4418182dd081a 0xe423a804d003a 0x2400b82ad063a 0x2f44b440098022)))) (q (q (q (w 0x309c19f40178022 0x25a467d80170073 0x4435a885914f6 0x216200bc9651b72) (w 0x33ea026c6b511ea 0x5c0268061867e 0x1be2033c01112d2 0x1cec0f98c910232)) (q (w 0x25a4449801312ae 0x29ec53080670022 0x5c35a885910ae 0x440e1401792d6) (w 0x1f0c284817a80cf 0xa042af8c490252 0x189c0338a9b00b6 0x25544b5889312d2))) (q (q (w 0x205442b8a61002e 0x19e00886b510c2 0x19c035c1c31759 0x54a033c01112d2) (w 0x444b480818762 0x23e19f8956810f 0x301a030c06700c1 0xb6c3eb823504f2)) (q (w 0x3244624805b0342 0x217c5ed8aad0a7a 0x25ac42b8a611a96 0x187436f81311126) (w 0x24ec35a885914f6 0x184008896913fe 0x5c4aa80090986 0x166c094828080c3))))) (q (q (q (q (w 0x218453088150d06 0x157c35a8a9b10ae 0x189c12d84990386 0x224c4b4860b02a6) (w 0x175c00b895512d6 0x19e0088061051e 0xfdc63682850371 0xb6c3bf829b06c6)) (q (w 0x298442c8aad0196 0x25635a8857141a 0x19c008806b12d1 0x35c4047406792ca) (w 0x1b7c098853d012a 0x216453d80870dba 0x224c4b485b70d6a 0x19c0ec801112aa))) (q (q (w 0x19e030801712d6 0x12c11a87d5180d 0x142429e8c49012a 0x352c42f8bdb155a) (w 0x1b7c098885714c2 0x187435a885914f6 0x1840ec806713fe 0x224c4b5801712aa)) (q (w 0x16dc00484c312d2 0x22ec27d40178022 0x12e008805b1326 0x6ea030c6d3127d) (w 0x94413e81e10002 0x1e740308001832a 0x189c00280f50f06 0x12c45081530c52)))) (q (q (q (w 0x2ac45428a61004e 0x217c42b8aad14f6 0x2426186b510b2 0x12e16080170b6e) (w 0x115c22c8a4504e5 0x16c022855f0c2a 0x35844bf8293143a 0x215c5068a610b6e)) (q (w 0x21645568ab1004e 0x9ca022c0110d6a 0x1b6c0d381510ade 0x7840178a1d0356) (w 0x2a1455881950002 0x215c5068a6110be 0x3c43c180cb0c26 0x189c07a879d04fa))) (q (q (w 0x1ad442c8a7b1142 0x1400a80610c52 0x2834013804502a6 0x2ab45588a8514c2) (w 0x12c42c885f10ae 0x16dc00484c30d6a 0x29bc1a04001802e 0x4b445e80f50f8a)) (q (w 0xcc40f240158022 0x33d44e140278022 0xf4428b89a50ad6 0xbe0088455089a) (w 0x444a880270029 0x28c3e88929005e 0x1aac356842110b2 0x358412486b50126))))))) (q (q (q (q (q (q (w 0x400b89e712a2 0x14b45d640158022 0x2a32000c001002a 0x2ab429b89e30322) (w 0x27bc4a986b510b2 0x600b80010022 0x564f3808b0d75 0x54a013c0010022)) (q (w 0x169c613860b01c2 0x175c42c8a7b0032 0x52c706402f851e 0x9c000802f0032) (w 0xcfc4c940018d6a 0x9e008805b0002 0x65428487d7180d 0x1c8419e84df01e2))) (q (q (w 0x2d4c20986df0b4e 0x1ad442c8aad14f6 0x6401380810986 0x9e0048001002e) (w 0x2ab429b83b113b9 0x279c4a686b510b2 0x440008017004e 0x1419f898e804f)) (q (w 0xca017c6b510b2 0xd8c1fb8a95050a 0x4400a80268067 0x37c48c8154802b) (w 0x5401785d70032 0x60138001002e 0x242200ac14b0031 0xd2a013c1a9015a)))) (q (q (q (w 0x1a1c4f08e2b0c8a 0xbe0088859155a 0x32d2022c0110481 0x11435d80111676) (w 0x38c3208cbf13c2 0x13400880010d0e 0x53c1c140458002 0x186c12b847b098e)) (q (w 0x38ac3d48e0f16f2 0xec4008868713c2 0x1d3442b8a610097 0x11435a8859155a) (w 0x1424603404d8002 0x21645568167032a 0x14f407887d70d6a 0x391c22e8b5318a2))) (q (q (w 0x2ab434380090986 0x1ad442c8a7b043a 0x4400b8001009a 0x18402283b080c3) (w 0x1a542c6811e808b 0x1e7400980b112de 0x142407a80cb1306 0x1b7c19e80150e42)) (q (w 0x2f6c5308b53043a 0x215c5568a7b000a 0x27fc35a885910be 0x13402281d90c3a) (w 0x66200ac0170002 0x400a80110d0e 0x5644280a28003 0x130c4c982950c56))))) (q (q (q (q (w 0x254435a88570012 0x185c07e875b01a2 0x278421082490c2a 0x1b3c00888bd0d96) (w 0x1161998d48802f 0x3444a88017040a 0x13a026c0110002 0x18ac25b89c30446)) (q (w 0x444f3866b081a 0x4435a8857040a 0x215c3158204809f 0x1084027804c80c3) (w 0x4400080d10d96 0x19e0a98c26809f 0x13e02780b50001 0x13ea030c01100c1))) (q (q (w 0x2e435d406b8022 0x44000804d00d6 0x1ad442c8a7b0442 0x6000840d009e) (w 0x2e340a78a6f06dd 0x18c7178aaf0dee 0x27642ce89ef00ca 0x3344188404d8022)) (q (w 0x79400888bd008a 0x295422b89690d0e 0x17c44ec89511ac2 0x53c1b740458022) (w 0x249c5328a89155e 0x13402289e714de 0x2894530806300ca 0x217c42b8aad1562)))) (q (q (q (w 0x25a435a824910b2 0x27642ce89ef12a2 0x28da022c0110002 0x361c0a8818f0192) (w 0x68441b81050fe2 0x2ab42ce88bd02ba 0x3392026c0111562 0x194411836b046e)) (q (w 0x13e53d8d710b3a 0x2164027833909a5 0x215c530885f144a 0x8d42d7404f8d6a) (w 0x38ba035c6290dbe 0x364c0d48a5f0da6 0x264c149897f05e6 0x21642ce8c9b0fe2))) (q (q (w 0x20600889d90d6a 0x38bc60f800b1695 0x1e040ae87eb13c2 0x444ec80650342) (w 0x13625e804c8017 0x1342608ca503f5 0x130c160800b0be2 0x138c0ec874d0d0e)) (q (w 0x311c08d88590102 0x217c512806500c6 0x1ad442b8a610b3a 0x9ea043c01113b2) (w 0x32f45ce8a790366 0x21c4bf85c707ee 0x46c03d87690f2a 0x28343db8993188e)))))) (q (q (q (q (q (w 0x2984031859d00ca 0x361c42f8a2510ae 0x2ab455880810d5e 0x444ec86b510b2) (w 0x134624803c810f 0x18c2ce8065183e 0x217c512885714c2 0xcfc00886b510b2)) (q (w 0x11400c8081010e 0x244b489d913de 0xf600886870002 0x357c296814504e5) (w 0x20e419f8a610abe 0x3144209898b0196 0x215c53d80050e42 0x22b434386b510b2))) (q (q (w 0x52022c00112c2 0x1e403a40158d5e 0x14b43e1866308fa 0x157c0718d5f097e) (w 0x13635a885714c2 0xdb416580ad01b1 0x1d7435780a5059a 0x215c5068a610f8e)) (q (w 0x1d6400a81b90d6a 0x134260877f01e2 0x32c41c80c50ec6 0x314407e87d1000a) (w 0x29ec20988ad0e42 0x10401882a880eb 0x51430988e71a62 0x2ab4355821100ea)))) (q (q (q (w 0x29843f1878f0e9a 0x13426086b510ae 0x32c41c80c50ec6 0x314407e87d1000a) (w 0x29ec20988ad0e42 0xc1445d89768063 0x215c5308a0d0062 0x262c27186870d6a)) (q (w 0x44b08019000a 0x2bfc02280090986 0xc601e800113b6 0x2abc4ab86d3187d) (w 0x28940c28567188e 0x1ac42b8a6110be 0x1ad442c8aad14f6 0x255a020c96b0b3a))) (q (q (w 0x1042d4853f013a 0x2ab45718a7b007a 0xc400086b510b2 0x10ec284802a8083) (w 0x157c25e851b0b36 0x33545b3402b8a7e 0x13629680a6808b 0x1be41ae833f0089)) (q (w 0x312400c87f1009a 0x289462881850ace 0x1442b8a6110be 0x2b8c2ce8a7b00d6) (w 0x1ad40008859155a 0x14b421d851a808b 0xeec080404d897a 0x13426081b70f1a))))) (q (q (q (q (w 0x642718045002a 0x1fac37c8c1d0292 0x31243ac87810fbe 0x3c402e80fd0ace) (w 0x1940318c51030a 0x1f4400484c31046 0x215c530885f144a 0x29ec035800115c6)) (q (w 0x1ad442c859d155a 0x189c29e8bac802b 0xa4c45d8980808b 0x63c121835a809b) (w 0x16bc61383b70092 0x2a341f089e311da 0x217c512874d0986 0x1e5407887d7000a))) (q (q (w 0x11402e87eb01ea 0x2ab453d806b18a2 0x167435a88590fe2 0x65440440498022) (w 0x6d422d40758b3a 0x196452f40799896 0x1b4c59089e30352 0x254c03c898106e2)) (q (w 0x2a14026804900ea 0x215c506885f144a 0x144ca8aad15c6 0x541e086b510b2) (w 0x2401e80310082 0xef40be40158002 0x31441688185143a 0x283453d80050826)))) (q (q (q (w 0x289442c8aad15c6 0x1ad442b8a6110be 0x5c2018c0110332 0xb440ec808106c6) (w 0x38c2dd86f71c6a 0x2abc2b3811b0ac6 0x130c6788031177e 0x167403280630012)) (q (w 0x289442b8a610332 0x400a86b510be 0x3604273403d8022 0xdbc1498a890fe2) (w 0x1e5c3f0803d0626 0x37742b3818302ba 0x2efc4f38aaf0dee 0x2f6c42c8cf10062))) (q (q (w 0x2894031859d00ca 0x1ad442b8a6110be 0x4400a81990002 0x88419f82d08063) (w 0xc44ec89d5000a 0x33c435a885914f6 0x560088001002a 0x3aa018ca7b00cd)) (q (w 0xdf404d811110a6 0x289400b807712fe 0x12fc35789e110be 0x1b3c4c98713097a) (w 0x167403084b71386 0x45568ae30062 0x34436586b510b2 0x5e0088015081a)))))))) (q (q (q (q (q (q (q (w 0x137426d84670a19 0x45408487490176 0x5c08e852f0666 0x2ac455186cf1326) (w 0x1b2c35a88590062 0x2400a840d01a2 0x1b3c0e540178022 0x216453d852d0442)) (q (w 0x5c00a840d0d6a 0x206c28480ec8063 0x391c71589e1049e 0x2f6c3a687d10b3a) (w 0x279c3108ae310be 0x4435a8859155a 0x130c00b80310d96 0x34420680010012))) (q (q (w 0x2344ec4017802a 0x400a840d002e 0x18a416c40018022 0x1ed4090831a802b) (w 0x14fc434805915b2 0xa54314801518a2 0x4844424015866a 0x21ac3bd87b514fe)) (q (w 0x284291886f10d2 0x1d643ca80150dbe 0x311c0d0807b034e 0x209443d806500c6) (w 0xb8414a8005066a 0x16741568303073a 0x17c436980158022 0x132200bc29d0986)))) (q (q (q (w 0x2d2c0318c47031e 0x209443d852300ca 0x1419a80cd15e2 0xc84018c59d052a) (w 0x2241c5800f038a 0xab418185b7002e 0x264a00bc011053a 0x444e1403d8022)) (q (w 0x12600889a48083 0x2762026c01113dd 0x444f340598022 0x19e00889b480c3) (w 0x25fa03ac0110605 0x4445e40778022 0x21e0088dce8103 0x38aa045c0110b8d))) (q (q (w 0x4423a408d8022 0x24e0088420811f 0x2da04ac0110279 0x440cc409b8022) (w 0x1460088050813b 0xb4202fc01100bd 0x4428640a38022 0x460088546814b)) (q (w 0x29341ab81a907ed 0x1eac02d85d71b72 0xab403a82e1000a 0x2400b829f053a) (w 0xd5a053c6d30002 0x36e4006877718d2 0x16c46f80a9076e 0x21bc0c7881d0ef6))))) (q (q (q (q (w 0xa5419a80910a46 0x2426182e10142 0xa741568075073a 0xe403a400d8002) (w 0x9c0ff40918002 0x9e27184c303da 0x12fc3e1865b007d 0xedc013855f038a)) (q (w 0xd5c149814d1096 0x10b40c4818f1b72 0x298429b8d3111be 0x21bc434881d0f5a) (w 0x1d41ce80090122 0x12340068001055a 0xa7c05380890716 0x414e8009002e))) (q (q (w 0x350c0c1400d89c6 0x1cec0194017856e 0x76c30e8357188e 0x1a2013c29d00ea) (w 0x9c0e381a5087e 0x210c43d842d103a 0x14446886f0f56 0xc7430e829d117e)) (q (w 0x2d64154400580ea 0x2dac40e8bdb11be 0x187443e887b10fe 0xcf4062402790f2) (w 0xbec24f80ff0c72 0x15642b28a07002e 0x21e40138c4916f2 0x1b4c1c5848d087e)))) (q (q (q (w 0xa741ce801306ae 0xb8403a831d0c3a 0x86a009c08f000a 0x14419f4017800a) (w 0x141708013002e 0x3418e808f055a 0x195401840058002 0x1d417080150c26)) (q (w 0x71419f400d855a 0x3403e86d3001e 0x3603a84c3053e 0xc02d8db906ad) (w 0x4e14e82ad00ea 0x5603a807d0071 0x212c0d384b902bd 0x36e41ab82930aea))) (q (q (w 0x1bd40c7842d0cb6 0x298469885370f86 0x544378869103a 0xb84369838b091a) (w 0xe74004800d0026 0x103c14e82ad00ea 0x36000800505ee 0xc1ab82f300a9)) (q (w 0xab403a82e108de 0x2d8a001c40f053a 0xe2c246843f004e 0xc7404780030da6) (w 0xa741568075001a 0xe000800505ee 0x1b3c17083351115 0xf2c03a82ad00da)))))) (q (q (q (q (q (w 0x207436580890b5a 0x1b2c246845d10de 0xc206852d0012 0x8b2000c00100ea) (w 0xe22683b511b6 0x94a002c0af0de9 0x36000801d05be 0x29ec2d48c470309)) (q (w 0x9e2f182d2802f 0x1012018c00d0031 0x1b4c04d838b0412 0x74013805b05c2) (w 0xa7415680750002 0x117c17b859d0012 0x360068031053e 0x132c0ce8e0701f1))) (q (q (w 0x254147871302d6 0x9e1478767010e 0x1b3c06882df05ce 0x400e837d0e26) (w 0x9c2164033801a 0x1b8c437881d1732 0x224170852d066a 0xdf40198075053e)) (q (w 0x34420682df0e26 0x7400686cb0d9e 0xef44ab400d8002 0x746dc82e700b6) (w 0xb9c0688001001a 0x34000801d1b72 0x34c44fe8014804f 0x4c17086d30716)))) (q (q (q (w 0x1d41608451032a 0x746dc84cd055a 0x9c14e8001001a 0xcd401686e28027) (w 0x14b41c5808905c2 0x4c20686cb0d9e 0x13340138075055a 0x400e800d1b72)) (q (w 0x4e2808040801b 0x560068031011d 0x10b400080730039 0x1d414f83d5032a) (w 0xab4006831d081a 0x12dc42540278062 0x21a4153802705ee 0xab42ce822107aa))) (q (q (w 0xa7c0068001063a 0xc403a8015081a 0xbe445d846e802b 0x54000801d0062) (w 0x7340298a1e804f 0x364c562830f0716 0x5bc216846f05fa 0xb7c18e82ad00ea)) (q (w 0x400e8015001a 0x9c207829d0012 0x9e013845f0062 0xb6000816b0039) (w 0x1e8467e807f0005 0x2426182ad085a 0x1d4006831d0c3a 0xbdc02f84fd14ce))))) (q (q (q (q (w 0x21a440e87cf005a 0x1034296822110de 0x7418e8075004e 0x54018800d0002) (w 0x2a6a001c2a50003 0x2aec52b40098a5a 0x5a006c00105da 0x2aec4e989e300d6)) (q (w 0x560008a7b155a 0x2b8c17683b1164a 0x360068001155a 0x289400683530011) (w 0x216442b8a6110be 0x4da006c0010d6a 0x3400ec00102da 0x29e41ae83dc801b))) (q (q (w 0x215c530804d0762 0x76400580010d6a 0x289442c874d0582 0x215c5308c4710be) (w 0x74026803d0d6a 0x215c5128a6100c6 0x1342ce86b510be 0xd0a005c00d00b2)) (q (w 0x48c1d8855f0056 0x2a6c22e8b370252 0x194624836b0a7e 0x2894530881500d6) (w 0x2a8c5568a7b0fa2 0x216442f885710c2 0x1a1c2ce86b5008a 0x262c44d896d132a)))) (q (q (q (w 0x52001c0030146 0x2ab45718b2514c2 0x217c42b8a250762 0x417f86b510b2) (w 0x13c2af803a801b 0x54441e810e802b 0x1e43f880f101ea 0xa6c34380451abe)) (q (w 0x276c4c0809d0b3a 0x2419b8339002a 0x298442f8a2514f6 0x2ab45718857141a) (w 0xc00686b510b2 0x311c00340038016 0x215c5308a0d0dee 0x1dc04586b510b2))) (q (q (w 0x382a003c03d009a 0xdac29f8a9b065e 0x24fc6b98c49013e 0x28944c5896d132a) (w 0x2b8c42b8a6110be 0x435a8859155a 0x29ec6b880168013 0x31b42b2806e801b)) (q (w 0x1142d48c470536 0x35c400689770076 0x298442f8a2514f6 0x2ab45718857141a) (w 0xb22006c6b510b2 0x2e3451180cb0902 0xa6c02285a91ae6 0x26044a985c30b3a))))))) (q (q (q (q (q (q (w 0x29ec004800d13b6 0x215c506885f144a 0x1ad442c8aad15c6 0x138c00580070006) (w 0x35c453080168007 0xc41d8c6314f6 0x2b8c42b885f144a 0x62c35a8859155a)) (q (w 0x141403340078006 0xe00c8003000e 0x2632003cbe10001 0x122004c0011576) (w 0x214000400b8a12 0x560038c0e801b 0x40678b2710a1 0x763348ad1002f))) (q (q (w 0x92001c0b50005 0xe0018027800e 0xa015cd030001 0xb6000801b00e2) (w 0xd3438a80c311f1 0x8c7058137065e 0xc040b48401166a 0xa1c4c240238002)) (q (w 0x18745d68533136e 0x1ad40e483b104ee 0xc6001802d19c2 0x752019c47f1241) (w 0x5a4019802d0046 0x400d80030602 0x26dc14389b08067 0x216429980091146)))) (q (q (q (w 0x54c01986b5175a 0x6c18080230062 0x26000802d0006 0x2400d800d0031) (w 0xd3c00040098002 0x1c0048c0e8047 0x20c33a8c828013 0xb3c2e68a7705ae)) (q (w 0x2018c00105d6 0xb400540339c16 0x5c53b400b8012 0x22c6a08017883e) (w 0x12a016c00106ba 0x13442b8a61155a 0x18435a88590e9a 0x5a01cc0090016))) (q (q (w 0x143c0208b1306ba 0x215c530804d19c2 0xc01c80090d6a 0x5e00480250002) (w 0x19040d48d2d0081 0x22c50483f71626 0x283401c801700ee 0xc35a885714c2)) (q (w 0x5e004804d007a 0x9601881c7047d 0x2c4c283802d00cd 0xbc00180250082) (w 0x1ad442b8a610072 0x2c03080170092 0x35e2012c009009a 0x5e4109822b00ae))))) (q (q (q (q (w 0xcaa016c29b028e 0x49c289815102f2 0x1da43c18795005a 0x190408d807b0342) (w 0xfdc65e814d152a 0xa6c66186831412 0x1cec01280770116 0x215c3db8a61141a)) (q (w 0x20400186b510b2 0x18400b804d007a 0x10200bc0090016 0x4a006c00d09fe) (w 0x360068049020e 0x3403b829b01a9 0x283401e8003002e 0x4e00486b510ae))) (q (q (w 0x12dc3f886cb0125 0xa6c20680130082 0xf4001800d00ee 0x5c00486b510b2) (w 0xf2c365808c8007 0x124283806713ea 0x216455680170002 0x24001800b0d6a)) (q (w 0x424580288007 0x2400d81348013 0x64000800302b6 0x2600e80008007) (w 0x400183bd0035 0xbbc0004003802a 0x364fa80008017 0x2009cd9b0001)))) (q (q (q (w 0x2aec00040159652 0x608b8000802f 0xe7200cc01710f5 0x150c009401b8006) (w 0x11a009c0330056 0x2e1c4198a611532 0x1174437887110d2 0x14ec27183b10716)) (q (w 0x9c14f801305ba 0x4e00981d50006 0xa741c5800f0451 0x292007c003004e) (w 0x34015802308ce 0x56c0ea400d8026 0x3416e84b1006a 0xc009829d0abe))) (q (q (w 0x14b42af800f0da6 0x9c0018013053a 0x1c01082dc801b 0x1034367816b0086) (w 0x1b2c1c585a50112 0x9c001829f001a 0x32000c001001f 0x17a004c0010012)) (q (w 0x64c0c68ae5003e 0x10c3bd8d23100e 0x14b417b84b70112 0x1b3c0138003081a) (w 0x1694000842d0012 0x3c14f86cb0716 0x3c0ea8003001a 0x1c04c81d48003)))))) (q (q (q (q (q (w 0xb740eb80010baa 0xc72004c003000e 0x9a006c0090006 0x25a007c00d0c3a) (w 0x6c01382dd0abe 0x1c1d88003001a 0x4e3658003053a 0x7600980030715)) (q (w 0x127c5bb80171085 0x59423f8a0705f6 0x9c005829d087e 0xc004800d003a) (w 0x2d8a00bc0130002 0xbdc005829d0032 0x3400e8027002e 0x4c00880178006))) (q (q (w 0xbdc18f80828023 0x29844968ce7085e 0x21c443483cb1066 0xb742998d211a4e) (w 0x2b140e68017002a 0xa7421f800b1b26 0xc000848d0022 0x3c013800d003a)) (q (w 0x2fe2005c0090026 0x1743f5843908e2 0x113c72d8d710672 0xf9c6898a7b077e) (w 0x330c1b1887b0712 0x2c1ab829d087e 0xc00e8009091a 0x9c00d800f001a)))) (q (q (q (w 0x4600183210026 0x123449680370041 0x68469088711066 0x14cc1f383690ae2) (w 0xb74002856f06ae 0x44005843f000e 0x9c00e801b053a 0x4c001800d001e)) (q (w 0x2620680058012 0xc0008ce10085 0x8439482fb0d9e 0x1174437881d091a) (w 0x3400382dd0a66 0x4c0028003001e 0x2e0048027003a 0x78c09f81930859))) (q (q (w 0x5dc17080430546 0x400d80090006 0xbdc3678001800a 0x1f3c32480210016) (w 0x2d1c39482fb10d2 0x1174437881d1a62 0xb7424685331a4e 0x140018009000e)) (q (w 0x3400780270026 0x40104011803a 0x1cbc229800b05ee 0x21a43e7848d1a4e) (w 0x2f6c6058a31049a 0x20cc437881d1a62 0xb74299845d10e2 0x9c0048011000e))))) (w 0x34001801d001e 0x600286cf0026 0x800b08bd 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h76 h96 h112 h114 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475975 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1000,Z1778,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3885,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1191 96),(R u7 Z1977 7),Z2856⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3978,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,(R u96 (R u76 Z1413 76) 96),(R u44 Z2231 44),Z3245⟩,⟨⟨(R u65 Z821 65),Z4076,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1570 96),(R Z2429 u112 112),Z3501⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1054 u69 69),Z1841,(R u50 Z2766 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3916,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),Z2034,Z2907⟩,⟨⟨(R u6 Z638 6),Z3998,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,(R u125 Z2312 125),Z3318⟩,⟨⟨(R Z894 u114 114),Z4109,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1629 96),(R u57 (R u50 Z2496 50) 57),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),Z1890,Z2806⟩,⟨⟨Z440,Z3937,Z440,Z440⟩,Z1322,Z2086,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4036,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1505 u32 32),Z2348,Z3373⟩,⟨⟨Z928,Z4129,Z928,Z928⟩,(R u1 Z1659 1),(R Z2620 u59 59),Z3598⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3863,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2824⟩,⟨⟨(R u76 Z506 76),Z3957,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1377,(R (R Z2169 u108 108) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4057,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1546,(R u48 Z2386 48),Z3427⟩,⟨⟨(R Z973 u52 52),Z4160,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1742 u114 114),Z2691,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1009,Z1789,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z311 71),Z3900,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1200 96),(R u71 Z1993 71),Z2862⟩,⟨⟨Z590,Z3984,Z590,Z590⟩,(R u76 Z1417 76),(R u48 (R u44 Z2240 44) 48),(R Z3262 u123 123)⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,(R u96 Z1614 96),(R Z2433 u112 112),Z3510⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3789,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),(R Z1849 u108 108),(R u50 Z2771 50)⟩,⟨⟨(R u1 Z377 1),Z3920,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1274,Z2049,Z2911⟩,⟨⟨(R u6 Z647 6),Z4006,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u61 61),(R u48 Z2330 48),Z3323⟩,⟨⟨Z898,Z4113,Z898,Z898⟩,(R u96 Z1636 96),(R u57 Z2505 57),Z3572⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1105,Z1905,Z2810⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,(R Z1345 u59 59),Z2124,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z700 7),Z4042,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1511 96),Z2362,Z3380⟩,⟨⟨Z935,Z4135,Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2641 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3873,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2834⟩,⟨⟨Z516,Z3961,Z516,Z516⟩,(R (R Z1400 u12 12) u32 32),(R Z2196 u59 59),(R u125 Z3192 125)⟩,⟨⟨(R u48 Z743 48),Z4061,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1552,Z2393,Z3446⟩,⟨⟨(R Z977 u52 52),Z4164,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1746,(R Z2695 u114 114),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1025 u5 5),Z1799,Z2756⟩,⟨⟨Z315,Z3906,Z315,Z315⟩,Z1212,(R u71 Z2002 71),(R Z2883 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3988,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u76 Z1421 76),Z2283,(R u96 Z3297 96)⟩,⟨⟨Z856,Z4087,Z856,Z856⟩,(R u96 Z1618 96),(R u48 (R u44 Z2440 44) 48),Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3805,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1071 6),Z1858,Z2783⟩,⟨⟨(R u1 Z386 1),Z3929,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1292 u58 58),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z653 6),Z4010,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2334,Z3333⟩,⟨⟨Z907,Z4119,Z907,Z907⟩,Z1640,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3839,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R u6 Z1915 6),Z2814⟩,⟨⟨Z466,Z3947,Z466,Z466⟩,Z1356,(R u44 Z2132 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1520 96),Z2374,Z3386⟩,⟨⟨Z945,Z4139,Z945,Z945⟩,(R u50 Z1705 50),(R (R Z2646 u113 113) u123 123),Z3625⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3877,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),(R u7 Z1962 7),Z2840⟩,⟨⟨(R u76 Z555 76),Z3970,(R u76 Z555 76),(R u76 Z555 76)⟩,Z1405,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3211⟩,⟨⟨Z792,Z4066,Z792,Z792⟩,(R u96 Z1561 96),Z2398,Z3470⟩,⟨Z986,Z1760,Z2700,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u44 Z1810 44),Z2761⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),Z2011,Z2896⟩,⟨⟨(R Z627 u69 69),Z3994,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R Z2299 u61 61),(R u96 Z3305 96)⟩,⟨⟨Z872,Z4103,Z872,Z872⟩,(R u96 Z1624 96),(R u48 (R u44 Z2448 44) 48),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1077 6),(R Z1874 u5 5),(R Z2801 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3933,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2078 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4014,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,Z2339,Z3351⟩,⟨⟨Z921,Z4123,Z921,Z921⟩,(R u1 Z1653 1),(R (R Z2615 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3859,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1126 7),(R u6 Z1925 6),Z2819⟩,⟨⟨(R Z496 u12 12),Z3951,(R Z496 u12 12),(R Z496 u12 12)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2165 u105 105) u108 108),Z3158⟩,⟨⟨(R u71 Z723 71),Z4051,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2382,Z3415⟩,⟨⟨Z951,Z4156,Z951,Z951⟩,Z1720,Z2681,Z3641⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3881,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1176,(R u7 Z1971 7),Z2849⟩,⟨⟨(R u76 Z565 76),Z3974,(R u76 Z565 76),(R u76 Z565 76)⟩,(R u76 Z1409 76),(R u44 Z2225 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4072,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1565 96),Z2420,Z3481⟩,⟨Z993,Z1773,Z2710,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,Z1780,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3896,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1194 96),(R u7 Z1978 7),Z2857⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3981,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,(R u96 Z1414 96),(R u48 (R u44 Z2234 44) 48),Z3247⟩,⟨⟨(R u65 Z824 65),Z4078,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,(R Z2430 u112 112),Z3505⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,(R Z1056 u69 69),(R Z1846 u108 108),Z2767⟩,⟨⟨(R u1 Z370 1),Z3917,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),Z2038,Z2908⟩,⟨⟨(R u6 Z641 6),Z4003,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),(R u125 Z2318 125),Z3319⟩,⟨⟨(R Z895 u114 114),Z4110,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1633 96),(R u57 (R u50 Z2497 50) 57),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),Z1895,Z2807⟩,⟨⟨(R Z443 u12 12),Z3938,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1327,Z2117,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u70 Z679 70),Z4037,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1508 96),Z2354,Z3375⟩,⟨⟨Z929,Z4130,Z929,Z929⟩,Z1661,Z2626,Z3602⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3864,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2829⟩,⟨⟨(R u76 Z507 76),Z3958,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1379,Z2170,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4058,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1547,(R u48 Z2388 48),Z3441⟩,⟨⟨(R Z974 u52 52),Z4161,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1743 u114 114),Z2692,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1013,Z1794,Z2753⟩,⟨⟨(R u71 Z312 71),Z3901,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,(R u71 Z1994 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z596,Z3985,Z596,Z596⟩,(R u96 (R u76 Z1418 76) 96),(R u44 (R Z2247 u12 12) 44),Z3291⟩,⟨⟨Z847,Z4084,Z847,Z847⟩,(R u96 Z1615 96),(R u48 (R u44 Z2436 44) 48),Z3512⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3792,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1065 6),(R Z1850 u108 108),Z2777⟩,⟨⟨(R u1 Z379 1),Z3921,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1280,(R Z2059 u112 112),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z648 6),Z4007,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1454 u61 61),(R u48 Z2331 48),Z3327⟩,⟨⟨Z900,Z4114,Z900,Z900⟩,(R u96 Z1637 96),(R u50 Z2548 50),Z3574⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3833,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1110,(R u6 Z1909 6),Z2811⟩,⟨⟨(R u76 Z459 76),Z3942,(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1346 u59 59),Z2126,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u7 Z703 7),Z4043,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2363,Z3382⟩,⟨⟨Z937,Z4136,Z937,Z937⟩,Z1693,(R (R Z2642 u113 113) u123 123),Z3611⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3874,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2837⟩,⟨⟨Z519,Z3967,Z519,Z519⟩,(R u96 Z1402 96),Z2214,(R u125 Z3194 125)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z4062,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1553,Z2394,Z3451⟩,⟨⟨Z979,Z4165,Z979,Z979⟩,Z1747,(R Z2696 u114 114),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1027 u5 5),Z1800,(R u50 Z2758 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1220 57),(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z619,Z3991,Z619,Z619⟩,Z1428,Z2289,(R u96 Z3299 96)⟩,⟨⟨(R u50 Z858 50),Z4088,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1620 96),(R u48 (R u44 Z2442 44) 48),Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3806,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1073 6),Z1860,Z2793⟩,⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1293 u58 58),(R u57 Z2072 57),Z3052⟩,⟨⟨Z656,Z4011,Z656,Z656⟩,Z1487,Z2335,Z3335⟩,⟨⟨Z913,Z4120,Z913,Z913⟩,(R u1 Z1644 1),(R (R u50 Z2566 50) u58 58),Z3581⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3840,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),(R u6 Z1918 6),Z2815⟩,⟨⟨Z472,Z3948,Z472,Z472⟩,Z1365,(R Z2142 u58 58),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z717 71),Z4047,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1522 96),(R Z2377 u112 112),Z3388⟩,⟨⟨Z947,Z4153,Z947,Z947⟩,(R u50 Z1707 50),Z2678,Z3632⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3878,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,(R u7 Z1965 7),Z2841⟩,⟨⟨(R u76 Z556 76),Z3971,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u96 Z1406 96),(R (R Z2221 u108 108) u123 123),Z3231⟩,⟨⟨(R u1 Z795 1),Z4067,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1562 96),Z2399,Z3472⟩,⟨Z987,Z1763,Z2703,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,Z1828,Z2762⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),(R u48 Z2019 48),Z2898⟩,⟨⟨(R Z628 u69 69),Z3995,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1439,(R Z2300 u61 61),(R u96 Z3308 96)⟩,⟨⟨Z873,Z4104,Z873,Z873⟩,(R u96 Z1626 96),(R (R u48 Z2459 48) u64 64),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R Z1875 u5 5),(R Z2802 u114 114)⟩,⟨⟨Z421,Z3934,Z421,Z421⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2080 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4032,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,(R u48 Z2341 48),Z3352⟩,⟨⟨Z924,Z4126,Z924,Z924⟩,(R u1 Z1655 1),(R (R Z2616 u52 52) u59 59),Z3594⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2820⟩,⟨⟨(R u76 Z501 76),Z3952,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1373 u123 123),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3178⟩,⟨⟨(R u71 Z726 71),Z4052,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,(R u48 Z2383 48),Z3417⟩,⟨⟨Z952,Z4157,Z952,Z952⟩,Z1721,Z2682,Z3642⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3882,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1184 u32 32),(R u7 Z1973 7),Z2850⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3975,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,Z1410,(R u44 Z2226 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4073,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1566 96),Z2421,Z3483⟩,⟨Z996,Z1774,Z2712,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3735,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1002,Z1783,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3897,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1196,(R u71 Z1988 71),Z2858⟩,⟨⟨Z580,Z3982,Z580,Z580⟩,(R u76 Z1415 76),(R u48 (R u44 Z2235 44) 48),(R u125 Z3251 125)⟩,⟨⟨(R u65 Z830 65),Z4079,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,(R Z2431 u112 112),Z3508⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R Z1847 u108 108),Z2768⟩,⟨⟨(R u1 Z373 1),Z3918,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,Z2040,Z2909⟩,⟨⟨(R u6 Z642 6),Z4004,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1451 u61 61),(R Z2324 u105 105),Z3320⟩,⟨⟨(R Z896 u114 114),Z4111,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1634 96),(R u57 Z2499 57),Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R Z1901 u69 69),Z2808⟩,⟨⟨(R u76 Z450 76),Z3939,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1328,(R u44 Z2121 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z686,Z4038,Z686,Z686⟩,(R u96 Z1509 96),Z2360,Z3376⟩,⟨⟨Z931,Z4131,Z931,Z931⟩,(R u65 Z1670 65),Z2627,Z3603⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3866,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2830⟩,⟨⟨(R u76 Z510 76),Z3959,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1384,(R u44 Z2175 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z735,Z4059,Z735,Z735⟩,Z1549,(R u48 Z2390 48),Z3443⟩,⟨⟨(R Z975 u52 52),Z4162,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1744 u114 114),Z2693,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3749,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,Z1795,(R u50 Z2754 50)⟩,⟨⟨(R u71 Z313 71),Z3902,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1204 96),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z599,Z3986,Z599,Z599⟩,(R u96 Z1419 96),Z2276,(R u96 Z3294 96)⟩,⟨⟨(R u50 Z849 50),Z4085,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1616 96),(R u48 Z2437 48),Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3801,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1067 6),(R Z1851 u108 108),Z2781⟩,⟨⟨(R u1 Z383 1),Z3927,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1286,(R Z2061 u112 112),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z650 6),Z4008,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1475 u89 89),(R u48 Z2332 48),Z3328⟩,⟨⟨Z902,Z4117,Z902,Z902⟩,(R u96 Z1638 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨Z190,Z3835,Z190,Z190⟩,(R u7 Z1113 7),(R u6 Z1912 6),Z2812⟩,⟨⟨(R u76 Z460 76),Z3945,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1348 u59 59),(R u44 Z2128 44),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u7 Z704 7),Z4044,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1518 96),Z2365,Z3384⟩,⟨⟨Z939,Z4137,Z939,Z939⟩,(R u50 Z1696 50),(R (R Z2644 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3875,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z1952,Z2838⟩,⟨⟨Z526,Z3968,Z526,Z526⟩,Z1403,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3200⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z4063,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,(R Z1555 u32 32),Z2395,Z3454⟩,⟨⟨Z981,Z4166,Z981,Z981⟩,Z1752,(R Z2697 u114 114),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1028 u5 5),(R u44 Z1801 44),(R u50 Z2759 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,Z1430,Z2294,Z3301⟩,⟨⟨(R u50 Z860 50),Z4089,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1622 96),(R u48 Z2444 48),Z3524⟩⟩,⟨⟨⟨Z88,Z3808,Z88,Z88⟩,(R u6 Z1074 6),Z1866,Z2794⟩,⟨⟨(R u65 Z399 65),Z3931,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1294 u58 58),(R u57 Z2074 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4012,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,Z2336,Z3339⟩,⟨⟨Z916,Z4121,Z916,Z916⟩,(R u1 Z1647 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3854,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1122 7),(R u6 Z1923 6),Z2817⟩,⟨⟨Z474,Z3949,Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),Z2161,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z720 71),Z4048,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1523 96),(R Z2379 u112 112),Z3390⟩,⟨⟨Z948,Z4154,Z948,Z948⟩,(R u50 Z1710 50),Z2679,Z3633⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3879,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1163,(R u7 Z1967 7),Z2844⟩,⟨⟨(R u76 Z558 76),Z3972,(R u76 Z558 76),(R u76 Z558 76)⟩,(R u96 (R u76 Z1407 76) 96),(R (R Z2222 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4068,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1563 96),Z2401,Z3477⟩,⟨Z990,Z1768,Z2704,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,Z1835,(R u50 Z2764 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3912,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),(R u48 Z2025 48),Z2903⟩,⟨⟨Z633,Z3996,Z633,Z633⟩,Z1440,(R Z2302 u61 61),(R Z3311 u112 112)⟩,⟨⟨Z876,Z4107,Z876,Z876⟩,(R u96 Z1627 96),(R u57 (R u50 Z2490 50) 57),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),Z1879,(R Z2804 u114 114)⟩,⟨⟨Z428,Z3935,Z428,Z428⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4033,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R u48 Z2343 48),Z3353⟩,⟨⟨Z925,Z4127,Z925,Z925⟩,(R u1 Z1656 1),(R (R Z2618 u52 52) u59 59),Z3595⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2821⟩,⟨⟨(R u76 Z503 76),Z3955,(R u76 Z503 76),(R u76 Z503 76)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4053,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R u48 Z2384 48),Z3424⟩,⟨⟨Z953,Z4158,Z953,Z953⟩,Z1724,Z2683,Z3644⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3883,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1187 u32 32),(R u7 Z1974 7),Z2853⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3976,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,(R u76 Z1411 76),(R u48 (R u44 Z2228 44) 48),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z811 1),Z4074,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1567 96),Z2425,Z3486⟩,⟨Z998,Z1775,Z2713,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,Z1786,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3899,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 Z1198 96),(R u71 Z1991 71),Z2859⟩,⟨⟨Z584,Z3983,Z584,Z584⟩,Z1416,(R u44 Z2237 44),(R u125 Z3253 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4080,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1586,(R Z2432 u112 112),Z3509⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1060 6),Z1848,(R u50 Z2770 50)⟩,⟨⟨(R u1 Z376 1),Z3919,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1271,Z2043,Z2910⟩,⟨⟨(R u6 Z644 6),Z4005,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1452 u61 61),Z2329,Z3321⟩,⟨⟨(R Z897 u114 114),Z4112,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1635 96),(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,(R u70 Z1103 70),(R Z1902 u69 69),Z2809⟩,⟨⟨(R u76 Z451 76),Z3940,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1344 u59 59),Z2122,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1510 96),Z2361,Z3378⟩,⟨⟨Z933,Z4134,Z933,Z933⟩,(R u65 Z1673 65),Z2630,Z3608⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3868,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2833⟩,⟨⟨Z512,Z3960,Z512,Z512⟩,Z1390,Z2181,(R u125 Z3187 125)⟩,⟨⟨Z739,Z4060,Z739,Z739⟩,Z1550,(R u48 Z2392 48),Z3445⟩,⟨⟨(R Z976 u52 52),Z4163,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1745 u114 114),(R Z2694 u114 114),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,Z1798,Z2755⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3905,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1207 96),(R u71 Z2000 71),(R Z2882 u52 52)⟩,⟨⟨(R Z601 u5 5),Z3987,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 (R u76 Z1420 76) 96),Z2280,Z3295⟩,⟨⟨(R u50 Z854 50),Z4086,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1617 96),(R u48 Z2439 48),Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3803,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1069 6),Z1852,Z2782⟩,⟨⟨(R u1 Z385 1),Z3928,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1291 u58 58),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z651 6),Z4009,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R u48 Z2333 48),Z3331⟩,⟨⟨Z905,Z4118,Z905,Z905⟩,(R u96 Z1639 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3577⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3837,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),(R u6 Z1914 6),Z2813⟩,⟨⟨(R u76 Z463 76),Z3946,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1354,(R u44 Z2130 44),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u7 Z706 7),Z4045,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1519 96),Z2372,Z3385⟩,⟨⟨Z942,Z4138,Z942,Z942⟩,(R u50 Z1701 50),(R Z2645 u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3876,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z1958,Z2839⟩,⟨⟨(R u76 Z554 76),Z3969,(R u76 Z554 76),(R u76 Z554 76)⟩,(R u76 Z1404 76),(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z4065,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,(R Z1559 u32 32),Z2396,Z3456⟩,⟨⟨Z984,Z4167,Z984,Z984⟩,Z1754,(R Z2699 u114 114),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u44 Z1804 44),(R u50 Z2760 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),Z2005,Z2890⟩,⟨⟨Z625,Z3993,Z625,Z625⟩,Z1431,(R Z2297 u61 61),(R u96 Z3303 96)⟩,⟨⟨(R u50 Z863 50),Z4102,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1623 96),(R u48 (R u44 Z2446 44) 48),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3817,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1076 6),Z1869,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z405 65),Z3932,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2076 57),Z3096⟩,⟨⟨(R u70 Z664 70),Z4013,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,Z2337,Z3341⟩,⟨⟨Z919,Z4122,Z919,Z919⟩,(R u1 Z1649 1),Z2594,Z3591⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3858,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2818⟩,⟨⟨(R Z495 u12 12),Z3950,(R Z495 u12 12),(R Z495 u12 12)⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 Z3155 125)⟩,⟨⟨(R u71 Z721 71),Z4049,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,(R Z2381 u112 112),Z3413⟩,⟨⟨Z950,Z4155,Z950,Z950⟩,Z1715,Z2680,Z3635⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3880,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,(R u7 Z1968 7),Z2845⟩,⟨⟨(R u76 Z564 76),Z3973,(R u76 Z564 76),(R u76 Z564 76)⟩,(R u96 Z1408 96),(R u48 (R u44 Z2224 44) 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4071,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1564 96),Z2419,Z3479⟩,⟨Z992,Z1769,Z2707,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1837,(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3915,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1232 57),(R u48 Z2028 48),Z2906⟩,⟨⟨(R u6 Z635 6),Z3997,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1442,(R u125 Z2305 125),Z3317⟩,⟨⟨Z882,Z4108,Z882,Z882⟩,(R u96 Z1628 96),(R u57 (R u50 Z2493 50) 57),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),Z1884,(R Z2805 u114 114)⟩,⟨⟨Z431,Z3936,Z431,Z431⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4034,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1502 u32 32),(R u48 Z2345 48),Z3372⟩,⟨⟨Z926,Z4128,Z926,Z926⟩,(R u1 Z1658 1),(R (R Z2619 u52 52) u59 59),Z3596⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3862,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u70 Z1941 70),Z2823⟩,⟨⟨(R u76 Z504 76),Z3956,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1375,(R (R Z2168 u105 105) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4054,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1545,(R u48 Z2385 48),Z3425⟩,⟨⟨Z956,Z4159,Z956,Z956⟩,Z1730,Z2690,Z3645⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3884,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1189 u32 32),(R u7 Z1976 7),Z2854⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3977,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,(R u96 Z1412 96),(R u48 (R u44 Z2229 44) 48),(R u125 Z3240 125)⟩,⟨⟨Z814,Z4075,Z814,Z814⟩,(R u96 Z1569 96),Z2427,Z3500⟩,⟨Z999,Z1777,(R Z2721 u61 61),Z3725⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
