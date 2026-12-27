import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 35738222010417) (lf 13429734148749316948012) (lf 138549740404776)) (node (lf 12684861589) (lf 7315628109) (lf 2039929) (lf 12684861589)) (node (lf 8560118009301034123400) (lf 1558296054712647754) (lf 3293443) (lf 8560118009301034123400)) (node (lf 170428463513638) (lf 7181492323) (lf 3309923) (lf 170428463513638))) (node (node (lf 1543675923) (lf 1663173) (lf 69826572574827) (lf 128656283091016)) (node (lf 12819095703) (lf 7449731147) (lf 1711436585126035516) (lf 12819095703)) (node (lf 11611234469) (lf 68725987057741) (lf 3211535) (lf 11611234469)) (node (lf 12953526425) (lf 1071984270166769830) (lf 3391859) (lf 12953526425))) (node (node (lf 1253401) (lf 127007486189767) (lf 132507192090799) (lf 126458467762266)) (node (lf 864779649745649816) (lf 12396644407632502292552) (lf 17249067199) (lf 864779649745649816)) (node (lf 11879702695) (lf 139103322218653) (lf 3408183) (lf 11879702695)) (node (lf 8389107757) (lf 136904835915977) (lf 3441021) (lf 8389107757))) (node (node (lf 6107127827) (lf 1663051) (lf 13577312605488510992464) (lf 131956831289446)) (node (lf 15436464295) (lf 14295793812) (lf 141304224686305) (lf 15436464295)) (node (lf 11216124835161333678124) (lf 2089167) (lf 3162443) (lf 11216124835161333678124)) (node (lf 8523358271) (lf 13355938164705535475754) (lf 1245208) (lf 8523358271)))) (node (node (node (lf 13423018121) (lf 11806208975238511067168) (lf 132507057873069) (lf 119859653066816)) (node (lf 1302559) (lf 15906480331) (lf 206716306915384) (lf 1302559)) (node (lf 7181017131) (lf 14832853195) (lf 3449251) (lf 7181017131)) (node (lf 170428463366166) (lf 1892455) (lf 3391851) (lf 170428463366166))) (node (node (lf 46730922074131) (lf 178125984563269) (lf 62129856897103) (lf 139651399532616)) (node (lf 53328528793625) (lf 13893198023) (lf 140754468831452) (lf 53328528793625)) (node (lf 15906250925) (lf 123709890978005) (lf 3195157) (lf 15906250925)) (node (lf 16711622809) (lf 62129454243913) (lf 3375481) (lf 16711622809))) (node (node (lf 84122774184073) (lf 15503843527) (lf 140203907735759) (lf 128657893703776)) (node (lf 2886000675) (lf 132506252353737) (lf 141304359002353) (lf 2886000675)) (node (lf 12819226795) (lf 9298167940976811278492) (lf 3359035) (lf 12819226795)) (node (lf 12953559213) (lf 136905372803241) (lf 3359103) (lf 12953559213))) (node (node (lf 2214830107) (lf 14698520779) (lf 141303419363565) (lf 131957099724906)) (node (lf 89464347826477860678582280) (lf 1622166) (lf 141303956250817) (lf 89464347826477860678582280)) (node (lf 132504104607919) (lf 53332555800657) (lf 3391829) (lf 132504104607919)) (node (lf 8523341871) (lf 130857723322538) (lf 136349643374616) (lf 8523341871)))) (node (node (node (lf 1679517) (lf 141300197630113) (lf 139104396091565) (lf 128655746220096)) (node (lf 2080595991) (lf 14832738501) (lf 140754200363192) (lf 2080595991)) (node (lf 129204361732267) (lf 68725987057755) (lf 3383707) (lf 129204361732267)) (node (lf 8120705081) (lf 13208364209366475784230) (lf 3285391) (lf 8120705081))) (node (node (lf 117108525703317) (lf 117111747322053) (lf 69826438324327) (lf 126458065109076)) (node (lf 10625756950164884652056) (lf 1958095) (lf 139104060407996) (lf 10625756950164884652056)) (node (lf 1433647) (lf 139103053766869) (lf 3178785) (lf 1433647)) (node (lf 136901614182553) (lf 57731273269289) (lf 3473785) (lf 136901614182553))) (node (node (lf 6789122479188201341064) (lf 99135754527527676485861384) (lf 131407411994799) (lf 139653010145376)) (node (lf 1368103) (lf 6107603027) (lf 141304358969569) (lf 1368103)) (node (lf 16040583343) (lf 1843407) (lf 3408193) (lf 16040583343)) (node (lf 139101174472861) (lf 1117024664621465768) (lf 3473791) (lf 139101174472861))) (node (node (lf 6241394717) (lf 129207314800843) (lf 141303419314353) (lf 139654083887216)) (node (lf 128104447402121) (lf 66526426865737) (lf 9482770506747171700928) (lf 128104447402121)) (node (lf 132504104607913) (lf 1585320401054597152) (lf 3318163) (lf 132504104607913)) (node (lf 140200686117039) (lf 1941613) (lf 109962437656616) (lf 140200686117039)))) (node (node (node (lf 1433759) (lf 9445602264933595480224) (lf 1135037413930401964) (lf 116561655005256)) (node (lf 1319071) (lf 1695823) (lf 2072701) (lf 1319071)) (node (lf 3288703013) (lf 68725718605853) (lf 3260685) (lf 3288703013)) (node (lf 35737953443865) (lf 131407143297191) (lf 3457393) (lf 35737953443865))) (node (node (lf 1237015) (lf 179227241070663) (lf 110621361574202983892762670) (lf 138552693194836)) (node (lf 106113677893785) (lf 53331750395977) (lf 25636626494) (lf 106113677893785)) (node (lf 4228243499) (lf 123709890928845) (lf 3162411) (lf 4228243499)) (node (lf 1548349) (lf 66527500509225) (lf 3219847) (lf 1548349))) (node (node (lf 828750302635278472) (lf 1044949476249747652) (lf 9372026984762365821102) (lf 2031736)) (node (lf 6912598055) (lf 12544200348022960848916) (lf 141304358772929) (lf 6912598055)) (node (lf 62126769446959) (lf 17114603679) (lf 3227973) (lf 62126769446959)) (node (lf 532543) (lf 1925227) (lf 105563317338136) (lf 532543))) (node (node (lf 12684861595) (lf 6241755211) (lf 9445818464107209818288) (lf 12684861595)) (node (lf 128105521225897) (lf 53332287234073) (lf 3187075) (lf 128105521225897)) (node (lf 1351829) (lf 15101206689) (lf 3473761) (lf 1351829)) (node (lf 139650863194270) (lf 68726792478797) (lf 126455112319016) (lf 139650863194270))))) (node (node (node (node (lf 40134926082057) (lf 35737953509409) (lf 13429788191944845393964) (lf 139649252048936)) (node (lf 14832345237) (lf 14027432139) (lf 66527500640313) (lf 14832345237)) (node (lf 8560118009301034107016) (lf 1558296054712647706) (lf 3326211) (lf 8560118009301034107016)) (node (lf 170428463513622) (lf 6913024035) (lf 3408231) (lf 170428463513622))) (node (node (lf 1812111379) (lf 1663175) (lf 62129856929871) (lf 131954818023496)) (node (lf 1302679) (lf 14027448523) (lf 1711436585126035516) (lf 1302679)) (node (lf 12684992683) (lf 68725987057693) (lf 3244303) (lf 12684992683)) (node (lf 16711688377) (lf 130857387475110) (lf 3424627) (lf 16711688377))) (node (node (lf 18143619768341) (lf 15503794375) (lf 140203907735783) (lf 136354072559706)) (node (lf 1008894837821505688) (lf 12396716465226540220488) (lf 17114718399) (lf 1008894837821505688)) (node (lf 12819243183) (lf 139103053717709) (lf 3424567) (lf 12819243183)) (node (lf 8389107741) (lf 136904835915945) (lf 3473789) (lf 8389107741))) (node (node (lf 10604478619) (lf 58829979623499) (lf 13577312605488510992432) (lf 136354877866086)) (node (lf 1384489) (lf 120960574849172) (lf 141304224686273) (lf 1384489)) (node (lf 106114751783085) (lf 2089119) (lf 3195211) (lf 106114751783085)) (node (lf 69823350956079) (lf 13355938164705535279146) (lf 126454038577176) (lf 69823350956079)))) (node (node (node (lf 13423149193) (lf 141300197744829) (lf 139104127639757) (lf 123158187999296)) (node (lf 2214846491) (lf 14027432133) (lf 1693419987324829752) (lf 2214846491)) (node (lf 7181033515) (lf 120960977551514) (lf 3482023) (lf 7181033515)) (node (lf 1515577) (lf 13208364209916567371846) (lf 3457387) (lf 1515577))) (node (node (lf 46731190542357) (lf 13758963909) (lf 62129856897071) (lf 119860995244116)) (node (lf 53330676293663) (lf 1695947) (lf 140754468831420) (lf 53330676293663)) (node (lf 15906218149) (lf 123709890977997) (lf 3227925) (lf 15906218149)) (node (lf 106115288604825) (lf 62129454243881) (lf 3408249) (lf 106115288604825))) (node (node (lf 101715094462613) (lf 1646665) (lf 140203907735727) (lf 131956428636256)) (node (lf 6644097059) (lf 1008921229322191048) (lf 141304359002337) (lf 6644097059)) (node (lf 16040452267) (lf 9298167940976408625308) (lf 3391803) (lf 16040452267)) (node (lf 12953559197) (lf 132506789159081) (lf 3383707) (lf 12953559197))) (node (node (lf 4093878299) (lf 15772262603) (lf 141303419347177) (lf 136355146301546)) (node (lf 89464347826477860678565896) (lf 53332287332425) (lf 141303956119745) (lf 89464347826477860678565896)) (node (lf 106114751766697) (lf 1585320401323098192) (lf 3424597) (lf 106114751766697)) (node (lf 8523341855) (lf 1071986469458493610) (lf 138548666662936) (lf 8523341855)))) (node (node (node (lf 1679533) (lf 7121298999747529801888) (lf 1135039063399416012) (lf 131954281152576)) (node (lf 4228112411) (lf 15906480325) (lf 17181909176) (lf 4228112411)) (node (lf 11678351531) (lf 53332555816989) (lf 3178765) (lf 11678351531)) (node (lf 3825541145) (lf 131407277777095) (lf 3342703) (lf 3825541145))) (node (node (lf 14295441557) (lf 116561924391109) (lf 69826438324303) (lf 128657088397396)) (node (lf 106113677910173) (lf 1712209) (lf 2089087) (lf 106113677910173)) (node (lf 3288719399) (lf 121510733455517) (lf 3211559) (lf 3288719399)) (node (lf 4093992987) (lf 66528037642313) (lf 3506553) (lf 4093992987))) (node (node (lf 720660063086346376) (lf 128106595147913) (lf 140203773485263) (lf 1884262)) (node (lf 56628003282983) (lf 1744981) (lf 141304358969537) (lf 56628003282983)) (node (lf 8781505959783715651750) (lf 2089185) (lf 3440961) (lf 8781505959783715651750)) (node (lf 16980091053) (lf 1080992019110232232) (lf 3506559) (lf 16980091053))) (node (node (lf 4093878293) (lf 15772377291) (lf 9445818464107210014928) (lf 138555109113976)) (node (lf 97318121808009) (lf 48933972287513) (lf 9482770506747171569856) (lf 97318121808009)) (node (lf 1080961229026328744) (lf 12986944727638820388896) (lf 3375457) (lf 1080961229026328744)) (node (lf 140200686117023) (lf 68727060930667) (lf 116559507521576) (lf 140200686117023)))) (node (node (node (lf 1695903) (lf 9445602264933327044768) (lf 1135039063399170220) (lf 123158724870216)) (node (lf 10671579287) (lf 5436465227) (lf 208915598770268) (lf 10671579287)) (node (lf 7315267629) (lf 53332555767885) (lf 3293453) (lf 7315267629)) (node (lf 66524816023577) (lf 130857454854342) (lf 3482023) (lf 66524816023577))) (node (node (lf 1677910035) (lf 1646791) (lf 132507192090855) (lf 139652204838996)) (node (lf 123705863938201) (lf 62127843418185) (lf 210015244632126) (lf 123705863938201)) (node (lf 4228243495) (lf 139103322218709) (lf 3178801) (lf 4228243495)) (node (lf 4362575917) (lf 136905372803303) (lf 3375485) (lf 4362575917))) (node (node (lf 828750302635262088) (lf 936859236700815496) (lf 9372026984762097385646) (lf 2064508)) (node (lf 10847144907794660253730) (lf 121510330671253) (lf 141304224751857) (lf 10847144907794660253730)) (node (lf 62126769446957) (lf 1794255) (lf 3342661) (lf 62126769446957)) (node (lf 4362592303) (lf 61030211084363) (lf 109961363914776) (lf 4362592303))) (node (node (lf 10805813397) (lf 7315497035) (lf 9445818464106941382832) (lf 10805813397)) (node (lf 6789194545579406164104) (lf 66526963769369) (lf 3195139) (lf 6789194545579406164104)) (node (lf 12685090965) (lf 17248821409) (lf 3490145) (lf 12685090965)) (node (lf 1144019871287591070) (lf 68726792478765) (lf 128654135607336) (lf 1144019871287591070))))) (node (node (node (node (lf 110512261243017) (lf 11806208975238779568176) (lf 139104396091627) (lf 109964048269376)) (node (lf 14832607389) (lf 13758980293) (lf 206716307046488) (lf 14832607389)) (node (lf 1400875) (lf 1558296054712582170) (lf 3350935) (lf 1400875)) (node (lf 170428060712982) (lf 7181459491) (lf 3424615) (lf 170428060712982))) (node (node (lf 1812127763) (lf 13557612740) (lf 62129856929839) (lf 136352864600136)) (node (lf 1564831) (lf 1712335) (lf 141304224653533) (lf 1564831)) (node (lf 15906218155) (lf 68725718556749) (lf 3326223) (lf 15906218155)) (node (lf 12416524441) (lf 1908841) (lf 3506547) (lf 12416524441))) (node (node (lf 84628054252200188107210772) (lf 1695943) (lf 132507192058063) (lf 1835104)) (node (lf 1008911880453079196) (lf 132506252353743) (lf 140754603065534) (lf 1008911880453079196)) (node (lf 16040468655) (lf 139103053717661) (lf 3473719) (lf 16040468655)) (node (lf 68723839311917) (lf 128108608430249) (lf 3506557) (lf 68723839311917))) (node (node (lf 14631026843) (lf 58829979639883) (lf 13577312605488242360368) (lf 138553901154406)) (node (lf 31339370061863) (lf 120960574849172) (lf 141304224555201) (lf 31339370061863)) (node (lf 106114751783081) (lf 1144037465285836958) (lf 3178833) (lf 106114751783081)) (node (lf 69823350956063) (lf 131407546245323) (lf 128653061865496) (lf 69823350956063)))) (node (node (node (lf 147339658756124) (lf 141300197744801) (lf 139104127639725) (lf 1572928)) (node (lf 2214846487) (lf 14832771277) (lf 141303956185273) (lf 2214846487)) (node (lf 7181000739) (lf 1810525) (lf 3514795) (lf 7181000739)) (node (lf 4362543145) (lf 13208364209916567371814) (lf 3309933) (lf 4362543145))) (node (node (lf 1243008891927830546) (lf 14295834821) (lf 69826572574799) (lf 123159530176596)) (node (lf 53330676293661) (lf 16040714443) (lf 140754468700348) (lf 53330676293661)) (node (lf 15906349229) (lf 139103322218715) (lf 3277077) (lf 15906349229)) (node (lf 136902151184553) (lf 66527500755017) (lf 3424633) (lf 136902151184553))) (node (node (lf 88520954929289) (lf 48933703852103) (lf 140203773485287) (lf 136354475212896)) (node (lf 11611218085) (lf 1080978823360118984) (lf 141304359002305) (lf 11611218085)) (node (lf 12819226791) (lf 1843419) (lf 3350935) (lf 12819226791)) (node (lf 16980123837) (lf 136904835670185) (lf 3408255) (lf 16980123837))) (node (node (lf 6241361947) (lf 129207314784459) (lf 132507057856721) (lf 138554169589866)) (node (lf 97318121824421) (lf 66526963769429) (lf 141303419248833) (lf 97318121824421)) (node (lf 132503030833321) (lf 1585320401323098144) (lf 3359067) (lf 132503030833321)) (node (lf 8523341871) (lf 129758144315562) (lf 139648178307096) (lf 8523341871)))) (node (node (node (lf 13691617436) (lf 9445602264933595545776) (lf 1135039063399415980) (lf 138551351017536)) (node (lf 10805829783) (lf 15906611405) (lf 16712007864) (lf 10805829783)) (node (lf 1417261) (lf 68725718605909) (lf 3195149) (lf 1417261)) (node (lf 8120639529) (lf 131407277777063) (lf 3375473) (lf 8120639529))) (node (node (lf 14295474325) (lf 1630279) (lf 69826438291535) (lf 131955623329876)) (node (lf 106113677910169) (lf 53331750412361) (lf 25636626542) (lf 106113677910169)) (node (lf 4228259887) (lf 139103053766861) (lf 3424553) (lf 4228259887)) (node (lf 172627486801962) (lf 66528037642281) (lf 3539321) (lf 172627486801962))) (node (node (lf 828750302635278484) (lf 128107132035269) (lf 140203773485231) (lf 1917034)) (node (lf 6912548903) (lf 12544200349672429731908) (lf 141304358904033) (lf 6912548903)) (node (lf 1450033) (lf 1843359) (lf 3522881) (lf 1450033)) (node (lf 16980091037) (lf 1117020816129196200) (lf 3539327) (lf 16980091037))) (node (node (lf 10805813403) (lf 1053962173398221003) (lf 9445818464107210014896) (lf 139654889193596)) (node (lf 128104984289445) (lf 66526426865689) (lf 9482770506746634698944) (lf 128104984289445)) (node (lf 1080969475564880044) (lf 17248821469) (lf 3408225) (lf 1080969475564880044)) (node (lf 105565935485086) (lf 62129722712141) (lf 123156577386536) (lf 105565935485086)))) (node (node (node (lf 1695919) (lf 9445602263833815416992) (lf 1957999) (lf 1638472)) (node (lf 12819095707) (lf 7449747535) (lf 208915598770236) (lf 12819095707)) (node (lf 7315234853) (lf 68725987057749) (lf 3326221) (lf 7315234853)) (node (lf 66524279021593) (lf 130857454854310) (lf 3506545) (lf 66524279021593))) (node (node (lf 10671562903) (lf 15503794375) (lf 140203907735787) (lf 123159932829786)) (node (lf 123708011454621) (lf 62128917192781) (lf 210015244632126) (lf 123708011454621)) (node (lf 7449468967) (lf 123709890928797) (lf 3326257) (lf 7449468967)) (node (lf 4362575901) (lf 132506789404873) (lf 3391869) (lf 4362575901))) (node (node (lf 6107144219) (lf 1044945627757707400) (lf 9372022478413690945710) (lf 2080894)) (node (lf 127005338443943) (lf 14765695172) (lf 141304224751841) (lf 127005338443943)) (node (lf 62126769446953) (lf 2089179) (lf 3211591) (lf 62126769446953)) (node (lf 8523358271) (lf 59930565173323) (lf 116558433779736) (lf 8523358271))) (node (node (lf 12684894365) (lf 7315529805) (lf 9445818463007429755056) (lf 12684894365)) (node (lf 8560118009301034123428) (lf 66526426767385) (lf 3219847) (lf 8560118009301034123428)) (node (lf 12684927125) (lf 141302345474209) (lf 3514795) (lf 12684927125)) (node (lf 139650795946142) (lf 68727060930637) (lf 131952670539816) (lf 139650795946142))))) (node (node (node (node (lf 11275534473) (lf 11806208975238779568160) (lf 132507057873101) (lf 116561118134336)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 206716307046456) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 12765561280206010400794) (lf 3416479) (lf 58827026571307)) (node (lf 1396149973103722518) (lf 1594332549051342882) (lf 3457383) (lf 1396149973103722518))) (node (node (lf 1220629) (lf 46734412161093) (lf 69826572574823) (lf 138551887888456)) (node (lf 1318945) (lf 16040730831) (lf 141304224522429) (lf 1318945)) (node (lf 11879686309) (lf 68725718556701) (lf 3178773) (lf 11879686309)) (node (lf 16711622825) (lf 66528037642343) (lf 3252619) (lf 16711622825))) (node (node (lf 88520954929301) (lf 1892551) (lf 132507192058031) (lf 126458870415456)) (node (lf 2617548835) (lf 132506252353741) (lf 141304359002361) (lf 2617548835)) (node (lf 11745452199) (lf 8265136760400524181660) (lf 3506487) (lf 11745452199)) (node (lf 68723839311901) (lf 136905372803273) (lf 3539325) (lf 68723839311901))) (node (node (lf 1286173) (lf 1486246156383649867) (lf 13577312604388730732592) (lf 139653412798566)) (node (lf 89464347826474012186542088) (lf 1630359) (lf 141303956250849) (lf 89464347826474012186542088)) (node (lf 132503030849705) (lf 1843297) (lf 3342673) (lf 132503030849705)) (node (lf 1040447) (lf 130857723322570) (lf 131951596797976) (lf 1040447)))) (node (node (node (lf 1417373) (lf 106115557171361) (lf 139104396091597) (lf 126456722931776)) (node (lf 4228128799) (lf 15906513101) (lf 17181909224) (lf 4228128799)) (node (lf 10994736874783114616866) (lf 53332555817045) (lf 3547567) (lf 10994736874783114616866)) (node (lf 4362543129) (lf 13208337187768711561254) (lf 3342701) (lf 4362543129))) (node (node (lf 10537345173) (lf 14295867589) (lf 69826572574767) (lf 1736788)) (node (lf 53330676293657) (lf 1695943) (lf 1153060608667254972) (lf 53330676293657)) (node (lf 8707709976289488486564) (lf 121510733455565) (lf 3424537) (lf 8707709976289488486564)) (node (lf 136902151184537) (lf 66527500754985) (lf 3449251) (lf 136902151184537))) (node (node (lf 88520954912905) (lf 99135754527527676485877768) (lf 131407411994831) (lf 138553498501216)) (node (lf 11544101029) (lf 1080987069898670284) (lf 141304358969585) (lf 11544101029)) (node (lf 16040452263) (lf 15101288655) (lf 3375425) (lf 16040452263)) (node (lf 139101174472877) (lf 1117024664621465800) (lf 3441023) (lf 139101174472877))) (node (node (lf 4093911069) (lf 15772278987) (lf 132507057856689) (lf 139653681234026)) (node (lf 128104984289447) (lf 53332287332377) (lf 9482770506747171700960) (lf 128104984289447)) (node (lf 132504104607917) (lf 1585320401323032608) (lf 3391835) (lf 132504104607917)) (node (lf 8523341855) (lf 130857655943338) (lf 105564391079976) (lf 8523341855)))) (node (node (node (lf 148439304618014) (lf 9445602264933595545760) (lf 1080994218401956012) (lf 139650862661696)) (node (lf 12819112095) (lf 8707854109071898132676) (lf 140754200363192) (lf 12819112095)) (node (lf 4094009387) (lf 68725718605901) (lf 3244301) (lf 4094009387)) (node (lf 8120639513) (lf 128108608413863) (lf 3408241) (lf 8120639513))) (node (node (lf 116558702772373) (lf 56630151028807) (lf 69826438291503) (lf 136353669906516)) (node (lf 123708011454623) (lf 62128917192783) (lf 210015244632126) (lf 123708011454623)) (node (lf 7449485359) (lf 139103053766813) (lf 3457321) (lf 7449485359)) (node (lf 172627486801946) (lf 62129453998121) (lf 3187075) (lf 172627486801946))) (node (node (lf 828746454143238280) (lf 128106595131529) (lf 140203773452463) (lf 1966192)) (node (lf 6912532515) (lf 12544200349672429731860) (lf 141304358904001) (lf 6912532515)) (node (lf 62125695688749) (lf 17114603727) (lf 3178821) (lf 62125695688749)) (node (lf 1564735) (lf 1117024664621220008) (lf 92369177608216) (lf 1564735))) (node (node (lf 10537361557) (lf 5167996997) (lf 8892402629997261095088) (lf 10537361557)) (node (lf 128104447385737) (lf 66526963769417) (lf 3162371) (lf 128104447385737)) (node (lf 1515669) (lf 17248821457) (lf 3440993) (lf 1515669)) (node (lf 139650863194286) (lf 62129722712109) (lf 1376296) (lf 139650863194286)))) (node (node (node (lf 13825851550) (lf 1630405) (lf 62129856929895) (lf 126457259802696)) (node (lf 1302683) (lf 5302214727) (lf 208915598639164) (lf 1302683)) (node (lf 7315365933) (lf 53332555767837) (lf 3162383) (lf 7315365933)) (node (lf 12953526441) (lf 127558852591782) (lf 3359091) (lf 12953526441))) (node (node (lf 10604445847) (lf 13893181639) (lf 132507192090831) (lf 1785946)) (node (lf 123708011454617) (lf 62128917192777) (lf 17249067247) (lf 123708011454617)) (node (lf 7449600047) (lf 139103322218701) (lf 3359031) (lf 7449600047)) (node (lf 8389140541) (lf 132506789404841) (lf 3416479) (lf 8389140541))) (node (node (lf 6107160603) (lf 1044949476249747592) (lf 1974385) (lf 128658296356966)) (node (lf 11678318759) (lf 14765695124) (lf 141304224751809) (lf 11678318759)) (node (lf 11215908654132681343016) (lf 1794207) (lf 3424585) (lf 11215908654132681343016)) (node (lf 4362592303) (lf 13355938164705535475786) (lf 123155503644696) (lf 4362592303))) (node (node (lf 14832378013) (lf 7315497029) (lf 24831082578) (lf 14832378013)) (node (lf 8560118005452542083208) (lf 1794139) (lf 3227907) (lf 8560118005452542083208)) (node (lf 103366442385556) (lf 1153045214430625952) (lf 3539297) (lf 103366442385556)) (node (lf 1581121) (lf 68727060930605) (lf 136350717116456) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196432983a70cad 0x19e61d384848cef 0x121a33dc03305c1 0x14242e0467d874e) (w 0x148400b467f8936 0x13ec2dc85208d03 0x364341c001002e 0x79c25b40d981ae)) (q (w 0x103420580148d0b 0x1a1e2e5853e8817 0x144a344c1810b52 0x400684f70b6e) (w 0x1a3613983ec8d17 0xe3227bc4f70001 0x13f428a468f883e 0x145629084fd801a))) (q (q (w 0x114e22a8453003d 0x602290c3350029 0x166c2c3469181aa 0xe3434ac5450d27) (w 0x10ec1f746978302 0x1a6e222801e8d33 0x12aa34ec1c90029 0x1a86266869f839a)) (q (w 0x1a8e0d184e90921 0xba2352c5af0b9d 0x90c17446a7846a 0x152628885488d53) (w 0x127a11bc2370715 0x172c2e446ab8622 0x12dc357c5a90d5b 0x1ace213848b0d63)))) (q (q (q (w 0x15a235ac1a70929 0x137c24946b78b7e 0x1aee35784888d73 0x7a35ec1cf0029) (w 0x122235fc3630896 0x15a62b485070b56 0x160a360c1710439 0x16fc2de45078a0e)) (q (w 0x127c361c5ab0b07 0x1b1e1a184a88d8b 0xb72364c4430989 0x142c29b46cb845e) (w 0x14de0df849e8a17 0x1b362d886930719 0x12e2367c1710435 0x12e2288c5110b92))) (q (q (w 0xd8400f46d18d5e 0x1b561e686b48da7 0x153a36bc5090b59 0xe4229fc53f0b96) (w 0xf1c24743918862 0x1a9635284b68db3 0x1ac633e84270d61 0x124a36dc4110029)) (q (w 0xa7425a46dd8346 0x12f621984bc853b 0x15da36fc3bb091d 0x53400f45098a12) (w 0x1b8e35f84c48dc3 0x12d4372c6ad0ae5 0x1ba6121839a8dcf 0x14d2375c40f0db5))))) (q (q (q (q (w 0x10d425a45358b5e 0x1bbe0e684ac8ddb 0x141600b85050a49 0x14960cf81710425) (w 0x1b02378c40f0029 0x67c36746f3833e 0x7540e986f08deb 0x1bde0ae80ea8de3)) (q (w 0x16ea37cc1e10971 0x1bf624d86fb8d5a 0x12da37fc1a90925 0x1adc2d5470183c2) (w 0xdee1bd80588e07 0x1212382c4450735 0x1222383c5cf0dae 0x5ac08147098322))) (q (q (w 0x1fc14a86da8e17 0x1a6e223869a8db7 0x73c290c3370a41 0x12b2386c4a90956) (w 0x148400a870f83a2 0x1c463868411081e 0x195c30e83b70bed 0xe7c22380de8e27)) (q (w 0x1c1238ac2470736 0x74435e42498492 0x12ac1a286ea8d7b 0x103c3634705895a) (w 0x1b1e27187050d7a 0x1a2a2b0c5b70ac1 0x174030871784c6 0x42408683030602)))) (q (q (q (w 0x13de27c84f68e33 0x3227cc67f0b59 0x10c438045138a26 0x145628a80168cff) (w 0x14cc27dc5b909f5 0x1a942a145338002 0x10c41c646a58302 0x1c7615f84668e37)) (q (w 0xe2a38fc2bf08c1 0x143c2aa47218862 0x12460d384908a1f 0x118a2aac4210969) (w 0x6a402d472382ba 0x1c9e057836c8e4b 0x16b2394c15d01d1 0x14342ce45098a12))) (q (q (w 0x66c244450d8e3a 0x15a416b459d85ea 0x16b62d785848ad3 0x16bc2a1472b8b9e) (w 0x1682396c5cf0a87 0x35423f838d0a0e 0xbac15f836a8a0f 0x1cc606a838c8e5f)) (q (w 0x19e2393c2ef0e4d 0xf0412f467985da 0x142424247338486 0x1cd617684848a13) (w 0x1a9a286c50d0af5 0xbdc1b546a78072 0xecc2848737857e 0x90c1e8450985ee)))))) (q (q (q (q (q (w 0x1cee2c185748e73 0x12d227cc4f9090d 0x1bec24f473d8df6 0x1d06019805a8e7f) (w 0x16523a1c45b07cd 0x11842e4c5c90b96 0x1d1e1f9849a8e8b 0xdb22bdc57d0af5)) (q (w 0x107423c457d8dca 0x148e29180168e93 0x1c0e242870305a9 0x122a2ccc59b0b31) (w 0x1cac25a474b85fa 0x1d3e35784b48e9b 0x157a3a8c1ab0425 0x13a436e455f8b5e))) (q (q (w 0x1d5626984928ea7 0x15aa297c5af0a5d 0x16dc28f456b8b5e 0x1d5e03c830a8a3f) (w 0x7a3acc363003d 0xa34254475b83e2 0xb2a236c46d0596 0x103e23a847b081e)) (q (w 0x11ea35fc4490d7d 0x1b7a3aec1670896 0xe0434b475f899e 0x1d861b087588d2f) (w 0xa8413181bb0a29 0xc041c6805f036a 0x15bc2c383030e32 0x16fc2cd82d10a96)))) (q (q (q (w 0x15141c0830d0c5e 0x195425687050a82 0x101437880670302 0x11e4375818d01aa) (w 0x18fc30686530bee 0x11fa236c3a508da 0x1d7c23645878b42 0x7c409881d706ba)) (q (w 0xd4c1b086d9081e 0x1d840a1844b099e 0x50c1a9840f0792 0x133c36c87610896) (w 0xd8426786e306c2 0x103e1e484908263 0x634236c1d90301 0x1b8e14782ca8b43))) (q (q (w 0x107c1d483f308c1 0x133c2474719857e 0x1d9604c80c48ec7 0x94e02c825305d1) (w 0x1d9e19f83410029 0x1da61a283430029 0xdb23a2c7450d09 0x15dc191849f00de)) (q (w 0x640fb476b8b82 0x3c20b41f783f2 0x79c0db41f98022 0x16bc2c2838c8edb) (w 0x104c00984148b0b 0x10562c185968827 0x11ea3b7c463093a 0x40a3b8c4ed0592))))) (q (q (q (q (w 0xfcc31947738012 0x1dde21884b48eeb 0xe323bcc3cd092d 0x61206bc0d70706) (w 0x264061438d81a2 0x16fc2de849c8ef7 0x1df6188849a8b7b 0x15623bfc5c908c5)) (q (w 0x13ec00045598b4e 0x1e06188862a89f7 0x146e00685710a35 0x6020f7c1ef0971) (w 0x5a09ec13f027a 0x102400a40178a3e 0x1b6c256451f880e 0x10fc00f46db8956))) (q (q (w 0x16f42d5443f8882 0x16262df85888883 0x12222dec00500b5 0x166c2c544418882) (w 0x166e37283708b17 0x11f2372c00504bd 0x11ea3c1c475054e 0xe041c84785854a)) (q (w 0x1c4627187108723 0x227fc4ff0001 0x140c00045018a02 0x140e28c800c8003) (w 0x3228bc5170019 0x16041c3400d8a3a 0x14662cf847e870f 0x11fa28ec5a308fd)))) (q (q (q (w 0x172c2b6447f8b4a 0x14662e585188adb 0x15ba2a5c5bf0a95 0x16fc2c3456f8b7e) (w 0x14762d7851c8b03 0x14a229cc5b70a71 0x16e42b145298b72 0x14ae2d3852a8ac7)) (q (w 0x140a27fc5a709fd 0x15c428045038b22 0x14f62a6853c8a03 0x32000c54d0001) (w 0xe9c359400d8a9a 0x60429f82048a9b 0x15c60ec818d01aa 0x4961f3812507dd))) (q (q (w 0x8122c3c2730449 0x12522c8c1d9031a 0xed4243459f8782 0xf9c092841a8b47) (w 0x169e00880628b4b 0x1696110822f0b49 0x16be170808305b9 0x16de2d7834905b9)) (q (w 0x19142dcc3110c7d 0x191417d85e08b7f 0x1ace1f986548b97 0x1e1e0c6818f0bad) (w 0x19623c4c0cf02fd 0x8c412d478b876a 0x17a417c86248463 0xbec2ed478d8c9a))))))) (q (q (q (q (q (q (w 0xbf42ef478f8c36 0x1e363c6878f05ee 0x28c22d839305d1 0xe4e15883650032) (w 0x195a3c7c1e70971 0x27c03146b38d66 0x1e4e20f83de8f23 0x89238dc3810e35)) (q (w 0x44a3cac2af0556 0xaac092c3ef024a 0xf9a3cbc01d0557 0xc07547998a3e) (w 0xbdc2f840eb833a 0x884185419d8bea 0x65c0ca85d68f37 0x7640df82048f3b))) (q (q (w 0xa94157825e8f3f 0x193418886428f43 0x1e8e10f82e88c87 0x77430647a585c2) (w 0x1a042b182668f4f 0x1e3c2c085cc8f53 0x7460e8840a8f57 0x124a3d6c4a9095a)) (q (w 0x42ad47af835e 0x1af425540018452 0x1eb41a283430816 0x1ec61e0848e868b) (w 0x1ece0f581e90a29 0x17523dac1e70305 0x15ec1b547b78a1e 0xafc31047b98b66)))) (q (q (q (w 0x35438d47bb8cd2 0xae615c836a8f7b 0x18723dfc74f090d 0x108423047c18772) (w 0x342c747c3857e 0xafc17c836a8f8b 0x179e39785e68f8f 0xb7a18dc31b0571)) (q (w 0x102c25547c98662 0x148e29585228f97 0x1c3a128c00304a1 0x108432a452b866e) (w 0x109c307470f8cae 0x1f3e17684888f9b 0x7a14ec29d06d5 0x76430b47d186b6))) (q (q (w 0x14ac205870c8fa7 0x1f5e2e684b88fab 0x1f6632584210c91 0x16ea3edc3bd0dd1) (w 0x163420047dd8a22 0xc8415c451b8a36 0x17142bd836c8573 0x14c600b85308b1b)) (q (w 0x1e023efc07f00b5 0x2bc1034781863a 0xa0c16547e1837e 0x35434484868fc7) (w 0x9f428a4689875e 0x126c1b5829d0382 0x12e40f481eb093e 0x1f9e17d84888fcb))))) (q (q (q (q (w 0x7a3f4c1dd0fc1 0xd7c3e847eb855e 0x1fbe20584b08fdb 0xc2a3f8c0a305d1) (w 0x17418147f3813e 0x113c228801e8feb 0xaec1fa84608fef 0xc4e18987f48577)) (q (w 0xc2a087c539021d 0x109c32945398f22 0x1fe61d284948feb 0x15023fdc3c70929) (w 0x14c405847fd8b06 0x14c6287857e8163 0xdbe053857b06dd 0x15fe0cc80af0411))) (q (q (w 0x1ffe0e083ff0939 0xc8e19181c3093d 0x144c19083fd0935 0x1fa2190c7ff0646) (w 0x342b348018332 0xe042c048038582 0x1f2c0e78766900b 0x10bc25b41cf8f5a)) (q (w 0x7a0f4c1e9100f 0x202e1aa880986a2 0x73e3d68341039d 0xa2c24782550599) (w 0xcec172837f054a 0x56410242cd89ba 0x16ec2b6830085cb 0xc5c18c87b2901b)))) (q (q (q (w 0x203e27587ae862f 0xc0a408c16f08f1 0xb1c1bf481385a2 0x205e2438658902b) (w 0x8c600a87eb0461 0x972347c3810d1d 0x134c3d747eb800a 0x1f404082cc9033)) (q (w 0x83c04c80c080fb 0x1f400a828f06fe 0xcec25484ad025a 0x74c0ea801480fb) (w 0x4400784188103 0x30629882068133 0x16ea107c44f0249 0xf3424a42cd8a32))) (q (q (w 0x15c04a80c48833 0x5742c8409580b6 0x206e213876e8b23 0x31240ec1b10925) (w 0x13ac36e40c5807a 0x20860508050903f 0x4f60f6813d096d 0x12d20f6c4e50959)) (q (w 0x1bc102442d885a 0xb4416b48238412 0x209e0a28172904b 0x141e20f83810a0d) (w 0x1184242824d0715 0x65436685a29053 0x14642d445a381aa 0x1b0e36187ce8a33)))))) (q (q (q (q (q (w 0x1252366c3250935 0x108425b482b8786 0x36e29980da905b 0x574299c2bf08c9) (w 0x20c627386de905f 0x20ce168831505ad 0x127a36fc4db0dbd 0x4cc1024835862a)) (q (w 0x160c2a8413b8276 0x20e604784b8906f 0x12da41dc2b107cd 0x11c4277483d8862) (w 0x131241fc2170426 0xf2424b4841889a 0x73e27281ce9087 0x1d12422c4cb0951))) (q (q (w 0x1fc0614847857e 0x212e09081129093 0x121203cc07900c5 0xc7c1b6484d8a32) (w 0x13b41bf431f815a 0xefc20d484f8592 0xe6c1d180df10a3 0x214e09282890446)) (q (w 0xfa42ac17108f9 0x7c426248578146 0x133442dc45710b3 0xad4037851490bb) (w 0x1be15c836b06da 0xefc15ac0dd0739 0x102c0ea84ac873b 0x202e223880a90bf)))) (q (q (q (w 0xe861d0814108ed 0x218614a80850029 0x5440fe801b08b1 0xff40e1851290c7) (w 0x1ad20e1c49b093e 0x4d440348658786 0x14162828592826b 0xb7a2c9c17108e9)) (q (w 0x160c3a348078066 0x1c6638c831d0b2e 0x812433c0af0af9 0x2a41b648698236) (w 0x21ae1d984848153 0x1bda436c1bf0939 0x1bde1db80030332 0x21be1ff815b08c5))) (q (q (w 0x21c6192822705a9 0xc9e0e38327093d 0x12a2038c071040d 0x3542c24873880a) (w 0x21d618e849a8b0b 0x10e239fc73f096d 0x133437744398a0a 0x15c60df85708a0b)) (q (w 0x21de0d280330b79 0x123a43cc1d90305 0x6fc2c8487b89a6 0x1f0e1db87c290fb) (w 0x1ba43fc31106d5 0x80c1b8406f9072 0x220618885368407 0x44a441c1e70301))))) (q (q (q (q (w 0x11341d14885828e 0xe76223839c910f 0x3aa223c3810e41 0xac43cb40eb8772) (w 0xc6e175831a8773 0x141a2d1c3af0b45 0x1e0424d45078756 0x1e5e0a7801e8e43)) (q (w 0x1952444c0050201 0x115426247198e32 0x18b418a863c9117 0x7643f0463d8f02) (w 0x3c1a54781831e 0xb36166849a911b 0x622447c6fb0df1 0xa8c3f1418983ce))) (q (q (w 0x7ce0f9875a9123 0x43a23ec3cb08f9 0xfcc289813b0192 0x6dc0da828100da) (w 0x14dc43687ff0302 0x16ac2a58583037e 0x16d428785a90d0e 0x7140ad820480db)) (q (w 0x43e27685928193 0x126a09dc3cb1111 0x13a44214281862a 0xec41c74843835a) (w 0x137c3ea438f81aa 0x217e42f84a88fab 0x44a444c1490225 0x44e1f683e70296)))) (q (q (q (w 0x224e19c833d0029 0xe7c1cd814f01bd 0x225e20a8460912b 0xfa244cc6770909) (w 0x6843c4489b8816 0x4ac0bf489d805e 0x139c36c489f825a 0x64403684869143)) (q (w 0x19c40f0861280db 0x21ae178886a9147 0x2296149829505c5 0xb7a28cc5190cf9) (w 0x5233ec03300fe 0x194a453c333065e 0x21a2454c5f7075e 0x98c28a4869823e))) (q (q (w 0x22ae22b84c484c7 0x21da28cc3810a31 0xd5c3ad48ad814e 0x1b23adc4c5014a) (w 0xd6400f406d83b2 0x1d6c225844906b3 0x5c0e1444989ae 0x10b40f587ff062e)) (q (w 0x160c35681e90da2 0x12a20e1c5ab0b52 0x15fa0f4c4ad0de2 0x160c35541eb82ba) (w 0x10b626f8344862f 0x1d36218874d0e35 0x12ac25483430101 0x1d6e1e387628687)))))))) (q (q (q (q (q (q (q (w 0xd0e38286f10685 0x1a7236cc4e90db1 0x11ac097469d8396 0xc54183446b88e2) (w 0x1c161a686448de3 0x64430647ff8e6a 0x22c60ca85f6915f 0xb7a459c14102e5)) (q (w 0x160c3be48b59126 0x3fc0938174916f 0x20c01b41758202 0x1f8418b85509173) (w 0x5743b74317837e 0x22f60a184789177 0xe8a3cac79504e9 0x15ec1b848bf848e))) (q (q (w 0xbd417885da9183 0x23161ba82dc9187 0x231e2fa83b50c95 0xd0a3e0c7c10bed) (w 0x3340bf43438992 0xa443b480811193 0x232e33d803305be 0x23360e984110955)) (q (w 0x233e0b883bf0201 0x60240ac4ed1029 0xc7432248d181b2 0x1c1e38384b891a7) (w 0x235632a83810ca5 0x19c4330874d0cd1 0x1954218865291af 0x1ab446dc4b711b3)))) (q (q (q (w 0x234c31748dd8b52 0x19b43a6866491a7 0x1dc03146758cea 0x1de25c865c80c7) (w 0xfa246fc4ed08f1 0x1ef2470c1510292 0x194c32a883d0e56 0x239632e88e38bee)) (q (w 0x1b5c3ff48e7879a 0x18bc32e84b90b9e 0x23a60eb83a50cb2 0x191430e8421108d) (w 0x196a423c6570caa 0x1edc40048eb8d66 0x23be0ae860c91db 0x8ca478c7350c89))) (q (q (w 0x8ca479c2550516 0xbc431945a78b4e 0xbb432248f58c42 0x23a41e088e691ef) (w 0x169c0eb83a506ba 0x239e00c82210616 0x1f42474c0790961 0x205a473c8e7014a)) (q (w 0x197425c85cf0dae 0x1a3e06a868e902f 0x1e6c04e806305bd 0xa2c16548e791ce) (w 0x23b437c48f984aa 0x23ee12382e891db 0x3ec066822f0029 0x201c16f8009006a))))) (q (q (q (q (w 0x23fe00e81f491fb 0xf9a395c72b1079 0xee400f490182a2 0x240e11080a51202) (w 0x1974482c6ad0f1d 0x24260cb85e0920f 0x1da485c6d7090e 0x239a485c90b0b9e)) (q (w 0x64424348e79206 0x1ab446d865c9207 0x75c46dc49b0b76 0xf2c02d879c921b) (w 0x196440b86b30316 0xd2c041807f11b6 0x75c1d2834d0746 0x236e0a68151061a))) (q (q (w 0x1f7624d87dd0cb9 0x243246dc8db0cb5 0xf1c1e0865b11d6 0x2943e8830d11b6) (w 0x8cc12b821f06ba 0x12aa12bc8e70522 0x196246dc4c10102 0x75c32e88dd0ffe)) (q (w 0x18bc0a8814d0746 0x236c05287d1074a 0x1ffe26f87ae8fa3 0x1f44174803f03ee) (w 0x87c12b80a511b6 0x235212bc8e70522 0x21f42fb47d18746 0x237600e81fc91b7)))) (q (q (q (w 0x22f2486c4e91021 0x7ec27988bd82a2 0x87c34d83a283f7 0x3dc02d890a921f) (w 0x2044105820d08d6 0xf5400f81510292 0x23e40fd88a705b6 0x243c40b818b0cb2)) (q (w 0xca4052835b0dc2 0xd7447382570662 0x95c11683a503ae 0x23ac3ee865a83f7) (w 0xc340eb81fb0417 0xd7447382570662 0x229c48681f683f7 0x54419488f906ba))) (q (q (w 0x239c12b81fb003e 0x5fa106c35b014a 0xf4c0d680cd0d3a 0x7dc116821f0746) (w 0x1b8400f8151041a 0x229c16d829106b6 0x294473835d04ae 0x240400f41f783f6)) (q (w 0x239c052830906b6 0x14dc30641f783ee 0x19cc344860083f7 0x6c46e420d8cca) (w 0x11ae17b864e84af 0x116a327c1950d11 0x50c09746898562 0x10c433447dd8292)))))) (q (q (q (q (q (w 0x108432f48dd8cc2 0x183232fc8dd084e 0x76410648dd83b2 0x19cc3008615032a) (w 0x18560b48478841b 0x205a339c1dd0c21 0x24142d448e783ce 0x17a4177863691f3)) (q (w 0x12e2326c5cb0c9a 0x16a4356890b8f4e 0x243e3d38816921b 0x5fa488c169003d) (w 0x18a487c90f0316 0x1e6c3e48063813e 0x1f26031830a813f 0x2122427c0b7109d))) (q (q (w 0x244e10c82150342 0x205e40b81e70cb9 0x18e3cd806305bd 0x197447c88f10cb1) (w 0x3741d1479b8c5e 0x1b430648f188ae 0x6422d406d8cae 0x245e342865c922b)) (q (w 0x52e1f3814b07d9 0x17da48cc1d90c0d 0x46c23048ef91de 0x1f34309411b88ca) (w 0x4440b1812e8f9b 0x9c6138883a825f 0x3e641f80f90431 0x118a48dc1dd0c1d)))) (q (q (q (w 0x10c448d491d87e6 0x179248fc4b90ce6 0x192430885fb1002 0x1f3425a466d8cda) (w 0x3542d047cd8df2 0x223e44785368b43 0x14da490c1d90c1d 0x9c43a147fd8ffa)) (q (w 0x79c47247438296 0x248e0f388e291cb 0x116a471c7a711c5 0x7a22dc3e70296) (w 0x16241f049258296 0x1cf632f873c924f 0x24a615782b10745 0x1dfe2aa84210efd))) (q (q (w 0x185622584d70c29 0x2492495c65f0969 0x1842138c7f304e2 0xac423c49258df2) (w 0x234c24f492d854a 0x1874178862e925f 0x6440ca85ee9263 0x24d6178861a9267)) (q (w 0x12e449285551145 0x247e48f84b4924b 0x84c40bc18b102d 0xd3c4888218926f) (w 0xe9440b491189da 0x8ca40bc911107e 0xc2c3c8801100c6 0x33c487483f8442))))) (q (q (q (q (w 0x205c41f83cb0cba 0x1fcc03c87c9074a 0xc2c3c88075001e 0x24da41fc1f70442) (w 0xd3e1a7801f02ca 0xe941a784ef01f1 0x209c45983a281f3 0xf441a684ef0432)) (q (w 0x3c03c821f01f2 0x23f203cc79100ea 0x37432c87bf0316 0x3741d1841d028a) (w 0xf5c32e835b003e 0x87c1d28233079e 0x8b41bf879a81f3 0x1e427880f904aa))) (q (q (w 0x1fcc0fb83a5107e 0xc2c3c880750022 0x18b203ac35d0442 0x23a203cc61905ee) (w 0x88403a830b0fe6 0x18bc17985e080eb 0x169c18540f98c3a 0x9562c1892e828b)) (q (w 0xc2e32e83a51245 0x5121a7c4210cad 0x239432e41458032 0x5141e683c10843) (w 0x1d41d287ed00c6 0x18e1ae822104e2 0x18c184814b0fd9 0x7ec235861c80eb)))) (q (q (q (w 0x1a7448f85cd0b06 0x5161ea80cd02fe 0xefc0cec1950339 0x23e40c58485028a) (w 0xe9432e865911ce 0x1d4148830d06ba 0xcc445382db045a 0x82a0a2c0630652)) (q (w 0x5141ae865d03ce 0x1d4031830d0662 0x33c40b890e828b 0xd7c119865d0796) (w 0x3c0fb83a506ba 0xd2c042807f0106 0x18c1488145069a 0x1cd43ec84b483ef))) (q (q (w 0x17042dd86d70d5a 0x196432d865d0936 0x7dc1ae862f11d6 0x18c18683a5069a) (w 0x197203ac14500ea 0x241c2d441f78f1e 0x5141d2879a8417 0xd740318075065a)) (q (w 0xfc3b2872480eb 0xca41af87a50ea6 0x8cc005833305b6 0x18c14883c70792) (w 0x137c386414580ea 0x1974475884684e3 0xc241d287ed0296 0xcc41ae834d028a))))))) (q (q (q (q (q (q (w 0x235a16dc22d00c6 0xd2e2fe866101aa 0x18c235c2910465 0x116c21042db85b6) (w 0xd6c16d83cd0782 0xc241d2814506ba 0xfb2031c07500c6 0xf0411940758246)) (q (w 0x188417b86488247 0xb6e2c181fa828b 0xafc30c44218b9a 0x79c3e944f18c5a) (w 0x1e417689348b4f 0x1c36009888c80f3 0x58600b853b02c1 0x127c1b6811500dd))) (q (q (w 0x12d409f830d114e 0xca416e406f8972 0x14ee11d8224822b 0x186a37ec6fd096d) (w 0x1c963138619063a 0x246a3b2c65f096d 0x12e425a88a3084e 0x1e6e0df88ba8f23)) (q (w 0x11823ecc58b0ba1 0x1eee33486490f76 0x230c2ee82fd0c31 0xe940ca87be8fe7) (w 0x205e32985f70862 0xc743f2c76b0fc9 0x484067482785da 0xb0c41c8370907f)))) (q (q (q (w 0x3427e85670d02 0x205e40b86548587 0x20e619684e110e5 0x160c0e38071093d) (w 0x1c62da850f0b56 0x101c136832b052d 0x11601c8044838f 0x71e2038063038d)) (q (w 0x47c21b827d0585 0x127c25a86ed06d6 0x160c356857b10ea 0x16a42d986d70ed6) (w 0x234c39a82ed0b56 0x18bc32d834d0c8a 0xf54125845f074a 0xa5e04084b084fb))) (q (q (w 0x16a435687111215 0x20e432287350587 0x205c1d2827d0c5e 0xd416f427d8ca6) (w 0x9cc29d432b914e 0x101e40b806307aa 0x101c204832b0a3d 0x9f632c881704fa)) (q (w 0x872195c5370c09 0x1bca203c1ab017e 0xb1c0e3481789da 0x20e634e8214838f) (w 0x211e0b8819f09da 0x209c32241c7838e 0x12e40eb87a7038e 0x1b5c2c186ad0af6))))) (q (q (q (q (w 0x12142d585a90b66 0xe9430e862f05e2 0x196432d827d0796 0x1a743bd8524838f) (w 0xb8c01a87c904da 0x12741f88063100e 0x75c3d387b30382 0x12e437682b900de)) (q (w 0x160c356857b0ed6 0x16ac2d485b30dae 0xd3432282f7090a 0xe94329861d0cb6) (w 0x19640e3827d0796 0x121417b870480df 0x187425a85cf0dae 0x9f41e583a511b2))) (q (q (w 0x1be32c806f038f 0x1e415cc2c30909 0xae2161c32d0662 0xb0c16e862f05e2) (w 0x9f41e583a50c3a 0x1964037840500c6 0x3ea037c659038e 0x1baa0e3c19f019a)) (q (w 0x138c257821d0172 0x11e43f183ea84fb 0x1be037865c8573 0xb0e2ec85370bd5) (w 0x1d3a1f5c22d0cf5 0x1bc32b8653084e 0x172c1f5862e8e0b 0xe9438284850e6a)))) (q (q (q (w 0x19140378659079e 0x227c453406f869a 0x1be037865c8e0b 0x1dee01780b900b5) (w 0x1ece2d486ad0eed 0x5fa3e4c8d303f5 0x1f8e0d2805b01ee 0xcae31387250655)) (q (w 0x1832313c7c90cb5 0x189a392c5f70b42 0xd7403746278b06 0x1f26436860c80df) (w 0x84a331c5a10cc5 0x28402c482782d6 0x6fc3064873812e 0x1e4e1c08792911b))) (q (q (w 0x23fa451c38b0ca5 0x16842fe48a78036 0x168245dc6610c26 0x1e6c303453f8a7e) (w 0x225c24d48d78be6 0x197c20f866e912f 0x23960d1875491b3 0x106a473c4270cb9)) (q (w 0x6c48a48e9852a 0x239e473865691fb 0x235a47fc14d01c1 0x14840f447758eea) (w 0x227a46bc4db119a 0x148437f8037806e 0x137c0d1852b0dde 0xec42fb452b84e2)))))) (q (q (q (q (q (w 0x1f860c787e0920f 0x1f82487c1b10929 0x1e023f0c6071232 0x7aa488c5c70a1e) (w 0x212c1f6453f8a7e 0xeac2f849158296 0xea42fe491f8c46 0x1fa248fc91f0762)) (q (w 0x123a3f4c537106e 0xbbc2f04935898e 0x24e60d48494926f 0x123a49dc289082d) (w 0x10a4340493d89ba 0x2ae055836c8853 0xb72430c12d10c1 0xe2446c493f8662))) (q (q (w 0x71e0b581c691b3 0x24fa44ec00f1139 0x12cc492409f813e 0x52411183ee924b) (w 0x250637083a3003e 0x1384466876703d1 0xd841b1894083d3 0x2362270c44d1082)) (q (w 0xb44378484188be 0x232e0d288ca8de3 0x2272347c3ab0d1d 0xcc404f41cb8396) (w 0x1f626e807c813f 0x18ca372c2c90dc9 0x7c4445489d883e 0x11ec37184749117)))) (q (q (q (w 0x1636057858c88f7 0x23a2371c1a70ef1 0xf34487470d8e1a 0x77c0ac82088ef3) (w 0x77e1d4853282b3 0x1872299c2730e85 0x194c322865b0e32 0x133c20747198cae)) (q (w 0x1d0e1498232881f 0x246c3b287770ce5 0x1cac22346738eca 0x23541d288a2888f) (w 0x1c6638c862e8e57 0x19842fc83b70c3d 0x1f142014765923e 0xc6c18f87450236))) (q (q (w 0x15ec30e82eb057e 0x1e3c2e885d30b32 0x195c1ec83a5084e 0x191430686530c5e) (w 0x77a08dc4990cba 0x187417582bf0406 0x17442cc85430f6a 0x19cc2e785d30af6)) (q (w 0x191430686570cbe 0x8d417480390c5e 0x173c32985ad0e56 0x46c32e86730cbe) (w 0x166a08dc1b1092a 0x187434280af057e 0x178417781b18c1a 0x23020efc657084e))))) (q (q (q (q (w 0x2bc2e982eb057e 0x1e3c330861f0bc6 0x166a0efc1df0c1e 0x1864057878f05f2) (w 0x181c31a85dd09e2 0x191408d865d03be 0x181c0c785dc8237 0x195c0d885e083bf)) (q (w 0x1bfa0d8c65311ce 0xbac0d8420389ea 0x1e442e685830656 0x46c101862f0c8a) (w 0x24e208dc6d50cba 0x94a0d8c11b07a6 0x1ed41048039014e 0x246c2fc818d02ba))) (q (q (w 0x173c2a187250c1e 0x22ec3c785d50a1e 0x173c2a181a9092a 0x19740d8811b0f1e) (w 0x17e40f585e2814f 0x6c6323860f1236 0x97c12e828b059d 0x22ec39281b08407)) (q (w 0x173c2ea85430a1e 0x6c608d80a70f1e 0x19c4301853f0bd9 0x6c43e986670c2e) (w 0x29e08d80a70c8a 0x46e17582f90bb9 0x46c30c82ef0bb5 0x6c61e486b48237)))) (q (q (q (w 0x1732129c3c9121d 0x235c32e878f0c4e 0xc740fd40a7814e 0xc6e06a85ee859f) (w 0x199430080d50ce9 0xcae39e849a863f 0x180c2e088410b09 0xc74195849b0cce)) (q (w 0xfba18fc34b063e 0x3c20d432b829e 0x14cc38685390022 0x1d4c05387d504e6) (w 0x14ac38c4011814e 0x1a8a201c011014e 0x29c20188430616 0x14ac053430b8022))) (q (q (w 0x12541d2831e8807 0x191447581a30832 0x1b6446a84030c5e 0xd7405380110616) (w 0x29e1e9848e8023 0x194a03dc07b0439 0x4140a9430b920e 0xc2e185861c863f)) (q (w 0xf82201c4dd0cb5 0xd34008452b8702 0xab4154839a8023 0xe7c3cb839a8553) (w 0x19541a7865c8a67 0x14fe11e8894869f 0xe7c1cd814f08b1 0xf7c3ec84b68b0b))))))))) (q (q (q (q (q (q (q (q (w 0x166e0d7859e87bf 0xe6a091c2930245 0x167a157c2af0562 0x11441f7459f8352) (w 0x4409180628c4f 0xaa411185328247 0xad622882b48ce7 0x12521f7c22107dd)) (q (w 0x1c140d4867b00c6 0x19d640380330352 0x1782382c2230735 0x2d43a8470d815e) (w 0x1cae1d9861c8e33 0x194a39ec03302fd 0xeb430e4745883e 0x170436b88988ea3))) (q (q (w 0x5b406681028f8b 0x23ac3e2849a82db 0xafc20f84608f8b 0xe9c1d686228fa7) (w 0x1f562668344875b 0x7ea3ecc23d0449 0x22a4243473b8e76 0x187c1d986609087)) (q (w 0x55418f43ad875a 0xece3a88652863f 0x122244cc3c30569 0xb3c32248a3915e) (w 0x233647b862e9183 0x195c395c72b0cb1 0x1e2e3c585f691af 0x118a46cc0af0bb5)))) (q (q (q (w 0x14da0adc15b07ee 0x1dd431c49079222 0x12461e184908eeb 0xb040af853d0acd) (w 0x1b361fe86cc9223 0x1a604580690161 0x17da045c7750c69 0x1cd2058c60d0f36)) (q (w 0x19bc324866b11f2 0x1b5c3e746338c66 0x1612324c5cf0322 0x19722c2c35b0486) (w 0x1abc39a477586ba 0x191431785550d5f 0x80a3cdc7750caa 0x1784002835b0486))) (q (q (w 0x173c36b8489032e 0x1914317855505da 0x1cac3c5865d0caa 0x195c1ae879b074a) (w 0x201c2e5435b813e 0x15542e786d7090a 0xcc433b87750caa 0x19dc3cd43318cae)) (q (w 0x1abc3bb472b8662 0x19a4330864b0c6a 0x19dc198872b0ce2 0x196c1ae834d06b6) (w 0x2340c143318cb2 0xd742c2408d811e 0x19e434785f2811f 0x1cd21adc6d70b5a))))) (q (q (q (q (w 0xd6c31885f9076a 0x21042d1435b8dae 0x24ac30186670702 0x2021adc35b0b9e) (w 0x12ac254833f867e 0x137c25543b589ba 0x19f402d44a9839a 0x196a2c2c0350352)) (q (w 0x232400a45a38c7a 0x2e4145863d8d3a 0x142de825f04ba 0x1b8410946798356) (w 0x7400c81650202 0x1abc07081008d5f 0x3740b281008e57 0x1a7441380148f17))) (q (q (w 0x97c12e828b0f37 0x2d42de823d005e 0xf140d580050142 0x97c15386e88143) (w 0x1e2c050801f0482 0x2860d58005078a 0x1a7400a816b0e55 0x8ec12e42418456)) (q (w 0x1401780470482 0x19e2120c0a10356 0x1e6a120c2410476 0x6ac2de802f0456) (w 0x2e4115863c84bb 0x9760d5825d008e 0x6ac01780470f35 0x16f405c863c8cf3)))) (q (q (q (w 0x892395c1ab0cf2 0x96c395878b8506 0x976002825d0476 0x89414182a304e9) (w 0x2e42de428391e6 0x382151c1ab005e 0x5406681c70fba 0xa0c12d822b0d3a)) (q (w 0xf3403780050476 0xa8c1f580a10482 0x97412083cb0826 0x16f60f886d28507) (w 0x54115826b0a75 0x16f40fe814d038e 0xa0c01e82a3000a 0xa541a3414d84ba))) (q (q (w 0x1414255835304bb 0x52135c1cd099a 0x38412d81c70456 0x101a00ec01d054a) (w 0x7c1b2816509ca 0x73401e8005003a 0xa8c0a6823b04d6 0x9041e6806f07d6)) (q (w 0x7611d82e90142 0x245a050c8850655 0xe142c0414d869e 0x186c17985de8483) (w 0xc3c322426b8236 0x123a141c62f0c7e 0xcae1e482a389b6 0x1e8a29dc1a70925)))))) (q (q (q (q (q (w 0x1f1c30f45bd90ae 0x15ec1c586610c8e 0x1e3c2e785d30b5a 0x23542f0865d0cbe) (w 0xe4c11a822307ce 0xc34252885705d2 0xcac2de82dd127e 0xf341d284dd098e)) (q (w 0x8d646583c30a76 0x153a195c85705d1 0x8d435a4393920a 0x153e42b87a4846b) (w 0x602250c1bf0941 0xc5431746d38b4e 0x1e6e419865a8e57 0x17723d2c8310c89))) (q (q (w 0x9523eec31d0fc2 0x1f743038551037e 0x20c449c865b063a 0x9561dd86a30f4a) (w 0x17b23eec88f0c19 0x196c3ee8617120e 0xeec351893904aa 0x1ed212ac6df0f4a)) (q (w 0x1c52351c5cf0a86 0x1b7e1dd86b50776 0x18342f0858d03f5 0x1c561ae863e8b1b) (w 0xa441a447a58cba 0x161433a867b100e 0x1f8601188128fbb 0x8c2c083dd0de1)))) (q (q (q (w 0x9fc2b78401005a 0x163c35b82d105aa 0x9fc281800d0a5a 0x126c16a811f00e6) (w 0x160c35b82d1106a 0x88403a80148047 0x1ce43080850522 0x1a6a03ac6c5090d)) (q (w 0xf7635487db007a 0x15c02d84df0189 0x6a42c280330fba 0x13f401582d680b7) (w 0x158c13387c307ee 0x89c14f82390aba 0x1664128824f0602 0x15e42b5855f0ade))) (q (q (w 0xc3e385770aea 0x19742f085f7057e 0x117c38983890c3a 0x1bfc3d8811b0922) (w 0x14ca062c30f05a2 0x93e15782398fe2 0x94617380a30a65 0x1602200c1910f9d)) (q (w 0xb7a2aec4ff0706 0x13d22afc2e10522 0x158e24984950792 0x14e01880bb00a5) (w 0x2ee0b883cb0ee1 0x97e16483cb04bd 0x132c422833f0955 0x65406a88828b1f))))) (q (q (q (q (w 0x2bc17c83728d8b 0x1dc6445876086e7 0x1e8410147c389a6 0x1f3e14982dc8407) (w 0x15ca3f8c0350815 0x68c35c45118a22 0x209e44e86348d73 0xd0625683410f95)) (q (w 0x225a268c4d1091d 0x1b3a420c2bf0622 0x4fc25c41ab8356 0xf4354413f896a) (w 0x1ef434a86c48d9f 0x97e002825e8d8b 0x44a35dc6bb0f1d 0x216a089c0130526))) (q (q (w 0xa4c17144d989b2 0x102c31e88e90f7b 0x21160cf889f0166 0x1ef647487bd0835) (w 0x22161df819f113e 0x211400f844f0555 0x87c17142ab877e 0x1ef444f87690746)) (q (w 0x67c44f845101ba 0x2740fe4451877e 0x5fc04380f50426 0x1f5420581d10ed2) (w 0x227c22882ab110a 0x27410942ab833e 0x3b43cb80b3010e 0x87c1f7839f089e)))) (q (q (q (w 0x1da40bf884b05c6 0x67c44f840b03a2 0x10ec42940b38556 0x22940cf889f0836) (w 0x2ce15582b50166 0x1f641cc800901fd 0x4c1448853044a 0x2438540ed856a)) (q (w 0x3fe149822d002a 0x8f43ec83e50735 0x540b581030012 0xcc0cf80ff01da) (w 0x2cc0bc80350816 0x2dc052821281db 0x25c41c41d18692 0x74416e42ab843a))) (q (q (w 0x161c112826f003e 0x5ac0e380dd072e 0xcc20580150012 0xf140cf80b3006a) (w 0xd743ca41d18d3a 0x85427280c2856b 0x30e00d82570426 0xad4061833104e9)) (q (w 0x240e38397044a 0x126431e816b0066 0x74420981f9082e 0xf141df819f0d3a) (w 0x91c11240c38786 0x30c15ac28903a3 0xcc00481c68187 0x21442d280b3072a))))))) (q (q (q (q (q (q (w 0xf1414983bf0826 0x2ce3f880b2872b 0x7e431e80330655 0xa4c10f83950166) (w 0x2ce0cf83bf0186 0x18f4095803301fd 0x67c14981f9082e 0x11641ae82748187)) (q (w 0x8f43ec839b0552 0x40c07e800901ba 0x4ac019841702d6 0x7e415a84170c7a) (w 0x3b40cf86c70186 0x11a415540c38166 0x8f43ec839b0ce6 0x54019816d0012))) (q (q (w 0x2640cf869d0c7a 0x2cc076841302e2 0x5e43b9423d8186 0xa543ec82e30066) (w 0x104c0b8823d0512 0x30c05980ed033e 0xcc0bc80fe847b 0x8f414980990c7a)) (q (w 0x67c05980ed0186 0x7c339820e8133 0x30e48484888167 0x215c47d40ed8b96) (w 0x83e0cb85ec81ff 0x8f62d486ad0299 0x2d412b86e1038d 0x5ac10e8215009e)))) (q (q (q (w 0x1bbc14a863d002a 0x3fc0e6819f03f2 0xd1c0b5840684eb 0x141414a81f9002a) (w 0x26413a81cd06ba 0x294370427581fe 0x218c12b82470746 0x3bc38c801e8527)) (q (w 0x19e417440ef81ba 0xa4c12382250512 0x743a18275099a 0x121213ac09901fe) (w 0x1d0c0e8429391ae 0x26413a889f1276 0x9d60cf80ff003a 0x1bac379807f04f9))) (q (q (w 0x7340cf817109c6 0x3cc41080b280ff 0x87410b816501ea 0x2cc04d805084fb) (w 0x1460b280f501e6 0x7f403282730c4d 0x1441098889013a 0x9f426684a5010e)) (q (w 0x103405c802f02fe 0x3fc03f82750816 0x892028c19f039a 0x26400e874307ca) (w 0x1fe18a863e80cb 0x3c40778873003d 0x1941cd83a301ba 0x9bc1124065833e))))) (q (q (q (q (w 0x26400e874300ca 0xbcc3124065848e 0x90c3f985e90c6e 0x26e1578532810f) (w 0x1da04ec12b019d 0x21c195407783ae 0x3764778464810f 0x3be01a833d05bd)) (q (w 0x91c078c3510471 0x4ae116825881eb 0x596188880d0ef9 0x21c401580290d15) (w 0x8e616882f31066 0x199c30b85a10c05 0x9be15f837284b3 0x1d6213ac4550ec1))) (q (q (w 0x12aa13ec3611156 0x1cbc30e42a983f2 0x195a15ac57b0557 0xcfc1a042f38e5e) (w 0x21416f433d90be 0x1fc39f40318062 0x124c1e384f480ff 0x3041374085892a)) (q (w 0xcfe1e1890e8183 0xd1e41785c90e01 0x20c0d186e30f11 0x8740a181728107) (w 0xfc41f04173842e 0xe561db882e86e7 0x1e221abc35706b1 0x1bac208846f00f6)))) (q (q (q (w 0x219c37c407b839a 0x236430243598c26 0xe7e1db83468733 0xed21dbc02f0fbd) (w 0xd0642f834110c2 0x12a43e5840d0105 0x20e26f81cd0f5a 0x12aa154c1d50551)) (q (w 0x200a12ec4ad04ba 0x63c06043b58536 0x143413740c1815e 0x1be43db857e87cb) (w 0x7c410d441183ba 0x13b410e441b82d2 0x12fc27a444f817e 0x50423a44518f62))) (q (q (w 0x2942624141829e 0x18fc168862e829f 0x150c2e786f888ab 0x1974329860d0e4a) (w 0x4c415183bb0792 0x73403d84aa8263 0x4c41e484db0346 0x1f4249407b8546)) (q (w 0x994131407d80f6 0x98e12388948263 0x7161ff81c51035 0xab422c80190ce5) (w 0x996123839a8033 0xda00cc0190e09 0x7e409684ad091a 0xd741448019082e)))))) (q (q (q (q (q (w 0x6603d809f0022 0x6600c8269052d 0x1d5c25842698a72 0x1ec00c826903f2) (w 0x7e61a385f68033 0x1c4c3068645069e 0x9a632b865d0c3a 0x27c00883c1011d)) (q (w 0x167c008408f80f6 0x7e430e4289813e 0x195c3068645069e 0x9a20fcc7750e26) (w 0x1ec008833f0512 0xd7404f80190ffe 0x9a426e86fe84d3 0xc2411240198032))) (q (q (w 0x44144846b048e 0x2122134c019013e 0x68c10e8215012e 0x9c426f86bd0252) (w 0x6419a832d0a42 0xcb41ae81f904d2 0x23e03d808f0032 0x3340d388b902fd)) (q (w 0x148413481d3011e 0x4200cc09f0032 0x6432d408f90ca 0x1c7c3bb8660813f) (w 0x23ac32f861d0f76 0x199c3e9862883f3 0x1ab40fc866f0ce2 0x126c2e185bb0b32)))) (q (q (q (w 0x23ac04f82dd061a 0xd7400c81150c8a 0x1ad41d283cd00c6 0x219404780190826) (w 0x23e019809480c7 0x1ba426884c708a1 0x1d0204fc3c10f62 0x6a4403805b06fa)) (q (w 0x7e61e08496822b 0x1a420eac1d50f11 0x45437f42698e5a 0x75c10b41158016) (w 0x191c0ae841084e3 0x19842fc85e30c1e 0x181c18b862c8513 0xa5e31c862b0bba))) (q (q (w 0x1e1c2ec81930bdd 0xcd60ec83168547 0xd1e38f87230c09 0x18b21bec4150e39) (w 0x181a135c11b04d6 0x177a1cdc60905a2 0x2aa1ddc5db0bce 0x209c04540ab861e)) (q (w 0x11341f3408b8c62 0xebe1d786c48823 0x312149c4810525 0x117c1ad40c585a6) (w 0x105626384c486b7 0xf82226c0a30fed 0x108c34143e1870a 0x20ca211c3e3084a))))) (q (q (q (q (w 0x12da011c6b70046 0x80a0f1c42f03c6 0x1ccc1e0824306ee 0xdde36a80070f62) (w 0x452217c6750021 0x6b441544518b3e 0x90c2758203000e 0x13743d844598f62)) (q (w 0x11ae26c835688d3 0x11be05f84ed0355 0x2242246c1e50971 0x5c42c9847709da) (w 0x10d411b4497877e 0x12a630a8356846f 0x1782268c16f0029 0x183226cc5f70326))) (q (q (w 0x1eba26dc5f7031a 0x136447584e989d2 0x65432c44d989b6 0x191226cc5f709b2) (w 0xfec28a44db8622 0x10cc32a43fb8caa 0x143634d82648867 0xe9435982e9007a)) (q (w 0xf404d45338bc2 0x1784123853985d2 0x7c0b484748aff 0x13b41a883550d36) (w 0x238a2c3c3f10d66 0x1acc27486590ff2 0x133c37f44e98cb2 0x196435984e90cba)))) (q (q (q (w 0x176e18a802289d3 0x13a22f3c75b0cb9 0x1acc12986590352 0x215445444e98902) (w 0x22a403a45e9874a 0x11722f6c49909b2 0x18fa304c4750f06 0x4fc1fd461786be)) (q (w 0x10ce21983fa8c4b 0x121a1fcc3f90ca9 0x13641d2862791f2 0x18ae3598499077e) (w 0xbdc18887b9090d 0x18fc15983530c8a 0xe941f8835d0c2a 0x187424c83bf09b2))) (q (q (w 0x1972318c6b3077a 0x1892315c6310c56 0x1972312c3f903de 0x1b5c3b5862506c2) (w 0xbdc14c85a90d5a 0x13641de861d090e 0x12641d286b3077e 0x1ea214cc3510c8a)) (q (w 0x1ac18282a107b6 0x10cc182c31900ea 0x15bc1fc813f0f7e 0x121c2d486ad0b56) (w 0xe9435983bf09b2 0x7c04484990c7e 0x197218cc62b0532 0xa6400f831906c6)))))))) (q (q (q (q (q (q (q (w 0xd740fb42998c56 0x121c2d486ad0532 0xe9435983bf09b2 0x1acc28682998932) (w 0xbdc3ed861c8633 0xa7431243db8d66 0x1b5c356857b0ed6 0xa7618885a90b66)) (q (w 0x15d433d80230c5d 0xacc165887f0516 0x5c42f08477003a 0xa7424484d9032e) (w 0x1acc22f83f10622 0xc6400d82990932 0xc6430b83db06ce 0xacc3dc84888037))) (q (q (w 0x164c239831109b2 0x19741ae84d70c7e 0xfc424c83db0036 0x191200dc2990d66) (w 0x6e14c801b0b0e 0x14ca011c2990b0d 0x12242428197048e 0x110c32e841d0e9e)) (q (w 0x187200dc6b30036 0xbec17b85e10d9e 0xc6401186450036 0x1874367869a8037) (w 0xbec17b83db0bc2 0xc443d240238d66 0x16ac2c181fb0f1e 0x8c38485a90d5a)))) (q (q (q (w 0x242a011c01b0c1a 0xe8400f428b8036 0xb2412183550d36 0x1c2417e857e8533) (w 0x6c3068903074a 0x18741a88298853b 0x1b5c48183a5053a 0x1acc1f8828b0b9e)) (q (w 0x6c01186450c1a 0xa2e1a986448037 0x6e011801b0cba 0x1acc00d86df0cb1) (w 0xb241ea84748037 0x2132011c6150896 0xecc46a863f05a2 0xa6630e82f10036))) (q (q (w 0x2ec1fd84d90609 0xc0420e80930542 0x12d425c813f1026 0x1acc24c86ad0ada) (w 0x24e168831507f2 0x6e40c586c109b1 0x16ec2d48835090e 0xb24254865d0126)) (q (w 0x12641a6863f0532 0x2fc35984ed07e2 0x544261845c827f 0x17a40d58593054e) (w 0x4fc0a8c3a51152 0x1acc276801b07e2 0xb1c34e413f817e 0x101c052801f117a))))) (q (q (q (q (w 0x2fc0b881ab125a 0xa661f886b309da 0x5400f80a300a5 0x2c23a816f02d2) (w 0xb1c16482c507aa 0x2044449405389da 0x1efc20e805306fe 0x126432e829909b2)) (q (w 0x54409f862f0902 0x1acc00d84ed017e 0x6ac011405387e2 0x14c1ab816903e2) (w 0x13b4240801b07e2 0x1d2a011c0bf0d66 0xb2430e83b311f2 0x178432e801b0d66))) (q (q (w 0x6c32940538046 0x546164847c827f 0x11d40d5c41d0f7d 0x197435984ed07e2) (w 0x19c04485148533 0xb1c1628015003e 0x6ac2394067823a 0x3ac07480d300ce)) (q (w 0xa640aa816f02d2 0xfc4125800307aa 0x1acc276848107f2 0x142c2fb80230bc2) (w 0x4fc2d486ad0dda 0x136424385b10cba 0x19e00d88a90932 0x226276817102a1)))) (q (q (q (w 0xde410d818b00a5 0x1acc27683f111be 0x12e40eb84b5083a 0x16a41a986ad0cba) (w 0xbf409f8751090a 0x5c430e80230bc2 0x1acc30e835300ce 0x213c05e823080a7)) (q (w 0x24c317889306fe 0x20440b4806f0c7e 0x12d420e88df08e6 0x8c00384810cba) (w 0x136424385a90d5a 0xb242f484990112 0x1acc00d84ed00a6 0x14c16484a907e2))) (q (q (w 0x1d82011c6b307e2 0x14e35983f10c2a 0x6e42d9836f0431 0xf2c26c85ed090e) (w 0x5a42258475074a 0xacc15281f30ec2 0x135c00d83f100a6 0xd7431f83110d66)) (q (w 0x14e01186450932 0x1952033c01d01d9 0x2262d486ad0eee 0x24e029865d027e) (w 0xbec31783eb0bc1 0x191404984850e6a 0x8b43f540938046 0x8c03340bd8476)))))) (q (q (q (q (q (w 0x1ecc00d80931152 0x4fc029865d0caa 0x1ab43bb813e80a7 0x195417b84850b52) (w 0x11e40b883d480cf 0xc441b582b308e6 0xfc41ae84d70c7e 0x15ec240801b0d66)) (q (w 0x187417b84850b66 0x14c3a880230c8a 0x19c32e4093827e 0x1d4401186450c3a) (w 0x24a011c13f00a6 0x8e35980230d7e 0x1962029c01b09d1 0x8e35980230ea6))) (q (q (w 0x3541c786a7030d 0x6c46a85f709b2 0x1e9c2d68543027e 0x8c24c835d0cba) (w 0x1be42e786b30362 0xd7432e80230c1a 0x8c00d88e280cf 0x76418b828a8127)) (q (w 0x19c31f80930cba 0xc2c011860d031e 0x14c2f0801b0496 0x24e2de82dc80cf) (w 0x19e35981b100cd 0x240c069c2db0b55 0x1964125801b0766 0x3ae011860d00ce)))) (q (q (q (w 0x19741ae83530b7d 0x1c4434851481db 0x1e9c11b81ef027a 0x64409f88d507f2) (w 0x1a1c35685b10d26 0x240c2da850f0b52 0x1964125801b0766 0x3b4011860d00ce)) (q (w 0x224c403406781d6 0xcc33e816d012a 0x2562f08877000a 0x62c26c819b0796) (w 0x18743598499090e 0x3ae011860d00ce 0x3b6164823b0255 0x19c30e83a50d66))) (q (q (w 0x5040d2813a823b 0x187435983f102ce 0x22b4104412b80ce 0x143c095860902aa) (w 0xfc43d3867f0baa 0x187409f801b0d66 0x12cc011860d00ce 0x126408e84f30b96)) (q (w 0xe9425984810046 0x120c00d86551152 0x66c04a411d81d6 0x22a408e84890316) (w 0x6c35980eb074a 0x8c30680670c3a 0x3ae01188a2812b 0x16742f0823b0dc9))))) (q (q (q (q (w 0xbb432280230c1a 0x1874359862f01d6 0x210a04ac09500ce 0xf2c04a40eb89b2) (w 0x6c359849901d6 0x4fc04480670c3a 0x2560d2808e8113 0x135408ec75d06ad)) (q (w 0xb2408e412b8592 0x18741e5812a823b 0x22432e86b300ce 0x183406987088257) (w 0x4ac32283110046 0x22432e835d0c7e 0x178405e862e81a7 0x191406982fb05da))) (q (q (w 0x187435983cb0256 0xc440fd40d380ce 0x22432e835d0c7e 0x34c07585ab0b06) (w 0x34e24c801b0046 0xd5c22588bd0989 0x19c30e82c907e2 0x1acc069864509aa)) (q (w 0xe42044c0890cba 0x150c2d681870d4e 0x35432a883d0b9e 0x1e9c0c786d50bee) (w 0x1874011860d027e 0x179c044865900ce 0x187435980890cb2 0x14c2f0402380ce)))) (q (q (q (w 0x8e04486590046 0x7d437084570745 0x10ac2144053914e 0x1ed401c837a80cf) (w 0x196c3cf85530a86 0xf0c26e865711de 0x2240c685f68113 0x203c30683c30016)) (q (w 0x197449c86ff0352 0x1fd403f408986a6 0x183420181dd037e 0x18bc008880f0cae) (w 0xd4c32e80890dfe 0x1fc1ba880680ff 0x87c462407f8dfe 0xba41aa803e8113))) (q (q (w 0x22603f8089007f 0x69c1e98247007d 0x1fc044848f0926 0x22634a8690807f) (w 0x34e12582f10525 0x9cc12381230449 0xd741a740eb84c6 0x19541e087448247)) (q (w 0x107c32a412b8cae 0x23a09dc6570ca6 0x1872047c1a90b0a 0x1c842e185990e3a) (w 0x4f60ae800b011e 0x4f42f083e50c39 0x196c2dc860d02ba 0x1d1a09ec5f711d6))))))) (q (q (q (q (q (q (w 0x57432d861d06fa 0x16e432d413f8c1a 0x195c32285f7027e 0x23ac1e1812b074a) (w 0xd3a09fc6550276 0x1f1a09fc13f06a6 0xc443a385c50af6 0x195c31f83530c8a)) (q (w 0x50440c85e08283 0x4ac30e813f069e 0x48e09186550cb6 0x131c0a7824700a5) (w 0xd3c20a876110ba 0x14e09d8123083a 0x48e43e88370941 0x4ae0298935069d))) (q (q (w 0xddc32287130279 0x4ac0d486570276 0x69c1a7835306ba 0xd3a095c053092a) (w 0x14c095848f09a6 0x158413386f080a7 0x12e02587a28257 0x1ec209dc6fb0501)) (q (w 0x68c24a413d89d6 0x506154825c827f 0x20e0e684df0106 0x1ed443a83b909b1) (w 0x28c2a1858306ca 0x196c2e785cd0072 0x197411d878f05d2 0x44041862f0c8a)))) (q (q (q (w 0x20e40f813f0782 0x71423283b50601 0x23bc22a83150756 0x1b3431f86530bee) (w 0x15bc2cc865b064e 0x12d42e685d10b06 0x183431786570fea 0x20c125865d0022)) (q (w 0x167c1bb413f86ce 0x1ec4008413f827e 0x53e041813f09ea 0x17843c882ef10cd) (w 0x1bfc306862f0c8a 0x13d40a785a30f62 0x20e041865d027e 0x1ce16f807305c1))) (q (q (w 0x180a09fc2b706d5 0x6fc03a414f832a 0x86c43088bc82a3 0x5a427680bf089e) (w 0x576272834482ab 0x1e3a0b3c3bf0b25 0x1134174416f8d46 0xd5a0c3c2470746)) (q (w 0x1cfa0c6c4ed0836 0x6ae18682950e92 0x1d820e2c3391029 0x166c22c41ef9132) (w 0x6bc0fc41f38782 0xf141218538835f 0x7e600e85f683eb 0x5ce10e812902e5))))) (q (q (q (q (w 0x14fc45442098956 0x6540fc4219874a 0xc3c176856883f3 0x72c12e421f85a2) (w 0x72c3f7422d89c6 0x2e40b94231839a 0x1334116825d0956 0x8220b9c1cd0342)) (q (w 0xd6c1a54209839a 0xee449486330c8a 0x1a1c0c2836501a2 0xba42d48039007a) (w 0x120410c823b090e 0xfac0b981f9030b 0xfac00e822d003a 0x24041094173839a))) (q (q (w 0x102c290830902c6 0x68419887ed0462 0x86638881cd0932 0xcc410c83370461) (w 0x1c4424c801d0902 0x27434683308433 0x73424c817f107e 0x8ec101422d8e22)) (q (w 0x13c02386a900de 0x5cc3888219045a 0x13e00e81a10902 0x1974174803902dd) (w 0x1be0fc823b06ba 0x22a40b7c20b090d 0x12e210cc01d02e7 0x120432e84ef04e2)))) (q (q (q (w 0x85c2388212845b 0x1de1168077046f 0x58c45983a307a1 0x85c1098237097e) (w 0x120403b876103e2 0x121c2d486ad0342 0xe9402781f9003a 0xef40b940778476)) (q (w 0x5fc02382e8845b 0x7e400e822c808f 0x11c0938214845b 0xd9425c823f03ae) (w 0x1ab4116865d09de 0x68424084870b52 0xe94037804f03f2 0xe340a9422d816a))) (q (q (w 0x11c17481210072 0x1a1c39c81630342 0x135c25f84870b52 0x1d840b181f1042a) (w 0xe9400e81a10902 0x5411680b9002a 0x11e0fc80770172 0x58c00a802f0f11)) (q (w 0x7c400e81a10426 0x13410140778ec2 0x85426b823b05d2 0x1dc05c801502c6) (w 0x1360d0876103e2 0x84c01784d109dd 0x2d40528055042e 0x8fc0d0836505ce)))))) (q (q (q (q (q (w 0x11c026804f0902 0x11dc0c2407780de 0x7e400e8127113e 0x6840bf806f07d6) (w 0xac4024817f019e 0xf41b287a1054a 0x11c026801d0342 0x11e03b82e900de)) (q (w 0x13605a803d00a9 0x11c009801d019d 0x8ac3c5825a80ab 0x5fc02382e90092) (w 0x11e11d81a100aa 0x16ac2c1849f0cb5 0x168c4548049890e 0x168c024405587ba))) (q (q (w 0x1b0c35540498372 0x231c31f862f0cb6 0x11c0dc80550092 0x7e400e804f00de) (w 0xd4c10c404787d6 0xe8a024c1f9008e 0x16a420e8687071a 0x14fc1d284870f7e)) (q (w 0x7432e82e90072 0x126024824303f2 0x502023c04706a6 0x13e1ae81cd099a) (w 0x19dc32c820b0915 0x1a1c3c7825880ab 0x6440a8406f8d5a 0x2d6178861c80ef)))) (q (q (q (w 0x170436b89310911 0x196a00dc01b0936 0x582067c65700f6 0x1a1c34841198232) (w 0x54e24c80ce824f 0x5860be817b0205 0x58e21386e70f8d 0x126a0bdc9270b2d)) (q (w 0x4cc38d41858046 0x109c2cc869308c6 0x4e40bd891c8267 0x4cc2e8882d026a) (w 0x2442099c381084e 0x45c10080e5049a 0x14ac231846106d2 0x166438d8485093a))) (q (q (w 0x16b436b85830b12 0x17342e88279053e 0x111c35883df0b9e 0xe0421384b70dfa) (w 0x14aa09ac3a70266 0x16240af849d022e 0x7942e680e50b06 0x12d43df874d0efe)) (q (w 0x15942b380170a7a 0x4d41d38133084e 0x9e41b482c081cb 0x121424d879308c2) (w 0x1b5c2c185890b32 0xe9c2e785cd0ba2 0x39621380e50aaa 0x16241c5829f0f25))))) (q (q (q (q (w 0x12d42e785cd0b5a 0x20a208bc381084e 0x17442d686d70b32 0x3942aa83a70b9e) (w 0xe9c08b8381084e 0x45e0e681ec81cb 0x129c099c1a51191 0x1a3a09ac0330ed2)) (q (w 0x1143d140898112 0x9e16f82dd004e 0x183a022c0a30f45 0x191c2f185f911da) (w 0x42409840a38cca 0x42602e805f0216 0x1aa41de844504a1 0x64c34841318fb6))) (q (q (w 0x88c122845a8273 0x5ee2d282dc82bf 0x140d283b70129 0x73402884b0800b) (w 0x10b436388d680a3 0x4bc0bc82e0812b 0x23f411082ad003e 0x1f5436383e907da)) (q (w 0x4be0e684b10ed2 0x122a0bcc1a10e79 0x173c36b86590f3a 0x240e3865d0f1e) (w 0x44407081790f1a 0x12c43b4812f0242 0x2543ea815d085a 0x62c02a4095839a)))) (q (q (q (w 0x1563c6803502fe 0x44635786890249 0x84408080a101c1 0x88404e819f0222) (w 0xf3c004805505c6 0x232c1184055806a 0x1294205840d00aa 0x5743ea81cd012a)) (q (w 0x156363842d068a 0x2561a3871f0be1 0xa1c474814b0ec1 0xd742db82dd0026) (w 0x114229401386a6 0x16da009c0130b4a 0xa1c1f340458b4a 0xd740bd80450143))) (q (q (w 0x9d447583f106a6 0x6b41e9404591d6 0x1b22070c493091e 0x51c06f4101899e) (w 0x7cc27a87b081bf 0x183c04485ee8223 0x248a044c6110c26 0xf341d2865d0682)) (w 0xd4c23484dd127a 0x1218cb6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,342313158729547794),(2,67708000318677047840153753),(6,224855228514332),(8,136904634491092),(9,1148556459552628949),(11,213860246470686),(12,139104932937947),(13,579425761673960989393551065144),(14,110513871986841),(17,15704498285),(19,84632924899731577332039705),(24,117110673219737),(27,8744711555226010878104),(31,1121528263711826120),(34,1148556459552448621),(35,110513871855737),(36,1144024819223961721),(37,108314311729301),(38,869295893823824020),(39,77078356133926475384127681),(40,1139537714083274921),(41,136905305702511),(42,9335110973667598205121),(45,9482747973353522536584),(49,1121528264315855017),(50,71637525822319051503116441),(51,1765473183786131486),(52,3542126168214151061528),(54,1080969472074784872),(55,1860126299517354152),(56,13909408017268712341533),(57,129206912000148),(58,4612231011163078885432),(59,563016480854868033),(60,1008922878186299481),(61,16980582641),(62,9445872513349314060440),(63,1121528263711719577),(64,16980213949),(65,76776087826070365047169192),(66,76776087826061568215875768),(67,1117019715409215577),(68,594281949503797045156421025848),(69,5111761502069724833965057411711060),(70,170428060672031),(71,9187487472134762209416),(73,14765695128),(74,7464421968194166824600753199186017),(76,1067480119575584937),(77,127558852591774),(78,15906177189),(79,9408961005855985705152),(80,1071986469458649293),(81,623991301299465628246216794214),(83,9445854494003337691304),(84,12986944727638819987481),(85,106389051204313617334280223),(88,58034638010523050006380648),(89,1058473471284461726),(90,109959283679317),(93,8892402623947866644649),(94,1044952225028579481),(96,279803768724151304958333386777),(97,206718387560536),(98,633902076091179172051142008917),(100,96718677764131257546375213),(103,16711123056),(105,1693485409407508553),(107,1612349146718330915),(108,463913645190135826),(109,3763342978612457652242),(110,111228259710937055728828496),(111,11476992167),(112,9445854494003337691329),(114,38388007003780588252258407),(117,9187537021628080357544),(118,1085495068646351049),(119,15101239453),(120,127558852812998),(122,15571149025),(124,116561655562329),(127,1892504),(128,1148554810352263358),(132,481935192941223963),(135,72846562344937564031951017),(136,76776087826070366322426057),(137,129206375235781),(138,1121513418626760857),(139,139103322210497),(140,33852800929542432855728158),(141,954873082366664793),(142,77380661380308927698772137),(144,136904298799228),(145,4612194984565083217961),(147,1860043275114053673),(149,7890714028110528260640799648743450),(152,16175128777),(153,846771849044107412),(154,9482765986102764707993),(156,1396172513494769689),(157,1724947384008138837),(158,1121523315909402817),(159,12987016787981905887311),(160,633901773527696446896975020220),(162,8634085142771884965977),(166,210023768522986),(167,1144006672785547321),(168,4612231011163078926392),(169,16980582512),(170,596755109167304350809791520921),(172,11806425149669892284448),(173,111225344864161332294328365),(175,9372026983113165684935),(176,8560140527299170836616),(177,38387564200849228763308057),(178,4612172460519565443146),(179,77380144857966264375058601),(182,8892375579808234807432),(183,139646097752120),(185,1144040760464580664),(186,594281343638898662748470952072),(188,959372836119806105),(194,208922913775708),(195,15772475558),(196,170432825442326),(198,9408924968810079256736),(206,8265042157314450858041),(213,42540184473064157056209813021739434044),(215,9445854489053589151897),(216,16712081577),(225,1697926886896574555),(226,8892344070555909496992),(227,869289847181066376),(229,106114147655833),(231,139103993340097),(232,15503802564),(234,9334881258197744853140),(239,954868684320047161),(241,1720444884227727407),(244,16980517089),(245,96718234970215894479085593),(247,1148554809949610153),(250,127007083274393),(251,3129598),(253,208920095203420),(257,8855482113652927545480),(260,77380587588807590004719776),(261,3088638),(262,9298276032313925369980),(263,1143997876692525113),(271,4464548965035050205204),(282,139104932765865),(284,841837009003611811611706408985),(286,207274989453546),(288,229255355711523),(292,132506722296015),(295,15571148998),(297,136905372278937),(298,1144051210724892884),(299,17047347391),(303,8892344063958369771673),(305,15571148968),(306,15973810407),(308,1724935286292938793),(309,1008922878186553433),(311,106389641527147772022104089),(318,140754603008190),(321,123159933780061),(324,594280740356616501648637812838),(329,1693485414709403736),(331,5111721883152100250457101979598904),(337,105564391800889),(341,12987408609945915719765),(343,15571149007),(346,15828207197297186668629),(348,42540184515162581979670905412962877610),(349,111225344864161332294426697),(353,14020660508688674160664),(358,563009333626634322),(359,1711473419906457685),(370,96718234826099057001693231),(377,12987588745134581915721),(393,1558298803491717149),(395,37782510941170765742407705),(397,864783494344605735),(399,8781505959233354866731),(400,1747605571018563681),(401,208915598680093),(405,1622168),(410,4612122917623384440857),(414,140754468823265),(415,136904701190297),(416,1153060609539793121),(417,140204713058517),(421,76775645036653101095714920),(428,594269251982301485364945813529),(441,13356510122957723156522),(443,1121528264114380952),(451,1819512530419867682),(457,2629759),(458,111225344864155832655814697),(460,7379562404181669642273),(461,981901279884894272),(462,132506654728361),(463,38387564232374424879767593),(470,1080990367828877417),(471,572023680311025705),(473,126457259958377),(477,871582331471126739795877470232),(496,13355938164705535016995),(501,14295834777),(503,130857655902378),(512,1693419986855043137),(515,77379554359467530467483801),(517,139104127639708),(519,140204444623017),(520,1148547663124029642),(521,138554573168874),(524,136902688047273),(528,210569362645084),(529,7342512083615728255527258180272146),(535,136904634491033),(540,38085258972482823352860702),(543,132507192090782),(544,4612231013361833705528),(548,140203907621057),(551,72846082535912671599263897),(552,1121523315103826073),(553,140203773485214),(557,76775645045663053291045066),(565,140203236532417),(566,170428664840230),(567,8892344059559786389657),(573,633898146676441619514552549552),(575,28723396690),(582,210015244263455),(584,140754200354985),(587,596759038729724008855957414057),(592,1711436585126035521),(606,1720444883825188926),(621,123153691680859),(624,140754603040999),(632,8265096218101628436561),(635,26105626642),(636,4612231013362907709496),(637,26374062098),(638,216059135492124),(639,26642497554),(640,27179368466),(641,220457182003228),(642,140204712886465),(643,508965588677836841),(644,544997683829112905),(645,3481897),(647,3547457),(648,23690469438),(649,213310356422684),(650,2878034374362090684444),(651,217708402933788),(652,4464621031426389327928),(653,4132561623149539852316),(654,28253634642),(655,132507057873052),(657,152287595315230),(658,8892199942722308874400),(660,3219733),(661,13355938164705535516714),(663,3449113),(664,2892097),(666,3449129),(667,208915598639169),(669,17181909161),(673,3449143),(676,3383611),(677,3416379),(678,38387859393793702656196664),(679,14295433364),(682,210015244656747),(684,3252549),(686,1878219304584495122),(687,14295867540),(688,3187019),(689,76776087826061567611830441),(692,36573400640615597048528916),(693,3449173),(694,3383643),(695,3416411),(696,563006582632611881),(701,3514721),(702,1724931989771583520),(704,27985199186),(705,3416445),(708,3416427),(709,3481963),(710,7084234340173815185496),(711,140204713017569),(712,1441214007528095785),(713,77380144857966264442167465),(716,3481969),(718,1693419986049572889),(719,136904701452441),(720,170431215050793),(722,9298240007917838966981),(723,17047224383),(727,14295793821),(735,123159933067357),(740,3137905),(741,123155503849561),(749,126035128885296710801858584),(779,1302618),(787,69827109388344),(798,7527140877967991996564),(801,9150593986731625611357),(804,1724945184246636609),(806,1117015867118518361),(807,66527366201385),(817,11438098344859400675369),(822,6490995065678759820905995803025514),(826,136903896244377),(827,136355549855849),(829,14295793817),(830,117108794171545),(832,215509513912350),(834,25636626542),(835,3383607),(837,342297763217899538),(840,1396172513494892585),(841,3481959),(843,33249408111065066405036070),(844,1085496718316355754),(845,132507192058014),(846,13691789501),(847,140754468831425),(848,140204713017537),(850,572017629976789030),(853,1711436584387829820),(854,3383679),(856,4686017992406457630776),(858,16712007849),(859,3416405),(860,16980582593),(861,69827109257272),(867,139104395894977),(869,14765695181),(872,25301082174),(873,1396255535346941990),(874,16711753897),(875,3449209),(876,136905372541121),(877,1153060609002537121),(878,17181909185),(879,16712081639),(881,140754200109225),(886,210015244574799),(889,9445818439364976648352),(890,9445818439365110866080),(891,89464679944441726964629529),(892,25636626497),(895,17181909145),(896,210015244632129),(897,36573843380489414056230980),(899,572023680109576254),(900,206716306915393),(902,83569393803297),(903,131957099847791),(905,131954818482281),(906,2089050),(907,32342123319906909152313362),(908,58337681405927365620785305),(911,111225344864161882050404425),(912,14020507397294648033377),(914,170437188583527),(915,12986944727638618939417),(916,732894659248564768110910160904),(917,116556621914203),(919,12987016787981905862729),(920,13208364209916567371817),(923,12987052825575353450569),(925,194076688228444),(928,959367886438342792),(929,130306356609221),(936,109959283810407),(937,16712081601),(938,140204444229816),(941,140204444623049),(943,140204444623079),(944,2089134),(945,140204444623080),(946,1080990367829262441),(947,139103322218668),(948,139103053717676),(950,172631848878106),(951,37783101322573159686701104),(952,140754603040961),(956,136902687924377),(957,869295893689606280),(958,1711436585126076507),(960,1441220606745387033),(962,9445818464106941374640),(966,1117015866313211993),(967,3129471),(969,13355951675504417628234),(971,131405465313438),(972,1085498367852232860),(973,12544920927262277804052),(974,92369178271801),(975,1441220604597829680),(981,8523628626),(984,140754200355017),(986,170432825589782),(992,109962438058089),(993,140204444573889),(994,5111781310923889784451945735094360),(996,208920095203436),(998,1720507014487474303),(999,130306893586637),(1000,1071985367463542883),(1003,27918327870),(1006,9298280532616427020424),(1008,12765561280206211293203),(1009,8597029507998067925140),(1010,8519557934584655551831410255560792),(1011,1693419986854805529),(1012,38388006895682649437175833),(1021,136905372541112),(1022,170982447480897),(1024,96718751605168340300275737),(1026,229255355883602),(1027,14765695129),(1028,15100919966),(1029,132507192058081),(1034,8892344074404200194208),(1035,8892344059559652171936),(1038,140754199847065),(1039,16711950529),(1041,11806208975238511067165),(1042,12544200351321898524692),(1048,136905372786913),(1049,12544348970109601751060),(1053,129758144356554),(1054,1720444883825385534),(1056,309519166034519324155938824265),(1057,1693479915003781176),(1059,8892344065607301841065),(1068,1153061708312879279),(1069,1153061707843117231),(1071,140754468823260),(1074,16711999657),(1076,11806407135271785529389),(1077,1693419987928784969),(1078,208915598770241),(1079,111225787599531549473120301),(1080,102763306749625409194270793),(1084,170428664840214),(1085,140204444549313),(1088,1711436584387829825),(1089,170432825589798),(1091,1148547113099509926),(1094,12885925949),(1097,123709890928812),(1099,37783101322573159686963280),(1100,1121525515335098537),(1101,1139541563380416668),(1104,136905372737737),(1108,126455112474729),(1111,12885893177),(1112,11275280441),(1114,123709353722004),(1115,1878069771338784859),(1117,11438062316067214393456),(1119,15973802150),(1120,1711491016589025365),(1121,900803496478711893),(1126,123159530381401),(1127,72846303896839356083912840),(1128,93695551400727804761063442),(1129,123159530414173),(1130,15705358435),(1131,136355549610089),(1133,1441244248124825665),(1134,1572927),(1135,72846562344933714600403120),(1136,129758144225455),(1138,17114800321),(1139,139654083764327),(1141,138554573144173),(1143,105564391481393),(1144,1148544911861473449),(1146,8634031099576356520025),(1147,123153423212629),(1148,3088511),(1151,15436603559),(1156,10201538617),(1157,25637159039),(1158,25301614719),(1161,633893008114343299756062015646),(1162,129758144315557),(1163,25637666926),(1164,116561118134335),(1168,126456722931775),(1170,1720507014755909759),(1175,1711491017931202620),(1177,105564391546937),(1178,140204713124072),(1179,83569393999957),(1180,16712007833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1832092c07b00fd 0x208c345412f903e 0xb4428e88ef0196 0x56c15d862f03fe) (w 0x1c4c2f0803b0caa 0x150c2cc850f10f2 0x1a942e785d10baa 0x19740ee81250d0a)) (q (w 0x6431f807b00a6 0x62c1a984dd0682 0x187426e8493034e 0x49409780cf00fa) (w 0xee32d84dd0242 0x11fa03ec53103d5 0x124427f86530706 0x89c01484c70a2e))) (q (q (w 0xb5416b86f90cba 0x6ec0de856b0d5a 0x3042bb85730af6 0x196c18782d104de) (w 0x18740c781d9062e 0x33a090c2d304d6 0x4840c781d9062e 0x4341c283728243)) (q (w 0x145c26384ff0956 0x89c01485fb0cba 0xb5416b83950df2 0x15ac2c485990d5a) (w 0x15cc0dc81bb037a 0x3042bb85750af2 0x76418782d104de 0x1e3a014c45f00a6)))) (q (q (q (w 0x1264041410d8afa 0xf1c49c412585a6 0x1d4c2c6412f824a 0x4bc2f082ef063a) (w 0x49632286d5024a 0x4be30e872f0a35 0xbca0a5c90b0cb9 0x7dc2e9857b04aa)) (q (w 0x494322831d0c3a 0x4ba0adc2d30022 0x9ec1ec806b023e 0x61424f83010606) (w 0x160c2b7857b0936 0xc740fb85cd0ba6 0x56c31f864505a2 0x210430e406b824a))) (q (q (w 0x2c60588656824b 0x17da092c1250cad 0x1bfa097c61d072a 0x17120adc06b0982) (w 0x1bfc26982cf056a 0x576322806b063a 0x1ac0ae81010cad 0x134c0d7410182b6)) (q (w 0x4041e08763013e 0x133c101409f80d6 0x4061e087b10486 0x170c32b85990129) (w 0xc740118713030a 0x1c340ac409580a6 0x4bc09f80ab0872 0x171c2cc857b0a1e))))) (q (q (q (q (w 0x183416785c30b8a 0xa8c169811b063a 0x12cc322865707b2 0x1d7c1c4835d0c7e) (w 0x1ac04f80070202 0x404322875f012a 0x1e035809f000e 0x1c269885b0ec1)) (q (w 0x17ba003c86500d6 0xb3204ac5d7066a 0x191418e88d50046 0x1c1ae863f05a2) (w 0xc5c306409f80d6 0xa8c26281d70bc2 0x1bfc04f87c3087a 0x133c1ae863f0c8a))) (q (q (w 0x183204fc06b081e 0xffc1f041018e1a 0x341338425020e 0x155c2ad8561002e) (w 0x17c000c2290002 0xc04181831300c2 0x15ac2c5856d05aa 0x23042e085c30b76)) (q (w 0x1cbc1b5813f057a 0x18fc168831d0e76 0x2394322806b06ba 0x15c42fb400d80d6) (w 0x41e3bc860d0ca6 0x1dbc08380670c3d 0x5c28181570382 0xb4293852d0a52)))) (q (q (q (w 0xb4418e800105b2 0x17042b588e5000e 0xb4c39085c30b16 0x1ac1ae863f0c8a) (w 0x225a000c939074a 0x148a003c29b0542 0x225c233802d026e 0x1c13b82bd05b2)) (q (w 0xe940038001063a 0x3417782eb1272 0x16642e0856b02ca 0x17c03083130b86) (w 0x1c842dd856d0606 0xb44322831d05a6 0x6035835d0c7e 0x176436a81230bad))) (q (q (w 0xc7416980010236 0x34472864505de 0x8a416c400180d6 0x145c2968559005a) (w 0xc0c18980610a06 0x17042dd856b0ada 0xffc1fe81fb05a2 0xbac17788e50002)) (q (w 0xd7431f831d001a 0x195a000c64500d6 0x20a000c001013e 0xb4c00083530daa) (w 0x1e00088a10932 0x4431f83150841 0xd4c32e878f05a6 0x207c00088310002)))))) (q (q (q (q (q (w 0x840c1400d8002 0x8618a81fa802f 0x31c11c81e10191 0x66400186f70e52) (w 0x183430e87130bee 0x21bc28a402d8cae 0x239c376848d03c6 0x219435a8653074a)) (q (w 0x1e6c438802b005a 0x183432b80f90bc2 0x1664356850f0c3a 0x16ec2e3856b0a6a) (w 0xb4401085c10b86 0x126416983530cba 0x1c006800100fe 0x8c38980b08043))) (q (q (w 0x4443280eb0e1e 0xd4c32e80210c7e 0x3400382d30002 0x18bc000c001103e) (w 0x3647384b6800f 0x15dc2e085cf0fc9 0xae18885088043 0x1bcc2c980970d35)) (q (w 0x1902016c171042a 0x113a035c66706ba 0x14403407f82e2 0x2a041c01d000b) (w 0x1d0434e881707d6 0xb7a04bc0bf038a 0x724099409f82fa 0x852058c033116a)))) (q (q (q (w 0xc7a063c171033e 0x11b43cf81b501a2 0x8c43640c9837e 0x152c0ec80c8820f) (w 0x143c2d486870b56 0x112c42c40c98b6a 0x196a091c4d70ec2 0xeac2fb412f800e)) (q (w 0x1f3a067c0cf0ca6 0x8bc1a44157852a 0x182a0acc2df05c2 0xe620adc607061e) (w 0x5761b5836d057e 0xfa0b2c023116d 0x2394306403f8daa 0x16840b2854082f7))) (q (q (w 0x18320b2c35d0c7e 0x18320bec3d310f6 0x38c0b2817d0ea6 0x160c01184a282cb) (w 0x5ec2d081bf0a82 0x5ee0208093061a 0x5940bd81150bbd 0x29a0b2c0e306a6)) (q (w 0x38c03d80a7898e 0x147a0b2c1650cb6 0x50c1f782b90b5e 0xd8426287610292) (w 0x50e1a984cf087a 0x4a0a4c1770a9d 0x5ee0a183d3126a 0x17da071c0e302ca))))) (q (q (q (q (w 0x195a0b2c7630792 0x12842e185990e3e 0x5f41d4865682fb 0xc4432d805311d6) (w 0x18fc30686450cb6 0x5f60b2835306ba 0xb7c16e804b0125 0x5f411a80a68097)) (q (w 0x134c07040a782ca 0x6da053c165014e 0x15243c9852b0212 0x12842e185bb0b16) (w 0x134c30281d9037e 0x196c18883f30a76 0x188430d8623046a 0x59402980a70be2))) (q (q (w 0x38c1ae863f06a6 0x5ec11a8012814f 0x29e05380138286 0x38603d85370cb5) (w 0x39c07480a90231 0x10dc21a850b0af6 0xc35285450a8e 0xbe41d880d50272)) (q (w 0x38430586050bde 0xc34161845f03ce 0x79c3eb85830126 0xe32e811500f6) (w 0xe00181150545 0x12c2c1830d03f5 0xd4c32e81e70fae 0x12e27384930076)))) (q (q (q (w 0x19741c988db0c19 0xfc32b803b06a6 0x1c01d403f8096 0x29c0014007807e) (w 0x14bc0134003800e 0x20043f48553061a 0x1aa013c0af0332 0x66417c8027066a)) (q (w 0x191c2fc85e30c3e 0x1c3ee80030c1e 0x18bc03d865b0016 0xe03d865b0002) (w 0x1912013c4c70925 0xfac08a403b800e 0x1c11a8562807f 0x1ec04280028097))) (q (q (w 0x1d7c001406b800e 0xcfc22840a98eb6 0xdb418784f081c3 0x1b7c1bb40e386e2) (w 0x246414b40e78b3e 0x3a632d8001000e 0x18ba084c6b504c5 0x400380ff011e)) (q (w 0x4241e1800b0cb6 0x52424940e781ce 0xafc06e410981c2 0x249206ec7130c3a) (w 0xec06e85950d5a 0x8d403d80e106ee 0x39c08484c70cba 0xcac1cb82628213))))))) (q (q (q (q (q (q (w 0x8d40708109030e 0x314317410981ce 0x18fc01d84e1018b 0x1c04306411581d6) (w 0xc3c0ae85730d5a 0x454263865d0c5e 0xec08d80eb0c7e 0x39c03d83770212)) (q (w 0x18fc187815c822b 0x1a942bd81df06be 0x1a1406880b30ba6 0x22642d3865d02ea) (w 0x4540d383c303de 0x24084803b0236 0x2ce073807b06ee 0x574057830f0bb9))) (q (q (w 0x1a142e9857b01c6 0x1244263860d0cba 0x42401d811b000e 0x6431f807b06ee) (w 0x37208ac0e70166 0x19740ee84bb0b92 0x1ec01d84c70c1a 0xec25980c481bb)) (q (w 0x17740608618818b 0x18fc01485e08183 0xa0c060861d0032 0x5040eb81b90c1a) (w 0x374062865d04fa 0x2cc00c863f022a 0xec00383770236 0x2ce08480e700f6)))) (q (q (q (w 0x187431f830f0e5d 0x17ca060c0190c5e 0x3163038619073e 0x31406ec30f0555) (w 0x15ec06080eb0c7e 0x131c32e86850ba6 0x2cc37f859f067e 0x195c073803b0212)) (q (w 0x18d2059c0e700f6 0x5741ac40c5818a 0x15ec062830f0776 0x46c00384b50ba6) (w 0x992062c03b0c7e 0x37c45f40eb883a 0x3c01781d48213 0x6a4084889b005f))) (q (q (w 0x14c07583c301fe 0x39c03d80b3083a 0x98441d845a8167 0x18bc18782d10602) (w 0x17342b7802f0816 0xfc008863f0f1e 0xec37f806b09ea 0x197400381a90166)) (q (w 0x6a40038562805f 0x207409a8806807f 0x1ac06e862e80d7 0x15ec01f807b0cae) (w 0x1de431f878f0ba6 0x2cc01d802f085e 0x131c37f402f8cba 0xbe017812f007f))))) (q (q (q (q (w 0x2c07b807302fd 0x23c24a803307d6 0xbe00381a9005e 0x195a009c0b30025) (w 0xa039c57b02ba 0xa06ec0b3034e 0x4c27a80dd0096 0xf4a009c0b3000e)) (q (w 0x124c24781a70006 0x1252009c0130166 0x8d41e9854f02ee 0xbc059801300f6) (w 0x37611d832a8027 0x28c3c782690129 0x196c151803b0c7e 0x2562d380070cba))) (q (q (w 0x4e009802f01b9 0x46c3e680730ba5 0x38a039c03b0cba 0x18d40ee80af0a22) (w 0x46c187815b0bba 0xec003865d00e6 0x77a039c0110c7e 0x28e32d80e90002)) (q (w 0x1c92057c0130c5d 0x9bc2f840e38a86 0x154c2bb815303d6 0x1c090865301c6) (w 0x28c0ec803b061e 0x4431f85e1015e 0x1834059802f0026 0x62c20c82a2815f)))) (q (q (q (w 0x178a073c0af005e 0x4fc00b804301b2 0xb5c36987b5011a 0x174c2b585430af6) (w 0x43425c81530b9e 0xc3c263865d0b4e 0xdb2021c2d10076 0xc3c07185770202)) (q (w 0x1f4393408d8076 0x17e433085e31242 0xec187808d0c1e 0x44051863f00f6) (w 0xbc05180430dc6 0x4431f80e7015e 0xec49b80b30026 0x4e009862f005e))) (q (q (w 0x1ec02980cf0e61 0x222017c8d50932 0x25418880a90a6e 0x160c349802f0cb6) (w 0xec34885410a8a 0xa8c17f80130166 0xbe36a85f711ba 0x10c4352886d0635)) (q (w 0xe4c3eb866d0b06 0x214011818b0b4e 0x6432e86d50cb6 0x10e009800706ba) (w 0x194c021802f0c7d 0xc34137402f8166 0x24c2b985d70be2 0x314144806f01aa)))))) (q (q (q (q (q (w 0x169c1a586a50112 0x14c01d80070cba 0xbc059807b0eca 0x10e15180130032) (w 0x175c2f880290bf9 0x6431f807b0be6 0xe5433440298236 0x49c34b85950c42)) (q (w 0x14c0ec802901aa 0x141c309402980f6 0xa41cd86110bde 0xa8c0218653014e) (w 0xec03d80190eca 0x6601780130166 0xbc3b280a70115 0x196c05980010026))) (q (q (w 0xa605986530032 0x175a021c0b30ca5 0x2241c980d50f02 0x124c0c585a70d4a) (w 0xa432e84f50086 0x2cc01d800700a6 0xc00c865b0026 0x6c400cc02f0166)) (q (w 0x10e02580728053 0x10c00080270cb5 0xa4059802f034e 0x492013c62f0032) (w 0x125432d8045074a 0x18fc0218027046a 0x69c014805300c6 0x2cc01d802f0032)))) (q (q (q (w 0xc40ac40198026 0x2c07b806b02fe 0x23c24a80330cea 0x1e00c81a9000e) (w 0x23ac00088410c31 0x62013c0530cb6 0x15ec0604029807e 0xa432e87010ba6)) (q (w 0x18fc01380530c1a 0x4c00380b30022 0x24e41d286570076 0x1eac32e40078032) (w 0x4168865b098e 0x2354008863f0c5e 0x6405986ff0026 0x600c800707d6))) (q (q (w 0x43fd82530005 0x605980190352 0x137c088400391ca 0x1e000813d0f62) (w 0x4600086d90cad 0x109c06a81930d49 0x178436a80110bee 0x194c32e81e707d6)) (q (w 0xc00086d9000e 0x1ae409740038c3a 0xe00180078002 0x2008c1630cad) (w 0xc3400840138ea6 0x4c00380030126 0x197440f86450082 0x40d187550002))))) (q (q (q (q (w 0x3dc34e81788023 0xcc02d855f0016 0x4436e84950bc2 0x207c0d180030496) (w 0x3fa000c001000e 0x4329800701c2 0x196a001c6590003 0xa003c6450efa)) (q (w 0x48c3064011915e 0x217c05080808027 0x1014264843d0956 0x170436b87088033) (w 0x17840cd87e6804f 0x21b42e086d70cb2 0xd4c00983f10c8a 0xa600c865b0002))) (q (q (w 0x9e32d802710d9 0xfbc08288dd0369 0x15240ff81bf0cf6 0x233432d886d0b76) (w 0x10f40148659004e 0xfc400c83530026 0x88c44340278002 0x1d82014c0270822)) (q (w 0x10f41f48029028e 0x9c4704029804e 0x22a403b40278ec2 0x17fc3fe8662805f) (w 0x210a017c02f0002 0xbc32189330192 0xd7400081ff041a 0xa4009801906a6)))) (q (q (q (w 0x9e21e80270ec2 0x1d4438480831199 0xcd403a86d70bc2 0x6fc29b81910b82) (w 0x196c32286530b7e 0x9c001835d0c7e 0xd4c00c80130052 0x6600086768027)) (q (w 0x19aa013c00107ad 0x43c640298002 0xc600087c4805f 0x21a01dc0010c99) (w 0x446b403f8002 0x10e03c82928003 0xa2022c5cb0005 0x514014404b91ea))) (q (q (w 0x14e0cf863c8053 0x25a02dc2850225 0x1b400140638342 0x1b61f580dc80d7) (w 0xb2037c3150fc1 0x1264018402d833e 0x1ce14681aa8063 0x18fa03ac26d0c7d)) (q (w 0xca431f407784e6 0x1f6196863e80f7 0x18fa040c34d0c7d 0xcbc31f40858666) (w 0x22617f8364810f 0x392045c2ff0691 0x3c01b408d87e6 0xde123815e801f)))))))) (q (q (q (q (q (q (q (w 0x144a016c3bf0059 0x1f2047c3f707ea 0xdfa03ec30d104a 0x101a04ac4e50ece) (w 0x25204bc16b025a 0x139404b8417051e 0x1d9a04ac0bf0826 0x139420384af02d6)) (q (w 0x19c06b84fe812f 0x17403084fd0a2e 0x43a02ec3a900be 0xf9a02fc3bf1016) (w 0xf2c0044067892e 0x4ca050c0fb01fa 0x1b2c00a40a383a6 0x16a4356814a802b))) (q (q (w 0x2a60178489014f 0x245a049c8070125 0xcec05440af883a 0x2a600880030126) (w 0x29e3e080a7090d 0x4405480330146 0x2a604987690006 0x1874322826f0cad)) (q (w 0x16cc2bd85e10c1a 0xc008802f0916 0xd0c000833b061a 0x22ea059c0930152) (w 0x1a1c2bd861d0e6e 0x98c42185a90b66 0xcc05180270c8a 0x4405483430166)))) (q (q (q (w 0x1da419d830d0006 0x1222008c06d0126 0x14041c34093921a 0x2a60ed82e48147) (w 0x108a059c0110c5d 0x21aa012c0250122 0x44317861d0da2 0x24630681dd0cae)) (q (w 0x1972060c19108d9 0x3c2048c0030122 0x189c1d280190486 0x18340c8865d0122) (w 0x1a2048c1e90006 0xbb43054069826e 0x192448540c58c0e 0x2b40de82068193))) (q (q (w 0x33e47b80b2815b 0x3562d486ad0df1 0x18bc36884010c89 0x19744578093018a) (w 0x24400880030b4e 0x6dc03080da8123 0x92030c0a90b22 0x5c38b83070366)) (q (w 0x6ec256830d00fa 0x21e403081b9037a 0x904343850f0182 0x1adc2a5856f0b12) (w 0x14642d585a90b6a 0x195446e81910912 0x2cc168860d0cae 0x132c2c783f10e2a))))) (q (q (q (q (w 0x132c19e809103d2 0x42c1f140258122 0x1a040478717084a 0x18427d84f70376) (w 0x2b40c08017100a 0x143c055813f11ba 0x162412086870af6 0x16cc2da85690a96)) (q (w 0xc3c0c885ab0b52 0x18bc32a840105a2 0x4430686450cae 0x18601280910e2a) (w 0x110c06882470fa1 0x160434388d50182 0xb4420085ab0b52 0x18430686450c5e))) (q (q (w 0x9404887150022 0x234406580a280c3 0x5c0c080ab027e 0x87c2c086870af6) (w 0x6442d585a90b66 0x237420082d1061e 0x183432286570c5e 0x4c1ec87150022)) (q (w 0x46012809100c2 0x4406783530121 0xcec08b40118006 0x45c00840178022) (w 0x1860e78010804b 0x1b5c14980470185 0x184008814d0b9e 0x19841d785fc80c3)))) (q (q (q (w 0x25404b407d8cd2 0x7d430e408f8022 0x18bc17a82f10bc2 0x822048c061002e) (w 0xfc049c1a1017e 0x18400b801109ca 0x15542f2403f8122 0x18bc2d482f50d5a)) (q (w 0x3c34f4091890e 0x67c04780250ece 0x5c00884e5039a 0x24c3ce8090801f) (w 0x18400884e500fa 0x3c00b803f0032 0x188a007c011039e 0x197200bc63505e2))) (q (q (w 0x2424245400f801e 0xcaa012c001047a 0x71c0668103072e 0x67c028876902d6) (w 0x4401280550012 0x96007804500da 0xde03b80370449 0x9401d88f90185)) (q (w 0x3fc3294025801e 0x3c02281e70a9a 0x198201fc0250f3a 0x17f40f3864f01fe) (w 0x1c1a012c025007e 0x124000861d05ee 0x3c32280250022 0x185c04d400f83ce)))))) (q (q (q (q (q (w 0x1972012c3c50486 0x2740bc400f801e 0x1460d0877a807f 0x1d841b181f11225) (w 0x1da409481cd099a 0x4400786a10a0a 0x1543b8804e80ab 0x13e008800f099a)) (q (w 0x3e0278353001d 0x1aec32e404f8006 0x186091801080ab 0x138c0e686db0de5) (w 0x1e2027c04f0022 0x15203ec03b0092 0x1f402785f7032a 0xc00780610022))) (q (q (w 0x197402286ba809f 0x44363800e80ab 0x3a008c003009e 0x3e001801103d2) (w 0x1dc0e840118cb6 0x1862ed85aa809f 0x1212047c5db0101 0x1e1423d406180c2)) (q (w 0xefc22184d702e2 0x24e168855c8123 0x25622184d702cd 0x1a04bc8f10ec1) (w 0x3c3004007801e 0x28e00785ea813b 0x22a054c00f0b49 0x20f428d400f801e)))) (q (q (q (w 0x1ab4287886d10d2 0x4ec25a408b8b06 0x2b6188862c8157 0xa430f808d0c45) (w 0xc54316402985ee 0x82046c77d0936 0x21c02940218622 0x2160198807010a)) (q (w 0xe941d980bd00a9 0xeca02ac17302de 0x5bc1d2801901da 0x1e5c050405580aa) (w 0x27c05b835111be 0x1bd4163833902ae 0x18c0cf8847018e 0x224c00a406382e2))) (q (q (w 0x10fc23c4015819a 0x22a043c3f10046 0x16a42da8071064a 0x1ac424381510b56) (w 0xecc02485e080e3 0x23e4244848705ea 0x22e02a865d0c5e 0x183204fc23b04bd)) (q (w 0x27c2f040b38192 0x191406a862f0b3a 0x195c45483b30166 0x183431786b100e2) (w 0x22c2d386530cba 0x23202ac0550022 0x632038c5ab0b06 0x152045c19f017e))))) (q (q (q (q (w 0x41c305409f8246 0x13e42d583110b06 0x18ba059c023090e 0x11041768045000a) (w 0xecc322860d037e 0x15438a80b31152 0x8c3e440058046 0x27c2d585830026)) (q (w 0xeca022c48700aa 0x1141d288a9023a 0x4c04f800509aa 0x1842ee400580aa) (w 0x181c440862c808b 0x160028010813f 0x160c0fd8315013d 0x20c00c84870b56))) (q (q (w 0x1402a8715003a 0x61422980a88107 0x201c33d804d061a 0x1cbc030409f8066) (w 0x15438a83110c5e 0x191424385b30af6 0x27c03c861d0153 0x160c0d2804100aa)) (q (w 0x20c1d684870b56 0x136c0fd40b3800a 0x16ac2c180b3016f 0x1c5404183ad090e) (w 0x27a041c00500aa 0x160c38a80b70342 0x1404188430b56 0x1e4054409f80aa)))) (q (q (q (w 0x2dc023861d013e 0x22a442185ab0b06 0x20c02080550e2a 0x18603086348107) (w 0x24a041c0830021 0x1c0c13f851700de 0x18bc08f82d11066 0x191418883230d56)) (q (w 0x1adc01d8653011a 0xee2c180190ade 0x1c5401580050cad 0x1b430e864500aa) (w 0x6424385ab0076 0x20c00280550e2a 0x1602a83530022 0x1200bc01700c1))) (q (q (w 0x1c424440198262 0x840e1864a8077 0x612010c6d70cba 0x11c07f405591a6) (w 0xe940354061800a 0x18400c8243049e 0x160c3e44019800a 0xefc06f869880c3)) (q (w 0x10ec45f826500ee 0x10ec033406f800a 0x1de04280fe80cf 0x1c5401b805b0465) (w 0x14037801900ee 0x16e0138262806f 0x140378019006e 0x1de40380fe806f))))))) (q (q (q (q (q (q (w 0xc3403b8743009d 0x160c01b83f10936 0x1400084870b56 0x1aa01bc06f0032) (w 0x6401b806b8002 0x4241f4403780de 0x1400c80670876 0x13e4188865080cf)) (q (w 0xd43e088b50c4e 0xfc428f84090132 0x48c01b801900ce 0xc540564035800a) (w 0x20e3c7863a80df 0x23621d83bf04c9 0x16a418a86ad0105 0x2343e0848709f2))) (q (q (w 0x6401a806707e2 0xd60028123006e 0xde00c800102dd 0x91c04b4067806a) (w 0x1402d800500ce 0x29a01ac019006a 0xd40098019011a 0x64035405b800a)) (q (w 0x197201ac05b006a 0x12242d486871106 0xb406884ed005e 0x140cf8099119e) (w 0x5ba016c0190012 0x6e4403802d0f82 0x640c2849d061a 0xb7a02dc0350046)))) (q (q (q (w 0xb4017816100f6 0x1f040b880850012 0x1b5c2438489074a 0x16e00c805b0b82) (w 0xcc02682af0111 0xefc04c819f00be 0x110445a802e80bf 0xb40b681b902c2)) (q (w 0x8c00c805f0012 0xefc0cf805b006a 0x12004c171000a 0x8c27c830d00ee) (w 0x243e0802d806a 0x1e401d40098032 0x6c04088d28077 0x1400c80350012))) (q (q (w 0x14004801b0e56 0x18a2004c0350032 0x3d432282f70f1e 0x21b422085bb0d5a) (w 0xb41d2860d111a 0x240118019000a 0x8c030401b806a 0x12dc034876c805b)) (q (w 0x15241028207097a 0xbc42dd85a70c52 0x18bc436804106ce 0x223407c804b00f2) (w 0x16ac2e684890c1a 0x2400d802d0aa2 0xdc01a80230032 0x6e04c80948013))))) (q (q (q (q (w 0x16ac2c18449000d 0x1c5401a8023090e 0x14004801b0f82 0x136c27c40078032) (w 0xd4011800508d6 0x1c00080090e2a 0x11ac04840078032 0x11ac011803a8037)) (q (w 0x1c5401a8019000a 0x992003c0070012 0x1400483bf0886 0x121c01685aa800b) (w 0x1f04003c007006a 0x1a002c0050032 0x4400280190002 0x149412b8088800b))) (q (q (w 0xa4434e800f0cfa 0x201c019867b009a 0x62c036802f010a 0x672003c07d000a) (w 0x14003879d0092 0xecc1058484800f 0x1448480070092 0x260ca85f4800f)) (q (w 0x2052007c081000d 0x7f434e82c702aa 0x2fc237807f014a 0x18c47f80a08033) (w 0x5c427680ef002a 0x65c2ee40158032 0x21c20e80aa805b 0x13b416480bb06aa)))) (q (q (q (w 0x65c022402f82e2 0xb401788c30766 0x3c00c820f002a 0x1c22f80050316) (w 0x75c0398814801f 0x87410d81b90d3a 0x16401e880902d2 0x12405f800b002b)) (q (w 0x62c007879d029e 0x4400384ed000a 0x1c4578004800f 0x3e0dc849c800f) (w 0x922016c05f0109 0x24bc008402f877e 0x6e425a85cd0b06 0x7c052841d0e32))) (q (q (w 0x5c4017839d04ca 0x64016865d077e 0x6600380050316 0x242200fc1970145) (w 0x62200cc0050032 0xb60c285c10a86 0xb2017c1950139 0xe43cc88bf01a2)) (q (w 0x15c18682210d36 0x201c33d81cb009a 0x2c0c5879d0066 0x1212016c005005e) (w 0x1f04016807d11f2 0x1e740248007029e 0x52003c0050032 0xbc00384ed017e)))))) (q (q (q (q (q (w 0x1e740a780490016 0x22bc002818b0032 0x343294007800a 0x79c24285a90d5a) (w 0x1974322861d05ee 0x2424003801d075a 0x84012400d800a 0x7c036807d0186)) (q (w 0x3400380050092 0x26c05c87e2802b 0xa4434e8053048e 0xcc403867b009a) (w 0x7e119804e8033 0x16a435680af07cd 0x3c032402580ea 0x15400f802507e2))) (q (q (w 0x16ac2c1807d0042 0x62c00680190086 0x440038015000a 0x2422006c0051212) (w 0x3e00680050162 0x16a435688e70d09 0x1874329865d01a6 0x2d4007862e802b)) (q (w 0x23c31a4019803a 0x12142d58041001a 0x7400380010032 0x70c040400f801e) (w 0x3400c8485001e 0x1974003801d0002 0x3600289090022 0x98c48a80290061)))) (q (q (q (w 0xbc004803f02f2 0xc3411082910d3a 0xfac01388070cf6 0x1c32e800d000a) (w 0x2405f87408013 0x140c583eb0016 0x34002879d001a 0x18bc02380148013)) (q (w 0x9c1318009000e 0x1e74003800d0092 0x14457800d000a 0x260378030800f) (w 0x1d8407981f10425 0x14c0bc80b900a2 0x201c33d82910d3a 0xcc00380050316))) (q (q (w 0x1212005c0051212 0x1c54011800d80e2 0x4403c83b3000e 0x1c009801b0116) (w 0x4aa007c01d0016 0x15ec02e8321027e 0x18742c1856f0d26 0xff41ff86450ca6)) (q (w 0x16ac2d885b307b2 0x10c004800d0c5e 0x432b807900de 0x1c1a980070e2a) (w 0x2600e800f0016 0x5c322802b0c39 0x11ac00080070e2a 0x10400580070012))))) (q (w 0x2424008801d001e 0x22c40024001800a 0xc00288af0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h89 h90 h105 h107 h108 h111 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u29 := (R (R (R Z4083 u50 50) u93 93) u114 114)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1598,(R Z2776 u50 50),Z4046⟩,⟨(R u70 Z676 70),(R u6 Z1925 6),Z3052,(R u70 Z676 70)⟩,⟨Z1002,(R (R Z2297 u47 47) u61 61),Z3325,Z1002⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u57 Z2499 57),Z3773,(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u1 Z370 1),(R u97 (R u65 Z1673 65) 97),Z2808,Z4108⟩,⟨(R u71 Z729 71),(R u7 Z1974 7),(R (R Z3182 u61 61) u64 64),(R u71 Z729 71)⟩,⟨(R u70 Z1089 70),Z2343,Z3384,(R u70 Z1089 70)⟩,⟨(R u90 Z1413 90),(R Z2645 u123 123),Z3835,(R u90 Z1413 90)⟩⟩,⟨⟨Z527,Z1778,Z2836,Z4134⟩,⟨(R Z786 u72 72),(R Z2033 u8 8),(R u111 Z3247 111),(R Z786 u72 72)⟩,⟨(R u71 Z1142 71),Z2371,Z3574,(R u71 Z1142 71)⟩,⟨(R u29 Z1490 29),Z2681,Z3876,(R u29 Z1490 29)⟩⟩,⟨⟨(R u29 Z599 29),Z1852,(R Z2880 u64 64),Z4154⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3304,(R (R (R Z950 u67 67) u81 81) u91 91)⟩,⟨(R Z1187 u8 8),(R u111 (R u107 Z2425 107) 111),Z3661,(R Z1187 u8 8)⟩,⟨(R u27 Z1541 27),(R Z2722 u61 61),(R (R Z4025 u50 50) u114 114),(R u27 Z1541 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1612 u64 64),Z2783,Z4093⟩,⟨Z686,(R u70 Z1941 70),(R (R (R Z3075 u58 58) u59 59) u64 64),Z686⟩,⟨(R u29 Z1013 29),(R u111 Z2304 111),Z3333,(R u29 Z1013 29)⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2594,Z3803,(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩⟩,⟨⟨Z425,(R (R (R Z1716 u2 2) u33 33) u50 50),Z2812,Z4112⟩,⟨Z746,(R u71 Z1997 71),(R (R Z3205 u122 122) u125 125),Z746⟩,⟨(R u70 Z1099 70),Z2356,Z3413,(R u70 Z1099 70)⟩,⟨(R u90 Z1417 90),Z2653,Z3858,(R u90 Z1417 90)⟩⟩,⟨⟨Z555,(R u107 Z1789 107),Z2840,Z4142⟩,⟨(R u1 Z804 1),Z2054,Z3292,(R u1 Z804 1)⟩,⟨(R u71 Z1150 71),Z2379,Z3589,(R u71 Z1150 71)⟩,⟨(R u90 Z1518 90),Z2691,Z3880,(R u90 Z1518 90)⟩⟩,⟨⟨(R u6 Z635 6),(R u97 Z1883 97),Z2887,Z4158⟩,⟨Z976,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3308,Z976⟩,⟨Z1198,Z2446,Z3708,Z1198⟩,⟨(R u29 Z1549 29),(R (R Z2748 u113 113) u125 125),Z4029,(R u29 Z1549 29)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1633,Z2794,Z4097⟩,⟨(R u7 Z697 7),(R u70 Z1949 70),(R (R Z3100 u122 122) u123 123),(R u7 Z697 7)⟩,⟨Z1034,Z2332,Z3341,Z1034⟩,⟨(R u27 Z1382 27),(R Z2620 u59 59),Z3823,(R u27 Z1382 27)⟩⟩,⟨⟨Z460,Z1730,Z2817,Z4117⟩,⟨(R Z761 u8 8),(R u111 (R u71 Z2004 71) 111),(R (R Z3209 u122 122) u125 125),(R Z761 u8 8)⟩,⟨Z1110,Z2361,Z3469,Z1110⟩,⟨Z1421,Z2657,Z3862,Z1421⟩⟩,⟨⟨Z574,Z1825,Z2845,Z4146⟩,⟨Z898,(R u57 Z2070 57),Z3296,Z898⟩,⟨(R u71 Z1156 71),(R u111 (R u107 Z2413 107) 111),Z3615,(R u71 Z1156 71)⟩,⟨Z1523,(R Z2695 u114 114),Z3884,Z1523⟩⟩,⟨⟨(R u6 Z648 6),Z1892,Z2903,Z4164⟩,⟨Z987,Z2237,Z3312,Z987⟩,⟨Z1207,(R (R Z2460 u47 47) u64 64),Z3756,Z1207⟩,⟨Z1569,Z2753,Z4036,Z1569⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1637,(R Z2804 u114 114),Z4102⟩,⟨(R u111 (R u71 Z721 71) 111),Z1958,Z3158,(R u111 (R u71 Z721 71) 111)⟩,⟨(R u6 Z1069 6),Z2339,Z3376,(R u6 Z1069 6)⟩,⟨Z1392,Z2639,Z3829,Z1392⟩⟩,⟨⟨Z474,(R (R (R Z1772 u3 3) u33 33) u43 43),Z2832,Z4121⟩,⟨Z777,Z2022,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z777⟩,⟨(R u7 Z1124 7),Z2366,Z3517,(R u7 Z1124 7)⟩,⟨Z1481,Z2667,Z3868,Z1481⟩⟩,⟨⟨(R Z578 u108 108),(R Z1846 u108 108),Z2856,(R (R Z4150 u50 50) u114 114)⟩,⟨(R u27 Z916 27),(R Z2142 u58 58),Z3300,(R u27 Z916 27)⟩,⟨Z1172,(R u111 Z2418 111),Z3635,Z1172⟩,⟨(R u29 (R u27 Z1535 27) 29),Z2700,Z4019,(R u29 (R u27 Z1535 27) 29)⟩⟩,⟨⟨(R u70 Z667 70),(R u6 Z1914 6),Z2909,(R u70 Z667 70)⟩,⟨Z995,Z2241,Z3318,Z995⟩,⟨(R u90 (R u89 Z1303 89) 90),(R u111 Z2470 111),Z3761,(R u90 (R u89 Z1303 89) 90)⟩,⟨(R (R Z1583 u91 91) u93 93),Z2761,Z4042,(R (R Z1583 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1604,(R Z2778 u50 50),Z4047⟩,⟨(R u70 Z677 70),(R u70 Z1935 70),Z3072,(R u70 Z677 70)⟩,⟨Z1003,(R (R Z2299 u47 47) u61 61),Z3327,Z1003⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u57 Z2503 57),Z3786,(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u1 Z373 1),(R u97 (R u65 Z1679 65) 97),Z2809,Z4109⟩,⟨(R u111 (R u71 Z730 71) 111),(R u71 Z1988 71),(R (R Z3183 u58 58) u61 61),(R u111 (R u71 Z730 71) 111)⟩,⟨(R u70 Z1091 70),Z2345,Z3385,(R u70 Z1091 70)⟩,⟨(R u90 Z1414 90),(R (R Z2646 u113 113) u123 123),Z3837,(R u90 Z1414 90)⟩⟩,⟨⟨Z528,(R u107 Z1780 107),Z2837,Z4137⟩,⟨(R Z787 u72 72),(R Z2034 u8 8),(R u111 Z3257 111),(R Z787 u72 72)⟩,⟨(R u71 Z1144 71),Z2372,Z3575,(R u71 Z1144 71)⟩,⟨(R u29 Z1491 29),Z2682,Z3877,(R u29 Z1491 29)⟩⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z1860,(R Z2881 u64 64),Z4155⟩,⟨Z951,(R (R Z2168 u105 105) u122 122),Z3305,Z951⟩,⟨Z1191,(R u111 (R u107 Z2427 107) 111),Z3663,Z1191⟩,⟨Z1543,(R Z2724 u61 61),Z4026,Z1543⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1617,Z2787,Z4094⟩,⟨(R u7 Z688 7),(R u70 Z1944 70),(R (R Z3078 u58 58) u64 64),(R u7 Z688 7)⟩,⟨(R u29 Z1019 29),(R (R Z2327 u105 105) u125 125),Z3335,(R u29 Z1019 29)⟩,⟨Z1375,(R Z2615 u59 59),Z3806,Z1375⟩⟩,⟨⟨Z434,(R u97 Z1720 97),Z2813,Z4114⟩,⟨Z749,(R u111 (R u71 Z1999 71) 111),(R (R Z3206 u122 122) u125 125),Z749⟩,⟨(R u70 Z1102 70),Z2357,Z3415,(R u70 Z1102 70)⟩,⟨Z1418,Z2654,Z3859,Z1418⟩⟩,⟨⟨Z556,Z1799,Z2841,Z4143⟩,⟨(R u1 Z808 1),(R Z2059 u72 72),Z3293,(R u1 Z808 1)⟩,⟨(R u71 Z1152 71),Z2381,Z3591,(R u71 Z1152 71)⟩,⟨(R u90 Z1519 90),Z2692,Z3881,(R u90 Z1519 90)⟩⟩,⟨⟨(R u6 Z641 6),(R u97 Z1884 97),Z2896,Z4159⟩,⟨Z977,Z2234,Z3309,Z977⟩,⟨Z1200,(R (R Z2456 u47 47) u64 64),Z3710,Z1200⟩,⟨(R u29 Z1550 29),(R Z2750 u125 125),Z4030,(R u29 Z1550 29)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1634,(R Z2800 u114 114),Z4098⟩,⟨(R u7 Z700 7),(R u70 Z1950 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 Z700 7)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2333,Z3372,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨(R u27 Z1383 27),Z2626,Z3825,(R u27 Z1383 27)⟩⟩,⟨⟨(R u90 Z463 90),(R (R Z1745 u66 66) u114 114),Z2820,Z4118⟩,⟨Z768,Z2011,Z3211,Z768⟩,⟨(R u7 Z1116 7),Z2362,Z3500,(R u7 Z1116 7)⟩,⟨(R u29 Z1436 29),Z2664,Z3863,(R u29 Z1436 29)⟩⟩,⟨⟨(R Z575 u108 108),Z1835,Z2846,(R (R Z4147 u50 50) u114 114)⟩,⟨Z905,Z2117,Z3297,Z905⟩,⟨Z1158,(R u111 (R u107 Z2414 107) 111),Z3616,Z1158⟩,⟨(R u90 Z1525 90),(R Z2696 u114 114),Z3885,(R u90 Z1525 90)⟩⟩,⟨⟨(R u6 Z650 6),(R u97 Z1895 97),Z2906,Z4165⟩,⟨Z989,Z2238,Z3313,Z989⟩,⟨(R Z1212 u72 72),(R Z2461 u64 64),Z3758,(R Z1212 u72 72)⟩,⟨Z1570,Z2755,Z4037,Z1570⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1638,(R Z2805 u114 114),Z4105⟩,⟨(R u71 Z723 71),(R u7 Z1962 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z723 71)⟩,⟨(R u6 Z1073 6),Z2340,Z3378,(R u6 Z1073 6)⟩,⟨Z1394,(R (R Z2641 u113 113) u123 123),Z3830,Z1394⟩⟩,⟨⟨(R u27 Z477 27),(R u107 (R u97 Z1774 97) 107),Z2833,Z4122⟩,⟨Z778,Z2023,(R (R (R Z3236 u47 47) u59 59) u64 64),Z778⟩,⟨(R u7 Z1127 7),Z2367,Z3545,(R u7 Z1127 7)⟩,⟨(R u29 Z1483 29),Z2678,Z3873,(R u29 Z1483 29)⟩⟩,⟨⟨(R Z579 u108 108),(R Z1847 u108 108),Z2857,(R (R Z4151 u50 50) u114 114)⟩,⟨(R Z921 u3 3),Z2161,Z3301,(R Z921 u3 3)⟩,⟨Z1178,(R u111 (R u107 Z2419 107) 111),Z3641,Z1178⟩,⟨(R u29 Z1536 29),Z2703,Z4020,(R u29 Z1536 29)⟩⟩,⟨⟨(R u70 Z670 70),(R u6 Z1915 6),Z2910,(R u70 Z670 70)⟩,⟨Z998,Z2242,Z3319,Z998⟩,⟨(R u90 Z1307 90),(R u111 Z2471 111),Z3762,(R u90 Z1307 90)⟩,⟨(R Z1584 u93 93),Z2762,Z4043,(R Z1584 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z1609 u64 64),Z2781,Z4090⟩,⟨(R u70 Z679 70),(R u70 Z1938 70),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u70 Z679 70)⟩,⟨Z1004,(R (R Z2300 u47 47) u61 61),Z3328,Z1004⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u57 Z2506 57),Z3787,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u1 Z379 1),(R (R (R u97 Z1687 97) u105 105) u113 113),Z2810,Z4110⟩,⟨(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z1993 71) 111),Z3198,(R u111 (R u71 Z732 71) 111)⟩,⟨(R u70 Z1093 70),Z2346,Z3390,(R u70 Z1093 70)⟩,⟨(R u90 Z1415 90),Z2647,Z3840,(R u90 Z1415 90)⟩⟩,⟨⟨Z550,(R u107 (R u97 Z1783 97) 107),Z2838,(R (R Z4140 u50 50) u114 114)⟩,⟨(R Z789 u72 72),Z2045,(R (R Z3259 u123 123) u125 125),(R Z789 u72 72)⟩,⟨(R u71 Z1146 71),Z2374,Z3577,(R u71 Z1146 71)⟩,⟨Z1496,Z2683,Z3878,Z1496⟩⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u93 93),Z1866,(R Z2884 u64 64),Z4156⟩,⟨Z956,(R (R Z2169 u108 108) u122 122),Z3306,Z956⟩,⟨Z1194,(R u111 Z2432 111),Z3689,Z1194⟩,⟨Z1544,Z2729,Z4027,Z1544⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1623,Z2788,(R (R Z4095 u50 50) u114 114)⟩,⟨(R u7 Z691 7),(R u70 Z1946 70),Z3096,(R u7 Z691 7)⟩,⟨(R u29 Z1022 29),Z2329,Z3337,(R u29 Z1022 29)⟩,⟨(R u27 Z1380 27),(R Z2616 u59 59),Z3816,(R u27 Z1380 27)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u97 Z1721 97),Z2814,Z4115⟩,⟨Z755,(R u71 Z2000 71),(R (R Z3207 u122 122) u125 125),Z755⟩,⟨(R u70 Z1103 70),Z2358,Z3417,(R u70 Z1103 70)⟩,⟨Z1419,Z2655,Z3860,Z1419⟩⟩,⟨⟨Z558,Z1804,Z2843,Z4144⟩,⟨(R u90 Z882 90),(R Z2060 u72 72),Z3294,(R u90 Z882 90)⟩,⟨(R u71 Z1153 71),(R u111 (R u107 Z2409 107) 111),Z3613,(R u71 Z1153 71)⟩,⟨(R u90 Z1520 90),Z2693,Z3882,(R u90 Z1520 90)⟩⟩,⟨⟨(R u6 Z642 6),Z1886,Z2897,Z4160⟩,⟨Z978,Z2235,Z3310,Z978⟩,⟨Z1202,(R (R Z2458 u47 47) u64 64),Z3733,Z1202⟩,⟨(R u27 Z1552 27),(R (R Z2751 u113 113) u125 125),Z4031,(R u27 Z1552 27)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1635,(R Z2801 u114 114),Z4100⟩,⟨(R u71 Z717 71),(R u70 Z1951 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 Z717 71)⟩,⟨Z1057,Z2335,Z3373,Z1057⟩,⟨(R u27 Z1384 27),Z2627,Z3826,(R u27 Z1384 27)⟩⟩,⟨⟨(R u90 Z466 90),Z1746,Z2823,Z4119⟩,⟨Z771,Z2016,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z771⟩,⟨(R u7 Z1118 7),Z2363,Z3510,(R u7 Z1118 7)⟩,⟨(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2665,Z3864,(R (R u29 (R Z1450 u25 25) 29) u61 61)⟩⟩,⟨⟨(R Z576 u108 108),Z1837,Z2847,(R (R Z4148 u50 50) u114 114)⟩,⟨(R u27 Z907 27),(R Z2138 u58 58),Z3298,(R u27 Z907 27)⟩,⟨Z1163,(R u111 (R u107 Z2415 107) 111),Z3619,Z1163⟩,⟨(R u90 Z1526 90),(R Z2697 u114 114),Z3886,(R u90 Z1526 90)⟩⟩,⟨⟨(R u70 Z661 70),(R Z1902 u69 69),Z2907,Z4167⟩,⟨Z990,Z2239,Z3314,Z990⟩,⟨(R Z1213 u72 72),(R u111 Z2464 111),Z3759,(R Z1213 u72 72)⟩,⟨(R (R Z1581 u91 91) u93 93),Z2756,Z4040,(R (R Z1581 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1639,Z2806,(R (R Z4106 u50 50) u114 114)⟩,⟨(R u71 Z726 71),(R u7 Z1968 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z726 71)⟩,⟨(R u6 Z1076 6),Z2341,Z3380,(R u6 Z1076 6)⟩,⟨Z1395,(R (R Z2642 u113 113) u123 123),Z3831,Z1395⟩⟩,⟨⟨(R u107 Z507 107),(R u97 Z1775 97),Z2834,Z4132⟩,⟨Z781,Z2025,(R (R (R Z3237 u47 47) u59 59) u61 61),Z781⟩,⟨(R u7 Z1129 7),Z2368,Z3551,(R u7 Z1129 7)⟩,⟨(R u29 Z1484 29),Z2679,Z3874,(R u29 Z1484 29)⟩⟩,⟨⟨(R u29 Z590 29),(R Z1849 u108 108),Z2858,(R (R Z4152 u50 50) u114 114)⟩,⟨Z931,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3302,Z931⟩,⟨Z1181,(R u111 (R u107 Z2420 107) 111),Z3644,Z1181⟩,⟨(R u29 Z1538 29),Z2706,Z4021,(R u29 Z1538 29)⟩⟩,⟨⟨(R u70 Z673 70),(R u6 Z1921 6),Z2911,(R u70 Z673 70)⟩,⟨Z999,Z2243,Z3320,Z999⟩,⟨(R u90 Z1312 90),Z2477,Z3763,(R u90 Z1312 90)⟩,⟨(R (R Z1586 u91 91) u93 93),Z2767,Z4044,(R (R Z1586 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1610 u64 64),Z2782,Z4091⟩,⟨Z682,(R u70 Z1940 70),(R (R (R Z3074 u58 58) u59 59) u64 64),Z682⟩,⟨Z1008,(R Z2301 u61 61),Z3331,Z1008⟩,⟨(R (R u27 Z1347 27) u59 59),(R (R Z2511 u33 33) u50 50),Z3789,(R (R u27 Z1347 27) u59 59)⟩⟩,⟨⟨Z421,Z1704,Z2811,Z4111⟩,⟨Z739,(R u71 Z1994 71),Z3200,Z739⟩,⟨(R u70 Z1095 70),Z2348,Z3412,(R u70 Z1095 70)⟩,⟨(R u90 Z1416 90),Z2652,Z3854,(R u90 Z1416 90)⟩⟩,⟨⟨Z554,(R u107 (R u97 Z1786 97) 107),Z2839,Z4141⟩,⟨(R u1 Z795 1),Z2051,Z3291,(R u1 Z795 1)⟩,⟨(R u71 Z1148 71),Z2377,Z3578,(R u71 Z1148 71)⟩,⟨Z1497,Z2690,Z3879,Z1497⟩⟩,⟨⟨Z633,(R (R Z1875 u5 5) u33 33),(R Z2885 u64 64),Z4157⟩,⟨Z975,(R u111 (R u107 Z2214 107) 111),Z3307,Z975⟩,⟨Z1196,Z2435,Z3696,Z1196⟩,⟨(R u29 (R u27 Z1547 27) 29),(R (R Z2747 u113 113) u125 125),Z4028,(R u29 (R u27 Z1547 27) 29)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1625,Z2793,Z4096⟩,⟨(R u7 Z694 7),(R u70 Z1947 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 Z694 7)⟩,⟨(R Z1027 u5 5),Z2330,Z3339,(R Z1027 u5 5)⟩,⟨(R u27 Z1381 27),(R Z2618 u59 59),Z3817,(R u27 Z1381 27)⟩⟩,⟨⟨(R u90 Z459 90),(R u97 Z1724 97),Z2815,(R (R Z4116 u50 50) u114 114)⟩,⟨Z758,(R u111 (R u71 Z2002 71) 111),(R Z3208 u125 125),Z758⟩,⟨Z1105,Z2360,Z3434,Z1105⟩,⟨Z1420,Z2656,Z3861,Z1420⟩⟩,⟨⟨Z564,Z1824,Z2844,Z4145⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R Z2061 u72 72),Z3295,(R (R (R Z894 u66 66) u81 81) u114 114)⟩,⟨(R u71 Z1155 71),(R u111 Z2410 111),Z3614,(R u71 Z1155 71)⟩,⟨Z1522,(R Z2694 u114 114),Z3883,Z1522⟩⟩,⟨⟨(R u6 Z647 6),(R u97 Z1890 97),Z2898,Z4161⟩,⟨Z984,Z2236,Z3311,Z984⟩,⟨Z1204,(R (R Z2459 u47 47) u64 64),Z3735,Z1204⟩,⟨(R u27 Z1553 27),(R (R Z2752 u113 113) u125 125),Z4035,(R u27 Z1553 27)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1636,(R Z2802 u114 114),Z4101⟩,⟨(R u71 Z720 71),Z1952,(R (R Z3103 u108 108) u123 123),(R u71 Z720 71)⟩,⟨(R u6 Z1065 6),Z2337,Z3375,(R u6 Z1065 6)⟩,⟨(R u27 Z1385 27),Z2630,Z3827,(R u27 Z1385 27)⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z1752,Z2824,Z4120⟩,⟨Z775,Z2019,(R (R (R Z3233 u59 59) u61 61) u64 64),Z775⟩,⟨(R u7 Z1120 7),Z2365,Z3512,(R u7 Z1120 7)⟩,⟨(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2666,Z3866,(R (R u29 (R Z1451 u25 25) 29) u61 61)⟩⟩,⟨⟨(R Z577 u108 108),Z1841,Z2850,(R (R Z4149 u50 50) u114 114)⟩,⟨(R u27 Z913 27),(R Z2140 u58 58),Z3299,(R u27 Z913 27)⟩,⟨Z1167,(R u111 Z2416 111),Z3632,Z1167⟩,⟨Z1534,(R Z2699 u114 114),Z4015,Z1534⟩⟩,⟨⟨(R u70 Z664 70),(R u6 Z1912 6),Z2908,(R u70 Z664 70)⟩,⟨Z993,Z2240,Z3317,Z993⟩,⟨(R u90 (R u89 Z1298 89) 90),(R u111 Z2469 111),Z3760,(R u90 (R u89 Z1298 89) 90)⟩,⟨(R (R Z1582 u91 91) u93 93),Z2757,(R (R Z4041 u50 50) u114 114),(R (R Z1582 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u97 (R u65 Z1670 65) 97),Z2807,Z4107⟩,⟨(R u111 (R u71 Z727 71) 111),(R u7 Z1971 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u111 (R u71 Z727 71) 111)⟩,⟨(R u6 Z1077 6),Z2342,Z3382,(R u6 Z1077 6)⟩,⟨(R u90 Z1412 90),(R (R Z2644 u113 113) u123 123),Z3833,(R u90 Z1412 90)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R u107 Z1777 107),Z2835,(R (R Z4133 u50 50) u114 114)⟩,⟨Z784,Z2028,(R u111 Z3245 111),Z784⟩,⟨(R u7 Z1130 7),Z2369,Z3572,(R u7 Z1130 7)⟩,⟨(R u29 Z1485 29),Z2680,Z3875,(R u29 Z1485 29)⟩⟩,⟨⟨(R u29 Z596 29),(R Z1850 u108 108),Z2859,Z4153⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3303,(R (R (R Z945 u67 67) u81 81) u91 91)⟩,⟨(R Z1184 u8 8),(R u111 (R u107 Z2421 107) 111),Z3654,(R Z1184 u8 8)⟩,⟨(R u27 Z1539 27),(R Z2721 u61 61),Z4024,(R u27 Z1539 27)⟩⟩,⟨⟨(R u70 Z674 70),(R u6 Z1924 6),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R u70 Z674 70)⟩,⟨Z1001,Z2276,Z3321,Z1001⟩,⟨(R (R u90 Z1321 90) u122 122),(R Z2487 u108 108),Z3764,(R (R u90 Z1321 90) u122 122)⟩,⟨Z1587,Z2768,Z4045,Z1587⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
