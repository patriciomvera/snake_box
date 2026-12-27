import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2460678 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12482723845) (lf 286725) (lf 286725)) (lf 252227970163589128) (lf 292768064666533936) (lf 132506789404841)) (node (node (lf 1695889) (lf 14228267092) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 43985364631560) (lf 13503584176538449985582)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 1712209) (lf 1024108)) (node (lf 14966579355) (lf 68723570860085) (lf 14698586269) (lf 3277079))) (node (node (node (lf 73733) (lf 16644087928) (lf 73733) (lf 73733)) (lf 1400875) (lf 9445602264933595545760) (lf 486447590205374506)) (node (node (lf 1712273) (lf 98966247473176) (lf 1712273) (lf 1712273)) (lf 91882494649641645356941328) (lf 12175328513094859710530) (lf 8855513644349823500462)) (node (node (lf 7969822190145161576584) (lf 131954281152576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 6107603027) (lf 17249067247)) (node (lf 10805813401) (lf 139101174472891) (lf 69825364451359) (lf 3195179))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 46734143692867) (lf 7315742765)) (node (node (lf 46732801122323) (lf 105564391079976) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 7315497029) (lf 132507057856721)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 6376022039) (lf 17249018097)) (node (lf 29140078338083) (lf 35738356244535) (lf 14966988961) (lf 3211591))) (node (node (node (lf 1286289) (lf 17046683655) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 1630279) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 15436513332) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 270246767524872212) (lf 5302214727) (lf 6577340466)) (node (node (lf 2214846491) (lf 138554169589866) (lf 2214846491) (lf 2214846491)) (lf 279256166205636650) (lf 51683154083914) (lf 3227913)) (node (lf 30239724216359) (lf 106115691405471) (lf 7181459491) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422862408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 106115691421873) (lf 136905372803241)) (node (node (lf 1433759) (lf 1884305) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 128106595147913) (lf 132507192090799)) (node (node (lf 252215324504653832) (lf 119859250413626) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339772813337) (lf 12396576851988690042896) (lf 8389492796)) (node (lf 8191210140627843104918) (lf 35738221977629) (lf 2072789) (lf 3277083))) (node (node (node (lf 1122437) (lf 17046741118) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 4765294659) (lf 130857723322570)) (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 129207314784459) (lf 62129856946257)) (node (node (lf 50031738740763) (lf 116561655005256) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 680003) (lf 141304359002353)) (node (lf 1335331) (lf 139100906021037) (lf 17114587355) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 14228185172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 5704818755) (lf 7584194637)) (node (node (lf 46732801187861) (lf 15436415016) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 15906480331) (lf 141303419314353)) (node (node (lf 4093911069) (lf 128657491050586) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 5503500310) (lf 9482770506747171700928)) (node (lf 3557105701) (lf 35738356211743) (lf 1777825) (lf 3195211))) (node (node (node (lf 1417373) (lf 11274616849) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 113812943986883) (lf 1080994218401956012)) (node (node (lf 2080579607) (lf 138550545711156) (lf 2080579607) (lf 2080579607)) (lf 101167217803412) (lf 7449731143) (lf 2089191)) (node (node (lf 2080595991) (lf 139654083887216) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 50033282596890) (lf 3260685)) (node (lf 127004935774371) (lf 140200686117047) (lf 7315431461) (lf 1089543)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (lf 128105521225897) (lf 106115691323553) (lf 1925227)) (node (node (lf 1187857) (lf 16107315312) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 7969930299079227113608) (lf 140203907735759)) (node (node (lf 101715631349909) (lf 136351925076026) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023607) (lf 14027448521) (lf 140754468831420)) (node (lf 10625473221738958618640) (lf 68723570810925) (lf 16980287693) (lf 3277089))) (node (node (node (lf 1105927) (lf 1187975) (lf 1105927) (lf 1105927)) (lf 129204361715875) (lf 6644359235) (lf 130857655943338)) (node (node (lf 3025491222364862709779) (lf 128653061865496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607917) (lf 129207314768067) (lf 62129789599792)) (node (node (lf 102815008792731) (lf 131954818023496) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 1744981) (lf 141304358904001)) (node (lf 6644097059) (lf 139101174472885) (lf 140202699612367) (lf 3178813))) (node (node (node (lf 7379382255801213173892) (lf 1884295) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234469) (lf 5704884293) (lf 8389501005)) (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 29140480991253) (lf 1679557) (lf 9445818464107210014896)) (node (node (lf 12684861595) (lf 139652607492186) (lf 12684861595) (lf 12684861595)) (lf 7084382990303170461848) (lf 14564368537) (lf 3219847)) (node (lf 99517145063587) (lf 69823216705591) (lf 14564335777) (lf 3211601))) (node (node (node (lf 253969) (lf 12215001142) (lf 253969) (lf 253969)) (lf 7449468971) (lf 1035937878814244998) (lf 69826572574827)) (node (node (lf 3691241495) (lf 109963377180726) (lf 3691241495) (lf 3691241495)) (lf 34638307680295) (lf 16040730831) (lf 2039929)) (node (lf 6375596055) (lf 103366643761306) (lf 14698504347) (lf 3211535)) (node (lf 127005338427555) (lf 105015911309471) (lf 59380205125668) (lf 10200743941)))) (node (node (node (node (lf 1597587) (lf 15704563818) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 141300197728433) (lf 61030076801099)) (node (node (lf 663569) (lf 16912621692) (lf 663569) (lf 663569)) (lf 62126769446953) (lf 8560262142083443753096) (lf 140203773485263)) (node (node (lf 6789122479188201341064) (lf 116561118134336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542185) (lf 16174948557) (lf 8523726910)) (node (lf 106113677910169) (lf 95509714816837451367415836) (lf 6376087631) (lf 3211559))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 13624713411) (lf 62129722712141)) (node (node (lf 84672462880915) (lf 139648178307096) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 5167996997) (lf 132507192074449)) (node (node (lf 120409073901723) (lf 119860995244116) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184567) (lf 46734747664404) (lf 141304224751809)) (node (lf 93469629776035) (lf 139100905971869) (lf 1827025) (lf 3277119))) (node (node (node (lf 630801) (lf 16107233392) (lf 630801) (lf 630801)) (lf 12685025453) (lf 117111747322053) (lf 132507057873101)) (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 270246767524986916) (lf 5436465227) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 16913318012) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 14564270233) (lf 3326211)) (node (lf 810740302977712260) (lf 69823216672799) (lf 876643) (lf 3162479))) (node (node (node (lf 385055) (lf 12886089792) (lf 385055) (lf 385055)) (lf 11879702699) (lf 40136939708425) (lf 69826572574767)) (node (node (lf 100615985504407) (lf 128655075131446) (lf 100615985504407) (lf 100615985504407)) (lf 279253966913945622) (lf 14966972615) (lf 16711884985)) (node (lf 12819112095) (lf 35738222026797) (lf 2072795) (lf 3326223)) (node (lf 26940786663461) (lf 7084410014100092207262) (lf 15503777959) (lf 12080021509))))) (node (node (node (node (node (lf 286739) (lf 12483338298) (lf 286739) (lf 286739)) (lf 252227970163572744) (lf 292768064666533920) (lf 136904835915977)) (node (node (lf 1302663) (lf 14630469649) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 43985364615176) (lf 132507192090855)) (node (node (lf 18143619768329) (lf 105565599039546) (lf 18143619768329) (lf 18143619768329)) (lf 1515577) (lf 62127843434573) (lf 8389492796)) (node (lf 12819095703) (lf 68723570860077) (lf 16980336845) (lf 3162395))) (node (node (node (lf 172037) (lf 16912449541) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 9445602264933595480224) (lf 131407546245323)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 129206509478091) (lf 9372026984762097385646)) (node (node (lf 7969822190145161560200) (lf 136352327729216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 5704933443) (lf 17114718399)) (node (lf 12953329821) (lf 103916399665325) (lf 8523604047) (lf 3260715))) (node (node (node (lf 1122313) (lf 13422362631) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 4899512387) (lf 68726792478797)) (node (node (lf 29139004497941) (lf 109962437656616) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 14027432139) (lf 141303419347121)) (node (node (lf 1946378261) (lf 138552693194836) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 6375923735) (lf 141303956250817)) (node (lf 3557072931) (lf 35738356244527) (lf 17248805025) (lf 3227975))) (node (node (node (lf 1679505) (lf 17046757502) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 4899528771) (lf 139104396091565)) (node (node (lf 1237015) (lf 128654940913716) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 6375989323) (lf 2089209)) (node (node (lf 2214846487) (lf 139653681234026) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 423388398255423514) (lf 3178765)) (node (lf 10846892702916925472774) (lf 140200686117051) (lf 7315677253) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 14227767301) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 141300197744829) (lf 132506789159081)) (node (node (lf 1695903) (lf 15704342545) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 128107132035269) (lf 140203907735783)) (node (node (lf 252219172996694024) (lf 15436562490) (lf 252219172996694024) (lf 252219172996694024)) (lf 66524279136309) (lf 12396716465226540220432) (lf 17249050861)) (node (lf 1318945) (lf 68723839311925) (lf 1745053) (lf 3178785))) (node (node (node (lf 1220741) (lf 139271) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 5033730115) (lf 130857723322538)) (node (node (lf 5570207763) (lf 116558433779736) (lf 5570207763) (lf 5570207763)) (lf 132504104607919) (lf 120410416439491) (lf 62129856946225)) (node (node (lf 50031738707987) (lf 119860189937736) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 679955) (lf 17249067261)) (node (lf 2617548835) (lf 139100906021021) (lf 14967070879) (lf 3244337))) (node (node (node (lf 79791760605864921497911300) (lf 14630469639) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 46734412161093) (lf 7584194605)) (node (node (lf 83417800140907063963435012) (lf 128654135607336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 14027432133) (lf 132506789224625)) (node (node (lf 4093878293) (lf 131956025983066) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 6308806678) (lf 3162371)) (node (lf 3557138469) (lf 69823350956087) (lf 2105553) (lf 3293515))) (node (node (node (lf 1679517) (lf 12080021521) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 127007083520195) (lf 1135037413930401964)) (node (node (lf 3691192343) (lf 139650057355316) (lf 3691192343) (lf 3691192343)) (lf 103366241058964) (lf 7449862223) (lf 2089143)) (node (node (lf 4228112411) (lf 138555109113976) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 423388398255423514) (lf 3293453)) (node (lf 100617059377319) (lf 140200686117039) (lf 7248560196) (lf 1187845)))) (node (node (node (node (lf 1335431) (lf 1884165) (lf 1335431) (lf 1335431)) (lf 128105521160329) (lf 141300197744817) (lf 61030211084363)) (node (node (lf 139273) (lf 16643981329) (lf 139273) (lf 139273)) (lf 35737416605737) (lf 8560226109437932765320) (lf 140203907735727)) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (lf 31339772715033) (lf 132505178595529) (lf 2089087)) (node (lf 10625612834976808796176) (lf 68723570810909) (lf 16980287645) (lf 3178789))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 5570650179) (lf 1941613)) (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 981897982156300482) (lf 62129655382064)) (node (node (lf 102814874558611) (lf 136352864600136) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 46734814781461) (lf 17249067201)) (node (lf 11208532131) (lf 139101174472877) (lf 140202699612319) (lf 3277117))) (node (node (node (lf 7379454313395251101828) (lf 15704342535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992683) (lf 97926090784102505085681668) (lf 8389500973)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 33538930286629) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 1286299) (lf 15705358442) (lf 1286299) (lf 1286299)) (lf 9150449853405433594024) (lf 119311307448473) (lf 3227907)) (node (lf 99517413499043) (lf 69823216705583) (lf 17248755873) (lf 3342673))) (node (node (node (lf 385041) (lf 12482723857) (lf 385041) (lf 385041)) (lf 4228243495) (lf 1035941177416278150) (lf 62129856929871)) (node (node (lf 84022336846697872777953286) (lf 116560447045686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307680279) (lf 13893198023) (lf 17249018089)) (node (lf 6375858207) (lf 104466155389082) (lf 122060489179290) (lf 3244303)) (node (lf 8486322024707362447494) (lf 140200551866551) (lf 7248314404) (lf 10201636888)))) (node (node (node (node (lf 1597603) (lf 16107044869) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 141300197630113) (lf 61030076801067)) (node (node (lf 1187977) (lf 17046683665) (lf 1187977) (lf 1187977)) (lf 91880723694654925561987088) (lf 1663051) (lf 140203773485231)) (node (node (lf 7969714099905612644488) (lf 119859653066816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 16174948553) (lf 8523595838)) (node (lf 10805829785) (lf 106115557187765) (lf 8523604059) (lf 3227943))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 1053944579064430763) (lf 13624729795) (lf 62129722712109)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 7315497035) (lf 132507192074417)) (node (node (lf 120409073868947) (lf 15436775508) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 5704810516) (lf 17249050865)) (node (lf 1351717) (lf 9298023808194401632412) (lf 2105567) (lf 3350935))) (node (node (node (lf 630813) (lf 16644104312) (lf 630813) (lf 630813)) (lf 15906250925) (lf 918844288368394372) (lf 132507057873069)) (node (node (lf 117110136316053) (lf 109963242962996) (lf 117110136316053) (lf 117110136316053)) (lf 270246767524986900) (lf 5436465223) (lf 811091)) (node (node (lf 1286293) (lf 17047535742) (lf 1286293) (lf 1286293)) (lf 33539064487963) (lf 16711884953) (lf 3350935)) (node (lf 810742502000967812) (lf 96111964126363120197550110) (lf 811075) (lf 3285391))) (node (node (node (lf 647199) (lf 13422362641) (lf 647199) (lf 647199)) (lf 12819243183) (lf 44535120437257) (lf 69826438324303)) (node (node (lf 819738705199775878) (lf 131953610063926) (lf 819738705199775878) (lf 819738705199775878)) (lf 252231819058266134) (lf 16040714439) (lf 136904835801273)) (node (lf 14966595743) (lf 68723839311931) (lf 1794205) (lf 3227925)) (node (lf 26940786663433) (lf 9371810785588483047582) (lf 1071984270166769830) (lf 12080685108))))) (node (node (node (node (node (lf 548883) (lf 12885426181) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 292768064398032928) (lf 128108608430249)) (node (node (lf 1433735) (lf 14630920282) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 128106595147973) (lf 140203907735787)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (lf 35737953558581) (lf 62127843434569) (lf 1024060)) (node (lf 14966579351) (lf 68723570860061) (lf 16980336797) (lf 3195163))) (node (node (node (lf 303109) (lf 16912523388) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 9445602264933327044768) (lf 130307900137643)) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 120410282221763) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 5704933395) (lf 17114587327)) (node (lf 12953329817) (lf 103916399665309) (lf 8523603999) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 13422878792) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 46734412128323) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 13758980293) (lf 132507057660081)) (node (node (lf 4093878299) (lf 139652204838996) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 6308905030) (lf 17249018049)) (node (lf 29140078370853) (lf 69823350956091) (lf 1777873) (lf 3342663))) (node (node (node (lf 1286277) (lf 10200743953) (lf 1286277) (lf 1286277)) (lf 1433647) (lf 5302198343) (lf 1135039063399416012)) (node (node (lf 30238247673875) (lf 131953475846196) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524836) (lf 7449731147) (lf 2040039)) (node (node (lf 4228128799) (lf 136355548954736) (lf 4228128799) (lf 4228128799)) (lf 279255615845777434) (lf 51683154083866) (lf 3195149)) (node (lf 10846928735012479320070) (lf 106115691372719) (lf 7315677221) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 14228168788) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 106115691389105) (lf 136904835670185)) (node (node (lf 1695919) (lf 15704662122) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 128107668906181) (lf 132507192058063)) (node (node (lf 252219172996677640) (lf 128655343566906) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737953558569) (lf 114912858317001) (lf 17249050813)) (node (lf 35736342749209) (lf 68723839311917) (lf 2072781) (lf 3211553))) (node (node (node (lf 1351813) (lf 1187847) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 5570601027) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 129206509461699) (lf 62129789829200)) (node (node (lf 10404224882845128286226) (lf 15436677192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94298575369917379513745432) (lf 6107586627) (lf 141304359002305)) (node (lf 2885984291) (lf 106115557138605) (lf 17114587343) (lf 3309873))) (node (node (node (lf 110512261243017) (lf 14630838362) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 5167980613) (lf 68727060930637)) (node (node (lf 83418980732527781374738436) (lf 131952670539816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538930286643) (lf 1712333) (lf 141303419117745)) (node (node (lf 10805813403) (lf 136354072559706) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 14564368585) (lf 3187075)) (node (lf 88253503491431971867082756) (lf 69823350956079) (lf 1712289) (lf 3342667))) (node (node (node (lf 1679533) (lf 12080783412) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 127007486189767) (lf 1135039063399170220)) (node (node (lf 30238650327059) (lf 102266795671606) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163456660) (lf 14027448523) (lf 1892535)) (node (node (lf 6375596059) (lf 139654620758136) (lf 6375596059) (lf 6375596059)) (lf 104466222637226) (lf 14967070923) (lf 3326221)) (node (lf 127005338443943) (lf 140200686117023) (lf 7248560164) (lf 1089553)))) (node (node (node (node (lf 1597575) (lf 1884293) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 106115557171377) (lf 61030211084331)) (node (node (lf 270353) (lf 16644186232) (lf 270353) (lf 270353)) (lf 62125695672361) (lf 8560262138234951729288) (lf 131407411994831)) (node (node (lf 119309428007061) (lf 139650460008506) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 16174948559) (lf 69826438225983)) (node (lf 106113677910173) (lf 95507501207548606221221916) (lf 1135026967093543068) (lf 3195173))) (node (node (node (lf 188423) (lf 11274616839) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 6644392003) (lf 7584194667)) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 1053955576194228418) (lf 132507192107241)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 5704925252) (lf 141304224751857)) (node (lf 11476967587) (lf 139101174472861) (lf 1144036915530023070) (lf 3309885))) (node (node (node (lf 237585) (lf 15704580202) (lf 237585) (lf 237585)) (lf 15906218155) (lf 112713432342723) (lf 110016824881924623630434348)) (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (lf 33538930286613) (lf 1941709) (lf 9445818464107209818288)) (node (node (lf 10805813397) (lf 16108011632) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433495704) (lf 136903762026649) (lf 3260675)) (node (lf 99517413531813) (lf 69823216705567) (lf 17248690337) (lf 3318163))) (node (node (node (lf 647185) (lf 12483436602) (lf 647185) (lf 647185)) (lf 7449468967) (lf 1035941177349128326) (lf 62129856929839)) (node (node (lf 87421443301523) (lf 119858981978166) (lf 87421443301523) (lf 87421443301523)) (lf 34638307581975) (lf 14966972619) (lf 16712016089)) (node (lf 10805829787) (lf 1548349) (lf 1794261) (lf 3260687)) (node (lf 8486322024707295297670) (lf 140200551866543) (lf 16040927463) (lf 11274616837)))) (node (node (node (node (lf 873787397950718084) (lf 16107217008) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 7121298999747529801888) (lf 495455339820105802)) (node (node (lf 1319057) (lf 17046839422) (lf 1319057) (lf 1319057)) (lf 91882494582086001678942224) (lf 58829979623499) (lf 9372026984762366017742)) (node (node (lf 7969822190145161576596) (lf 15436611648) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 8855378520966094717072) (lf 69826371108926)) (node (lf 12953329823) (lf 106115557187757) (lf 6376087583) (lf 3309863))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 111063963566275) (lf 8389501035)) (node (node (lf 29138736029715) (lf 100066832859176) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 5436448837) (lf 132507191877809)) (node (node (lf 837756402579759250) (lf 128657088397396) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 14295802005) (lf 141304224686273)) (node (lf 29139809902627) (lf 9298023808193998979228) (lf 1826977) (lf 3227973))) (node (node (node (lf 630829) (lf 16912449543) (lf 630829) (lf 630829)) (lf 12684992677) (lf 954875284410613892) (lf 139104127639757)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 252230719546621972) (lf 6376005711) (lf 811059)) (node (node (lf 1548445) (lf 131957099724906) (lf 1548445) (lf 1548445)) (lf 34638576115755) (lf 136903761928345) (lf 3178761)) (node (lf 1368103) (lf 106115691405495) (lf 811043) (lf 3309935))) (node (node (node (lf 9961593105864873607174) (lf 13422960712) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 43985364631620) (lf 69826438324271)) (node (node (lf 819742003801809030) (lf 136351656640566) (lf 819742003801809030) (lf 819742003801809030)) (lf 279253966913847318) (lf 16040845519) (lf 1153058409375531192)) (node (lf 10671579287) (lf 33539064504365) (lf 14698586317) (lf 3277077)) (node (lf 252227970163589156) (lf 9371806279240076607646) (lf 136905372803303) (lf 12214255621))))) (node (node (node (node (node (lf 548899) (lf 12885991488) (lf 548899) (lf 548899)) (lf 101716705222823) (lf 292766964886405152) (lf 136905372803273)) (node (node (lf 1695879) (lf 1884177) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 119311039013063) (lf 132507192090831)) (node (node (lf 252219172996694036) (lf 116560715481146) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339772813353) (lf 62127843418185) (lf 8389492796)) (node (lf 14966841503) (lf 35738221977645) (lf 1745101) (lf 3244315))) (node (node (node (lf 565253) (lf 17046683653) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 9445602263833815416992) (lf 131407411765419)) (node (node (lf 1812111379) (lf 105563317338136) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 129206375243971) (lf 1974385)) (node (node (lf 50031738724379) (lf 139650862661696) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 745555) (lf 1153061708313116862)) (node (lf 7084274890716363292816) (lf 139100906021045) (lf 14967070927) (lf 3178801))) (node (node (node (lf 79790579942186610048679940) (lf 14227767303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 5167947843) (lf 8389533805)) (node (node (lf 46732801155093) (lf 119858042454056) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 1679563) (lf 141303419314385)) (node (node (lf 2214830101) (lf 15436824666) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 6308904982) (lf 17248952513)) (node (lf 3020234789) (lf 35738356211759) (lf 2105561) (lf 3162443))) (node (node (node (lf 1417349) (lf 10201735192) (lf 1417349) (lf 1417349)) (lf 3288719403) (lf 12027628456416746422278) (lf 1135039063399415980)) (node (node (lf 30238650343447) (lf 136351522422836) (lf 30238650343447) (lf 30238650343447)) (lf 103366442524820) (lf 6375989319) (lf 2039991)) (node (node (lf 6375612447) (lf 138554572243056) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 51683154018330) (lf 3244301)) (node (lf 100616656707747) (lf 106115691372703) (lf 6644342821) (lf 1105925)))) (node (node (node (node (lf 1597573) (lf 14630469637) (lf 1597573) (lf 1597573)) (lf 101716705222793) (lf 141300197744825) (lf 1117020816129196200)) (node (node (lf 927837191354318982) (lf 16107044881) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 8560262142083443769540) (lf 132507192058031)) (node (node (lf 88520954929301) (lf 131953878499386) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558553) (lf 14027448525) (lf 16980484285)) (node (lf 35736342732825) (lf 68723839311901) (lf 2072733) (lf 3244321))) (node (node (node (lf 1613957) (lf 1105937) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 5033746499) (lf 129758144315562)) (node (node (lf 5570224147) (lf 15436283928) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 129207314800843) (lf 62129789829168)) (node (node (lf 10404368998033204142098) (lf 128656283091016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719541) (lf 6107586579) (lf 17249067249)) (node (lf 2886000675) (lf 106115557138589) (lf 17114587295) (lf 3309881))) (node (node (node (lf 6198790635083801870468) (lf 1884167) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686315) (lf 5704851525) (lf 68727060930605)) (node (node (lf 99516071190675) (lf 136350717116456) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 15906513101) (lf 9445818464107210014928)) (node (node (lf 10537361557) (lf 138553095848026) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 16711885013) (lf 3195139)) (node (lf 95119098552483) (lf 69823350956063) (lf 2105505) (lf 3178833))) (node (node (node (lf 918828892453732484) (lf 12214255633) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 927851487757353094) (lf 1957999)) (node (node (lf 3691175955) (lf 105565330604086) (lf 3691175955) (lf 3691175955)) (lf 1499191) (lf 14027448519) (lf 139654621610166)) (node (node (lf 4228112407) (lf 139654889193596) (lf 4228112407) (lf 4228112407)) (lf 104466222637210) (lf 14967070875) (lf 3162383)) (node (lf 127005875314855) (lf 105015911309487) (lf 6577225764) (lf 1187973)))) (node (node (node (node (lf 1335443) (lf 15704342533) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 141300197728441) (lf 59930565173323)) (node (node (lf 401425) (lf 16912449553) (lf 401425) (lf 401425)) (lf 62126769446957) (lf 8560262142083443769480) (lf 131407411994799)) (node (node (lf 101715631349897) (lf 109964048269376) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136281) (lf 14027432137) (lf 8523726942)) (node (lf 10805829789) (lf 95509714830349899919622172) (lf 1826911) (lf 3227941))) (node (node (node (lf 319495) (lf 11275395112) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 13356277955) (lf 68727060930667)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 1679437) (lf 141303419363561)) (node (node (lf 102815008776339) (lf 139651399532616) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 5704925204) (lf 17249050873)) (node (lf 11476983971) (lf 139100905971885) (lf 1827033) (lf 3162431))) (node (node (node (lf 368657) (lf 16107044871) (lf 368657) (lf 368657)) (lf 11879686309) (lf 117111478853827) (lf 139104396091627)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 1319069) (lf 16644882552) (lf 1319069) (lf 1319069)) (lf 1531963) (lf 16711885001) (lf 3293443)) (node (lf 774711505958748292) (lf 69823216672815) (lf 1153043564894748832) (lf 3342701))) (node (node (node (lf 647175) (lf 12885426193) (lf 647175) (lf 647175)) (lf 7449600047) (lf 1646665) (lf 69826572574799)) (node (node (lf 100615582834835) (lf 15436529718) (lf 100615582834835) (lf 100615582834835)) (lf 279253966913945638) (lf 16040714443) (lf 16712016057)) (node (lf 10805829783) (lf 35738222026805) (lf 1794253) (lf 3293455)) (node (lf 1384489) (lf 140200551866527) (lf 131407143297191) (lf 11275378728)))) (node (node (node (node (lf 1089541) (lf 16643981317) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 9445602264933595545776) (lf 495455339820105770)) (node (node (lf 1450129) (lf 92369177608216) (lf 1450129) (lf 1450129)) (lf 91882494649641645491191824) (lf 12175256455500821782594) (lf 9372026984762366017710)) (node (node (lf 7969822186296669536392) (lf 128655746220096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 696403) (lf 69826371108926)) (node (lf 106113677893785) (lf 106115557187741) (lf 69825364451407) (lf 3326247))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 1613893) (lf 7315742797)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 7315529805) (lf 141303419347177)) (node (node (lf 981871590655615122) (lf 131955623329876) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 118761551593620) (lf 17249050817)) (node (lf 2751766563) (lf 1564735) (lf 14967054545) (lf 3342661))) (node (node (node (lf 9887797121271134814212) (lf 16912539772) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 954875284611965060) (lf 139104127639725)) (node (node (lf 7822122132367603810436) (lf 119858847760436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 270245118056103956) (lf 7449747535) (lf 679987)) (node (node (lf 1302559) (lf 136355146301546) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 1794139) (lf 3211529)) (node (lf 30239321546787) (lf 106115691405487) (lf 7181459523) (lf 3342703))) (node (node (node (lf 1302673) (lf 14227767313) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 40136872591368) (lf 13503521126143666798638)) (node (node (lf 819742003734659206) (lf 138550679928886) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819308727) (lf 8781650092566125297862) (lf 2072701)) (node (lf 12819095707) (lf 33539064504349) (lf 16980336853) (lf 3227927)) (node (lf 252224121671548936) (lf 1581121) (lf 132506789404873) (lf 12214902838))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25c6185831111b1 0x25c4477831d11a9 0x25d618182e512e7 0x25de47783271179) (w 0x4824bcc31d11dd 0x10e4314497b8676 0x25fe3b8807c92fb 0xe2c38149818ea2)) (q (w 0x26161e887189307 0x1ba4c3c39b06dd 0x17b232ec65f0cba 0x1f8c3b149898376) (w 0x244c5c05f0e96 0x263e258862e931b 0x3044c8c74b0011 0x7b414549938e9a))) (q (q (w 0x265e3a88764932b 0x266e3b8899980be 0x1ba4cec2850371 0x18ac31882610992) (w 0x26862c1806e933f 0x262e00481cb1315 0xbe24d1c74f0011 0x2ec29b49a581d6)) (q (w 0x132412a806e934f 0x26a631e89828993 0x23a4d5c6830c61 0x18d430f49ad8d1a) (w 0x8d431849af8bb2 0x26ce13382229363 0x1d443a785db0011 0x26de29086e0936b)))) (q (q (q (w 0x26e6326864f00bd 0xb724ddc44f0bdd 0xb624dec2b9060e 0x1e8a4dfc2bb0702) (w 0x1c423d1c7890fb6 0x270e39689c18762 0x1f0a4e2c5210a71 0x271e3b987c38fc2)) (q (w 0x2726012802305b9 0x1ba4e5c7e10f35 0xacc21349cd8766 0x27461f18986939f) (w 0x27124e9c5970e35 0x1c124e2c0270046 0x147c29c49d586f6 0x1a4428a86d493af))) (q (q (w 0x9c01189d693b3 0x27761d3836e93b7 0x1c5a4efc2b30849 0x13a438b49e18cee) (w 0x1f943c249e38a8a 0x1f4097877113cb 0x1c6c275871893cf 0x27ae0c383fa93d3)) (q (w 0x1ba3c1c7e30f05 0x137c38b49ed8cc6 0x27c6142808e93df 0x202a1f9c3f306dd) (w 0x19844f649f393b6 0x27d6376881293db 0x1c024fbc2b905b9 0xdd41b749f98c8e))))) (q (q (q (q (w 0x1f43ad877893f7 0x1de61cd82e48eb7 0x273a4fec2a70839 0xcf44ef49cf867a) (w 0x27be26e89ee93ff 0x2806012802313ed 0xdec501c6470e05 0x1dd43ed87b8940b)) (q (w 0x1ff23dcc07d07b6 0x80a4fac0eb13ea 0xf2c38d4a078532 0x207c37288129413) (w 0x282e1e58718903f 0x205a506c26d0809 0xc2c5004a0f8c7a 0x2846159841e9403))) (q (q (w 0x26b2509c15713d9 0x1b6c4dd49ad8d1e 0x285e1d882e6942b 0x48250cc5590bad) (w 0x268250dc349034a 0x11408649a18b0a 0x1c441d989a0943b 0x287c33189a0943f)) (q (w 0x2886268845c943f 0x1354037858f0cd5 0x27361da89cc9447 0x2896388859313d9) (w 0x1cf451285911399 0x10e4262845c944f 0x28ae3f187c69453 0x31c0e4831f05b9)))) (q (q (q (w 0x1ddc3ea87dc945b 0x17aa3eec07d0cfe 0x18dc3804a2f889e 0x28ce06382da9463) (w 0x1c0251ac38b0e09 0xdd42114a378c7a 0x1d344c84a39877e 0x264621f84928e9b)) (q (w 0x1d9251dc3bf06d9 0x31c29b49819302 0x17a51fc51f147b 0x26442f54a418ec6) (w 0x18d4517499188c2 0xaec1bb82d89487 0xddc2014a45863a 0x292606389d6948f))) (q (q (w 0xbe2525c0c305b5 0x3ac2a44a4d8572 0x266e4cd807c949f 0x1d463a884491345) (w 0x17aa3a7c7e50e9d 0xbda4d1c5d90c6a 0x3ac0854a518796 0x295631e870294a7)) (q (w 0x176431f84510bd5 0x148c292898c94af 0x296e1ba8a5494b3 0x1d3252ec3c105f1) (w 0x11342f54a5f8a52 0x108c1d0887494c3 0xbe2531c3bf07a2 0x17642f64a658582)))))) (q (q (q (q (q (w 0x29a628f853694cf 0x15ca535c7290e21 0x19c438b4a6d896a 0x29c628f86e094df) (w 0x29ce2ec863d0bd9 0x17b219cc33910e1 0x147c29a4a758c6a 0x29e6227853494ef)) (q (w 0x151a53dc2990d5d 0x17645214a7d81d6 0x29fe28f85469487 0x113c43e4a8181c6) (w 0x22042cb8a809507 0x2a160e482dc9503 0x1c12543c1c905c1 0x2ec5344a8986ea))) (q (q (w 0x27404d811b1517 0x29f43758870951b 0x1c1444c4a8f90ce 0xcbc21383750762) (w 0x29a443880c710da 0x147c04f809d14fa 0x2a042cb8a8d10ce 0x1b82540c5bb1102)) (q (w 0xddc1b14a8d8572 0x2a4e37488889523 0xdd454ac36f10e9 0x1c6c38283bf078a) (w 0x15bc540889910f2 0x22742da85b70af2 0x165c040807f1526 0x19bc314888c8b6f)))) (q (q (q (w 0x1b8438b849b0c32 0x72416c4a818ac2 0x2a6606382dc952f 0x14fa4e3c9c700f9) (w 0x36c1aa4a9b887e 0xd541744a9d86a6 0x2a6e05d8a9a953f 0x1c12550c2b905b1)) (q (w 0x18cc3804aa38702 0x2a9e06d8122954b 0x1b52554ca890845 0x1c5c380866f0c66) (w 0x16d2555c0a1013e 0x16dc040807f0aea 0x2062c485b680ff 0x22643428a371119))) (q (q (w 0x16dc55286d48b6f 0x20444c80a1013e 0x224203fc5bb00fe 0x20444c807f13f2) (w 0x20607182f880ff 0x16de00c813b14d9 0x1b522ddc3d10e35 0x2a4c44e4a6d8cde)) (q (w 0x17862f086e09527 0x1f1c1ad80090942 0xfcc3f188750e96 0x29f402f88710ec6) (w 0x13842178125015a 0x12ec1ba8145049a 0x1c142b0856510ce 0x22642ca85510e02))))) (q (q (q (q (w 0x24403087eb00c6 0x149c2a38545105a 0x1564541435b910a 0x16244408535151e) (w 0xd6e442852706b6 0x12841af86190dc1 0x14d40a184b9025a 0x5144dc43f394d2)) (q (w 0x2aac38087051122 0xfcc44085891132 0x1f943c287650f92 0x10bc056807d0ee2) (w 0x151c13b84e902de 0x159438b871b0a8a 0x1fac1ad889d0ac2 0x149c2e3882d0122))) (q (q (w 0x1dcc03e435b910a 0x22142cd8a9287e7 0x18d4533435b86b6 0x1d2e1e287188c33) (w 0x175a3b8c52114f1 0x11ec10147858e56 0xefc1af8a948f8f 0x2a042b2871b024a)) (q (w 0x1c62092c59b0a4e 0xdd409247eb8cde 0x227438087050c66 0x22644fc88910e5e) (w 0xd6c04e85d7110a 0x2232416c07f0142 0x18cc31e86d30d06 0x298a43ac0a1013e)))) (q (q (q (w 0x1092446c09f013a 0x2741df888d0672 0x49444e4339813e 0x20b62c4882c824b) (w 0x1e14386870b0249 0xd6c41685950bae 0x2740308063110a 0xdba030c07f0142)) (q (w 0x113c23e4063816e 0x49651c871880ff 0xd6e15c830b05f1 0x1202385c1c91379) (w 0xa6435945438a86 0x20b655286d28e1b 0xb62446c64b0bd9 0x1f6c3c0489d8576))) (q (q (w 0x1e0603e80f30eea 0x1f624dec57900c1 0x17fc43a47d98fc6 0x21f438086471122) (w 0x220428f8535089e 0x26f444c80610aea 0x1f8c3b748759112 0x222615d86e090fb)) (q (w 0x23b2448c5d912a5 0x27c244cc2bb0572 0xf0417b49bd807e 0x247a51cc2c113e3) (w 0x37a531c90d06f6 0x2a0617482e502b2 0x1ba541c4db0a89 0x1ba547c58d0b1e))))))) (q (q (q (q (q (q (w 0x1c6a549c5930b22 0x2aae1ec8a958b4a 0x19a2556c0eb0a95 0x23ba557c06b00d2) (w 0x261438c8ab1878a 0xb041e883629567 0x17cc2ed8452956b 0x1b43334ab78bda)) (q (w 0x18cc31546658cca 0xdb40a8899e8ccf 0x19643144ab986e6 0x1d1c28d86d69577) (w 0x2afe2938938957b 0x382560c647127d 0x1c0a561c39b073e 0x1bb449d4ac586ea))) (q (q (w 0x6942ac8120958f 0x4e40c44ac9809a 0x77410a4acb833a 0xa341ba841e959b) (w 0x2b3e32386af0e06 0xdba568c1bb05b1 0x8d41b64ad3816a 0x2b5e0ee82fa95ab)) (q (w 0xdba56cc6051275 0x106403180ff02fa 0x2b763a3893e95b7 0xdb256fc6e91275) (w 0x5dc07f4ae184a2 0x18e1d0841d00c6 0x1074561c0b31585 0x1342ac81a50246)))) (q (q (q (w 0x5dc562841c95c7 0x20343238ae301fa 0x212456380631286 0x2b1c4248adb15ba) (w 0x3ac18b810a80c7 0x3f6021804d1156 0xdb2569cad30039 0x6dc1b64adb8472)) (q (w 0x2b96372893a95c7 0x3f424b85f90439 0x10740c585d30baa 0x250c323870306ea) (w 0x18144a088f30e7e 0x1ccc56e8ac70dde 0x11ac49d45d395ca 0x2b4c22a84a7087a))) (q (q (w 0x1bc3bc81d10472 0x203405a814f01c2 0xab415388491102 0x174c20c836d06de) (w 0x17e602681188bab 0x17ea569c1b503b5 0x1f2573c54b08c2 0x1f8c357876f0cee)) (q (w 0x64c4a1878b0c8e 0x3f408480c30e7e 0x1814569821b0086 0x2b7c4a286ef07b2) (w 0xbe417d827303ba 0xc2c2fc88ab01d6 0x175417388dd0572 0xffc43f8847101a))))) (q (q (q (q (w 0x23cc572894100c6 0x106c156828d158e 0x10641b682b3127e 0x1c5457340638ba6) (w 0x2b0c210441b8cde 0x174e2ac81a50246 0x2b322eac6351279 0xe8438845f98376)) (q (w 0x18cc32389431587 0x1342e98ac8959b 0x152c36d89908ba7 0x20342e949918a8e) (w 0x17e417d45d380c6 0x237407e82b905b2 0x10941ba839b0316 0x3f656388f3083e))) (q (q (w 0xb0c3f0879b03c5 0x1f417e82f90ee6 0x17ea2fcc5a50e2a 0x152c4c884610412) (w 0x251437786790bf2 0x19bc56f850109be 0x21fc42386af0d66 0x24fc566828d03ee)) (q (w 0x250418b80fd0566 0x174c45580eb15ca 0x2b640318ac711e6 0x87c1ba8ad080c7) (w 0x8cc1b640fd883e 0x9ac13482f68ba7 0x1e6e3f087bc8ee7 0x1ef602f89970f51)))) (q (q (q (w 0x2220dc6050835 0x68c211474f8e9e 0x106e20d893a9323 0x42408580c30325) (w 0x1f8c3c8875d0096 0x1f43ba876f0fb6 0x106c38b404b8b46 0x21fc1eb83d90096)) (q (w 0xbec0ee88471016 0x2b7c4a280eb05f2 0x7dc1ff84770606 0x237456388f30572) (w 0x18c1a488ab067a 0x1c0c1c8829a8097 0x133c36b40638d5e 0x174436c441b8da2))) (q (q (w 0x265e36d85ea899f 0x17e42a5854708f2 0x11e607583170216 0x152e2cd85270a89) (w 0x17e602f87d50ed5 0xe4c1c885070f79 0x18e38186ad00c6 0x1cfc3b5c9f91285)) (q (w 0x2b261c987048f7b 0x30e061839305b5 0x1f414d85050d61 0x1f8c3f2876f0f52) (w 0x30c4dc87630eca 0xf5c1ec80630c9e 0x64c23c40638e32 0x1dd43ed87910c8e)))))) (q (q (q (q (q (w 0x21fc423867700fa 0x1d8e1ec83d703ee 0xbda3b2c9811371 0x2b724c0c27704ea) (w 0x2b5c10a49b98f7a 0x22ac02881bb01d6 0x10941ba81a505b2 0x2124440880d083e)) (q (w 0x2a3c4a14acd8572 0x2b5e56f894495a3 0x18a256cc2550471 0x23c0378add8946) (w 0x18cc0ba814d127a 0x1acc4c3866f0ce2 0xa3415382ad0d62 0x20341cd841f0842))) (q (q (w 0x2b5c4dc88491102 0x1d96564876495bf 0x11e243ec87d00f9 0x21fc42386790d52) (w 0x1c444a1447989ae 0x11e43578acf0c66 0x69404788ab15be 0xa34153818b033a)) (q (w 0x22041cd841f0842 0x12c49481f71092 0x2b5c4dc8ac711e6 0x2b32354cae51282) (w 0x250418589b90096 0x2b3656388f315ca 0x69404784791155 0xdd4210818b033a)))) (q (q (q (w 0x212444086b30e06 0x12c49481f70c8e 0x23cc57289411372 0xa9c1468ad7158e) (w 0x2b4435488dd159a 0x22044068acd055a 0x250a23cc6a911ba 0x26e420f83a1159e)) (q (w 0xf643b24acd88f2 0x1414568871907ae 0xa3415686b10d5e 0x1aa446e8479159a) (w 0x202c4238881101a 0x23cc025892910fe 0x24ea23ccad7158e 0xae418580fd0c02))) (q (q (w 0xe6c0d288dd00a2 0x24fc159841f084a 0x2124440880d08f2 0x23cc57289410096) (w 0xbe207ec9b9158e 0xffc06180eb0ec6 0x2b1c47982b90606 0xd24455833d11ba)) (q (w 0x2504025892901fa 0x1972061cad715ca 0xe84388836f02a6 0x19c449e80c31286) (w 0x2b5c4dc8881101a 0x18e15c80628187 0x1c4223cc22f06d9 0x91416c46a98cba))))) (q (q (q (q (w 0x1f8c3d3829b048e 0x1dcc282807d0ede 0x18d415c86af0d5a 0x211c537871902e6) (w 0x163c354450590fe 0x250c1d08505127a 0x220440680c300c6 0x7dc43f880b108e)) (q (w 0xc0c56b89b907fe 0xcf446e8ac711e6 0x24a407e83491156 0x196c037404b8096) (w 0x9544ca40638cb2 0x1b4428a806f011e 0x24ec30086d70836 0x3f650987108187))) (q (q (w 0x14164a183a10846 0x212444089ad1275 0x108c0d1819d0186 0x26e44248881101a) (w 0x2a24025893f0566 0x12c49f82b30a0a 0x12e4dc8881101a 0x1082061c18106dd)) (q (w 0x134091414d829a 0x141618489a48303 0x125a3b1c22f0c5d 0x1a543144765809a) (w 0x13c436c476f895e 0x67c21349958da2 0x284e32b87109373 0x24fa566c4af0c5d)))) (q (q (q (w 0x27e449f47bd8f7a 0x2b463388718959f 0x1c44547865f127a 0x203456789430742) (w 0xf8c4a28881077e 0x1ef63de893f0096 0x1340904ad78e8e 0x2b5c28a86d695bf)) (q (w 0x23c49d89ad0c02 0x212444083df07c2 0x12e3de82b30096 0x1b7416181cd0bd9) (w 0x22060178a288f7b 0x75a0ecc02d03b1 0xb40ed41d7805a 0x117e017845e83b7))) (q (q (w 0x117222dc02f08b5 0xfc0fa445d805e 0x3fe01e80fe83eb 0x3ea0f9c03f03e5) (w 0x8fc4d940fb807a 0x14601d8050847f 0x69a027c03b009d 0x27c15a41a7813a)) (q (w 0x27e04f82b6856b 0x37a070c02b01c1 0x28428e40df8056 0x14e01d80528143) (w 0x11c215bc04108e5 0x10423744718082 0x11ce020847488df 0x1de2017c02f1441)))))))) (q (q (q (q (q (q (q (w 0x1ce456144758682 0x26b61288ad28a3b 0x142a065c0230195 0x84023450b8132) (w 0x1260108048808f 0x114a284c0990a11 0xe42334453804e 0x79601b81e488cf)) (q (w 0x3ca0f1c03703c5 0x940e640f3806a 0xa6e04b829a839b 0x642066c0230199) (w 0x2540c94191812a 0xa8604b82a08327 0xa7a14ec0970539 0x1cf450f429f812e))) (q (q (w 0x27604e80fc9367 0x2207ec5d9136d 0x1d5400447538ea6 0x1d5e3ab80088eab) (w 0x17a004c7590011 0x1d9c02f47598ed2 0x17e3b6805e8ecf 0x1f23b4c77500f9)) (q (w 0x1f8c3db407d8eee 0x1dd63f287948edb 0x1f223bbc7e50f41 0x1f843b047958fca) (w 0x1dee3f0877a8ec3 0x1e5a3bfc7e10efd 0x1f843a947978fc2 0x1d563ed87548ea7)))) (q (q (q (w 0x1da23acc7db0eb1 0x1f543e547698fb6 0x1d5e3ea87568f43 0x1e7a03ec7d500f9) (w 0x1eec004479f8f76 0x17e3dd805e8013 0x7201ec03d0039 0x1f9c00e4087810e)) (q (w 0xc6018801c8f6f 0x7201dc03b0039 0x10400e403f807e 0x20e041801c8083) (w 0x72042c0850039 0x20c400e47bb905e 0x1f2e426801c8f93 0x723eac83d0039))) (q (q (w 0x214400e47db906e 0x1f8e419801c8fc3 0x723f2c8390039 0x215400e47e7908a) (w 0x20c6431801c905f 0x72419c85b0039 0x20ec00e483790be 0x20ee420801c9073)) (q (w 0x7241ec8490039 0x44047401d90b2 0x4e009808e8023 0x11a00ac015011d) (w 0xcc02440478066 0x11e04980468093 0x142024c0930091 0xa402740518052))))) (q (q (q (q (w 0x14e0148052809f 0x1eda047c02d1359 0x1fa401847b7803e 0xee014803a8063) (w 0x1f223ddc7ed0f75 0x20443e547c98fde 0x1f5640187d48f97 0x1f823edc7f70fb5)) (q (w 0x1fcc3f147e1902a 0x1f963fd87e48fc7 0x20ba3f3c8090fcd 0x20a441847ef9032) (w 0x20be41088329033 0x20e2412c825106d 0x201c41d48318ffe 0x20de406883c9067))) (q (q (w 0x1ef200ec81d0039 0x95431847bd8572 0x12c421e48398c52 0xf0418684009077) (w 0xaec18c8a96907b 0xb9c12e81d69083 0x212606a884585d2 0x19b2426c1c9137d)) (q (w 0x2122428c6291072 0x93c3154849802e 0x216604f825b10ab 0x216e45680eb11e9) (w 0x18a2029c09b00a5 0xba204dc6b70d7e 0x257235bc02d0056 0x17aa42fc6470c7a)))) (q (q (q (w 0x26b63f788638bb2 0x26fe4818a0911d9 0x287e448863d0bd5 0x23e2510c86312c5) (w 0x28a62dd88fb14de 0x2884561c63d12c5 0x1c6c2dd8ab09443 0xf141e888ee9563)) (q (w 0x26fe55889be95a7 0x8da558c4f908e5 0x23427a86311072 0x2b5e031862889eb) (w 0x2b9e11a80630c55 0x23f448885bb12d9 0xcac022820295d3 0x2bb631e88f895d7))) (q (q (w 0x2bbe18b8315113d 0x2bbc45e832b1145 0x3741d782e695df 0x2bce11a8ab895e3) (w 0x2bd61e0837b0801 0xbda316c2290c59 0xddc4204af78582 0x22ec18588bc9083)) (q (w 0xc5419088d495f3 0xc8446c4af995f2 0xc7445d4afb9182 0x2a1257dcafb064e) (w 0x1ba44a34afd818e 0x2c0637488e095ff 0x255a581c6e91215 0x114429a4b058dd2)))))) (q (q (q (q (q (w 0x119c00487c4960f 0x2322584c03909c2 0xf4c3c04b0b8dca 0x2c362ee8b088f03) (w 0x2542587c44908cd 0x4c3e54b118e36 0x2c4e44280150022 0x2c5632e89cd0e21)) (q (w 0x1b8258bc5930b22 0x271c2334b198bb2 0xe41e9871709d2 0x2c6e3728958938f) (w 0x263258ec77b0ecd 0x2c5c4af4b1f8256 0x246a590c821112a 0x149c3704b239082))) (q (q (w 0xf541e9899a964b 0xbe2594c37f164f 0xd3437e4b2b87a2 0xa6418c8400965b) (w 0x12845158a40965f 0x8040d581e49663 0x71416c4b338406 0xa6420041c586fa)) (q (w 0x233c5978964966b 0x177c29686e0966f 0x17bc54d82dc9673 0x221c427899a9537) (w 0x2cf61ea871a9677 0x1f5a59fc3c50e35 0x197232ac65500be 0x21e448f87110b26)))) (q (q (q (w 0x14bc3a94593900e 0x1f5e59c86e10a5f 0x2d0629185250e99 0x17ba5a1c5211479) (w 0xb74299c6db0a66 0x71615d81c4968b 0xa343584b478642 0x2d2e33e87189693)) (q (w 0x2c562c185851629 0x23fa4f3c27113cd 0x72444e4b4d8dce 0x2d460e485f2969f) (w 0x25625a9c375169d 0x16ec47f8b558dda 0x2d66022848296af 0x2d6e00a8011007d))) (q (q (w 0xdfc5aec0c905b5 0x8b43154b5f8576 0x2d8e37387fe96c3 0x1e8e09787a30449) (w 0x24725b2c44f0be5 0x2d9e38d83c50dca 0x28a25b4c6e51029 0x111429a4b6b8dce)) (q (w 0x30429b44458a46 0x9c41b24b6d8a4a 0x1d4c3c483f3025e 0x9d40fe4b6f8eaa) (w 0x285429a4b7184da 0x17644af4a15889e 0x24c04b820296e7 0xcc01b81fe96eb))))) (q (q (q (q (w 0x2de63b0804896ef 0x119c5bdc44f0a71 0x1f143bf80f30182 0x255a079c75b07e6) (w 0xf04480477f8dda 0xf445a64b7d924e 0xf543c04b4d8e36 0x6de0db82368f03)) (q (w 0x1d3a5bfc28d0849 0x2dba5c0c5230a4a 0x169437085dd0bb6 0x7925b7c4eb0a3e) (w 0x17744da4b838bba 0x17bc1638750936b 0x25fa3a8c9b50dc2 0x11143a74b858f2a))) (q (q (w 0x19c447244459482 0x17644714b8791c6 0x21f4222897e9713 0x2e2e2748544888b) (w 0x8924f1c5a313c5 0xc845a7461b8c36 0x2e3e0e28998971b 0x2e4637386e511ed)) (q (w 0x8c01089f50211 0x2e4e15886d88043 0x2e56052852b0a8d 0x3325cbc3d11721) (w 0x28043fe4b1d963a 0x2e66009882e9403 0x4ba5cdc0130fb5 0x1140854b9d93ca)))) (q (q (q (w 0x5a4056812e973f 0x17c415800882d3 0x1f92415c4a10f9a 0x21b400880150026) (w 0x2e86225848290db 0xe0c5d1c6530e05 0x2cae1608b2a974b 0x2e9e4f784e90901)) (q (w 0x2ea61ea83d312fd 0x2a125d5c6ed1191 0x292a5d6c0c70576 0xd92525c2bb06fe) (w 0x26d43704baf844a 0x2ece3bf88fc9763 0x23242dd86ed1179 0x14d42258466976b))) (q (q (w 0x1c3e1851f0a92 0x1e0422283f31332 0xf4c1e883d51752 0x3040b689e68f03) (w 0xaec16d836306c2 0x15142ed89c693cf 0x7240ff4bb78dc2 0x2e9a019c033006e)) (q (w 0x1dfc5744037808a 0x2e9e11083608eff 0x18e628386390d59 0x116a5dcc74f1751) (w 0x2472242c437090a 0x18d448f4bbb8dda 0x2cbe1bb8b2e977b 0x2e3e18f8a4b171d))))))) (q (q (q (q (q (q (w 0x119a597c3c5165d 0x2e043704bbf8862 0x2f0642089209703 0x23ea5e1c51f0a89) (w 0xe045014bc58dce 0x2f263768886978f 0x114a5e5c5290a89 0x118c5e54bcd8f36)) (q (w 0x2f3e1bb8b4e9797 0x2e325e8c5210a69 0x131422d4b8d8702 0x9d4100445b8872) (w 0x193c3814bd384da 0x1aca1c1c38317ab 0x193e3278295852a 0x1c025ebc3850e09))) (q (q (w 0x2f5c5208bd98c9a 0x1c625eec38317b7 0x199c3594bdf8cf2 0x17b405e89b497c3) (w 0x2f8e0e4864905ba 0x217415d8be5971e 0x2f9e1908823112e 0x2ccc1468b530839)) (q (w 0x22dc02481a5066e 0xfcc3b089cb17ce 0x23fc19086771752 0x217444b896b12ce) (w 0xf541df84770e7e 0x2fa638b83d307a2 0x1242f68b8303fd 0xdfc5938be30c92)))) (q (q (q (w 0x272c5a381c9169e 0x19dc5d483f30ec2 0x24844028877107e 0x1c5c5f4892315f6) (w 0xf441ea84770576 0x2cda57dc3c507a6 0x1c6a59bc92306ee 0x2f8c5934afb95f6)) (q (w 0x1bb447f4b839752 0x2fa64ac83d117c7 0x168c5af8b6d0f01 0x2f965f2897e8f03) (w 0x225c42e82bb0b4a 0x2eba5f5c3211046 0x3040ff812f0362 0x1b8453482bb05ae))) (q (q (w 0xaec28f8b5f13ce 0x1ddc4f28b470642 0x15d44a14baf92fe 0x1d840248baf17db) (w 0x16942cd83f3129e 0x2fac44b885d08ee 0x27a438c86710cf2 0x25ac4b38be997d2)) (q (w 0x2f3c4904beb8e7e 0x24625e7c9650642 0x246c51f8bef8afe 0x24625f8c3c50b36) (w 0x2c8c2bf8afd1082 0x2cd25f9c31f0576 0x20fc5f24bf586ee 0x2fcc2d08bf510ee))))) (q (q (q (q (w 0x27244f487190cf2 0x2f3c5f8831f0576 0x1e045f7891a97cb 0x20fc43b88050b36) (w 0xc845a38bef878a 0x2eba5f8c3c51246 0x24645bcc3f316f2 0x2cdc5fa8877107e)) (q (w 0x19c433c8b230afe 0x2f3c5f28bf108ee 0x1c642cd85a30b4a 0x248a591cbe517e2) (w 0x2c8c59bc3210632 0x2bee57d8beb0e92 0x141c35684c116b1 0x42a5acc715164e))) (q (q (w 0x2e3c0c985070a86 0x19e43b4897f0f22 0x16942d18b590e32 0x2e3e5258045038a) (w 0x2ebe4f784e70901 0x208c44b885d171d 0x1e045f64bcf8642 0x253c411889710ba)) (q (w 0x112c29a4be58b36 0x147c5af899917d7 0x19e44bf85751286 0x166c4a78be50e32) (w 0x225c42e85a50b46 0x7144b389351046 0x24d45ab8bcf0642 0x1cfc4b5896716af)))) (q (q (q (w 0x2cfc4904bcf87fe 0x2fb61e28bf497cb 0x2f945f68bbb137d 0x4ba5f8cb3706ae) (w 0x1e943c482251672 0x1f43b4897f0e9e 0x5b4053814304e2 0xd844f48719037a)) (q (w 0x71452282db06c6 0x223c49083c506ee 0xaec4b288571036 0x2ebc5ac4857966e) (w 0x21dc41f8917008a 0x2e3c48b4b59878a 0x2d645fa8877107e 0xaec0e289c91496))) (q (q (w 0x2dba5acc857166e 0x266422585390182 0x15fc48c851f16be 0x16942cd897f1236) (w 0x20fc43b82bb1392 0x27a438c89170cf2 0x2d640e28bef17ea 0x215e59b8bf110ae)) (q (w 0x1d2657d8bcf0e92 0x149c49f857f1295 0x223c15d8bb70a3e 0x259c38d847707aa) (w 0x31c4238b8295f7 0x7140e48b7505ba 0xc7c52582bb1392 0x1c5c33b858916b3)))))) (q (q (q (q (q (w 0x1e7c5994b838e36 0x271c3e28093012e 0x1b842a2843108ce 0xf4c1ea85bb0a3e) (w 0xdd421044318e36 0x23cc0d28337169e 0x2ea23cfc3211156 0x14cc0608b770ea2)) (q (w 0x1e7c0e48b7505ba 0x1c5c1df86770b12 0xc844e4871b0b76 0x19245a8479f8576) (w 0x264c52049c788a2 0xaec0e28b5f05ba 0x267c13c88589327 0xcdc2108425076a))) (q (q (w 0x2ba41df866f12be 0x208438d871714de 0x1e7c45a81a5112a 0x2cca3cfc3571706) (w 0x1240d2833716fe 0x1d844e58be7116e 0x23fc33b83f312fe 0x1c5c1df83d507a6)) (q (w 0x25ac190871b0b76 0x2bec3cf885d112e 0x252a3cfc4770e92 0xa7a42cc59b0af2) (w 0x2ba610181ff04d2 0x2c9a57dc85912cd 0x15e449c4b77897a 0x2de25c1c58916ff)))) (q (q (q (w 0x27243c087190cf2 0x16941908b470576 0x1e04568859b0b46 0xc845a382bb1392) (w 0xe401a854896f3 0x176c2ee8b751326 0x147c37081c9138e 0xaec4e4859b1706)) (q (w 0xecc54749938642 0x2fa25dbc6a91707 0x15e44a649939326 0x264c4b58bcf8b36) (w 0x24623cfc79f15f6 0xdfc2c98b27138e 0x29bc33b8b4f06ea 0x20fc5a3871b0e2e))) (q (q (w 0x2f945f6880510ee 0x2fb44914593966e 0x2c8c59b859312ca 0x2fb44924593966e) (w 0x2cdc2c9883f92ce 0x25522c9c7490f3e 0x21642dd88fb0dda 0x1624406479f92ce)) (q (w 0x264e56388f290b3 0x2dd40794ac78b76 0xd423181c916b2 0x147c2188a7f0a8a) (w 0xf542dd82bb158e 0x1c5c33b871b07a6 0x1dfa079c5890642 0x2212079c0f306ae))))) (q (q (q (q (w 0x31c5bc44318af2 0x15fc0e4892905ba 0xaec421887b1256 0x25223bfc59b0642) (w 0x24e2421c57f162e 0x72450a4885962a 0x1082442c885158f 0x22ac57dc1a5066e)) (q (w 0x23cc5a78b5906ea 0xc8438c83bf130a 0x166c2188884962b 0x2c8e0e48b74910b) (w 0x22145acc5791291 0x166c218877f1086 0x3045b787189087 0xb741bf880d0f02))) (q (q (w 0x7245a7857f171e 0x27243f488091022 0x2c8c2cd8b470576 0x2ca45a747818642) (w 0x2c52442c3211096 0x18e4442857f1486 0x1dfc42186710e32 0x168c2cd8b230f02)) (q (w 0x2d1c15d89c907fe 0xf4c5ef46398642 0x26404b86b08eff 0x210e31a86ac8f03) (w 0x271c4cc48858ce2 0x2f3a0e2c1c516be 0x25aa079c0f30c72 0xffc3cf80f316ae)))) (q (q (q (w 0x20fa079c5930e92 0x164c0798b3710ae 0x164e2c78bb681e7 0x1dfc4bf8b6d1369) (w 0x15fc462851f0dc2 0x16942d1859b118e 0x1fd443488d10576 0x1f3c2844639906a)) (q (w 0x233431c8bb48e93 0x29bc4a940f381e6 0xce45b185928c73 0xce63a2871b0b76) (w 0x2daa3cfc1c90c31 0xce60798b4d0672 0x20d621d84f308dd 0x20fe4b38b2f1249))) (q (q (w 0xce6079833916cd 0x204242bc6e512a9 0x20465ac85930af2 0x20424e3c0c716f5) (w 0x1d142cd84310f3e 0x2f7c4bf443190ae 0x21742ba8943038a 0x25fa0e2c823112e)) (q (w 0xc1c0e248119762 0x169437388ff07a2 0x259c2cd894f0b46 0x2cbc48d41c58862) (w 0x20fc5e085790b36 0x7160798339038a 0x100219cc51f1189 0x71458544318522))))))))) (q (q (q (q (q (q (q (q (w 0x2e344b240f381e6 0xd8430a8718838b 0x3cc5e381c48c2b 0x21341838bc4838b) (w 0x191c359483f978e 0x712426c099012e 0x23320e2c0f3107e 0x3ce07981c5178e)) (q (w 0x7162c48575129d 0x20fe0e28b7f1285 0x1ea40f2829f03f9 0x159a3ccc5dd0f32) (w 0x2c2e38b835909ca 0x1f7c33f849d0acd 0x20fc5858b270eb6 0xdfc1e983d50d4e))) (q (q (w 0x127638b835906fa 0x23cc48c873b15f5 0x211a41fc9431156 0x2722585c85d0b12) (w 0x2c2c24e8b158642 0xac436a449d8576 0x22dc3a38afa9653 0x2d3a597c8ff124a)) (q (w 0x127619080f3093a 0x225c43f8a2710ed 0x3cc24e87ed0122 0x26d454d4091878a) (w 0x15d44a7859f1752 0x13042f7449d8576 0x2ea459389b50bda 0x2f424e4a9b8b3e)))) (q (q (q (w 0xb745ba8589165e 0xdd45858b150392 0xf141e883bf0576 0x12761908b4f0642) (w 0x2f42bc8a9b1271 0xdf441f81c905ba 0xefc15d837506fe 0x21fc19083c507a2)) (q (w 0x2d3c4a1880b108e 0x3cc1908091093a 0x250451389228123 0x244410889512d6) (w 0x1592048c3c501e6 0x1e64370449d8a42 0xcc06085330ea2 0xaec0e489c905ba))) (q (q (w 0x1a9c1be80338642 0x2d3c1e283d307a2 0xc845a9437d8642 0x2bec51688b48ea3) (w 0x2e0c3ccc8fd0e76 0x208444a896b1246 0x3cc15d809106fa 0x2461e283d1077e)) (q (w 0x203421182b1151d 0x16242e4857900c2 0x2462030c73b077e 0x1844038879144a) (w 0x2d1c019873b078a 0xf141e983d10d4e 0xdf62938b1880c3 0x1cec590857f129a))))) (q (q (q (q (w 0x20fc3cc8940907f 0xefc15d80611246 0x2dda030c3c507a2 0x1e66240847f13de) (w 0x272c3d6829f1665 0x1e6423283f300fa 0xf542a68935008a 0x21741e283d307a2)) (q (w 0x250a3ccc823112e 0x2d1c52587990066 0x1844b58b2f0642 0xf4c1e883bf0d4e) (w 0x167c38b4033878a 0x22d418f8b4e80c3 0x3f44af43d38aa2 0x1cec4d98593129a))) (q (q (w 0xf4c4a088951042 0xf1415d87511246 0x292c3cc40fd86ea 0x2d1c1908551116e) (w 0x168c2318bb887a7 0x147c0718a7f0a92 0xcdc02989350232 0x30445b8559034a)) (q (w 0x2ec1e989431466 0xc8416c82db037a 0x208c47f892512d6 0xdd407e885d112e) (w 0x1a9c15d80910066 0x2e5c1e283d101e6 0x2460d281228067 0x3f600980150079)))) (q (q (q (w 0xcc1e88b8d1765 0x2f415f82da8067 0xbe413982fa87a7 0x1d4619f877888c7) (w 0x1b823ccc38105b5 0x2e8a41fc5dd057a 0x70c4c5485d8722 0x167c25d8b3090f3)) (q (w 0x15942b484350c2e 0x1b7416c46178dc2 0x2b624c5c5ed112b 0x28b61b783710502) (w 0x28ce1b7825306e5 0xdbc1b982530779 0x2bee372895a9537 0x11ca585c0eb1171))) (q (q (w 0x31c29c4b15886e 0x2cc61df836e965f 0x2cce1db83b900dd 0xbaa59bc6070931) (w 0x1a43354b4d86ea 0x36c1734b4f80d6 0x2d5e0e58a6696a7 0x2d66329838d0e11)) (q (w 0x26325b1c51f14f9 0x3245b3c4510892 0x2dbe2cd8a0896d7 0x7f241ec2991079) (w 0x17743a64b778532 0x7242f64b798bb6 0x2e0e0d2842496ff 0x14d2533c1c914cd)))))) (q (q (q (q (q (w 0x14e25c7c6e10bc6 0x2e3c38045e78bce 0x2e8e3eb849e972f 0x1f825d4c2330c55) (w 0x3c006800b0d06 0xf5c4c087189767 0x72c1c382d8976b 0x2ee61c08702976f)) (q (w 0x1aba4f0c5a313c1 0x29a25e0c2911302 0x51c5344bc58296 0x29da5e7cbc50806) (w 0x5242004be5897a 0x156408d4be7880a 0x2fa60158029034a 0x2fb633b85a30e39))) (q (q (w 0x14da5f7c7730d61 0xe6c1b64bf18a42 0xb41d882ea97e7 0x1ba43f04bf58056) (w 0x3c006800b17ef 0x1e66063879897f3 0xe563ac87b30729 0xbaa5fdc42b093d)) (q (w 0x2ff6015802d1512 0x2c5fe8aa30fc9 0x2ff6401800f001a 0x1c02048c55b0121) (w 0xb044d24bff8ca2 0x1b943f04c0187a2 0x25fc4da8b809807 0x6ac0b8898101ca)))) (q (q (q (w 0x1c644f482f905ee 0x1fa400f82dd0b76 0xc5c1e882c10fda 0x20bc3f28829018e) (w 0x2fd4007800d0016 0x2c006800f104a 0x2e042c488369703 0x3c006800b104a)) (q (w 0x2fa450a88089703 0xb040e482f901c6 0x1f94185885907a2 0x1fcc414882f17ea) (w 0x3400788251702 0x20408c4be98016 0x6945f487f70692 0x1f945c0830b0fe6))) (q (q (w 0x20945b4882f17ea 0x200c16083d117fa 0xa4007800d0016 0x1ffc5fc88290056) (w 0x4641f080fe8103 0x2c39f81a50842 0x2041d0802b0052 0x284639e8a10905f)) (q (w 0x2032417c349105d 0x15e43e585891686 0x2d0e007800d0016 0xe5c3d9c7590f65) (w 0x20bc5a187e29703 0x3c006800b104a 0x1b4430087e0905f 0x18cc31e87ef1766))))) (q (q (q (q (w 0x3c006800b0e02 0x2ece4fc801c9687 0x2fa6007800d0016 0x2fa415987471685) (w 0xe445ea482f905e 0x39405e80b09687 0x1b8441f85db0e9a 0x39615c87e9003e)) (q (w 0x2ac30b85750f95 0x7c0058837019a 0x185e3f6800f001a 0xb7430b8533171d) (w 0x1c0432887670ef6 0xae416c83930fda 0x185e185885d003e 0x185c5eac0a70259))) (q (q (w 0xe4c16e83570f06 0xc2c0e482b905b2 0xbe40b8871a8c2f 0x1dcc14f4be987b2) (w 0x191c216845315d6 0x39436d8b7f0bde 0x185c06380bd025a 0x1ea43c1879b17d2)) (q (w 0x2ffc4cc8a410ece 0x217416e82d90726 0xd5c1ff87ed003e 0x3960e4830b0572) (w 0x207430bc73d0e21 0xe5c3da85f90c92 0x1fb400f8633049a 0x34007882507fe)))) (q (q (q (w 0x21625fac14b0016 0x17742ed874d0182 0xb7416c8bf516fe 0xc2c15c87e9003e) (w 0x3400788250392 0x11ec28448598016 0x284c00e86b313de 0x3c006800b0e7e)) (q (w 0x80c5a88b570fde 0xe5c02e8247049a 0xffc16e82d90296 0x20940e4830b0572) (w 0x1ec4005800d001e 0x20941d088590f9e 0x3c006800b01ca 0x19ec43e40e586ae))) (q (q (w 0x20bc07287da88f7 0x20a4007800d0016 0x39604087ff17f2 0xbaa417c671135d) (w 0xb407287fb0736 0x1c2a040c0810056 0x2da441040e5818e 0x181c37e40818102)) (q (w 0x28d4412470b8e86 0x2c007800d0b12 0x2032410c081100e 0x269242cc821147e) (w 0x5dc07f4b698796 0x2c08f812302ef 0x1f525fac02b0052 0xbe40c183c106de))))))) (q (q (q (q (q (q (w 0x2c07180ff02fa 0x201c182800f001a 0x2ff63ff82b90102 0x2fde1e58bf71051) (w 0x2ff408d818b0806 0x2c41283bd0716 0xac014800f001a 0x1fcc165806700ca)) (q (w 0x201c3ff830510b2 0x15e409f40678102 0xdc2603c36f180b 0x2c1fd8281180a) (w 0x2fe4603808100ca 0x1fcc0cd80650016 0x2fe4414406590b2 0x1941ba84030796))) (q (q (w 0x1ffc0408807060a 0xf0452340658316 0x1943ea4829860a 0x34005818b1052) (w 0x20440387ff001e 0x6ac4e581e280cb 0xdd427382d907e6 0xbec2a3854902be)) (q (w 0x38c07f8bfd08c6 0x2c03380650236 0x1fb43f4802b0052 0xae40408807060a) (w 0x147c3ff88590fe6 0xd4c0fb8821101a 0x20442c87f317ea 0x2f945d040658596)))) (q (q (q (w 0x11942a240679332 0x110453b43538b46 0x7040238066948f 0x7c523874f037a) (w 0xb6406087ed0fd2 0x112c53b406785b6 0x7c03383871332 0xe245ae40678fda)) (q (w 0xe1c0e082d8837b 0x112c22087670e9e 0x152426e80ef08fa 0x1d8443e84650a8a) (w 0x1fa400f80670eba 0x6f4404851f0fda 0x21643f980650ab2 0xc1415c8821101a))) (q (q (w 0x70604088070ffe 0x11942a284dd00fd 0x1fb43f481c112fe 0x1942ac88090a3e) (w 0x208440688590fe6 0xf2407882f88383 0x19a1e4c2b9060a 0x6443c6878f0ec2)) (q (w 0x7041e38773080a 0x156440481bd0792 0x204403830500ca 0x1ffc42c87f30572) (w 0x2c6018821101a 0xdca032c00f001a 0xfea033c23307ea 0x8cc1b941c18512))))) (q (q (q (q (w 0x91612284008883 0x1f8a225c38705b2 0x62c08d846581d6 0xb417583750806) (w 0xa4007800d0016 0x1fec04088070056 0x1ffc17c80e300ca 0x1fec18186b688fb)) (q (w 0x11f623e86b780ca 0x1ffc0408bf7100d 0x34005847d0ee7 0x2b14175447d801e) (w 0x1943fd802b005a 0x112429a478f8c8e 0x208607582fc9013 0xe9c17548598fc6))) (q (q (w 0x2d76015802d148f 0x20923c7c78f1049 0x2e863ea8b5d0e0a 0x34007847d0582) (w 0xbac1ba87ff0016 0x1943fd802b005a 0xb437c82e888fb 0x11f403287fb0056)) (q (w 0x3c00687728df3 0xd0c23247738016 0xbe420082990fee 0xbac40183750582) (w 0xac0168b5d05d2 0x1ffc35b80650ff6 0x2c04088070ee6 0x2c3c7800f001a)))) (q (q (q (w 0x2d32232c00f001a 0x1943fd802b005a 0xbdc0d587528f1f 0x149429185330ece) (w 0x14ec29a81470dbe 0x1fb43f4801f089e 0x1dcc3ff878f0806 0x2fd604088070d6e)) (q (w 0x201c0c785510fe5 0xd525fbc47d0102 0x9a414e81f70aa2 0x119437c847d0102) (w 0xb403287fb05d2 0x2fdc4cc87a90056 0x20923d4c7ed003e 0x2bdc5d04bf796ba))) (q (q (w 0x1adc3b980650ff6 0x1ffc007800d0016 0x2fd43d488369743 0x1adc3b984030802) (w 0x1e3c5d08081100e 0x1ea6007800d0016 0xb043f1810305f1 0x1fdc17488030686)) (q (w 0x120c41281fb16ba 0x1ea422684bf0ca2 0x1fec015802d1742 0x1004124840300ca) (w 0x3c006800b0f1e 0x20440387730ffe 0x136c28541fb8d6e 0x1f543818bf689b7)))))) (q (q (q (q (q (w 0x1dcc03287fb15ee 0x3c006800b0d6e 0x180410c450b8ffe 0xb414987f7102a) (w 0xa34232881d0052 0x20440387730802 0x7ec28581dd0d6e 0x272c3d542938f1e)) (q (w 0x6ac0fc81e3053a 0xa4c3d4844d0be6 0x11940fd850b04d2 0x201c3b9878f0802) (w 0x8620fdc6b70102 0xa4e014802d0c16 0xac0168553153d 0x11f403287fb0102))) (q (q (w 0x195c369402b8df2 0x1c0c2fd8825090e 0x17642ff87ef0d06 0x1f6c0fc85ed102a) (w 0x207428581dd0526 0x1e3c200828d08ca 0x204403877308fa 0x340fd87e70d6e)) (q (w 0x1b82243c00f0016 0x201a285c2c50a4a 0x1adc3b98081179e 0xb1407782f88df3) (w 0x1ea63b987ff0d6e 0x152427381df0889 0x3ac0c68a7d05fa 0x201c3f687e9003e)))) (q (q (q (w 0x1dcc3ff86b70102 0x15643f9401f8a3e 0xa3c40686f9003e 0x121c12487db0056) (w 0x7ec3f387a90802 0x2c23e878f0806 0x1adc3b9800f001a 0x216200fc081100e)) (q (w 0xa4c10f81dd0686 0x7ec3f3801f0c16 0xb43c78401051a 0x1fec04088070052) (w 0x1dcc3ff86b700ca 0x340058465103a 0x59c38d400b801e 0x13f4314400d82ca))) (q (q (w 0x7e28f8548801f 0xa625786870c51 0x1c6a015c6ed1029 0xf3c4cd402d8b36) (w 0x20628a86ce80cb 0x17ba0b2c59b0a8d 0x26ea0fdc4430bb6 0xa4e0e48a850dba)) (q (w 0x1c120b2c52702c9 0xb241b04445871e 0xe1c0e582e088cb 0x121e2cd8a6e88fb) (w 0x2ea2005c02b0015 0x182437e402b8d2e 0x1be62ab870a8d6f 0x41a149c0c70525))))) (q (q (q (q (w 0xcd4180477381d6 0x70c15e82dc8f1f 0x71c0df898c8f53 0x164e39f85928fd3) (w 0x139e2a484e70a8d 0x21e23f6c6830bf5 0x1c723f9c4510892 0x1c623fbc5a5079e)) (q (w 0x2c0428ad91476 0x164e00585928ff7 0xbaa3ffc15b05cd 0x2a3a401c1d702b6) (w 0x201e00587c90cbe 0xfcc1ae87cd1745 0x10ac0b987d50eb6 0x27bc25e81ad04de))) (q (q (w 0x187453787190ff6 0x1ab44d685ed135e 0x27b400e85d90ce2 0xc43dd87b70b1e) (w 0x201c3f786330f92 0x1f5a1aec00b0e1e 0x1d3c24f823f0592 0x25fc1f987cd0f4a)) (q (w 0x10ac137875b00fa 0x26bc35781ad097a 0x27bc2f685eb0c3a 0x29bc38c81730d5a) (w 0xc43dd87b70bb2 0x743f786710c66 0x127e1858aa0847f 0x1c4400587ff13d9)))) (q (q (q (w 0x1f5e3e4873d0762 0xec4388880313d9 0x1f5c19e87c90e7a 0x55421147d78016) (w 0x200e33187108ff7 0x1f5e1d8873d0fae 0x1a82406c59b0e2d 0x20642de87270dd2)) (q (w 0x1f243548711047e 0x1f5c1d88085010e 0xec421181570016 0x1f240348a8e847f) (w 0x19cc1f945bd8016 0x39c05786af0ea6 0xbe40fc81bf03c2 0x17b42f5842d15ee))) (q (q (w 0x1f5416085d90dc2 0x18cc1ae881907c6 0x1f6c3f188310e22 0xc0c19e833f065e) (w 0x7401887bb0f6e 0x1fbc11f83bf0fae 0xec43e485bd0d52 0x97c17240af8016)) (q (w 0x6fe26a866901cf 0x16f435487d70e22 0x2c1d880af0f92 0x96c26a8668815f) (w 0x1f5c1d88711100e 0x94411b40af815e 0x2be39f80ae83f3 0x267a11fc00b0cb9)))))))) (q (q (q (q (q (q (q (w 0x2c037435d8016 0x10b600584c880df 0x26ca264c00b1341 0x2c4e645bd8016) (w 0x19a60058a268cbb 0x288a350c00b13d9 0x2c51247c98016 0x201e0058a808faf)) (q (w 0x2ae2031c00b00c5 0x2c54748158016 0x21660058a92903b 0x10204ec00b0139) (w 0x2c01f40418016 0x21e0058086807f 0x20a01ec00b0079 0x2c56b40838016))) (q (q (w 0x216005808490f3 0x2b9a4c6c00b15e5 0x2c5ad499f8016 0x26b60058b169343) (w 0x3f2354c00b0d51 0x2c59940fd8016 0x26ce14b899a8017 0x273617c80eb115d)) (q (w 0x27b615c830505ed 0x4c00a80110fc5 0x37409f47e390ce 0x179444a486781aa) (w 0x142c16187528bcb 0x9c01285f2912b 0x34136897e9447 0x20c2006c71913d2)))) (q (q (q (w 0x21c40098011002a 0xf6c3b68a4090e3 0x29821c8c3810722 0xea438843db8ca2) (w 0x1db62c7881d0d42 0x14ba512c2c70dc1 0x574037452d8a5a 0x94c037452f89aa)) (q (w 0x289e1b7837302ba 0x205251dc26b17bd 0x188e311825f133a 0x1ba4cec75b0fbd) (w 0xb94530c3a3074a 0x2a3e11a862e9503 0xdb2549c6350c39 0xacc3684a9f874e))) (q (q (w 0x2ae61bd88ec9543 0x2b5e24b8b150931 0x2b9e2f786dd05b9 0x3fa579c6ed01fd) (w 0x2c5e09181210166 0x2cce07782f31761 0x10025adc13b06e1 0x13ac3564b5d8492)) (q (w 0x37c1754ba189ba 0x2ec61bd87029747 0xc960228325140d 0x1c62503c4eb1715) (w 0x1aca5c5c67907ae 0xae45b44bf58a12 0xefc3f54b69861e 0x2fe628f8a7897ef))))) (q (q (q (q (w 0x32c0c881671729 0x26ce14889b282cf 0x151a5fec31105f9 0x301638d8c0382de) (w 0xb6a603c6331589 0x2a9a604c38b0572 0x192c5204aa78aa2 0xdd40dd82e49817)) (q (w 0x18f42ec8a550bda 0x303e1e7871a981b 0x125a608c2470539 0x2bf258acb37162a) (w 0x265c29a4c138572 0x141615c8504932f 0x1a0260ac33f16a5 0x6ac2f64681933a))) (q (q (w 0xae417d499d8bba 0x101c135829c85f7 0xf04532429d8806 0x305e11a862a94cb) (w 0x6ec29d80bb05d9 0xe663d983989833 0xba23d9c1b503ad 0xb9a60dc0db0686)) (q (w 0xf4457b4c1d8176 0x268600989a0983f 0x20ca4dec8751379 0x21d40098011002a) (w 0x4400a87e09843 0x1262611c8750026 0x7e2277c49509de 0x9fc0db41b5836a)))) (q (q (q (w 0x7e63718afa836f 0x2c3227ac4fd09e9 0x10bc5844435886a 0x2a4e2ec8a929613) (w 0x1e62586c8131675 0xb2c07947998576 0x1fce01287f281e7 0xca3f4c0250fd1)) (q (w 0xe4c1c8403383ee 0x225636e88948723 0x1a7634e808d0d3d 0x287a34fc64116ad) (w 0x1c4c0794a1f8c22 0xce165803281e7 0x26821c8c38b0721 0x2cee14389a190ea))) (q (q (w 0x87a5abc04d0439 0x18a442f4c25809a 0x444124c278c66 0x209643a8013002a) (w 0x3f643a801101f9 0x4f2614c647121d 0x12d2615c57302a6 0xb0446a4c2d898e)) (q (w 0x155c2474c2f91ae 0x10dc0174c318c0e 0xd2c0278b37092e 0x146c2ab870b069a) (w 0x1f72619c8750c0e 0x1c5c2b0827709ca 0x188c0424c358e36 0x12a409a813b00de)))))) (q (q (q (q (q (w 0x26f2311c8750962 0x7a410d4c3789f2 0x30ee110861e9873 0x17040d180630da9) (w 0x93c15a45c190ea 0x20a61fc6d1187b 0x83c0274c4181ea 0x2072107cb1510ea)) (q (w 0x2c5643a86d10562 0x21b2621c2b1084d 0x1b62622c3ed07d6 0x5b45ea4c478c16) (w 0x1d320b6c5690ac2 0xbe437080a50362 0x175a17bc89505ee 0xb0458c4895834a))) (q (q (w 0x31263a38aa097ab 0x2d5a625c31711a9 0x4d41b84b578c16 0x274e1df89d2989b) (w 0x21d4254857b00dd 0x6c2568238989f 0x13cc21d84b298a3 0xd2c3a186b689e7)) (q (w 0x314e39186288d6f 0x4c00880150fa9 0xa0c11b4c5590ea 0x1ba62bc62f0c52) (w 0x316643a85870b16 0x2e6a061c1870185 0x13225cdc875002a 0x8fc31544c990ea)))) (q (q (q (w 0x5741dd4c5b90ea 0x21d45304c5d84ba 0x175c26680a094c3 0x25a41e589208143) (w 0x21d400a8b9898bf 0x318612f82ea9733 0x76a18dc31b07a5 0x15f403743d384ba)) (q (w 0xe52631c8750b02 0x21d411f4c65849a 0xd7643a835c847f 0x142037c87500dd) (w 0x21d4027405190ea 0x10b643a842c809f 0x19722dec8750b79 0x21d4334465d90ea))) (q (q (w 0x1a8643a86a08cd3 0x1f5a3e4c8750f91 0x21d403147d790ea 0x205643a881480c7) (w 0x216240ec8751039 0x21d400a485990ea 0x4643a8010802b 0x21e2009c8750025)) (q (w 0x21d44c6487990ea 0x267e43a899e931b 0x1aa24d6c8751359 0x21d400546a990ea) (w 0x164e43a85928017 0x2a023b6c8750ed9 0x21d45134a8190ea 0x14be43a852e944f))))) (q (q (q (q (w 0xc3416181df14a1 0x916125824490eb 0x1f725aec24d16b9 0x1db2633c71913d2) (w 0x2a74175476d8e76 0xea442c4a9d85ca 0xeac1d4806e90b3 0xe7c1ce806e8757)) (q (w 0xdc40bf813e873f 0x8c6118801298d3 0x2f6a635c6330e05 0x27a42d08bdb90fa) (w 0x31b63bf83830e36 0xf561ea838317b5 0xf545edc67700c1 0x2a1eac77f18da))) (q (q (w 0x94c11d46618cc2 0x1c442c8800a8477 0x23ba2c8c7d70cc2 0x228a330c329062e) (w 0x198633088a70622 0x31b61d783ad00dd 0x1afe36486bf04c5 0x11ea364c0d705cd)) (q (w 0x54c1b7447b8cfa 0x31be26a825b00de 0x1bc638c25506d9 0x1ce4637842302ae) (w 0xaa4369473989aa 0x31ce0eb82ec98df 0x7fa63ac257013d 0x42263bc32b008a)))) (q (q (q (w 0x120a084c32b008a 0x37a23fc47f09b6 0xdd417344db82b6 0x30ee61d836c98f3) (w 0x1c9a63dc4b118ad 0x1d9a63ec68b0e62 0x96c15a4c7f8f2e 0x1fa2640c6d70d9e)) (q (w 0x5440c4c83817e 0x9ec36a48198022 0x321e1ee836e990b 0x308a14ec7ad0539) (w 0xc9c59a4c898272 0x2c7e0938b1e966b 0x2862645c1d505d9 0x74461c4a198a36))) (q (q (w 0x1bc63686c89873 0x200e1db88028d93 0x323615986010439 0x225240cc0131031) (w 0x2dc07f4c8f8e8e 0xa141fd40b782fa 0x31365308c4c82fb 0x3246315865900c6)) (q (w 0x21e603784a910f1 0xc0c18582e70fc9 0x18a42bd84b29927 0x1c0438c86330cde) (w 0x1ac51383bf002a 0x5740a983710472 0x2a946294c9580d2 0x293c0654c538966))))))) (q (q (q (q (q (q (w 0x1dec17b80050852 0xe3426087671482 0x147c3828701146a 0x160441b8a7714d2) (w 0x20641f18c2118a6 0xdc41df8239192a 0xc43dd87b7144e 0x54c034814100d6)) (q (w 0x21c40ad815d1926 0x308a17bc0150022 0xbdc1fe84298dd2 0x1f541ee8832949f) (w 0xb9c4368aa3146a 0x4400a8a4f05fe 0x2062527c15d02b6 0x26941e884298852))) (q (q (w 0x1f94173833f0fc6 0xb044ea8aa31066 0x21c417b8c930faa 0x56c0ae8011002a) (w 0x20cc19787e485ef 0x293c4ea8aa30602 0x4400a89a101fa 0x289c3ea42f785ee)) (q (w 0x440a98a4f05ee 0x258217bc06b002a 0x24fa527c9671346 0x17ba629c93d1346) (w 0xd0c06f4c938bb2 0x17ba64ac2e505d6 0x258264bc1bb1122 0x18e45104c998c32)))) (q (q (q (w 0x326e53b89448c73 0x18e64ac863912a9 0x1b5264eca2112dd 0x3272207c40f081a) (w 0x72446549d393a6 0x22442f78a1f11c6 0x327e38d8c9c943f 0xb92650c51f120d)) (q (w 0x147c49f4ca3865e 0x6e437581f2994b 0x293c42f85ea83e7 0x32a63a386d4994f) (w 0x32ae14482810c55 0x32b64b189a312d1 0x217c4b0863512cd 0x327e2cb8c9e995f))) (q (q (w 0x122e24584cb08bd 0x1c0a658c84111a1 0x1cf436a4cb390be 0x25c64b88978996b) (w 0x25c447e83051245 0x76008801c92e3 0xb9a0ecc1d904c5 0x18f453349798686)) (q (w 0x32de1ba8cb294cf 0x32e6480830b11d5 0x32ee4748505116d 0x2a421fcc08d07f1) (w 0x18dc4b44a918576 0x843f8463792c6 0x32f663682ea8043 0x242a5c3cb8711d5))))) (q (q (q (q (w 0x18a265fc8e101e6 0x29841754cc18512 0x54c0bf813c9987 0x33143928572998b) (w 0x29dc4a147258032 0x32bc44885ea998f 0x6466285729993 0x1c02662c881005e)) (q (w 0x327c6624ccb995e 0x22041df843f0e4a 0xac465a4725805e 0x1c962bc8724993f) (w 0xff265ac6e91121 0x1d0c5944ccd811a 0x333e63682e68e87 0x3212392c5750e49))) (q (q (w 0x1c045274c858512 0x27546104cd1995e 0x2362669c82518aa 0x4a66ac38106f6) (w 0x3312566c22d159a 0x13d400a4cc58aea 0x61c2ba802f0036 0x1c94662856d1982)) (q (w 0x1c9627e801489eb 0x2252660c33305d1 0x328429a48958e66 0x3ac4524cc5920e) (w 0x336619882e899af 0xbaa666c08b1999 0x37a66dc15b02ba 0x337617582e50666)))) (q (q (q (w 0x1ba66fc51f1285 0x275448c4ce18af6 0xbde17b882499c7 0x18ac31784af0d45) (w 0x18aa672ccab045e 0xba673c22f0d0a 0x1a4427f4ce98aea 0xfd41fb80150b62)) (q (w 0x25f4343801499d7 0x10fc0c389d31956 0x10e421b848b19d6 0x524e9c4f519d2) (w 0x98c64286bb09fe 0x1bc4c78c970d7e 0x15ec09c836b06d2 0x122c21f89d30ae6))) (q (q (w 0x13d46748439086e 0x15e4268845f0bfe 0x29dc62943698aea 0xda44e9c43f0d7f) (w 0x15cc0c3872498a7 0x18bc655897d06d6 0x15fc668436b8872 0xdac21f836918a6)) (q (w 0x98a1b4c4f519d2 0x13fa1b5c28104f6 0xd0417344398b4e 0x2554338895289eb) (w 0x1c1451b8a628e4b 0x324e0e48c9298a7 0x1b5264bcc5312b1 0x7244744cd18556)))))) (q (q (q (q (q (w 0x24341e2891e99d7 0x2cac2a086e099db 0x47a677c2c10b76 0x5de091884902ee) (w 0x212648983d111fd 0x33c634782ab1951 0x30ba679c3d111e5 0x5c62b48999132)) (q (w 0x183c3418628985f 0x215436a445b88b6 0x33de118862a99eb 0x33e648183cb11d9) (w 0x255267dc1d505c9 0x2f1c4704cfd8c8e 0x228a67fc90b12aa 0x20c2680c30b0646))) (q (q (w 0xa0c3174d038dda 0xd544224d058c52 0x2ce059803c9a0f 0x732684c2c111f9) (w 0x5643fd4c7f98fe 0x5360a8814c8ff7 0x1c9a0a8c9c90ff1 0x29f445849c98d0a)) (q (w 0xcc619882e49a17 0x3436475831d124d 0x1e3a007c4af001d 0x98a687c03d007e) (w 0x29bc48742a38546 0x344e28f89449a23 0x345648583c51239 0xbaa5becb7d1229)))) (q (q (q (w 0x34444864d178176 0xcf41724a299452 0xba420a82ea9a23 0x268407e8300882b) (w 0x346653b893c8603 0x245a68dca771275 0x109268ec905078a 0x20c6694d1f8d96)) (q (w 0x235c51a890299a7 0x246266ac70519aa 0xd1c06f4d2194ee 0x2382691c2eb05ca) (w 0x3496464891d1082 0xb9a693c6f705d1 0x1bde37b8d2704ba 0x349e3148d050d45))) (q (q (w 0x2e8a694c68510f1 0x14e23a8c39b0ea2 0x18f448f4ba38176 0x34b61cd8c149a57) (w 0x2b865308ae11985 0x23da697c23506e5 0x23ea698c91d0796 0x19c44b74d3398be)) (q (w 0x33ac4684d3592ce 0x1f6c64987ee99d7 0x8ac0dc47db8fca 0x23e40e4849e8fcb) (w 0x324e4af88e31196 0x34de47c83cb123d 0x3346349873119a1 0xdb269cc63d12a5))))) (q (q (q (q (w 0x93c1b64d3b844e 0x34fe13c836c9a7b 0x25dc18883151181 0x23f41e5892292ef) (w 0xe7411382a29a83 0x23740e488c48547 0x1d341648a709a87 0x351e31e890c9a8b)) (q (w 0xdb26a4c5d912c1 0x275c49d4d4b873e 0x3536155842293af 0x238c49e82931161) (w 0x107a6a7c92f1196 0xd046a8c36d04f2 0x16ac00a4d538736 0xd041724d558b4e))) (q (q (w 0x356606f88449aaf 0x289a53dca7b11a1 0x1c5c4b7456f8ade 0x249a6aeccd51ab7) (w 0x26fc6afc91513aa 0x108c6ae8d5b19b2 0x165c1b4809b08b6 0x14f40bd897d0cde)) (q (w 0x93c129822f08ae 0x15fc4c78c6304a2 0x341400780150b66 0x349a0bdcce90ada) (w 0x16cc4be817b0bea 0x15b4682800f002a 0x1c5c64d417b99d2 0x16cc0bd8597087e)))) (q (q (q (w 0x3c682866f002a 0x3e674856d12fa 0x10fc22f85ff1a35 0x274a0bdc4d10aea) (w 0x3e2ba817b001e 0x1344303857508bd 0x180c31c417b801e 0x15d46aa845f1a0a)) (q (w 0x165c268843f19d2 0x5ee0bd800f0ada 0x256422dca3712a5 0x1b8c2bc817a8adb) (w 0x181c22f400f801e 0xac41cf826282f7 0x1c9c36384fe8c07 0x96414544ff8d22))) (q (q (w 0x1b1e28a84388c73 0x348a4e9c5cd0845 0x27546904c9b94c2 0x2df2662ccc7198a) (w 0x1bcc0504ad395a6 0x287c66340a18dea 0x94466e86ee8de7 0x10fc3798a6106da)) (q (w 0x1bc3b1801906d2 0x182c440845d0af6 0x33242ba84d108be 0x1bc440843f0ec6) (w 0x1bce26885750af6 0x224465387471989 0x329c04d8d26994f 0x4f404581750bae)))))))))) (q (q (q (w 0x1234245843f0de6 0x22042b9801908be 0x15d422e800f0af6 0x1a4c393409b89a2) (w 0x332427f872f002a 0x15cc21f81390ec6 0x26c2bd806f1102 0x15d422e800f090a)) (q (w 0x33121b4c36909a2 0x4f40ba85d70e66 0x15cc2bd809b06d2 0x122c440800f087e) (w 0x117400c845f091a 0x332204dc57509a2 0x10fc2bd806f0ec6 0x134404d817b1102))) (q (w 0x1d1464b43698aea 0x22c0ba8d270bae 0x3c2b9857b027a 0x64246848b1102) (w 0x117c04d817b08ba 0x1b8c1b4857509a2 0x7c5790136 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,139101912670389),(6,118479416074478498493890566),(7,1062977620600905925),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,72543150109230114912059504),(15,5704826902),(16,10201006085),(20,1085497268340744399),(21,1062978720179380399),(22,8523571262),(23,14228693186),(24,106663500726279),(25,76775939702581303783628841),(27,4685972937716472815641),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,954869236425367636),(39,11275534473),(40,13423018121),(41,13423149193),(47,15089778950057228369924),(48,69826371084367),(49,132507057873052),(50,172876403910419723494068121908872589918212),(51,1148547110146531482),(55,13691617436),(62,14942214005766452543494),(63,46734613487686),(64,9445818464107210014927),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,12080996517),(72,9187347844600777834632),(78,1153060609002537121),(79,1080961229026328744),(80,75264487757626819504308384),(87,9334926305739763105938),(89,106663500767381),(91,12215083159),(97,122608164495519),(101,10182836931263069331474),(102,10182981046451145187346),(111,954848893111279762),(112,954862087519248530),(114,382836208453361689),(115,1067456478129332397),(121,1080956278068961333),(125,100065759912082),(126,113261375897751),(127,100066162565266),(132,4464440851152175808532),(146,77378373691270222939275325),(166,9445602264933326889115),(168,98959805005829),(178,8523571222),(179,87052841849187312695705621),(180,1270064574820999191),(182,85232627959588627222331413),(187,4381527892462799515929387417632904),(190,9371810785588482990238),(192,65289410679062857581273236),(200,1297054836638056472),(201,1297071879269629980),(211,864779649745649816),(218,102266259726501),(219,102266125508775),(222,3136239257296285614109),(223,8855504637147750006965),(224,9372022455321329320094),(226,14295203930),(230,10773132750418941878306),(235,94569275629730),(236,584364524697841972512619298978),(237,98967590576290),(241,1324083581899038754),(242,1324087980348203042),(249,77077507286426321207722147),(250,1035927981531652258),(252,2039934),(253,4899495972),(263,338961285152716275955120182048623160598680),(280,1058459173606678686),(285,1053946229137195179),(287,139104127639708),(290,292768064398008357),(329,3136275286093304504345),(330,508966136889843753),(333,11215908654132681343016),(334,1000289404063883448084546781216),(335,11216124835161333678124),(336,11216124835161333661736),(337,8707732500335073534116),(346,864788446912544936),(347,126457663258823),(379,76169927477995412550557817),(381,252231819259592726),(384,7600914343464887763102),(397,292766964684890131),(402,4169292959168036372505),(408,846777347407683748),(412,116559507513384),(425,69824491937865),(429,544969643463712790),(430,1071985916615409820),(437,8707723493685574607012),(446,7181393970),(449,68727060521005),(456,20770729053268071102268319071845089284),(458,1541621604640814286542195166150660),(460,2515206976177037316018260806860804),(463,112163139592379),(469,139101912670395),(484,35737819324447),(489,103915929772194),(490,314474553079723567647203311620),(493,68726054035529),(505,14610172612439680614406),(508,7637816842660053696670),(519,72846562344924367744917689),(522,869294245764432020),(525,9445818464106941358256),(532,113261375897726),(534,130305752391836),(536,4169256928723025199151),(538,3652793136153727483908),(540,8781636581767243186374),(544,1058450378587496602),(546,8389140509),(549,2398355983549021437997),(553,11953868503918762827842),(557,15705358461),(558,116561924366530),(559,116561924391109),(561,252231819058339862),(562,279256166205571091),(563,1468216364308684866),(567,113263121064130),(568,126457260597442),(569,126457663250626),(570,1121502422638174372),(572,1058450378654703789),(573,117572721930475793989894150),(574,292764765661798420),(575,12396716462477425541128),(579,69826572542043),(581,128107333427397),(590,51683154108442),(591,544968543952085028),(612,16980336812),(615,77380144848956865157398689),(621,116558434312338),(627,5503574038),(631,8560262141533687939208),(633,119860459299015),(634,1121502422705283220),(642,34088551882777),(644,1513254010252525640),(645,53881774465043),(654,1139547610761666747),(662,14647124667723489001476),(663,15906349228),(665,46734814511125),(673,427885949964443656),(677,8523571270),(694,16913350886),(695,1004423127118627003),(712,1153060609002741941),(713,16980467905),(731,70730351788226115544768659),(733,69825297080375),(734,139104395944129),(736,633898146676455129762806235297),(745,1058450378654703791),(746,1053958868621434964),(752,58829375422499),(754,490946789235949621),(755,445903097857089556),(764,14942204997467551956996),(769,596758433086051435240213528740),(778,38387416644891793995292722),(779,1139543212715155644),(780,7584178212),(781,90069069184355891866329122),(785,586854611093760847591421329563),(790,8781713157803979694253),(795,9372026982006338330733),(796,71938096881094993976311974),(807,563012081197359145),(810,2515296122368746694291070814126084),(814,139101912703165),(816,864791194214801465),(818,138554573168874),(819,130857655681133),(820,139104395894977),(832,311994441502471184922318077958),(846,1144046262788374758),(847,7181082669),(848,139104396091548),(852,1153060608599883932),(859,1121528812863496361),(863,131957100544068),(867,8892402620649734488262),(868,7527140877968797434009),(891,1121524412468011156),(892,1121528811856863416),(901,9187564034978299257016),(902,508966136890007593),(914,1080992568865448047),(924,76473745636633229967982779),(929,75264524673640661775818925),(932,1747441190875791432),(933,69826370871355),(934,14351864145614343290884),(935,14499438098204019703812),(936,64080189725060445274079378),(937,14647012050793696116740),(938,14794586003383372529668),(939,14942159955973048942596),(940,14794631044877875544068),(941,15089787958356128956422),(944,3252489),(945,1062978718233223341),(946,70125667467947571359850649),(947,14610163604140780027908),(948,14794640053176776130566),(949,138552693104724),(950,16980517051),(951,1062978720179642575),(952,6107603017),(953,252231817850200084),(954,3219749),(955,3219755),(956,869297544769216676),(957,3252501),(959,69826572148783),(960,7584202769),(961,3186971),(962,9408979010357883961504),(967,7121298996997744017558),(970,3219787),(971,3252517),(972,4612068856835065946137),(973,3252549),(975,62129588052009),(976,3318091),(977,17614096474918247351157474233877225490),(980,30789882634260),(985,94569476980901),(987,106663500726277),(988,1582186424452580546205703156662278),(989,106663500726289),(990,88255569576313871021703172),(993,3252551),(995,24483441382610166218039332),(996,15906717868),(997,981891382267494490),(1002,873800593164091450),(1003,1153060609002741948),(1004,3187055),(1005,70729318594896708802592836),(1006,277332120402480537225142599686),(1008,126456857641106),(1009,927837191354384408),(1010,842268249215500451),(1011,900826588974825544),(1012,188186834760201105790816354310),(1013,16040058942),(1014,8892389116999288537254),(1015,1053948976305422442),(1017,210470662604424519479910858758),(1019,69826370871327),(1021,9445602264932790018197),(1023,103366442524829),(1025,1153060609002479789),(1027,7822248249101095469202),(1028,5704925251),(1030,8523726939),(1032,1663350721258835474842090330963972),(1034,1071985916682657962),(1036,1144027566728003710),(1038,2072748),(1039,983045),(1040,279253966913847321),(1042,1135020367473262716),(1044,292766415063523360),(1045,17613853160288775911932482322849480708),(1046,8892402627796626964605),(1047,69826572541994),(1048,873798394140835894),(1049,873803891698974784),(1050,13624737991),(1051,954869784503271508),(1052,130857655943341),(1053,1058466322244468931),(1054,4169256927623446454313),(1055,5503361059),(1056,35738087759913),(1057,62129789821008),(1058,828761848514101396),(1060,9297996782744386895935),(1062,8389533713),(1064,9298240007917838893258),(1066,1071986469458288813),(1067,16712073328),(1068,139102516650171),(1069,981884784526180375),(1070,8389042221),(1071,131957099831405),(1073,7248633924),(1075,8043739782374401204373),(1078,927840490963058740),(1080,927841590474686518),(1082,571992890495279139),(1084,8892402629446632571036),(1086,14351918195407746891782),(1088,14228742341),(1090,69826572542032),(1092,53881573171253),(1094,62128984006692),(1096,15705358435),(1098,9408839395470363599001),(1100,102266796671027),(1102,270248416993779748),(1208,9150449851756030926901),(1209,864791196093849657),(1210,7084396501100978446393),(1211,864791195288543289),(1212,846776247090618516),(1213,65288746528717261354745992),(1214,1071986469458452675),(1215,14462598659850004201478),(1216,499930348655099951),(1217,68726725025845),(1218,69826370822199),(1219,869299194237984922),(1220,11073847394),(1221,486421748863377444),(1222,1071985916682657955),(1223,1062978719374139562),(1224,9445602264933595480221),(1225,14227767350),(1226,9445818463007429746864),(1227,7248453700),(1228,14499483139698522718212),(1229,1582216129875072045039775274549252),(1230,7248076835),(1231,8892402629444485013660),(1232,113261375971486),(1233,7584178244),(1234,279253966913945625),(1235,9999917138),(1236,68726657916981),(1237,1085496718316355754),(1238,1153060608600088769),(1239,62129789820970),(1240,1071985917487964323),(1241,18776927656597554358921924727409786884),(1242,1769969080590188548),(1243,53882177364018),(1244,77378373745326615895974041),(1245,53881774612516),(1246,113262516822174),(1247,864793395251372126),(1248,1153060608667033781),(1249,1148557009039663285),(1250,6107602949),(1251,382851053202612249),(1252,9445881516151193452734),(1253,3252519),(1254,8486186855138373066802),(1255,77380144655277889508679840),(1256,1148524020402397338),(1257,9445674324177035165872),(1258,8389140539),(1259,126458064830484),(1260,9445881516151260438704),(1261,696325),(1262,1139515171880214682),(1263,77380144655278989221634208),(1264,8523751503),(1265,8523497551),(1266,3219739),(1267,10140227016895845920811819837317568344313110331398),(1268,8523472958),(1269,9371950397727291392174),(1270,292768064330965030),(1271,8523489359),(1272,2398342472750273544230),(1273,1736709),(1274,1677910021),(1275,252231819259576340),(1276,1024113),(1277,104466155257917),(1278,58337681405931764070031520),(1279,77380144655278989020307616),(1280,100063678734341),(1281,8389533756),(1282,68727060570171),(1283,7449755727),(1284,69825297129527),(1285,69826370871351),(1286,4095469952427918483488),(1287,128651249950725),(1288,76473450290568017609162921),(1289,1153060609002922172),(1290,5704851492),(1291,1139516820946329748),(1292,9445818455308767592601),(1293,7969862727489610236040),(1294,2693476858882863341588),(1295,8634112153377687183428),(1296,1144042956669296708),(1297,884741),(1298,53881573171235),(1299,112162938249370),(1300,8855491099960185708638),(1301,3187019),(1302,8744810636617775857818),(1303,59380205264969),(1304,8389533803),(1305,104466155413658),(1306,8389140533),(1307,1024107),(1308,292766415130648614),(1309,69826572066863),(1310,46734747541529),(1311,5704687641),(1312,14315015698961427202052),(1313,62129588314185),(1314,544971292999589924),(1315,1139513522209980564),(1316,46733808017433),(1317,265743167897444377),(1318,279253966913970198),(1319,1135039063197188164),(1320,4685765759488022167590),(1321,252231817850200072),(1322,8389484604),(1323,7181344845),(1324,1724210337328127398455371941068804),(1325,12684599403),(1326,2398342472750273544214),(1327,14351940706808008589316),(1328,112162871140533),(1329,8633941019887496151101),(1330,292766415130648598),(1331,68726657818665),(1332,696340),(1333,1148557009375559868),(1334,9445818463005818880111),(1335,69826572542046),(1336,6577365042),(1337,8389484580),(1338,62129588420644),(1339,696388),(1340,5704925257),(1341,76168525300238887999602753),(1342,51682549882905),(1343,6308929558),(1344,918837140670292132),(1345,51682550095951),(1346,252230719546662932),(1347,270246767524913172),(1348,1548413),(1349,1220693),(1350,53881573138485),(1351,1062978718233223331),(1352,292768064599400474),(1353,62129789821002),(1354,8523333663),(1355,270246767524986921),(1356,3136198723250170396697),(1357,76169411041232688092774554),(1358,614082641869839596455638401188),(1359,1139515171880214698),(1360,77380144857966264442167465),(1361,8389091381),(1362,1941629),(1363,7859141737248246145160),(1364,9445602264932790042749),(1365,8523276319),(1366,51681744576537),(1367,131957302050973),(1368,126458804101314),(1369,864791192536989755),(1370,571990141984759834),(1371,97926976263849039387459588),(1372,6863008519275973943350),(1373,1085498367852257482),(1374,8892402627796157341872),(1375,119860995194963),(1376,1080980467190964308),(1377,1144042956669296749),(1378,12684599404),(1379,46734143561769),(1380,8389042205),(1381,67103463531815398217605270),(1382,71335294313361752313847966),(1383,131955623436372),(1384,69826572542014),(1385,9371810782839703068731),(1386,1058450378654703779),(1387,70126184012814281074090120),(1388,1067481766225600674),(1389,70729171056983362311127202),(1390,1071986469458534605),(1391,65289410679062857581273238),(1392,7527127368819182772372),(1393,855787295844130979),(1394,16711843924),(1395,306275564543836180),(1396,752701396169895883961522225160),(1397,4464440855001540362265),(1398,1053942376752324662),(1399,819747501359702073),(1400,959372835851509917),(1401,127004197445778),(1402,4611978784842518552624),(1403,279255616248537126),(1404,819754099503210553),(1405,17047691390),(1406,3136198723250170437657),(1407,17114546266),(1408,17114234932),(1409,17114284090),(1410,17114792056),(1411,5704925261),(1412,2767335909264548052996),(1413,1143997876691984407),(1414,69516112662215539636289564),(1415,12027659984912740048965),(1416,1144034158428504126),(1417,981897980142665818),(1418,77380587593335932133900481),(1419,65288783480752204265234568),(1420,7181320242),(1421,16913473660),(1422,1703910586891928834940339568640004),(1423,15121510078609214046209153087049875460),(1424,77380587624847382743548010),(1425,30789882683409),(1426,6577414194),(1427,21103076649220553042591711637287256068),(1428,77380144857966262831554733),(1429,571989592027619350),(1430,9445854489604351598745),(1431,382851052867067929),(1432,103366643630143),(1433,118779987326922419419004932),(1434,4464621008333893500969),(1435,75264524574546076341141640),(1436,58829979541554),(1437,131405465313438),(1438,69825297080351),(1439,69825297129531),(1440,14351949740946371952644),(1441,68727060471853),(1442,3136320322089578283044),(1443,544967994061987881),(1444,97314363261008),(1445,69826169520175),(1446,99516809379901),(1447,138554371817629),(1448,59378191736873),(1449,959370087072440473),(1450,16912932988),(1451,72845197051658138817970329),(1452,8389140525),(1453,986391685037899923),(1454,490928097672495149),(1455,382838407678042141),(1456,1071986469458256035),(1457,51682751209497),(1458,59379332751396),(1459,1724175665335251888982071854546948),(1460,571992890495377433),(1461,14124447072712326717601454937149063172),(1462,5704687635),(1463,69825095802935),(1464,499930348118155300),(1465,136355146301539),(1466,30789077336081),(1467,4169256925423215099940),(1468,1751954682080706564),(1469,46734747705364),(1470,9371810782839703584831),(1471,59380205002793),(1472,2515206977083842388215272709423108),(1473,9445602264933327044761),(1474,12212095882857438904326),(1475,9372026982009962094644),(1476,128654940856372),(1477,69826572116015),(1478,563016477834649641),(1479,59929088639026),(1480,2039862),(1481,77380144848956864553558189),(1482,6308405267),(1483,68725181661234),(1484,9150512897751291936888),(1485,7600842277073078861864),(1486,14499546182396724600850),(1487,2693476858882863341590),(1488,62129655504975),(1489,81919321194564),(1490,8389091373),(1491,770149625167831090),(1492,1071986469458370735),(1493,12282298408),(1494,3136212235698521317401),(1495,572009384780570632),(1496,68726725025851),(1497,1080970574069645437),(1498,571987942693027887),(1499,292764765661839405),(1500,68726724976693),(1501,12886401088),(1502,1053947873505157184),(1503,1468227909583437895),(1504,34156139193597961244655663),(1505,6308929606),(1506,5704753181),(1507,68727060521013),(1508,1499153),(1509,6308831299),(1510,14647093138680357363778),(1511,382841706615603229),(1512,6107603012),(1513,499930348118155272),(1514,58829375496247),(1515,8389091357),(1516,8389533773),(1517,69826572410959),(1518,14315236413278399889412),(1519,69826572173359),(1520,8781708618464250953776),(1521,138553968263222),(1522,5704917069),(1523,292768064398032925),(1524,571987942693027871),(1525,46734747738185),(1526,69826572312638),(1527,34156213048128250493419567),(1528,6107602964),(1529,869299194237984938),(1530,101553938298221154844344368),(1531,16040583295),(1532,696393),(1533,12175256455500821782597),(1534,4464404833902042333206),(1535,1024077),(1536,571989592027619353),(1537,51682549948447),(1538,69825297268767),(1539,15906349181),(1540,4611978783193183985684),(1541,117269973957713831009583108),(1542,101167217483883),(1543,69825297129503),(1544,11216124833512066236456),(1545,3136198724349883392025),(1546,959372836119945369),(1547,1071986469458370723),(1548,6936804533557734703141),(1549,959366237774971033),(1550,103366442524693),(1551,571989592027619366),(1552,927847088032825408),(1553,126457663045790),(1554,70125113957525223174865049),(1555,1080994766009639021),(1556,1080966173539803194),(1557,8191340768108593004690),(1558,128656686538946),(1559,8707921659766498492563),(1560,9187564030580252786884),(1561,1121528812595126465),(1562,2576143350272564686569056923418630),(1563,1004412131129745566),(1564,70126220762172394527023240),(1565,57430913249700211296395362),(1566,864788446912536744),(1567,5192893617573557357036902855041192),(1568,873787398823288983),(1569,77380144655277889710039200),(1570,9408767325230800994356),(1571,77380144848943669944123561),(1572,8892402629997260972201),(1573,6715425557287482589209),(1574,8080592741425252483229),(1575,129207314768044),(1576,7637866384454172639403),(1577,128655746875517),(1578,927843789497942074),(1579,8707921659766498492578),(1580,1745068),(1581,1139541563380416668),(1582,1135012671898730661),(1583,9372026958915654115383),(1584,1067456477927940244),(1585,14698586284),(1586,2210970833029067331860461986643972),(1587,314470623812424791535372075014),(1588,65893504672012992762839186),(1589,15905824828),(1590,112163139592373),(1591,72846562344937562890952873),(1592,1067457577909444781),(1593,56826302738952798155849876),(1594,1080961229026295973),(1595,4464440851153048338457),(1596,101167217672253),(1597,71335294313373298058428578),(1598,9408924972110560370878),(1599,1541591888941272553707278082113540),(1600,633898146676441610717519790248),(1601,14124589081765086717061592231679492102),(1602,9445818463005819003055),(1603,869298094726373530),(1604,8486488675487036326043),(1605,6936804533563641110676),(1606,72846303896839356083912840),(1607,8892330561406496153753),(1608,72846562340426815028764842),(1609,74962034712087604405026876),(1610,64080005230591513344573586),(1611,1135035764394426554),(1612,1135035757280239652),(1613,616558220159672806966648078482),(1614,1144052859521712196),(1615,76473450493255290950525101),(1616,116560715472954),(1617,869298094457921700),(1618,131955623329875),(1620,8892402629995650359472),(1621,129758144225455),(1622,1144046262451945540),(1623,138554573144173),(1624,9297915686061095739445),(1625,131957099831356),(1626,17114677347),(1627,131957100355709),(1628,9371765743541136859193),(1629,9297969744653746421815),(1630,918840439003709588),(1631,8855473085561542344831),(1632,824258248618221716),(1633,918837140468826260),(1637,138554573144189),(1638,1144028117624897718),(1639,918840439205175444),(1640,9408924974858399916207),(1641,623984046637743305945676791954),(1642,105565599989885),(1643,837753097467387927),(1645,12148048029),(1647,138552693194835),(1648,14698512556),(1649,954868682508107835),(1650,5152326321881675633140641840980141),(1651,9408924974860211806381),(1652,14698455234),(1653,1135006073419169829),(1654,8633941019887630368831),(1655,572011032705695799),(1656,8892393620047616549039),(1657,7822239212209657339963),(1658,77380144857966264643616941),(1659,8781713157804248031390),(1660,7084387493899240202298),(1661,846777897163530409),(1662,131956831395949),(1663,1080990366889836669),(1664,819738703185780789),(1665,1040438177423310902),(1667,614076294640320205283031974036),(1668,1116992771199557683),(1669,8633760831919855648823),(1670,9371810779537410564153),(1671,58640023550306512717234322),(1672,869298094323605668),(1673,139652204838995),(1674,1035933479894769727),(1675,103366241058837),(1676,128657088397380),(1677,15436775492),(1678,7379562422875380580415),(1679,633898146491870578942523408544),(1681,75263454537274165730443410),(1682,1035933479492452411),(1684,9408924974309382127772),(1685,1053947874310463552),(1686,959372836052836505),(1687,1058450378587398298),(1688,1035933479626334271),(1689,9372026958920352137279),(1690,9372081028500267327595),(1691,8633941017688607113279),(1692,128658296512621),(1693,855787295844196525),(1694,855787295844212909),(1695,855787295844212911),(1696,9150449851752474673215),(1697,954862088324022309),(1698,963146972382850174830203944964),(1699,1053944575775580218),(1700,138554169589859),(1701,918840439607877802),(1702,77380144655278989490118816),(1703,579420018833505913784975048760),(1704,77378373754336014912389295),(1705,77380439803184168775884975),(1707,1121502422705283236),(1708,524942193923181557990433161362),(1711,1144019870951653501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460678,get4 s2460678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc22f85ff0d7d 0x25f204dc4d10aea 0x3c674809b0bea 0x5409c8572801f) (w 0x5d612e83bc8137 0xa7a0bdc4ab0029 0x35321b4c87d0f4e 0x15dc670448587be)) (q (w 0x12ae65585d2891b 0x2e6227fc6891751 0xcfc36446f38022 0xe7457187e48d93) (w 0x25f6519848c8fcb 0x1a4436a4ae38276 0x2ea66a0896c9733 0x1c62653c39d18e1))) (q (q (w 0xe7c6434cc58e4a 0x22fc18a88ec998f 0xc8419588a09993 0x214197830099b3) (w 0x23ca180c0831066 0x23c2419c8dd0616 0xf2478c8db0616 0x261447d403d81ee)) (q (w 0x1d2c48c4cdd921e 0x26a448e4ce1920e 0x25644d4c95311c2 0x34861ee836c9a0b) (w 0x28623dfc7bf08a5 0x35063a38d27834a 0x25625fdc4e317f5 0x355651b8d4d8af2)))) (q (q (q (w 0x356e22886510bd5 0x26646aecbc50e09 0x254a6b0c5a512fe 0x11140324d559aaa) (w 0x1ece12887b280cb 0x2ca26b1c22f00dd 0x146c3a3848d0cb6 0x24ec2288d1a9acb)) (q (w 0x14e4587801e9a37 0x9d410081050206 0xf3420287190322 0x35843c687c1051e) (w 0x169428f8d1b1332 0x204c42788870b46 0x11dc5ac893b088a 0xefc0ce8aa88207))) (q (q (w 0x1a1c34487191846 0x1d1c6b2866f0d76 0x24741938102851f 0x9cc0fe4103851e) (w 0x9ce5b8871904d6 0x183c464810312b1 0x358a081c5791aaa 0x1f061b7836d026a)) (q (w 0x15c41b8484f94c2 0x2c3e0088b9a9553 0x1c6c1df8a890f81 0x24725cdcb3f1216) (w 0x15dc4ac8b9b051e 0x355430781030af2 0xa3e117862a8207 0x2e6e04a80970809))))) (q (q (q (q (w 0x1f02081c5750205 0x40c4ab4d1b873e 0x1961e680648207 0x41a30fc63d0c3d) (w 0x7541314107818a 0x35561d182af045e 0x1ba6b0cd310e31 0x56c1764c4d989a)) (q (w 0x21e26b1c06f14c2 0x13fc04d4d6780d6 0x23826b4c4b10052 0x14cc0dd82d705d6) (w 0x14d429d83750176 0x24ec4ac844f0e0a 0xb5e081860b125a 0x180c5ad81cf0fc1))) (q (q (w 0x28d4382891d06ea 0x35544ac88e100da 0x40c16b8c63045e 0x2a3a0e7c5971ad2) (w 0x2a944ac42d78952 0x30820e7c1cf0c07 0xfc4ea8215067a 0x1f5404180870076)) (q (w 0x35ae05a82ea8077 0x273a671cce3120d 0x24726b6c747033a 0x35c64858d6f93aa) (w 0x12bc0088d739ada 0x8a401d8d6b0ae6 0x165c5448263045a 0x250a01dc1d5055e)))) (q (q (q (w 0x526b5c93517f2 0x98c11480291ae6 0x7541578a890076 0x40c30581cf1ad6) (w 0x8a625888388077 0x98e1a481a5084d 0x22ba6b5c51f11b9 0x35ce49d88e1147e)) (q (w 0x1d1c382837504c6 0xec4ac82af19aa 0x238201dc1cf0206 0xea6bac90b1546) (w 0x1d1c4e7403b8aea 0x33de3448cf69aef 0x74466d81d11929 0x1c1408183750fc2))) (q (q (w 0x31ee00d8c7a992b 0x56c66d820d05cd 0xdd461784a900de 0xec63d8c950e0a) (w 0x4a106c103039e 0x35d2617c02919ee 0x318c4ac81cf041a 0x1c044ac403b8076)) (q (w 0xee301803a839f 0x1d7c3e8804708fd 0x180e517892c841b 0xee4ac803b08b5) (w 0x29623e8c65b1aa9 0x296629d85350192 0x213a631c65b0919 0x1c6c33783bf1ace)))))) (q (q (q (q (q (w 0xec08187d10e2e 0x1d1c636841e98f7 0x15dc64ac2b3067a 0x1c6c1df8d1519ef) (w 0x31ee63d803b0206 0xf6e1ed86db17d5 0x19fc27484df00fd 0x9dc1ed8a410fb2)) (q (w 0x217456487170e36 0x24b449d895911c2 0x1a9c63d88871026 0x184401d81030c16) (w 0x100201dc56d0aea 0xea081c377063a 0x75410a403b8af2 0x5c06f456d867a))) (q (q (w 0x2d165a286e0910f 0x31ee1cf83df0845 0x18b603186890c59 0x1ba6aac51f11e5) (w 0x35b44de81a30ada 0xacc2bb8cf71aee 0xaac34485c099ef 0x359e129835c8b83)) (q (w 0x256a6b6c28106dd 0x196416b403b8076 0x35e655188ea85af 0x2562055c0ab0199) (w 0x35f64aa8d7b93f2 0x27e44aa403b8076 0x33ee67d806e9aff 0x602168c2d10bdd)))) (q (q (q (w 0x15641a180d70342 0xee2bc803a8343 0x23826c0c74b1215 0x23b26c1c91d063a) (w 0x2ace55989031416 0x361612e82590429 0x1c426c3c13b010d 0x2d6a6c4c5830756)) (q (w 0x161411f4d8b845e 0x58e0b181909b1b 0xbaa6c7c64914b1 0x123412982511516) (w 0x8bc67189429b23 0x15e4315848d1b22 0x84c67b4ce38d0a 0x35940da860f05ca))) (q (q (w 0x18ac67183e318da 0x1c9c63180291956 0x1a142d4872f0aee 0x16cc39341b58076) (w 0x2ec448e421387da 0x25e606b897899c7 0xcf44e7815505cd 0x6d62ba81b482ab)) (q (w 0x1a14397851b19e9 0x29aa307c03b0c1e 0x1a43428c5b04a6 0x183e307848c98b7) (w 0x308266accd512b1 0x33d64368825146a 0x339c01482f71a51 0xa61fa83f7185e))))) (q (q (q (q (w 0x16c42d984ff19e9 0x1a1439780290e4e 0x1322014c1b50076 0xec01482f798b6) (w 0xf8c2d487268053 0xec34280290e62 0xa40da8cd48053 0x2e9a17bc03b05ee)) (q (w 0x18ac62a88250702 0x22641df83eb188a 0x16a44ec86eb0e4e 0x15e434287310426) (w 0x183c01482f70566 0x212014c1b50076 0xa20dac3f5131a 0xd24212402998c6))) (q (q (w 0xec3948c9685ef 0x18f467143818052 0x2564014890b12a6 0x2264538893a8b63) (w 0x224426488030dd6 0xe042d8857f0052 0x28dc4ac43818076 0x24bc2278d188b63)) (q (w 0xa4682460f927a 0xec39485b093b3 0x29aa5d3c02912a6 0x276426486630752) (w 0x254a01dc03b0702 0x200c26440298052 0xa45d3803b0b62 0x256451b80288077)))) (q (q (q (w 0xa64ab803b0b7a 0xee1fb8ae30105 0x259a1c0c0291af9 0x4c5d945b19932) (w 0x10724ecc0150022 0xcf46674a6b855a 0x2ece078835a974f 0x30a4323837b1241)) (q (w 0x482617c7010e0a 0xeea622c1790306 0x21421aec35d04a6 0x2a9465543bb895e) (w 0x316e257883898ab 0x13ec27b843d010d 0x99c0b087a2887b 0xe023d1c4010806))) (q (q (w 0x22c1fc43818af2 0x325e538891887f3 0x32664838ca10a6d 0x333e48f831111f1) (w 0x239a66ac6191241 0x33cc4834ce3860e 0x287e2278a1e99cf 0x26ea431c44f10c5)) (q (w 0x1082679c2e50376 0x156c0908b170306 0x60c68f4cf5834a 0x156c09085d7162e) (w 0x1824029834d034a 0x5da67bc7410c0e 0x5de06d83470aaa 0x181c2aacbf91259))))))) (q (q (q (q (q (q (w 0x27321c0c93b0702 0x242c16088af0626 0x347e692890a9a33 0x32721c0c5750701) (w 0x32764a28937089e 0x34964a2844f126d 0x72422c0b31089 0x2fe449b401d8026)) (q (w 0x13543364d29928a 0x24fc22789309acb 0xe046be4d918bd6 0x18d447143818af2) (w 0xebe1d787fe9b27 0x1ffe26a84cd0db1 0x35be4858d6f12b1 0x365605a814f01bd))) (q (q (w 0xf04160830f1349 0x247445788f71b2f 0xe043a086fd0ab6 0x17442124d998dce) (w 0x7d414382850dae 0xacc10e821f0366 0x256c1e88d188ba3 0x1442e888c911ee)) (q (w 0x1bf4371855b0aae 0x133a68cc3810e82 0xf4c0ed842704be 0xacc10e821f0366) (w 0x36643738d18899f 0xa4e18f82929a33 0x1a9218fcd191215 0x346636c86d70cb6)))) (q (q (q (w 0x69c0458089041e 0x146c2eb8157091a 0x10dc67441578e82 0x286408b8b37092e) (w 0x256a08bc7410a36 0xd3c68f41a78dc6 0xb044d288af068e 0xc0c48e88f70782)) (q (w 0x83e373890b063e 0x232445782931259 0xd2c1a689a591c2 0x24ec1078c330682) (w 0x281448e420f863e 0xc7e485820f12aa 0x256c1a0834b197d 0xe042ab86e30dfa))) (q (q (w 0x156c5964a198e8a 0x28642aa4b2d8e8a 0x83e49d820f063e 0x155c37e811702ad) (w 0x83c4ac41178e82 0x83e1a786fc82af 0xc7e2ad83470df9 0x297a107c55b041d)) (q (w 0x1d2c49043478a56 0x2244370434f921e 0x55e2bc81568a57 0x286604a8097080d) (w 0x14ba52fc3491849 0x234628452f84c2 0x30961978a16966f 0x2fea4b8c2cb12e1))))) (q (q (q (q (w 0xd5c5694bfb8972 0x30c628d8c3095a7 0x15b2628c663193d 0x1a6c0da456d855a) (w 0x18b6034862c836b 0x2b8258ac7471629 0x21c1804ae180da 0x327e1ef8d528603)) (q (w 0x188a2e0c5c30b81 0x1c3c39c45c38c4a 0x1c3e1ef8d508c47 0x2cb21b4c09706d1) (w 0x288c3de473999ee 0xce38980328f7b 0x3255bca23156d 0x1d1c267400d812e))) (q (q (w 0x279e27589e6899f 0x200e39d88031039 0x147265fc5210ad1 0x32429b451d8c46) (w 0x33a60ab89568c47 0x1d962ac851b0ec9 0x20da67bc6090da1 0x4c3f34d518026)) (q (w 0x35423f3c011002a 0x1c2a6a8c011002a 0x33da2aec34d0aba 0x191c4b4470b8552) (w 0xd2c26786b699ef 0xaac1f287fa899f 0x48407b80fd01c2 0x18240298b170246)))) (q (q (q (w 0x6941a6855b0aba 0xd4207bc745165a 0x1bf21a8c6fd0dce 0x2c5a3fdc34b0c1a) (w 0x18c6544d538ab6 0x366e15c8a709b33 0x8cc0da84b10c61 0x12c404d41b58d36)) (q (w 0x2242d9803b0137 0x19a01dc1391a5e 0xea033c1b50276 0xa44357403b87ee) (w 0x16ce09a8372836b 0x36761e382910809 0x32426cfca330471 0x24ea6d0c6890466))) (q (q (w 0xb5c5304da394d2 0x1a1c009813906e2 0xb5e11a8da11922 0x29ee4928a7b12cd) (w 0xdb238ec3bf0e39 0x36346c44c918f66 0xef613083bc9b13 0x363647c863511f5)) (q (w 0x2392526c3051499 0xc3445d4d939b26 0x30b42b94305860a 0x369631e88e2985b) (w 0xdc254bc2b9152d 0xc2454c4d6d9ada 0x214c445899a9533 0x22c04d499b902e)))))) (q (q (q (q (q (w 0x34bc041409b8112 0x369e04d813915c6 0x3394117852f06e1 0x289c4ac8ccb1b53) (w 0x15e409c8577091a 0x36ae4c188e09997 0x214441d843d056d 0x1f84258857708be)) (q (w 0x12342978762887b 0x15c4317445f8962 0x36b63e08a270a5e 0x33946d485c310a1) (w 0x8bc6d681c107f6 0x33122e1c577091a 0x170c64e8daf9a62 0x170e2bc8ccb0dce))) (q (q (w 0x12346c58ad50879 0x19bc38c895a887b 0xf7c61183bf0776 0x15dc1cf843d07c2) (w 0x180a1ddc5c30af2 0x24ec1dd8891195e 0x1cdc6c443bb8af2 0x1d141a68cf4887b)) (q (w 0xd340d28d528b87 0xeee1dd81568c07 0x21c43f18b6910d9 0x1b5a40ccc211032) (w 0x65c54d4c9d84f6 0x1db457180fb0312 0x1d04304820f0dce 0x1c640fc4a9b8272)))) (q (q (q (w 0xabc665c6d10cde 0xefc3a08609091a 0x235254dc3bb1536 0x33d647f88ef146a) (w 0x2a6e1dd8c631535 0x1b4412a83bd06e1 0x1d042bd848d055e 0x1a9409c86090eda)) (q (w 0x2a6e1dd808b1536 0x265412a83bd06d9 0x20642bd848d055e 0x1b9c3b68a9b07f6) (w 0xeec3a08609041e 0x17141578d189033 0x123254dc08b091a 0x2b8c4038d5383aa))) (q (q (w 0xd1437e8a9b07f6 0x182410786e71032 0x5d2403c3bb0e82 0xdcc1b68219026a) (w 0x22404682831676 0x1bc1de8d3a82eb 0x1c2c20d8a27026a 0x5d6154860902ea)) (q (w 0x182410780510eda 0x20661dd88070e82 0x86454dc25f0919 0x20640e0817d0e16) (w 0x182410780510dce 0x201c15480890e82 0x354c10f417d8776 0x201c154817d068a))))) (q (q (q (q (w 0x1d04304820f00a2 0x1d040ba417d8776 0x28d445041758eda 0x33d465d891d16c6) (w 0x250c4c188dc8433 0x1c2c31982191232 0x1440ba83bf0382 0x165c2d385ab1846)) (q (w 0x1b9c304820f02fa 0x5d61dd876d0e82 0x8742df82870dad 0xaa40ba83450dfa) (w 0x5f42d385ab1846 0x1d04304820f00a2 0x322451341758776 0x5f6640841b0a2a))) (q (q (w 0x8660458da70d49 0x2654246852f18e1 0x5f60be82191846 0xad4127825906d9) (w 0x332a0bec17d050f 0x16dc6c5806304b2 0x15dc2bd848d01c2 0x22c0cd81830236)) (q (w 0x1b9c0be83bf07f6 0x14c1dd87410ab6 0xa4c43645bf82ea 0x1f8c58787e71aa2) (w 0x234414988b68e17 0xa4e4a1893511d2 0x1a94313825906e1 0x12342e28c811a32)))) (q (q (q (w 0xfec04581390ae6 0x16fc1a886e702fa 0x5f60ba83bb0e82 0x19ac5a7825f1a45) (w 0x106c3688a61109e 0x123406f8ae08b7f 0x308c4ca8687169e 0x2b8c14385bf0432)) (q (w 0x5f418f81750eda 0x123206fc3bb0e82 0x29841b88c3f04aa 0x362a2dfcc810a32) (w 0x20c2bb848d14c2 0x16fc352809b05ae 0x37c1fd808b0272 0xeec3a0817d0dce))) (q (q (w 0x16ac611409b82ea 0x4e44be40df8b4e 0x4c23886c682fb 0x10b656c842d0036) (w 0x318c5a783bd06da 0x308a238c7410daa 0x2a5a238c4710a2a 0x23ac469838b060a)) (q (w 0x34da182c9271202 0xa1c23845bf8c7a 0xeec3b6817502fa 0x24b450f893a88e3) (w 0x8644ac8c230d0e 0x1db40ba80df08e2 0x269449d44718776 0x189e3a085d70ab6)))))))) (q (q (q (q (q (q (q (w 0x24ec070811b1349 0x12342e2828f0b6e 0x14c28c86c10af6 0xfec0bc81830116) (w 0x37c04d86e708e2 0x5e431381750776 0x5d406f86e707f6 0x175a147c4710776)) (q (w 0x1b9c1fd81790dea 0x1d04238828f0d72 0xa3e1dd80df0136 0xfec15a8d8b0105) (w 0x298442786d51ad2 0x11c616b857718c6 0x16dc64d81d31ab1 0x15ec246855b0df6))) (q (q (w 0x5f40bc85d70aee 0x326a313c7410116 0x15ec24686b984be 0x2b8c14386d50aee) (w 0x1d04238862707f6 0x8bc2db8d22850f 0xdc42bd848d0f66 0x14546118a610272)) (q (w 0x37c04d82870a32 0xeec0ba828f0dce 0x20c6c5848c850f 0xb5c2bb883b14c2) (w 0x3c04582b70d4a 0x324464d400f8d6a 0x2b8c2bb857b14c2 0xa1c00783fb08e3)))) (q (q (q (w 0x37c04d828f0dce 0xef2007c1750776 0xa94246409b826a 0x21206fc7410dae) (w 0xd42143c98d1076 0x17342e280e10236 0x1d0457180ff0af6 0x37e06f86e70112)) (q (w 0x18cc147cdab1239 0x37c13d86d106a3 0xeec3b6874112b2 0x37e007817500a6) (w 0xa9436a852f06d9 0xa963a0848d044e 0xa9424582871a09 0xadc1dd876d15c6))) (q (q (w 0xa1e06f800f011a 0x26a215bc3511909 0x256415b86c10c56 0x1d0406f82870502) (w 0x37e00783bb0eda 0x8cc31585b300c5 0xade1198814850f 0x1b9c4ac8d610609)) (q (w 0xeec3b680df0cde 0x1ecc69140df82ea 0xdbc1b681350276 0x298428c82a4860b) (w 0x1a435c42a5860a 0x1b445308c4d16b6 0x2a6c69143058836 0x2d3c140852f16b6))))) (q (q (q (q (w 0x1d041528da1190a 0x1db400780df02ea 0x26ec49d43518776 0xdac0dd8891125a) (w 0x14643608a61189a 0xa041828da106a2 0x37c00782a504f6 0x5d61dd874102ea)) (q (w 0xa241b6857714c1 0x3c06f81750506 0xd2c2e886b6801f 0x83c02840df8e82) (w 0x5d63a08609099e 0x83e2d385ab0e15 0x1b5c152c2b10919 0x15dc68d43058a2a))) (q (q (w 0x1ce42d586028697 0x14543a1848c86a3 0x10b42bb8d4a86d7 0x2b2c385836b169e) (w 0xd441078ae301f6 0x5d402986e70696 0x3ee1dd876d001e 0x107c1818c3b1a9d)) (q (w 0xa944ca86330a5e 0x1c2c34388910cde 0x14c1a8820f0432 0x3c3a081750dce) (w 0x187a152c3bb01f6 0x353c1b682211122 0x15dc1cf841f0606 0x1c2c34382a50d76)))) (q (q (q (w 0x25641a8820f0432 0x19bc0ba80530dce 0x1db4007874101f6 0x287c49640fb8776) (w 0x866110828a841f 0x24ec1498287041d 0x23404480f70eda 0xeec00780fb02ea)) (q (w 0xa1c344820e850f 0x3dc0ba82931276 0x3c07d808d0112 0xdaa07bc3bb0eda) (w 0x24ec107868718c6 0x14c4ac83510e16 0xf841ee83df02ea 0x3c1dd876d01ee))) (q (q (w 0x10840d28d9481ef 0x14a07dc39b130e 0x5d659685c30c12 0xdc43d9860901bd) (w 0xf740ba80511b2a 0xe6c1a082e701f6 0x1d0400780f708ea 0x369a007c1570776)) (q (w 0x15dc3e040df8b56 0x26c54740f788be 0x3dc3f08ad51a5e 0x37c61184af15c6) (w 0x5ec21c409b8af2 0x25ba06fc51108d2 0x32bc6d780f78e02 0x26e2bc86e70136)))))) (q (q (q (q (q (w 0x331411985771b59 0x26c373895b1a62 0x8bc33387008137 0xfec04586a3091a) (w 0xa3c3198caa81f7 0x1b9c21e895901f6 0x33144ad40fb8136 0x26c1df80fb02eb)) (q (w 0x3ee2bb884e8137 0x25bc49283cb198a 0xd1437e873711ee 0x258a0bdc5570c1a) (w 0x3ec6d7820f981a 0x3c1a286e702f6 0x3394246417b8136 0x4e46d4848c850f))) (q (q (w 0x12a4336428f87f6 0xa0410b863103aa 0xa3c144827b050a 0x33144b74281850e) (w 0xa14662820e850b 0x1cdc0bd83bf0502 0x183437383450dfa 0x5ee04d800f0aae)) (q (w 0x5ee0bd84710135 0x19b40348d8b0d71 0x10f4143857714c2 0x26c0bd83bf02ea) (w 0x45c2bb856e8137 0x5d6007809b0c0e 0x16ac0e08c9d07f5 0x1b9c28d8175022e)))) (q (q (q (w 0x3c04d86070e82 0x308a08bc34b0137 0x1f9415187e101be 0x4e409a808f00de) (w 0x15dc1cf8a2706da 0x45c332869d15c6 0x23e04d800f0a3a 0x14442eb81a51ae5)) (q (w 0xf841ef8c230b4e 0x1d140078557011e 0x36541b8408f8136 0x109c17387b3034a) (w 0xe6c1a08c9f18ea 0x155c3fd808f08ea 0x30cc04d8745001e 0x1b8c0ab800f0136))) (q (q (w 0x23e338893c801f 0xdc204dc6711525 0x290c46d40df8456 0x45e47288dd11c6) (w 0x55e117865b0c55 0x5d62278a3f1151 0x24da047c08f127d 0x25144b489631486)) (q (w 0x83e6cf837282f7 0xa0649283cb11fd 0x330c1d1825106e1 0x257c31e896a850b) (w 0x23a45bf88d0850f 0xabc0ea821e851f 0xa9637489588547 0x308a1a2c72d1359))))) (q (q (q (q (w 0xec37943518076 0xfac34d87268077 0xdce3718b0486d7 0x4f21ddc3f51a75) (w 0x4f603584a50106 0x22821dec34915bd 0x239a216cd011896 0x30aa21cc97112e6)) (q (w 0x318221ec08b095e 0x2c8c434445f8a5e 0x9e4315446990d6 0x176444444718d86) (w 0x86614682188917 0x129649e8a551285 0x133e481888911b1 0x26cc4cc83790801))) (q (q (w 0x3bc40843799736 0x15be1608b968a3b 0x210a2d9c44f1265 0xd400f45b78ce6) (w 0xf0447c45c38072 0x147c5ea45c5921a 0x1d3407784e68ba3 0x2f944d9460d90fa)) (q (w 0x1e044ed86af0d5a 0x6ec4d38a468c3f 0x1aba313c51f0c32 0x8e231dc2970c76) (w 0x3bc231423984a2 0x1d9c52087530c1a 0x18362ec8d9a84a3 0x199e47d830b11c9)))) (q (q (q (w 0x6ce52f81b303e9 0x8da336c7311391 0x316c318843d002e 0x10f634c8237895e) (w 0x12d2318cacf1285 0x30b46158011027a 0x66417b413d8022 0xa9639582a485ef)) (q (w 0x12341dd82270c71 0x32dc1b6422787ea 0x1cbc1fa822704fe 0x1ccc6b78721054a) (w 0x2482113c6e90e56 0x353213fc90f13aa 0x1a4c65942a58dd2 0x1c9c141836d06ea))) (q (q (w 0x89c15285a907ea 0x242c2e888f6844f 0x15d411382839276 0x1bac37489530dd2) (w 0x5f61fb817c844f 0xa9225ac1910809 0x1ba439789551462 0x1ab22e8c6e912a6)) (q (w 0x1fba31ccba11506 0x1a4e00a80110026 0x1b3c36b825b0919 0x255401485150d22) (w 0x28c4374817d1846 0xa611382a50ba2 0xe6c3a8823906d9 0xa4374895282fb))))))) (q (q (q (q (q (q (w 0x1bac2ba82828053 0x1ba44a980290dd2 0x19c37483508053 0x23bc50288ec844f) (w 0xa0e2608a768473 0xd8c0d780ad0f45 0x27c452e844506c2 0x242c1bd83c10706)) (q (w 0xb0448540ad8622 0x256411c891d015a 0x89c2af80ad8c22 0x259a11cc7330e56) (w 0x89c374823904fe 0x1cac399872f0052 0x7600a801c8473 0x361a11cc6eb0471))) (q (q (w 0x26c424685730452 0x8a625786990b52 0x23411485a90879 0x308a11cc0290472) (w 0x1bac056836b0426 0x157c37482270af2 0x36540c442138b52 0xcfc0f9898f0166)) (q (w 0x95c127825b082a 0x31b42118421055a 0x6741b586e90aea 0x33fa0c4c5a9091a) (w 0x1c8c61181890d4e 0x2b42bb836b0426 0x1bac113855f054a 0x8e42bc85a90dd2)))) (q (q (q (w 0x98421140ad8052 0x2154368418984b6 0x1a1424681f38cb6 0x2b4374838112aa) (w 0x8da056c0290472 0x84e04686990452 0x2b601485a9015a 0x2b401480670075)) (q (w 0x19e18788b48077 0x1ba42ba803b19d1 0x16a40148213015a 0x29bc4b040298dc6) (w 0x250201dc96712de 0x136430e40ad8b66 0x89e1ec8bb28427 0x165c01485790075))) (q (q (w 0x8a63f985388077 0x2a0406e825f00dd 0x1634005423785ce 0x13c427e85d68473) (w 0xafc05e82dc84ff 0x27e44b440bd8646 0xc3e2ac8180854b 0xc3a1a8c01901fd)) (q (w 0x86a187c349034a 0x1ba0e8c1d103ce 0x132c1b5cc6d1916 0x60424b8495033e) (w 0x124a1c0c349009a 0x87221ec46d0a1a 0x1ba249c1ed054e 0x132c26ccc6d14d6))))) (q (q (q (q (w 0x11ac06b8497092a 0x60c0cc80830302 0x13461c855901ea 0x2bca07ac6050692) (w 0x3f42368381019e 0x134302849301ea 0xba07ac5590692 0x133424843818036)) (q (w 0x60c26c83810997 0x2cc22a84ca8703 0x2ce0c184d90702 0x11841c0c01f1275) (w 0x60406b80b308ab 0x38c1a4804d0332 0x2c5a059c0f50ab2 0xd2402680b3034a))) (q (q (w 0x13445d340b38ab2 0x2cc265c0db0a7e 0x156426540b38ab2 0x38c22a84908997) (w 0x1342ac84cb01ea 0x3f41f284d888ab 0x275a07ec5110a2e 0x43c07e8455087e)) (q (w 0x132c18780bb01ae 0x3d41a480b301f2 0x3d62b6806e8167 0x286a07ec19f0301) (w 0x872059c0b3009a 0x43e1a4804d0366 0x76a059c5590165 0xd246468a5f03d2)))) (q (q (q (w 0x67e02680b30566 0x9740d9c747084d 0x297c4d08199033e 0xd2424982b3191a) (w 0x344c29c419f809a 0xea440e430f928a 0xae44db43a98e22 0x1226244805288ab)) (q (w 0x302a265c65f1039 0x30244b744d98c92 0x13c649388eb1202 0x1c1425d814518c9) (w 0x147c55f456d8e02 0x23d41e5891a8b53 0x174622789348b67 0x18764a7863d1291))) (q (q (w 0xbf232fcac312dd 0x23fa17ecaf719ae 0x2b4c67c469995da 0x5fc0e0469b96fa) (w 0x23fa0e0c37106da 0x16a234ec8ef1572 0x482351cd130052 0x138c2504121830a)) (q (w 0x29c65f849d0d6b 0x2a45cb4005800a 0xb3c5bc86e08d73 0x1d643be86b90196) (w 0x9340a584c11482 0x148438287010a6a 0x220c014889a859f 0x1aee37588f48d73)))))) (q (q (q (q (q (w 0x155e3a285570ff5 0x1ce4301808b0141 0x2863738b2d034a 0x308a360c0c50a6d) (w 0x177c37046c78dda 0x150428e45298a52 0x177e39e8a128a3b 0x21c237ac6e51845)) (q (w 0x9dc687897f1666 0x1c5c0b283bf02de 0x1edc01889e3005a 0x4c00a80110f76) (w 0x1fb237dc59b0a4e 0x28dc34946fd8c02 0x1044d089d90dfa 0x209400980150022))) (q (q (w 0x308c37d87cb0af2 0x1bee00980150022 0x1c2e159860b1579 0x125a37dc6fb0851) (w 0x20c2390c51b0c16 0x1fac2fd46c78d8e 0x4402089a10c02 0x1f2a391c013002a)) (q (w 0xf2c39bc02d0af2 0x5400980111842 0x1c8c61147398df6 0x5439c86c68e47) (w 0x1b1a39cc0130022 0x4c00886c78796 0x1d0e37d8c21002a 0x1d0c56887230039)))) (q (q (q (w 0x334c07d87ca8e47 0x308c37683fb005a 0x540088a3510da 0x1bec61087130026) (w 0x1c8c3498739104a 0x151421784a08e47 0x1516293859b0ac2 0x4c00886c70e45)) (q (w 0x10a437d8c21002a 0x1a41d28ada8d8f 0x44436820f027e 0x132c1d4420f8026) (w 0x1cac11c8710874b 0x1bee1e58d028997 0x4c00a8c230e6e 0x164c61047238022))) (q (q (w 0x19a441b47378e46 0x17fc3f387db089e 0x1cdc3498671003a 0x1044d0866f0bf6) (w 0x30840578c230d8e 0x4400a80130e46 0x18cc30b801c8083 0x21b42ec8b7f0f3e)) (q (w 0x4400a8013015e 0x1f541d086c7161e 0x2bc43687190066 0x5400987231842) (w 0x1b1c58786f50022 0x9345c0401d8082 0x10616e82d90296 0x308400e85930d25))))) (q (q (q (q (w 0x2f74633401d8e46 0xc54160898110fa 0x1bb409e88710c22 0x165c2cd85a50f96) (w 0xc438c89e90e36 0x1b1c58787bb0f6e 0x1bcc00e88251846 0x4400987d50dea)) (q (w 0xc0441840af802a 0xefc01983d110da 0x4c00887d5015e 0x1bd43638b0f002a) (w 0x185e117848c827b 0x1ac07586c90fc5 0x185c589813f02ca 0x1b26008886d045e))) (q (q (w 0x83c09a857502f9 0xe6c4c3836d0d92 0xc044388c21027a 0x54008886d077e) (w 0x28dc412417d8026 0x2aa441c420f803a 0x1a4c1cd848d0c2e 0x19bc01687cb041e)) (q (w 0x44436817d0e32 0x4f46108013002a 0x13ac28e835a82fb 0x1eec3db80310e2a) (w 0x89c00a80130022 0x2c3c19082b91302 0xc0637a86f30d8e 0x13a45a28aad0199)))) (q (q (q (w 0x2e544bf877b16f2 0xb744cc8a410ece 0x2ffc42e81c91592 0x89c15c89810602) (w 0x1edc01886ed10e2 0x4c00a80110f76 0x5f4190801d104a 0x1b1c58786f50de6)) (q (w 0xd2c3e540319846 0x540098011101a 0x1c641df813d1842 0x190c38040318062) (w 0xc45338692819b 0x20943638b0f02fa 0xfec07d4031803a 0x1f2c10786930dda))) (q (q (w 0x1c6c057886d0b36 0xc41ff86fb146a 0x54008801d104a 0x10a43898c230026) (w 0x4e31a892e8023 0x561d38c69153d 0x23ca00ec4d50e21 0x1bb447a40318dda)) (q (w 0x3ee2938564815f 0x1aa209ec08d07f5 0x1aac203417d8b1e 0x36c37b8c58841f) (w 0xd244ef4301863e 0x1c5c13b871a863f 0xb640a58b1c8697 0xe0e180030f52))))))))) (q (q (q (q (q (q (q (q (w 0x101e2ac804d0e41 0x10a62dd85411655 0x147639f865d0841 0x4230bc59b129d) (w 0xef2347c68f0d1a 0x13ca349c1a50ab2 0xf8421146ab989e 0x195c07b46c7873e)) (q (w 0x180436886c98c66 0x28d447546f38d06 0x18a436784c31502 0x22e237ac96f0d06) (w 0x2ec07180eb0232 0x240447584f105f6 0x18c0cb8d6305f7 0x2bd448a86f50cb2))) (q (q (w 0x249c18881dd12de 0x20744b6828d1202 0x180410382050412 0x1bb437982b3055e) (w 0x196428c86ce832f 0x1aac364862889e3 0x180427881970dfa 0x65e37982af0d06)) (q (w 0x4428a86c90d9d 0x1a0c37982a9032e 0x4cc51341978c02 0x13cc25686fd007e) (w 0x1ac341898d0c52 0x443b786ed07f6 0x2bd448a46c98552 0xc444b786c90de7)))) (q (q (q (w 0xa343768901124e 0x1bb437989008d93 0x1bf2379c28d124e 0xefc51346ab8d56) (w 0x81454088eb13da 0x18a435581dd040e 0x1ac36486f30262 0x249c188896f0d06)) (q (w 0x1aae15786ed1202 0x2ec06a8bf11289 0x249c18882fb05d2 0x1522174c1dd1202) (w 0x149c24c85591616 0xfa17dc46108de 0x82431484a705d2 0x1bb40f48207040a))) (q (q (w 0x1aac43c895100de 0x2c2a01fc2af0d06 0x11bc17d8549009a 0x18a426284a70a4e) (w 0x22c01f86fd08c2 0x1bc37689010c02 0x1a0c355887912a2 0x2b74008403f855e)) (q (w 0x1a0c355806f007e 0x1b0c2e782a9055e 0xfe3a3873b0d9a 0x25bc30086831059) (w 0x25b40cb873b007e 0x25146928bd0807f 0x65c2e5803e840b 0x1b4c2618628807f))))) (q (q (q (q (w 0x25e20cbc6830cb2 0x16ea035c06b0016 0x21400842078b36 0x31b467d4085810e) (w 0x64a043c33d15e2 0x3ac0b241938f16 0x20e04180848553 0x2f52042c67112c9)) (q (w 0x135404342e98a4e 0x23ec18b88b285f7 0x22e418b8900898b 0x97c26a806e8b9f) (w 0x1aae50b82e501a6 0xcf417382fb09b5 0xec419e86ab0762 0xcf41d881be89b7))) (q (q (w 0x1cf40aa86a0837f 0x1ac11f41558762 0x1ae26d8155037e 0xdb20aac3e10021) (w 0x97c6b241bf87c2 0x25a226dc06b1a22 0x97c0eb46ab99ba 0x1b262e587108d87)) (q (w 0x7c411886970515 0x8d41b841f18022 0xa2e15c8a988463 0xdbc653815300dd) (w 0xfdc1fa801082a7 0x1b3655787108d2f 0xdc41b6817f07f5 0x11061f7844082ff)))) (q (q (q (w 0x111e3a784471331 0x2d9a09ec08b0279 0x1ea417082bf0712 0x4223ec47d05ba) (w 0x42343c6870d12 0x4227cc4f9030a 0x9ec04f46898b5e 0x1a22379c421084e)) (q (w 0x34c04145ad8b5a 0x35c19982e681a7 0xee61dc86cc8d13 0x2b42093c12706c5) (w 0x1b36498892f1a3a 0x1bd640e83b31885 0x107469e8d3f013d 0x1bde5d58af8813f))) (q (q (w 0x54e26a852f02a5 0x1b3a37dc63d1195 0x1092390c6d30832 0x2072391c2ab07d6) (w 0x6940d9473784b6 0x1f42d08bfa8367 0x138c11187a50f42 0x2d40a780148e73)) (q (w 0x561d38a4706e2 0x1c7c0a7c59b128d 0x1b44337857903f2 0x19741d582590d36) (w 0x1cd4388815d00de 0x163437386e50dc6 0x245415d88ea82bb 0x195c33187c883f3)))))) (q (q (q (q (q (w 0x20a0aec15d04b3 0xf1448440b98172 0x22435243ab9236 0x21643eb46a58116) (w 0x15fc007471f8e6a 0x234a2bfc15d0bfa 0x182468f47439082 0x1552304c15d0bfa)) (q (w 0x181e0ae86070bfa 0x1d460ae85fd1276 0x18263a8871f0c11 0x14aa38fcce71289) (w 0x17f415c86090b26 0x149c4a3460982ba 0x15fe0ae85fd0afe 0x1d4646385211189))) (q (q (w 0x197204ec09d084d 0x172437a478b8b1a 0x1e8653c88da8b93 0x23da3d4c9c7113d) (w 0x5742fe88e10c12 0x164449d457f8afe 0x5742fe87350afe 0x22b20aec6e70c0e)) (q (w 0xf2c475457f936e 0xb3c534459191b2 0x17f61f18420859f 0x252a303c0e302c9) (w 0x31d42134609805a 0x1cd61cd8779193e 0x33023bcc2b91649 0x14c0bb47b781b6)))) (q (q (q (w 0x180c09080a082ef 0x23ea050c34d034a 0x9ec63a41218dda 0x1eee06b8c248c07) (w 0x1ae1d8806b0e21 0x10823e0c51f13c5 0x25a2301c4270c06 0x6c23946098c12)) (q (w 0x16462c888d488e7 0x29fa140c28112dd 0x1f562ce87cb81e2 0x24d23ebc04d12f5) (w 0x259c4688925064a 0x3fe00b80fe864b 0x4fa00bc017027d 0x64070413f8032))) (q (q (w 0x28e05180828033 0x20a05ac0b50105 0x33c04140e18276 0x3460688082819f) (w 0x20a09bc1370105 0x35404141338266 0x35613e84708107 0x279a019c6f10065)) (q (w 0x70c223413b96be 0x9f64da85ed0bd6 0x2d12223c79d03c5 0xb72238c6db0dbe) (w 0x1c623edc2bf0182 0xf3438c47e1941a 0x2a523f2c6790fc7 0x72c4c547e7879e))))) (q (q (q (q (w 0x1c621c3c64b070e 0x334520806508f6 0x96436c40cd888a 0x1fb6159851b0c16) (w 0x14096807b0941 0x1629085650ac2 0x2d923f7cc290e01 0x21f23f9c64b038e)) (q (w 0x5f2275c4eb04da 0x1a142c7881d1ace 0x69419b8424900f 0x70c238883e902b) (w 0x23b466b81649033 0x157402980a0904b 0x242a050c54f0d6e 0x2db45b5454f8dca))) (q (q (w 0x229235bca690a6a 0xc5c66488d70166 0xbbc2a789110616 0x153c48883111206) (w 0x6943a3831e905b 0x16862d08c0e863f 0x11a418c6011891 0x12fc29d8483018e)) (q (w 0x70c5a0875d1482 0x17bc51781c90396 0x16b2023c44f0db6 0x1b3a25fcc8f19a2) (w 0x1c9a41bc5ff0a26 0xac403747278b5a 0x31b4210841f0346 0x1b9c34c483b8e8e)))) (q (q (q (w 0xcac1898841850e 0x22c2421c8d1116e 0x1b9c143484f8c7a 0x213c189832b15da) (w 0x2102421c8430df6 0x247c186c327061a 0x249242ac6fb0c7a 0xc3642a88d1061a)) (q (w 0xf961f283e70021 0x1a6418a8b1b050d 0x210242ac8d116aa 0x24ba183c3070642) (w 0x18f449e48418c7a 0x1bec1838da490b3 0x16a453c430790aa 0x5dc42c86e5001e))) (q (q (w 0x32bc2ae88410dce 0xc1c42a830d1086 0xc1e2d28c0482ef 0x1a643768d3910a9) (w 0x1bec0bb8287062a 0x2ca4246417790aa 0x266a186c7470a2a 0x1b4a2aec63d0ca6)) (q (w 0xb0c2f048438d1e 0x4415586d08bc3 0xfb463e48558d1e 0x1a3c040885490db) (w 0x1cc45cc40818e8e 0x21c650e884e90ab 0x2e7a43cc1c904e5 0xcfc0c5884f01d6))))))) (q (q (q (q (q (q (w 0x36941d6883b0846 0x1d1c0a08ac900de 0x69463d48a590be 0xdc33d884f121a) (w 0x1d1c15585bb0e2e 0x22942ae85a310be 0x18cc5558cf10a32 0x1bec37686990ca2)) (q (w 0xaac13285ff1082 0x1bfc42f860102ee 0x22a64298c66914b 0x1bfc37488a50cbd) (w 0xe1430a88a8914b 0xb045f4855d00aa 0xfac32f89e91a8e 0x99445283bf07be))) (q (q (w 0x1bb434c86510d4e 0x1bfc42f860102ee 0x1594219882a8c2b 0x6bc07681710ace) (w 0xd9457b82f9070a 0x4a403d82c106c6 0x57c1fe80290c3a 0xefc37f86990ca2)) (q (w 0x3b632988171a8e 0x135c4cd8385024d 0xa41f6861d0022 0x194c1df86510dfe) (w 0x49c633865e824f 0x222c0768af703c2 0x351c160863d10a6 0x185437686990d4e)))) (q (q (q (w 0x180437d86ff02ee 0x2162076c3bf10be 0xcfc69682ed1746 0x3694022839b109e) (w 0xae410081bb0bd2 0x784139826d0dbe 0x1a62093c841176a 0x6be37f86ed1556)) (q (w 0x1a9c44581271151 0x6bc38c86ed0d32 0x3b4374865f077e 0x1bec37f81770bfe) (w 0x3b631e885f0c02 0x6be37f859b0c39 0x1574382814501f5 0x6bc1a5871b07b2))) (q (q (w 0x19443a387270cbe 0x3b430a86ed0d32 0x1a3426b86ff0c3a 0x1ba432f40fb90be) (w 0x1c640938d46835f 0x49e5da83d70582 0x52c210833f10e1 0x369438283750292)) (q (w 0x674093855d1592 0x31f432f859f0e8e 0x1bb434c86510b2e 0x1bec0bb85ff1082) (w 0x1874076885f0c02 0x3ec008815f0dfe 0x214c5c241498c2a 0x10cc27286130942))))) (q (q (q (q (w 0x1c140a285670aca 0x14b461a443380aa 0x34b46d282b90006 0x194c03f876710b2) (w 0xdc33d884f102e 0x1d403b89ef09d2 0x16ec6a384330aba 0x1944353834b0e2e)) (q (w 0x17fc42086ed0d32 0x217c30086fb02ee 0x440af86ff0c3a 0x6bc0a4861501f6) (w 0x27ec64940378dfe 0x3b43788139130e 0x217c30085bb1a8e 0xa432f86ed0d32))) (q (q (w 0x1f7203bc0370dfe 0x222c03b801109ae 0x1c5c09386a710a6 0x17fc30a871b07b2) (w 0x217c30086fb02ee 0x1a6401b80290cbe 0x1de31e86ff0dda 0x157203fc139130d)) (q (w 0x369464983930b46 0x22a41e88d4700fe 0x1bc432886a702be 0xa432f812701da) (w 0x180437d8177006e 0x1bb434c885f0bfe 0x18f444580770dfe 0x1a3c186801080ef)))) (q (q (q (w 0x18cc30a803700ee 0x18cc040403790be 0xdba03bc03710be 0x21b203fc3e10272) (w 0x4c41b740ed8b5e 0xefc1e88d47073e 0x3b432f812718ce 0x18f403788531116)) (q (w 0x5dc28d85190562 0x2a8436786d10df6 0x217c35386330e8e 0xdc37f86ed0d32) (w 0x1b1a07dc07702be 0x6743a386bd0a32 0x167c0a5855c824f 0x123442c861d17e2))) (q (q (w 0x1b64158870518b2 0x1c646a383d7024e 0x18cc37f89850e2e 0x1d1c337815f0ca2) (w 0xdc376869910be 0x3ec345865f00ee 0x157201bc6ff10be 0x16fc4f486510fce)) (q (w 0x1de37680371a56 0x2ff420280eb0321 0x1dc03c827504da 0x1a642df87190622) (w 0x26643c686ff0dda 0x194401b8d2b141e 0x1bfc34c831116ba 0xdc37685bf1a56)))))) (q (q (q (q (q (w 0x1c4039855c80ef 0x16fc32889e900ee 0x34ac22280370dda 0xde37f81af006e) (w 0x1bfc01b86e5050d 0x146c62340379a72 0x47a03bc7470566 0xccc5a9407981a2)) (q (w 0x33c01e811e81f7 0x15643b28499086e 0x52602681d10a36 0x149c2ce80e90a8d) (w 0x24ec3cc88ae81d3 0x67400841af91c2 0x259c417896083a3 0x10ce2c8802c861b))) (q (q (w 0x168443e847b00c1 0xec430182e480c3 0x29ac0f58d84886f 0x2e2250c3e50022) (w 0x28d448e44d781a6 0x1b9439281a689cb 0x252c3388948834f 0xfc41f780108a8f)) (q (w 0x34c401643ef86da 0x13dc259455d928e 0x219a2b3c62b0c5e 0x6fc0d28d950aea) (w 0x1cd43d984f506e2 0x11d61a084750736 0x182227ac19d0d8d 0x16ec57d459d9a66)))) (q (q (q (w 0x11d42a7814f11ee 0x1d1437286e7001e 0x1b9c2ce414f95f6 0x1b940a78d7b001e) (w 0x159e00d856688eb 0x14d22cecd791229 0x16be36f82bd16ce 0x256a2dfcd8f132d)) (q (w 0x1a8c58c46038dda 0x184e2ee8a248c13 0x25a430ac9f912dd 0x197e1c987088c3b) (w 0xcfc4698c831171 0x218405d82ed067a 0x2e3a33dc1bb1136 0x217438084710b5e))) (q (q (w 0x16be1908b6d0392 0x1a2e480831511a5 0x2f0a34cc02b0021 0x165221ac561086a) (w 0x3212034c06d00d2 0x6940d984250a5e 0x26b235ec2ab0e8e 0x1bb443746c78e7e)) (q (w 0x1c263008aa08df7 0x334239ac9f910ad 0xdc38345b98b72 0x1d9639185ac8e0f) (w 0x1e6615987471029 0x6cc3eec52f1329 0x20ae156806e902b 0x1d8e25887630919))))) (q (q (q (q (w 0x18a425784ff0021 0x1c141ba807f0d0e 0x3da27fc6ff0c3a 0x13fe27f86330dfe) (w 0x32a2417c33f0365 0x17360ce85cd0d0e 0x14ec291867b0a65 0x1a8c30945238a6a)) (q (w 0x148c2f184491a8a 0x194c1ba83851482 0x1c04382859d0ca2 0x209c430889b128a) (w 0x13fe2ba84ff122a 0xa6a291cb610919 0x1dcc432429b9476 0x14ce04a80bb01b6))) (q (q (w 0x18ac263825300dd 0xbac2978cdb0c52 0x6ec227887f0a66 0x2642348b750906) (w 0x120e18a81f70126 0xdd41d8820f10ed 0x14ec43f420f812a 0x83c17580bb0a66)) (q (w 0x191c2f481bb112e 0x1e04359846916ea 0x120c43d85ff111e 0x17d4449886f062a) (w 0x25c04c86e50dda 0x94c40e448383ee 0xad432e85de84a7 0x1b3c0f982790986)))) (q (q (q (w 0x195c31586290da2 0xf2c37d42b58d06 0xc9c04b8095080a 0x1cf444d88770987) (w 0x57444982b50e52 0x33a15ac48303ee 0x13cc17583550a46 0x131c37682e50876)) (q (w 0x6ec0ee86290bf6 0x2dd410086330cde 0xdd4359878108d2 0x2641ff83271432) (w 0x120c0fb80970126 0x10ee37882b5111e 0x13ce21d873f10ed 0x21ac3dd83b10d51))) (q (q (w 0xc54190886510de 0x83c38845238656 0x1acc3c084690c66 0x10ec43b84f30a46) (w 0x223c0fb80970132 0x1b94449420f856a 0x2dd2107c20f056b 0xc84234443b8642)) (q (w 0x21ac0fb86e51126 0x130c374889a88d3 0x130e43b86e51126 0x19bc34186b1111d) (w 0x1232279c0970132 0x2192291c1b9045a 0x2ec0678533821a 0x1c0a2cec093012a)))))))) (q (q (q (q (q (q (q (w 0x12a40cb8375184e 0x105665e841505d6 0x11ac20a85230b39 0x12042a5887b1106) (w 0x17ec23080930132 0x6ec279820103ba 0x226c437831516ea 0x1b9444986e90dda)) (q (w 0x83c44b84690986 0x83e04b80930906 0x21da20ac0370e01 0x12061ba83b11432) (w 0x225a241c89705d6 0xcfc50b82ed14b6 0x13ce1e586b88987 0x148e1938b4d1431))) (q (q (w 0x266c29184c310ed 0x1cc02a8071041e 0x130e02b807500b2 0x83c17583750e0d) (w 0x130c432832b0906 0xb941d888768907 0x1ae2261c303064e 0x2e6c17883cb136e)) (q (w 0xcfc199887710de 0x36c43f848105ca 0x1764100810d10ca 0x266c04b8093012a) (w 0x1cc02a8071041e 0x2ec02b807500b2 0x14ca178c4c30906 0x24c04a8303067e)))) (q (q (q (w 0x21bc5f884f28903 0x2e6c06d833310fe 0x1204086887710ca 0x2ec04980950606) (w 0x266c52a837505ca 0x83c17888970906 0x1c4039807500aa 0x43615a805700b2)) (q (w 0x802178c3b11aad 0x434234420185ea 0xbd621f8a76821b 0x6ec1078a731335) (w 0x1cc03a8055021a 0x11a602b805900e2 0x36c4418bf110fd 0x219461285bd0176))) (q (q (w 0xc9c195886f10ee 0x4340dd8b75062a 0x11a444b86e51126 0x11a421d886a88d3) (w 0x1b94449810d0376 0x10ec53a888e8877 0x266c08681bb0bb2 0x1cc02a8071041e)) (q (w 0x2c3402b807500b2 0x15c03a805500b2 0x328a086c07100e6 0x75462c420f8762) (w 0x1a1c383443b9836 0x27fc20f819d06ea 0x1d1c1598719077e 0x18d42c9888a88d3))))) (q (q (q (q (w 0x26442686b3112e 0x2152240c88f012e 0x1c8c1f6801109aa 0x1c62241c5190e8e) (w 0x226c261c4d514da 0xefc63685190906 0xacc3a3831f105e 0x219443b81a50902)) (q (w 0xc2c18b831110d6 0x4344348bc910de 0x213444744818606 0x148e0a983a889e7) (w 0x294c43245338e7e 0x21a40498095063e 0x2f244378481021a 0x21dc299889709e6))) (q (q (w 0x16765e4886f0796 0x294a2efc84d112d 0x21bc2408093012a 0x1ba458640959792) (w 0x15402b859d1136 0x1d4039807100b2 0x4ce099806e8b3b 0x13ca2f1c4811735)) (q (w 0x225c04a8865063e 0x21a42f188770a66 0x2d5a04ac59d021a 0x178c43b44f38692) (w 0x1a3c3a383048b3b 0x1dbc44543058c02 0x2643598ad10c66 0xc144474097812e)))) (q (q (q (w 0x1bbc0168883012e 0x2f24378810d10d2 0x226c1ef83e10022 0xefc2f1887707c6) (w 0x164c2ef4095812a 0x1c2c4478ad11116 0x226c1e889850cde 0x21a45e4886f0dd2)) (q (w 0x167404a8873021a 0x21cc374889b07a2 0x25e5e4886f012a 0x24c04c85431655) (w 0x21bc1e884810e36 0x21ec374889b1792 0x24e04a8873012e 0x60c62c82ad05ed))) (q (q (w 0xd240d28693162e 0x24c5864095809a 0x1c402c805500ae 0x13ca049c07500e6) (w 0x49438140978566 0x2c3404982b48133 0x164038807300ea 0xf4a02ac05700aa)) (q (w 0x15e10e821f03d2 0x31041de40598832 0xfbc0bf40718332 0x1ba039c0890116) (w 0x8bc09b8131094e 0x1c144894075846a 0xd2c17988108127 0x29fc07787c10e36)))))) (q (q (q (q (q (w 0xd6438d410d80aa 0x4c62e18846824b 0x152429385751095 0xd609880350072) (w 0x305463684590a7d 0x234201cc55301b6 0x4c605983b11512 0x87e46287510a6d)) (q (w 0x16f446881770e01 0x263c4658619119a 0x6ec3d986c3043e 0x4c401c833f05ca) (w 0xb9c06780bb0166 0x231a0bbc131067e 0xd446287f5059e 0x15bc45f42b580aa))) (q (q (w 0x233401b82d70672 0x40415a89f90e02 0xe405988c5117a 0x2cc10f42b582ee) (w 0xb9405d81d30992 0x5dc15a88d1142e 0x2cc01c833f0262 0x1cfc37a84368263)) (q (w 0x5de0d280b3067e 0x16d210fc0690de5 0x10842d68ccd030e 0x6943a38c8f0d7a) (w 0x96c37942b58ab2 0x1d9469342d7884e 0x1082179c733034a 0x6942d683eb1512)))) (q (q (q (w 0x23ea17bc733067e 0xeb462c430593f2 0x2a2447f4359982a 0xef609883150762) (w 0x263c26481d3019d 0x1ecc30c88f9047e 0x285c17280d70376 0x355429b4419867e)) (q (w 0xc5447982e70176 0x4c419f83bd182a 0x10642de88fa8263 0x23ca1dec0b30762) (w 0x285c60a80bb17e2 0xec419f83bd11ea 0x10663278998877b 0x120628d85cb0de5))) (q (q (w 0x1a42408c8f0609 0xdd460a81a50166 0xef447f833f0e0a 0x4942b640698ab2) (w 0xbdc2b085651202 0x1ff416583ff0b2e 0xdd460a88f30a42 0x1541de88ff0e0a)) (q (w 0x2dc2034c8f500d2 0xbb438c897f0376 0xc1c05d8b271332 0x355453487c117fe) (w 0x1c0412683750ffa 0xd4382838511e6 0x2f14632412580aa 0x23ec326812505ef))))) (q (q (q (q (w 0x1ff416583ff1a82 0x23cc38080b3117a 0x4c43828375182a 0x24041de88ff067e) (w 0x120602a80690052 0x49450383070f71 0x1c5c38d834b1aaa 0xa448084810b2e)) (q (w 0x1c141ba8c1500d2 0xffc45e83bd11fe 0xd409880b3067e 0x146c35e406980aa) (w 0x13fc31b8700824b 0x16ac0088125077b 0x1072240c33f0b4e 0x13261ef836d04f2))) (q (q (w 0x241c146820114fd 0xefc264841d117e 0xe6c61487028403 0x16ec38d820106ea) (w 0x1a409880b30902 0x2c5c02185970aea 0x440928559034a 0x120619f85a70b56)) (q (w 0x244c1cd83df0ba5 0xec2c9896f0b76 0x16ac00881250902 0x1a419f85970b4e) (w 0x16ec100871a8077 0x1c545a4841c8403 0x9e45f04481877e 0x315420e4279851a)))) (q (q (q (w 0x2b44337890d04f2 0x1f4c28484810e32 0x2aac3e08bff0eb6 0x9944898907121e) (w 0x5a213cc055006a 0x186c1b08365028a 0x1b8403781b1047a 0x10a406b87890f4a)) (q (w 0x27a408e876900fa 0x26145f4814581c6 0xb045958c1f07a2 0x9942af820104f2) (w 0xd419f8c6d0992 0x2f544b141b180aa 0x25bc27f86a3122a 0x15d405984770362))) (q (q (w 0x15dc63684c91a82 0x10c19f81a50ab2 0x4c419f8089162e 0x69401d857900d2) (w 0xef44b741b18ab2 0x307c0a289848403 0x8045958bb507a2 0xd42af833f0582)) (q (w 0x357420c414580aa 0x1d6c4bf87d30a12 0x243c5c587c117fe 0x245440088bf120e) (w 0xd402a81451226 0x31b40af807f028b 0x1d8c070857280ff 0x18cc01b84af159a))))))) (q (q (q (q (w 0x80624680110e02 0x4743d980b706e1 0x29a44a140b785da 0x2dc05d820104cb) (w 0x31b42bc807f067e 0x1a42ba85771a82 0x6c423b80b30262 0x1fe0d2803b0ab2)) (q (w 0x1fc0a28aab0c39 0x1a409880b308ee 0x15dc2bc8d410aea 0xee2ac81a50076) (w 0x1fe59581651211 0x185c43e8bdd1295 0xb042dd8bb50b36 0x51601a80551556))) (q (q (w 0x1f040a28bf11211 0xb449c414593b6 0x47405d81450e3e 0x1fe30e807f01c6) (w 0x276c555859b0219 0x142414a4145806a 0x191c43e87cf1482 0x252c5ff8d5d1716)) (q (w 0x1f040a288c7129e 0x16a4555863113b6 0x18740a2c03500aa 0x165406b80b68363) (w 0x11dc0d8851b056a 0x69403480b3067e 0x15646368c150076 0x13f441b86ee816f)))) (w 0xe6c21083e10022 0x15642eb84d50de2 0x5dc05b8517034a 0xd8c33f024a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,13958435557536798704387263746931818500),(2,449219581772658368276835742474102397698069),(4,15089733908562725355524),(5,139101912670389),(6,14462819345029113585670),(7,136904634491092),(8,13825851550),(9,1053952271551668296),(10,9335034388832285180068),(11,981874339568910491),(12,954870335467126933),(14,140754468577468),(15,5704826902),(16,10201006085),(20,2089179),(21,1062978720179380399),(22,8523571262),(23,14228693186),(24,127007820775478),(25,4686017964915714072617),(26,7),(27,15704498285),(28,959377234502000793),(29,628939736062057493023098609785),(30,873798943896707223),(31,76775940216086230847529086),(32,168798166265849651090648259019180498616324),(35,210474894582734991224308023300),(36,145140366901257),(37,954869236425367636),(39,11275534473),(40,13423018121),(41,13423149193),(42,17),(43,574474000668197213549538648200),(44,5213153742139295092640780224110728),(47,15089778950057228369924),(48,963155737906811713424965369862),(49,132507057873052),(50,21104029927427614058603411876039671812),(51,9150269673678358126647),(52,60755643698602216168300598),(53,1153060605781254313),(55,13691617436),(56,534850852651925902119444668569),(57,9371810783939551117471),(58,8670884048183659585691),(59,1085497266058829993),(60,534854479429344209761427701896),(62,14942214005766452543494),(63,23204148713230396773510811289507244959126430089271),(64,8892393620598915866782),(65,959373385405841557),(66,9150665994297548857451),(67,959378883769442473),(71,8855491114250145751124),(72,9187347844600777834632),(73,138550947840058),(74,633890589967592195764243472537),(75,8892235973167320187033),(76,633883637278885666319550496876),(77,69826572542026),(78,77380587593311189900656816),(79,594269556538388465365521072288),(80,9187564033328494854297),(81,13020446739),(85,10182981076687983411221),(86,1117009269243183173),(87,127008223477814),(89,905329640121639065),(90,106663500800149),(91,5152356022769957380099665923612793),(92,873787398487720084),(94,544964694386090003),(97,122608164495519),(101,10182836931263069331474),(102,21104029999228740799979699045274796036),(103,873797844385079445),(104,959373384130699413),(105,873797844385112213),(106,1157557611157397679),(111,846779545894019226),(112,986394983572717723),(114,382836208453361689),(115,1067456478129332397),(116,6107160601),(118,1148550411634352287),(121,1080956278068961333),(122,61662338058802992224895112),(123,139654889193580),(125,959370087005331609),(126,534850852614991881575043637396),(127,100066498166935),(129,4464404833902310891568),(131,3136198711703888928790),(132,4464440851152175808532),(134,314465182871563351548634382340),(135,4706088541220902511881684694409369),(139,8855491114255045263412),(144,131956898398262),(146,8892235973168326893721),(147,8892407118750864072863),(152,60755643698602216168300601),(153,7527145383217088184475),(155,873801142920011931),(157,151101157320973956529621990269296633315334),(158,1144028117692047542),(159,981891931754954907),(162,623994323392743807925508177975),(164,596757224049510821573648785561),(166,9445602264933326889115),(167,76775977105058131705503912),(168,98959805005829),(169,130305081458875),(170,927847638929727662),(171,1085498367852109997),(174,16980582641),(177,1297054836503805975),(178,8523571222),(179,87052841849187312695705621),(180,1270064574820999191),(182,85232627959588627222331413),(186,900803494062628917),(187,1139521219596820633),(189,9372026982012110307454),(190,140754468823228),(191,76773873942032803559751850),(192,65289410679062857581273236),(196,9445800424966601416864),(200,1297054836638056472),(201,1747431842006679580),(203,8892389116999288594608),(207,596757225156414555084433989785),(208,905323042246467737),(211,136905305702511),(215,69521056858059934594981944),(216,42540448193904490036483921798115827833),(217,8892199941622528868505),(218,508967238280683567),(219,102266125508775),(222,3136239257296285614109),(223,869298094726267039),(224,76775607953990680858509482),(226,14295203930),(230,10773132750418941878306),(231,16913317996),(232,113262651097249),(235,94569275629730),(236,584364524697841972512619298978),(237,98967590576290),(241,1324083581899038754),(242,1324087980348203042),(248,71032915225967506482290846),(249,9445818464107142906029),(250,1035927981531652258),(252,1144016572014116915),(253,4899495972),(258,1144030867007455323),(259,69825095753783),(262,118478862735219878479069208),(263,1139516820879220900),(265,4058770143806306787407),(268,8781505959233354866731),(271,42540407626614541290308975225271025824),(275,572023676820955167),(276,1724207854496467083467676778102790),(280,1058449279075770522),(283,71636714043979869497786549),(284,16980091061),(285,1053946229137195179),(287,139104127639708),(290,292768064398008357),(296,7491043409482272198227847394615474950787613900804),(297,16980091051),(300,16980517101),(305,9445602263833278488729),(306,138552693194772),(313,571987942156083236),(318,7971254385303482668233657216450564),(319,1153052910743576736),(320,9372081002115880681535),(321,7315562573),(322,7527113854721228750996),(323,1135043461243666541),(325,382836208453320729),(327,9297969753449839820898),(329,76170148956027783652507772),(333,91883048272648485057429544),(334,1000289404063883448084546781216),(335,11216124835161333678124),(336,11216124835161333661736),(337,72846340749793457857699976),(338,139654083887229),(340,69825095720985),(346,40047415453357998721823429114553876633),(347,1071985916682657967),(359,37782289553197740387778564),(360,441390150434840597),(363,633897844407917567531686363296),(372,58829979476023),(376,1139547607875887268),(377,9408924955615939723417),(378,1613909),(379,2210993119576662621527838979915780),(381,1067470222628659369),(382,6862873376651932524582),(384,1153058408100176025),(386,131953610170422),(387,8523497503),(390,9298240005711567224874),(391,1144030862040924180),(397,292766964684890131),(399,1085473625820438681),(402,623994322728570949279215288345),(408,846777347407683748),(412,116559507513384),(418,1148557008972718273),(419,1751945887061426180),(421,8523595823),(423,8855301948772145037422),(424,107214598815895),(425,69824491937865),(428,117110941851801),(429,544969643463712790),(430,76171108344352201986490524),(436,277322145214811609954594832390),(437,61662338072320388378099860),(441,2089080),(444,4382250252102630294481007007933782284495273988),(446,7181393970),(448,126458064846870),(449,68727060521005),(451,508942495779299373),(456,20770729053268071102268319071845089284),(458,1541621604640814286542195166150660),(460,2515206976177037316018260806860804),(463,112163139592379),(466,140754468823227),(468,140754468831419),(469,8043645209528924586047),(471,106115221594269),(476,9445872508402115453085),(477,1148521271623278765),(484,35737819324447),(489,103915929772194),(490,314474553079723567647203311620),(493,68725181620297),(498,113262651236535),(503,927844889882189994),(505,14610172612439680614406),(508,932350688801276086),(515,1085478024403820697),(519,72846562344924367744917689),(522,1917053),(525,9445818464106941358256),(534,819754098429468729),(536,4169256928723025199151),(537,76773873915007353813164084),(538,245140540892956510683905802244),(539,633901773527511777319536885920),(540,1116998272919437369),(541,117110136447129),(542,70126220865768382243831944),(544,1058448729051619482),(546,8389140509),(547,1819479540909793314),(549,2398355983549021437997),(553,11953868503918762827842),(554,441402796966076469),(557,15705358461),(558,116561924366530),(559,130304276013204),(561,252231819058339862),(562,279256166205571091),(563,1468216364308684866),(564,4888652508156290997412121946333294),(567,113263121064130),(568,382851601817575460),(569,126457663250595),(570,76776087826070365047005352),(572,1058450378654703789),(573,117572721930475793989894150),(574,14124447102426515138953255317137309700),(575,12396716462477425541128),(577,631422265380210091571037995168),(578,77380144655277889911382176),(579,69826572542043),(580,128106460676233),(581,58829375496245),(585,70126220802706440843501704),(590,51683154108442),(591,544968543952085028),(592,4178654278824748253938819565600904),(594,1135035763185582140),(597,1062978717293699247),(602,713073109960596269175394238488),(607,77077913394044411166859417),(609,77380144722841229432184894),(610,8855256894083771007033),(613,140204713017525),(615,7084387492797782573120),(619,7158151941202839290006),(620,14315182367881767813124),(621,8855504614607761612969),(626,126456723120181),(627,5503574038),(629,117572131562575955409108998),(631,8560262141533687939208),(632,9445818464107142906061),(634,9445651806178696888479),(636,122608902586519),(642,34088551882777),(644,1513254010252525640),(645,53881774465043),(654,9334971341736640970912),(657,1153060605781328059),(660,7181197362),(661,128658296160306),(662,14647124667723489001476),(663,1941693),(665,139101174481083),(674,12175423104081203937356),(675,8855491117548680634458),(677,8523571270),(679,16711630906),(682,15436677205),(683,136902688121001),(686,1035947773949034623),(691,8707921668563799457955),(703,8043465017162499244056),(712,9371810780640545595444),(713,16980467905),(720,69825095802911),(724,14631469139),(726,17114587310),(727,2535600807637595071365594132561924),(728,1135039063197188132),(729,8043645207329901330495),(731,62129588273231),(732,9408924974859406549167),(733,69825297080375),(735,2292122755573011759050357804679172),(736,8892389112048935887009),(738,8633913996089433268287),(740,9445872508950730514616),(742,8892393622245633032353),(743,9371765728147974070329),(744,1135017065582338117),(746,1053958868621434964),(752,58829375463459),(754,490946789235949621),(755,445903097857089556),(764,14942204997467551956996),(766,77380661164111953778901152),(769,17047150718),(771,10134478939),(772,116556689137714),(774,58829576790069),(775,128657089167466),(777,5503410211),(778,139654889193585),(780,7584178212),(783,2292184664665414968970542619787270),(785,46734747541533),(787,9334894773940737892437),(790,1085496716369977517),(796,508967238280822863),(797,508967238213574701),(810,2515296122368746694291070814126084),(814,139101912703165),(815,68726724927517),(816,864791194214801465),(818,138554573168874),(819,8855256909476933795897),(820,139104395894977),(822,9408924974309583626430),(832,311994441502471184922318077958),(835,132507192090782),(836,846777347407585433),(837,9371765736944067092537),(839,132507192058014),(841,905329639316201622),(843,140201558532283),(844,8707921675710759395486),(845,1144019870952112191),(846,9298023806544864845878),(847,7181082669),(848,139104396091548),(849,14228111443),(850,1144045712696983711),(852,1153060608599883932),(853,9372026955621817253998),(858,12175328522440708546626),(859,210474591613369795520520830980),(861,140202363011126),(863,131957100544068),(864,46734747344921),(867,139103993241793),(868,139104060317884),(870,72544183153929737626181704),(889,633897842784581568847280406688),(890,9445872508949119828128),(891,810740300024061992),(892,1121528811856863416),(894,8892389116447317893286),(900,77380144857966264375058601),(901,1085498365570457769),(902,508966136890007593),(903,9445602263834016809135),(910,105011884179550),(912,72846562344937562891100349),(914,1080992568865448047),(915,1153061708312854702),(922,16712073341),(923,16980484273),(924,172879228499638258845803380607088704225286),(929,9371702663455445573685),(932,1747441190875791432),(933,69826370871355),(934,14351864145614343290884),(935,14499438098204019703812),(937,14647012050793696116740),(938,14794586003383372529668),(939,14942159955973048942596),(940,14794631044877875544068),(941,15089787958356128956422),(944,3252489),(947,14610163604140780027908),(948,14794640053176776130566),(949,138552693104724),(950,16980517051),(952,6107603017),(954,3219749),(955,3219755),(956,53882177118261),(957,3252501),(959,69826572148783),(961,3186971),(962,9408979010357883961504),(965,16980123837),(967,7121298996997744017558),(970,3219787),(971,3252517),(972,8892199942721973330073),(973,3252549),(975,62129588052009),(976,900818887225524276),(977,1182062007975449688065839053446145451065827346),(980,50780492616863886243962920),(985,11476992165),(987,959367338091905177),(988,1582186424452580546205703156662278),(990,10773384958046126833704),(991,15052921508301967499330),(992,8523522127),(993,3252551),(995,24483441382610166218039332),(996,15906717868),(997,51682751209503),(1000,8892389092256921264297),(1002,50033483767839),(1003,65289410674559257953902742),(1004,3187055),(1005,382836758209134611),(1006,9445818460806728622256),(1008,4685765762786624135200),(1009,69826370871343),(1010,69826572197935),(1011,8523358239),(1012,188186834760201105790816354310),(1013,16040058942),(1014,9445872508949656772777),(1015,131953878605882),(1017,508953492036362281),(1019,69826370871327),(1021,9445854480807251943593),(1023,1153054011328929968),(1025,16980517045),(1027,1153061709319905515),(1028,5704925251),(1030,8523726939),(1034,633898146454968083595446845593),(1036,46733002711075),(1038,2072748),(1039,983045),(1040,279253966913847321),(1042,6863008534123541913658),(1044,292766415063523360),(1045,918840438735315100),(1046,905325783575633975),(1047,8892199941622327541913),(1048,8892402629997193863337),(1049,7822239241349198676025),(1050,13624737991),(1052,130857655943341),(1053,8892249483967611732149),(1054,4169256927623446454313),(1055,5503361059),(1057,72846488539946319787458718),(1058,7158165462447820128407),(1060,9297996782744386895935),(1064,9298240007917838893258),(1066,77077913394040013053239472),(1069,981884784526180375),(1070,8389042221),(1073,59380809244745),(1082,571992890495279139),(1084,571987942558785577),(1086,14351918195407746891782),(1088,14228742341),(1090,69826572542032),(1091,954852741670437013),(1092,53881573171253),(1094,62128984006692),(1096,15705358435),(1098,9408839395470363599001),(1100,102266796671027),(1102,270248416993779748),(1144,7379517383580169338937),(1210,7084396501100978446393),(1211,864791195288543289),(1212,846776247090651289),(1215,14462598659850004201478),(1216,499930348655099951),(1218,69826370822199),(1219,869299194237984922),(1220,11073847394),(1221,486421748863377444),(1224,9445602264933595480221),(1225,14227767350),(1228,14499483139698522718212),(1229,579387977797812130688010534940),(1230,7248076835),(1231,8892402629444485013660),(1233,7584178244),(1237,1085496718316355754),(1239,62129789820970),(1241,18776927656597554358921924727409786884),(1242,1769969080590188548),(1244,77378373745326615895974041),(1246,113262516822174),(1247,864793395251372126),(1248,1153060608667033781),(1249,1148557009039663285),(1250,6107602949),(1253,3252519),(1254,8486186855138373066802),(1255,77380144655277889508679840),(1256,1148524020402397338),(1257,9445674324177035165872),(1258,8389140539),(1261,696325),(1262,1139515171880214682),(1264,8523751503),(1265,8523497551),(1266,3219739),(1268,8523472958),(1269,9371950397727291392174),(1270,292768064330965030),(1273,1736709),(1274,1677910021),(1275,252231819259576340),(1276,1024113),(1278,58337681405931764070031520),(1280,100063678734341),(1281,8389533756),(1283,7449755727),(1284,69825297129527),(1285,69826370871351),(1288,76473450290568017609162921),(1290,5704851492),(1296,1144042956669296708),(1297,884741),(1298,53881573171235),(1300,8855491099960185708638),(1301,3187019),(1302,8744810636617775857818),(1303,59380205264969),(1305,104466155413658),(1306,8389140533),(1307,1024107),(1308,292766415130648614),(1310,46734747541529),(1311,5704687641),(1312,14315015698961427202052),(1313,62129588314185),(1314,544971292999589924),(1315,1139513522209980564),(1316,46733808017433),(1317,265743167897444377),(1318,292768064330965014),(1319,1135039063197188164),(1320,4685765759488022167590),(1322,8389484604),(1323,7181344845),(1324,1724193003750057850334886584434692),(1328,112162871140533),(1329,8633941019887496151101),(1330,292766415130648598),(1331,68726657818665),(1332,696340),(1333,58337681405931763935813792),(1335,69826572542046),(1336,6577365042),(1339,696388),(1340,5704925257),(1341,76171181937660514345533548),(1342,51682549882905),(1343,6308929558),(1344,918837140670292132),(1346,252230719546662932),(1347,270246767524913172),(1348,1548413),(1349,1220693),(1350,53881573138485),(1352,292768064599400474),(1358,614082641869839596455638401188),(1359,1139515171880214698),(1360,77380144857966264442167465),(1361,8389091381),(1362,1941629),(1363,7859141737248246145160),(1365,8523276319),(1367,131957302050973),(1368,126458804101314),(1369,864793395251372142),(1370,571990141984759834),(1371,11953976594708134690852),(1373,1085498367852257482),(1374,8892402627796157341872),(1376,1080980467190964308),(1378,12684599404),(1379,46734143561769),(1380,8389042205),(1383,131955623436372),(1384,69826572542014),(1386,1058450378654703779),(1387,70126184012814281074090120),(1388,1067481766225600674),(1390,1071986469458534605),(1392,855786745685713044),(1394,16711843924),(1395,306275564543836180),(1396,752701396169895883961522225160),(1397,4464440855001540362265),(1399,819747501359702073),(1402,4611978784842518552624),(1404,819754099503210553),(1405,17047691390),(1406,3136198723250170437657),(1407,17114546266),(1408,17114234932),(1409,17114284090),(1411,5704925261),(1412,2767335909264548052996),(1414,69516112662215539636289564),(1416,1144034158428504126),(1418,9335137999664952705217),(1419,65288783480752204265234568),(1420,7181320242),(1423,15121510078609214046209153087049875460),(1424,77380587624847382743548010),(1426,6577414194),(1427,21103076649220553042591711637287256068),(1428,77380144857966262831554733),(1429,571989592027619350),(1430,136904768495769),(1431,382851052867067929),(1432,103366643630143),(1434,4464621008333893500969),(1435,932356736383549611),(1436,58829979541554),(1438,69825297080351),(1439,69825297129531),(1440,14351949740946371952644),(1441,68727060471853),(1443,544967994061987881),(1445,69826169520175),(1447,138554371817629),(1448,59378191736873),(1452,8389140525),(1454,490928097672495149),(1455,382838407678042141),(1458,59379332751396),(1459,1724175665335251888982071854546948),(1460,571992890495377433),(1462,5704687635),(1463,69825095802935),(1465,136355146301539),(1467,4169256925423215099940),(1468,1751954682080706564),(1469,46734747705364),(1471,59380205002793),(1473,9445602264933327044761),(1475,9372026982009962094644),(1476,128654940856372),(1477,69826572116015),(1478,563016477834649641),(1480,2039862),(1481,77380144848956864553558189),(1483,68725181661234),(1486,14499546182396724600850),(1488,62129655504975),(1490,8389091373),(1491,918840439003750548),(1492,9372062987717371166783),(1494,3136212235698521317401),(1495,572009384780570632),(1496,68726725025851),(1498,571987942693027887),(1499,292764765661839405),(1500,68726724976693),(1501,12886401088),(1502,1053947873505157184),(1503,1468227909583437895),(1504,34156139193597961244655663),(1505,6308929606),(1507,68727060521013),(1509,6308831299),(1510,14647093138680357363778),(1511,382841706615603229),(1512,6107603012),(1513,499930348118155272),(1514,58829375496247),(1515,8389091357),(1516,8389533773),(1517,69826572410959),(1518,14315236413278399889412),(1519,69826572173359),(1521,138553968263222),(1522,5704917069),(1523,292768064398032925),(1524,571987942693027871),(1525,46734747738185),(1526,69826572312638),(1527,34156213048128250493419567),(1528,6107602964),(1529,869299194237984938),(1530,101553938298221154844344368),(1531,16040583295),(1532,696393),(1533,1486240109874995269),(1535,1024077),(1536,571989592027619353),(1537,51682549948447),(1539,15906349181),(1542,101167217483883),(1544,11216124833512066236456),(1545,3136198724349883392025),(1546,959372836119945369),(1547,1071986469458370723),(1548,6936804533557734703141),(1550,103366442524693),(1556,1080966173539803194),(1559,131954281758845),(1560,1121528811856904388),(1562,2576143350272564686569056923418630),(1563,1004412131129745566),(1564,70126220762172394527023240),(1566,864788446912536744),(1568,873787398823288983),(1570,7969853728537095381128),(1572,8892402629997260972201),(1576,9335137999663073337517),(1577,128655746875517),(1579,8707921659766498492578),(1580,1745068),(1582,1135012671898730661),(1583,9372026958915654115383),(1586,2210970833029067331860461986643972),(1587,314470623812424791535372075014),(1589,15905824828),(1590,112163139592373),(1591,72846562344937562890952873),(1593,56826302738952798155849876),(1595,4464440851153048338457),(1596,101167217672253),(1599,1541591888941272553707278082113540),(1603,869298094726373530),(1605,6936804533563641110676),(1606,72846303896839356083912840),(1610,8892249483967611707561),(1611,954868680696004658),(1612,116560715268116),(1616,116560715472954),(1617,869298094457921700),(1618,131955623329875),(1620,8892402629995650359472),(1621,129758144225455),(1622,1144046262451945540),(1623,138554573144173),(1624,9297915686061095739445),(1626,17114677347),(1628,9371765743541136859193),(1630,918840439003709588),(1633,918837140468826260),(1635,918840439406518426),(1636,6863008542919232012345),(1638,1144028117624897718),(1639,8633941017688204460089),(1642,1080969470866358308),(1644,810731503931039785),(1645,12148048029),(1647,138552693194835),(1648,7822284280644410130516),(1649,9150395774467387613225),(1651,7822257256847622438975),(1653,1135006073419169829),(1654,8633941019887630368831),(1655,572011032705695799),(1657,6936804533558607257673),(1659,1144046255204180077),(1661,7527118359970660556956),(1662,131956831395949),(1664,819738703185780789),(1667,614076294640320205283031974036),(1668,1116992771199557683),(1669,8633760831919855648823),(1670,9371810779537410564153),(1674,1035933479894769727),(1675,103366241058837),(1680,869298094726373546),(1682,1144030867007455301),(1684,139652205445246),(1686,959372836052836505),(1688,1035933479626334271),(1690,9372081028500267327595),(1696,1085489569477435545),(1697,954862088324022309),(1698,963146972382850174830203944964),(1700,138554169589859),(1706,116560447037494),(1709,68726054101069),(1710,8389304349),(1711,1144019870951653501),(1714,138554573168812),(1717,116560312819764),(1718,103366643802266),(1720,126456723619965),(1722,126456320917629),(1723,8892199941622327484576),(1726,16913400038),(1727,16108011645),(1728,1035930177400324161),(1729,1035933479492067385),(1734,1080992565644075062),(1736,8855392028460267176034),(1737,1080992565509857332),(1738,116558635663509),(1739,35738087776281),(1740,72846562340420768117424284),(1741,53881774465077),(1742,4169256925424154697760),(1745,15436775444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6141a880ff1089 0x17fc6d180bb023a 0x6942ac85d70166 0x5dc05b85170b0e) (w 0x6e406740ff867e 0x8ec352846b0bee 0x6c62b418585c6 0x4740c286831562)) (q (w 0x123c13f84f90b6a 0x175c03680ff0e42 0x13542ac81a509a2 0x6c415a8125098e) (w 0xec0bb80b70a2e 0xe6c03f40ff867e 0xcfc2c380ff0de6 0x69403481310166))) (q (q (w 0x2dc036803b0ab2 0xbdc38240ff82ee 0x209c4b7894501ee 0xffc23b814500aa) (w 0x276c17b411d86ae 0x47403f412580aa 0x2cc19f82cb0b0e 0x15640d280690262)) (q (w 0x5dc05b84b70076 0x17f201dc0ff0e8e 0xa410f407f8736 0x15940958434816f) (w 0x1c144a788231286 0x225416085970dc2 0xdd463685170126 0x1ccc179807f016e)))) (q (q (q (w 0xcfc23b81a50ab2 0xa401c85a90166 0x1c045ec81248127 0x5c0678c72816f) (w 0x107c0cc82b1027e 0x27441f1807f029a 0x1cc4014833f0736 0x1a4049803a80ff)) (q (w 0x22442f6403b82ee 0x342448840698376 0x238427289588127 0x1b942ba800e81ff) (w 0x47602a8a40801f 0x1d9a098c0551331 0x15402f414580aa 0x53602a85f880bf))) (q (q (w 0x1f20bbc0550eb1 0x1da203ec03500aa 0x1d6a0c2c03500aa 0x21f20d8c03500aa) (w 0xfca100c055006a 0x25fa10fc03500aa 0x1d3213cc03500aa 0xd43a9427f806a)) (q (w 0xad601a874e852b 0x22171c0350ea9 0xd43ab4009806a 0x15401a8b2685db) (w 0x15401a813a85e7 0xbde01a89b48277 0x1fa21a8c0351681 0x321dec03500aa))))) (q (q (q (q (w 0x1541c8400d806a 0xfce01a852c8723 0x30d21ccc0550731 0x319220cc03500aa) (w 0xd41ea442980aa 0x15423d43d580aa 0xd45bc4435806a 0xd402a8b1e88f7)) (q (w 0x15401a8c668903 0x15401a8a58891b 0xd402a8064891f 0xda601a836880cb) (w 0x35121cac0550729 0x1544d944b7806a 0x15432a44c7806a 0xd1e01a83468993))) (q (q (w 0x187a279c05517b9 0xd41bc44f9806a 0xd402a825086f3 0x13f602a8c7e84a3) (w 0x8a2020c0550081 0x2d9a114c055006a 0x1a0227fc03500aa 0x11f2296c055006a)) (q (w 0xa23ec055006a 0x15426c400380aa 0xd402a873889b3 0xd402a80cc8a87) (w 0xd402a87b8819b 0x15401a84ea8adb 0x15401a827c89d7 0x15401a86b684fb)))) (q (q (q (w 0xd402a80608adf 0xd402a82ce80c3 0xd402a8046859f 0x15401a85be808f) (w 0xd402a85ae8b3b 0xd601a810c80ab 0x4362c486e51af9 0x1b944a382a9115d)) (q (w 0x1b8c0078b9115f6 0x16bc05080fe8b5f 0x4340ae86e70dca 0x1b8c0b28afa8143) (w 0x22bc075800f128e 0x2845c887410602 0x472050c6e5021a 0x1b942ae40ff8402))) (q (q (w 0x3c3718afb0dce 0xc0613f811c821b 0xd042ab86f908e9 0x11d60508ae48683) (w 0x4341a086e50aa9 0xd0623a86e30142 0x12240298c310e69 0x14d405d843f0122)) (q (w 0x24ec4a385a917e2 0x7dc596834d12b2 0x24649d8a3f115e 0x24446487fb0aa9) (w 0x238451f88af0ab6 0x1d1405086e51276 0x2461a0800f021a 0xd340d2826305ad)))))) (q (q (q (q (q (w 0x5d459742d78e8a 0xae449d82d70afe 0x97c12d82f111c2 0x2e4440e83b30e22) (w 0x1d1400780a10b52 0x2442c9889102ba 0x1c720bac6e5021a 0x226446f85330b36)) (q (w 0x2e4457d86e70572 0x53c2c981a7001e 0x4340ba85570dc6 0x1b84048815d0142) (w 0x43404885931122 0x3c37280a10b52 0x24614a821e801f 0x148a050c22d00dd))) (q (q (w 0x23f2086c72d07c6 0x53e57c88cf19c6 0x57632286430239 0x257a0bac0930dc1) (w 0xc2c47c4085810a 0x27f212dc95f11c6 0xb5e046833507ca 0x1d22042c1a70109)) (q (w 0x1dec0a241a78402 0xd063ca827885e3 0x30da1a6c3431915 0xc9445b4187830e) (w 0xc4e1898c00864b 0x42c10081470325 0x66c620811a8327 0x66e11c86a88237)))) (q (q (q (w 0x76223ac67704f1 0x1b4158822f0ace 0x146427a801083b3 0x253a244cca90a2a) (w 0xadc39344f593f2 0x24e45fc892a856f 0x52630581488a47 0x12620c0c33b0301)) (q (w 0x872286c4590a1a 0x1e210dc21b04ae 0x115c10d81e7007a 0xcec286806f09de) (w 0x3e43eb403d809a 0x1164266849880f3 0x440f5821b00de 0x79e026833b007a))) (q (q (w 0x7ae2368513092d 0x2a1207ec34901f9 0x243df421d8642 0x1b7415e82bf0bde) (w 0x36606c80fc84af 0x23ea07ec323115d 0x111a19dc9210622 0x32418042ed85da)) (q (w 0x1ddc13c43018182 0x116602f87d2888f 0x114c2f7446d8a12 0x13be0c2879088a7) (w 0x642286c47b0bdd 0x114453b44ef89de 0x4de09b836e8aaf 0x1ef22adc7a91185))))) (q (q (q (q (w 0x279413c455d852e 0x32c171877c8acf 0x18ac61e86d48aff 0x29605282f88b5f) (w 0x20722dac2b304c5 0xf9441d45bd98a2 0x16fe19785190a2a 0x1eb22e1c3491371)) (q (w 0x2244592407d80fa 0x238460e8bf08ba7 0x10242e489591546 0xa44a386d5081e) (w 0x175c34883e31216 0x4428a872f0b5a 0x103e49d83eb07da 0x2384173833f1399))) (q (q (w 0x25642ca8aa302b6 0xc5448582c1077e 0x1b8c4ab840f09aa 0x16f41f488f707c6) (w 0xfb400885150d22 0x6ba207c02907d6 0xacc13188e11a02 0x255c20788c9139e)) (q (w 0xf8c48583e90dc6 0x145439785bd12b2 0xfac1f680110d22 0x10242978854835f) (w 0x103e1f583ed0022 0x162c59480630ba5 0x1cbc20781af18b2 0x14543488029128e)))) (q (q (q (w 0xb041f583ed0022 0xf8c48583e911ee 0xa45928946835f 0x2154031840f9122) (w 0x68c20885150582 0x6bc485801111ee 0xf8c1f583ed07d2 0xfa60078956835f)) (q (w 0x22b448483171801 0x2f1c1ea88de87d7 0x10843a3809e8ba7 0x694199839b07ba) (w 0x13ac3c684b4813f 0x19408e81310e32 0x195c4318948896b 0x26f407a44eb8c66))) (q (q (w 0x31b44e781790346 0x145428c8747192a 0x8a611482e081eb 0x1a3a170c6e911ed) (w 0x107c4e78aa102f2 0x1a0c36941798566 0x178e5ff80fe8bbf 0x5cc53f45f593c6)) (q (w 0x3c607882f90bef 0x1e4217cca070c71 0x3bc0a3816305c6 0x29944148d970356) (w 0x252447a85291472 0x254439d88070dd6 0xb6c522880f167e 0x253418e82bb06ee))))))) (q (q (q (q (q (q (w 0x2424551894f001e 0x340538b9c8357 0x10042018a91028e 0xffc4a883ab0b4a) (w 0x242415d837705b6 0x2bfc007894d063a 0x364a583570356 0x5dc0c285030b6d)) (q (w 0x99c3d1812f0f12 0x2a440d68161014e 0x112c522880f06c2 0xb6c0a3800d0802) (w 0x253418e84030576 0x2542006c377001e 0x341d583c10d76 0x251a006c3ff06ae))) (q (q (w 0x52c1ca412f8dda 0x6ae4ce81e282c3 0x6ca0f1c6e912a1 0x2a8c48442678566) (w 0x140e09788f48757 0x3c4a685298616 0x161c10d806e8b6f 0x1544026860501b2)) (q (w 0x17f616987028bf3 0x66403c46178bda 0x154c06c81e700f3 0x79e2db88de8333) (w 0x802106c1310419 0x19bc23445b7860e 0x1b5c300894688d3 0x1d1c0f3830308d2)))) (q (q (q (w 0x186e4a888c70566 0x13ce3bf820109e5 0x31b428c84830c35 0x252c18f82b31aee) (w 0x22b446381a513f2 0xc4418b83151236 0x3c4a6812f11ea 0x25320f3c1e70606)) (q (w 0x1f221f5c00f07d6 0x1cfc2c989c104be 0x2f52241c94f04bf 0x5448488f50b52) (w 0x16244e0881d04aa 0x1cfc4a48483041e 0x191c00ac94f0b26 0x52241c0150e02))) (q (q (w 0x17fc4a345a9954a 0x1d1c2d486cf0c37 0x16a6241894b0a36 0x345a30ec6510261) (w 0xfac0dd81090736 0x25340808aeb01d6 0xd64291461f801e 0x16a4495861f115a)) (q (w 0x252c14682b3118e 0x18cc65445238906 0xdd463687030a32 0x18c65528ca88b53) (w 0x18de00a84831296 0x12140c5885b0215 0x11438086330912 0x24ac02880f5118e))))) (q (q (q (q (w 0x22b41f586370a36 0x79c29185a9105e 0x120c4a58747002a 0x9241b4410b85de) (w 0x1145d783ff0c3e 0x79e34789468317 0x1c1449c8bff0249 0x79c0ce85d70a9a)) (q (w 0xffc0c5892b0a36 0x261455587470596 0x1c641eb87170b2e 0x120c4a5810b0cde) (w 0xcf42344125802a 0x22b419f84208317 0x231c0f38125033a 0x1c641df87470316))) (q (q (w 0xe6c00a84831296 0x42c33789851212 0xacc19e841e8217 0x540858700824b) (w 0x254200ac947015e 0x5600a80af95fe 0x253c49c8ac900a9 0x203c2eb85c918b2)) (q (w 0x3c4a6801511be 0xac4208840d0826 0x2c4202ac2b3118e 0xefc02a85970b5a) (w 0x2fa42f1405584f6 0x203c5c58b431592 0x5f44a4410b8572 0x1c420f3cad10317)))) (q (q (q (w 0x252c27a82498e6e 0x156204841300aa 0x253c315824f1039 0x1ac431986470a8e) (w 0x93e146894b0d66 0xf844a78b8d1211 0x1b144638011162a 0x93c15985150d96)) (q (w 0x3c4a6801511be 0x254402a850104f6 0x9245e3894e849f 0x242400885151296) (w 0x15412783e307da 0x237c209827b0812 0x19740f34055802a 0x1cfc28a850f1296))) (q (q (w 0x221439f818a8493 0xf7c0aa418b8a02 0x180456388c682ab 0x24ac2758b15128e) (w 0x24e400a88df0a36 0x62e0c5894b0cd2 0xd6c0a1856702d1 0x2ad45f4877f13d2)) (q (w 0x197428c894b05b6 0x554484818b06ea 0x9241f288f50572 0x3c4a6801511be) (w 0x5a657f8951077e 0xefc3c5873f03cd 0x252a0c5caff12a2 0x5a60b4818b0b7a)))))) (q (q (q (q (q (w 0x5a44a780550c61 0xf7408588f480ab 0x203c2e9890913d2 0x253c1df801511be) (w 0x150417b86e08217 0x42c4a5418b81de 0x2bfc0b4895100aa 0x13b4287885080ab)) (q (w 0x242438c81550a8e 0x5440786a70ba6 0x25440b4894f077e 0xeaa085c05515fe) (w 0x42c4a5851502aa 0x237c0b4894f00aa 0x5446f8529002a 0x20aa02ac00f129a))) (q (q (w 0x197428e841f0346 0x2cdc099410b8e7e 0x8bc03a80110946 0xfac47a40758466) (w 0x253a099c3350692 0x42a0b4c9f90b26 0x27e44a780550b1a 0x231a085c0af0266)) (q (w 0x5446f810b0f3e 0x253c29981691292 0x274a085c05513f2 0x4ce3a38b150d96) (w 0x4cc35086c51321 0x252c3c587470b7a 0x253a085c0550216 0x4ce1ba810b0e0a)))) (q (q (q (w 0x253a0b4c0750c51 0xdba0f3c10b154a 0xdb456a862900ea 0x2a8c484813303ce) (w 0x237c085894f00aa 0x42c4a78415002a 0x1d615c8bb480ab 0x1544a386830829)) (q (w 0x206452b848e8217 0x207449c823d089e 0x5446f880f0b12 0x1a0c4a4810b129e) (w 0xf9c3cc413380aa 0xc8c47a88c7115a 0x1a3c099830b0642 0x5446f800f129a))) (q (q (w 0x1b62099c94700aa 0x1d1c40e82b10c36 0x79e099892b0a36 0x22b451e86df15f9) (w 0x3c4a688c70642 0x1c5c4a842499272 0x35042ac84bf0b2e 0x24ac28d80550cde)) (q (w 0x76401b424f8266 0x92462c839d0e02 0x237c5518909049e 0x4cc4958077002a) (w 0x253a099c1e7129e 0x42e09982590216 0x6244a483bf15a1 0x252c2c7881d047e))))) (q (q (q (q (w 0x1c044a7873f0216 0x1f414d41338c66 0x1abc5d0817304d6 0x1e7c5378ad10d3e) (w 0x4cc0d1823f1292 0x19bc00a88df07fe 0x253c085894b00aa 0x1c4200ac6330e02)) (q (w 0x1cfc00a881d0766 0x78c085894b09ea 0x200c46f4015928e 0xd840ee821880ab) (w 0xb041bd8a3915ea 0x27746ca8a4680fb 0xf0403e410b8666 0x147c22285f480fb))) (q (q (w 0x27e40e24133901e 0x246c4ea89088313 0x8bc0e041c5802a 0x1c141ba841502ae) (w 0x541778713038a 0x70649c894b18b2 0x1db4484800d00a9 0x246c4a581c1129e)) (q (w 0x15649c8189002a 0x2d440e487c70e19 0x15428141898532 0x28d448d4055815e) (w 0x1db44a741c1802a 0x252c00689090382 0x2082006c0151236 0x2ffc09984b504ea)))) (q (q (q (w 0x27a4382838d1556 0x203c22287191412 0x3c4a6831100aa 0x5448d80af0796) (w 0x4cc401894e8267 0x364a5800d11be 0x140a099c2d10a71 0x17a423e400d801a)) (q (w 0x16ca0e0c5350192 0x4be0578015025e 0x320e2c16f0bed 0x2fb405741d993f2) (w 0x1e340c88405098e 0xf245e7880f0262 0x4bc15c844b0a0a 0x5448d800d063a))) (q (q (w 0x2be02a800f129a 0x295c17c852d0d59 0xf2428f87130c92 0x246c00680af17ca) (w 0x9f20eec055002a 0x9e40f1c80f0c92 0x36740ee895117da 0x293407783c9179e)) (q (w 0xc7409782b90896 0x246c00680af00aa 0x776007894d002a 0x7740b181e30f19) (w 0xae4077844b015e 0x345e78a4d0a0a 0x253418e8055025e 0x140c00a891b001e)))))))) (q (q (q (q (q (q (q (w 0xedc05d834c815f 0x22b40b1c81d14d2 0x237c1938329118e 0x246c0ec894f015e) (w 0x3c4a68055002a 0x216c532890883bb 0x7541988cc311ea 0x163400a891b02c6)) (q (w 0x2bc46f881d076e 0x29a405d81d9129e 0xef4101416380aa 0x10140b380bf020a) (w 0x1dec0b188c70532 0x112409881450f1a 0x207453b8a69047a 0x253c097880f179e))) (q (q (w 0x246c00680af03b2 0x360ee8055002a 0x36006855700a9 0x5622780470a69) (w 0x6f406486df16f5 0xcf40eb4047863a 0x1561cd82eb05ce 0x17c2057c2bf0529)) (q (w 0x1df40bb824b049a 0x14ec36d85250196 0x13fc29a40bf8a6a 0x41636d85e68197) (w 0x2e005868919f5 0x9e2052c0a90149 0x52c26c412f81e2 0x7245bf821d05b2)))) (q (q (q (w 0x59e33a81b482c7 0xfba0dac31d176d 0x18bc315817f09ee 0x2bec4b641bd8956) (w 0x7762a7891083b3 0x8da0f1cadd00dd 0x111c11141e794c2 0x27a42d084ee8433)) (q (w 0x32111cbe7080a 0x4c49842378052 0x14dc06284fe8027 0x1cbc15b42498a6a) (w 0x9660d887de849f 0x16e20b4c1690c55 0x170415584230a5e 0x1cbc34287270cda))) (q (q (w 0x5d20d7c6e9035e 0x19c4914175801e 0x19e007866111fa 0xdec4ac8c6b1955) (w 0x9ae374890b12b2 0x9462ed85dd04a1 0x111432986510dc2 0x9ac008815f0e06)) (q (w 0x2564409837b0622 0x242c47b82c112ae 0x1bac1fc86e90a4e 0x3c014800d035e) (w 0x9ae0d786e9123a 0x47415c847b0dc1 0x1bc172814111c2 0x128c108820b0146))))) (q (q (q (q (w 0x16bc3678367095a 0x305c31586290daa 0xfd431986530ca2 0x1bac47b89591026) (w 0x55c34b8515035e 0x1cbc13586e90a4e 0x73c014800d0d0a 0x1cbc40340298dd2)) (q (w 0x242c188807c8147 0x255c4ac88f7123a 0x1ba4007872f0e4e 0x6bc0518029049e) (w 0x244a014c6850dd6 0x3c377407d9962 0x6be00788b48147 0x25020e7c00f11cd))) (q (q (w 0x3c499420b801e 0x93e007896a8423 0x23f2135c00f12c9 0x3c4af427b801e) (w 0xb460078922856f 0xd5216dc00f119d 0x3c59042e7801e 0xd360078a9c8663)) (q (w 0xa1a1aac00f1751 0x3c0564287801e 0xfe007803e815b 0x24a1b3c00f16e5) (w 0x3c6834093801e 0x53e007814e86d3 0x96a1d5c00f0871 0x2e9c0eb400f801e)))) (q (q (q (w 0x34e03780d3197a 0x360a12dc5730019 0xb6a1dbc3ab0dda 0x34340ec43bd8dee) (w 0xf5e65c81d88793 0x82a1f1ccc903b9 0x23c410843e59066 0xfb666782b687d7)) (q (w 0x9aa01fc029007d 0x280440f433b8676 0xdae19e836a87df 0x721fac73f0fd9) (w 0x17fc0f5401d8762 0x3662a980d883d7 0xa12005c3330015 0x9427e406d80da))) (q (q (w 0xfe601384fe850b 0x1bd20cfc605033d 0xccc0a444098e7e 0x1ce0df80728293) (w 0x39a0dfc0230601 0xc741c340e784c2 0xc7619a84a08603 0xf21c3c7471029)) (q (w 0x288c13e403d8aa6 0x16620b805884fb 0x5e204ac5530129 0xc2c03a4179867a) (w 0x6000800280eb 0x942001c4cd0985 0x12a400642518dba 0x104e258800c881b)))))) (q (q (q (q (q (w 0x3220bc4af0019 0x15dc00644238aea 0x111e2bc800c8873 0x32225c57b0019) (w 0x16ac00644698b4e 0x120e2c1800c88fb 0x3209cc1390019 0x15c40064135826a)) (q (w 0x12262c2800c890b 0x32247c5810019 0x38400644a18afa 0x3862af84b2801b) (w 0x5a09fc55f027d 0x157c2ca40178abe 0x76396801c8947 0x5e20b4cc1702d1))) (q (q (w 0xaf400041798c02 0xa6e14d82a08003 0x10b2128c6db04a1 0x53a150c3031706) (w 0xad2254c42d063e 0x175449f42b581de 0xadc31a826a8957 0x12be5de8920895b)) (q (w 0x1972258c6ed04f5 0x1ba259c7110906 0x862241c4890906 0x1624143421984de) (w 0xa1c40184ac8913 0x73c1b38888896b 0x82c29081dd096a 0xa1e14384470912)))) (q (q (q (w 0x93a184c309035d 0x12b414380370eda 0x122609c836e850f 0x1e3a256c13f0169) (w 0x67434741ef83de 0x125c27d8ad6896b 0x10e4225806e892f 0x130e51284b6897f)) (q (w 0x111a266c76d03b9 0x5541b744eb97e2 0xb2c19083bc89db 0x14f400c802e8643) (w 0x1564026849102b6 0x134425184be8033 0x126440e85f902b6 0x48c47b86050436))) (q (q (w 0xbe2ac804d034a 0x7a42358071162d 0x13462ac81a5009a 0x694091801911ee) (w 0xc0c0178559009a 0x66216814f0756 0x14e2017c1ed11ed 0x10fc22b83e51aaa)) (q (w 0x18140f4849500e2 0x4409180bb11ee 0x144418181a5005e 0xeac2ac827b0032) (w 0x7d2038c14f009a 0xbc03884d108e6 0xc0c13d80190a22 0x1ba017c14f0756))))) (q (q (q (q (w 0x48c302821b02b6 0x23dc0268559034a 0xeac18180190a2e 0x66017827b029e) (w 0x2342898843021d 0x10b2017c60b0566 0x23fa00cc27b0032 0x199c3c580719406)) (q (w 0x43e1d5837504f6 0x3045b2827f09b1 0x7ec16f83e50192 0xeac30c800f0d8e) (w 0x641f588d50ffa 0x15c159810e8247 0x15e0a783ab0606 0x1b1c673844f0b39))) (q (q (w 0x6e4110823b06c2 0x7a409181bb0396 0xdd43fe814f0352 0xfac13d88d50cce) (w 0x1ba41eb88990032 0x43e1d583a111da 0x3c6c686710d5d 0xc0c10b828d0b26)) (q (w 0xf5c13d8667029e 0x111a091c3ab0dd2 0xf5c1df81a9805a 0xa8410481228373) (w 0x1ba408781db0372 0xeac02b814f0766 0x199c1ba807104f6 0x1fac368405784f6)))) (q (q (q (w 0x4407683d70a5e 0x12a415987dd077e 0x9ec0a783ab00ae 0x23fc501866680af) (w 0xeac02b873f0e8e 0x3a02bc37504f6 0x102c47f81f114aa 0x22404683750e7e)) (q (w 0x3e1d5814f054e 0x234144846f0bf5 0x23400782a0811b 0x7b410b83d30036) (w 0xeac1818057054e 0x23dc00c827b029e 0x1e2c1ba8070801f 0x180447b40578756))) (q (q (w 0x53c007805711f6 0xeac133814e801f 0x9ec2168303001e 0x141c32f813080af) (w 0x9e4323829b0d66 0x19e44f482010f4e 0x7dc1d583ff0e32 0x23fc42e87fd029e)) (q (w 0xf5c46a801907d6 0x9ec02b866705c2 0x1c6c17083d70b4a 0x2072046c2e107ae) (w 0x3b639f8263055a 0xeac007814f011a 0x11ea046c27b085a 0x5ac0b786db0162))))))) (q (q (q (q (q (q (w 0xe4c1c885ed023a 0xd2c16a82d3059a 0x1ff4359850700e2 0x1aba038c8ff0c8e) (w 0x191c42e80710e2a 0x107439f828d11fe 0x69404683bf0842 0x15c33382e107ae)) (q (w 0x10b41d58303001e 0x641f5827b11aa 0x6620b8628801f 0x98a02bc3b50b85) (w 0x23a2038c2ad04c2 0x1c440e408d954a 0x53c1d580718e7e 0x14bc5358d648163))) (q (q (w 0x6942ac8b17188a 0x27e4474410f809a 0xc2c33380b10247 0x2a94127416b801e) (w 0x1c603886648373 0xc0c0388593021d 0xdca038c14f0756 0x1c04127410f82d6)) (q (w 0x207c32f811c83b7 0x18cc226885d0402 0x18cc2f9824f0422 0x2e2c2fe826b13c2) (w 0x9ac319824f1556 0x3c0e780710162 0x1c60b5810f07ae 0x3c2168309039d)))) (q (q (q (w 0x1a8439e80568163 0xeac0dc80578566 0x43e0a780b100e2 0xa120b5caa303b9) (w 0x17ac2f985dd0496 0x1c402b808c8373 0x3c18583ab0162 0x9e202bc10f029e)) (q (w 0x23a2038c7c11556 0x3c1858705103a 0xecc1568426811b 0xc0c0d2873f011a) (w 0x23a4058814f0756 0x236007830b0e0a 0x1bc04a805914d5 0x16658b81830b0e))) (q (q (w 0x55c04ac40d00dd 0xc2c470410f8c52 0x3b41d541e9801e 0x2341ba814f0162) (w 0x7c6016842283db 0xc2c58088eb07a2 0x22c01741f5801e 0x356c05f402f833e)) (q (w 0xfac2278a790db6 0x2c408083ab005e 0x53c0f487f900ae 0xc2c0f688e9070a) (w 0x7d41f2808d001e 0xc2c0f68122805f 0xbe0178667001e 0x2341ff80b70ccd))))) (q (q (q (q (w 0xc2c01781ed11d2 0x7c2017c3ab001e 0x316202bc8eb077e 0xc2c580805714d6) (w 0xbc1f281a5001e 0x2c4046837504ce 0xbe18183ab029e 0x11d200cc6950031)) (q (w 0xe7c09b40578cf2 0x104c20681550022 0xac60b8629082e 0x9ac32381da8117) (w 0x2de017808d849e 0x53c058878b01d9 0x27e413540bf8756 0xbc05f808c81db))) (q (q (w 0x69402c8692811b 0x154c06c8605009a 0x2fe209862880b3 0x48e01483671649) (w 0x234091820707ad 0xbc00781cf0572 0xc7c1c38154801f 0xacc18183e90c02)) (q (w 0xeac0a780b1011a 0x3e017800f03ba 0x73c21c839f02d5 0x99c007878b049e) (w 0x234181814f0162 0x32017c02f0756 0x23609a80bf133e 0xac0aa84890021)))) (q (q (q (w 0x261a058c39b0032 0x1034317412382d2 0x85c3058050826f 0x1734213414f842a) (w 0x12fc63682b10cb6 0x10446cc416b8872 0x218c105419f8346 0x68e14382b70422)) (q (w 0x2c620f4c1731805 0xc9c46941ed83f2 0xefc01641f1924e 0x81e3a581dc83eb) (w 0x4fc0448ad900e5 0x203200dc01b145a 0x121c48740898e4a 0x166c0168b3f19da))) (q (q (w 0x247c24389208413 0x15a2104c209042b 0x1cc00b42178dbe 0x256a06fc22b01be) (w 0xb44b4421b805a 0x25a41e2890e8457 0x9861af856a8477 0x26ba131ccb50dc1)) (q (w 0x17643bc42198432 0xa1647589631202 0x256a146cb310059 0x180c480429b8112) (w 0x23409c86868543 0x8dc375800e811b 0xa9e1e18430801f 0x28b2057c2bd015d)))))) (q (q (q (q (q (w 0x24fa156c8871b2a 0x2b82166c93d090e 0xb3427580bb03ea 0x207422386bf1a4a) (w 0x290c10541f58b12 0xb3615b821104d6 0x19c45d081730431 0x24f210cca6f15a2)) (q (w 0x364410c892f145e 0xb4e2f681cb0386 0x12ac16ac44f0d7d 0x52009c2d30026) (w 0x247c497893d008e 0x4c36e85d902a2 0xb340bd8117076e 0x4e1ab858903ea))) (q (q (w 0x17b40e581c30431 0x562ea88dd0bb2 0x11e40e858f01bd 0x162449882d5127d) (w 0x19c45218ce0822f 0x162408b817b0d9a 0x4e2c4860f0026 0x260408bc2590cfd)) (q (w 0x2fe449f417b81e2 0x2a0fac5891262 0x16943e5400b8b1a 0xb3638681cc84b3) (w 0x136428484c70d65 0x192c23686b085a7 0x151216ac4f9098e 0x184422382df8aae)))) (q (q (q (w 0x19dc02b87951326 0xc2623e801085c3 0xb84185c80d088d 0x4c1e583cf0b12) (w 0xd2009c1a903ea 0x246440287150a3e 0xc2c47783d90b12 0x7142b641f58352)) (q (w 0x162448c86770cf2 0xc2c17783571242 0x24620fac1a903ea 0x4c48b858917f2) (w 0x25143518a788027 0x4e00989370b12 0xb044c080f10a59 0x8bc0de42e18622))) (q (q (w 0xd7e1d3881d037b 0xe160478a0b11e5 0xab2169c7cf05a5 0x117c06f801b019e) (w 0x6e1d3881d088e 0x2fc206fc589155e 0x291c1c283878176 0x7562c481d50dda)) (q (w 0x44c24882f50709 0x2d4172846b0216 0x277457087b31b2a 0x75401683bf153e) (w 0x2d610a83a70b12 0x258c4a2862712d1 0x171c0238589016a 0x111c1d486c9103a))))) (q (q (q (q (w 0x11e1d3801301be 0xab205ac2f9034d 0x37e52382e50686 0x11e023829b088d) (w 0x48206fc3a701bd 0x24fc47285d91b36 0x30413e410b92ba 0x1f9c02b8a690192)) (q (w 0x23e0478b870602 0x2d200ac0151279 0x1ab43fb829117ca 0x23c00a851f0d5e) (w 0x23e0858477002b 0x335415e81cb0431 0x247c46c851f1632 0x23e085808f1232))) (q (q (w 0xfe410f81c5179d 0x2c6422482bf015e 0xbe40e581c302ce 0xf242ec8cad0bda) (w 0x25144b486a311d6 0x23c413892712c6 0x20fc34f8218811f 0x147c54684b0816b)) (q (w 0x42e1b381cf0416 0x2472047c357011e 0xfa44ad8955002a 0x561ab8477011e) (w 0x2574320883f0add 0x266a047c9db0a3e 0x7043e087e50fce 0x147c31a864b0c92)))) (q (q (q (w 0x12ac257808f13b6 0x541438d93076e 0x23e02385890026 0x23c4b1863512d1) (w 0x4c2c48047002a 0x11e2ed81be802b 0x23e224867d0121 0xb1c16485eb0e96)) (q (w 0x1c6c37085a50b46 0x3294487823b0bb2 0x248440d895d127e 0x2fea089c0150b12) (w 0x1f3c04d82091456 0x1ab426e84bd0a12 0x48633887171346 0x19c40b3c6ed1565))) (q (q (w 0x2f9416685f2834f 0x2f3c1bc805d08a2 0x1bb41f6405d8eea 0x1dfc13c805d0383) (w 0x1c6c3e086130b4a 0x24f44868ced0a3e 0xb2c0d38817123e 0x17600a85890226)) (q (w 0xb243a5808f0d7d 0x1b842d285a3058e 0x243c40d851f0e36 0x5411d895d0bb2) (w 0x1742c484ab095e 0x33b40e08bce811f 0x1f9c100863509b2 0x12bc4f987c10fca))))))))) (q (q (q (q (q (q (q (q (w 0x17404785890956 0x214103405d802a 0x18d4090408585a2 0x1c941a7808f88ee) (w 0x44c3a5890c8227 0x4c02e891d0e4a 0xa5c0e6405d802a 0x84a089c6b30e1a)) (q (w 0x1f3c08985090ce6 0x295c22484b70f26 0x186458c82c7195a 0x1a8c48a86350bb2) (w 0x249c4b1894512d2 0x1624165805d104e 0x17600a801308ee 0x3294472848b121d))) (q (q (w 0x23e04781a792ba 0x1c6c2cd813b0e95 0x243467683b706ee 0x23e047893d11c6) (w 0x23c48f84af0241 0x2160428477034e 0x2144b186a303d9 0x54009858900ba)) (q (w 0x45c1e6822a802b 0x281c3f38611088e 0x542c48ca50616 0x166c504803080bb) (w 0xc62c4893b088e 0x168402b879505bd 0xc433b8611088e 0xc2c018c05d002a)))) (q (q (q (w 0x7945bb405d83ea 0x21618c81c9107e 0x111a047c6ed005d 0x10bc13041218b36) (w 0x152c5df8467192e 0x246428f859b005a 0xc1c0d887c5088e 0x240c28f86770cf2)) (q (w 0x162401889191242 0xc602e801308ee 0x2aca09dc1671b01 0x174018813b1776) (w 0xe64125888c8063 0x10045f389ed0dba 0xa441e382751302 0x111c3ea85570a5a))) (q (q (w 0x209c1ab86110dfe 0x25143518a070542 0xd7c06488ea80bb 0x25140a0823f14d2) (w 0x4b42b1413b8b12 0x136407784e10f06 0x166417c84e71786 0x1f542ab813b05aa)) (q (w 0x209c0098477088e 0x16244b48945124e 0x25a402e86a306ae 0x162400a8031124e) (w 0x240202ec0310542 0xca418888b90016 0x76402e83c903e2 0x2402005c031124e))))) (q (q (q (q (w 0x24540ec892705c2 0x1a8c3088a070c06 0x13e202ec589128a 0xb0407882d50c92) (w 0x209c34d8901179e 0x11dc3018915124e 0x16244b489450026 0x54018800b00ba)) (q (w 0xb041288a708027 0x209c34d8901179e 0x19243018915124e 0x4c03d82f90c96) (w 0x16244b489450d46 0xa82005c00b0062 0x764493800b0622 0x3044201400b8062))) (q (q (w 0x2f942364013880a 0xc61888900802b 0x2a02ec8030015 0x4844df407b8eda) (w 0x1834475412180f6 0x4844a2890112c6 0x24f202ec05d0b12 0x55c40e41218bb2)) (q (w 0xddc476412d8d06 0x9b45da840111aa 0x226401787e7022e 0x24640bd88ee8277) (w 0xbc55989e90276 0x1d0c475413b9132 0x4ec493803f122a 0x1a9c2c4812d0d36)))) (q (q (q (w 0x2c02e88030c22 0x256c34d81a880bb 0x123202ec05d00f6 0x94c0be412d976a) (w 0x195c341862b0e76 0x59e376805c8277 0x87c16488090529 0x1c642ec867d0dc2)) (q (w 0x14842d0861313d2 0x316062845882f7 0x242a0bec5210c45 0x254c4098d1502f6) (w 0x111c0b385891276 0x200c267417b80f6 0x1ec0bd89190a42 0x16240b38891088e))) (q (q (w 0x5f41fc417b8016 0xaf415f869f0bde 0x72429085d91632 0xafc1fc813282fb) (w 0x2d7c1a8811c8267 0x1b8440c8a570d3e 0x209c1e481f911d6 0x1ec40189150bb2)) (q (w 0x5ec4a2800b12c6 0xc6c114407b8b12 0x9b4081417b818e 0x242c470848d0e32) (w 0x1a9c22385a11a2a 0x59c3b688030c22 0x59c48e800b00f6 0x40c301805c8207)))))) (q (q (q (q (q (w 0x1ec09d83e880bb 0x1c42005c00b00ba 0xfbc3fc405d874e 0x9457387f880f7) (w 0x17b2012c0270046 0x17b2081c641048a 0x4ee2ec8641038e 0x59e1cc814d0539)) (q (w 0x44438685010f09 0xb9446282ad022a 0x18cc1d380df148e 0x2c401893f0996) (w 0x207206fc5891232 0xe9c06f85ad0776 0xb0430440df8016 0x6ec06f8b030223))) (q (q (w 0x24f449f88f30c32 0x1cac1dc87130b12 0x12b206fc00b1006 0x2a7c1b883f7002e) (w 0xe9c40e825508be 0x23ea00bc4cb046e 0x44a08ac95d17aa 0x130c3c987cf0a12)) (q (w 0x44e30985d90c32 0x2945e081710121 0x23e42e282c114ca 0x112408a8ba10226) (w 0x8c30985350aae 0x44e2908a790a6e 0x18640dd823912e9 0xb2c089833b07da)))) (q (q (q (w 0x5c58184cb0c66 0x37c401872b0772 0x1aba089c00b046e 0xa5c16986b309be) (w 0x4ac094848104fe 0x155c24e84490286 0x8c08a86130a6a 0x44c2908a790a6e)) (q (w 0x5c58184cb0c66 0x37c401872b0772 0x23ba011c00b046e 0x2c0c011891f17aa) (w 0x200c39583b9002e 0x2c11b80df0a42 0xd8c09582ec8047 0x37e16082a7107a))) (q (q (w 0x8e00586eb0045 0x8c089c58f0335 0x2a011c00b0e56 0x8c1f441158dd2) (w 0xee400b4023822a 0x23da00bc72b1006 0x2244094c6e10572 0x2c0438985890d46)) (q (w 0x4ae08a80230016 0x28e20cdc72b0749 0x242c1bb83c101be 0x17742ed891d11ee) (w 0x204c35189550dc2 0x4ac014819b1132 0xedc11b87130b12 0x454011800b1602))))) (q (q (q (q (w 0x2c1b9800b0dd6 0x6fc08282dc8017 0x37e09986e08047 0x17208ac8251229) (w 0x2c2c9873f0036 0x166c514401b8b1e 0x111c00d8d2900bb 0x4ae00585930b12)) (q (w 0x4ac0cdc25f041d 0x444480412b8016 0x6c08a805d12c6 0x164c2c4803b088e) (w 0x2c0cd812b0016 0x23742cd803480bb 0x4460778164806b 0xa545df80ef003d))) (q (q (w 0x20642ed821f0f86 0xae412c8a711716 0x222405a401f93c2 0x35546c688d50bb2) (w 0x62c02b40b591f2 0x2fa42dd89851656 0x237412c803481df 0x9e408882f6822b)) (q (w 0x45415c82270dc2 0x4462938bdb1716 0x44208ac5930015 0x20641fc411180f6) (w 0x2db45348a770192 0xbc088893f11ca 0x45405a4111847a 0x207402e811111f6)))) (q (q (q (w 0xfe205ac589088e 0x29dc06480c1107e 0x2d44a288eb14d2 0x111c40e8527047a) (w 0x176376805d0b12 0x9dc274816f022d 0x20340168bc314fe 0x111a05ac59b127e)) (q (w 0x1744ad805d0112 0x10da02ec00b0b26 0xef2044c33f034a 0x1dc448240c199b2) (w 0x28bc48240c9920e 0x1ba402e4111920e 0x43444c840e8257 0x17400583450256))) (q (q (w 0x1c4c351812882df 0x17408a88911602 0x174375816f0256 0x4ae2a684988253) (w 0x2c094833d075d 0x5bc073806e82df 0x4a400e89c3067a 0x228a00ec00b00ba)) (q (w 0xb2416388f30492 0x2243708a230582 0x83c581823d0d46 0x5c2c4881d1122) (w 0x74374825f0226 0x1cb409489c30c66 0x5e005805d0e26 0x76005873f00d5))))))) (q (q (q (q (q (q (w 0x17625986630905 0x1ae0ce83e70849 0x82a044c5210a55 0x1624073c2b914e2) (w 0x740e7811506ce 0x76376801704f6 0xfa20b7c01706e5 0x2a00ec017003a)) (q (w 0x16d20c5c01d0cd2 0xf74508419b8f16 0x69e00583350742 0x176005873d00b9) (w 0x276005873d0139 0x1cf404e87ff0cb9 0xcd415986010016 0xaec044409d8016))) (q (q (w 0x33ca044c93b11c2 0x24b4044800b0762 0xfd402e893b1216 0x69c08a809d1122) (w 0x2c00e83350316 0x27602e801c8113 0x62e005873d0335 0x23e20cdc8991649)) (q (w 0x62c0cd85d91a16 0x149c08a801d0112 0x74401809d0b36 0x256a08ac01d0eda) (w 0xa140c5c029007e 0x22400e8115013a 0x43444c82628337 0x62c293800b0336)))) (q (q (q (w 0x7408a8089013a 0xada00ec01d1006 0x1eb457440898f3e 0x11c204ec14d008a) (w 0x9aa086c3390392 0x45633483310f3e 0x1eaa0c5c31303b9 0x9a414f8041015e)) (q (w 0x31dc575844d0886 0x7242f789290bda 0x2c1ff86ff02fa 0x22820cdc13b0bb2) (w 0x2720d3c8ab02fa 0x17bc4948a4b089a 0xffc0e4817d0336 0x27609d85d90016))) (q (q (w 0x11423f80c50a71 0x236c2908a57089e 0x4ec012809d11ba 0x51204ec01d0182) (w 0xaec5258b39179a 0x17bc2f689070c7e 0x4ec2ec81c902fa 0x184c1648248818b)) (q (w 0x237446b85211632 0x11dc09d8025018a 0x7406086a7013a 0x22c204ec1a70eda) (w 0x24f4471890d175a 0x74060876d013a 0x7451e889e813b 0x27445d88c50a42))))) (q (q (q (q (w 0xcdc204409d803a 0x2c0d288d5018b 0x5f406288f28337 0x27400581a50336) (w 0x5f406288f882fb 0x5f6005809d034a 0x6940be80c51179 0x27600e800b013a)) (q (w 0x11341bf82f10155 0x4ec2f7889d05ba 0xdf2055c1c90bb2 0xb72062c2ef1132) (w 0x22242ab8b47008e 0x24340e485211032 0x2264062893d11c6 0x1db404e82ef005e))) (q (q (w 0x440ce8420808f 0x176422a40c582aa 0x11c46588bb118a 0x11e02e801d013a) (w 0x73c29088890999 0x11c1b3805d0416 0xb6a023c00b0b26 0x5c135801d0112)) (q (w 0x164c0238017039e 0x19a409440478016 0x73a02ec0470016 0x11c02e82db022a) (w 0x76005873f003a 0x5e00e8803002d 0x83a023c8030039 0x44c1b382871312)))) (q (q (q (w 0x7400b800b0e7e 0x6c105852102ea 0x44c0b7844706ce 0x11c005873f003a) (w 0x802005c589002e 0x47418389e304e6 0x156c42e8b070392 0x2b240608021021a)) (q (w 0x12fa00bc00b0526 0x33200dc1391466 0x23745ac87e70f82 0x23a446c88e311d6) (w 0x7600583b70042 0x1882023c38b02f5 0xe5451782431612 0x152416082c50586))) (q (q (w 0x1b041ff870314e2 0x235401b80eb17fe 0x23744508d6b003a 0x23a43fc8b8911c6) (w 0x337c546401d8016 0x105400588ff1a92 0x55c25f401d803a 0x235c044c68300bb)) (q (w 0x235412c80351802 0x23ac46e88a11ad6 0x1bb400e802f0ff2 0x23443858934806b) (w 0xae4005821d16f6 0x27600588b7018e 0x3ac04e828106b5 0x2c47f88b719be)))))) (q (q (q (q (q (w 0x17fc0f984be813b 0x1c22060c7470d06 0x2fc40608017154a 0x366a00bc7470d06) (w 0x228c5ff825904a2 0x23bc6aa8046819b 0x41453840479592 0x5c02382b90516)) (q (w 0x2b2442e80cd018e 0x1a0c017809d00f6 0x5e01a86ed003a 0xfc46980e51201) (w 0x1bb400e80171172 0x59402e4017806a 0x23cc0758aa3120e 0x5c4a288ab1286))) (q (q (w 0x1bb400e8683006a 0xd9c07340178016 0x1c2c0568a48803b 0x743418c1305b6) (w 0x76413d8b6905a2 0x5c0e7820b035e 0x246200bc6ed005e 0x2ee41c589070096)) (q (w 0x4845bf88c5094a 0x760058943006e 0x23a200bc6e9002d 0x2f8a01ac00b082a) (w 0xd46a4800b1b36 0x260201ac4150016 0x43c38c848d1132 0x304225859100c6)))) (q (q (q (w 0x23ac34186110d4e 0xb3c37687a111aa 0x23ac18387f90202 0x11e047800b11d2) (w 0x11a02ec1b90e05 0x11e01a80171ad6 0x1240ff81e100e1 0x1f6c23d82f70eba)) (q (w 0x208c4688ceb0dc2 0x117204ec00b0572 0x126423588811576 0x146c04e804d080e) (w 0x40423b85ff0ab2 0x1bb447f8683002e 0xd4023808f12de 0x174453b409d8016))) (q (q (w 0x2760058cdf013a 0x28d413c807511dd 0x2ffc3e083070262 0x21e445e40c78a3e) (w 0xc1c2fa40cd80ea 0x217408680cd01cb 0x301c38440e79592 0x31c3a380e70b6a)) (q (w 0x942063cac910ba 0xae46cd80e781e2 0x31c3518901160e 0x5c03d885d1592) (w 0x11c04780350d06 0x143201ac6ed013a 0x2ffc3ed811d07f2 0x72440c885d1592))))) (q (q (q (q (w 0x1d1c55286ce808f 0x17fc28d8a351232 0x1ee00586831286 0x4741a383530b6d) (w 0x2ffc56482730002 0x217440588c51a86 0x276005894311ba 0x250c0258a351231)) (q (w 0x27449440c78016 0x241c063810100f6 0x23744a1808f1546 0x237400b801d0016) (w 0x763748035128a 0x1453440358216 0x1e2428f8aa3160e 0x176c00482e30f9a))) (q (q (w 0x128c0a08a710bba 0x304278859716da 0x1a0c30887471a82 0x2600582b90bfe) (w 0x207c0048a3505a1 0x2c13d820b049e 0x740e780170dda 0x2fe41054009806a)) (q (w 0x2600e80090422 0x19bc34381950131 0xacc385863300c6 0x238200bc74700ee) (w 0x2c4ac401d8012 0x4741a880de806b 0x1ee42e8ac91ab6 0x1ec36d86dd172d)))) (q (q (q (w 0xd440980fd1032 0x256204cc01d0012 0x247204ec00b0012 0x13424b8a350e16) (w 0x156428d88c90c16 0x1ea023c813008e 0x61c18f407b9032 0xc846a08407012e)) (q (w 0x11c04e4097876e 0x7404c80970012 0x23200ec0090aaa 0xb3a023c13500c6) (w 0x2449d408d93e6 0x2b24099401d803a 0x25e40c86e110ba 0x26004801d07d1))) (q (q (w 0x17742ed8b070045 0x1b7c04b401d8db6 0x7403d40238dba 0x7642e802302a2) (w 0x1f3c5fa4023806a 0x1f040728201048e 0x1ee5c5870304b2 0x23a400489f911c9)) (q (w 0x7c47f40978016 0x2c4ed896712de 0x2423b86ed003a 0x14d200fc08f012e) (w 0x2c00e85d119be 0x2da00fc01f012e 0x2c004801f0dda 0x1bc0ac82d6803f)))))))) (q (q (q (q (q (q (w 0x144428b8011063a 0x14e4230843f0922 0x38c05d851f0702 0x1e4349804d0302) (w 0xc8c4578559034a 0x7c04b802f0642 0x8e00f80970046 0x1ba4011801f0aa9)) (q (w 0x8e6bf8034803f 0x15ba00fc009003e 0x2c40c882319be 0xedc49289670602) (w 0x25c0058009003e 0x2641db801c8133 0x1daa00ec01f012e 0x2400fc93f0016))) (q (q (w 0x24076401d803a 0x26005801d049e 0x7628d85ff0d9d 0xc1c1a98277022d) (w 0x25e293802d101a 0x26604b84351019 0x1d1c00e809711b5 0x18f447286830c66)) (q (w 0x2c47588e9006e 0x10cc00588e90e02 0x4b204ec6ed11d6 0x226405bc3d117d2) (w 0x18f4341808b11ae 0x23544748633006e 0x23a4380800b11ca 0x2c04e86ed11d6)))) (q (q (q (w 0x2264247810e8117 0x4743ec867f176a 0x18cc01b863d0ca2 0x1114380866f0012) (w 0x16445ac871913d2 0x239404e808b11b2 0x235447587f911d2 0x23a44fc800b0dda)) (q (w 0x1a0c624408b8016 0x4aa04ec633006e 0x1b82063c5ff0a36 0x11405780410156) (w 0x10c063893503f6 0x1eb42f78ae9087e 0x13240a681450bb2 0x2ae00589670a62))) (q (q (w 0x17fc28d8b9318b1 0x2bac22940df8e8e 0x79400380010bba 0x724139829f03fa) (w 0x24d431f8096800f 0xffc31980df0156 0x52c12688d112ce 0x2c47f89f7093e)) (q (w 0x2ae005802519d6 0x9e41f9859f0831 0x1c0fe822703be 0x1e74098863d0392) (w 0x1eb414f81450f36 0x194c5648651029a 0x37c04b88c281e3 0x18f406680f1119a))))) (q (q (q (q (w 0xffc37680250156 0x18cc04580090a62 0x10d43f180608157 0x168441184c9023a) (w 0x167c04840618016 0x100c2b2842b079a 0x51c36f82bd042e 0xb642f780a90286)) (q (w 0x1841c485e5150e 0x18600585a11046 0x15a43c380a70529 0x1b6c2ee85db02da) (w 0x130425d85ef15ce 0x1bb4140405b80b6 0x2c4928b5d0123 0x1f41ab805b00c2))) (q (q (w 0x208c4688ceb124a 0x16e00580ab0116 0x2304003807501e1 0x1e6c0a687ad0f3a) (w 0x194c3288ac9028a 0x2ac02d8025146a 0x1e04580090a62 0xd9438c82710449)) (q (w 0x9fc1cb80a70066 0x53408e87a50f6a 0x96005814b1046 0x259c06380971269) (w 0x91c10180430016 0xce00588d10012 0x12e4021c59b0ac1 0xffc019802480b7)))) (q (q (q (w 0x2ada019c00b11a2 0x6d40a2879b012e 0x52c02d8033124a 0x176c21f821d1316) (w 0x1b6c36e85d90bba 0x2344675828f0be6 0x22c00485311046 0x1c380800b000e)) (q (w 0x8741f9816c800f 0x7ec02280af0002 0x1e240a28b8d0392 0x2ffc42e8ac902ee) (w 0xcc06f89368067 0x72429883ff15d2 0x209c564814d0f5a 0x18a424d8bff10ba))) (q (q (w 0x258c4b486830c66 0x2c4b788d314ce 0xcc51a89268067 0x25bc380800b12de) (w 0x2c0458009000e 0x2640f4802c800f 0x261448940338a4e 0x1b64337868f024e)) (q (w 0xacc30087471892 0x3524592405b8016 0x259c02d8c590cb6 0x22c004800b0572) (w 0x2c00386ed11fe 0x2c048802c80b7 0x27202dc05b00c3 0xd2c08b40758c02)))))) (q (q (q (q (q (w 0x166c40689e3060e 0x16c51b807d8a4e 0x3e401e801080b7 0x1a4c02680590926) (w 0xf6004834901b2 0xfc01b800b01ed 0x1c02d896f12d2 0x108c00440078016)) (q (w 0x24003842280b3 0x16e2478062800f 0x7436980d51879 0x1a0c31585ff0a36) (w 0x2661e68b4a8123 0x10a00cc0190d31 0x1b7c12b85ef0856 0x11dc32480410dba))) (q (q (w 0x5b2020c00b1046 0x943d884b90f06 0x52c62c823d072e 0x1b742ee85db043a) (w 0xa3c5a8898b0db6 0x3cc00485310082 0x23443cf8ceb0d4e 0x9600580070116)) (q (w 0x58c36f82b90109 0x272c02480bd05ee 0x80c10082790ec2 0x1f9414c85a1043e) (w 0x208c4688ceb004a 0x1c5ed84770116 0x9600389f90016 0x22dc37682a911fd)))) (q (q (q (w 0x2c0128605007a 0x9600389f900c2 0x59402b82b50ad9 0xb441f81e90696) (w 0xf6293859b101a 0x106005882307fe 0xf2c4e5800103c9 0x2ddc111821f0c92)) (q (w 0xc043f285a10312 0xc9449281010532 0x234467581fb0082 0x22c004853101e6) (w 0x24d400386a717b6 0x2122000c00b004a 0xf4071835703de 0xb45e58165077e))) (q (q (w 0x2c1ff88230b36 0x24d40008bdb0116 0x1840058007004a 0x166c5e5803c8003) (w 0x44fc8006804b 0xd02000c0090846 0x9bc2718bfb02e6 0xc3404d8a6f15a2)) (q (w 0x2c3538961149e 0x1c0008614807b 0x2564000c6e90016 0x447040078016) (w 0x108c07887008083 0x14c446481c904e6 0x139440983ff0d4e 0x1046bf80010012))))) (q (q (q (w 0x44ad8001000e 0x1c000845a8083 0x5c04b892c8087 0x10c02086110d4e) (w 0x108c003800112b6 0x139447040178012 0x35fc00b80070002 0x23da003c001000e)) (q (w 0x224411b86eb0ef2 0x2c4ac8d7f0052 0x600380011602 0x1052003c41704b5) (w 0x11c66340178052 0x194c30e40418942 0x15e00589128087 0x19aa030c00b11a1))) (w 0x2c49a40858016 0x276005896e8117 0x53c00b12cd 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12080586808),(1,9445818445961240764478),(2,449219581772658368276835742474102397698069),(3,1058467972115546202),(4,1736884),(5,253),(6,873801142919979098),(7,17114234937),(8,13825851550),(9,752701396206816400304110895136),(10,25692662390671167216386052),(11,17114734717),(12,8707921675709484089434),(13,104466155298906),(14,9445818464107210006729),(15,16107864148),(16,10201006085),(17,1966310),(18,2576145821618581056889701592899588),(20,17114734827),(21,1062978720179380399),(22,8523571262),(23,12215287865),(24,9371765713853986906169),(25,1751970081552425033),(26,1884284),(27,15704498285),(28,959377234502000793),(29,7416460412427028340857),(30,1053912140115484762),(31,1085496718316085374),(32,72846451560868887318159450),(33,1769983380348436484),(35,1085496715363180634),(36,145140366901257),(37,954869236425367636),(39,11275534473),(40,13423018121),(41,13423149193),(42,7121285485099551572116),(43,12483264570),(44,1474650),(45,1085497818096509018),(46,37782916701988041538207772),(47,1842014031989407748),(48,11275305000),(49,132507057873052),(50,314474551788383931794813452292),(51,105565331324985),(52,128658296840300),(53,9445602261634725052575),(54,842272647731691668),(55,13691617436),(56,1765480878622302254),(57,1144017671995867295),(58,8892371081156140965997),(59,1085497266058829993),(60,65289410719602951413031065),(61,172884213875450584703732097758188856901636),(62,69826505424987),(63,77077913200373682459181209),(64,8892393620598915866782),(65,959373385405841557),(66,130307833036972),(67,959378883769442473),(68,1085496718316232794),(69,13422788680),(70,954831846586884120),(71,15503622201),(72,72846488553457118199939240),(73,102266796179507),(74,1058457524406288474),(75,572018732441493577),(76,69826169544751),(77,69826572542026),(78,17046683772),(79,7121285486199667228825),(80,1058458074095050908),(81,17047535798),(82,279253966913708051),(83,16107143280),(86,116561655300165),(88,71335294367415394142429274),(89,905329640121639065),(90,8855391988328092745819),(91,38387527320850987089322034),(92,873787398487720084),(95,1071986469458436186),(96,8892389116447519416410),(97,122608164495519),(98,77378853383192730242842798),(100,954873084648316986),(101,25692699131016035510140932),(103,873797844385079445),(104,959373384130699413),(105,7527145386516227129506),(108,7859218305039585222809),(112,927853687049044059),(114,38388006828103364849664004),(115,2008169023539850742357190766723076),(116,6107160601),(118,16107151480),(119,38387564002668302687420420),(122,8892272001965144481928),(125,959370087005331609),(127,23576857594774246886965252),(129,3948044620275615465517),(131,3136198711703888928790),(132,4464440851152175808532),(135,72846562344939210748952666),(136,7822320309440153927738),(141,65289152325561135817457800),(142,1747438439814627332),(145,71939794188725254859743413),(146,77380144655278989490167977),(151,118477866620037750696853550),(152,1769956437951479812),(155,1062978718434410586),(156,102815008776282),(157,7181017129),(158,1144028117692047542),(159,878288799226093659),(164,8892235967670567379097),(166,1823999633479925764),(167,72844569826326987182211224),(169,130305081458875),(170,113262651236539),(171,1085498367852109997),(174,14315236411082597957636),(176,188186231035255650212670251012),(179,1382798661438263675405755713130332228048617476),(180,1071986469458370715),(181,77380144844431822838734938),(182,85232627959588627222331413),(186,837769594302906450),(187,1805985234970443780),(188,633898146602650122576448626857),(191,76773873942032803559751850),(192,65289410674559257953902740),(194,220457316237342),(197,6862760818547018244121),(200,1297054836638056472),(201,1582186422336517531924396605874184),(203,8892389116999288594608),(204,70125556755953532657803417),(207,72846562340420768117547169),(208,905323042246467737),(209,128657089167480),(213,1324117667162161191),(215,10201530392),(217,8892199941622528868505),(219,102266125508775),(222,76775497467183221668536493),(232,113262651097249),(235,94569275629730),(236,17046683768),(237,16912416876),(238,12483231802),(241,8781713157804315213980),(243,8744716069821694279861),(245,8892371093803075444872),(249,9445818464107142906029),(256,213860246470686),(258,1144030867007455323),(261,14228062292),(262,2271818064560363628625259464425476),(269,139653412511806),(271,217708537167902),(280,1058449279075770522),(283,2089050),(292,25692699131016035308814340),(295,16912449656),(296,245135099435361030810590478340),(300,69824693067807),(301,122059347935322),(306,138552693194772),(307,8892199941622528811161),(309,16107110512),(317,12214796342),(320,9372081002115880681535),(321,7315562573),(323,15704457325),(326,846779544618655835),(337,72846340749793457857699976),(338,139654083887229),(340,69825095720985),(342,586854308603983972906508157077),(347,15704457322),(359,562999986904825860),(360,12885884992),(361,7869854724242584332313042771738628),(365,11275272232),(371,864792845495894168),(372,58829979476023),(377,314460346836157933512206548996),(380,62129655398479),(381,1067470222628659369),(382,6862873376651932524582),(386,131953610170422),(388,122609372348506),(390,9298240005711567224874),(391,1144030862040924180),(399,1085473625820438681),(400,92367097372725),(413,1080969475899916345),(422,64382384290980105672786084),(426,1144019870683168831),(428,117110941851801),(430,76171108344352201986490524),(435,15704457315),(436,58035154771588933066358932),(437,7527140876318724554900),(449,68727060521005),(451,9999966293),(460,307032101584111000490510352388),(475,105565196853305),(490,4686036006804161781764),(493,68725181620297),(497,837769597523804217),(500,1884280),(515,1085478024403820697),(518,129206375243866),(521,129206240960602),(522,1917053),(523,129206509461594),(525,9445818464106941358256),(529,1744986),(532,269893900516243570783747801092),(538,1751970081485447198),(540,1679450),(541,117110136447129),(542,70126220865768382243831944),(544,1058448729051619482),(546,8389140509),(549,1286234),(557,15705358461),(561,252231819058339862),(562,279256166205571091),(564,14966972506),(572,1058450378654703789),(578,13624369242),(582,4685977456158769004574),(583,14295474266),(592,14295867482),(602,1085498917339537569),(607,1409114),(610,8855256894083771007033),(619,7158151941202839290006),(621,8855504614607761612969),(630,927847638728401050),(631,2877899259225504448536),(633,38388006967732546490843140),(645,53881774465043),(673,2576101250941131395784070798860322),(683,696397),(686,722991139081855677952308944936),(703,163423802475829897463320428548),(720,69825095802911),(728,1135039063197188132),(735,1085482422114902197),(743,9371765728147974070329),(744,1135017065582338117),(751,72846488553457669969150128),(752,58829375463459),(762,314474551935822764848581935108),(771,10134478939),(777,5503410211),(779,563009333626347573),(790,1085496716369977517),(797,508967238213574701),(835,132507192090782),(837,9371765736944067092537),(839,132507192058014),(845,1144019870952112191),(846,9298023806544864845878),(849,14228111443),(853,9372026955621817253998),(858,12175328522440708546626),(864,46734747344921),(894,8892389116447317893286),(901,1085498365570457769),(902,508966136890007593),(903,9445602263834016809135),(933,69826370871355),(959,69826572148783),(971,3252517),(985,11476992165),(987,959367338091905177),(992,8523522127),(996,15906717868),(1000,8892389092256921264297),(1008,4685765762786624135200),(1010,69826572197935),(1011,8523358239),(1015,131953878605882),(1017,508953492036362281),(1023,1153054011328929968),(1042,6863008534123541913658),(1046,905325783575633975),(1047,8892199941622327541913),(1048,8892402629997193863337),(1050,13624737991),(1052,130857655943341),(1073,59380809244745),(1082,571992890495279139),(1096,15705358435),(1211,864791195288543289),(1212,846776247090651289),(1216,499930348655099951),(1219,869299194237984922),(1237,1085496718316355754),(1246,113262516822174),(1250,6107602949),(1253,3252519),(1264,8523751503),(1265,8523497551),(1268,8523472958),(1269,9371950397727291392174),(1273,1736709),(1274,1677910021),(1276,1024113),(1290,5704851492),(1296,1144042956669296708),(1297,884741),(1307,1024107),(1319,1135039063197188164),(1320,4685765759488022167590),(1323,7181344845),(1328,112162871140533),(1329,8633941019887496151101),(1332,696340),(1335,69826572542046),(1339,696388),(1340,5704925257),(1341,76171181937660514345533548),(1342,51682549882905),(1344,918837140670292132),(1348,1548413),(1349,1220693),(1361,8389091381),(1362,1941629),(1363,7859141737248246145160),(1365,8523276319),(1369,864793395251372142),(1374,8892402627796157341872),(1376,1080980467190964308),(1378,12684599404),(1383,131955623436372),(1384,69826572542014),(1386,1058450378654703779),(1399,819747501359702073),(1411,5704925261),(1414,69516112662215539636289564),(1429,571989592027619350),(1434,4464621008333893500969),(1438,69825297080351),(1447,138554371817629),(1463,69825095802935),(1488,62129655504975),(1490,8389091373),(1496,68726725025851),(1511,382841706615603229),(1512,6107603012),(1513,499930348118155272),(1515,8389091357),(1516,8389533773),(1517,69826572410959),(1519,69826572173359),(1523,292768064398032925),(1525,46734747738185),(1527,34156213048128250493419567),(1528,6107602964),(1529,869299194237984938),(1531,16040583295),(1535,1024077),(1536,571989592027619353),(1542,101167217483883),(1546,959372836119945369),(1547,1071986469458370723),(1548,6936804533557734703141),(1556,1080966173539803194),(1559,131954281758845),(1564,70126220762172394527023240),(1568,873787398823288983),(1577,128655746875517),(1580,1745068),(1582,1135012671898730661),(1583,9372026958915654115383),(1590,112163139592373),(1591,72846562344937562890952873),(1593,56826302738952798155849876),(1596,101167217672253),(1603,869298094726373530),(1606,72846303896839356083912840),(1610,8892249483967611707561),(1612,116560715268116),(1616,116560715472954),(1617,869298094457921700),(1618,131955623329875),(1623,138554573144173),(1630,918840439003709588),(1633,918837140468826260),(1638,1144028117624897718),(1645,12148048029),(1647,138552693194835),(1655,572011032705695799),(1659,1144046255204180077),(1662,131956831395949),(1674,1035933479894769727),(1680,869298094726373546),(1682,1144030867007455301),(1686,959372836052836505),(1688,1035933479626334271),(1690,9372081028500267327595),(1700,138554169589859),(1710,8389304349),(1711,1144019870951653501),(1718,103366643802266),(1720,126456723619965),(1722,126456320917629),(1723,8892199941622327484576),(1727,16108011645),(1738,116558635663509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22da054c00b1285 0x2c49240ab8016 0x2f6005824e815f 0x2582063c00b11fd) (w 0x2c41140cd8016 0x37e0058b4e81ab 0x293a071c00b195d 0x2c1ae40f18016)) (q (w 0x3de0058a7a81e7 0x352207cc00b0b61 0x2c34e40fd8016 0x42e0058cde820b) (w 0xa02086c00b0ba1 0x2c69a41138016 0x45e0058c5c822b 0x992090c00b0619))) (q (q (w 0x2c0ed41278016 0xada005c029050e 0x184403e4129946e 0x16602c812b8d4e) (w 0x76402c80ed0179 0x405e81290002 0x3b60ab81e280b3 0x162094c9f50fe1)) (q (w 0x1ba005c0010016 0x13b2096c48f0942 0x4ce023825b082e 0xb209ac15d0e01) (w 0x182c0cc41418226 0x24b404b80408287 0x18443538aa31216 0xdc44886168083)))) (q (q (q (w 0x1064ad80350082 0x240208143115d 0xc8419183b7005e 0x1061f488e10016) (w 0x23c020800f0015 0x169459e400b8016 0x2e0058954801f 0x342020c22f097d)) (q (w 0xdd456a8c87027e 0x1e451b870312a6 0x15440d2818101b2 0x2784012407987ba) (w 0xd5c2118079125a 0xffc00486471aea 0xc8c45788130016 0x401788e10642))) (q (q (w 0x24375895a8013 0x2601a8001005e 0x2e5ed8bd901fd 0x26004808f0001) (w 0x12012c98117dd 0xaa447d40058d6a 0x241f440799166 0x23e1ce84788013)) (q (w 0x34602c86e90011 0x34401786ed0011 0x241db80008013 0x162004c3e90003) (w 0x1ba400440598e26 0x6000805903b2 0x401786ed0011 0x1b52004c2cb0003))))) (q (q (q (q (w 0x1ac31980370d0e 0x42df8747065e 0x1c140b08bf0805f 0xcf40b540598012) (w 0x1ae0008747006e 0xf54068cc0d00f9 0x108c0008813065e 0x254c3a3816a81b3)) (q (w 0xb438c867d12aa 0x3c17980e509e6 0x147c4f18ba517ae 0x256c06c893b17fe) (w 0x4197890b1026 0xd46b880350146 0x1ff41ea88fa81b3 0x1bac17488f681ff))) (q (q (w 0xa44a9890b046e 0x218c48240d981b2 0x27141674143920e 0x36606c8d7e828b) (w 0x51e40d82cf127d 0x1bb406cc0d90069 0x1a0c552801c8297 0x12d46bb41518e8e)) (q (w 0x10f20acc0010e16 0xac4037801109a6 0x20455e80df0556 0x1052040c5ff0d1e) (w 0x420a8c0d902a2 0x12fa0aec68f18de 0xfc2ef82af00fa 0x3642ff86a70c22)))) (q (q (q (w 0x33c08d41638a36 0x30e40f5846b02ba 0x15641a1804d080e 0x46e000851b0bfe) (w 0x5760a8816318a5 0xbf413a8aab0919 0x6843818ab3020a 0x364308803f00c6)) (q (w 0x5440a5869b0d4e 0x576000815d0c66 0xa8c24c84d30109 0x146c2ac8343009a) (w 0x574629404d8002 0x24420a408582a2 0x21606c8151010a 0x2120a8c44b00c5))) (q (q (w 0x21606c86e9154a 0x576000814b0075 0x1ea05ac0b512d1 0x23b46508bff1aba) (w 0x245448789071852 0x23ea03dc08508ee 0x13ca0b1c8b31802 0x3c0b1816593c2)) (q (w 0x4c4012812e82c7 0xbe436080150582 0x24043238b070706 0x25a435189451172) (w 0x52c23b807b02c6 0x57421180850042 0xf540948b2a802b 0xa9403c882501fe)))))) (q (q (q (q (q (w 0x540a5815d010a 0x861ea8824802b 0x5606c86e90029 0x30ba012c07d12d1) (w 0x2da00ac085002a 0xbec418407b8582 0x20a042c0010d06 0x1ecc65e80dd0142)) (q (w 0x4250862b017e 0x1a0c042805b0143 0x2de341883080b7 0x34a07fc9790001) (w 0x30e40db89ab0826 0x196c07f8051191a 0x65c63680b700c6 0x36419e86010566))) (q (q (w 0xc3a05bc001002a 0x29a447940d39a4a 0x2ec0698c9900f6 0x10343d98c6d05d6) (w 0x1844314862b0dda 0x2dc34186a7046e 0x400a80d900b6 0x172c2ef405b954a)) (q (w 0x1bf40db82af03e6 0x1804314862b106a 0x540a880b78d06 0x33c17340bb81b2) (w 0x3cc11682e505d6 0x1ecc0a58cdb097e 0x2ec341862b017e 0x54400080d900b6)))) (q (q (q (w 0x2ee6ca836a80b7 0x34e00084a1010d 0x28433789f90d55 0x1bb411b805b01a6) (w 0x2a2c1b540a181b2 0x28421c844b003e 0x942069c00100b6 0x9645ec8d5d0fe6)) (q (w 0x30a44768111117e 0x24544878905120e 0x23ea079c01513e6 0xb0407740ff80f6) (w 0x3c0b280fe81df 0x17ac16080e68223 0xe0c5ec864717ae 0x25a44a28d251202))) (q (q (w 0x27cc06980f30222 0x184406c86ed0142 0x2a9411b805b002a 0x64a02dc05b185e) (w 0x1142cc810908c6 0xb0453e80eb01d2 0x234c48088b90a4e 0xd6403e8915126e)) (q (w 0x1a9c1ff805b0c22 0x5406c80850dd2 0x2512022c14b0002 0x812042c929012e) (w 0x184400a804500fa 0x36437486a700b6 0x25a407f890e808b 0x2d41ea8204812f))))) (q (q (q (q (w 0x191c51140a193e6 0xdd460a8020816b 0x405a86470e06 0x18440a58097054a) (w 0x364374804500b6 0x184405087ee8043 0x54010804500b6 0x16a00ac0d90dd2)) (q (w 0x540148d5f0256 0x5620a8015185e 0xdec48b88631231 0xdc3818a630286) (w 0x1c140b0853a8043 0x1e44b440458012 0x1e628f80e480b7 0x33ba005c5a10015))) (q (q (w 0x1bb4063807b0bb2 0x15c06c86a7013a 0x3bc063407b802a 0x27402b80d50296) (w 0x1ba400a807b014e 0xe1c08c401581b2 0x41ac81a50152 0x22bc18b88f680af)) (q (w 0x22bc19588c880f7 0x1b5c5fb841e812f 0x234c19588b88143 0xbe017870081a7) (w 0xdd405040d98566 0x1c6c4ad40a18e06 0x99c21c8c6c81cb 0x39e00080150606)))) (q (q (q (w 0xa240a7819f00d1 0x67466683fd137a 0x1c0c1ba8d77024a 0x1d1c181805101ea) (w 0x1ac00a80d90566 0x742034c00101ce 0x32546bb8ccd0512 0x282074c00118da)) (q (w 0x1ac034851b0c16 0x5418180e70b9e 0x1a606c82b30e8e 0x1a418f83bf0435) (w 0x1a600a80d900f6 0x20ba035c4690611 0x10e425f8c6d0562 0xac425f407b8002))) (q (q (w 0xa017c02f0143 0x6cc2128c6d077e 0x1a2c0d280038142 0x54181802f15de) (w 0xbe00080690e8e 0xd64046c08d1275 0x366000802f0202 0xbc353830301a1)) (q (w 0x364034801501a6 0xe4000402f8002 0xbe01780348073 0x407d81170f6d) (w 0x2bc193806080d3 0x22bc194891c81a3 0x54017843b01a7 0x9c423240d98002))))))) (q (q (q (q (q (q (w 0x1f9c58686130196 0xf6c28f87c11aba 0x34541bd874b174a 0x256c496893b123a) (w 0xbc0a489f31216 0x54069800101b2 0x2472065c035005e 0x5406cc8c9064e)) (q (w 0x249a065c02f0196 0xc4406340318062 0x10ec00040e7815e 0x247418888f681d7) (w 0xbe01780cb002a 0xcc09a40cb8dda 0x2f5c1678929010a 0xce35380c913e6))) (q (q (w 0x2aa02bc60700ad 0x31a042c0c7062e 0x2064c061062a 0x1ffc63640ef89ae) (w 0x1d1c159860104ce 0x2b140ac40f38002 0x1354074407580ea 0x14407a86d70db2)) (q (w 0x1d1c079808500ea 0x5418186010566 0x1d600080cb005e 0x40418180330005) (w 0x6943a3868b0192 0x1d4577803b06b2 0xe00080cb002a 0x68408d80630099)))) (q (q (q (w 0x31e2019c0010c02 0x18cc031870301ae 0xcc1818021016e 0x25dc03380e701d6) (w 0x5400180cb005e 0x13cc4aa40038002 0x256c01a87c1001e 0x21a010c93b13e6)) (q (w 0x96a017c0010b0e 0x105c22584390176 0xbc010404d8002 0x17203ac0031216) (w 0x25545ec844f0c8e 0x8448540878012 0x1bb403a40218006 0x2144fc84c480eb))) (q (q (w 0x2e945eb820c810b 0x24c449f844f07b6 0x1ebc038832c816f 0x2f645eb814d0262) (w 0x2dc1c1877f003e 0x17200fc00913e6 0x25a46ae864717d6 0x1a8c4a289371a4a)) (q (w 0xc00a87ef003e 0x42c53c405d8012 0x17405480718116 0x7dc1ff81010166) (w 0x1d40428001005e 0xd2017c003002a 0x69455340758dda 0xc0c01c80530002))))) (q (q (q (q (w 0x25a01cc02f002a 0xe4042caef0dda 0x8401cc02f002a 0x1a5420b8838812f) (w 0x25e3768096816f 0xc12007c00f09e5 0x32401d801f062a 0x40404b83e30d16)) (q (w 0xbc01c83ff002a 0x5404280010006 0x84034801f805e 0x3c41640218dda) (w 0x1c0c08280b51742 0xc19d871b0c8e 0x7c07380310d36 0xc4402e400f802a))) (q (q (w 0x3c3238703020a 0xc19d810103ee 0x5400f802101ce 0x1bb4069400381d6) (w 0x5400f800300ce 0x36437689768007 0xe00a801f0006 0x1ba40118035002e)) (q (w 0x1ba401a40038006 0xcfc1cd8266801f 0xb9200ac0010006 0x10540478ad503ae) (w 0xcfc1cd803b07ba 0x7e0008003002a 0xefc050802d0409 0x6943a3882f0842)))) (q (q (q (w 0x34b419f839b003e 0x4001801500fe 0x403a803a803f 0x20bc02b80a08043) (w 0x7c04e802100a6 0xcfc1cd801500fe 0x11200ac0010006 0xc1ab8651089e)) (q (w 0x7e3828701049a 0x41cd84db0161 0x24b46ae80868043 0x34b402581f70042) (w 0x405980150006 0x27e40a34023882a 0xc69681010046 0xd2011c001002a))) (q (q (w 0x540788bd10042 0x12c0598023021a 0x8600080031a5a 0x7a011c9f91261) (w 0x2d440d401f87fe 0xb400f8022805b 0x27c01d8d2d159e 0x400a80210006)) (q (w 0x43460c8a14802b 0xe6c04f803b0116 0x8400a80a9067e 0x5600080031a5a) (w 0x1a00fc10d0a69 0xfc438d80110b2e 0xc023836f077e 0x298432c8136800f)))))) (q (q (q (q (q (w 0x43a008c2350462 0x86209862501de 0x11c2208a89000d 0x19bc01040078006) (w 0xfec38c825b0306 0x35b41b783bf13d6 0xc0238a8906e2 0x402380108043)) (q (w 0x8e00180210023 0x105400087d1097d 0xcc01a402f8006 0xbc21d80a900e2) (w 0x1bb4046402f8002 0xb3c4a240318202 0x4040464033904e 0x421d80308073))) (q (q (w 0x24645b788f28063 0x514000843b002a 0x10ec01981010062 0xc6000802f0202) (w 0xc404e80750281 0x1b2017c015005e 0x1bc66181d3001a 0x14fc24784a108ae)) (q (w 0x3600080db0aa6 0xdc2011c02308b5 0x24401b40318082 0xc201dc7010c66) (w 0x10541ba8031808e 0x3162022c0030e0a 0x43db80fb04ba 0x114376803900af)))) (q (q (q (w 0x18b409f80e080bb 0x5fc0398371027a 0x10541d1822f06da 0xc62c858b0b0e) (w 0x5402e80450002 0x1245e9871880cf 0x1d7c69888c9091a 0x24742d0838f0086)) (q (w 0x544bb87050202 0x1c0401b88130c22 0x5423b86a70076 0x11402e80670066) (w 0xa32019c02f0202 0x18cc01c868302d2 0x1c14380841506ea 0xe60338003008a))) (q (q (w 0x256c0318683021d 0x251451082cf0896 0x19c01c88271a4a 0xce08080030066) (w 0xc00680570281 0x3600a8033013a 0x41998607023d 0x14c2a884230282)) (q (w 0xbc04e80db001a 0x3600080150066 0x29dc05284490afd 0x3540808bcf024e) (w 0x1d406388750152 0x540688061015e 0x27403a81130012 0xcc0068015005e))))) (q (q (q (q (w 0x340078017001b 0xbe19e8000801b 0x2019c3ad0001 0xe8c00040398736) (w 0x11617280008077 0x2024c9870001 0x2a04000405381ba 0x18e530800080bb)) (q (w 0x10a2033c0090731 0xd3400040698012 0x1c63e8800080db 0x2039c2a30001) (w 0xdac000407f83ce 0x21e0678000810b 0x2041c0830001 0x31cc000408b9946))) (q (q (w 0x2461b48000811b 0x204bcbf30001 0x5e4000409f86b2 0x15602a80008143) (w 0x2052c1230001 0x240b340018162 0x2c60068d7e8013 0x6407140b38dda)) (q (w 0x4040a340198c66 0x6443f040b5801a 0x194c02185f50f1a 0x317c19d8ca5088a) (w 0x404490881b11f6 0x33dc21180b3002a 0x2c400c815f046e 0x1c043238003001a)))) (q (q (q (w 0x2dbc37489688087 0x248405a805711f6 0x10c0588015001a 0x1d4021c7010c8e) (w 0x310404380b880af 0x6405f8c1702d2 0x157420240758c66 0x2f3c0d5819114a2)) (q (w 0x2a43cb89cb0f22 0x1f9c075821f030a 0x27a401a866f00ea 0x44c3f2803d0e32) (w 0x4040018237013a 0x39c06380a7015e 0x54006804300ae 0x1ba404e403d83ee))) (q (q (w 0x2bc01e8b6f006a 0x540218057018e 0x2cd45f38066807b 0xa6406a800306ae) (w 0x10c057800d014e 0x3c0894067802a 0x29c324864b00ce 0x54006805701ce)) (q (w 0x19e021803d00c2 0x1f9c5f384ef0809 0x2bc04e81130fca 0x3dc38684df001e) (w 0xf4030829900ce 0x3405380af0202 0x10c02b801501ce 0xc038812c801b)))))))) (q (q (q (q (q (q (w 0xf601b8955002b 0x1844021c07d12b5 0x255201ec03d006e 0x191c01b803d0052) (w 0x130402c40298e02 0x1c1429a824d004e 0xde290800306ae 0xf61ef8233012d)) (q (w 0x23a01bc0370e01 0x1ac25f804d02aa 0xa402583ff006e 0x1054001803d001a) (w 0x136003895a807b 0x44026802112b5 0x184400186a70086 0x2f7c4aa4011807a))) (q (q (w 0x9344f1806500f2 0x1c1467b828300d2 0x204c00183570e02 0x4449d8d5d0a3e) (w 0x24ea008c4150052 0x10ac00240218052 0x5dc3e6878902da 0x2fc438084c100be)) (q (w 0x14d41c7838d004e 0xc1ab80370e0a 0x184401080058a42 0x4620a8011046e) (w 0xe469087b30115 0x8600880030146 0x1ecc03682ff0089 0x11c031837106de)))) (q (q (q (w 0x196403f40278942 0x8402180268053 0x1a9c00186110022 0x1e00380228023) (w 0x1242cb83bf01c9 0xc02380390266 0x84003895a8043 0x1c002893a800f)) (q (w 0x10546bf86110022 0x1e3808cfd002e 0x1c04008c0051581 0x15402980ec802f) (w 0x55c0528c1702aa 0xc0038683154a 0x1f44a24021882a 0x55c25f8023800a))) (q (q (w 0x1a9c00186110d06 0x8620a80070042 0x560018015004d 0x1844353807d007d) (w 0x560108015000e 0x75c04184a700b9 0xc3148c170122 0xb9c014800d05ce)) (q (w 0x8400680150dda 0xc003868302ae 0x1c0448002802b 0x1a9c30880150046) (w 0xaa44774015882a 0x860068927114e 0x123c03181bd00dd 0x1c0431980010942))))) (q (q (q (q (w 0x92011c0070006 0x2a012c01513f2 0x1844012400b8fca 0x1a011c4150046) (w 0x2a9400040258dda 0xdc20a8003004f 0x8c00183ff0096 0x1040bf4029800e)) (q (w 0x18cc015870506ea 0xc00380290dda 0x2c4a240378e02 0x143818445071a) (w 0xdc008805b0042 0x8c376802d0c22 0xa40068007002a 0x9c0034005882a))) (q (q (w 0x56c04a400b8006 0x8c4117808d04b6 0x1c141ba817f0186 0x18cc00c802b0272) (w 0x9417380070006 0x14005800d002a 0x8c30880170e02 0x106a002c415002a)) (q (w 0x1c3c06280850d1a 0xbc15980df055a 0xe400686010142 0xf8400d400b8006) (w 0x1437480068023 0x31a003c035000b 0x44a00ac6ed0552 0x5405540178dda)))) (q (q (q (w 0x2740038423001a 0x6600386e9000a 0x54c25f80b702a9 0x148400f40018002) (w 0x6e00280190152 0x3405580150001 0x1c0018005013a 0x42c2f082488003)) (q (w 0x3405580a901aa 0x31c030850b0276 0x6405486ed0016 0x1d1c00280fd019a) (w 0x150a005c001000e 0x9bc1208015835a 0x48404d8a6f15a2 0x2c05380f901e2))) (q (q (w 0xc1ab8001019a 0xc2000c005013a 0x272005c4bf0076 0x2c30886a700fa) (w 0xdc200fc0050006 0xec1178839090a 0x5c38c866f097e 0x401a8003013a)) (q (w 0x1b041694021800a 0x155c100801b08ee 0x842d0852117b6 0x35400f80a70fca) (w 0x2ac00080af013a 0x1400c80a9001a 0x5c408380088037 0x4a004c0d5031a)))))) (q (q (q (q (w 0x8043d3811d031e 0x27a438d81030012 0xc1ab81f7002e 0x295c07e832901aa) (w 0x2ac00d80cd0132 0x2bc00c80a9001a 0x1c002809d0002 0x2bc3f3809c8013)) (q (w 0x2f3a009c0050002 0x40578329002e 0x1c00c80a90156 0x1c5a003c00d000a) (w 0x26421a82010b46 0x4057801b019a 0x360098005013a 0x4ec00680070239))) (q (q (w 0x354353800900c2 0x2a400d80cd14ae 0x52003c0050032 0x48404d8a6f0c76) (w 0x29c07c811501e2 0x6c0668099000e 0xd5c04e8001015e 0x1400780050006)) (q (w 0x1054001c0bd0003 0x1e00083e8800b 0x2dbc13d40098dda 0xb440ec84230012) (w 0x1c3748001013e 0x3e3748006801b 0x149c0048a7d04f5 0x340d784230b36)))) (q (q (q (w 0x36007800103b2 0x56403b80330f91 0x5d2007c0070182 0x3c02780810022) (w 0x2400380c106ce 0x1ec006820b0a3e 0x1cc25f400f8002 0x460038601005e)) (q (w 0x4e000818b04f5 0xb6c009800b0345 0x6bc00780510022 0x764006800900f6) (w 0x2ec2007c001046e 0x24c1b040118c66 0x416881dd06f6 0x4431540138006))) (q (q (w 0x2c0ee80130442 0x241aa80050d06 0x8dc00782d1000e 0x2f44002c0010006) (w 0x1d1c00e80ad0416 0x1c14386830c66 0xc3808001001a 0x145b781d88017)) (q (w 0x2c168800904f6 0x1600386e90002 0x6002800104d5 0x89f90005) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h43 h44 h50 h51 h52 h58 h59 h61 h64 h110 h112 h114 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460678 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3911,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z976 u52 52) u148 148),(R (R Z1609 u64 64) u160 160),Z2680⟩,⟨⟨(R u71 Z303 71),Z3994,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2832 u51 51)⟩,⟨⟨Z527,Z4076,Z527,Z527⟩,(R Z1369 u89 89),Z2011,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z727 71),Z1488,(R u110 Z2362 110),Z3427⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3934,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,Z1636,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4016,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1189,(R Z1875 u5 5),Z2855⟩,⟨⟨Z578,Z4098,Z578,Z578⟩,Z1390,(R u57 Z2070 57),(R u123 Z3242 123)⟩,⟨(R u112 Z778 112),Z1511,Z2398,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3954,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),Z1695,(R u50 Z2760 50)⟩,⟨⟨Z431,Z4035,Z431,Z431⟩,(R u57 Z1229 57),(R u6 Z1924 6),Z2897⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,Z1414,(R u43 Z2183 43),(R u112 Z3307 112)⟩,⟨Z850,Z1535,(R u112 Z2470 112),Z3644⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3977,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),Z1746,Z2793⟩,⟨⟨Z472,(R Z4057 u51 51),Z472,Z472⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u7 Z688 7),Z4160,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2297 u46 46) u61 61) u173 173),Z3353⟩,⟨Z903,Z1563,(R u57 Z2506 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z983,Z1615,Z2691⟩,⟨⟨(R u71 Z311 71),(R Z4004 u51 51),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z1835,Z2836⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4081,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1378,(R Z2033 u48 48),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z735,Z1493,(R u112 (R u110 Z2367 110) 112),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3938,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,(R u1 Z1644 1),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z376 1),Z4020,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1196,Z1886,Z2862⟩,⟨⟨Z596,Z4102,Z596,Z596⟩,Z1394,(R u57 (R u43 Z2078 43) 57),Z3292⟩,⟨Z792,Z1516,(R u112 Z2411 112),Z3546⟩⟩,⟨⟨⟨Z163,Z3958,Z163,Z163⟩,(R u6 Z1073 6),(R u50 Z1701 50),(R u50 Z2765 50)⟩,⟨⟨Z440,(R Z4042 u51 51),Z440,Z440⟩,(R u57 Z1235 57),(R u70 Z1941 70),Z2903⟩,⟨⟨(R u6 Z647 6),Z4135,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3312⟩,⟨(R u50 Z860 50),Z1540,(R u112 (R u110 Z2474 110) 112),Z3663⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3981,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z1773,(R Z2802 u114 114)⟩,⟨⟨(R u43 Z481 43),Z4061,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1977 7),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u7 Z697 7),Z4164,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3376⟩,⟨Z928,Z1567,(R u50 Z2560 50),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,Z1621,Z2700⟩,⟨⟨Z315,Z4008,Z315,Z315⟩,Z1172,Z1847,Z2840⟩,⟨⟨Z565,Z4087,Z565,Z565⟩,Z1382,(R u112 Z2042 112),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z761 u48 48),Z1499,(R u110 Z2372 110),Z3472⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,Z1043,(R u1 Z1656 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z391 u137 137),Z4027,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1204,Z1895,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z609,Z4109,Z609,Z609⟩,Z1403,Z2117,Z3299⟩,⟨(R u1 Z808 1),Z1520,Z2422,Z3598⟩⟩,⟨⟨⟨Z189,(R Z3968 u51 51),Z189,Z189⟩,(R u70 Z1089 70),(R u50 Z1710 50),(R u50 Z2770 50)⟩,⟨⟨Z451,Z4046,Z451,Z451⟩,Z1277,(R u110 (R u70 Z1949 70) 110),Z2907⟩,⟨⟨(R u70 Z667 70),Z4139,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1422,(R u112 Z2262 112),Z3320⟩,⟨Z873,Z1547,(R u112 Z2479 112),Z3690⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3986,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R Z1796 u107 107),Z2808⟩,⟨⟨(R u43 Z493 43),Z4065,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1333,(R u71 Z1994 71),Z3052⟩,⟨(R u7 Z704 7),(R (R Z1479 u89 89) u125 125),(R u110 Z2311 110),Z3384⟩,⟨Z937,Z1572,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,Z1628,Z2712⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4012,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1181,Z1851,Z2846⟩,⟨⟨Z574,Z4091,Z574,Z574⟩,Z1386,(R u112 Z2051 112),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z771,Z1506,(R u43 Z2393 43),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1053 u69 69),(R u65 Z1673 65),Z2756⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4031,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),(R u6 Z1912 6),Z2891⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,Z1408,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3303⟩,⟨(R (R Z840 u89 89) u113 113),Z1526,(R u112 (R u110 Z2463 110) 112),Z3610⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3972,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),Z1730,Z2782⟩,⟨⟨Z460,Z4050,Z460,Z460⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1962 7),Z2911⟩,⟨⟨(R u70 Z676 70),(R Z4156 u51 51),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,(R u112 Z2267 112),Z3327⟩,⟨(R Z895 u114 114),Z1553,(R u57 (R u50 Z2493 50) 57),Z3818⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3990,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),Z1803,Z2815⟩,⟨⟨Z506,Z4072,Z506,Z506⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2002 71),(R u123 Z3088 123)⟩,⟨(R u71 Z720 71),Z1483,(R u112 (R u110 Z2358 110) 112),Z3390⟩,⟨Z952,Z1581,(R u123 Z2640 123),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3912,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z977 u52 52) u148 148),(R (R Z1610 u64 64) u160 160),Z2681⟩,⟨⟨(R u71 Z308 71),Z3997,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2833⟩,⟨⟨Z532,Z4077,Z532,Z532⟩,Z1375,Z2014,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z729 71),Z1490,(R u110 Z2363 110),Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3935,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),Z1637,Z2729⟩,⟨⟨Z368,Z4017,Z368,Z368⟩,Z1191,Z1881,Z2857⟩,⟨⟨Z579,Z4099,Z579,Z579⟩,Z1391,(R u57 Z2072 57),(R u123 Z3255 123)⟩,⟨(R u112 Z781 112),Z1512,(R u43 Z2399 43),Z3522⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R u6 Z1065 6),(R u50 Z1696 50),Z2761⟩,⟨⟨Z433,Z4036,Z433,Z433⟩,(R u57 Z1231 57),(R u70 Z1935 70),Z2900⟩,⟨⟨(R u6 Z638 6),Z4121,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R u43 Z2188 43),Z3308⟩,⟨(R u50 Z854 50),Z1536,(R u112 Z2471 112),Z3645⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3978,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,(R u43 Z1748 43),Z2794⟩,⟨⟨Z474,Z4058,Z474,Z474⟩,Z1312,(R u7 Z1973 7),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z691 7),Z4161,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2298 u46 46) u173 173),Z3372⟩,⟨(R Z921 u51 51),Z1564,(R u50 Z2547 50),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1617,Z2692⟩,⟨⟨(R u71 Z312 71),Z4005,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z1837,Z2837⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4084 u51 51),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1379,(R Z2035 u48 48),(R u110 Z3198 110)⟩,⟨Z739,Z1494,(R u112 (R u110 Z2368 110) 112),Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3939,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,(R u1 Z1647 1),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z377 1),Z4021,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1198,Z1889,Z2863⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,Z1395,(R u57 (R u43 Z2080 43) 57),(R u112 Z3293 112)⟩,⟨(R u1 Z795 1),Z1517,(R u112 Z2412 112),Z3547⟩⟩,⟨⟨⟨Z164,Z3961,Z164,Z164⟩,(R u6 Z1074 6),Z1704,(R u50 Z2766 50)⟩,⟨⟨Z442,Z4043,Z442,Z442⟩,Z1269,(R u70 Z1944 70),Z2904⟩,⟨⟨(R u6 Z650 6),Z4136,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3317⟩,⟨(R u50 Z863 50),Z1541,(R u112 (R u110 Z2475 110) 112),Z3668⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3983,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),Z1775,(R Z2804 u114 114)⟩,⟨⟨(R u43 Z484 43),Z4062,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1978 7),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u7 Z700 7),Z4165,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,(R (R Z2302 u61 61) u173 173),Z3378⟩,⟨Z929,Z1569,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3927 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,Z997,Z1622,Z2703⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4009,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1174,Z1848,Z2841⟩,⟨⟨Z567,Z4088,Z567,Z567⟩,Z1383,Z2043,Z3211⟩,⟨(R Z763 u48 48),Z1500,(R u110 Z2374 110),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1045,(R u1 Z1658 1),Z2753⟩,⟨⟨(R u65 Z396 65),Z4028,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1207,(R Z1900 u69 69),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z612,Z4110,Z612,Z612⟩,Z1404,Z2126,(R u112 Z3300 112)⟩,⟨(R u65 Z821 65),Z1522,Z2424,Z3602⟩⟩,⟨⟨⟨Z190,Z3969,Z190,Z190⟩,(R u70 Z1091 70),Z1715,(R u50 Z2771 50)⟩,⟨⟨Z453,Z4047,Z453,Z453⟩,Z1280,(R u70 Z1950 70),Z2908⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z4153 u51 51),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1423,Z2264,Z3321⟩,⟨Z876,Z1549,(R u112 Z2480 112),Z3696⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3987,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R Z1797 u107 107),Z2809⟩,⟨⟨Z495,Z4066,Z495,Z495⟩,Z1334,(R u71 Z1997 71),(R u123 Z3083 123)⟩,⟨(R u7 Z706 7),(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3385⟩,⟨Z949,Z1573,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,Z1633,Z2713⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4013,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1184,Z1852,Z2847⟩,⟨⟨Z575,Z4093,Z575,Z575⟩,Z1387,(R u112 Z2054 112),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u112 Z772 112),Z1508,(R u43 Z2394 43),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1054 u69 69),(R u65 Z1679 65),Z2757⟩,⟨⟨Z421,Z4032,Z421,Z421⟩,(R u57 Z1223 57),(R u6 Z1915 6),Z2892⟩,⟨⟨Z625,(R Z4117 u51 51),Z625,Z625⟩,Z1409,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u112 Z3304 112)⟩,⟨Z845,Z1531,(R u112 (R u110 Z2464 110) 112),Z3613⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3974,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),(R Z1742 u114 114),Z2783⟩,⟨⟨Z463,Z4051,Z463,Z463⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4157 u51 51),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1434,(R u112 Z2268 112),Z3328⟩,⟨(R Z896 u114 114),Z1555,(R u57 (R u50 Z2496 50) 57),Z3823⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3991,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),Z1812,Z2820⟩,⟨⟨(R Z524 u107 107),Z4073,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2003 71),Z3098⟩,⟨(R u71 Z721 71),Z1485,(R u112 (R u110 Z2359 110) 112),Z3415⟩,⟨Z957,Z1585,(R Z2643 u113 113),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3913,(R u1 Z16 1),(R u1 Z16 1)⟩,Z978,(R (R Z1612 u64 64) u160 160),Z2683⟩,⟨⟨(R u71 Z309 71),Z3998,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z1828,Z2834⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,Z1376,Z2017,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z730 71),Z1491,(R u110 Z2365 110),Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3936,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),Z1638,Z2736⟩,⟨⟨(R u1 Z370 1),Z4018,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1193,Z1883,Z2858⟩,⟨⟨Z580,Z4100,Z580,Z580⟩,Z1392,(R u57 Z2074 57),(R u123 Z3256 123)⟩,⟨(R u112 Z784 112),Z1513,(R u43 Z2401 43),Z3524⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,(R u6 Z1069 6),Z1698,Z2762⟩,⟨⟨Z434,Z4037,Z434,Z434⟩,(R u57 Z1232 57),(R u70 Z1938 70),Z2901⟩,⟨⟨(R u6 Z641 6),Z4122,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u112 Z3309 112)⟩,⟨Z856,Z1538,(R u112 (R u110 Z2472 110) 112),Z3651⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3979,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1110,(R u43 Z1751 43),(R Z2800 u114 114)⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1974 7),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z694 7),Z4162,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2299 u46 46) u61 61) u173 173),Z3373⟩,⟨(R Z924 u51 51),Z1565,(R u50 Z2548 50),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,Z1618,Z2693⟩,⟨⟨(R u71 Z313 71),Z4006,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z1839,Z2838⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4085,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1380,Z2038,(R u110 Z3200 110)⟩,⟨Z745,Z1496,(R u112 (R u110 Z2369 110) 112),Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3940,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,(R u1 Z1649 1),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z379 1),Z4023,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1200,Z1890,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z601 u5 5),(R Z4107 u51 51),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1396,(R u57 Z2081 57),Z3294⟩,⟨(R u1 Z798 1),Z1518,(R u112 Z2416 112),Z3550⟩⟩,⟨⟨⟨Z187,Z3962,Z187,Z187⟩,(R u6 Z1077 6),(R u50 Z1705 50),Z2767⟩,⟨⟨Z443,Z4044,Z443,Z443⟩,Z1270,(R u110 (R u70 Z1946 70) 110),Z2905⟩,⟨⟨(R u70 Z661 70),Z4137,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u112 Z2260 112),Z3318⟩,⟨Z866,Z1543,(R u112 (R u110 Z2476 110) 112),Z3670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3984,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z1778,(R Z2805 u114 114)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z701 7),Z4166,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1476 u89 89) u125 125),(R u110 Z2304 110),Z3380⟩,⟨Z931,Z1570,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3928 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,Z1624,Z2704⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4010,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1176,Z1849,Z2844⟩,⟨⟨Z569,Z4089,Z569,Z569⟩,Z1384,(R u112 Z2045 112),Z3231⟩,⟨Z768,Z1502,(R u110 Z2380 110),Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1048,(R u1 Z1659 1),(R u50 Z2754 50)⟩,⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,(R Z1901 u69 69),Z2886⟩,⟨⟨Z616,Z4111,Z616,Z616⟩,Z1406,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3301⟩,⟨(R u65 Z824 65),Z1523,(R Z2434 u107 107),Z3603⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3970,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),Z1720,Z2777⟩,⟨⟨Z457,Z4048,Z457,Z457⟩,Z1281,(R u110 (R u70 Z1951 70) 110),Z2909⟩,⟨⟨(R u70 Z670 70),(R Z4154 u51 51),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1426,Z2265,Z3323⟩,⟨Z882,Z1550,(R u112 Z2481 112),Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3988,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R Z1798 u107 107),Z2810⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,Z1339,(R u71 Z1999 71),(R u123 Z3086 123)⟩,⟨(R u71 Z714 71),Z1481,(R u112 (R u110 Z2356 110) 112),Z3386⟩,⟨Z950,Z1575,(R u123 Z2625 123),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z1634,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4014,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1186,Z1860,Z2853⟩,⟨⟨Z576,(R Z4096 u51 51),Z576,Z576⟩,Z1388,Z2060,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u112 Z775 112),Z1509,(R u43 Z2395 43),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3952,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,(R (R Z1687 u105 105) u113 113),(R u50 Z2758 50)⟩,⟨⟨Z424,Z4033,Z424,Z424⟩,(R u57 Z1225 57),(R u6 Z1918 6),Z2895⟩,⟨⟨(R Z627 u69 69),Z4118,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,(R u110 Z2161 110),Z3305⟩,⟨Z847,Z1533,(R u112 (R u110 Z2465 110) 112),Z3635⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3975,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R Z1744 u114 114),Z2787⟩,⟨⟨Z466,Z4052,Z466,Z466⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4158,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1439,Z2269,Z3351⟩,⟨Z898,Z1561,(R u57 (R u50 Z2497 50) 57),Z3824⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3992,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2821⟩,⟨⟨(R Z525 u107 107),Z4074,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2004 71),(R Z3104 u122 122)⟩,⟨(R u71 Z723 71),Z1486,(R u110 Z2360 110),Z3417⟩,⟨(R (R Z973 u52 52) u148 148),Z1586,Z2678,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3914,(R u1 Z17 1),(R u1 Z17 1)⟩,Z982,(R (R Z1613 u64 64) u160 160),Z2690⟩,⟨⟨(R u71 Z310 71),(R Z4003 u51 51),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),Z1830,Z2835⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4079,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1377,Z2023,(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩,⟨(R u71 Z732 71),Z1492,(R u112 (R u110 Z2366 110) 112),Z3445⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3937,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,Z1639,Z2742⟩,⟨⟨(R u1 Z373 1),Z4019,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1194,Z1884,Z2859⟩,⟨⟨Z590,Z4101,Z590,Z590⟩,Z1393,(R u57 (R u43 Z2076 43) 57),(R Z3261 u125 125)⟩,⟨Z786,Z1514,(R u112 Z2410 112),Z3545⟩⟩,⟨⟨⟨Z162,Z3957,Z162,Z162⟩,(R u6 Z1071 6),(R u50 Z1699 50),(R u50 Z2764 50)⟩,⟨⟨Z437,Z4039,Z437,Z437⟩,(R u57 Z1234 57),(R u110 (R u70 Z1940 70) 110),Z2902⟩,⟨⟨(R u6 Z644 6),(R Z4134 u51 51),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u112 Z3310 112)⟩,⟨(R u50 Z858 50),Z1539,(R u112 (R u110 Z2473 110) 112),Z3661⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3980,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1113 7),(R Z1769 u51 51),(R Z2801 u114 114)⟩,⟨⟨Z480,Z4060,Z480,Z480⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1976 7),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u7 Z695 7),Z4163,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3375⟩,⟨Z926,Z1566,(R u50 Z2551 50),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z994,Z1620,(R Z2697 u114 114)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4007,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1168,Z1846,Z2839⟩,⟨⟨Z554,Z4086,Z554,Z554⟩,Z1381,(R u112 Z2039 112),(R u110 Z3204 110)⟩,⟨Z751,Z1497,(R u112 (R u110 Z2371 110) 112),Z3471⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3941,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,(R u1 Z1653 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z383 1),(R Z4026 u51 51),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1202,Z1892,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z602 u5 5),Z4108,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1402,(R u57 Z2083 57),(R u112 Z3298 112)⟩,⟨(R u1 Z804 1),Z1519,(R u112 Z2418 112),Z3586⟩⟩,⟨⟨⟨Z188,(R Z3967 u51 51),Z188,Z188⟩,(R u70 Z1086 70),(R u50 Z1707 50),Z2768⟩,⟨⟨Z450,Z4045,Z450,Z450⟩,Z1275,(R u70 Z1947 70),Z2906⟩,⟨⟨(R u70 Z664 70),Z4138,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R u112 Z2261 112),Z3319⟩,⟨Z872,Z1544,(R u112 (R u110 Z2477 110) 112),Z3689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3985,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),(R Z1794 u107 107),Z2806⟩,⟨⟨(R u43 Z490 43),Z4064,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1322,(R u71 Z1991 71),(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨(R u7 Z703 7),Z4167,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2306 110),Z3382⟩,⟨Z933,Z1571,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z1626,Z2706⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4011,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1178,Z1850,Z2845⟩,⟨⟨Z570,Z4090,Z570,Z570⟩,Z1385,(R u112 Z2048 112),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u112 Z769 112),Z1505,Z2382,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),(R u65 Z1670 65),Z2755⟩,⟨⟨(R u65 Z405 65),Z4030,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1212,Z1905,Z2890⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,Z1407,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u112 Z3302 112)⟩,⟨(R u65 Z830 65),Z1525,(R u112 (R u110 Z2462 110) 112),Z3606⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3971,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),Z1721,Z2781⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,Z1286,Z1958,Z2910⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R Z4155 u51 51),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1428,(R u112 Z2266 112),Z3325⟩,⟨(R Z894 u114 114),Z1552,(R u112 Z2486 112),Z3817⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3989,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1130 7),Z1799,Z2814⟩,⟨⟨Z503,(R Z4071 u51 51),Z503,Z503⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2000 71),(R u123 Z3087 123)⟩,⟨(R u71 Z717 71),Z1482,(R u112 (R u110 Z2357 110) 112),Z3388⟩,⟨Z951,Z1576,Z2639,Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z1003,Z1635,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4015,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1187,(R Z1874 u5 5),Z2854⟩,⟨⟨Z577,Z4097,Z577,Z577⟩,Z1389,(R u57 (R u43 Z2067 43) 57),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z777,Z1510,Z2396,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3953,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),Z1693,(R u50 Z2759 50)⟩,⟨⟨Z425,Z4034,Z425,Z425⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2896⟩,⟨⟨(R Z628 u69 69),Z4119,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,(R (R Z2167 u105 105) u122 122),(R u112 Z3306 112)⟩,⟨(R u50 Z849 50),Z1534,(R u112 Z2466 112),Z3641⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3976,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R Z1745 u114 114),Z2788⟩,⟨⟨Z469,Z4054,Z469,Z469⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),(R u57 Z2928 57)⟩,⟨⟨Z686,Z4159,Z686,Z686⟩,Z1440,Z2276,Z3352⟩,⟨Z900,Z1562,(R u57 Z2505 57),Z3825⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3993,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2829 u51 51)⟩,⟨⟨(R Z526 u107 107),Z4075,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u123 Z1355 123),Z2005,Z3158⟩,⟨(R u71 Z726 71),Z1487,(R u110 Z2361 110),Z3425⟩,⟨(R (R Z975 u52 52) u148 148),Z1587,Z2679,Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
