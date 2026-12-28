import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2473737 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 7315234859) (lf 1053955576194228418) (lf 7584194605)) (node (node (lf 1695919) (lf 12482723847) (lf 1695919) (lf 1695919)) (lf 33538930286629) (lf 6107586579) (lf 25233924152)) (node (node (lf 1946378261) (lf 98967321215016) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 999920078253801626) (lf 3195149)) (node (node (lf 810742502000967812) (lf 15435874376) (lf 810742502000967812) (lf 810742502000967812)) (lf 9445602264933327044768) (lf 123709890896033) (lf 3309885))) (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (lf 1433647) (lf 15906513101) (lf 7584211051)) (node (node (lf 5570256915) (lf 16912449543) (lf 5570256915) (lf 5570256915)) (lf 34638307581975) (lf 120960574849172) (lf 208915598770268)) (node (node (lf 4228128799) (lf 12886376500) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 123709890978005) (lf 3211543)) (node (node (lf 127005338443943) (lf 128657222615126) (lf 127005338443943) (lf 127005338443943)) (lf 5167947843) (lf 7315677221) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 196613) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 14027448519) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 14227767313) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 8120885333) (lf 210014103650366)) (node (node (lf 53328528793625) (lf 119858981978166) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 6510338139) (lf 3457321)) (node (node (lf 10920724719606218129416) (lf 131956831289446) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56630687948871) (lf 1071984270166769830) (lf 3490139))) (node (node (node (lf 918828892453732484) (lf 15704342533) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 132507057856721)) (node (node (lf 3825410071) (lf 16912621692) (lf 3825410071) (lf 3825410071)) (lf 106115288703145) (lf 8120967193) (lf 3187075)) (node (node (lf 93469629776035) (lf 136351925076026) (lf 93469629776035) (lf 93469629776035)) (lf 106115691421881) (lf 122610245099679) (lf 3522869)) (node (lf 10994520702001000833058) (lf 50032947060803) (lf 13355938164705535475786) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (lf 7315234853) (lf 6241755211) (lf 8389500973)) (node (node (lf 401425) (lf 14227767303) (lf 401425) (lf 401425)) (lf 11363446580124630417428) (lf 5704933397) (lf 17181909176)) (node (node (lf 4093911069) (lf 11274879016) (lf 4093911069) (lf 4093911069)) (lf 33539064504365) (lf 68725987057755) (lf 3326221)) (node (node (lf 30239724216359) (lf 16912449608) (lf 30239724216359) (lf 30239724216359)) (lf 5033730115) (lf 9445746397716005126304) (lf 3178821))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (lf 3154468903) (lf 1695823) (lf 7584210991)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 5839151127) (lf 17249050845)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 121510733455517) (lf 3195163)) (node (node (lf 127005875298467) (lf 123159932829786) (lf 127005875298467) (lf 127005875298467)) (lf 5704884293) (lf 195720318058532) (lf 3342673))) (node (node (node (lf 368657) (lf 12214255621) (lf 368657) (lf 368657)) (lf 62125695688745) (lf 14966972619) (lf 1080995317645164718)) (node (node (lf 30238247673875) (lf 14630920282) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136281) (lf 6510272537) (lf 141304224686305)) (node (node (lf 123708011454621) (lf 131953610063926) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 6376087639) (lf 3195179)) (node (node (lf 128105521160359) (lf 136355146301546) (lf 128105521160359) (lf 128105521160359)) (lf 127007486173379) (lf 136904835915945) (lf 3342687))) (node (node (node (lf 647175) (lf 16643981317) (lf 647175) (lf 647175)) (lf 8855301943827363070096) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 50031738724379) (lf 12482723864) (lf 50031738724379) (lf 50031738724379)) (lf 864792845495992488) (lf 52233044189259) (lf 3260675)) (node (node (lf 3557072931) (lf 14362869846) (lf 3557072931) (lf 3557072931)) (lf 106115691389105) (lf 1008928926440472734) (lf 3473719)) (node (lf 102815948431523) (lf 58829979639883) (lf 1071986469458493610) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 6241755205) (lf 139104396091597)) (node (node (lf 1712273) (lf 14630469639) (lf 1712273) (lf 1712273)) (lf 101716973625493) (lf 6241820741) (lf 2072795)) (node (node (lf 10805813403) (lf 123156577386536) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 68725718605901) (lf 3260687)) (node (node (lf 56628540137507) (lf 126458065109076) (lf 56628540137507) (lf 56628540137507)) (lf 5570650179) (lf 876643) (lf 3211591))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (lf 7449468967) (lf 7449747535) (lf 7449960495)) (node (node (lf 29139004465171) (lf 12214255633) (lf 29139004465171) (lf 29139004465171)) (lf 105015642742935) (lf 12617996332616565440534) (lf 16980353213)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 139103322218701) (lf 3359011)) (node (node (lf 8486322024707295297670) (lf 136354072559706) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 116561454579844) (lf 1612345298024710182) (lf 3490133))) (node (node (node (lf 630813) (lf 1089608) (lf 630813) (lf 630813)) (lf 11216124826914660876304) (lf 16040845519) (lf 1657386792662171696)) (node (node (lf 84023517438318590189256710) (lf 15436226662) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279021593) (lf 6510256201) (lf 141303956250817)) (node (node (lf 2617548835) (lf 12482838586) (lf 2617548835) (lf 2617548835)) (lf 106115691372703) (lf 6376054815) (lf 3211569)) (node (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1035941177349128326) (lf 136355080093864) (lf 3391845))) (node (node (node (lf 1302673) (lf 139271) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 10404368998033204142098) (lf 14362001432) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 52232909905995) (lf 3416479)) (node (node (lf 3557138469) (lf 15705047146) (lf 3557138469) (lf 3557138469)) (lf 141300197744801) (lf 53332690051153) (lf 3391803)) (node (lf 837765199746654370) (lf 113813212455107) (lf 62129722712141) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 13758980293) (lf 1080994218401956012)) (node (node (lf 5570207763) (lf 15704580202) (lf 5570207763) (lf 5570207763)) (lf 101167217803412) (lf 14765695172) (lf 1794235)) (node (node (lf 14832378013) (lf 136350717116456) (lf 14832378013) (lf 14832378013)) (lf 11658900734477227884572) (lf 68725987057693) (lf 3178773)) (node (node (lf 88859811120685952352403462) (lf 138552693194836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13624729795) (lf 6913024067) (lf 3457353))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 6375989319) (lf 132507192090855)) (node (node (lf 46732801155093) (lf 1572881) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552431766) (lf 14430027926) (lf 25636487262)) (node (node (lf 12819095707) (lf 12886392886) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 8265136760400524181660) (lf 3309863)) (node (node (lf 10920724719606218145828) (lf 131956428636256) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56629748359235) (lf 131407143297191) (lf 3277145))) (node (node (node (lf 1679505) (lf 14362386518) (lf 1679505) (lf 1679505)) (lf 132504104607919) (lf 62127843418185) (lf 132507192107217)) (node (node (lf 819742003734659206) (lf 16107315312) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614297269) (lf 5704851481) (lf 1157563659344281792)) (node (node (lf 87650737709102135901454371) (lf 123157785346106) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 864796144299327646) (lf 123710025195679) (lf 3391797)) (node (lf 1400875) (lf 5436416071) (lf 61030211084331) (lf 3539301))) (node (node (node (lf 1433735) (lf 1105944) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 6107619411) (lf 811059)) (node (node (lf 981871590655615122) (lf 15704342552) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576050203) (lf 12765570287955624935450) (lf 3547567)) (node (node (lf 99517413499043) (lf 14227767368) (lf 99517413499043) (lf 99517413499043)) (lf 7121298999747529801888) (lf 141302345490653) (lf 3522875)) (node (lf 1417261) (lf 129206375243971) (lf 68726792478797) (lf 3408241))))) (node (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (lf 4094042157) (lf 1679437) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 1572871) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538661720085) (lf 102157552558725185994768402) (lf 141303956185273)) (node (node (lf 4093878299) (lf 100066832859176) (lf 4093878299) (lf 4093878299)) (lf 11584834533905444192282) (lf 1810525) (lf 3244301)) (node (node (lf 1368103) (lf 15704342600) (lf 1368103) (lf 1368103)) (lf 9445602263833815416992) (lf 1153045214564942032) (lf 3277119))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (lf 3288719399) (lf 14832738501) (lf 7584211047)) (node (node (lf 82814444134824463330082835) (lf 16912539772) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579666835947558) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 2080595991) (lf 12080185396) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 139103322218715) (lf 3227927)) (node (node (lf 127005875314855) (lf 131955757547606) (lf 127005875314855) (lf 127005875314855)) (lf 5704818755) (lf 195720318304324) (lf 3457359))) (node (node (node (lf 79791760533807327459983364) (lf 1089560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 14966989007) (lf 131407411994831)) (node (node (lf 810733704834072708) (lf 14228267092) (lf 810733704834072708) (lf 810733704834072708)) (lf 66524279136309) (lf 5839167513) (lf 141304224751857)) (node (node (lf 53328528777241) (lf 123157516910646) (lf 53328528777241) (lf 53328528777241)) (lf 4228309039) (lf 6510338135) (lf 3506473)) (node (node (lf 101716168335525) (lf 136354877866086) (lf 101716168335525) (lf 101716168335525)) (lf 98530627489893313900199942) (lf 130857387475110) (lf 3539291))) (node (node (node (lf 253969) (lf 15704563818) (lf 253969) (lf 253969)) (lf 7084346957107568115856) (lf 123709085573325) (lf 141303419347153)) (node (node (lf 3825410069) (lf 11274616856) (lf 3825410069) (lf 3825410069)) (lf 136902151184565) (lf 8120770585) (lf 3195139)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (lf 106115691421873) (lf 1008928926708973774) (lf 3359031)) (node (lf 10994736874783114616866) (lf 58829040083011) (lf 13355938164705535475754) (lf 3539303)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 7315497035) (lf 110016824881924623630434348)) (node (node (lf 663569) (lf 14228185172) (lf 663569) (lf 663569)) (lf 11363464594523139899412) (lf 51132995625029) (lf 16712007864)) (node (node (lf 4093878293) (lf 116559507521576) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 53332555816989) (lf 3162383)) (node (node (lf 56628003282983) (lf 117661971955796) (lf 56628003282983) (lf 56628003282983)) (lf 5570601027) (lf 1153045214564843680) (lf 3195205))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (lf 4228243499) (lf 5436465227) (lf 7449960551)) (node (node (lf 84672462880915) (lf 11275477032) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579116744491030) (lf 6376054855) (lf 17249050813)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 123709890928845) (lf 3277083)) (node (node (lf 127005875364007) (lf 126458467762266) (lf 127005875364007) (lf 127005875364007)) (lf 97926090784102505085681668) (lf 1892455) (lf 3277139))) (node (node (node (lf 630801) (lf 12482723845) (lf 630801) (lf 630801)) (lf 62125695672361) (lf 16040714443) (lf 1076488969238724782)) (node (node (lf 30238650343447) (lf 15033171985) (lf 30238650343447) (lf 30238650343447)) (lf 31339638497305) (lf 8120885321) (lf 141304224686273)) (node (node (lf 864779649745649808) (lf 136351656640566) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691405487) (lf 6376087631) (lf 3244331)) (node (node (lf 128105521160357) (lf 138554169589866) (lf 128105521160357) (lf 128105521160357)) (lf 127008023044291) (lf 136905372803241) (lf 3490145))) (node (node (node (lf 385055) (lf 16644087928) (lf 385055) (lf 385055)) (lf 3691421747) (lf 1008921229322190992) (lf 9445818464107210014928)) (node (node (lf 50031738740763) (lf 1572888) (lf 50031738740763) (lf 50031738740763)) (lf 1116998273120780456) (lf 52233044189211) (lf 3293443)) (node (node (lf 29140078370853) (lf 14631305306) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389089) (lf 1004422578034032798) (lf 3522871)) (node (lf 129204227498147) (lf 58829979607107) (lf 1941613) (lf 3457387)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 7315497029) (lf 139104396091565)) (node (node (lf 1204243) (lf 15033171975) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 5704818709) (lf 2072763)) (node (node (lf 10537361557) (lf 126455112319016) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 68725718605853) (lf 3293455)) (node (node (lf 56628540203047) (lf 128657088397396) (lf 56628540203047) (lf 56628540203047)) (lf 6644392003) (lf 811075) (lf 3227975))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (lf 7449600047) (lf 5302214727) (lf 7449927759)) (node (node (lf 46731190509587) (lf 12215001142) (lf 46731190509587) (lf 46731190509587)) (lf 104465954168998) (lf 122609976533143) (lf 141304224522429)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 139103322218653) (lf 3227941)) (node (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 954875284410613892) (lf 1612349146650951718) (lf 3359063))) (node (node (node (lf 630829) (lf 14227767301) (lf 630829) (lf 630829)) (lf 106114751783085) (lf 8781650092566125297862) (lf 13577312605488510795824)) (node (node (lf 118208171532435) (lf 15704342545) (lf 118208171532435) (lf 118208171532435)) (lf 11511308765289616048152) (lf 8120967253) (lf 141303956119745)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 105784551419033653416149022) (lf 3244337)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 136355549880488) (lf 3424613))) (node (node (node (lf 1433745) (lf 1187847) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 120407194837147) (lf 14630469656) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487979) (lf 50033349713947) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 16107700336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557171361) (lf 6510338129) (lf 3440955)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 8389501035) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 14832738507) (lf 1135037413930401964)) (node (node (lf 1812127763) (lf 16107044871) (lf 1812127763) (lf 1812127763)) (lf 103366241058964) (lf 120960574849172) (lf 138554170359994)) (node (node (lf 12684861589) (lf 138549740404776) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 68725718556749) (lf 3195157)) (node (node (lf 100616656707747) (lf 119861129461846) (lf 100616656707747) (lf 100616656707747)) (lf 111063963566275) (lf 6913024035) (lf 3162443))) (node (node (node (lf 1237127) (lf 1089543) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 7449862223) (lf 132507192090831)) (node (node (lf 46732801187861) (lf 1573009) (lf 46732801187861) (lf 46732801187861)) (lf 104465886920854) (lf 122060220711062) (lf 25636487230)) (node (node (lf 12819095703) (lf 12214403126) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 9298167940976811278492) (lf 3375401)) (node (node (lf 10920688686960707141640) (lf 136354475212896) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630151028807) (lf 130857454854342) (lf 3359067))) (node (node (node (lf 1417373) (lf 14630469637) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 963857191810515078) (lf 16643981329) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288719529) (lf 8120868889) (lf 1157563659344150720)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (lf 864796144299262110) (lf 123710025162959) (lf 3424565)) (node (lf 32438613270563) (lf 5436416069) (lf 59930565173291) (lf 3359079))) (node (node (node (lf 1695879) (lf 11274616839) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 5839151171) (lf 679987)) (node (node (lf 981886983952629915) (lf 16107044888) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455804051498) (lf 12765561280206010400794) (lf 3383707)) (node (node (lf 99517413531813) (lf 14362001480) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595545776) (lf 123710025212065) (lf 3178813)) (node (lf 3288703019) (lf 120410416439491) (lf 68726792478765) (lf 3441009))))) (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 7315267629) (lf 5436448843) (lf 68727060930605)) (node (node (lf 139273) (lf 589831) (lf 139273) (lf 139273)) (lf 11363464596172608782372) (lf 1744981) (lf 17181909224)) (node (node (lf 6241361947) (lf 102265856147496) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 53332555817045) (lf 3260685)) (node (node (lf 30239321546787) (lf 16107044936) (lf 30239321546787) (lf 30239321546787)) (lf 1597507) (lf 1013431976714698912) (lf 3350935))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (lf 4228259887) (lf 15906480325) (lf 62129856897103)) (node (node (lf 10134659219) (lf 196625) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947542) (lf 1761367) (lf 208915598639164)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 121510733455565) (lf 3490073)) (node (node (lf 100617059360931) (lf 136353804124246) (lf 100617059360931) (lf 100617059360931)) (lf 5167980613) (lf 195720318304292) (lf 3178833))) (node (node (node (lf 79174032212100) (lf 11274616837) (lf 79174032212100) (lf 79174032212100)) (lf 8781505959783715651750) (lf 16040730831) (lf 131407411994799)) (node (node (lf 954848892909928580) (lf 14362001425) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339772715033) (lf 6510272585) (lf 141304224751841)) (node (node (lf 10625473221738958618640) (lf 126456051843126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228309023) (lf 6510338127) (lf 3522857)) (node (node (lf 128104447402149) (lf 138553901154406) (lf 128104447402149) (lf 128104447402149)) (lf 98531217785703672605851654) (lf 136905372803303) (lf 3277149))) (node (node (node (lf 385041) (lf 16107044869) (lf 385041) (lf 385041)) (lf 8855234388183685070992) (lf 132505178595533) (lf 132507057660081)) (node (node (lf 84626873552489231146975240) (lf 12080021528) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614280873) (lf 12691900401952093700120) (lf 3219847)) (node (node (lf 29139809902627) (lf 1572936) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421857) (lf 1008928926708973726) (lf 3408183)) (node (lf 10994736881380318609451) (lf 58829979623499) (lf 13355929156955920744490) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 5436448837) (lf 132507057873101)) (node (node (lf 1319057) (lf 14362001415) (lf 1319057) (lf 1319057)) (lf 11363464596172608667668) (lf 51132995624981) (lf 140754200363192)) (node (node (lf 6241361941) (lf 117659019165736) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 51133398294605) (lf 3211535)) (node (node (lf 56628540153895) (lf 119860995244116) (lf 56628540153895) (lf 56628540153895)) (lf 5033746499) (lf 1153045214430625952) (lf 3227973))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (lf 7449468971) (lf 5436465223) (lf 61030076833839)) (node (node (lf 1220629) (lf 12080021521) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 52232641470535) (lf 16980484317)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 139103322218709) (lf 3211553)) (node (node (lf 6715398561535624495238) (lf 128657491050586) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111747289283) (lf 1612349146651181126) (lf 3342675))) (node (node (node (lf 237573) (lf 1572869) (lf 237573) (lf 237573)) (lf 11215841098488869093392) (lf 14966972615) (lf 1974385)) (node (node (lf 47832447000599) (lf 15033573472) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119913) (lf 5839069209) (lf 141304224555201)) (node (node (lf 1008894837821505680) (lf 138550679928886) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115691405471) (lf 6376087583) (lf 3309867)) (node (node (lf 6789194545579406164104) (lf 136355548954736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023109831) (lf 136355549880550) (lf 3514795))) (node (node (node (lf 647199) (lf 16912449541) (lf 647199) (lf 647199)) (lf 3959857203) (lf 1080978823360118928) (lf 9445818464107210014896)) (node (node (lf 50031738707987) (lf 589848) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 51133398278219) (lf 3326211)) (node (node (lf 3020234789) (lf 15033958496) (lf 3020234789) (lf 3020234789)) (lf 141300197744825) (lf 1843297) (lf 3211577)) (node (lf 102816082649251) (lf 12175256455500821782594) (lf 7584194667) (lf 3506539)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 7315628109) (lf 1135039063399416012)) (node (node (lf 1543675923) (lf 15435874311) (lf 1543675923) (lf 1543675923)) (lf 103366442524836) (lf 12544200348022960848916) (lf 1925339)) (node (node (lf 10805813397) (lf 128654135607336) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 68725987057749) (lf 3326223)) (node (node (lf 88858040197222780681601030) (lf 131955623329876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13356277955) (lf 811043) (lf 3342663))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (lf 11879702699) (lf 6375989323) (lf 7449927727)) (node (node (lf 46732801122323) (lf 12482723857) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168982) (lf 14899929286) (lf 1153060608667254972)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 139103053717709) (lf 3211559)) (node (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (lf 116561924366468) (lf 131407277777095) (lf 3424599))) (node (node (node (lf 9887797121271134814212) (lf 14228168788) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783081) (lf 1712209) (lf 1657386792661942320)) (node (node (lf 118209782145171) (lf 15704662122) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 6510256153) (lf 141303419248833)) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 123710025195735) (lf 3309873)) (node (lf 8560118009301034123400) (lf 4899528773) (lf 1925227) (lf 3457381))) (node (node (node (lf 1695889) (lf 1187975) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 5704933443) (lf 9445818463007429755056)) (node (node (lf 102815008776339) (lf 15033171992) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115755) (lf 12765570287955625001034) (lf 3482023)) (node (node (lf 95119098552483) (lf 16644571256) (lf 95119098552483) (lf 95119098552483)) (lf 141300197728417) (lf 12986944728738600452128) (lf 3473723)) (node (lf 1053944578930204834) (lf 129206509478091) (lf 7315742797) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 14027432133) (lf 1957999)) (node (node (lf 5570224147) (lf 16107233392) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 14765695124) (lf 2072701)) (node (node (lf 14832345237) (lf 100067638165556) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 68725718556701) (lf 3227925)) (node (node (lf 127004935774371) (lf 123159664394326) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 7181459523) (lf 3195211))) (node (node (node (lf 1368199) (lf 139269) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 100949364644900102929465414) (lf 132507192090799)) (node (node (lf 83418980732527781374738436) (lf 589841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1515577) (lf 6510272597) (lf 25636356158)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 9298154428528259072156) (lf 3408169)) (node (node (lf 10920724715757726105608) (lf 138553498501216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 56630687899719) (lf 130857454854310) (lf 3391835))) (node (node (node (lf 1679517) (lf 15033171973) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 62128917192777) (lf 132507191877809)) (node (node (lf 13745439023113) (lf 16644186232) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184567) (lf 8120967241) (lf 1157563658807279808)) (node (node (lf 11476967587) (lf 128655343566906) (lf 11476967587) (lf 11476967587)) (lf 864796144030826654) (lf 123710025162911) (lf 3473717)) (node (lf 58827831894059) (lf 44535120437257) (lf 59930564976683) (lf 3408231))) (node (node (node (lf 1433759) (lf 12080021511) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 5839151123) (lf 203416228479026)) (node (node (lf 1286173) (lf 16643981336) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 3227913)) (node (node (lf 774711505958748292) (lf 14630469704) (lf 774711505958748292) (lf 774711505958748292)) (lf 9445602264933595545760) (lf 123710025113761) (lf 3244349)) (node (lf 3020251173) (lf 129206509461699) (lf 8389533805) (lf 3457393))))) (node (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (lf 4094009381) (lf 5167996997) (lf 8389501005)) (node (node (lf 270353) (lf 1105992) (lf 270353) (lf 270353)) (lf 11363464596172608782356) (lf 5704933445) (lf 140754200363192)) (node (node (lf 2214830101) (lf 12886278184) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 53332555817037) (lf 3293453)) (node (node (lf 56627600613411) (lf 16643981384) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 1153045214564941984) (lf 3547567))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (lf 7449485359) (lf 15906611405) (lf 7584211023)) (node (node (lf 10403094675) (lf 1187864) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 6376054867) (lf 1711436585126035516)) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 139103053766869) (lf 3162395)) (node (node (lf 127005338427555) (lf 138552827412566) (lf 127005338427555) (lf 127005338427555)) (lf 5704851525) (lf 195719646969892) (lf 3211601))) (node (node (node (lf 237585) (lf 12080021509) (lf 237585) (lf 237585)) (lf 1450033) (lf 13893198023) (lf 1080995317913600174)) (node (node (lf 1237015) (lf 14630469649) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 8120967255) (lf 141304224751809)) (node (node (lf 123708011454623) (lf 128655075131446) (lf 123708011454623) (lf 123708011454623)) (lf 11732412989545260630046) (lf 6510338079) (lf 3162411)) (node (node (lf 101716705222823) (lf 131957099724906) (lf 101716705222823) (lf 101716705222823)) (lf 118211393151171) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 647185) (lf 16107217008) (lf 647185) (lf 647185)) (lf 8855301943827497320592) (lf 132506252353743) (lf 141303419314385)) (node (node (lf 1269787) (lf 12214255640) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 1794139) (lf 3227907)) (node (node (lf 2751766563) (lf 14228652116) (lf 2751766563) (lf 2751766563)) (lf 141300197744829) (lf 1008928926708908190) (lf 3424567)) (node (lf 129204361732267) (lf 58829174300739) (lf 13355938164155175485482) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 6241787981) (lf 132507057873069)) (node (node (lf 1450129) (lf 14362402902) (lf 1450129) (lf 1450129)) (lf 103916265447573) (lf 46734814781461) (lf 2072811)) (node (node (lf 6241624093) (lf 119858042454056) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 68725718605909) (lf 3244303)) (node (node (lf 56628003266595) (lf 123159530176596) (lf 56628003266595) (lf 56628003266595)) (lf 5570617411) (lf 843875) (lf 3293509))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 6376005711) (lf 7449960527)) (node (node (lf 29138736029715) (lf 12080783412) (lf 29138736029715) (lf 29138736029715)) (lf 101717107859607) (lf 52232641470487) (lf 16980484285)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 123709890928797) (lf 3277089)) (node (node (lf 8486285992611741450374) (lf 131956025983066) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 112163408068740) (lf 1612349146651181094) (lf 3424597))) (node (node (node (lf 368669) (lf 589829) (lf 368669) (lf 368669)) (lf 11216124826914795126800) (lf 16040714439) (lf 1657386792662171728)) (node (node (lf 47832446984211) (lf 15435874321) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119897) (lf 8120885273) (lf 141303956250849)) (node (node (lf 1335331) (lf 12886425658) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 6376054863) (lf 3178801)) (node (node (lf 8560118009301034123428) (lf 138554572243056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 963883583311200390) (lf 131957033582760) (lf 3375461))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187619) (lf 1080987069898653840) (lf 8892402629997261095088)) (node (node (lf 10404224882845128286226) (lf 14227767320) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399019) (lf 51133398278171) (lf 3350935)) (node (node (lf 3557105701) (lf 15436611686) (lf 3557105701) (lf 3557105701)) (lf 141300197744817) (lf 6510338141) (lf 3359035)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 68727060930667) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 14027432139) (lf 1135039063399415980)) (node (node (lf 1812111379) (lf 15704342535) (lf 1812111379) (lf 1812111379)) (lf 103366442524820) (lf 121510330671253) (lf 1925307)) (node (node (lf 12684894365) (lf 131952670539816) (lf 12684894365) (lf 12684894365)) (lf 11658617006051033448476) (lf 68725987057741) (lf 3391763)) (node (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 7181492323) (lf 3424585))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (lf 12819243183) (lf 7449731147) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 12483436602) (lf 29139004497941) (lf 29139004497941)) (lf 101167352037526) (lf 14899929238) (lf 7449862207)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 139103053717661) (lf 3227943)) (node (node (lf 26940786647049) (lf 128657893703776) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 128108608413863) (lf 3178841))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 132503030849705) (lf 62127843434569) (lf 1657386792527724592)) (node (node (lf 118209782210711) (lf 16107044881) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 8120868937) (lf 1157563659344281824)) (node (node (lf 6644129827) (lf 119859250413626) (lf 6644129827) (lf 6644129827)) (lf 864796144299327662) (lf 123710025195727) (lf 3375413)) (node (lf 8560118009301034107016) (lf 40136939708425) (lf 61030211084363) (lf 3506533))) (node (node (node (lf 1302663) (lf 196615) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 5704933395) (lf 811091)) (node (node (lf 837756402579759250) (lf 15435874328) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 12765570287955625000986) (lf 3514795)) (node (node (lf 99517145063587) (lf 16913006716) (lf 99517145063587) (lf 99517145063587)) (lf 106115288670369) (lf 123710025212113) (lf 3506491)) (node (lf 1053944579064422562) (lf 120410282221763) (lf 7315742765) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486564) (lf 14832771277) (lf 62129856929895)) (node (node (lf 3422773267) (lf 16643981319) (lf 3422773267) (lf 3422773267)) (lf 34638307680295) (lf 14295793812) (lf 68726792364093)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 105180088500219139439820828) (lf 3277077)) (node (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 4899512387) (lf 7315677253) (lf 3293515))) (node (node (node (lf 1630343) (lf 1187973) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 14027448523) (lf 132507192058063)) (node (node (lf 117110136283283) (lf 1187912) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 5839167561) (lf 210014103650366)) (node (node (lf 14966841503) (lf 117659958689846) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 1826911) (lf 3424553)) (node (node (lf 10920724719606218145800) (lf 128658296356966) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56630687883331) (lf 127558852591782) (lf 3440987))) (node (node (node (lf 1679533) (lf 15435874309) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 101553310987325458780586000) (lf 141303419347177)) (node (node (lf 1677910037) (lf 16912449553) (lf 1677910037) (lf 1677910037)) (lf 136901614297257) (lf 6510157849) (lf 3162371)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 860289795624386718) (lf 122610245099727) (lf 3506485)) (node (lf 58827831861283) (lf 12101424440460528091144) (lf 61030076801067) (lf 3424615))) (node (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 33538661834789) (lf 6107586627) (lf 2039929)) (node (node (lf 2214830107) (lf 16912449560) (lf 2214830107) (lf 2214830107)) (lf 11584834534455803985946) (lf 14967087323) (lf 3178765)) (node (node (lf 810740302977712260) (lf 15033172040) (lf 810740302977712260) (lf 810740302977712260)) (lf 9445602264933595480224) (lf 141302345490593) (lf 3277117)) (node (lf 4094009387) (lf 981897982156300482) (lf 7584194637) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c4d284bd1375 0x134c260899c93a7 0x262c263898e93ab 0x24fa4e9c9d313aa) (w 0x25fa4eac93b0996 0x25ea263c4c70996 0x131e263899d09ba 0x1a844ebc6f31049)) (q (w 0x276e386806e93b3 0x1bc371881d0e19 0x6440c989dd8016 0x278619e86ba93bf) (w 0x278e3cd881b0f49 0x203c4f2c82f0ec5 0x206c37f49e78546 0x27a600580550dbe))) (q (q (w 0x2d436fc6df0015 0x187c2d749eb8dc2 0x27be372870093db 0x27ce38689f180aa) (w 0xa8a4fac6e30015 0x33415249f7831a 0x1f5637a87d493f3 0x27f640b89fb8b46)) (q (w 0x1da44ffc7ff0fc1 0x280e15185af1403 0x1f44502c8231021 0x28261ce85a6940f) (w 0x1f6c505c82f0e75 0x283e2c885e6941b 0x1f92508c2430105 0x285640f8a13905e)))) (q (q (q (w 0x285e2c885f30bc1 0x178a50cc63f0105 0x284250dc5910bda 0x206c3c44a11889e) (w 0x164c00547898f36 0x19f250ec6e50dc6 0xc940304a1f88e6 0x288e2c785a49443)) (q (w 0x1f6a512c3a70b4d 0xc341424a27905e 0x1b3c3424a2984da 0x28b616c82b69457) (w 0x1d62517c47310a5 0x20343c94a05940a 0xb8c36886868f27 0x28ce40a88329463))) (q (q (w 0x28d61718289108d 0x1a2251bc3b70971 0x8c1444a3985ba 0x1bec3b74a3b804a) (w 0x1a1a51ec2fb0edf 0x203439b4a3f85ba 0x29063ff88168e6f 0x16b2521c58f0b4d)) (q (w 0x14243524a458776 0x204c40a87fa948f 0x292e513880e9493 0x203c526c82f1059) (w 0x1d72528c6bb149f 0xa242d38a538faa 0xb943454a558b1e 0x2966363868894af))))) (q (q (q (q (w 0xa2237bc6f70f61 0x1ec640888230eb2 0x1d8252dc32b00c1 0x18742de47618df2) (w 0x297e130838294bb 0x1d02530c5610975 0xb5415a4a419482 0x299637887dc94c7)) (q (w 0x6f2533c9e50ead 0x29a63b186fb0e76 0x1a12535c55d096d 0x208c4104a6d8da6) (w 0x29c60ae81f294df 0x29ce37d882d0d71 0x29d62e482e70d0d 0x126253bc1bd1089))) (q (q (w 0x20bc4004a79875a 0x1d0253dc67d0eae 0xb6415a4a7d8dea 0x205c4ff85ae94ff) (w 0x2a0e4ff85b09503 0x20b437d87f70ca1 0x2a1e1308380950b 0x2a2619482d506f9)) (q (w 0x2a2e37d882d0d79 0xe6a546c6270d71 0x2a2c3ab43f187e2 0x20743944a8f8512) (w 0x1bc078870d0e53 0x1af421d86ba9523 0x1bcc40986809527 0x2a5e4078680952b)))) (q (q (q (w 0x2a6e4168a998df6 0x206c3934a9d8d76 0x14fc54d86bc8e4f 0x1bcc4094a9f896e) (w 0x217436988689543 0x1aea551c4df09c6 0x188c5284aa59466 0x1f343924a518d02)) (q (w 0x2a9e30980608e4b 0x211a554c8230fa1 0x14fc34482e3151e 0x2a3e0128023096e) (w 0x2a3e5478a9f10d1 0x12da51aca350d11 0x2a6c35c4a9f8aaa 0x2ab641187589557))) (q (q (w 0x28d23d8c7b10d01 0x1a2251ac0250046 0xb9c53b4aaf85c6 0x29de01280210d12) (w 0x1a22558c4310d71 0x17143424ab385b2 0x2ade11f8082956b 0x1cf255cc6d31099)) (q (w 0xb744264abb9552 0x21a442e8ab90d12 0x33442484cf0992 0x2af62a186bc9573) (w 0x16ba55fc3490569 0x2b0e2c78ac18c46 0x16b2562c58f0b61 0x2b263118ac78b1e)))))) (q (q (q (q (q (w 0x2a9a565c9d70eb5 0x945214aa78c22 0x2b2c3524acd804e 0x2b4652687ce959f) (w 0x1ae239fc8150e7d 0x2a8c4274ad38c66 0x211c1358a8e9547 0x31c0708aa3155e)) (q (w 0x1bc43ac8a34951f 0x2a3c1508a770e7a 0x211c51c884904d6 0x3844268aa3155e) (w 0x1be43a242a190ae 0x1bec3ed8ac48df3 0x138c4274745952e 0xa8655c82a110d2))) (q (q (w 0x1a8251ac26b0511 0x2a3e4128a778bfa 0x217a54bc39507a1 0x2b4435c4aa3959a) (w 0x2b5618682fc9573 0x1bbe03786ef0e29 0x9841bc47158f92 0xc6c14a47c985c2)) (q (w 0x297e1708a5e95af 0x2ac2543c2e1150d 0x17f43514ab1885e 0x2b6e1de85ac95b3) (w 0x1fc43c14add8b2e 0xd1e03783470e22 0x2a8a3c1c2a11081 0x289c3e74adf8b8a)))) (q (q (q (w 0x1ece41787b295c3 0x1ed2506ca0d0379 0x293440f47b5902a 0x1a22572c6a115c7) (w 0x20b43604ae7857a 0x20443404ae98df6 0x2af2576c6f115d7 0x60c2e14abd867a)) (q (w 0x1d66576875895df 0x1e62576c63f0b75 0x9841bd47998ffe 0x2bce30e86b895e3) (w 0x1d0437a88170d01 0x1d063208a188deb 0xa5a50cc55b0b05 0x13c433e4af58652))) (q (q (w 0x1bec3f288010bc2 0x4c409d837e8fcb 0x1a442a089b095ef 0x2442c588cc95f3) (w 0x108c1d94afb811a 0x2bb61e68aec95fb 0x2bfe0a485330b0d 0x16f2580c2db0565)) (q (w 0x296a581c641034e 0xc1c1c14a5b865a 0x2c16144828b057a 0xece1cb84190765) (w 0x16923cdc81b0f35 0x1f1c3f94b0794a6 0x1fce03786370e26 0x168c584c9d90fa5))))) (q (q (q (q (w 0xa1a586c3a71617 0x17cc3504b0f8172 0x1b7e37086de9623 0x204a370c3a70b45) (w 0x1bfc02a49d993b2 0x2c4e2f686e08dff 0xfb258ac0b7050d 0x2c5e2f385e30816)) (q (w 0x27d24f9c9f300dd 0x1b8a372c6e50746 0x17b42d146e3903a 0x2a943b349f58b22) (w 0x17cc3514b198546 0x2c760c685b09637 0x1a9a58fc5150d41 0xfac27e4b218be6))) (q (q (w 0x2c961d285a29647 0x195a593c62b0b5d 0x11743274b2988ba 0x2cb616c82949657) (w 0x19424ebc9d70fa5 0x9cc15241b5836a 0x2cc64eb8b1a965f 0x1884599c5430d71)) (q (w 0x2cde31585ac966b 0x1bec59cc7cf0b49 0x16442d24b3b905a 0x1bc43e885a4967b) (w 0x2cec35c4b3f9022 0x6a42df4b418c42 0x2d160d485c29687 0x19c25a3c2e50d0d)))) (q (q (q (w 0x17b45a04b498c96 0x188435c4b418b22 0x2d360b782889697 0x2d3e37d88010cf9) (w 0x2d462c781910b5d 0x28925a9c4d9114d 0x2d560b7828514a6 0x1f7a5a9cb53117d)) (q (w 0x2d664198b57902a 0x20cc5adc8150ecd 0x200a5afc2a316bb 0x2d4c4614a6594ca) (w 0x2d860c685ae96a7 0x23725b1c0b90511 0x17ac2d14b658d02 0x1bcc41986b896cf))) (q (q (w 0x188c35c4b698fbe 0x2db626f88a696d7 0x288a5b7c4dd117d 0xe7424f4b7182de) (w 0x2dd626f88be96e7 0x127a5b9c0ad16e5 0x36400d80a5075e 0x1c443a8059107e)) (q (w 0x149c2968566907f 0x21d65a9807500e2 0x2dde5a5869711a9 0x22ea5bcc4ff0acd) (w 0x15e45bc4b7b85ba 0x1c45bd868916fb 0x1c45bc4b7b80ea 0xe0445d4b7980ea))))))) (q (q (q (q (q (q (w 0x1bec41686bd0676 0x23c0468a77103e 0x2ddc18688b696ff 0x1bc441688210d4a) (w 0x1a0440788110df6 0xaf445d82d5115e 0x2dde54a8824916f 0x22dc5bf4b818d4a)) (q (w 0x14fc2818b790af2 0x21d44708b7b11ba 0x2de64ec8680916f 0x18742f58b7d0ce1) (w 0x20b441086b90d42 0x203c40886fb0de2 0x244047807500e2 0x21d4470853f0a06))) (q (q (w 0x233245bc8b711b2 0x23742bc8b6f96de 0x2b8c35c4b7f96f6 0x2d925c2c6a11707) (w 0x1a9245bc8b716f6 0xc1c35e8b6595c6 0x2341c083830676 0xaf445d8b7f011e)) (q (w 0x238429f8503116e 0xb2445348b790ea 0x2dfe41787f696f7 0x1ae45c3c64f105a) (w 0x1d40388b7c9713 0x20ac3b0828496fb 0xc1c45586a502de 0xcec45d837f05ce)))) (q (q (q (w 0xaf4047808d0d7a 0x163c58e4b8b84d6 0x172c2e288ab11a2 0x1f7c35085fd11b2) (w 0x20cc37d86f3103e 0xb8c45746f3905a 0xedc3798b8b1176 0x22cc342883f0972)) (q (w 0x1a042fe89d88de7 0x18742f58670907f 0x20b441086b90d42 0x203c40886fb0de2) (w 0x22ae048808f0d02 0x22ae455883f11b1 0x140c15e86f311ba 0x21d44708b530a7e))) (q (q (w 0x22aa379cb7d116e 0x238429f850316f6 0x2df445b88b310ea 0x21d434488dc90eb) (w 0x15aa379cb7d0de6 0x1d403885690a42 0x2002038c6f316a6 0x1bce33e81bd1416)) (q (w 0x1bc637888210d41 0x1f6c37d881f0d41 0x200618686a48df7 0x20fa43acacf0509) (w 0x17bc35048ab8a06 0x1f2e3e687ca915f 0x1f863ff87e10b59 0x2cf2387c70f00dd))))) (q (q (q (q (w 0xef456348b38bda 0x23463ff87fc916f 0x23863108b871695 0xaca4ecc3cb0969) (w 0x187435d4a0b8676 0x2d4e0ce85bc959f 0x23745bdc6d31175 0x229c27188be96fb)) (q (w 0x16429d858b16fa 0x1c4048808d00ae 0x20125c5c6a916fb 0x28ce33e86b91466) (w 0x1cc03a8ab51691 0x2e22039c091011e 0x17b431088bf08ba 0x1ab446a807311b2))) (q (q (w 0x233446485410d1e 0x1ce5c58b7d0a5a 0x23745be852d16dd 0xedc25a407380e6) (w 0x20543ef85ad00eb 0x14f4354858a8d5b 0x15c02c80730a72 0x15e0388091011a)) (q (w 0x233202cc33b0d75 0x1ce02b852109c2 0x229c03984db1185 0x163c2fe86e080e7) (w 0x14f62fe864e8a73 0xa92370c7870ed5 0x2a643b1476b96b6 0x1e5e40a87969193)))) (q (q (q (w 0x1bee2fe86fb1591 0x23564668b75114d 0x23542b68b7b15f5 0x1ce03988dd00e2) (w 0x1a2a46ac6d1155d 0x1b4455a48d985d2 0x1f863f088349533 0x1fe257dc8150fa5)) (q (w 0x1eba378c64f0de2 0x2342c547af902a 0x9b41424b498122 0x16b457085a296df) (w 0x2dee1cb840096eb 0x201a5beca530509 0x206c38549fb93f6 0x19f453285ac8e17))) (q (q (w 0x2aec0de4a65877a 0x163c2c889be9577 0x5bc5be8b709713 0xe9c4fd8a1e96fb) (w 0x9b4135893693f7 0xac017849e943f 0x2ade01e8ab69717 0x280e0c685971405)) (q (w 0x2d1a401c8030cf9 0x10842354b478b96 0xa5408d80c4971b 0x4fc1ad4b8f8532) (w 0x17402f83329723 0x14c429980608667 0x14dc29a80609727 0x28165028284972b)))))) (q (q (q (q (q (w 0xf3c220844f0cdd 0x2e6655287de972f 0x1af25cdcb8713c1 0xd5a5cec3450aa2) (w 0x12da1abc35900fa 0x18621acc13b027e 0xaea30cc05d00b6 0xcf417e4b9f8352)) (q (w 0x1a3c4c94ba184e6 0xaca5d2c9991747 0x164c1d54ba78346 0x185a5d4c5a50b52) (w 0x1fe230ac61500be 0x194430bc6a314de 0x2eb62c785ae9757 0xe6a5d7c5fd1329))) (q (q (w 0xf1c25a4bb187fa 0x2ed62ad84b49767 0x2ede4c584cf11dd 0x1a8a5bfcb7f0fb5) (w 0x4440a64bb9860e 0x14fc25a4bbb825e 0x2efe1db86b9177b 0xc1c1bd4bc19592)) (q (w 0x17f432886a3048e 0x1a5c4c94bc38c46 0x1ae25e3c5ed178b 0x18742dd4bc98c56) (w 0x2f3657186a29797 0x6025e7c5090d41 0x17b44c94bd182ba 0x1e2e40e878a97a7)))) (q (q (q (w 0x1c0c3c6c80d0f19 0x1d425eac0550756 0x9344f7c05513de 0x2f6628488ae97af) (w 0x1d541d587c70f1d 0x1944327824d081a 0x1b8e371800a8f1f 0x2b1a3c7c3870f1d)) (q (w 0x18845e24bdb977e 0x2f763688995178b 0x26445efc5c90d19 0x1825f0c2e70c46) (w 0x19cc18f831d0842 0x172c130866d06f6 0x18745ee8be1132a 0x2f7617388c310aa))) (q (q (w 0x20bc3ef882d1781 0x193c3fd87f7102a 0x2b8c457482d8bfa 0x15042848bc19696) (w 0x1a6434b898d1326 0x1a2c2e4899097c3 0x26644c7845d105a 0x1b4436386d3132a)) (q (w 0x20b65ee82e712f2 0x1a2230bc6170c9d 0x20b64168bdd85ce 0x25e25f1c5cb0d19) (w 0x1b4c4c78be5898a 0x193a5f3c82d1316 0x1fdc5e14be987b6 0x1f6c411882f1042))))) (q (q (q (q (w 0x26541de8ac90fba 0x25e42e485cb1322 0x1a4c4cc882d1316 0x2cca3edc2e717ce) (w 0x1a32416c45d170e 0x1f6e1738be70fb6 0x108633684210ce5 0x1a8a5e1c5091319)) (q (w 0x208456c4be78bde 0x138c4774beb9046 0x1f6c4cb8bed92f2 0x1543e387068fb7) (w 0x2fbe16488ee8e0f 0xa1a5f8c8130d02 0xc541434bf3821a 0x151c35e4bf5816e))) (q (q (w 0xa8a5fcc34517ef 0x1525fdc2330462 0x1a8418a83130a2e 0xc543524bfd8d46) (w 0x25e2600c51917ff 0x1c2c0374c0389ba 0x183430780608e17 0x301e2348588980b)) (q (w 0x2ff42fd85f900a9 0x1bc386881d0e02 0x1f9a2fdcc010c5e 0x20543ad47019046) (w 0x1d6e3ff87ea8e1b 0x1e3a3f3c3950b7d 0x168c351820708ba 0x288c56481930c9e)))) (q (q (q (w 0x188c561858f0bfa 0x1fae16089f88f1f 0x1f7c41087fd0f1d 0x205441187ff0fa6) (w 0x1aec4198831106a 0x26544cc898f0c46 0x214c36886c70da6 0x24f419d81b31182)) (q (w 0x1e3e4c887db0692 0xcec5f8caa517e1 0x1e3c4cb8349127a 0x26443ed89950c46) (w 0x300e601899697fb 0x1e3c5fe86d5131e 0x1b1c5f089988f1f 0x1b4c4c786d1132a))) (q (q (w 0x16125fecc0317c3 0x140c22a898b0ab6 0x1ff4350864f0996 0x20d441187ff1042) (w 0x25e45e286bb1062 0x263c36689990bfa 0xd34041833b17fa 0xdc444588c30696)) (q (w 0x26543ed8be1132e 0x2f2c1e68bb686e3 0x20c57689d29043 0x222c1a68be10696) (w 0x1b543c785c71186 0x193a1b8c7db06e2 0x168c56483d387a6 0x1ffc3e987df0ffa)))))))) (q (q (q (q (q (q (q (w 0x1aec4198835102a 0x163c3ed86230676 0x26444ca8979178e 0x19b422286748f1f) (w 0x1e3c1b88be28fa7 0xb9c60147df9806 0xb9c5f147df8fbe 0xc7c0a483828ffb)) (q (w 0x19c46028992978f 0x230c42a861d0c56 0x2f865f7893c9797 0x2a725f7c7db0692) (w 0x98419d8bc71796 0xd2c1a6808308ce 0x2fbc44588c30fb6 0x4ac06489de978f))) (q (q (w 0x1af415182a5073e 0x1f4441987630b46 0x208c40a882f0b1e 0x17ac4088813101e) (w 0x1874338868112f2 0x264446088531112 0x162a3b1c26b04c2 0x3344c587d18ab6)) (q (w 0x1d8c5528767054a 0xb84477892504d6 0x265c5f78bc706d6 0x1f7c4c784670ffa) (w 0xd3404184290676 0x24f444588c30696 0x26441b887db0692 0xdc45ef47638f1e)))) (q (q (q (w 0x2f145f847678ec6 0x1f6c1a4893d0676 0xf342e1478f932e 0x26543b3878e8fbf) (w 0x1104226858a8ecf 0x187441081c90b86 0x13844c78a9d132e 0xb9c1b5899711de)) (q (w 0x20c19d8767057a 0x222c461834b069a 0x1d9e3b183710fb6 0x171c33984410b75) (w 0x1d8c3b382610e82 0xd2c1a6808306e2 0xdc63ed888b1186 0x99a19cc05f0671))) (q (q (w 0xbc1d94741841a 0x1d8e20c8b7a8767 0x5fa3b3c08d1775 0xb40be417f805a) (w 0x606016818082fb 0xeba1dac02f0769 0xf40d743af805e 0x6c601e81b0835f)) (q (w 0x6b2133c08f04cd 0xec06d41ad807a 0x36601d80d881b7 0x5323c7c03f1421) (w 0xe4022414d811a 0x116046814a8073 0x98a0a5c08f04d1 0x23c1324263811e))))) (q (q (q (q (w 0x31601580c484cb 0x11b2061c02b0185 0x24423542698122 0x11b6048846e88d7) (w 0xf421d8c02f0761 0xfc1e743d1807e 0x11be0178afc879f 0x2e323edc03f152d)) (q (w 0x23c3a047fd8122 0x1d061718ad6811f 0x1182409c20f17a1 0x8402144618116) (w 0x10e045845e8043 0xf121d5c0270755 0xdc1e143c5806e 0x66601a81988787))) (q (q (w 0x65a0cac0350329 0x940b94197806a 0x936044824c82e7 0x51205ec0230179) (w 0x2241284145810e 0x93e044824e84a3 0x2bfa068c03301a1 0x187c56e445f8d9a)) (q (w 0x230e01f8b969043 0x27ea4efc58f16e9 0x1b9c00549fb8b22 0x1ba6374800a8dcf) (w 0x2a375c6eb0015 0x1c1402a400b8dda 0x1c0e38180548ddb 0x1ba02ac70900a9)))) (q (q (q (w 0x1c4c03747058e22 0x28e38b80a280df 0x10f20acc73102b1 0x1eb4241443d8f46) (w 0x120e3d584828e13 0x19f2388c8070cf9 0x202433e4713900a 0x19f6405867c8e2f)) (q (w 0x1f0221ec7ff0879 0x1e1c3bc47318f9a 0x1e1e41787ba8ef3 0x1dc20acc82f02b1) (w 0x208c3de47719046 0x28e41180a28f47 0x1c4a3d5c8231005 0x206c3a34713902a))) (q (q (w 0x1c6e40e871a8e8f 0x1e723a4c81d0e91 0x203437e479d903a 0x1c76406871c8dfb) (w 0x1cca391c80d0e45 0x20343734733901a 0x1ba63f886e88dcf 0x1c12376c7f10dd9)) (q (w 0x1f1c3cf47058fe2 0x1bae3e386ea8f3f 0x2a037c7c700dd 0x1e1402a400b8f0a) (w 0xee01d801e80ab 0x7a03dc07b003d 0xfc00f403d807a 0x1de03b801e807f)))))) (q (q (q (q (q (w 0x7a03cc079003d 0x221c00f478590f2 0x1eee44c801e8f5b 0x7a3dec8a3003d) (w 0x223c00f47c19116 0x7e44e801e8f8f 0x20a009c0130105 0x5c0414015802a)) (q (w 0x2140188020802f 0xa601480388043 0x204a01cc235011d 0x210c3c2402d805a) (w 0x23e42887ac8107 0x1ef23c2c8630f75 0x21543e047ad90de 0x1ef642c87c68f77))) (q (q (w 0x288a00fc867003d 0x8640be47c182da 0x28a23e3c299052e 0xf42e147cd82de) (w 0x17407b47f1807e 0x200e56586a28fff 0xc342fe88058f9a 0x269426488fc900f)) (q (w 0x35415a48099376 0x127c08e84989017 0x203429d8498901b 0x20563e6891c9027) (w 0x261a404c4c71011 0x206e4dd88fd09be 0x20764bf84e111d9 0x207426e84e311e9)))) (q (q (q (w 0x4f406d481b9036 0x159403f8562903b 0x19242da84b88ac7 0x11442b3807d027a) (w 0xcf435e45638ac6 0x17f42f989c68acb 0x208e2c885a28c93 0x2e24417c5f30b45)) (q (w 0x216630f85e09087 0x218e4a48b4b128d 0x159449c48678aca 0x21e619e893890df) (w 0x2c9a443c86f129d 0x1594473488b8b2e 0x12e244cc8e9111f 0xe6a44ec03f0076))) (q (q (w 0x170a224c44d0892 0x9040b048a3834e 0x4d40a64a11847a 0xb4402081c0952f) (w 0x2a962f98946953b 0x2bf616482c711c5 0x2bf448182d111cd 0x304193829695fb)) (q (w 0x127c1ca84b895ff 0x2dd613982a2964f 0x266a57ccaf91375 0x26725bdc5410a86) (w 0x2dee5bd89a90a92 0x2e3648382cd1241 0x276a5cbc59513b9 0x164c5cb4bbb8e52))))) (q (q (q (q (w 0x2f162c78990972f 0x2f1e2b287ab1061 0x2f2e26184bd11e9 0x2f2c4ce84d511e1) (w 0x1c8e391870e9797 0x2f2c4c78be51315 0x2eee5dd80ee9797 0x26644de84bd134d)) (q (w 0x2f9613687aa97a3 0x251a5f7c09b09f9 0x1c0a5f8c33d0d1e 0x1a3c47c4bfd8e3a) (w 0x302634789149807 0x24b2605c0ed13d1 0x2d2c31589310b8a 0x16446014c0d8d72))) (q (q (w 0x26e455a89b49807 0x20c435c8b4b0c56 0x1a3c4db85910f56 0xb744754c0f84da) (w 0x300c3894c118d12 0x9b4608888f1066 0x223e23c8c0f0992 0x300e49584c911c9)) (q (w 0x13144c4488f911e 0x1a1a447c88f137a 0xb744d586878b8a 0x2d2c4a0862b135e) (w 0x93a607c5650d72 0x25aa4f7c22313de 0x1ba438f4c139472 0x614066830b017a)))) (q (q (q (w 0xa8c1528b6f0512 0x304c4a0833d057e 0x2d6c389847b08fa 0x164460788330e1a) (w 0x9b44b5868f135a 0x243c49489b302de 0x1214447885b1122 0xb74343899e88f7)) (q (w 0x2d2c49f862b1346 0x702374c5650d72 0x25a2447c1bd13de 0x37c05e49ef9472) (w 0x61418586df0e32 0xa8c1528b6f0512 0x27bc49f833d057e 0x2d6c389848108fe))) (q (q (w 0x164437488330e1a 0x9b44b4868f1342 0x22344cd892702de 0x11ec4d3890d10ae) (w 0x1eaa06fc48516f6 0x1a3c4e4447b8b22 0xd0419f89f28dd3 0x17d42fb830b0e33)) (q (w 0x27be35e86b90c5e 0x16944ed85f513e1 0x2f2c06f8808982b 0x2f2e220846a81bf) (w 0x260a60bc68f137d 0xb744b94c198d1e 0x113c1e74c1b90ce 0x165c3158a32983b))))))) (q (q (q (q (q (q (w 0x307e19e82a49467 0xafc0c68b5d16e9 0x2534610c565067a 0x303e607896a9847) (w 0x159448e8a3f1241 0x309e3cd86fe984b 0x30a64e3845d1305 0x30ae4b282dd1275)) (q (w 0x120423f80eb13b9 0x30be0c6888a985b 0x30c6184816b0509 0x30ce0c5818713b9) (w 0x167461ac47f0f55 0x169c5b98288986f 0x5bc5b9caa9155a 0x1a0440885911873))) (q (q (w 0xdfa61dc2cd04da 0x9b45b94c3d829a 0x23f261fc16f0b22 0xaf4620c2cb0d12) (w 0x30fe61d8c3f1887 0x1043aa824f0381 0x236c4c388fd00de 0x97c4b74c45913e)) (q (w 0x306c55a8aa70ce2 0x12d409e85670886 0x2e541d78395164e 0x1a2429b853500e6) (w 0x311424e8b8b093e 0x2dbc1448309015a 0x1af419f834104da 0x1ce62186b90c3a)))) (q (q (q (w 0x233e467889513e5 0x303c27c8ab501d2 0x126434485031836 0x175c013839d188a) (w 0x16942d385f50bee 0x1d743ab87d50f0e 0x5bc2c885d500e6 0x18bc35e833f0682)) (q (w 0x20c435c862b1886 0x5bc5a08c3f0e7a 0x188432740739876 0x25f44d785ed08ba) (w 0x1fe459b89ab156a 0xedc15e8b730fba 0x16440b784b50d12 0x1cc29f85411362))) (q (q (w 0x2dba039c26d1876 0x2ab452685a513de 0x1a04408880f1552 0x27be0b78591059a) (w 0x1a244e282dd1845 0x273c4f789d1156a 0x21b446f88a11682 0x26cc2a0897702de)) (q (w 0x238a039c0df00e6 0xd0435e4c0f89c2 0x240c16e89069837 0xedc25c80c7183e) (w 0x20cc5ad8b570b5a 0x1644136862b0d72 0x11744704c23857a 0x242448b88e18bda))))) (q (q (q (q (w 0x1a246118913156a 0x243c2a08c0f1232 0x1a02039c0df00e6 0x302448d4b8d971a) (w 0x1a3c4b84c0980e6 0x1af45f882dd1847 0x1a2415e8b731062 0x1ba42c7816f04da)) (q (w 0x25dc51c894c9877 0x308461d89d1187f 0x20415781ac9843 0x4f42b185670b86) (w 0x741ca8b27096a 0x127424f8535075e 0xaf45568289015a 0x2fc426f8c108ac7))) (q (q (w 0x30642b188310d7a 0x9b43428ab50d12 0x158e3748c1702de 0x2fc64c484df11fd) (w 0x26b22b1cc210ac6 0x15044d98c178d1e 0x1fba2b1c5631833 0x305a610c60b00aa)) (q (w 0x2dcc281867709ee 0xa2405687a3093a 0x305e0b782cd155a 0x2dcc281867709ed) (w 0xa2405687a3093a 0x104c4f84c3b955a 0x2b4c621c5a713b6 0x31160b7858f16e2)))) (q (q (q (w 0xbc460b8c3b1365 0xa144078a4d0d7a 0x9b43408811155a 0x158c60c816f059a) (w 0x1ce06f80731812 0x24b449183d5166d 0x2d042d389310b8a 0x24c22b1c6850b22)) (q (w 0x18bc21e892308ba 0x1c3c1db8ab507d2 0x62437384b9125a 0x31c06580c9031a) (w 0xcf41528b75186e 0xb74472891d04e6 0x2d5c2b181671242 0x20c441a8afb16b6))) (q (q (w 0x1a1460682bd1066 0x22b443e88470d12 0x1204373443d8a82 0x302661b87ab0ac7) (w 0x9ec17b8b230dcd 0x2c8e3d18c090cf6 0xeac1278a9d11c9 0x16942d385f50bee)) (q (w 0x1d54591800902ce 0x18bc387806f0f1a 0x1af435c8341067e 0x2aa453e8a4d1696) (w 0x12144088817101e 0x1644456887d108e 0x302616888e49647 0x24cc5918c0d8d02)))))) (q (q (q (q (q (w 0x10f62a08901087a 0x24a421e868f125d 0x1ce06f8073126a 0x14fc21ec0c7096d) (w 0x159419e82a51647 0x20c44b682dd1286 0x5bc2c88b730eca 0x305e15e826d1222)) (q (w 0x1a2460b868f136d 0x26dc2c88b72982f 0xb3434088110d1e 0x5bc1368c171376) (w 0x1cc4de89111256 0x2e4471407381be 0x242c26a88e281bf 0x30662698918982f))) (q (q (w 0x2dbc1858309111d 0x25e2447c70d0e7e 0x23b2623c8ef09be 0x311c05c8c4989a2) (w 0x20cc386826d0512 0x23ca623cae702de 0x11dc36f4c4b89aa 0x312c4c64c4d88ea)) (q (w 0x10ac1f74c4b8a82 0x1e840a28575080a 0x1654371800b0e5a 0x3b407583930b22) (w 0x135427b84f501d2 0x11cc28285410e26 0x265c434889f1362 0x1e8c419826d188e)))) (q (q (q (w 0xe4e41b87cb1062 0x15944b38a391279 0x13546088898880b 0x23f2202c2ed080a) (w 0x1016202899709aa 0x101244cca530511 0x2e8a1c9c3931896 0x2224460885313de)) (q (w 0x169a202cc171332 0xa24247c677091e 0x1016269840493df 0xb34618c26d1861) (w 0x1504269898c988f 0x1cc60b8393080a 0x23d426c897e8727 0x305e31089e0880b))) (q (q (w 0xe4c202c405131d 0x18e42dd439380e6 0x313e26a88e49897 0x2492628c59307dd) (w 0x1cc1c9892b189e 0xe4e1168a9080e7 0x313e039869117e1 0xa1c629c0ad0939)) (q (w 0x5bc2d44c558e1a 0x5bc3ac8b6e98af 0x16443188c1498b3 0x2dc431a8c42982b) (w 0x178a621c16f0b1e 0x31762c88c5b8bea 0x78c180809701e1 0xbf262fc7290e92))))) (q (q (q (q (w 0xf2630c2870202 0xa1a631c0170026 0x3196136830b0176 0x1c4a633c0cd11c5) (w 0x2682634c4750b3a 0x18844b94c6b8b22 0xe9c2d44c6d92e2 0x31c6608893898df)) (q (w 0x342634cc6903c5 0x1c8e1528bfb0e46 0x89e11382310371 0x702118c5911391) (w 0x318a639c0850112 0x2ce263ac1a9079a 0x164453d4b39969e 0x2c8c35e4a7b8512))) (q (q (w 0x31de3b28831054a 0x2daa63cc15f03e1 0x11dc3714b6b8a86 0x18844db447588ea) (w 0x18ac4db4c7b9372 0x315662a883298fb 0x1cc62786911379 0x28762ca8a1c80e7)) (q (w 0x2d3c2d382790dc9 0x313e24786e5943a 0x247463fca391241 0x24bc31089309903) (w 0x32162c8892e9907 0xa1c05c84d311f9 0x2094386826d061a 0x23f2643c5151002)))) (q (q (q (w 0x322e1668c898596 0x78c1804c87990e 0x1c9c3a3859d01e2 0x1bfc38186e7169e) (w 0x10540b280b5091a 0x311c5b78c65050e 0x2ab43b888010d46 0xc34408880f14de)) (q (w 0xb3434082cd04da 0x224c42e88cb1376 0xcfc1a084e7190e 0x321c60c8910990f) (w 0x321e38687cc9833 0x323e4008c8d904a 0xb2c6244c918a2a 0x13546084c499922))) (q (q (w 0x312619e8c491206 0x25b2648c9ff0e21 0x306462489431472 0x3c260cc073067a) (w 0x9b46328287016a 0x324e05d828a9893 0x177c0f14c9582de 0xa2c05a8c4e992f)) (q (w 0x21dc42089db02de 0x207c136830d114a 0x8b4412870d15f6 0x151426884d51212) (w 0xbec35d86bd0a8e 0x200440f876f149a 0x313e136830d0a2a 0xbf264cc2cd18b1))))))))) (q (q (q (q (q (q (q (q (w 0x207c386876f1892 0x1d5a64dc26d104a 0x28f66188201147a 0x1a8c28d851d0dfe) (w 0x1c2c3958c9b1002 0x326e136830d0e0a 0x146c62487270dfd 0x3194618880105fa)) (q (w 0x20c43868a6f0ee2 0x326c5498c499066 0xa2a64dc26d061a 0x5ac0788c9d816a) (w 0x55c2ef81e3009e 0x1c4c3b782fd05f6 0x9b4412881f0e1a 0x328616588f4993f))) (q (q (w 0x217444984e71936 0x1dca64dc9111196 0x8b417d8ca3990e 0x1aea652c26d061a) (w 0x9b41868ca51892 0x326c65088cb10ba 0xbf2624c91109ce 0x9b418681271946)) (q (w 0x328e64388329937 0x31246508c9b0d7a 0x1cc60c8c4f1222 0x1400484829833) (w 0x312630489f08907 0x1bb404b872b01e1 0x313e1368c31050e 0x25c38985df0601)))) (q (q (q (w 0x1c7c62f80bd0132 0x31222efc70513b6 0x145c18686a31802 0xcfc1a089db1002) (w 0x176e2ed81e29893 0xf8c2fc859d0bc1 0x276c37389f118be 0xc342a286b70e1e)) (q (w 0xf8e19f834104da 0x30444a48ab51289 0x1ae46248ad30c4e 0x17e6420833d10ee) (w 0x137c19e8c2b0d11 0x20cc400856f0bf2 0x17e640d8c87104a 0x17e445c8a391161))) (q (q (w 0xa2a2fcc33d1036 0x18ac4e14c4982d6 0x1c7c00280bc98bf 0xa2a2efc7050bbe) (w 0x314c1454c9b82de 0x17f45d44c5382de 0x32a616688fc994f 0x1a240398c8b0bf1)) (q (w 0x17e603985f9057a 0x303c655ca391231 0xcf42fc8903120e 0x2ff65fe80bc8bf3) (w 0xbf251ec26d1479 0x20c43868771189e 0x276c65286bb1066 0x1a8c28b8a3d13e2))))) (q (q (q (q (w 0x151c136830d1002 0x2bc1c94cad8a8a 0xa1c17e82fb0d76 0x207c386876f149a) (w 0x9b41868cad104a 0x2fd2657c5450a8e 0x32bc658cc011596 0x9b465186bd11de)) (q (w 0x2224460885309ce 0x1c343b78c609947 0x31866008825103e 0x328c659c2cb11dd) (w 0x32d62b788009947 0x3186136830d18c1 0x140c65a8c550d79 0x3156136830d1002))) (q (q (w 0x3102651cca3191a 0x310665182bd059a 0xbec35d80970725 0x1dbc526828705fa) (w 0x32d4412881f0e1a 0x9b418685470a8a 0xe4e630887b1152 0x2c6c651c06b03c5)) (q (w 0x1bb43a6872b01e2 0x54c04b85170e0e 0x200417e82fb03fa 0x29bc3b88b6f050e) (w 0x1af441988310e1a 0x9b41868c610726 0x24621c9c8451152 0xb3c4714cb58d12)))) (q (q (q (w 0xaf465accb5196f 0x1cc2fc8c410726 0x31621c9cc1909ce 0x1bb43e245f9861a) (w 0x28e44dd451f8a3e 0x25b419e89430bf2 0x1dca620cca10f8b 0xbf465cc2870e1a)) (q (w 0x28f428f8105021a 0xc3440086a3082a 0x49c5484cbb84da 0x2a4c0808097194a) (w 0xa1c17e86bb0d7a 0x207c386876f149a 0x9b41868cbb104a 0x3284465885d1126))) (q (q (w 0x1cc1c989111882 0x313a1c9cc1909ce 0x26c0784a91824a 0x142464741238246) (w 0x200457186bc9833 0x26c2620c5090a82 0x2502652cc190bf2 0x20ac40085091826)) (q (w 0xcf465287cd0ec2 0x20ac65686bc9827 0x1f343ab8761149a 0x310442d8891118e) (w 0xe4c0398c1318c2 0xbf427586bc9123 0x20444078771149a 0x1af427588009827)))))) (q (q (q (q (q (w 0x1dbc526882b05fa 0x1f143e687570ec2 0x1cc18688911352 0x24423e2c39304da) (w 0x240c4838cab181e 0x24444878c41067a 0xe4e1c980730f8a 0xe4a3e2c5151785)) (q (w 0xe4c15e86891916 0xe4e1c982bd196a 0x22464ed860713e1 0x22443188695125d) (w 0x151c456887d108e 0xc3c188892b0a8a 0x1c4a448c6a50d42 0x3b417b8437172e))) (q (q (w 0x207c3c384f709ea 0x279c3404b97904a 0x182435149e7831a 0x2392607c30f1787) (w 0x3186499892b09c2 0x28e448e4ca58726 0x2246490889113c2 0x276c2e28ad31259)) (q (w 0x181c53b89f11262 0x1af46128341067e 0x1a8418783111122 0x22b443e88470d4a) (w 0x307e1398c1e9123 0xaf449082dd123a 0x249c25b8689018e 0x1f02612c53f0a86)))) (q (q (q (w 0x15946404cab8c12 0x20945ad8c251903 0x3202448c92b1122 0x329449588910ade) (w 0x24c2448c39300e6 0x6344968ab514ee 0xb7448e833d16ea 0x29bc4908689057a)) (q (w 0xd0419f89da984b 0x1a8c10082fa995b 0xf9c2f04cb5861e 0x1a7c0f1859d0c5e) (w 0xbf418186df13b6 0x32409181850312 0xb141528b750196 0x1bfc393874711ca))) (q (q (w 0x9cc19e8cb513e2 0x145c28c8c7f123a 0x29bc3b88701184a 0x2244419883116b6) (w 0x24ac48084e7194a 0x1cc456887d108e 0x150464040cb8726 0x3092091c92b1252)) (q (w 0x48c419883116b6 0x32c494850918c2 0x1cc1c989011256 0x32e0568b4c80e7) (w 0x48e136830b1629 0x2fca1c9c1650511 0x5bc60a43e78616 0xf9e13683e68b3b))))) (q (q (q (q (w 0x31da448c0cb0939 0x29c0614b15955a 0x6941594bf38226 0xd40b781bc834b) (w 0x6ac2e14c158062 0x514382872e984b 0x1676317859c8e5f 0x12c2630c3ef09f9)) (q (w 0x2f40038095078a 0x13dc20484fc800f 0xf1607484f6812b 0x193a63fcbf30939) (w 0x27e22f8c4590be2 0x142c1e24c81867a 0xb3c16688e2878b 0x314e1368c52994b))) (q (q (w 0x1a5465ac4470801 0x30c1ca850100ba 0x32f624e849917e6 0x127c65fc395075d) (w 0x330e5a58c229983 0x312613683091891 0x1b1c662c4df12c9 0x1b1c47580731036)) (q (w 0x27c2663c0731036 0x48e16581231862 0x2fc2664c4c5134d 0x9b45a64cc7998e) (w 0x332e26a88ea969b 0x137c4c24ccd92ce 0x333e36882cb100e 0x334640d8cc700e6)))) (q (q (q (w 0x2b62669c5030939 0x1a66ac30d104a 0x17f414585a50cee 0x1c6c3ca84c502de) (w 0xc341368cad0dde 0x1e19f8341090a 0x329a66bc4c51179 0x13402884c502de)) (q (w 0x335c65680070f16 0x1ed43868afb090a 0x1ae4313862319aa 0x1e36888fb0d7a) (w 0x27c2026c30d15b1 0x127442080ad1892 0x139256cc5030a2e 0x2b64653c57508ba))) (q (q (w 0x1c2c3db84850e5e 0xc040b281e299ab 0x41c07f828b19af 0x329c07fc04f04da) (w 0x1d243db8cd50a32 0x12141868cad0e16 0x1f2c452833f0682 0x207c414870d0ede)) (q (w 0x189c003804d104a 0x1b4433f88fb1696 0x1e43b86bd0d72 0x29bc400850318a5) (w 0x1c41988310e1a 0x1cc663830d19a2 0x21c2ba40079036 0x314427a41078116))))))) (q (q (q (q (q (q (w 0x116c27284790e26 0x1cba22dc57508ba 0x1d243ce845b01fe 0x3fe3828cad0f72) (w 0x12dc24e80a51979 0x2bc0b283e288b7 0x1d74468865289cb 0x48c3dbc24b0c0a)) (q (w 0x201a091ccad0e32 0x1edc56c47b98596 0x1adc2a28cad0e32 0x15c428c8517114a) (w 0x9414547b79082 0x18143284ad98046 0x11744764c518496 0x209c46885fd0c9e))) (q (q (w 0x23ec43b87b71002 0x31240f147b78d6e 0xa2a629c005012e 0x13c08081e302ca) (w 0x1d343958c5301e2 0x18a4310806f0e0a 0x293417e82fb0d76 0x209440f870d0ede)) (q (w 0x229443b856f1002 0x151c2a0830d04da 0x333c3db88fb0a8a 0x331c03980070da2) (w 0x1a544b840079036 0xd043b0882b0bf6 0x220c45c884d067e 0xb2c3e6875714e6)))) (q (q (q (w 0x15bc60c896a8adf 0x29bc62a456f8596 0xb2c2b786bd1062 0xeec3f08ad28adf) (w 0x15bc47543bb8c66 0xb2c2818c8e8adf 0x25a425a88eb08b6 0x14fc2a0854312d6)) (q (w 0x1e66380070ade 0x1dc45148a9119ad 0x1ae441988310e1a 0x1c6438386270e9a) (w 0x22244ca85ef0c0a 0x145428488531182 0xc3440086a30a2e 0x9b41658cb1067e))) (q (q (w 0x2eba2b7c2cb191a 0x17ee40086a30a2a 0x189c4ca47b7861a 0x1f8628b85150e32) (w 0x41e4608515020d 0x15d23f0c5190fc1 0x1cb465681450862 0x2d42448713143a)) (q (w 0x2b641a0816f0516 0x1ae4136830d0e1a 0x2b643f088ef192a 0x9b418688250e1a) (w 0x41c40f8a4d0d72 0x5163db88290f96 0x23ea218c51511dd 0x6640dd472d8c4e))))) (q (q (q (q (w 0xc04311824b03b6 0x15d4078802108c2 0x1ca43d486fd0e6e 0x32b4377870f0e5e) (w 0x23bc05a84d10e5a 0x14c0b58c490862 0xc341368145009e 0x1cfc19f833d0682)) (q (w 0x1ae43b788250e1a 0x1f2c083881f149a 0x315a010c7b71052 0x17f40b7828b0926) (w 0x2bec01088891136 0x9b418688250e1a 0x189c07f40218f6e 0xd0413689951696))) (q (q (w 0x13e35c870d067e 0x19fc0278473172d 0x1e1c3b7833f0682 0x1c3456c88290f96) (w 0x293435c826d104a 0x1344442404f903e 0x84284804f1112 0x1edc41487cb020e)) (q (w 0x2652010c30d0ade 0x14542b888530246 0x32c435b85450a2e 0x1392027c26d0596) (w 0x2b6451482871862 0x207c386875b0ede 0x13c4008825104e 0xb2c6588541061a)))) (q (q (q (w 0x1354460404f84da 0x41e565828681ff 0x222428a80b91002 0x9b416580ff009e) (w 0x1224389404f861a 0x209c3ad83e302ae 0xc04412870d15b2 0x1ca42a080b501e2)) (q (w 0xd0405d8545195a 0x200440f876f061a 0x15cc32940bb84da 0x326c05d86050496) (w 0x1c3441388d10d6e 0x9b41868801104a 0x23bc452887711f6 0x1b44010804f0862))) (q (q (w 0x13e1658b0e8043 0x2004412870d11d6 0x9b401089670a2a 0x1d346514021861a) (w 0x145c2f78707189e 0xbf417d899502ca 0x28a461888010d46 0x29bc3b88ad9009e)) (q (w 0xc3441988310e1a 0xb2c07f826d1962 0x214c4448cae8177 0x3fc1368cb11882) (w 0x2b2c40040ff8596 0x51628a804f0247 0x9b405d86bd01fe 0x17ea05dcc41061a)))))) (q (q (q (q (q (w 0xc3435e883114de 0x5ae05d88ee81ff 0x11d407881651925 0x1d343958c9f08ee) (w 0x2b64037870513b6 0x8b417e88250e1a 0x9b440f876f05f6 0x1aec0edc877114a)) (q (w 0x1454400881f149a 0x3fc2a3854502d6 0x2ee620830d0176 0xc34136814512cd) (w 0x76a0a2c8ef01ff 0x1af454986bb024e 0x207c3b78a4d05fa 0x3fc0a285151002))) (q (q (w 0x8462080bb0da2 0x206c1368073000e 0x20c2003ccc7061a 0x137c484402197d6) (w 0x1e00388e3000e 0x25b205dc30d0041 0x327450e40ff8d8e 0x1ee447a414582de)) (q (w 0x3fc4dc89bd1222 0x3fe039881b000e 0xc34010c0210d79 0xbf40568cb882d7) (w 0x9b428184eb093a 0xf8e0ab85da83b7 0x1c07f86d112d9 0x1282003c0731036)))) (q (q (q (w 0xc3464c4073815a 0x10c63e5857481ff 0x1e2c4f8816d1751 0xe5c20c83ae88eb) (w 0x16ba272c4990913 0x2dd22b7c59b030e 0x30344994573831a 0x81418786a28bb7)) (q (w 0x6d45114205849e 0x1a8a0dacac30bfa 0x1bf618785fb8c0a 0x24ac49184df11c9) (w 0xc443524729800e 0x180c350472d8a32 0x1bf439686ff0a2e 0x1ede2e2868a8e5f))) (q (q (w 0x78a22dc45b0969 0x138c47f47b982aa 0x26623f0c98913a2 0x1b343f04a7389ae) (w 0x23ac27189649523 0x135c4b34acb92ea 0x1ca45488aca961f 0x11e434889ae9523)) (q (w 0x9b42968890975f 0x2fae1ce89f49123 0x17fe1d485ff18ad 0x319414489eb0dfd) (w 0x324a4f5c26d1862 0x93a606c26d0616 0x30660e081bd0446 0x1aea624c6911319))))) (q (q (q (q (w 0x14b424e4c4f8c42 0x31563fc864e98a7 0x1a044078a4d1985 0x16544f54c8f92e6) (w 0x135c4ca49eb8b26 0x5bc14480ad18a6 0x204455682cd04da 0x273c4c282cd0d02)) (q (w 0x1c42c64c93939a 0x128a038c08d0122 0xac01788550a5a 0xbe0388b488057) (w 0x1c64c184e311f1 0x1a044078a4d1696 0x2d04374868f059a 0x4542c6408d82de))) (q (q (w 0x128e0b78c728123 0x1aea374c3a713e9 0x2d2619f8b418c52 0x195604580890ca9) (w 0x1eaa64ac2cd1121 0x17fc144848f13d6 0x2aa4442897902de 0x27ae1368aad1476)) (q (w 0x20445568c951745 0x27ac26b82cd0d02 0x128c4088aad192a 0xb34340881714fa) (w 0x31641778a1a93d7 0xb3434088110e02 0x29344f586210d76 0x27ae1668681101e)))) (q (q (q (w 0x30c20e801b075d 0x117c2c18c530932 0x1f543884ba38a5a 0x2d42ff8a1d192b) (w 0x30c4632828913e2 0x1aea2ffc16f04da 0x284c5268a1b05de 0x16445128b550f9e)) (q (w 0x5bc34789c90c42 0x261c6448ba3132e 0x1ca4046853f13d6 0x1ca464987e104da) (w 0x1c4a046cacb1522 0x2b445a547e18b22 0x2454548c9f513d7 0x15742ad8c629597))) (q (q (w 0x322626589089747 0x324e48484e311c5 0x219a046c08d1232 0xe942d34c9b9472) (w 0x2bec0b78591111e 0x10416e88671066 0x271c47d86890596 0x219446b89850d1e)) (q (w 0x26fa447c6d3139e 0x327635c8b4b0c46 0x22ca64dc6d31935 0x314c4c948b382de) (w 0xafc14480ad0172 0x28e44a388f902de 0x9b44598c9f8da6 0x20cc57d870d0d1e)))))))) (q (q (q (q (q (q (q (w 0xeba64dc68f1936 0x127424f8b270a56 0x2e40668999134e 0xa9405680c711fe) (w 0x20cc3868b5b0512 0x253419e82bf0aca 0x5bc369826d1472 0x234394888f1936)) (q (w 0x308e4598c22911f 0x25cc661883315f6 0x2652447c88f12ee 0xa2405680b918a6) (w 0x31dc4d14c9b84da 0x1d5c5568b4f175e 0xcf413688fb1936 0x16443698a391292))) (q (q (w 0x28e44a482bf02de 0x2ebe369868f138e 0x26b264dc6911281 0x2d3a651c68f0d22) (w 0x276c25780cf143a 0x27843108ca2819f 0x16446514ca78a92 0x2d6c15284af0e26)) (q (w 0x326c19e8ca71066 0x1f3a653c26d0a92 0x16442f688b30fca 0x326c34789470c42) (w 0x154e38a85528fcb 0x268238ac68f193d 0xa94063868f096e 0x188438a875713ca)))) (q (q (q (w 0xcf4653853f13c2 0x9b43698a390fca 0x1c3445987149937 0x9b464d883315f6) (w 0x9b451c87e5057e 0x2bec45947158da6 0x1c5638a8bae8fcb 0x23fa5d7c5210939)) (q (w 0x2b45d789990172 0x326e0b7826d0512 0x29341528b49019d 0xafc64d875713ca) (w 0x9b451c894d067a 0x1b4c43688df1142 0x15244d9854f0aa2 0x326e25f8988819f))) (q (q (w 0x127424f852b197d 0x2e44cc84b5193f 0x2c541444ca7815a 0x23fc15e833d194e) (w 0x9b451c8689129a 0x33c4d386d30a7e 0x33e38a89cf02de 0x24e238ac54912d5)) (q (w 0x2d2460888330ed6 0x32b405c80b501a2 0x17fc144872113b6 0x28ec45c888302de) (w 0x22444b3847304da 0x1b144b5854b0a9a 0x1f5461140d18e2a 0x1a4457380d10eba))))) (q (q (q (q (w 0x33c4bb89730d8a 0x33e0468729111e 0x1b1451c8c671205 0x17fe57382a481a3) (w 0x2d2c4198b5b01a2 0x28e4481868f122a 0x2fac24c40d18d8a 0x11cc3f047158a5a)) (q (w 0x2a7c48787151216 0x1a2415e82a5018e 0x240c19e80d1121a 0x2d6c57d826d1472) (w 0x1a3c48a8b4b1066 0x34648b89070d8a 0x31c63384b71219 0x1b1451c89030a7e))) (q (q (w 0x1aec4198b5b0bfe 0x24544818621067a 0x1b14136868f1472 0x246c48b80d1120e) (w 0x236394808d019e 0x2f2067c0ff1399 0x13d2068c0ed01d2 0x1c622ffc81f0f0e)) (q (w 0x201a38ac5110a26 0x33e04680cf1916 0x29bc24e85031001 0x276c41c8b488e43) (w 0x144c17e89f10ef2 0x200437e84eb0a22 0x15342a5830d04da 0x1dae3698a3889d7)))) (q (q (q (w 0x1f8619e894912e6 0x321c41cc2cb11f5 0x223e3f086bd1066 0xeac32b83dd0375) (w 0x6642ef80530496 0x1e2c50e87370162 0x2b6439f89db0e1e 0x315c386826d0516)) (q (w 0x5bc2d285930b2a 0x1044630405395f6 0x1c6c3ce8b9701a2 0x209c46889db00a6) (w 0x2b6440f87870ede 0x315c386826d0516 0x5bc2d285930cee 0x195a029c82515f6))) (q (q (w 0x21dc029808b0112 0xcf41a0830d0bfa 0x234440382cb067e 0x189c3118b4b104e) (w 0x14e40f8a4d0d72 0x5bc2fe81450b49 0x2bec19f834113b6 0xc34412870d15b2)) (q (w 0x293435c862704da 0x21dc0268053103e 0x14e44788070596 0x22c04485fd0cad) (w 0x209c4688053028b 0x223c010888f009a 0x76c65d4021861a 0x235c432830d1002)))))) (q (q (q (q (q (w 0x20e42b68c8d132a 0x49c11689da80a7 0xbec17e86bb1526 0x1f343ab876f149a) (w 0x146c28e8a3d13e2 0xc3413688010d46 0x1b9c3a68c6883b7 0x49c116870f00de)) (q (w 0x1aec5498165016a 0xa1c61882fb05fa 0x1c343b78a4d1452 0x9b40ed8825103e) (w 0x226c0298839061a 0x843f088d710ca 0x259c3b5893c80a7 0x177e3b5894083b7))) (q (q (w 0x201c02947e192d6 0x27c40588a1c9073 0x193c558840d195a 0x169462b8ad90516) (w 0x2bec38688d1149a 0x2094413881f0496 0x5bc2fe86a31756 0x21dc35b830d04da)) (q (w 0x20e416588a50596 0x147a058c0530042 0x13ac17e8603020a 0x1dc440086a30dfa) (w 0x13ae186826d14de 0x164c093809713b9 0xa2c17d82fd02ae 0x2bec386876f0b4a)))) (q (q (q (w 0x17f43518825103e 0x20c45a48a9302de 0xc34136856d09d6 0x55e42088a510ee) (w 0x1c342d484930515 0x17f4351882515f6 0x55c186826d02de 0x14c05888070596)) (q (w 0x23439480cf0042 0x32dc5bb804c8043 0x241c3b58919122e 0x1a02029c33d1206) (w 0x1af42758811196e 0x2114454856d0176 0x7f40f140b190f6 0x1b4c48340cf82a6))) (q (q (w 0x33c51482bd0d12 0xbf4093806f0e9a 0x207c386876f05f6 0x2a4c310804d104a) (w 0x13ac4188b490d76 0x15b4058891902d6 0x2114454830d04da 0x287438940b190f6)) (q (w 0x303405a80f108e6 0x1cac3a680cf0516 0x49c382806f13b6 0x1c343b782fb05fa) (w 0x18840268825103e 0x1af45a486bb1526 0xc3413680b10176 0x14c43d88451152))))) (q (q (q (q (w 0x1ca40468021122e 0x14b429089b280a7 0x2c6504849a811b 0x93c0dc40bb8cee) (w 0x1cd43a881578332 0x2ec3d58a1d0b2a 0x2044554864d011a 0x2662046c81714fa)) (q (w 0xb345a640bb9892 0x124e4088aad02d7 0x2bc1418c450119 0x9b405d8493015a) (w 0xb3419f833d0682 0x204455483090616 0xa0c0588ba4811b 0x19dc281816b015a))) (q (q (w 0x18bc21b84fd09f2 0x20cc35c87bf05e2 0x179420a84f88177 0x564619863707ca) (w 0x120423f86e302ca 0x1bbc3fa80950cee 0x23405d8cad0e32 0x20444078aa9155a)) (q (w 0xcfc1a0864d04da 0xbbc17883090616 0x20cc35c87e90f7e 0x23fa046c2cd0d02) (w 0x2ee35c862f1946 0x1ae43268c450c6d 0x1bbc3fa88111552 0x2aa441986b90b3a)))) (q (q (q (w 0xcfc1a0830b1022 0x23441980bb0612 0xa2405680b08177 0x13e433b850302de) (w 0x2c6166843709fa 0x11fc05e83930dc5 0x1c6438d80950902 0x2ab405d80b1195a)) (q (w 0xb3413688111552 0x1efc17883090616 0x23447788330d72 0x1632046c2cd0d02) (w 0x25608a837f0cca 0x14b435a8aa7093a 0x228444488830d92 0x28ea058c83b10e6))) (q (q (w 0x23205dc2cd0eb2 0xc1c05880bb152a 0x236166833b04da 0x3162058c25f0ce1) (w 0xb340298729011a 0x5bc61d8aea811b 0x3164166826d05e2 0x237c4608691118e)) (q (w 0x2622046c2cd011a 0x314c05dc8ff09c6 0x20445568289015a 0xb34136816f0d02) (w 0x152c62e871882d7 0x1a44347898d1326 0x214c44488c10d6e 0xbbc34088110e02))))))) (q (q (q (q (q (w 0x2664166830b0612 0xb34046816b18b2 0x254553408d8e52 0x30a04ac6c90d6a) (w 0xdcc15a816b814a 0x296c19684690b1a 0x1b24296849d012a 0x27444cb894b12ea)) (q (w 0x1ca4046886b11ba 0x23619e833b00a6 0x1d442ca858f02ad 0x123c37287ab0e6a) (w 0x28ec1448c15016a 0x203c5548aad14fa 0x5bc3408811102e 0x193418482cd04da))) (q (q (w 0xb3462c833f067a 0x55e234858c812b 0x2724239816f14f5 0xb2c348868f1362) (w 0x2544e888fd0172 0x236029826d011a 0x259a039c39d00e5 0x148c02b885514b6)) (q (w 0x1ae202bc52d0a62 0x19842c640958a96 0x2a9c34281150507 0x76c629852d0d6a) (w 0xe4e367802f0056 0xf9462d82f909f5 0x30c463289f10a1a 0x1efc3f48cad15ce)))) (q (q (q (w 0x2d3c389854b0eae 0x11cc2cb862b1466 0x1a4434787e1128e 0x21fc42488b1128a) (w 0x2ad419e826d1472 0xe9c52a44938d9e 0xb2c05c896502de 0x124c43c896f1822)) (q (w 0x124e367826d156a 0x1a221c9c33d0726 0x296c234858d06e6 0x1262275c6cf005e) (w 0x1f54521850d873a 0xb2c0b78b6f0eba 0x13ac43c896f1822 0xcf40158ab503b6))) (q (q (w 0xe4c02b83070d9e 0xcf461f402b8926 0x1ca4046802b0d9e 0x13344d2402b80a6) (w 0x11343ed405789c6 0x119c50c408d8972 0x4143dc830083b7 0x1d3c3a8874713e2)) (q (w 0x18240de81c1040a 0x261c020816f1636 0x10542fc886911b6 0x1dbc41588010d46) (w 0x1d743ab876114fa 0x1f34165830d04da 0xac19f864d0596 0x316447e420580a6))))) (q (q (q (q (w 0xac18682051952 0x81631c85bc8057 0x2b4a1c9c6951361 0x5c01d44938a96) (w 0x165c4f644eb802a 0x17e657f8a208b3b 0x1b960578271050d 0x1c6e152822f054d)) (q (w 0x10e43acc12d13b5 0x1f8609b80d88f73 0x8945618b7f0ca1 0x20ae31185fd045e) (w 0xe7446085030931 0x29bc2d185390d42 0x19543fd87f915f6 0x1ee229cc58f0bfa))) (q (q (w 0xe94087882b13e2 0x1a8435186bb040e 0x293451185a3159a 0x1fe43fb8afb14de) (w 0x188c2c785fd0ff6 0xf643274839806e 0x14e431185fd1072 0xf4c2d143d98c46)) (q (w 0x20cc41a8afb11a2 0x163c2fe83d90d72 0x43c5eb43d38c46 0x194410384110446) (w 0x6d435086a30caa 0x288c2d18acd1586 0x2bec5ab8a6f11a2 0x17f44198831106a)))) (q (q (w 0x10a0dac6230b1e 0xe1c20683c30a86 0x15c402142238872 0x1f5441386a1081e) (w 0x1e943ca82230b46 0x1954327870b0dde 0x20ac096858f0bfa 0x10e41e980370d76)) (q (w 0x88e31181b50d72 0xeaa1ecc2d90565 0x1036208878b0922 0x10343c884ab0785) (w 0x29bc2d186a1070e 0x88c3fd87f915f6 0x163c2fe83d30872 0x88e31181b50d72))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1008905283852263477),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(16,8855247895676448055337),(20,1179785),(21,74960042400612920244740137),(22,12080996517),(23,17181712529),(28,131954281685163),(29,873787398286360708),(30,873790147803627652),(31,896322989347455108),(33,12396644407632502292552),(34,105563922088092),(38,1711436585461309493),(39,93090424327064095132295193),(41,1080962877890191413),(42,15089778950057228369924),(43,136353803739161),(44,25637150830),(55,14942214005766452543494),(56,15704465514),(57,120960573808661),(58,14899929159),(59,873787398823231620),(60,873794545850138756),(61,932351786366419076),(65,106663500726296),(70,1035950524271730838),(71,106663500726344),(72,9445746396615687774357),(74,210014103625807),(81,126033542186047456325828627),(88,77380144857966262831554733),(93,16912449657),(94,10182981046451145187346),(97,98966516703378),(98,116558702747794),(101,11363865416539444756521),(103,1342130966160039973),(104,83419239239165634297397269),(108,100066162565266),(109,117658348609682),(111,756651470199521301),(127,563016477834649641),(131,14056689230934203318292),(145,1391681010508718133),(162,202318529044497),(165,1080969475564863656),(166,123156108132508),(171,9445818456959310471328),(172,124825206662251983023669283),(181,98966516719765),(185,10773132750418941878306),(190,94569275629730),(191,98967322140834),(192,98967590576290),(202,10846928735012546469922),(203,10847144907794660253730),(204,10847144912193109418018),(210,855785096552505507),(214,819750800968704162),(215,1035923583082487970),(216,1035927981531652258),(218,210564866252903),(237,9445818456959310553295),(258,1085496718383702182),(273,68727060881479),(275,10920972421984172711972),(280,136355146301539),(294,1369121227842879528),(295,1369155862660497452),(296,1369155862660481064),(305,864788446912544936),(306,1080961229026328744),(307,1080969475564880044),(308,131955422773452),(321,77380144853461015077814432),(336,1677910021),(409,923343489412317364),(412,9298082356639026282652),(419,193137688850243785514731831302),(427,105565935583414),(428,14429970591),(440,954869236425367636),(457,136355213410394),(469,11953868503918762827842),(471,13691822274),(472,14228693186),(473,14228742341),(474,14228750533),(477,463924643997802569),(481,12027664488512367419458),(482,104575662488404121520398365),(487,117661570228418),(488,126457663250626),(492,1121500773102297254),(497,10994750414719189090347),(499,11363613216609780801565),(504,932357836096700611),(514,15034122336),(528,9445818464106941358256),(536,15827743316089871400992),(542,14899929111),(548,122609439637699),(557,8191345281056015818932),(559,1139534415682609309),(560,12396716465226540220488),(565,123159329751244),(566,131956429430988),(567,121510263562434),(570,65305546098173330983153874567499481092),(573,229255355711538),(577,14757800630218742456355),(580,1663173),(583,1603328202158407701),(585,210013633863759),(593,1333096279584350225),(611,15034138745),(626,14765695179),(629,62266099888742817472839812),(646,14765695045),(655,1947341606001797778061369811271684),(670,1657393389933281360),(681,1947346557762028715567063146561542),(689,119989245278008415965200388),(690,210013029621815),(695,1612349146650714147),(697,93695551328668561455898665),(718,1612350796187099174),(749,1693489811413172265),(751,9187491978483235242038),(760,13577312605488443662409),(764,527424119073666837143614521476),(765,1711436585461317677),(767,14056842373115293614154),(778,138554573168874),(779,4612194985665668710460),(780,131957302050973),(804,131957099831405),(810,202317723713553),(830,237501088940082),(835,1153058409979633848),(854,15533158427385601515618),(879,14351864145614343290884),(880,3547447),(881,14499438098204019703812),(882,11363464596172608577555),(883,14647012050793696116740),(884,1603343596932210761),(885,14942159955973048942596),(886,14794631044877875544068),(887,15089787958356128956422),(888,4612194985665668808784),(889,242661032745497172557686931464),(890,19932323896),(891,3514709),(892,3547433),(893,563012082741248070),(894,1711436585461309485),(895,14315015698961427202052),(896,3416427),(897,14610163604140780027908),(898,14794640053176776130566),(899,14942204997467551956996),(900,123313754401981196552126482),(901,14351918195407746891782),(902,3449141),(903,14610172612439680614406),(904,233103042428978),(905,231453774987314),(906,20771073923561113647448597567545327620),(907,235302065684530),(908,1582216135013560243774555336785924),(909,11437233557518980341782),(910,3252501),(912,15385543905566645510197),(913,28317832031714857941190544562782150670487830790150),(914,3514649),(915,3186971),(916,123157383282747),(918,1711436584387567645),(919,960756323050513461608871755780),(920,3514715),(921,3252517),(923,3252519),(927,3449129),(928,1121502422638174372),(930,544992184458739750),(931,3186987),(932,3219755),(940,118478235554923072574324742),(941,3481963),(944,3547445),(945,128656686538949),(947,15033704603),(949,136904298733751),(951,3383611),(952,3416379),(956,3547451),(961,188421),(962,1053948976305422442),(963,3383643),(964,2711877),(966,3252549),(967,1076469725167599760),(969,3252551),(971,3449161),(972,3481929),(973,3187019),(974,3219787),(975,3318091),(977,3416411),(981,229254751731762),(982,1135013769598091388),(983,3449173),(984,4464364296557258113044),(985,3383639),(986,3449175),(987,136905372786872),(988,118478235523397875182731270),(989,954869784503271508),(990,963876983758012502),(992,1603340847884378153),(994,981901275388715101),(995,828761848514101396),(996,72844901930781155104465056),(997,3514721),(998,11363757331797856657449),(1000,9445746393866909114528),(1001,9445818463007429746864),(1002,3481957),(1005,126457663250629),(1007,1071983719337287846),(1008,100065961238674),(1010,1896077572711030825),(1011,1044962120365007014),(1013,93694961032856003525623833),(1016,8781690617263169880196),(1017,2271904730338006148787891343589382),(1022,130307161989326),(1023,923340188796805266),(1024,1711436584052023349),(1025,169882935984188),(1026,37782916629925499966496809),(1027,4612194957624632320041),(1028,16644833494),(1029,968378385838825619),(1030,14295793821),(1033,9298167939327208292548),(1034,762626076965977563893521104937),(1037,2031840),(1038,122609909031058),(1040,13208377722364716834889),(1041,195720318378052),(1046,4169459615997507592265),(1047,1603350194002083908),(1055,563016481458847800),(1057,13135135749246232125508),(1068,109411956125732189210689610),(1073,14094393464879741386806),(1075,14094393464879741386811),(1079,1720480622986379323),(1082,37782326334113491792052260),(1084,105565330595899),(1091,1720480623255535710),(1093,196819762864166),(1100,13171227499348166475796),(1102,968380583385383044),(1105,1071983718196175011),(1109,995364245246713912),(1111,1711436585461702748),(1113,1603343596931948585),(1115,1612349146651091017),(1121,72846488539936973334790320),(1124,20871847992),(1127,4665206772184756009858194104090628),(1128,3481969),(1130,136905372475573),(1132,9187523489386238214312),(1136,508965588275281993),(1257,136354475983060),(1258,117659958976566),(1259,3121509),(1260,127008492937411),(1261,14462598659850004201478),(1262,1582191371073917402547305542893572),(1263,495455339551440964),(1264,210014103363639),(1265,2761035),(1266,3383607),(1267,36573806351875683616440361),(1268,1541626551262151142884897198227460),(1269,196270409736286),(1271,881506398395621404264207106084),(1272,14499483139698522718212),(1273,1582216129875072045039775274549252),(1274,195720653922372),(1275,93695551328666912121307177),(1276,93694961032856553415655449),(1277,3984978655114875707442),(1278,207265190395972),(1279,3481959),(1280,2941239),(1281,272379151208766884959312298025),(1282,13909115278344526905380),(1283,3088741),(1285,101167352037439),(1286,13245014469045129609224),(1287,1630363545428901930),(1288,131403384914083),(1289,3383659),(1290,3121515),(1291,1630371791967707210),(1293,1630365194897940522),(1294,1769969080590188548),(1295,102266795630643),(1297,195720318345252),(1298,1603335349118509092),(1299,3383655),(1300,11363757331797856657444),(1301,136905372795105),(1302,1121496924677259414),(1303,116554340130821),(1304,1121528813937238197),(1306,11363446581224343371796),(1307,14429634631),(1308,140754200043703),(1309,1387139475112869893),(1311,1153058409375342775),(1312,3088681),(1313,195719982514212),(1314,13208364209366475857993),(1315,1711436584387829820),(1316,3088753),(1317,3088743),(1318,3383679),(1319,3137913),(1320,544997684231520312),(1321,2924853),(1322,31132348864501445294325780),(1323,136904768397481),(1324,139104932602040),(1325,9334971341736573534340),(1326,127558852329583),(1327,77380144655277889508679840),(1328,986406529182982294),(1329,869299193969549462),(1330,33249260510082084213694514),(1331,2548021),(1332,11474127037969012654088),(1333,123709487833238),(1334,136904768757953),(1335,3416445),(1336,1053937981860438181),(1337,1135023662652399689),(1338,1153058409308233897),(1339,208915598811228),(1340,120960574922947),(1342,3481897),(1343,1121500773102297238),(1344,1697917539571220518),(1345,1914086473058533414),(1346,1724940787072729136),(1347,77380144655278989020307616),(1348,77380587377136758183862432),(1349,27716730942),(1350,210014304976975),(1351,230905831366748),(1352,62129588387908),(1353,25636233278),(1354,28253823032),(1355,123160268906652),(1356,136905372786881),(1357,25703686200),(1358,89464975092337560468619289),(1359,123709756727446),(1360,3449209),(1361,23892639749),(1362,1053942376752324662),(1363,9335137999109827461252),(1364,3416421),(1365,66527836225592),(1366,3416373),(1367,140754200043701),(1368,25636249679),(1369,140754199961781),(1370,140754200436967),(1371,927846537807249552),(1372,23958765662),(1373,13171227492750291402760),(1374,1720428389808431159),(1375,869297544769233046),(1376,1612350795918622758),(1377,196820165517350),(1378,196819494158374),(1379,196819964190790),(1380,196820165517382),(1381,8633832893362184159272),(1382,23891599365),(1383,25637543998),(1384,3137893),(1385,210013633888335),(1386,94905288805022433649508378),(1387,869297544769216676),(1389,13208364209366475923529),(1390,13208364211565834723401),(1391,1603418372716699653),(1392,2941285),(1393,3137917),(1394,210564866211932),(1396,227056533880894),(1397,27918278712),(1398,1085495069049020623),(1399,130857387474983),(1400,77380144655278989490192553),(1401,25637544030),(1402,1139516820946329748),(1403,9445602263833278406807),(1404,1139547060199948383),(1405,3449189),(1406,100066833408057),(1407,959372835851509917),(1408,869299193969451174),(1409,1085495069048692899),(1410,6247616041561993376201385982590996),(1411,169881795051556),(1412,196271215050844),(1413,563009333626634308),(1414,4612172461069388390473),(1415,116561118437449),(1416,208915598762076),(1417,13134590746069543067721),(1419,7343049350197241128486661276581930),(1420,4058562950183015301158),(1421,208915598762044),(1422,13208332681418425950249),(1423,1711436585126076501),(1424,1711436585058926652),(1425,14429184023),(1426,1603340847549096009),(1427,968391030960472212),(1428,13577312604388260913200),(1429,13577312605488510935113),(1430,1121499673590669476),(1431,11437260581316170539030),(1432,196271215042620),(1433,210014103674967),(1434,1720437187243941975),(1435,1612347497383739462),(1436,486442641329111076),(1437,210563725279268),(1438,195720318378020),(1439,207265190395940),(1440,210014304714799),(1441,1044962120432017571),(1442,1071983718196240547),(1443,1153058409979224233),(1444,210014304690223),(1445,210014305083486),(1447,227055728476210),(1448,1612349146650828835),(1449,1071984270166532259),(1450,242661940067096226279310377001),(1451,3449191),(1452,3137895),(1453,3449143),(1454,3137847),(1455,14130485214428430483494),(1456,13208364209366475661353),(1457,93090424309049696622772249),(1458,210564866080828),(1459,195728975347780),(1460,24092983390),(1461,1720437186975506519),(1462,9731579977),(1463,11363464597822077575204),(1464,1603340847884443689),(1465,126038375449184045097173028),(1466,11437260581316170539046),(1467,25569468472),(1468,563016481123303480),(1469,123159933796447),(1470,32644797429120939409686569),(1472,563016480049299512),(1473,25569378398),(1474,563010433809367132),(1475,1724940787072729168),(1476,15705358435),(1477,1745029),(1478,1693459025088544889),(1479,7822248249101095420036),(1480,1004408282839204014),(1481,9335065932720770252932),(1482,9335047913924214259844),(1484,24092983358),(1485,4169459615996366512183),(1486,210012559826975),(1487,1040435979809480854),(1488,1414163272303042586),(1489,557140423225748309131459166340),(1491,1040435979876753577),(1492,881511234947454604767563907076),(1494,196819964190758),(1495,123709756711060),(1496,1058459725174702275),(1497,122060220784835),(1498,123709488226502),(1499,117661972242516),(1500,208919893876844),(1501,1582171564033141253508066162376710),(1502,14430027871),(1503,210021150212167),(1504,563012083009699932),(1505,208915598377005),(1506,126458065084500),(1507,3615985221895981555762),(1508,210013902397534),(1509,123159329734855),(1510,210564866211900),(1511,1711436585126076507),(1512,1135030265762709628),(1513,1053958868621434964),(1514,1703910595355922394420617379184644),(1516,14020088508102268952667),(1517,1720571884666208359),(1518,140754200043689),(1519,1153058409308160169),(1520,954863184681533497),(1521,1153058409979248809),(1522,1878054926186668085),(1523,1711436585461702716),(1524,13577312605488510738501),(1526,14228070484),(1527,104575551794423932041486355),(1528,16912449633),(1529,12080865429),(1530,93091900048575593386844185),(1531,210013230972959),(1532,210013230915615),(1533,11437481256048577101871),(1534,1703910586891928834940339568640004),(1535,1711436584051974173),(1536,1711436584387518493),(1537,123157382619188),(1538,8892398125842777112708),(1539,77380144799411771899748512),(1540,810714457205801001),(1541,123875410563966681466545386598760192196612),(1542,11363577187812560371741),(1543,208915598368813),(1544,140754199961624),(1545,113944690002938164670849074),(1546,1333096279584350215),(1547,1720437187243630647),(1548,752757008528485587979675664392),(1549,210013029621791),(1550,131406002446530),(1551,1396148323836420118),(1552,2515296122368746694291070814126084),(1554,1071983718196240559),(1555,12212086874558538317828),(1556,1080992560543703121),(1557,136901613387830),(1558,15121652085187000624538223610226065412),(1559,1612347497383387177),(1561,17115392637100354808231985657279463428),(1562,1878054926790713394),(1563,1878059874593038386),(1564,126038375449184045097173033),(1566,633893007081312119729127932060),(1568,4612122917623183138869),(1569,3969683747824756420785956145820899327330009092),(1571,11363739317399145783337),(1573,1085496718383702214),(1574,14351949740946371952644),(1575,210014305083454),(1576,13577366650333440614441),(1577,139103322153108),(1578,1873559574775955536),(1579,1603340845535633449),(1583,1117019159479050347),(1585,62266099929281262238433412),(1587,756652569845366807),(1589,128657222557782),(1590,131957100380271),(1591,1603340846676647972),(1592,1153058406689849368),(1593,1333096278779002897),(1594,4685768992811240399326955795775620),(1595,15348659377334850609202),(1596,837765199746654375),(1597,1080992568462663776),(1598,1053965465556934752),(1599,120960574718107),(1600,93694961019345754533543961),(1601,1080992565509873716),(1602,128654940856372),(1604,92367097618472),(1607,9335133470768839245880),(1608,197368914526258),(1609,11275280424),(1610,196269402898482),(1611,90069069184355891866329122),(1612,544968544220520489),(1613,138546787311701),(1614,1720503715951943774),(1615,123709353943188),(1616,1008859096914763817),(1618,92367097372725),(1621,1603350193733214249),(1622,14462598669197799194630),(1625,954809304316551209),(1626,1053954476615459010),(1627,756671261677363240),(1631,13691838661),(1632,117111680196756),(1634,12885696537),(1636,1135024762163830857),(1637,12885696597),(1638,14228652129),(1641,14295400541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473737,get4 s2473737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c43d483db0085 0x43c10380551562 0x288c35186550c9e 0x10445548a6f0ff6) (w 0x1bec3ee8b57004e 0x1ae411185ad13be 0x17f42c78623036a 0x165413787aa836b)) (q (w 0xe1e1898bc28447 0x1aec1e9c1831415 0x103664a85a287b7 0x112248c4070755) (w 0x19e41424135826a 0x2bec38684ab8b4a 0x10c23a87a68a73 0x164464a88b288eb))) (q (q (w 0x1e2e55487f88df7 0x8a6114815503c1 0x1e463278a490d01 0x6343e78a271581) (w 0x1d923cac58f16e2 0x2bec2d147a98f56 0xcbc19880609057 0xefc1e089dc865f)) (q (w 0x17402d861a8663 0x20e60b88b3c877f 0x2aba41dcb4f103d 0x209435148418da6) (w 0x200e401828690ab 0x21ae2c985950dbd 0x1eea428c4d910a1 0x2cfc34047bb9716)))) (q (q (q (w 0x1aea447c16f10e7 0x912448c34317f6 0x1ae24f6c1a104aa 0x2fda504c6270a8a) (w 0x2a043404a0b8682 0x203a50cc18d058e 0x1dfc18b4a21969e 0x1b841534a338dda)) (q (w 0x29261c483ec947b 0x29ee14c83610535 0x20a540c51b0d41 0x3c006801110a2) (w 0x2b063658af090a3 0x1dfe18c86ed0efd 0x3ba2fdc3130bf5 0x10443504ad9812e))) (q (q (w 0x2bc63038c5715cf 0xd14152812b0d79 0x2c5621b84fc8257 0x170a59ec62f0e15) (w 0x188450d4b3f835a 0x4442887ba969b 0xa22006c00f001a 0x2a4c2a9400f960e)) (q (w 0x172434540118d7a 0x14fc22a85828f77 0x214639b819688ab 0x2ad2583c4390b59) (w 0x143c3524b7f8d9e 0x9dc23b87aa9717 0x2e5e0a3858488ef 0x6ba5d2c5030d41))))) (q (q (q (q (w 0x8dc1334bab847e 0x68c5d381cd1787 0x2fae2a486bc97af 0x2fde1cf85930b4d) (w 0xa325fdc62b0d75 0xaea146c315016e 0x153435e4c2381ae 0x30ee09b80da9863)) (q (w 0x28aa091c1231451 0xb7c5f14a2b8b96 0x311606b82b4987f 0xa2215cc2db0571) (w 0x2e9a624c16904de 0x27a262cc2db0692 0x316e0b689e982ce 0x27a651187c113d1))) (q (q (w 0x5f262ec45d1735 0x318614b829b05ca 0x1a023acc42f0eb1 0x2816161826b140a) (w 0x532632c17d0529 0x1a4c1af41198232 0x321e08a837e98d3 0x7c2645c11506f1)) (q (w 0x18742e14c8d841e 0x328e10a8266992b 0xeba653c5490d71 0x14545ea4ca9884a) (w 0x1a84600838b0a2e 0x1825eaca6f0f56 0x3452d4061801a 0x2a9e0068aa694b7)))) (q (q (q (w 0x30125c7c00d171d 0x345c94c05801a 0x2e560068b949727 0xfa3f8c00d0fe1) (w 0x3444e403f801a 0xf6006803c913b 0xea03dc00d00f5 0x3403b403b801a)) (q (w 0x1e6006807880ef 0x31d2631c00d18c5 0x342754c75801a 0x2e8e0068ba289d7) (w 0x17e2197c00d065d 0x15cc4aa400d801a 0x33447b4573933e 0x15cc15182a5031a))) (q (q (w 0x17e608d80c2854b 0x5400b80130105 0x281c4fa4083914e 0x942d44caf8d02) (w 0x98433a4cb1804e 0x97c1bd4cb98d96 0x181c5924cbb8da2 0x32f60d085bc964b)) (q (w 0x13d409281051775 0x44407b4bbb89fa 0x4462808699025e 0x191a2b1c47f0ac5) (w 0x330e121835f00fe 0x1bfa663c5a10f55 0x1a8435286030622 0x33462e48a56999f)))))) (q (q (q (q (q (w 0x1825a0c2251681 0x31266ac3210646 0x4742378cd78036 0xadc5d582b499b3) (w 0x24dc617895c99b7 0x337e2f685e099bb 0xa5a670c2610cd9 0x29c414a4ce385aa)) (q (w 0xc141bc8697046a 0x16c6718113022a 0xa2211ac34905aa 0x27e2538c5a70cf2) (w 0x338e3d589f98eca 0x2df2672c2731921 0x14545864ce7857e 0x193c3c585a2961b))) (q (q (w 0x2da2674c45d074e 0x143c3504ceb8a86 0x17cc584884299db 0x33be2fe8b0a9613) (w 0x1a82678c7a708c1 0x17cc2d24cf38c0e 0xaec0e482b499eb 0xa640528b8e8393)) (q (w 0x2bce5268af299ef 0x33e6217843b0c9d 0x194267dc2db174d 0x181630286a30406) (w 0x18a467ec3430d75 0x340628e86a499ff 0x340e289851113e1 0x1b4c46e84e3114d)))) (q (q (q (w 0xa1a017c02f1176 0xbc45f48a784d6 0x22ee2e58a56805f 0x5f246ec39907a1) (w 0x58c14a4d0582b6 0x2c6c2d28d07860e 0x1eda684c5f30b22 0x36c66d47b785b2)) (q (w 0x1afe5ac86be9a17 0x30a686c01b0185 0x9ac3f54d0f955e 0x29a653482a68fd7) (w 0x22fc0178b6d1199 0x22fe55485a2805f 0x18d435d822f1759 0x16540a885a4919b))) (q (q (w 0x1d5c4f28b7482a3 0x344613582a696db 0x168a689c2e50d11 0x1e5268ac58f0a1a) (w 0x2ab425547958bfa 0x66c15944ab9552 0x34660ae817c9a2f 0x5bc62b8a5316dd)) (q (w 0x163c5864d1b857e 0x28f651e87e2961b 0x12da52ec18314b9 0x1a8a68ec49d014a) (w 0x15145694d1f861a 0x2e416082869a43 0x349618688029a47 0x2e3c67b801919b5))))) (q (q (q (q (w 0x33de00c80c299b7 0x318a693c33d16e9 0xbc55b4c63802a 0x5c00a87f0956f) (w 0x30ea694c02f0026 0x2a43f04c3b8152 0x5760ae8c8c8fc3 0x31e246ec44711b9)) (q (w 0x8041f14c798472 0xe261c484908403 0x1d621f1c0370f71 0x165c59b44918116) (w 0x1ee62c88cde8eb3 0x223a467c85f119d 0xd4619488f859a 0x14e13e8052966f))) (q (q (w 0x316a198c0370661 0x6cc0154c33804a 0x11d604584748057 0x210a41cc5f71071) (w 0x9f400348438baa 0x860d98020800f 0x318a015c27d0055 0x35c25b4c5b805e)) (q (w 0x32361208c5a98c7 0x1eb266fc13b0f1d 0xbc00a80170026 0x34ae0cf82b28f5b) (w 0x1f144c7850f1351 0x34b62c785a28f8b 0x34be017801309d5 0x257a698c0a901ed)))) (q (q (q (w 0x20544814d338bfa 0x34d60b78904902b 0x24144ad8795126d 0x20ec350479592be) (w 0x247c139891c9077 0x34e61de89de9a6f 0x20ba69dc3bd0eb1 0xb74159482f8b22)) (q (w 0x10dc3f94d3d8356 0x1af435c84f50466 0x277a69fca4d0f0e 0x350e1de8d418c56) (w 0x154435e81290961 0x351e2268ab69a8b 0x1b026a4cb831621 0x16f26a5c7ab1062))) (q (q (w 0x13644724d4d8356 0x35461d389de9a9f 0x2c2a6a9c3b70eb1 0x3ba6aac5910a2a) (w 0x67c580409f813e 0x524602867081df 0x24c26abc02f0afa 0x1ca448f4d59836a)) (q (w 0xcf413982aa9ab7 0x357e41889e09abb 0x248a6b0c0d300ed 0x49c56c4d6389ae) (w 0x1bfa56cc4fb09ea 0x16445104d658e8e 0x33826b3c6811443 0xb2448e4d698daa))))))) (q (q (q (q (q (q (w 0x35b60da89349ad7 0x24ba6b7c62b125d 0x4540224d719522 0x161c33185849ae7) (w 0x34c609b8d308cc7 0xf3c6bac01b01b5 0xaea6bbc07d0102 0x17242de4d7981aa)) (q (w 0x111c1cc83fe9af7 0xb9c3688be29afb 0x27fc41a8b6a97c7 0x1a243638d6c96d7) (w 0x1eec4968be31262 0x2d645d64d6d85ce 0x14ac29780609aff 0x9040d64d81805e))) (q (q (w 0x2aee55d8a429b07 0x12dc6c2c0a501b1 0x16fc66f85bc9b0f 0x335266fc02f056e) (w 0x107c1344cd5805e 0x26d26c4c5870b16 0x2d126c5c943031a 0x33d26c6c44d08a2)) (q (w 0x14940304cf58b22 0xa12294c02f0a52 0x363e0b88a230416 0x1826c8c20b1465) (w 0xbc3c74061805e 0xa601780288f1f 0x2a9a52dc02f14b5 0xbc6024aa7805e)))) (q (q (q (w 0x2e4e0178b92980b 0x5a5cac02f1729 0xbc0094017805e 0x5601780148027) (w 0x13aa63ac02f18e9 0xbc5d144eb805e 0xcbe017832e9747 0x1fca006c02f0019)) (q (w 0xaca017c6bb1526 0xbac14a47f38692 0x36561f289f29b27 0x365e18f831d00c1) (w 0x52333c6670b0d 0x2ddc35141ef83de 0x276c6818cce9b33 0x1af4549854d0e16))) (q (q (w 0x2d244088a6f0dfa 0x333a681c80f149a 0xd0437e87150e16 0x1c5431380948e2b) (w 0x29bc5268b491a06 0x178a04ac811101e 0x20c4380871305e6 0x1b4c34442f39066)) (q (w 0x16f460e85be8e2b 0x340e0bb8294983b 0x2da63158b691115 0xf26cdc1ab0565) (w 0x4d42c14d9d8336 0xb2449c41358b1a 0xc940304d9f91d6 0x68c15b4327864e))))) (q (q (q (q (w 0x32e62e38cb89b43 0x127259ec6311679 0x29bc5e74da39b02 0x31402d817c9b4b) (w 0x9a42c24b8f971e 0x34aa6d3c05d022a 0x31d425d4da985ae 0xb5c6d04dab8356)) (q (w 0x4c00a87bc9b43 0x45c02247bd802e 0xf34009803e9b5b 0xb5c5d34daf8796) (w 0x1cce39987029b63 0x36ce31f86411a5d 0x36d632286431a5d 0xada6dbc0151b5d))) (q (q (w 0x2adc16a834f1a5e 0x8dc3384db986a2 0x171c66f8cfa9b77 0x9a26dec1a305b6) (w 0x170a6dfc58d0ab6 0xd3c6db4dc18796 0x23b26dbc3cd06a2 0xfa6e1c4db09ae)) (q (w 0x9540e64dc58796 0x37262bc84989b8f 0x372e24f880d0185 0x35e26e6c4e111ed) (w 0x302a6bcc0130356 0x9ec5a74c0b81d2 0x373e20e826884f7 0x374612a834f0701)))) (q (q (q (w 0x374e20e84230b19 0x16ba0abc6d502ad 0x1a02316c18b0c5a 0x1032525cbad1496) (w 0x147a6eac5ed0b22 0x27d44d04dd7881e 0x2a444e54dd99346 0x12f44dc4ddb939e)) (q (w 0x157c2ab89d2897b 0x377632485a893a7 0x20b26efc1b51369 0x2b442d14de18c42) (w 0x16446f2c6bd1bc7 0x2bec2d44de7938e 0x37ae35e8de99066 0x223a12dc25b043d))) (q (q (w 0x150c4dd4ded8b22 0x2b4459a4def934a 0x272c4de85ed0b46 0x261259ac9cf134e) (w 0x20826f8c9c1077a 0x272c4de89c516d6 0x150c4dc4df3934e 0x150c4cf4df59346)) (q (w 0x37e60da8df7936a 0x37ee4d385431379 0x271c4d18df11a81 0x32726f8c6491382) (w 0x2e243248df11bc6 0x26246f989ce9bfb 0x2da26ffcdfd1be7 0x2bec2d34e01831a)))))) (q (q (q (q (q (w 0x317e62f89c89c07 0x27445fd8ad11085 0x19c2702c9c91386 0x27421b4c36d06d2) (w 0x38121b6c9c9105e 0x5bc48a4e07898e 0x38262d38843125e 0x383657d8e0b9712)) (q (w 0x3834707c8330d79 0x383c5c48e029c23 0x383e3248de49c07 0xa52709c01d0761) (w 0x385e1938e1585aa 0x244270ccb691321 0x165c50c4d8b9b16 0x11c44d1461f8c3e))) (q (q (w 0x165c2d74e1b932a 0x24bc41089228b5f 0xeba410c92d124e 0xc3468d4e1d803a) (w 0x347c62b89049a37 0x27d44e54e1f8c92 0x2b561368ad493eb 0x273a710c6490b45)) (q (w 0x388671089f593ea 0x1ca448f8d351c05 0xda436886889c47 0x11446c68e071bfe) (w 0x1a4429f855f0aae 0x107407b85010d2a 0xe741d7805d0832 0xd6c00e80190676)))) (q (q (q (w 0x1fc34c808106be 0x1066394896286d3 0x24ac4988b6b1041 0x3da410c92d124e) (w 0x6d44af41138226 0x1064394895b1b1b 0x2adc11d81608833 0x4e42804e07802a)) (q (w 0x1f3a703ce07027e 0xcec7014a8b9516 0x19c2701c53f02c6 0x844994e258daa) (w 0x38a66cf86809c4f 0x38ae4d284c311f9 0x19244e585ed139d 0x20cc57d8e209c5b))) (q (q (w 0x582710cb890d7a 0x37746ed4e2f83da 0x38c635e883315f6 0x38c262ec62118b9) (w 0xf3c2aa881b0b8a 0x1404348853f1146 0x17470380f702c6 0x6419d839d075e)) (q (w 0x1d8c121807d003a 0x44c24e40f786d2 0xe747014e078a02 0xda43b18e0701ee) (w 0x8fc11d81610032 0x1a2207bce1300fa 0x1a5407b423b8dba 0x140434a876281ef))))) (q (q (q (q (w 0x23f2701c13f0272 0x381e4c389a5099a 0x384e4d384cd11fd 0x3dc00a4e319312) (w 0x269a07bc3691c06 0x87a1b4c9890996 0x1a6407b4e3382f2 0x38d61ca83b081ef)) (q (w 0x38de02e805f0669 0x19c271cc1110b09 0x90c1938367083a 0x10741da4e3b846e) (w 0xed400d87fe9c7b 0x135c4c947ff8762 0x13044d34e3f9306 0x2a2c71f88431332))) (q (q (w 0x1ffc280853f0aaa 0x1a4470283b30db6 0x1ffc2804e41873a 0x134c4de4e438766) (w 0x210c71f44d39332 0x1af44198afb09a6 0x39047128e430a7e 0xcec1ce86711c0a)) (q (w 0x170c11b807d1c7a 0x1a4471a823f0486 0x38fe0da89cc89a7 0x90c2e184d30b99) (w 0x23a2269ce35047e 0x254c4ac8e4189aa 0xa54722c7291c87 0x1a0c02f8e3702fa)))) (q (q (q (w 0x19c41da86d10d9e 0x8dc71e80f70b96 0x134e26986910486 0x26644e78b131311) (w 0x2a2c2d186491396 0xcec3ff85010a7e 0x170c5c4807d0766 0x1a4471a823f0486)) (q (w 0x19243514b13873a 0x2cb60b18b2c9c6b 0x2e2459a8df91be9 0x134e2698b129c8f) (w 0x19c2089c0a70225 0x5c1d84b138d96 0x388a4e9c13f13a6 0x19c40be8363052a))) (q (q (w 0xcec36885cb0b8a 0x164459a436385ba 0x1ca44a94b359396 0xc1c14a8d5a9c47) (w 0x2bec5378e1f1c6a 0x1724419883102fa 0xd8c59a8e210d7a 0x17c2af855708a2)) (q (w 0xe741d883b5002e 0xb7429f8e3d0676 0xd6c1af80f713a6 0x134c1d98501027e) (w 0xece16a87c686c7 0x1a441b181390ffd 0x2a84340836c86c7 0xdb654586bd1066)))))))) (q (q (q (q (q (q (q (w 0x130626084d712f5 0x7a269c18d0b39 0x5c00987851522 0x135e2e48b3e803f) (w 0xd8a0bfc17f043d 0x107423543638d32 0x2584657895e8b3b 0x18ac4e249d392ba)) (q (w 0x37b259fc9cb166b 0x2584482891f0be6 0x356e394895d12c6 0x170c6f6c395079d) (w 0x1404089849c9c3f 0x20403e87631c93 0x1fc7014e4b86c6 0x26dc26f88f89c07))) (q (q (w 0x2a2e54588431306 0x2a2c726cbf11379 0x167433886db0b8a 0x36a36dc53f073a) (w 0xaf424e82b7014a 0x14fc11f839d06da 0xd5c04086db0aaa 0x90c11b8e4b0676)) (q (w 0x2a2e1b18e0306b6 0x1b3c5598e1112ed 0x1b6c54585cb0b8a 0x2041ab833b073a) (w 0x392c29f82370486 0xdb236dce0306b6 0x12cc15b8a8b857a 0x384629f839d0b86)))) (q (q (q (w 0x383c394859112b9 0x384455985c912ee 0x384636e853f073a 0x173c727c2df0d11) (w 0x1b742b48e110b9a 0x44c5d74e118102 0x170c5c48e0e9ca3 0x2046f6839d1bb6)) (q (w 0x14fc36d8e110aaa 0xd5c121823f1c96 0x1b6e701833b06b6 0x34bc06a83c7007d) (w 0x1402707c4b7096a 0x380c24e81130912 0x394e3688a389c23 0x157c00b80131139))) (q (q (w 0x395472988089cab 0x380c07b834f1c22 0x356a72bc6db06c6 0x170c1ca803f017e) (w 0x12e26adc5c7093a 0x20472cc7db1b0a 0x8fc1218d5b093a 0x380c1af80810ad2)) (q (w 0x392c2ce86710da2 0xd7c0408243046e 0xd8c70180f71cae 0x39442804d5b8db6) (w 0xd8c6ad8e030912 0x16442f98de49ca3 0x5c00987ad0f0a 0xd3c728853f0aae))))) (q (q (q (q (w 0x380c07b833b073a 0x17e23c2cd5b0db6 0xdb415e83831c76 0xebc00d833b073a) (w 0x8dc1218671083a 0x1fac5ae86c08f5b 0x269c4e288ff0c56 0x1fae4e5894d126a)) (q (w 0x2eba6a1c5f31a85 0x19c42be853f0f5a 0x356c11b86db0daa 0x1e141af82431c96) (w 0x24b23d6c3631c06 0xc3469a4d6f9ade 0x35bc50f8b05050e 0x1b0470587d90ec2))) (q (q (w 0xaf43f58e0d1066 0x127405688410d12 0x15f470f87ad0b96 0x392c338853f0aaa) (w 0x204121823f046e 0x356c36a878506be 0xd8c701833b073a 0xd3c72a457d8db6)) (q (w 0x1eb669a891e8f0b 0x58c14a87eb8e52 0x1af44198afb0b52 0x37fc716833b0b92) (w 0x202416e8a3906ce 0x380c3c2853f073a 0x155c00f47859c22 0xd3c708853f0f0a)))) (q (q (q (w 0x12e200fce03073a 0x12746c280bf1b8a 0x2c1601481cc8f0b 0x2bec5458ddd02c6) (w 0xcec2e986bd1066 0x376c1af8237047e 0x14fc701801f073a 0x1e143f58dea9ab7)) (q (w 0x396429f8e2d0b92 0x15a424e833b073a 0x7c6ad835f0102 0xeb403047eb9c06) (w 0x3040e6807902f6 0x356e24e8029017e 0x377471a82811ae1 0x29bc4198afb06da))) (q (q (w 0x356c6ed86bd1062 0x38b46f385d31516 0x173a140c39d0a7e 0x170c3448a8b85ce) (w 0x15546f682810da6 0x8fc11b8e4b0fd6 0x7c1af8cc30102 0x3dc19d86db0afa)) (q (w 0x7e34883631c06 0x7a07bc62b0d81 0x2fec4b7401f8d32 0x133c474428192e2) (w 0x1334477436392aa 0x1d622bec98b12f2 0x14c49346db96b2 0x15cc48647eb92aa)))))) (q (q (q (q (q (w 0x8449a4573927e 0x24626adc9631236 0x34a26b8c9611c4e 0x33744824d298c8e) (w 0x30bc48d4cdd92b6 0x37764e5894d138a 0x270a6f2cb5917f5 0x7a6f3c9d11c7e)) (q (w 0x2e24585401f8d2a 0x2ba657487ce9617 0x7c701c4230769 0x389e12f8b129c23) (w 0xd7a71dc6c71471 0x108c1d7435f8102 0x342a725c01f1c7f 0x342e2e586710d06))) (q (q (w 0x342c2e786dd1c9d 0x1b440584d0b86ae 0x38b45858df29c9f 0x20246858e4f1617) (w 0x392c00d801d0b86 0x90c11f82370b3a 0x140c1ce808100fa 0x12d429385290a42)) (q (w 0x7c2118cbf1c22 0x16762908808847f 0x7c2118cbf096a 0x2c244b14d0b9c22) (w 0x28b4584c72912ba 0x392e1ad83570276 0x1a24557836102fd 0x2eac725825f0da2)))) (q (q (q (w 0xd860fb85cb0b8a 0xab416f85c30b9d 0x1b7403f86890c8e 0x5fa5d5c35b06ae) (w 0x28e41d9836f06ce 0xd9c66184d686cf 0x2eac58581f70b92 0xe741d7801d06c2)) (q (w 0x14a424b85210a06 0x32fc70884b50a4e 0x342c11f801f0846 0xd861218dba847f) (w 0x7e00f84ff047d 0x248211fccbf0969 0x2ac03b4367861a 0x7a09cc13b0272))) (q (q (w 0x38ac4cb401f8d2a 0x255406688e886df 0xa6616b82989617 0xa6a1afc07f06bd) (w 0x14c492429b818a 0x13744de4bab92a6 0x137c4774cc39312 0x279e16389e69a17)) (q (w 0x36ee4b088011265 0x25644a884c512a9 0x38ae09d8d2e9c23 0x34ba4fec9fd0d01) (w 0x392e25a84b90abe 0x271a00fc699003d 0x26fa727c9c10c56 0x393e72786230c42))))) (q (q (q (q (w 0x11ba728cb1112e1 0x5bc49a446f8a42 0x252c19e8e049caf 0x34c425b4e0592c2) (w 0x1742118e598a02 0x396e4048489075e 0x210c34f8ba112b9 0x2e242d18aa51ca2)) (q (w 0x16140978e489cbb 0xec420e8e5f8a02 0x396c2378489075e 0x251c55288229cb7) (w 0x398e417895c9cc3 0x272c4a6862b13c1 0x2022732c963138a 0xcf47314e67896a))) (q (q (w 0xcf44a64e639cc2 0x2bf43404e6992c6 0x34bc0d2889c9cd7 0x157c2b084b91016) (w 0x19040d58e1e834b 0x13ac62d82ba9c3f 0x912275ce1f0026 0x1a040fa880f15e6)) (q (w 0xaf440e89750032 0x95c0cf8b010566 0x174429f81c91a5e 0x15542ab855909d6) (w 0x20445548e6283eb 0xdb61b686811cd2 0x2b4441144eb95fa 0x252c2f9856515e7)))) (q (q (q (w 0x316e4b089c913a2 0x96471244eb89d6 0x14fc2754e1f8c82 0x23c426588ec9cdb) (w 0x2754738c2c91cdf 0x2b6a4eace0506da 0x27144d38e690d7e 0x171c4ea46bf9312)) (q (w 0xebc02f81f51cda 0x155429f801f073a 0x1ae20face5b1036 0x2aa45268843166a) (w 0x1a044b88811101e 0x381619e893c966b 0x34da0fac69103e9 0x2ccc4b64a1f943e))) (q (q (w 0x29444e4d3792d2 0xc341804e5b8972 0x7d634a81f49cdb 0x38e42ac85570029) (w 0x1d8a3f8c7f11146 0x5e40b048a38896 0x39ce0fa85d29c73 0xa626efcddf1371)) (q (w 0x7140cd803d014a 0x39d60e482d70566 0x39de7278de30d71 0x1dc323819d0b85) (w 0x29c03f807d1bda 0x140424e8e49096e 0x39e668f892a814f 0xec42808d31014d))))))) (q (q (q (q (q (q (w 0xebc02e85cd0912 0x36c46bc80c2814f 0x367c12a83809a63 0x316c1b682bd152e) (w 0x15842af8d291a62 0x95629f805d0dae 0x202236bcad11cc5 0x29c2e6849d04aa)) (q (w 0x29e1d8839d075e 0x25dc12ac1b512e5 0x3672698c96f152f 0x35e60e48b01014a) (w 0x25d26cec1b51291 0x1b6409a4b35966a 0x39c47304e7b99f6 0x1ae41b6883315f6))) (q (q (w 0x170c30e8e7b18b6 0x376c6948ded0342 0x14fc2ac85570aaa 0x1734244839d1cbe) (w 0xdb61d7805d083a 0xa5262dc5550969 0xdb40534e7182f6 0x7c7398e3f0762)) (q (w 0x5d40b040a783ea 0x256c2b2894483eb 0x25242b2895e86db 0x239a739c36d0c46) (w 0x239273dc2c3059e 0x26d273ec927099e 0x1a540534e7f8a2a 0x3a06052803a814f)))) (q (q (q (w 0x29a741c2731295 0x1ccc0b940a78d22 0x267428a898a82e7 0x321e08d8c868e67) (w 0x2c72742c0cd11e9 0x8ac0f14e87877a 0x2eda744c30105fa 0xdbe1b784c18982)) (q (w 0xae601d803d0571 0x257a097c12f0b11 0x39cc35c4bb79696 0x156409785009ce7) (w 0x3a2e09b8500825f 0x3a2a746cb3312b1 0x2a401d4e8b827a 0x2574029892e8153))) (q (q (w 0x257c02989309d1f 0x3a4e6b985869d23 0x2ede4338bb712b9 0xf4274ac5ef0ca1) (w 0x18ac4b74e97889a 0x133c4bd4e9992e2 0x399202bce6f00ae 0x253a732cddd16b2)) (q (w 0x3a6e3528e6f86ce 0x27126a9cd530969 0x14544dc4e7f9cfe 0x1ccc4d34e9d939e) (w 0x39fe73f89908e67 0x23d274fc4cd11d1 0x247a750c99d099a 0x1a0c09a47958f2a))))) (q (q (q (q (w 0x1fc2218e489d47 0xf4425c4ea584d2 0x3a9e2b0855f1b0a 0x2d8448e4ea99cb2) (w 0x10fc3b14eab9202 0x397a21fc5010b06 0x3a9c2804ead8aaa 0x2d7c4f04ea797e6)) (q (w 0x63431182c5067a 0x24b448088e5123a 0x2d7a757c0531262 0x63431189e1057e) (w 0x246c49a894d1cd2 0x287c4b189c5139e 0x341471b829496bf 0x17c16c83d91082))) (q (q (w 0x2d7c75787949d63 0x2dcc4184795943e 0x25bc0da8df096bf 0x2f725b9c69512ee) (w 0x10747568b730da6 0xe7424483af0b9e 0x3abe05383b108de 0x1d8466e833d1029)) (q (w 0x398c3e787d9144e 0x1afc70688330d82 0x1dac1bb8e250c3a 0x2e2415e813505c6) (w 0x3ab429f86950d12 0x17420e85830b1a 0x172c1d786cf0912 0xec4237839d1d5e)))) (q (q (q (w 0x37a44434377814e 0x1fc403c8a1102c6 0x38b475880bf1082 0x155c2ac8d290a7e) (w 0x1afe5d786951cbe 0x3a3a3f8cea31b35 0x1fc44438af395e6 0x171434a8e2d0b92)) (q (w 0x2bce5798bb68fe3 0x34a435f87f10ed6 0x14fc2ab85591bda 0x1a5472f8ead1c5a) (w 0x12241d7805d083a 0x11bc1bb85c50b92 0x29c1d8801f073a 0x2bec421897086ef))) (q (q (w 0x2eda237ce651066 0x37cc6f88df91bc6 0x39d47548b891c5a 0xe742e7849d0d2a) (w 0x12241d7805d0846 0xb7c7538b728d7f 0x1b742e7849d0d12 0x37c46fc8dfc9bc7)) (q (w 0x35e47538de99be6 0x378c2e7849d0d2a 0x12241d784230d7e 0x29c1d8801f073a) (w 0x18ac6fb46bf86ee 0x11bc69b8971110e 0xa5468283d908df 0x11ba682c6950d06)))))) (q (q (q (q (q (w 0x341634a8d051566 0x12e406c82d90349 0x39642b0855f07a2 0x38dc24e80bf1a0a) (w 0x17c02e8489073a 0xebc2e588d50846 0x3416394894e834b 0x3a9c6bcc7291c21)) (q (w 0x127468286d11472 0xebc2448423034a 0xec400f86bf0b96 0x25a20d2c377014e) (w 0x208c4b846bf8a86 0x38b45db883315f6 0x1afe35f896c9bc7 0x37ce36e8ab31bc6))) (q (q (w 0x25726fcce8b01b5 0x398c35d8ba10c42 0x2bec526876f1cc2 0xc1c3518825103e) (w 0x39c03e826506f2 0x37d42808e490222 0x341c2d440e78a7e 0x20c457d8a6f1c6a)) (q (w 0x39c132cbb71066 0x272c62e89bc81cf 0x258c4c489cf129a 0xb8c6fc8a7f01ce) (w 0x1a5471680bf1be6 0x1a546f140e7893a 0x58c5dc829498bb 0x20c457d8a6f0b52)))) (q (q (q (w 0x1041ef4bb99066 0x246c47f89bd08ba 0x2ee43cb8989139e 0x31741718bb71066) (w 0xf6406c84b9076e 0x227429f8d29034e 0x39c72c85610abe 0x127405f86951c5a)) (q (w 0x17c2e285c9073a 0x12241d7805d0846 0xacc0d48e8081cf 0x2bca3cbc2dd056a) (w 0x38b45f985010a7e 0x127434a8d050f2e 0x12241d7842301ce 0xddc0d285c50b92))) (q (q (w 0x29c00f839d0762 0x38bc00a40a78d22 0x69646689f281cf 0x16a21bbcb311085) (w 0x29bc71a43b182c6 0x2cc628a89928f2f 0x29a5dcc5f312e1 0x3a744ca4c5d8d32)) (q (w 0x34a631089ce9a0f 0x5826f1ce571235 0xddc4e84dfd83d2 0x393c35c4e119392) (w 0x98e13186709c5f 0x271c7278b6b15b5 0x26fc4c189a1136e 0x396626289809caf))))) (q (q (q (q (w 0x19c2730cb5715b5 0x246273ac44308a2 0x17cc5864e9d82de 0x25e46a189909d47) (w 0x25ca6a1c9991316 0x208a753c9711696 0x17b44e489cd13d6 0x242a754c9c9139a)) (q (w 0x170a756c92502de 0x33a2757c239047a 0x1ae2758c5910c42 0x30942754eb39d32) (w 0x14fc2ab80170c82 0x174407789d489d7 0x13ae2e384ea9d6b 0x14fc1ca839d1d6a))) (q (q (w 0x156400b85550d2a 0x317434c801f0aae 0x275415e8d2a9d6b 0x14fc27585d1166a) (w 0x155c2ac80170aaa 0xe5400f839d1d6a 0x206c62e86990d2a 0x2756684897089d7)) (q (w 0x1a5429f80571d51 0x13ac40d8555073a 0x199c2c244eb8d22 0x20be41789768ccf) (w 0xe5c27581110ccd 0x1ffa59acc5d0036 0x2022754c113093a 0x14047548e8b14c2)))) (q (q (q (w 0x2cd41cb8699072a 0x1612404cc5d09d6 0x444754807f1b9e 0xe5c28086990036) (w 0x373e2c889ca966b 0x202459a83951ccd 0x1632275cc5d09d6 0x350c4c948099c7a)) (q (w 0x25ec26c88f0966b 0x1f3c5a78b3508e2 0x23b259acb891c12 0x343a6a1c4bf0986) (w 0x38346f14c87990e 0x414469851e9c13 0x39744218e510c0e 0x8247048ab31bba))) (q (q (w 0x172c56f85a30b4e 0x17145ab8afb1712 0x20cc4188a6f0ee2 0x19a464385c51d66) (w 0x139c242849d0b1a 0x416367856d073a 0x19a67328a1f1669 0x1b3c29f81051011)) (q (w 0x4546878044820b 0x19a2404c01b093a 0x17402288411472 0xe740828809076a) (w 0x1b3c2ac85cb0036 0x13ac34c85c50aaa 0x1a4462e8695003e 0x24147008936820b))))))))) (q (q (q (q (q (q (q (q (w 0x1a54394895d12b6 0x14fc3448a3905c6 0x256475189528cd3 0x1ca44ae895112b6) (w 0x2b7e51c8aaf1cca 0x17142e586d10cd1 0x25c4568882e8cd3 0x171429f839d1d66)) (q (w 0x1a5408286990cd2 0x32ec632410589d6 0x412334c32705c6 0x315c48a41058d22) (w 0x208c497482f9046 0x20cc57d882f905e 0x2e2473b4ad19c5a 0x268c26188fa966b))) (q (q (w 0x2e242d144c3932a 0x321e2e48de898cb 0x26f2598cb31136d 0x272c4c489991d62) (w 0x343e16f8d2a9977 0x37762ab8559002d 0x392a700c4510c8d 0x37844ac4e098ac2)) (q (w 0x1fac7478e9112a2 0xad23f5ce2d0e52 0x173c26b82dd1bf2 0x38246438e091c02) (w 0x207453f8d049bc3 0x37e670085cf09ae 0x37846fc85c91bfd 0x7400d839d1c12)))) (q (q (q (w 0x377429f8395072e 0x2026404858c9bc3 0x2b4440e82b5176d 0x25da40ec5550a7e) (w 0x20c457d8a6f13aa 0x14fc40e8ea71066 0x20742e48b72903b 0x155440486830da6)) (q (w 0x9a403e801b073a 0x20266f08081075a 0x1e1440ece2d15e5 0x187456886b88f0b) (w 0x1e140d585c307b2 0x3623c2c07d0b9e 0x3624eac07d01de 0x1b72579c68905be))) (q (q (w 0x12e43c28af313aa 0x6c1ce88090ad2 0x20429f8395003a 0x20722b4cde100fa) (w 0x1fc23c2cd3d1082 0x1743c28e370536 0x1e1602f85cf02fa 0x2cd23f8cb891055)) (q (w 0xe741da87850b92 0x7400d8e3d1c5a 0x1e162b48de10a7e 0x20267168cbb139d) (w 0x34f440e82e304c9 0x3412132c8091c5a 0x99414dce370536 0x17c02e85cf02fa))))) (q (q (q (q (w 0x388436b8e2e84cb 0x172468786d79012 0x1e141ce83b504ca 0x6c00f8de10ad2) (w 0x317434a84eb003a 0x41634c81050a7e 0x9962e5866918fd 0x3a2c0d782bb08dd)) (q (w 0x199c1328e4900fa 0xe541ce84b5075a 0x1a64280801b0222 0x17142e58397003a) (w 0x4be367812e84cb 0x172c2e286d115bd 0x17c0be812f0536 0x1ffc1da8e3d01e6))) (q (q (w 0x140400d85cb04ca 0x3ce1cb801d0d32 0x3412097cea50b09 0x135c15a8a7f05ba) (w 0x1fc03e8e8b0c8e 0x4bc64385cf1c92 0xe541ce84b5075a 0x7434c801b0222)) (q (w 0x1612097c0f3072e 0x135a088c1111c7a 0x5f62e787eb14fe 0x17240e48e470dad) (w 0x3a2c3238a6102fa 0xe743ff807f00fa 0x1a64079812f0222 0x1a5434881050a02)))) (q (q (q (w 0x741cb839509d6 0x7e00f8c5d0036 0xc3470840f389fe 0x41649989d112c2) (w 0x4461bf868306f1 0x23ec0b782cb0245 0x245c4e7895f1262 0x97c6cb821e825f)) (q (w 0x8fc2ce801e82fb 0x72600f80f30846 0x11ba10fc8d51af1 0x87c58487c705b2) (w 0x7425a86950d32 0xe742e583af197e 0x125c07984230a06 0x72400f85210a4e))) (q (q (w 0x12d434a8de88393 0x108c1ce81c9197e 0x7c290852701e6 0x242c0c6893c8393) (w 0x24fc0c685ae843f 0x8fe486899f1342 0x7260e48e03003d 0xe5425a859d0769)) (q (w 0x7c2118699014e 0x37cc3f540a781e6 0x1f1a132c6990d2a 0x1a6413287eb05c6) (w 0x148425a801d0d2a 0x32fc1d784970a4e 0x29c2e285c9076a 0x7c21180f30392)))))) (q (q (q (q (q (w 0x1d644e4401f873a 0x61c0ac40a79386 0x93a079c16504de 0x12620acc70b0e9e) (w 0xdd42c241658a42 0x29bc5f342658b06 0xdd629484988537 0x25fa1cbcae50d75)) (q (w 0x32b21dac9790a2a 0xb34604446f8f3a 0xc3413682fa89af 0x1fec5ab875889d7) (w 0x1bfa27fccf90872 0x20d2293c51d0a36 0x30a432745698eb6 0x25722cec9c7136e))) (q (q (w 0xad2334c95b0c56 0x370c5f646d79b72 0x20c4179829a8f0b 0x29341ed85ae8537) (w 0x18ac412881f16ae 0x16be0b78cf485e7 0x2ef23f5c6331885 0x2efc3ac47ff876e)) (q (w 0x207631587dd1062 0xaca415c6c90d69 0x1a4c45a49d585aa 0x2aa45378d0894c3) (w 0x10cc6138a4895bf 0x285c2088207021e 0x352467a88431636 0x1c04537883315f6)))) (q (q (q (w 0x2922572c6b91062 0x181c2d14af3886a 0x83c68c43a98752 0xe745b381c89613) (w 0x2d9e28b8cf2966b 0x16c25b9c3151a01 0x34b201bc037006a 0x29bc554860715ce)) (q (w 0x2b9e20a85a28b63 0x2ef60c586351759 0x1aec112822f0371 0x355c1bf422f844e) (w 0x2efe31e82590696 0x1c623d2c7a508c1 0x1c6435e4bed8e5a 0x10b42d64c0995a6))) (q (q (w 0x309e27088ea885b 0x2564614c4e111d1 0x309e613896c9887 0x38ca62ec69712b5) (w 0xf042d64c7f83d6 0x14744f443c18c66 0x210c1d48b110746 0x1f745548a6f08ee)) (q (w 0xea62f9858f185e 0x20c444583d317f5 0x2d6405343d38fba 0x236c4348ae50d72) (w 0x11de4e189c90c56 0x297a28eca731311 0xe1c37f49e98daa 0x2c3e587896494e7))))) (q (q (q (q (w 0x39c25acc2cf11f1 0x59440d43218642 0x1a6472f8e66990f 0x1f5441386a10a06) (w 0x2cd424485eb0cc2 0x17c64381c9197e 0x186a643cb890a7e 0x14a424c81c9084a)) (q (w 0x2ec3c28695190e 0xcec159894a8393 0x222c35d89e10306 0xb8456f87dd1062) (w 0x274434c896112ea 0xe1a30dc9c30c56 0xfb2643c83913ae 0x178435d843908de))) (q (q (w 0x2d5c3ad8a4d014e 0xe7c4128827103e 0x25840828d1f074a 0x18ac30d89330d32) (w 0x163c34a89c90be6 0x236c4e1898713a2 0x174427381c9113e 0x1b54193837a814f)) (q (w 0x2fb2082c26105c2 0x5a474441c9981e 0x29bc59281c888df 0x2b9436d461b9552) (w 0x22f44c1862b0d72 0x18ac47c46db909e 0xf543ac4ae58d72 0x2d5c038884317db)))) (q (q (q (w 0x138c572883315f6 0x139c05386950db6 0x260427188f695cb 0x1262572cae51977) (w 0x14844198afb166a 0x2cfc28e8cc30d72 0x29c34a8b8915ca 0x147423b89d08a3b)) (q (w 0x29e27380a70d2a 0x11de52d82db1581 0x14764bd854312fd 0x2b964aa826d124d) (w 0xb6c68b880b0571 0x25d423b894a8573 0x29a23bc33b067a 0x6406240a78d22))) (q (q (w 0x2ab44f787aa818b 0xd2c1bf49ef9552 0xcac35a4cf39b2e 0x18f46ab432b8c26) (w 0x9b45a74d0184b2 0x30bc4f787dc9a0b 0x9ac2c7816f057e 0xdd600f837493df)) (q (w 0x9ee626827b0dbd 0x269a626c0990179 0x2662684c9a3036a 0xa5a687c995036a) (w 0x23ea68cc115022e 0x37344da4d3d89c2 0x35e626d88fa9aaf 0x5926e6c6951c9d))))))) (q (q (q (q (q (q (w 0x29c2e64b35966a 0x267c26788f6814f 0x34f669e89b89bc3 0x2f526f4c3070529) (w 0x2f5653786a304fe 0x7326bccd791329 0x6c210ac219042a 0x23a20d8c23902be)) (q (w 0x249210cc91f059e 0xd9c3514d639ac6 0x16260a4858886cf 0x1f326f9cb311395) (w 0xc346734df9859a 0x109424c4ce784e6 0x1a842fe89729bff 0x21662cb88589c07))) (q (q (w 0x239a573c41115cd 0x324458e4e0989aa 0x347384c9184e6 0x38363158992801b) (w 0x2b6a708c62b1305 0x38865c48b999732 0x2644717c4bf1301 0x38de31589a09c67)) (q (w 0xef448a8c91128d 0x3844334862b08e2 0x33946174c919c1a 0x25e44a8893b08e2) (w 0x2e64672c9091306 0x26625cccb891922 0x38144a94e3d9936 0x2aa473183a71c0b)))) (q (q (q (w 0x33947348adb0fba 0x2e665c48b991922 0x3ab2648c4bf1c19 0x12fc4c98cf51082) (w 0x324456d87dd1552 0x21044914c919712 0x2d3c3e78b7119cb 0x9b46724e478be6)) (q (w 0x25e44a884711c8e 0x2e2464889091306 0x10fa648ce331c7a 0x1274420849917e6) (w 0x172c648443f8a42 0x362648c0a7087e 0x2b844214ce58036 0x262c71b83a7047e))) (q (q (w 0x2b864bd89a71342 0x242c49285f319cd 0x339e4a98993127a 0x1d8466e8c1f1029) (w 0x1f3c3ec8a2713ca 0x382e1d38e0a902b 0x260c49d89ef1245 0x339c40a8e0b1212)) (q (w 0x25344f78934902b 0x20544e589991236 0x2a7c34480c7057a 0x10fc2e58ae11082) (w 0x29c51c8c91014e 0x24b468d8944902b 0x17cc42083a71472 0x26fc4c88981138a))))) (q (q (q (q (w 0x10fc40a895b1226 0x2b8221fc0a70b96 0x17cc6a048159732 0x25dc4b28971074e) (w 0x205425a83b712ce 0x34ea40ac0a70b96 0xe9c42187cf144e 0x12fc4d049ef92d2)) (q (w 0x25944b389ef15c3 0x2e6664d89a693df 0x16b24f7c96713de 0x32463e78a271d32) (w 0x2e246488e0b12c9 0x2acc1db896712ee 0x172c40a89ef096a 0x10fc4b780a7087e))) (q (q (w 0x1264330801e887f 0x10fe21f85210b06 0xeec418861b1c41 0x25e470685431666) (w 0x254c42988c11112 0xeee5c4898f1316 0x34e441287330d41 0x2b842f9862b0fe2)) (q (w 0x14746a4461b874e 0x186c4c183b51c22 0xf6c49e43b58776 0x1f744188c2f1116) (w 0x383439482e315be 0xeee4a989931216 0x18ac1edc0751aa1 0x13444db461b8be6)))) (q (q (q (w 0xed41dd861b8c36 0x1cce05385cb087e 0x2bec66d816319e9 0x1ca4412893b1856) (w 0x25442f98b1f0752 0x221445e898312fe 0xeec3998909109e 0xea605385cb087e)) (q (w 0x26644c484d11379 0x25921d4c43f0752 0xed64b383b50c36 0xea621f83a912ee) (w 0x27142f983a71aa9 0x26d44df89911302 0x12621d4c43f0752 0x1f741ce8a6f174a))) (q (q (w 0x17cc315875913be 0x1ca446a89708777 0x12d41db83bb12ba 0x60c19d83d88777) (w 0x1f74418888b17f6 0x20d4746461b95be 0x1cce4aa8adb13fe 0x186c3ee88b7047d)) (q (w 0x18ac39482e315be 0xea45c483bb0e66 0x18ac05385cb087e 0x186e28e86da847f) (w 0x34dc4198e6112d1 0xeec30d862b047e 0x10fc2e583a91712 0x26da11fc4e7014e)))))) (q (q (q (q (q (w 0x186c11f89a1098a 0x10fc1d484e70776 0x1f7211fc0a70b96 0x2acc39443a995be) (w 0x1f8c3708c1f129a 0x31c1db82bd0eb2 0x332425b84b50d12 0x258c4e58989137a)) (q (w 0x10fc05385cb047e 0xeee171896e847f 0xeec496830d1009 0x27142f98689057a) (w 0x8fc4ad8913137e 0x25c211fc0a70b96 0x39444128b570eb2 0x34da1ddc4b5076e))) (q (q (w 0x207c52689710c56 0x126428183bb1ca2 0x29c36786d1076a 0xed611f865f003e) (w 0x25da1ddc4b5134d 0x29c11f86d1076a 0x29c11f86d112de 0xed625f8950847f)) (q (w 0x238a21fc2cb16a9 0x137c478461b899a 0x8fe34a823e8cbf 0x342468781b50979) (w 0x95225ecbd1047e 0x12f405386db9082 0xe9c6f84733847e 0x1fc60da8d0f130a)))) (q (q (q (w 0x1ccc053884112ed 0x2c344dc44bd897a 0x1cce0da8d0f130a 0x29c34a8e2d0db6) (w 0x3a043e346db847e 0x1a5471683da900b 0x273c4cc86231312 0xf6e11f84bd0db6)) (q (w 0x1b7225ec23f0b9d 0x1a242928529001a 0x185400f81650932 0xb941ed823f0d2a) (w 0x2662006c0a7097a 0x188c4e743db9732 0x38b439988088db7 0x20260da8e1a8e67))) (q (q (w 0x35421edc7f107b5 0x1fc64cc89890db6 0xf6e11f869507b5 0x26544c28e4f1aa1) (w 0xedc71687f1036a 0x8fc1ed84b50d2a 0x26147278adc87b7 0x20945ab81b51346)) (q (w 0x59472b88211a3e 0x18545c48e2d003e 0x3411f8d8d0d2a 0x2cd44de47f187b6) (w 0x2b243ee8b6b1552 0x26244d3858f077a 0xf6c11f87f1139e 0x7c34a86148fe3))))) (q (q (q (q (w 0x2946e5481582ca 0x1a5430a801f093e 0x1fc425b800d047e 0xb2c473400d87b6) (w 0x11744c043db857e 0x17bc4da8e7f0de2 0x21044b747f1938a 0x1a544df8e4f0fe2)) (q (w 0x29c006823f1382 0x2bec37489808fe3 0x27041868be7104a 0x1fc44968695137e) (w 0x27144c8895b047e 0x2b7c62a47f1801a 0x26044df8e4f08ba 0x29c25e82e50d2a))) (q (q (w 0x271411f89c10bfa 0x373432744bd801a 0x209c4c088d108ba 0x26d425e892d1a3e) (w 0x27044ad85fd102a 0x8fc00689c50fe2 0x332c4b6400d8d22 0xb8c346423f92ce)) (q (w 0x39023f8c00d097b 0x1a1240ace230e52 0x343464821801a 0x259426c88ea9317) (w 0x2b76006868a93df 0x1fc2570c2d90d15 0x1b444c547f18da2 0x1f3419e8b6c9317)))) (q (q (q (w 0x24ac48889431b16 0xb7440a89bd12b2 0x1fc44c582bd05ce 0x1fc44b68ccd0fe3) (w 0xb8c17384188fe3 0x20566ef89bc8833 0x10644bb841904a9 0x1fc456e841912de)) (q (w 0x1fc616088ea8833 0x208221fc43f1219 0x112410c4190d9e 0x343c4c8498b8262) (w 0x25bc410825495bb 0xb8c1738794961b 0x1b4c410800d0d1a 0x3451f8419161a))) (q (q (w 0x1e5620c8b0d0da6 0x10643ca8a6d12ed 0x34143ab4419801a 0x300c4934795850e) (w 0x28fe36186849043 0x2c3633a87d308d5 0x1eaa599c5ed19d1 0x2ccc4c04b359712)) (q (w 0x2cce4da89c1137e 0x3a2220cc6910831 0x150c5e44b55812e 0x125e24b8cd896d7) (w 0x15a524c4071491 0xb5457a40578cfe 0x2bce2038af295eb 0xcaa077c34f01dd)))))))) (q (q (q (q (q (q (q (w 0x6ac63a432b8d96 0x2f4616d8dd096db 0x389a601c26d1cd9 0x166c0794c558c26) (w 0x166e1368d2481e7 0x5f2316c5970c59 0x15fc680417d80be 0x8613e80208aff)) (q (w 0x56208ec11d1b4d 0x32c45d441598112 0x11d665884749753 0x395211ac3230469) (w 0x1bf466743238ac2 0xa6e2f7829a98eb 0xdba5eac02517a9 0x172c51f4c918832))) (q (q (w 0x5c00a808e9937 0x2b8c2b2408f8026 0x332e6c689629993 0x1ff633987fd0cd9) (w 0x259c4b484bf12c9 0x213c4428c08999f 0x2dcc1c3851b117a 0x1eac40f88311002)) (q (w 0x9b423884bf169e 0x25ec5f1843e897f 0xc3413684bf11e2 0x302221fcccf0afa) (w 0x17f444d886511ae 0x2dcc68f83870a36 0x1eac40f88311002 0x10fc1368809169e)))) (q (q (q (w 0x15f45cc853f0afa 0x254a21fc6911922 0x10fc1dac955076a 0x2644717899e887f) (w 0x12fa21fc43f097f 0x2f1a21fc43f0b1e 0x11c449c84bf84e6 0x106429f86cf1566)) (q (w 0x25a42c78a9712ce 0xed44b789210d22 0x24946a18926876b 0x20262c784be8a37) (w 0x20c2427cd9d1299 0x41c3524a9795be 0xec01e82b6820f 0xf670489428077))) (q (q (w 0x25225ccc26b11c9 0x1d625e3c9470bda 0xd4c6954c099bca 0x158400a83229923) (w 0x2da44b843238abe 0x393c599456192de 0x1cce56e8b890e66 0x25644a884df11d1)) (q (w 0x28b455b8a7e9667 0x336660f894e999f 0x23b2268c4d11a15 0x336e268897909aa) (w 0x1a9435185f31be5 0x33a606b8d2e99cf 0x221a680c5f3125d 0x67c0ea4d0b96ba))))) (q (q (q (q (w 0xb045b141d584ae 0x225c46989f284af 0x38344c8486190c2 0x24b46ac8934912f) (w 0x2f8c46a8e4491a7 0x1a5434887329a1f 0x8fe34c823f1a1e 0x25ba399c84f1289)) (q (w 0x6d447d425584aa 0x9ac6914d0f91ee 0x3426684899e9a37 0x256a129c25319e5) (w 0x210428d4ccb9996 0x8fc34c843f076a 0x10fe06688ea876b 0x23fa28dc21b0301))) (q (q (w 0x33ce4cc898909b2 0x1fe25e6cbcd0d79 0x165c2f14d2395be 0x34ae68788fe9a4b) (w 0x10622c5c4670b15 0x8fc1da85550d32 0xed67088980847f 0x10662de844f0b7d)) (q (w 0x111e22584470b75 0x112e2df8c8d0b75 0x191a697c6211325 0x34de2df85bb0482) (w 0x29d269cc3cd0969 0x15a435d4d418d8e 0x18842f685910bc2 0x350e12186468ad3)))) (q (q (q (w 0x112c55b878f0b79 0xce602e83389aa3 0x260a6aac6fb1211 0x26526acc9850c42) (w 0x13644c24d2f9a5e 0x8f42de4d8b91f6 0x11442dd4d9d8472 0x2d9435c4da7889a)) (q (w 0x2e3e5c787c696cb 0x68c16f8cdf174d 0x37361e7844a974f 0x2c7265ec6451979) (w 0x63416280cd147a 0x137c4c04a3d877a 0x377e266893e9ba3 0x24fa6f2c4c511d9))) (q (q (w 0x13244754df18992 0x23dc6e889b49be7 0x137c26288f09c13 0x5fe0fb817e9c17) (w 0x7de4e485f313a1 0x185a708ce7912b1 0x1ee44e54e1b861a 0x285c4b84e21939e)) (q (w 0x246a710c7011c42 0x2452711c935111e 0x26fc4d089831d0e 0x38be5bb8b109c4f) (w 0x17a2719c67b05f9 0x1c2c3974e3d8bd6 0x3906503882e8e5f 0xe261c487891491)))))) (q (q (q (q (q (w 0x17862f08a151c69 0x272c4e788591389 0x39ec6b588e48f13 0x285656389c490b3) (w 0x292645684a31151 0x26dc49588b31221 0x145628a8e9a958f 0xc9c10e8117066d)) (q (w 0x45e1bd83811b2e 0x261a19bc5c91979 0x83c0f94d6b874e 0x6b60af81ac841f) (w 0x149e37e852718e9 0x1bf607881530601 0x6a45a186830565 0x1a043cb88109687))) (q (q (w 0x2a063018a808f2f 0x31d648382d111d5 0x85e10b821d06fd 0x1ee210ecd6b132d) (w 0x166c49947b98c42 0x347c48e4d6b92c2 0x2b8c74d4e45926e 0x86c0304ae3910e)) (q (w 0x391e3dd823e8437 0x147a725c2e315fd 0xc543d587030ac6 0x2c4458d8ae704fe) (w 0x5a441c8a6f0b22 0xa22728caa919ea 0x39561678271015e 0x395e0bb819b03a5)))) (q (q (q (w 0x2e9a72ec1b5135d 0x14144cc4ba78b92 0x14163e289b3137a 0x34440de80dd0511) (w 0x1f644f286f90ec2 0x12e206ec26b0f9e 0x29400d84b71d2e 0xeba3e2c49f1b96)) (q (w 0x36424e801b0a6a 0x1f6c25a49999b0a 0x397e4cc807f027a 0x397c046c08d096d) (w 0xb9416f8e618f8a 0x1a1434485c91cc7 0x60c34785609ccb 0x99c00e8181039a))) (q (q (w 0x30c02e805b075e 0x1272733c0d50052 0x159c0408e670d52 0x1b143638c9b0a7e) (w 0x397c06b8e650d06 0x399e34885c9011a 0x17429a80c30939 0x35473384b5197e)) (q (w 0x399e2e4808d1cbe 0x20468b869306b5 0xfe1ca87db007e 0x159c68b80811721) (w 0xeb400f86930076 0x39c4030403b884a 0x30401d832f1723 0xfc25a86c5093a))))) (q (q (q (q (w 0x172404680d501ae 0xee73286c70d06 0xec5ca86b31ce1 0x1a0c0468e5f1cce) (w 0x126201dc5c91cca 0xee732803b0d52 0x2d6c01fccd91271 0x397e09e8d848d67)) (q (w 0x398e01d8e630d15 0x17c06180190301 0x1f9c1d74e6780ba 0x26620e1c1c31cce) (w 0x1f9e25c84b5027a 0x24e4151833d129d 0x287c753883316b6 0x7440c186930d1e))) (q (q (w 0x14fc2b3807d04ce 0x17402f80c31a3a 0x1f9c1ca83cd075e 0x126424e86910386) (w 0xaf452b86c71936 0xb7c3628e630052 0x1aa401d8e650d16 0xc344a7403b9cca)) (q (w 0x30e50f8921050e 0x221c419870d12ee 0x259426f896c8387 0xb9c662426791d6) (w 0xb9c475896d0d16 0x4f425a45678d16 0x6c1ca8b2701b2 0x127424f8423075e)))) (q (q (q (w 0x12742818ae28d53 0x20920e1c1c3015a 0x299c06146b38d66 0x140c24e80ad007e) (w 0x12dc06386b31d36 0x364201fc1c30a7e 0x1a84352840b0206 0x70e2cd894e8187)) (q (w 0x2343ed807f1b09 0x266643c8b748d67 0x299e4bb850f12cd 0x2b8e5ba8b0b0551) (w 0x253a552caa51299 0x16444b8487990f2 0x2c9e34b89b69617 0x17145188b7f12d9))) (q (q (w 0x331634a8ce69937 0x326c2e28a311999 0x128470e8c609937 0x184c55386110182) (w 0x23ca309c6c30d6a 0x24e24cdc99b0992 0x2e3a571cb5b15c6 0x26ca052c7c7014a)) (q (w 0x13344b447c78a82 0x28c45bf8266971f 0x1a5c4b84a318b8a 0x14ee02d853a98c3) (w 0x315a29cc53910a9 0x2b6a42ac6a113ae 0xb841904adb99d6 0x314c2fc86b48643))))))) (q (q (q (q (q (q (w 0x27fc6a945f98a5a 0x1a0455588170a7e 0x339e6c185be999b 0x33ae259813d0895) (w 0x347655380c118a5 0x1bee13584790df5 0x22743de84cd0105 0x23c00b80150026)) (q (w 0x5630e85e88027 0x16ca00bc20d03a1 0x20e56986330872 0x23e163818d1a4d) (w 0xa14085820b0efd 0x17b44c1420d8512 0x16ce2fe8bce858f 0x23ac3bfc4d912cd))) (q (q (w 0x1dc00947bd92ca 0x2c2203bc07b00f2 0xe9c47640798f76 0x22761718a5880f7) (w 0x24fa6a9c4d912a1 0x13644734d83994e 0xa3c3094d919276 0x2b41ce8a54851f)) (q (w 0x5bc2968c530932 0x295623c8a648c27 0x387622e85090de1 0x14a731c0ed1d11) (w 0x1af2732c5c50b92 0x21fa119c6b90466 0x39b601980351a22 0x3124142810b17f9)))) (q (q (q (w 0x23a5fec169000a 0x25a2624cc2f1402 0x18ac2cb8a55199a 0x1a5c4b8888b053e) (w 0x205c4ff893910f2 0x307a14fc96f0d02 0x14fc4b4894f087a 0xa0435e8beb0d2e)) (q (w 0x203c52689e5053e 0x4d2140c9390d02 0x6c6e540918122 0x10f61e887db053f) (w 0x2baa52acb23183d 0x2a6c4434b239b3e 0x372e2a48d9f199b 0x2eea54acd9f1529))) (q (q (w 0x9d413b86e707d6 0x9dc58587aa84ef 0x329c119862f0e1e 0x2a544198beb173a) (w 0x372c176869712e2 0x22e4441884d0a92 0x11e459187a31272 0x25c423d8b2284ef)) (q (w 0x1a644a782730d2a 0x11ee49c827712d6 0x27942b284af183d 0x342c66c44af949a) (w 0x1a6423d84a9094e 0x367c49c827712d6 0x11ee52a856484ef 0x203c254ca4d13ca))))) (q (q (q (q (w 0x25a46cf89391c52 0x367c4644a9584ee 0x1c3c0a785629193 0x2aac069854b1b8a) (w 0x60c2de861d1b66 0x2794095871b054e 0x19ec340880f149a 0x2bb467584b5018e)) (q (w 0x24e445c8883109a 0x9dc4b2828112d2 0x2a544a7869912d6 0x144c61940d39b3e) (w 0x29bc35085a5164a 0x241c40885f31552 0x22e444185c70d02 0x81c08783168e37))) (q (q (w 0x33d458d8b1102d2 0x2cf4387877b0ac6 0x29bc52689e50256 0x203c31786311552) (w 0x21343408aab1022 0x19ec49c88b91106 0x1c6c06984b70a7e 0x11fc24089650502)) (q (w 0x1a4c4bb869912d6 0x2a544a7869712e2 0x9dc4b48d9f0cee 0x16442f989fc81a7) (w 0x299c24c839d1b3e 0x367c717869d0a06 0x2934095802e862f 0x1a04483880f0312)))) (q (q (q (w 0x26640c185bd0b8e 0xa0446485ab0c72 0x253c43c827312ca 0x220c18b89710d2e) (w 0x19346cf89391172 0x279452a88868313 0x25a46cf880f149a 0x25dc349894f04ee)) (q (w 0x367c34089390312 0x253c1398d668313 0x25ac34a869912e2 0x367c49c80d30312) (w 0x6266cf8b7681a7 0x140c533850d195d 0x25dc4b58189115e 0x1a5c349869912e2))) (q (q (w 0x34c4b98a95129e 0x9cc49f40d39b3e 0x12bc5a7418992aa 0x9de48e891f143e) (w 0xa06320863f0025 0xc5e0d185c70409 0xdfa257cc790409 0x17a238dcd97069a)) (q (w 0x19bc20b8697095e 0x105e31c805f0c1a 0x12be4078a4d176d 0xb8457f83271721) (w 0x109421384989193 0x36c252ac8c913fb 0x9840e74a959b72 0x18844e641cf8b8e)))))) (q (q (q (q (q (w 0x172436384bc9617 0x265c26c8986897b 0x12f43c2c78511fa 0x106432344bd94aa) (w 0xd3400946478b7a 0x190c3228012869b 0x2e462a0898e9647 0x112a5cec5411991)) (q (w 0x188447c4cc99b4e 0x304297849c99b3 0x12dc09885849a17 0x36ce0098d678aba) (w 0x12d26e5c0571c0d 0xc12675c4b919d6 0x7a602f81e919aa 0xf2c25a855b19d5))) (q (q (w 0x69c50885bc99ab 0x2e5e2ae8b969423 0x69c0f786450489 0x133c4d141a78026) (w 0x5c0fa4e0791f6 0xd946d6401782ea 0x7d62cc8c3482eb 0x166634a8d7d0bd1)) (q (w 0x1aea2c4c6d50b11 0x53261ac635067e 0x151c397414d9a32 0x95e13582568e5f) (w 0x329a5c2c5411709 0x6d44c04d198c46 0xd6a6bec9851312 0x2afa6d6c07f0102)))) (q (q (q (w 0x190c3ef4e2f85b6 0x9cc3d48b748fbf 0x1b8c1d089f09cef 0x163c2ca81968743) (w 0x1894216864e9cf3 0x17fe2ff86a0885b 0x189631d863d0025 0x18f616b8cdf1b61)) (q (w 0x39fe24c87630a01 0x3832743c7310eed 0x1b3435a4e0d8d1e 0x1fb274bc3291d1b) (w 0x339c2dd4e998e62 0x20ae296882a99cf 0x240203dc07b11dd 0x17cc48a4cb7996e))) (q (q (w 0x2ba619e8ae89d47 0x2bca752cdd3197d 0x1d343cf806f0a9a 0x3da3cfc43503c2) (w 0x2ac03b40f7867a 0x242469d890c8157 0x1d5c5b74d3b922a 0x1fc03e864a9d53)) (q (w 0x9cc3158a648c97 0x23c447c88ed11ee 0x11cc4924a6591d2 0x13644c64eb19252) (w 0x24f275ac97d11e6 0xf5c5214d919b22 0x2c740b782bf037a 0x163c4838939031a))))) (q (q (q (q (w 0x27fc53e87651552 0x28fc2e589650ed2 0x3aac3478d6e87af 0x172c3b489ff07ae) (w 0xf5e2c78a3f0b8a 0xafc4cc8693129d 0x24844838939031a 0x25bc51f85cb07ae)) (q (w 0x15ca1ebca3f0b8a 0x307c532833d019a 0x1d945c48a59057a 0x171459a87dd19ba) (w 0x28fc2e586930d1e 0x23ca1ebc26b07ae 0x15ce23c897d099a 0x1040c68a0d185d))) (q (q (w 0x2684478816f057e 0x15cc4bd890d133e 0x1a4451f85c50b96 0x24fc23c89409333) (w 0x171413e8e611332 0x26663478691147e 0x23cc4a08a3d1355 0x19dc23c897d121e)) (q (w 0x23547304a0d8cf6 0x249a755ca3f0b8a 0x26645068eab155e 0x28fc2e285cb0d86) (w 0x361424f49998d22 0x12d425c87e7027a 0x27fc58e89068fcf 0x302448a4eb78ed2)))) (q (q (w 0x19dc75b89f71d73 0x314a75dc8790cf6 0x23da147c52d051e 0x3aec7044ebd89be) (w 0x251460489469c13 0x1f9c1db828f1c12 0x1a3c43c8689057a 0x1a4450689691cc2)) (q (w 0x17142e586931332 0x26724ccc6c3147e 0x23c4493861309be 0x19ec4bd890d133e) (w 0x172c34482bd0ae6 0x1b0c3488a3f0b8a 0x15ce36189991566 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,123156577083445),(5,15089733908562725355524),(6,1049465171914481850),(7,32644612943664154335805460),(8,7748118180286484955518932774682630),(9,13825851550),(10,1062978718233084015),(11,8560068465856640999560),(15,129758010237125),(16,131945355190313),(20,137),(21,1116927346164015145),(22,12080996517),(23,7748157799204035661956604951134214),(27,196819494387719),(28,131954281685163),(29,1139547609352544425),(30,123157516820534),(31,5111699598719497942325820298076216),(33,12396644407632502292552),(34,105563922088092),(38,1711436585461309493),(39,93090424327064095132295193),(41,131952670105653),(42,15089778950057228369924),(43,1753209),(44,25637150830),(48,13691617436),(55,14942214005766452543494),(56,15704465514),(57,120960573808661),(58,14899929159),(59,13020446866),(60,1121523313157693605),(61,14227644440),(65,1720571877149761574),(70,126458267213974),(71,11437526317883642535977),(72,9445746396615688061077),(74,933444572722413705096765423620),(79,10404224894390134603803),(81,126033542186047456325828627),(82,7822248249101363986583),(83,136355080093915),(84,106663500800151),(85,873787398487720084),(88,77380144857966262831554733),(93,16912449657),(94,10182981046451145187346),(97,7707625162205517230153575222607876),(98,116559172567189),(101,11363865416539444756521),(103,1342130966160039973),(104,83419239239165634297397269),(105,12886392953),(108,100066162565266),(109,117658348609682),(110,883906115040616682517260697625),(111,756651470199521301),(115,7600900822769125843102),(119,106115154436265),(121,15237474504785585840163),(123,14093794414105383624759),(127,563016477834649641),(130,72846082585455016682102953),(131,37782326334113491792052244),(136,75264229323048209081565344),(137,102265185853589),(139,633901471185425953764293410992),(140,123160134688926),(142,8855450587356359532693),(145,4612100382032457539620),(149,14094708618988599263263),(151,76171181910645516603883612),(154,9445746396615688061084),(156,873803341943267476),(162,202318529044497),(165,1080969475564863656),(166,1008907483748769950),(168,195720317820963),(171,8892344074404200194208),(172,33852800861986789043453958),(174,102266259726501),(178,123709756711108),(181,98966516719765),(185,1541591888941272553707278082113540),(186,105016045346974),(190,72846488364281742715338916),(191,39216972425023949205077171292744253602),(192,98967590576290),(196,963872587053187123),(202,10846928735012546469922),(203,10847144907794660253730),(204,10847144912193109418018),(210,520010941697286677950813439790964336017412),(211,71032915225967506482290846),(214,819750801170038951),(215,1035923583082487970),(216,126456052408487),(218,8389533799),(225,58035302093306951146840084),(228,63140865341167904900768945786106986500),(231,72846303896839356083912868),(234,72846340749794557503545480),(237,9445818456959310553295),(244,7010605020657361379482),(247,1058459173606678686),(250,1878057675569782834),(251,1135043461243666541),(256,1342132618984276011),(258,1085496718383702182),(262,419248481291501684398401637844056799313924),(263,1053937981793280162),(266,6973698017312745242760),(267,9445800424966601416864),(268,837768494858059833),(269,130305819451548),(270,136353669906501),(271,7822239234750920949799),(273,229253677752355),(275,10920972421984172711972),(276,1342104577746755623),(279,14094645568593279131684),(280,136355146301539),(281,25636356143),(282,869297544702107805),(285,9298280541413258559672),(287,136904634491092),(294,1369121227842879528),(295,1369155862660497452),(296,1369155862660481064),(297,77378779596215884843425952),(298,131956831944829),(299,11363577185613537116185),(301,71333744647247422305935524),(305,5192893617573557248950511798157480),(306,8302034753246813757629),(307,1835200),(308,131955422773452),(315,1022594694215761731968412614708),(317,8377598313280522735265044985069572),(320,132507192058014),(321,77380144853461015077814432),(326,93091900048575592447320089),(327,76473745654665222206988469),(332,824258248953856148),(333,948299853193923863182257569851),(335,117111143293108),(336,1677910021),(338,6288116494234482923782149209735209),(348,7932973756138441334953),(355,128650444644424),(377,1715972625379713127),(395,1085496718316200105),(400,869297544567824553),(401,122610245099694),(403,112163139592373),(405,1139543211641413805),(407,139101912670389),(408,2089303612203088261587729672962052),(409,923343489412317364),(411,1121525515335098537),(412,1135019818925662388),(419,193137688850243785514731831302),(422,927847638929727662),(427,105565935583414),(428,14429970591),(431,113812272791734),(432,9445818463005819003055),(433,117660227412026),(435,14020390286112150356027),(436,138552827412601),(438,14094348402495188680798),(439,16644751572),(440,954869236425367636),(442,1062977619862659244),(443,1035896640953155644),(451,208915598319661),(452,3320792278522405650501),(457,136355213410394),(459,563010433809350718),(464,7971157823259966379557825250639876),(468,1616893433443491947),(469,11953868503918762827842),(471,13691822274),(472,195724143591492),(473,7121267470700773654676),(474,128658296397896),(477,1135029165176619094),(479,138554371817629),(480,1612345298024849487),(481,12027664488512367419458),(482,104575662488404121520398365),(487,117661570228418),(488,126457663250626),(489,1873598612337680487),(491,5132066196709113394634603534671925),(492,1121500773102297254),(493,100059383767081),(497,14462675234789779685392),(499,11363613216609780801565),(504,932357836096700611),(514,15034122336),(518,486442641329258546),(523,8892389116999288594608),(524,127558852665510),(528,9445818464106941358256),(534,111234383782268798545707087),(536,15827743316089871400992),(542,1035945026109628596),(543,105558955188247),(547,127558852665547),(548,122609439637699),(549,1044962120969011358),(554,1153045214429700177),(557,8191345281056015818932),(559,1139534415682609309),(560,12396716465226540220488),(565,123159329751244),(566,131956429430988),(567,52178243255081260602010120081843200026),(570,59152836550375828698353982977071194140),(571,626472622171467996876562227259),(573,14094708706400042156087),(577,14757800630218742456355),(580,1663173),(583,1603328202158407701),(584,14462675240287337824262),(585,210013633863759),(587,14832672917),(593,1333096279584350225),(596,1860104847563882551),(597,15385070979222629425188),(599,13909926024142915027038),(606,9335119981415266427049),(607,441404446032224311),(608,14363033721),(609,131955758366832),(611,15034138745),(616,14227873865),(617,13208377722364716572713),(619,98964167139369),(626,14765695179),(629,11585118262331840045098),(639,4169450608248899756111),(642,1135030266031145053),(646,14765695045),(650,114855037250882571191722069),(653,130304208838818),(654,123159664386120),(655,1947341606001797778061369811271684),(659,960756323050513455011801989124),(660,121510733455532),(668,4612172440176251281444),(669,9298167940976811278509),(670,1657393389933281360),(681,1947346557762028715567063146561542),(688,1053968769527562278),(689,14647124667723489001476),(690,210013029621815),(691,136904768749737),(692,62129588224062),(695,1612349146650714147),(697,9335174030109762560083),(702,14363033684),(703,72846451614928575923609761),(708,72846082666534654589804701),(709,9445818456959444705440),(716,8781713157804114108586),(717,4612172439626495467540),(718,111230030895666730147610730),(727,1603350194001715241),(728,229256563843149),(729,1711436585461620827),(749,1693489811413172265),(751,9187491978483235242038),(752,4868357698597777092816961115078716),(760,13577312605488443662409),(764,77380587570810785627537554),(765,1711436585461260333),(767,37782916783066031587999818),(770,14021182889409192509485),(777,626465669814532618941804986409),(778,138554573168874),(779,4612194985665668710460),(780,131957302050973),(781,92364815802408),(783,4464621031426389106729),(786,132507192090782),(790,1612347497383321641),(798,8560329682332616564902),(803,8855491125252241866918),(804,131957099831405),(805,131407344877727),(810,202317723713553),(815,117654254436425),(817,8892398120349648781472),(819,8892380105951139299488),(820,1053968769125048378),(830,237501088940082),(835,1153058409979633848),(852,118211795665044),(854,15533158427385601515618),(857,8486470657240907301013),(863,123159665180767),(875,7600927854263769931926),(877,1135039055815106663),(879,14351864145614343290884),(880,3547447),(881,14499438098204019703812),(882,11363464596172608577555),(883,14647012050793696116740),(884,1603343596932210761),(885,14942159955973048942596),(886,14794631044877875544068),(887,15089787958356128956422),(888,4612194985665668808784),(889,242661032745497172557686931464),(890,19932323896),(891,3514709),(892,3547433),(893,34156102417220446567440425),(894,427441509965115563361383630296997228150802),(895,14315015698961427202052),(896,3416427),(897,14610163604140780027908),(898,14794640053176776130566),(899,14942204997467551956996),(900,123313754401981196552126482),(901,14351918195407746891782),(902,3449141),(903,14610172612439680614406),(904,233103042428978),(905,231453774987314),(906,136904298733752),(907,235302065684530),(908,1582216135013560243774555336785924),(909,77378779596215884910428319),(910,3252501),(912,15385543905566645510197),(913,28317832031714857941190544562782150670487830790150),(914,3514649),(915,3186971),(916,123157383282747),(918,1711436584387567645),(919,517249969199413078069969820621583832629252),(920,3514715),(921,1135039062929227830),(923,3252519),(927,3449129),(928,1121502422638174372),(930,544992184458739750),(931,3186987),(932,3219755),(940,196819762864198),(941,3481963),(944,3547445),(945,128656686538949),(947,15033704603),(949,136904298733751),(951,3383611),(952,3416379),(956,3547451),(959,116561118044185),(961,188421),(962,2031828),(963,3383643),(964,896344759624742164810521477194),(965,3023205),(966,3252549),(967,131404995747998),(968,4464621033075992297528),(969,3252551),(970,242661032893111665791353634836),(971,8855491066420986871864),(972,3481929),(973,3187019),(974,3219787),(975,15786103801519406409080031750452805638),(977,3416411),(978,14315177848892333588552),(980,170980635459634),(981,229254751731762),(982,837768498012176421),(983,3449173),(984,4464364296557258113044),(985,3383639),(986,3449175),(987,1121528813870047413),(988,199019188805706),(989,136904701313193),(990,1736896),(992,1603340847884378153),(994,1035946126090993844),(995,1135026961187086431),(996,72844901930781155104465056),(997,3514721),(998,11363757331797856657449),(1000,9445746393866909114528),(1001,9445818463007429746864),(1002,3481957),(1005,126457663250629),(1007,1058472920455176358),(1008,12215083159),(1010,1896077572711030825),(1011,1139528917520531638),(1013,484580535623077311799565069179853675216900),(1016,105556941922357),(1017,869297544769233062),(1022,77380144857964064882147504),(1023,14429184071),(1024,1711436584052023349),(1025,37782916629923850497703956),(1026,7158165462447820128407),(1027,4612194957624632320041),(1028,463922444169076791),(1029,968378385838825619),(1030,14295793821),(1033,9298167939327208292548),(1034,1135039062929571936),(1037,2031840),(1038,228712847859815),(1040,123159665082420),(1041,195720318378052),(1045,9335137998564702724284),(1046,4169459615997507592265),(1047,13135135721761327120452),(1052,195720250826797),(1053,4612172461069388365874),(1055,563016481458847800),(1056,136904298733749),(1057,1603407919570575428),(1063,1135039059707355190),(1064,14647174186978827886626),(1066,4612172457769242632233),(1068,100067638714425),(1072,579387977797812130688010534940),(1073,14094393464879741386806),(1075,14094393464879741386811),(1077,1751954682080706564),(1079,1720480622986379323),(1081,544994935116857380),(1082,37782326334113491792052260),(1084,105565600006207),(1091,1720480623255535710),(1093,196819762864166),(1095,544994935116832809),(1096,14094708618988599263279),(1099,1053968770869878868),(1100,13171227499348166475796),(1102,139104932602037),(1105,131407344656581),(1107,11363464596172743024660),(1109,995364245246713912),(1111,1711436585461702748),(1113,1603343596931948585),(1115,1612349146651091017),(1117,136905372377257),(1119,229255422951492),(1121,72846488539936973334790320),(1124,959378883769442473),(1126,210030746722351),(1127,569483248557709473859642834972),(1128,3481969),(1129,1135039062929211444),(1130,136905372475573),(1132,9187523489386238214312),(1134,15436701895),(1136,508965588275281993),(1221,105563922071703),(1228,9335174030109695197267),(1229,119861129519194),(1257,74962256307206961366515768),(1258,869299193969549478),(1259,3121509),(1260,127008492937411),(1261,14462598659850004201478),(1262,1582191371073917402547305542893572),(1263,495455339551440964),(1264,210014103363639),(1265,2761035),(1266,3383607),(1267,4464575970687882510377),(1268,72846082535912671397879968),(1269,196270409736286),(1270,71939609532131683140452521),(1271,1572949),(1272,14499483139698522718212),(1273,1582216129875072045039775274549252),(1274,13135216819544397938756),(1275,93695551328666912121307177),(1276,125731495252644226545369113),(1277,3984978655114875707442),(1278,15906545869),(1279,3481959),(1280,2941239),(1281,272379151208766884959312298025),(1282,544968543952085028),(1283,3088741),(1284,210014305001551),(1285,210013230948383),(1287,1630363545428901930),(1288,1044962118888358051),(1289,3383659),(1290,13209003790334295916614),(1291,1630371791967707210),(1292,4464607518428148195369),(1293,1630365194897940522),(1294,1769969080590188548),(1295,102266796671027),(1296,207265123156018),(1297,195720318345252),(1298,1603335349118509092),(1299,3383655),(1300,11363757331797856657444),(1301,136905372737705),(1302,1121496924677259414),(1303,116554340130821),(1304,136905372786869),(1305,188185324230183448801647394820),(1306,11363446581224343371796),(1307,14429634631),(1308,140754200043703),(1309,1387139475112869893),(1310,255045269985431156882185461785),(1311,139104932995304),(1312,3088681),(1313,195719982514212),(1314,13208364209366475857993),(1315,1711436584387829820),(1316,1333164457022914577),(1317,544996034964029478),(1318,3383679),(1319,3137913),(1320,544997684231520312),(1321,2924853),(1322,1067470222628659369),(1323,136904768397481),(1324,139104932602040),(1325,139101912703165),(1326,127558851878951),(1327,77380144655277889508679840),(1328,16979017745),(1329,869299193969549462),(1330,579425459516229996790287884312),(1331,1135023667215573083),(1332,138665908974841367788668502024),(1333,123709487833238),(1334,136904768757953),(1335,3416445),(1336,107605761446326966176481300),(1337,960756323050346804231322861572),(1338,1153058409308233897),(1339,208915598811228),(1340,120960574922947),(1341,869299743591006356),(1342,3481897),(1343,1121500773102297238),(1344,1711436585461522509),(1345,1914086473058533414),(1346,1724940787072729136),(1347,77380144655278989020307616),(1348,77380587377136758183862432),(1349,9187559540726466879673),(1350,210014304976975),(1351,230905831366748),(1352,62129588387908),(1353,25636233278),(1354,8523323609692205654185),(1355,1724979824500383851),(1356,136905372786881),(1357,25703686200),(1358,89464975092337560468619289),(1359,123709756727446),(1360,3449209),(1361,23892639749),(1362,1135035761172521014),(1363,139104396091548),(1364,3416421),(1365,66527836225592),(1366,3416373),(1367,140754200043701),(1368,25636249679),(1369,140754199961781),(1370,140754200436967),(1371,113262516822174),(1372,23958765662),(1373,31132348864494847419252744),(1374,1720428389808431159),(1375,869297544769233046),(1376,76473450290568017609162921),(1377,196820165517350),(1378,196819494158374),(1379,107603032030833776471711840),(1380,196820165517382),(1381,8633832893362184159272),(1382,23891599365),(1383,25637543998),(1384,115763945468106458602471492),(1385,210013633888335),(1386,11585118262331840045082),(1387,869297544769216676),(1388,7018411948854286449054533474811925),(1389,4058747620860300550217),(1390,1135039062929473620),(1391,1878102211830980715),(1392,136904768413877),(1393,1042410197694027068020787445798),(1394,963872586918969395),(1395,195719647174733),(1396,1607845546419511351),(1397,27918278712),(1398,1085495069049020623),(1399,130857387474983),(1400,14021128846211247677481),(1401,1486240109874995269),(1402,1139516820879220884),(1403,9445602263833278406807),(1404,1139547060199948383),(1405,3449189),(1406,100066833408057),(1407,959372835851509917),(1408,869299193969451174),(1409,1085495069048692899),(1410,828759099802173604),(1411,13208364209366475989071),(1412,11476992165),(1413,1117024657037189227),(1414,77380144848956865627390128),(1415,14228652153),(1416,208915598762076),(1417,76473450493255290950525104),(1418,104576178997238185388007450),(1419,7343049350197241128486661276581930),(1420,4058562950183015301158),(1421,208915598762044),(1422,13208332681418425950249),(1423,1711436585126076501),(1424,1711436585058926652),(1425,131407411994782),(1426,1603350193397932105),(1427,123157852536928),(1428,13577312604388260913200),(1429,13577312605488510935113),(1430,1121499673590669349),(1431,11437260581316170539030),(1432,8634085149369223168093),(1433,15033909306),(1434,1878129702909657138),(1435,2089281327771039405301756061679620),(1436,486442641329111076),(1437,210563725279268),(1438,14352066847730554765318),(1439,1135035764393869423),(1440,210014304608303),(1441,77682671429229010157494435),(1442,1071983718196240547),(1443,1153058409979224233),(1444,210014304690223),(1445,210014305083486),(1446,199019188805674),(1447,227055728476210),(1448,1612349146650828835),(1449,1071984270166532259),(1450,52178243255081260601996605983754985491),(1451,3449191),(1452,1053908840372183093),(1453,3449143),(1454,3137847),(1455,115762505982459697112170532),(1456,13208364209366475661353),(1457,93090424309049696622772249),(1458,563010432869826620),(1459,208915598680141),(1460,58830785069094),(1461,1720433888440623191),(1462,8523364145387386757278),(1463,11363464597822077575204),(1464,1603340847884443689),(1465,1711436583582212125),(1466,11437260581316170539046),(1467,25569468472),(1468,563016481123303480),(1469,123159933796447),(1470,32644797429120939409686569),(1471,136905372786913),(1472,563016480049299512),(1473,25569378398),(1474,4612181473766536872027),(1475,1724940787072729168),(1476,15705358435),(1477,1711436583985127484),(1478,1693459025088544889),(1479,117660629671961),(1480,1008922871139622996),(1481,139103322218668),(1482,139103053717676),(1483,8302025743298779947167),(1484,98959737905176),(1485,4169459615996366512183),(1486,1715924790449496119),(1487,1040435979809480854),(1488,1414163272303042586),(1489,8302039254095380144290),(1490,208922041360492),(1491,136904701305001),(1492,107606351922296704683540516),(1493,8855392020768249675860),(1494,196819964190758),(1495,123709756711060),(1496,1058459725174702275),(1497,122060220784835),(1498,123709488226502),(1499,14094393464880010543198),(1500,128655746375789),(1501,3858156880637391879129872562009310750438457350),(1502,196819493969961),(1503,5192893616666457123424463413010607),(1504,563012083009699932),(1505,1080969476504428716),(1506,126458065084500),(1507,1080992565644075062),(1508,210013902397534),(1509,123159329734855),(1510,563009333357953084),(1511,1711436585126076507),(1512,9445602261084432310432),(1513,1053958868621434964),(1514,567611759402302399128611075080575586181136),(1515,4868350291209779315008970356457608),(1516,14020088508102268952667),(1517,1720571884666208359),(1518,140754200043689),(1519,1153058409308160169),(1520,954863184681533497),(1521,136905372475561),(1522,1878054926186668085),(1523,1711436585461702716),(1524,13577312605488510738501),(1525,210012828524606),(1526,1612347497383534661),(1527,104575551794423932041486355),(1528,16912449633),(1529,12080865429),(1530,93091900048575593386844185),(1531,195717969240100),(1532,210013230915615),(1533,210013902397502),(1534,419241834482153723785581903619685368332292),(1535,1711436584051974173),(1536,1711436584387518493),(1537,11585118260682169860122),(1538,132507057873052),(1539,77380144799411771899748512),(1540,58830784872510),(1541,15121510078609214046209153087049875460),(1542,11363577187812560371741),(1543,208915598368813),(1544,140754199961624),(1545,113944690002938164670849074),(1546,1333096279584350215),(1547,1720437187243630647),(1548,752757008528485587979675664392),(1549,210013029621791),(1550,1044962121505849510),(1551,1396148323836420118),(1552,2515296122368746694291070814126084),(1553,968378385771577503),(1554,1071983718196240559),(1555,15033958521),(1556,102262702350394),(1557,136901613387830),(1558,15121652085187000624538223610226065412),(1559,1612347497383387177),(1560,210012828319775),(1561,188186834760201105790816354310),(1562,210013633601583),(1563,1878059874593038386),(1564,126038375449184045097173033),(1565,14362566807),(1566,633893007081312119729127932060),(1567,1153058409979240617),(1568,4612122917623183138869),(1569,123157785550906),(1570,968378385838825631),(1571,11363739317399145783337),(1572,4464594007626648838185),(1573,1085496718383702214),(1574,10182981076687983411221),(1575,210014305083454),(1576,13577366650333440614441),(1577,139103322153108),(1578,9335137999663073337517),(1579,1603340845535633449),(1580,1040437629345521833),(1581,123709756727494),(1582,129208052138042),(1583,1117021365884354671),(1584,12886433898),(1585,122060220588191),(1586,1603410125640269892),(1587,756652569845366807),(1588,1139515721300426910),(1589,128657222557782),(1590,131957100380271),(1591,1603340846676647972),(1592,1153058406689849368),(1593,1333096278779002897),(1594,105564391546937),(1595,15348659377334850609202),(1596,102266125508775),(1597,1080992568462663776),(1598,1053965465556934752),(1599,71335294173754012357468323),(1600,93694961019345754533543961),(1601,1080992565509873716),(1602,128654940856372),(1603,68726657818669),(1604,92367097618472),(1605,58337681405931764137042069),(1606,131405465313438),(1607,9335133470768839245880),(1608,842274297670394025),(1609,11275280424),(1610,127006881923183),(1611,90069069184355891866329122),(1612,544968544220520489),(1613,1121528813870284981),(1614,1720503715951943774),(1615,123709353943188),(1616,1008859096914763817),(1617,1080969476370210990),(1618,92367097372725),(1619,210014103625815),(1620,15906414786),(1621,1603350193733214249),(1622,14462598669197799194630),(1623,544997684500004920),(1624,23891640325),(1625,954809304316551209),(1626,1053954476615459010),(1627,810740300024061992),(1628,76473450484245342916714665),(1629,15436030054),(1630,1058473471284469929),(1631,13691838661),(1632,117111680196756),(1633,138553498501241),(1634,114857251031329648493436988),(1635,1878060973500547109),(1636,1044962122109862046),(1637,1135039062929260602),(1638,7084387493898837803064),(1639,9187406390848056967318),(1640,136904701288617),(1641,14295400541),(1642,1044962122244219075),(1643,116561320050837),(1644,128650444660760),(1645,1736801),(1646,108207494967665988298145850),(1647,8560329686730864517286),(1648,77380144857966264442167465),(1649,242662544862056434120058617881),(1650,107214598815895),(1651,8560329690579020873890),(1652,968387181864665239),(1653,1044962121573056710),(1654,1711436585126027349),(1655,563012082405703748),(1656,14462751801482010001480),(1657,16913170556),(1658,195721459228708),(1659,98966986522773),(1660,1657386792527847503),(1661,1040437629546848425),(1662,210014103330863),(1663,210014304657455),(1664,1053941277240696884),(1665,846777897163497635),(1666,1860040527677186101),(1667,9298240000219713241181),(1668,1135039062929490006),(1669,123709353795741),(1670,107214464581781),(1671,131956831395864),(1672,11437233557519181594646),(1673,140754199945385),(1674,1603402427918024807),(1675,855785096552456355),(1676,1720437186975457367),(1677,11363577188362450542617),(1678,9335137999114458538165),(1679,1711436585125765173),(1680,210013633912911),(1681,1661929429717196907),(1682,13355938164705535516714),(1683,1396148323836420134),(1684,1135039055815106667),(1685,138554573111320),(1686,195720318345284),(1687,1080992567657357396),(1688,138554573111488),(1689,1080966173539803194),(1690,837761893560393765),(1691,8855491125252242129094),(1692,127008492937423),(1693,13208922716747862958120),(1694,131956428710000),(1695,562165081495519316631958159016609311752198),(1696,1139547610426122409),(1697,1080995317913600191),(1698,14094852751220917452831),(1699,1004412131129745566),(1700,563010433742258268),(1701,4058725100662133604402),(1702,1071984270166646959),(1703,98961751351348),(1704,1044962120968954014),(1705,102260286111769),(1706,50779053869905328633978930),(1707,126458870571110),(1708,131957099716680),(1709,9298239979326845288572),(1710,1396148323769171990),(1711,228705801035831),(1712,968380583385489559),(1713,116560313131060),(1714,11031495253841127014404),(1715,1013430876867526815),(1716,72846562344937564031951017),(1717,614074481177551579073395228692),(1718,1121502422168313908),(1719,1053968768722395188),(1720,9150666026737168875640),(1721,105563922088085),(1722,117660831694999),(1723,117661100269719),(1724,131955623403632),(1725,1121527164602491046),(1726,138554573111368),(1727,210563859537958),(1728,123709890928812),(1729,14094276342697295568950),(1730,100066162565269),(1731,999917326991343765),(1732,9445813953359817326752),(1733,16107044949),(1734,1080966173539754042),(1735,107605761603952953134563373),(1736,14228570166),(1737,74960485212608110951465124),(1738,145655974592827369775372087065332959723524),(1739,112163139592379),(1740,563016481123041336),(1741,1040435979876753583),(1742,127558852403371),(1743,105565331071033),(1744,1040432131384615062),(1745,123709353722004),(1746,1878069771338784859),(1747,127558852796623),(1748,855784546662473897),(1749,69823657405488098287272086),(1750,113812339941562),(1751,8523364145386782736542),(1752,1040435979809628329),(1753,8302025743298780053678),(1754,1076489519061254295),(1755,8523364145388058042551),(1756,927847638929694901),(1757,114857103286218826661691484),(1758,1085494516742807721),(1759,633897843965330835345744953504),(1760,1071983719337189542),(1761,991317),(1762,1040449724778561682),(1763,58337459986447837458366600),(1764,1157548814259364036),(1765,2031830),(1766,8560329699376724721822),(1767,138554169589859),(1768,126450683093017),(1769,1153045213423902880),(1770,508965587268436018),(1771,1947341606001797800579367948124164),(1772,13135162773048992120900),(1773,9298240005711365652548),(1774,1013432526403297454),(1775,963870380714803225),(1776,126458199482470),(1777,1135006073419169829),(1778,6510272536),(1779,1135043461647220856),(1780,101167217803325),(1781,486440441366429732),(1782,117661570228421),(1783,1117015867252473951),(1784,963870382325415961),(1785,12885696599),(1786,1080987070233444447),(1787,1035951073959657567),(1788,11363757365882918445097),(1789,1135030265761988703),(1790,842268249215500451),(1791,130306893586637),(1792,1080995317913739438),(1793,1711499812682047580),(1794,954865387798429759),(1795,131955757621360),(1797,14362091593),(1798,1139527261407207508),(1799,8191322743263917785246),(1800,114856217842503288603115616),(1801,138552827412553),(1802,869298094457921700),(1803,918840439138066596),(1804,8486457095857577295910),(1805,37783101322573158076080181),(1806,37783101322573159217193033),(1807,72846488535439421625344175),(1808,126039814934830807392305226),(1809,76168968220261088685293666),(1810,72846562344933714600403120),(1811,886435798775245869227235360823),(1812,206721072414841),(1813,113262516879511),(1814,138554573144173),(1815,869297544702009494),(1816,16913186940),(1817,11584929111147557642266),(1818,1711499815500619836),(1819,1053959967998795862),(1820,815246651719729315),(1821,139104932602039),(1822,1071985917487825005),(1823,14832672962),(1824,13909898972857128288324),(1825,123159530913850),(1826,114854815871939288167710774),(1827,1121516717967081641),(1828,67103500542409781338914974),(1829,1121513418157105309),(1830,16913268860),(1831,131957100691567),(1832,8458074322074875739739718055673860),(1833,136905372475575),(1834,11363739314099469885459),(1835,70124486763725866201800840),(1836,126450683093079),(1837,968382784556253333),(1838,1080983765725798490),(1839,122607761547413),(1840,9335088447423123996852),(1841,52178243255090629814032643203130474515),(1842,1121524415822520373),(1843,112712022794389),(1844,1135009372893577279),(1845,206720401211513),(1846,1396215943801511943),(1847,864793395117137981),(1848,846777897163530409),(1849,14094393462680987287646),(1850,9445818463006825767088),(1851,29621708125842119395303462),(1852,1324112719359836199),(1853,100063678767157),(1854,117659824758836),(1855,70730351792736862601855130),(1856,106663500767381),(1857,1116992771199557683),(1858,1008859098928046103),(1859,2842939),(1860,6369414459848786694579663816376346),(1861,990912328102043799),(1862,9335115474518916210876),(1863,8855491099960051826794),(1864,1080966177231274096),(1865,77379554490089512920924309),(1866,13577366650333441122352),(1867,9335115474518916210869),(1868,2974043),(1869,14020390289414376366172),(1870,1116985074618114085),(1871,102260420452410),(1872,123159664394313),(1873,1053934680170930216),(1874,1153045213021249696),(1875,1720507014755909726),(1876,15200387365153664311332),(1877,76473745654659724648915126),(1878,954862088324022309),(1879,127006881996971),(1880,981901279079587892),(1881,1720503715952590942),(1882,14631469146),(1883,94001066781423091625541687),(1884,8633832887863015358504),(1886,126450683093065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110402f861104c5 0x10f465f8081089e 0x247c69a8b5e84c7 0x19ec33b87291d66) (w 0x12d429f868f057a 0x1f14349868904c6 0x28fc2e585c51566 0x10f64cc85730d86)) (q (w 0x314c2fc8d730505 0x35c21e82838a5a 0x2acc3e2808d01aa 0x266451f85c50ae6) (w 0x1b0c4cc8a390d86 0x23bc23988f2887b 0x243c239890a889f 0x25f423989788ae7))) (q (q (w 0x26ac23989908bf3 0x26665c8898c8c23 0x259c506c6c31471 0x294c5b14b5f887a) (w 0xb2c0b78b5f144a 0x172c2b9867b0cee 0x10f42278a3f0bf2 0x2acc7584a258d22)) (q (w 0x1a4421e86c3144a 0x289c7068b60944b 0xb1402081bd0e76 0x17e42b98677089e) (w 0x1844512821f127a 0x28fc2e585c50d22 0xca414a444f887a 0x113c0b18ead05c6)))) (q (q (q (w 0x28fc21e85cb12ce 0x1a4421e8eb4889f 0x238a21ec44f08e6 0x136447b444f89b2) (w 0x184626689548bf3 0x2602512c2591625 0x28344f745f98bf2 0x2c4e3618aae941b)) (q (w 0x113c4844b5f93de 0x364419e89f7089f 0x17e452c82bd090a 0x2cd43b287dd19ba) (w 0x2d7c349868f143e 0x17142e589ef141a 0x1bca506c43d147e 0x10f41eb46f38082))) (q (q (w 0x2d7e51f85c51cc2 0x2d7c4728a3d124d 0x1714730858f143e 0x1ea41534b5f947e) (w 0x248c47680cd057e 0x10f40c68b5f12f6 0x1714730858f143e 0x186c48647a9947e)) (q (w 0x1ea45afc9090c37 0x28fc2e28e610b96 0x24fc26688e68f53 0x39843d4893b1723) (w 0x1bca3d4ca3f0b8a 0x2494756821f0596 0x1ea44bc890b11de 0x10f451f85cb0b1e))))) (q (q (q (q (w 0xf5a379ca1f141a 0x24b44a289911cc2 0x10f451f85c50de6 0x39da1ebc693141a) (w 0x87c2c782c51c0a 0x242c49e88ef12a6 0x283421e8a3f0b96 0x2dd44a7421f8d26)) (q (w 0xedc75b8eb9031a 0x1a243f38879057a 0x2e2434985cb1d56 0x1714361821f0d1e) (w 0x13340c446f3947e 0x2e2458e87dd166a 0x255419e8e768313 0x29941628189077a))) (q (q (w 0x1bcc30d818d1712 0x1714347843d0b96 0x2c4c4b28693147e 0xedc3f3418987ae) (w 0x251c2668c0912d2 0x21e40c4893b11ce 0x1a4c10f868f1626 0x137c4da418987ae)) (q (w 0x23dc4c08689051e 0x1b0c1eb8a0d1322 0x6260c48a3f0b8a 0x1b0c0c484cd1821) (w 0x23d210fc96512d2 0x1c5a147c4cd098a 0x2ae42d343bd84da 0x24821ebc7290cd2)))) (q (q (q (w 0x24121ebc3d702de 0x14fc5c483d70e52 0x1a3c13184b50506 0xe7404680d501ae) (w 0x17142e589670f8a 0x62410f8a0d147e 0x1b0c55986930d86 0x1334493421f8312)) (q (w 0x87a141c8e504c7 0x62636181891472 0x25b210fc3e91b29 0xf5e4bb89670a2a) (w 0x161a21ec7f11241 0x336c20245159b7e 0x24841658906880b 0x15746c4461b91d6))) (q (q (w 0x3102361c07f028e 0x354c47446f3867a 0xe9c2fe88548e2f 0x1fc61e585ba8f53) (w 0xe0c1bd81330231 0x1ef41738e468233 0x1ef60d08d7a8707 0x37746d385591b99)) (q (w 0x14845f984890a02 0x249a42acbaf02ca 0x70c40f8c8504ee 0x127c28180ad1d36) (w 0x1a642f58ca91c92 0x369c22383c91186 0x37b414f42778026 0x9dc03f83cf053f)))))) (q (q (q (q (q (w 0xaf42de85bb038e 0x334442a89770dba 0x1eec16f82e70d22 0x71e1c185c90d0a) (w 0x159c2aa852108b5 0x71a13bccd10b92 0x71e1c182770f7a 0xf3e43c8ae31049)) (q (w 0x15642aa8ded1991 0x2fcc45185011b4e 0x33445d781650a42 0x111e0e383830b92) (w 0x1ef624e8bf31cfd 0x140c34c83cf1d35 0x39121e7c1830f7a 0x21e450f8b19154a))) (q (q (w 0xf3c29f8b830d32 0xa7c60e43cf8306 0x18fc13b83cf0b7e 0x1a4422389770dba) (w 0xb7c17382bd19a2 0xe0c2e486850f76 0x24fa0e3c1c70c3a 0x24e213bc9430a86)) (q (w 0xa042e0429f887a 0x23d41608942879f 0x193c22e8388887b 0x1c043fd84478f12) (w 0x2b244ef87dd16ae 0x14fc27f84b5076e 0x2cfc4e5848509ce 0x13fe34889cf138a)))) (q (q (q (w 0x1c04468842d088d 0x20cc418883516ae 0x2cfc4e58c9d1522 0x37ea216c9cf138a) (w 0x1214273842d09fe 0xb9c36e442d8d22 0x116a223c6850d16 0x13fe290855514ae)) (q (w 0x2a444ef84ad0819 0x272c4e78b3f138a 0x10b2256ce2d1712 0x1a4440a8e2d1712) (w 0x17063488446885b 0x342425686990385 0x59427f80ad073a 0x1ccc13585c1175e))) (q (q (w 0xb9417382df11a6 0x38b40e3868b057a 0x27020e1c6910706 0x393c6be8adb105a) (w 0x1d62256ce2d1712 0x270427fcbc90ffe 0x393c6be859d1656 0x2d5c4688a4d1c5a)) (q (w 0x1a844128827103e 0x12b468484990a06 0x59440a8e2d085a 0x18540e1801f0d22) (w 0x70e0e383830d22 0x111a216cc7d1369 0x1a540e1459d8076 0x1e2609f8d508b83))))) (q (q (q (q (w 0x1ef66e284b3173d 0x16fc66482b11b55 0x1ef2416cdb706a2 0x1a5c4e347bd9016) (w 0x9ac0b78b3890ab 0x230e23c85911147 0x27ca4c0ca371589 0x20c0ac49f381d6)) (q (w 0x20c40dc812b177a 0x63439e87650fba 0x163c15f8c388107 0x14245c24a0d84d6) (w 0x28fe34a89ae946f 0x19dc350848b0b45 0x2d241248a848917 0x202c68b807694af))) (q (q (w 0x347c58f89249017 0x2a162a4896894cb 0x2a464bf84c911d9 0x2ae6494859b12ad) (w 0x2b8e4b5847312cd 0x14bc24e81150a29 0x299e533896a8a2b 0x2c4e487850f1215)) (q (w 0x23bc4798b8b11fd 0x36e00c80da963b 0x3e206cc01901b1 0x6c07c40198032) (w 0x24e04980768037 0x1da06ac0d500ed 0x2fc03b40f581ea 0x2fe1398c8080ef)))) (q (q (q (w 0xaa07cc18908ed 0xb1406e44778cfe 0x17862ea85e081bb 0x36042bc857b04a5) (w 0x11045da42538a56 0x188470e4b1f84d2 0x29746ae45ef8bde 0x207c5ad8a4d13c2)) (q (w 0x3a2c7244a5d904a 0x2a7e54f85550a42 0x16942d181690741 0x1ce40cb43a1943a) (w 0x12cc64a86b8966b 0x16cc4af4b398a7e 0x6962d881a4970b 0x23a25dac1311b09))) (q (q (w 0x34cc6764c0989c6 0x5b46374c1d92a6 0x110c74946018c02 0x1a32134c26900fe) (w 0x21044a744438d9e 0x23a46a989529873 0x31f63b5894e9883 0xaf417386131209)) (q (w 0x210448f8a1f14b2 0x256c620894f0ed6 0x17b459589508c27 0x1a3c41a895d11a2) (w 0x184c4ac85410d72 0x36344b1895f0c46 0x1a444ab461392b6 0x256c6c689630c26))))))) (q (q (q (q (q (q (w 0x209429f86ac8c27 0x163c28186a11a92 0x14fc5e446ad8be6 0x1f3c52683b7096a) (w 0x12641ce85a313be 0x257433485f30d5a 0x258c4ad858f0d2a 0x19a662086130312)) (q (w 0x1eb415e804114d1 0x2abc34488e9143e 0x25440d9894f0da2 0x184c4ad8937031a) (w 0x247c46a88868d5b 0x1f744ff8a0d106a 0x31c25c83b7158a 0x63462086130d5a))) (q (q (w 0x21e2356c95b126e 0x1b8448f82a91082 0x1f743f182bd141a 0x31c3678ac50d12) (w 0x12d425b8959076e 0x634356853f0a82 0x255c620861312b6 0xfa154c9370cd2)) (q (w 0x62445d8be3053e 0xfc1548904807f 0x184c0c489631882 0xfc729894e807f) (w 0x1a544ab403f8c26 0x255474f89508553 0x140c286403f807e 0x153e2a78a8c8c27)))) (q (q (q (w 0x258a154c2a912b9 0x315c4ae85fd0d1e 0xa243ae87d51166 0x127424c80ad073a) (w 0x140c48f8a1f0f5a 0x1a2415e8b7f12be 0x2ccc34285c9120a 0x19a601f871712a6)) (q (w 0x342c09a841d163d 0x1844356c8410932 0x140c4a8866911d2 0x1c5c4a98b3316fe) (w 0x1b4c4a74611807e 0x2ccc63e8b330c22 0x19a659685a88c23 0x58206dc13b01b5))) (q (q (w 0x360434d817903d6 0x30e459941eb82ca 0x221e3b58b328e2f 0x21ac37f83a512a1) (w 0x16a42d28289015e 0xc4c18a8afb0e1a 0x22043508875104a 0x17f4308884b116a)) (q (w 0x1c5c48f82cb12c6 0x1eb44438a1f11d2 0x1eea443c717120a 0xfc44387bb85ce) (w 0x221c54c895e910f 0xf8456c4887807e 0x1c9c36f87070ac6 0xc643bd87810efa))))) (q (q (q (q (w 0xa1414480b7015e 0x220449b8a1f030a 0x247c165884b116a 0x6f40e0824b1472) (w 0x1f643c386f90ec2 0xb2c3d688b30f9e 0x25744a889050082 0x1a3c4af8a7512ae)) (q (w 0x1a740c486c70d22 0x247c308803f110e 0xfe4a788e90e2e 0x4aa1f0c6331489) (w 0xaca308c2c304d6 0x18cc583471799be 0x4dc00d472795a6 0x4dc00c477b8152))) (q (q (w 0x83c56b41378ef6 0x4dc182823902be 0xb541a48abf0566 0x1820afc31b046a) (w 0xdf41bd814904be 0x23e2107c6d5064e 0x3a8c162837d8be6 0x246c16288fe8ef7)) (q (w 0x1b44559477b8ef6 0xb4449a897703ee 0x38b448d88ff0596 0x38b23bec77b154a) (w 0x3a8c16881f71ca6 0x1dec552877d06fa 0x4a3bdc77d1772 0x260a3bec34f06a2)))) (q (q (q (w 0x17cc4c947ad8be6 0x221e2f989a09103 0x36020e7c177039d 0x1ca401f49df84be) (w 0x8fc64d86990706 0x2916295849c8707 0x2fe05f8b5d1579 0xfc2546c5f3137d)) (q (w 0x35400983c7075a 0xb6c5318d1701ae 0xdf21f8c8c901de 0x138c1be4aaf89b2) (w 0x156c2ae8012957b 0xac615885c295a7 0x1eb256cc16f045d 0x11a438d4abd957a))) (q (q (w 0x2c1e0a386d50cba 0x192455e8ab503ed 0x1b445dc4b2d8d3a 0x2af40fb8649165a) (w 0x1a6401f4b2d8d3a 0x2a0e541876896bb 0x2ffa546cb2d1519 0x23543e24bff8a26)) (q (w 0x5bc50680829873 0x2abc3d64c4184d6 0x13341be48819102 0x2af446a81f6955f) (w 0x1eb263ec6490d3a 0x5bc5344aaf955e 0x1f14020808d018e 0x9ac557888706fa)))))) (q (q (q (q (q (w 0x3a8c3bd8aa5031a 0x2a345968be31472 0x7dc44086490da2 0x31f4680869d157a) (w 0x172c2b3437d8f5a 0x192600f81648acf 0x4d23bdc72916b9 0x1eb602e84690846)) (q (w 0x1acc0468e5f0969 0x2ee2440c49d0932 0x1574631488786fa 0x2a363158ada94d3) (w 0x29bc2d186130d41 0x207640e86139552 0x24fa552c5910c25 0x20c43ee84ff16d6))) (q (q (w 0x2ad44a28943154a 0x1d243a84aa58da2 0x1f340fd8229049e 0x1d840c58d250382) (w 0x1f6455d8a130df2 0x5bc2d7839d0f9e 0x1a2448e87c5057a 0x18ac266893f11aa)) (q (w 0x2dfc4a286d10c9a 0x2a945f189030082 0x251c49c893b11ce 0x366a114ce53110e) (w 0x116c2af83230efa 0x24ac2848a651252 0x29dc16e85030ed6 0xc8e2fe803f06ce)))) (q (q (q (w 0x116e394876b1241 0x1b4c34482bd18ed 0x247419e87291242 0x29bc176845b143e) (w 0x299626b868088b7 0x2a84480845b0bb5 0x358c499445b904a 0x195c0db83de8bb7)) (q (w 0x104422c83b70b52 0x1e64494851f18b6 0x205c04a8aa911a2 0x22b443e88471022) (w 0x2994242856d0bfa 0x1ca42ed89011246 0xc4453b8c0f1266 0x24c422d85fd0d46))) (q (q (w 0x30cc06480a2836f 0x2a7c55c85111816 0x19dc2ca85930b52 0x184c1ce8489015a) (w 0x140c1768499093a 0x136449240a39552 0x248c15e8c770146 0x1ca4369868911ca)) (q (w 0xc8c50f8e45067a 0x1a8c53b8311036e 0xbb422d8c0f06ce 0x17f4456887d108e) (w 0x28e46989311202 0x184c51987f918a1 0x22b44238c83190a 0x247c34b85fd0c9a))))) (q (q (q (q (w 0x23cc05c898c836f 0xf7e374893c8647 0xf6c47282c51239 0x116e0a3801287b7) (w 0x239449384cd1245 0x184e23c8ce28bb7 0x2392374c2431c55 0x13344b24799899a)) (q (w 0x107424c4a6591d6 0x29de0308d810b06 0x28a54fc4cd11f1 0x143c6774aa580a6) (w 0x12dc4c58584955f 0x1a6a4c5cd0b1082 0x37aa0d3c357034e 0x38b412281630676))) (q (q (w 0x69c34b81ed01ce 0x17242da85b70296 0x12cc1e88013199e 0x262c29f855b0aba) (w 0x109424e864900ee 0xe5402f852b083a 0x1b14420839d197e 0x1dc0f481ea81cf)) (q (w 0x360436283cb0b6e 0x361c1ac8d310297 0x12dc09b86c51082 0x383a0d3c1651a16) (w 0x39c410a819f0336 0x1dc1a981ea842b 0xf2c2db80130296 0x29a410a85cf1a72)))) (q (q (q (w 0x12dc6c08137034e 0x372424f81650932 0x342c014868301ce 0x297470140e78d8a) (w 0x7a401f893912ee 0x127c03b8d8706b2 0x12dc1d780c7026e 0x14842bc852b1b02)) (q (w 0x1b1468588410a06 0x36ca0a5ccd515c2 0xa4403b841d1422 0x52c24c849d075e) (w 0x39c3458cd5079a 0x39e36288411a62 0x5dc03083ad01a9 0x36a411b81cd02f6))) (q (q (w 0x1ba42e1414b833e 0x52c2e781ab1b36 0x12746c282d915c2 0x15742bc8dc90026) (w 0x39c25a84b90ab6 0x127a073cd0b0052 0x52e6c28ce5075e 0x69e25a84b90aba)) (q (w 0x1dc1488dfd03d5 0x32fc1e585b7093e 0x360429685cf034e 0x1ab455982e50a56) (w 0x39e07386850d12 0x356c051c59b0145 0x1a6c0f385e90bd6 0x12dc0098253007e)))))))) (q (q (q (q (q (q (q (w 0xba41ff8e810d86 0x14ac6c0852d19ee 0x17241e685b50796 0x1f140b28499101a) (w 0x1a2415e868501ce 0x2a946ad4165815a 0x9ac43141e7807e 0x24c20f4c16f0512)) (q (w 0x38d408781e9036e 0x29343b088270d42 0x20bc3e787d90faa 0x7a65658916836f) (w 0x38b40f481b71bb5 0x273c5a689ca836f 0xbb434b81b683d3 0xdcc35a81e7036f))) (q (q (w 0x172453b81350a7e 0x17c2018dd3083a 0x32fc3598ca900ba 0x5941ce8395092e) (w 0xaf434280e7015a 0x17f405141658d12 0x140c2968977025e 0x4bc7528498825f)) (q (w 0x12cc15d8353007e 0xf342db8d890026 0xb7c53485cf1ae6 0x327c05681650ed6) (w 0x1a2415e868501ce 0x16346e98b1e825f 0x59624c849d1ae6 0x7ae6868cf71cb5)))) (q (q (q (w 0x30943228ad11671 0x14b40f5849f073a 0xabc2e781650a5e 0x1a24073876b05be) (w 0x156c00984b90d0a 0x59609784b50aba 0x5940d38d851489 0x4bc25a84b90aba)) (q (w 0x38b4051803e825f 0x19146a1830512ee 0x186c2e78c251d5e 0x34c2051cbf3015a) (w 0x34c2051c0a30b92 0x4c6c280a319d6 0x7ac2ad855d0236 0x1b1436984b50972))) (q (q (w 0x28e073849d025e 0xadc15d86830f11 0x6da0b2c55b16da 0x12740568499073a) (w 0x29ac362816503ce 0x1b4c30d84b70a7e 0x3a04046812f0806 0x39c1d7805d19ee)) (q (w 0x12640518395093a 0x29bc1b3897682cb 0xc1401f8ea71062 0x38b40e88bc30072) (w 0x5942e483370342 0x234535853f1b5e 0xce467b8e81096e 0xebc02e805f1cce))))) (q (q (q (q (w 0x12745f980a3072a 0x1b1436980290932 0x330201cc0e7025e 0x14bc25b84b502d6) (w 0x4bc01c85790a56 0x28044fb403981ce 0x189c2a58aaa811b 0x2f40028b548147)) (q (w 0xe426689a281cf 0x5961d38822825f 0x6de4a18c7b13c1 0x33920f3c30d1a35) (w 0x85625a84b90aba 0x23aa122c6db1389 0x137c479425389be 0x137c471429192fa))) (q (q (w 0x33b40978994855f 0xcde26f8c7a85d3 0xd5e2d788411261 0xd5c3ea882705d1) (w 0x261448b89af066e 0x38b42e4862111f6 0x2442174cc6d1c9e 0x34a2157c909055e)) (q (w 0x21044db42e985d2 0x26821abc98309be 0xd664c98039099a 0xd621b3c9830a1e) (w 0x137c4db83670f52 0x26b44c18357125e 0x272c48a88f9138e 0x393c2e48c6d05d2)))) (q (q (q (w 0x271c26f8cd885d3 0x13644c143579306 0x1924697835991f2 0xba430a8357136e) (w 0x192426c8d2e86af 0x18844c288fb0c2a 0x341a1b3c2e906ae 0xd9c35085030932)) (q (w 0x7c71687d5104e 0x18841748d290c2a 0x192419b436786ae 0xd9c41183a7132a) (w 0x38b431088fb130a 0xba617483570c2a 0xd5e4bd865f1339 0x26dc4a186fb1255))) (q (q (w 0x248a1b3c9a91222 0x25ec163893b1186 0x26144be89831212 0x362c3108358858f) (w 0x137c6ac43599a5e 0x22743498e8e87a3 0x4bc19b43ff8b92 0x393a097cd5906b2)) (q (w 0x18841748c6d07fe 0x336447d412f825e 0xb8c345412f825e 0x188426f8982866f) (w 0x29b4636435999b2 0x18841ac89b7025e 0xffe508801286b3 0x31ec1ac83d111f5)))))) (q (q (q (q (q (w 0x4be0978c6d14da 0x2a421acce3f093d 0x1f72147c357051e 0x1b4c3944357941a) (w 0x4d6295813487a3 0x10960568cd30d4d 0x52a09ac4690269 0x52e25a84b9027a)) (q (w 0x25aa24fca991871 0x15044dc44b3950a 0x6d44d54579935e 0x20542bc85410f8e) (w 0x125404b8a1c8af3 0xe8c1f7459b99de 0x276c3ce859b080e 0x1af41198627024a))) (q (q (w 0x293441287af0d72 0x13dc2fe86a1103e 0x166e25986b8880f 0x243c494802112ad) (w 0x9e613c8b4e8c37 0x10e427a46458b2a 0xc2c74444338866 0x29e2e380a68873)) (q (w 0x2292324c5131701 0x2e9c458465f89b6 0x8fc16581e71152 0x9b414388a5090a) (w 0x2e445241e7861a 0x231c32f88db03ce 0x29bc4008aad0a1e 0x79c39088c083cf)))) (q (q (q (w 0x197e2f58d1e83cf 0x158c341c74b1d11 0x1eac34a88c709de 0x1a9458d88870b42) (w 0x20f43b88a6f1a3e 0x124145816910e2 0xc3413681e7015a 0x29bc02641e7955a)) (q (w 0x1b6e2ea88868d5b 0x3ab45898cb316dd 0x2ab4186827d17c6 0x11cc4ca880108e6) (w 0x123c14546fb94de 0x123e5568aa902de 0x26bc2478be30ae5 0x1eac57186fb131a))) (q (q (w 0xc3413681b50b1e 0x3a246068d64891f 0x88c2c985a11816 0x2ab4186826d17ca) (w 0x181c30481e70ee2 0x2e2c4d545738be6 0x29bc186848f1322 0x1a742828800891f)) (q (w 0x243c15e8bde8e43 0x23cc191804f050e 0x2ab44c6830d04da 0x15cc35343238da6) (w 0x1bec432889b0a1e 0x1a1c537830d132a 0x123c19186d3009a 0x37c756432394de))))) (q (q (q (q (w 0xa1c514827d0f9a 0xb9c06fc30d04da 0x2ab4191848f857a 0x2002191ca6f0e42) (w 0x29bc34e832314ce 0xa1c05c88ea8647 0x1714367868d057a 0xf5c4b3804d12e6)) (q (w 0x1a74136827d05da 0x8fc5568a6f061a 0x13c48b43d78646 0x1a342e285c911f6) (w 0xc34136848f009a 0xc8c11f8aad14de 0x242a027c3d70da6 0x37e47780df0596))) (q (q (w 0x29bc026899517c6 0x13e02783d7155a 0x29bc186869d1989 0x3c2027c04f0646) (w 0x291c51f432380d6 0xc340268e351372 0x1a5444343d794de 0x15ce5378d1f091f)) (q (w 0xb2c4a08c3f121d 0x2dbc14580e70582 0x1dc4556830d04da 0x2f8c487468d890a) (w 0x1d3438f868d02de 0x25ac38386ed0da2 0x79c1c3857310b6 0x300452383d7009e)))) (q (q (q (w 0x175418686a5082a 0x1a365378d1f110e 0x1bee0b78be31221 0x32844888c3f0879) (w 0x25b436886fb16de 0x2ab418683d70d1a 0x240c16088e287af 0x1a9a21ec27d07b6)) (q (w 0x54c60585110c0e 0xcf40fa84eb03fa 0x21ec489890f1742 0x79c3b88a6f1206) (w 0x9b421e8a291476 0x2ebc3e68aad061a 0x2f8c21e8287015a 0x2ab4186826d0ed6))) (q (q (w 0x13e1eb804f16fe 0x1f3416582bf18e1 0x1b3c5568a2b120e 0x25ca027c3d7009e) (w 0x1a360278a6f009a 0x13c34482e700a5 0x13e1eb868d0da6 0x13bc2b181531805)) (q (w 0x77407489f287af 0x79c3b884eb15aa 0x7760278869113e 0x1a3644f886913b9) (w 0x1a9e53786db1a3d 0x331a36dc0cf09d5 0x347c3b8826d07ae 0xf5e537830d0d4a))))))) (q (q (q (q (q (q (w 0x13ac56a83230401 0x2d43d580f1024a 0x347c3b8826d091a 0x29bc5b9830d0d4a) (w 0x1d340738e890a1e 0x1bb4383872b0e3e 0x1dc413683870446 0x347c20a802303ce)) (q (w 0x29bc18686a5021a 0x1754556830d0516 0x9b45378d1f110e 0x227c4358a72816b) (w 0x1eac05a82cf015e 0x8c5b7804f03ce 0x1a940868d1f082a 0x9b4186828b14de))) (q (q (w 0xe1c37640b5955a 0x347c20a81e70e3e 0x39e537830d0d4a 0x2f2100c4ef0725) (w 0x123404c80e701c6 0x4340118b6f016a 0xc341458a6f0d4a 0x75205acaad04da)) (q (w 0xe040a380130052 0x221a05ec2610efa 0x347c2f5866b0c76 0x38e23386d514de) (w 0x22244c687191825 0xb3c26d8bf50d02 0x2ab434e826d163a 0x1a9420a802503ce)))) (q (q (q (w 0x29bc68f8209061a 0x171c46740e7816a 0xcfc2d0803710f6 0x27fc1a0802b0e32) (w 0x1a0428f88171826 0x2ab413682cf17ea 0x1054012804f03ce 0x347c104830d0d4a)) (q (w 0x1c0a086c0b514de 0x23cc0eac51307ae 0x39c242810d10ee 0x1a9420a8209091e) (w 0x79c537830d1a3e 0x39e21480b5004a 0x5bc33882611231 0x1c640ee89c90c4a))) (q (q (w 0x82424789b10a26 0x347c35285eb082a 0x940f38a6f061a 0x227c214807f016a) (w 0x38c2b680e7009e 0x3a72071c6d508ce 0x5bc05a40e7814e 0x3a242898b2083bb)) (q (w 0x158c605874b0e06 0x7d42c787ab164a 0x261c4e1817102d2 0x26c40ee89190b8e) (w 0xc34136889f01ce 0x79c3b88a6f1552 0x39e05a8025009e 0x147c381806907ad))))) (q (q (q (q (w 0xb3c26d8bf5021a 0x940f38aad04da 0x82418686a5082a 0x1a605a8a6f1a3e) (w 0x105401281e703a9 0x347c104830d0d4a 0x23ca086c0b514de 0x21dc471810d014e)) (q (w 0x39c6fc804f00d2 0x37e2034c56d155a 0x1a9c74440a7955a 0x147c08684ef0006) (w 0x1dc45568287091a 0x824383874d0ada 0x347c20a85a10f56 0x94537830d0d4a))) (q (q (w 0xe13681e7016a 0xaf473d80bd196d 0xa073c6d504fa 0x1a9405380e707ce) (w 0x38c5568a6f061a 0x11fc078400380d2 0x168439586e70f56 0x181c01286ed0e06)) (q (w 0xa40e88c8d023e 0x1b540b185eb19c2 0x109448c8261113e 0xcf4275815303fa) (w 0x265c3b8894b1742 0x2fd437282870172 0x1a40018aad11fa 0x79c02780b501c6)))) (q (q (q (w 0x29e537830d04da 0x2f636a82db0179 0x2f44a582c1014d 0x23f403480e31232) (w 0x2d40b7804f0006 0x2c6c1008e888007 0x16843d581f702d2 0x26ec60087070e9a)) (q (w 0x940f3877104da 0x1a9420a80b50412 0x1a740018d1f061a 0x147a034ca6f009e) (w 0x9b41678bf509c2 0x82401281e7155a 0xc343528415016a 0x23cc053ca6f1a3e))) (q (q (w 0x1a743528505090a 0x43205eca6f061a 0x15cc05e8a471126 0x29bc186800300d2) (w 0x43426d80a68007 0xc4e6889b11f6 0x1b6a001c6ad009e 0x284078806b024a)) (q (w 0x1dc41368b1b1d12 0x1c1c3a686ed0e56 0x1a9420a81e7004a 0x29bc68f8209061a) (w 0x2db42de4069816a 0x286277806880d7 0x29e027800312e9 0x13ac56a81530141)))))) (q (q (q (q (q (w 0xc3435280b50ee2 0x1437e40a194de 0xd04441810d00d2 0x168439587ab0142) (w 0x79c3b8826d0dda 0x105405a8209004a 0xc68f830d0d4a 0xb3c475406994de)) (q (w 0x2ab403483e70143 0x29bc18680030d4a 0xb8456b4003814e 0x16043128e2480d3) (w 0x1dc24e40a7828e 0x2f659f8a14816b 0xada071cb410499 0x22f2073c5c31b6a))) (q (q (w 0x237a078c8a509c6 0x1cfc3fd81450d1e 0x236c2e288d71492 0x2292086c1b301e2) (w 0x22e20a2c8cb09be 0x22f408681451082 0x22d2086c0f111b6 0x1b4c45c41d58d2e)) (q (w 0x77608682bd0d12 0x236c0fac2d11149 0x231a0eec10d03ba 0x1fe453785b30d2a) (w 0x235c45e85fd1652 0x232c0fa88db0b8a 0x43404488df03ba 0x1bd4251410d8d1e)))) (q (q (q (w 0x7f646d82cd03bb 0x8063408a4118e5 0x6ea104c10d0409 0xa1e0b78089010a) (w 0xa1c39e81e703a9 0x1a3c46f82090306 0x1df415941d5915a 0xafc0c188b10832)) (q (w 0x128c0dd88b9057a 0x22404287fb0e7e 0x195c456816f021a 0x22c0ea88d70bfa) (w 0x6ee34788df0112 0x22e419b80f111b5 0x194a086c10d0376 0x4bc044808b0bda))) (q (q (w 0x11c03188610c9a 0x124033804b00ca 0x21040a288bc8377 0x51607888db1172) (w 0x194c0eac7e50ff5 0x22404588d7025e 0x194023806310c2 0x43402480670096)) (q (w 0x21842f988b91532 0x12c032804700c6 0x514456804900ce 0x7540dd408b821a) (w 0x194023806310c2 0x22b402480670096 0x62446b810d028a 0x22b40fe808b11be))))) (q (q (q (q (w 0xf2c10a408b828a 0x5163688686821b 0x22e20ddc0e51149 0x133445241d591aa) (w 0x79c4c088c483cf 0x289c4f282a7018e 0x21445e81bf0e76 0x22b413582bf0112)) (q (w 0x233c72988b1031a 0x19c023804b0116 0x75403180650092 0x6d446741d59172) (w 0x11c025808b03cf 0x18c032804900ce 0xf620eac1d511ae 0x14c530405980b2))) (q (q (w 0x60c4588059115a 0x6cc2c78ac316c2 0x1fdc52687fb16ae 0x62446b86230caa) (w 0x22c46781d511be 0x12403380470096 0x236a02cc06300ca 0x38520eac05903ba)) (q (w 0x31c0dd41dd8652 0x1c944458183056e 0x31cc39d8743144e 0xb540ee80ad02c6) (w 0x22c4042808715ea 0x233c34988b51892 0x218402c88db0116 0x18c0ea88ad0d1e)))) (q (q (q (w 0x19c0258065008e 0x29ea0ddc8b90092 0xadc06380e5015a 0x22d407f88ad0566) (w 0x8040b180870fe6 0x22c40c188190e4a 0x205c53e81bf031a 0x236c0dd88df0d02)) (q (w 0x233c044808500b2 0x19c023804b0116 0x229403180650092 0x21c16a8a48810f) (w 0x6fc0c688b10366 0x236c340881714fa 0x233c044808500b2 0x19c023804b0116))) (q (q (w 0x22e403180650092 0x16602c88db03ea 0x2160cf8ba31c1d 0x31da043c52b02ad) (w 0x119c00940898006 0xdfc33981470117 0x1eec45c40ff8daa 0x16445480f111b6)) (q (w 0x7561738a588377 0x16445480f111b6 0x12c0dd81e683eb 0x1940248067008e) (w 0x2f8c46b404780c6 0x22a407888db008e 0x22e40fa88df00b2 0x278413b86b8808f))))))))) (q (q (q (q (q (q (q (q (w 0x1ff422086728093 0x26bc0c489b08097 0x18e0d1863c80b3 0x21ec60a82cb10ed) (w 0x19e0da88a080cb 0x6d445086c71105 0x226c368888281e3 0x138c43b40f181e2)) (q (w 0x224c27088768377 0x227c44d86d503cf 0x19a0fac88301e2 0x79c0fa88830d9a) (w 0x2212033c0f1113e 0x3c644f887709c6 0x58c01f87411105 0xb1415381bd04e6))) (q (q (w 0x1be401a80310066 0xc607888770dc2 0x21ec0188ab310fd 0x21f401b87e300ce) (w 0x19c43e8d1301e2 0x19c344403181e2 0xb7c736403381e2 0x1b840788033057a)) (q (w 0x19401880370fc6 0xdc3f186f90062 0x1b4c44140318b1e 0xd626f88928067) (w 0xce44288770066 0x222455a80390069 0x2254019888509b2 0x21da018c8770062)))) (q (q (q (w 0x2214018888d099a 0xce52a8e968063 0x227a01ac50d1045 0xc644280310376) (w 0x245201bc55b1a71 0x2d2c20340658d2e 0x1a8440f8a4d0f0e 0x143c23985fd0bfe)) (q (w 0x325a033c0470062 0x1eac5d0830303fe 0x1bc04e809b0e9a 0x2244095843b0e46) (w 0x27842b2833d183e 0x11c018877104e6 0xc1409b84b88137 0x270c404894a81e3))) (q (q (w 0x33d44b8413792c2 0x79e74189608377 0x7d624c87ad075d 0x36e15b80db0565) (w 0x7f62f4841b0b31 0x7fe48981b5122d 0x1bfa100c047166d 0x11c4f84209808e)) (q (w 0x9de0238702842b 0x1c1a02ac04700a9 0x11c3764287808e 0xc4023806e8567) (w 0xc4023870480df 0xc402386ee85bf 0x11c018870a8647 0xc4023870e866f))))) (q (q (q (q (w 0xc402389da8727 0xf9e01886de87af 0x30b2203c0310dcd 0x1b8a20ac031008e) (w 0xc400544198062 0x109601886ea8017 0x10a601880470e45 0x1c6221dc0470a3d)) (q (w 0x32b2220c0470062 0x1faa246c031008e 0x2872247c0470062 0x11c19844a38062) (w 0xf8e02383e28663 0x30ca248c0310921 0x158a266c031008e 0x11c5dd44eb8062))) (q (q (w 0x11c69f451f8062 0xc404a45638062 0x11c59e4095808e 0xc443545738062) (w 0xc40238c0a8b33 0x11c018802e8b43 0x11c0188552805f 0x56601881588aa7)) (q (w 0x28ca2ffc04717a9 0xc40e44623808e 0xc413d41c9808e 0x18f60238c2084f7) (w 0x5ca293c0470a4d 0x11c1064173808e 0x11c0188e50841b 0x30e02380c28ca7)))) (q (q (q (w 0x195601880470e5d 0x1e7a339c04717f9 0x692343c031008e 0xd1a0d2c0470062) (w 0x20a1a3c031008e 0xc41d040838062 0xc410f43a1808e 0xc4620421f808e)) (q (w 0xc402380108d4f 0xc60238dd68023 0x110a023c0470d19 0x822172c5cb05ca) (w 0xf9c1044443866e 0x13d42b280c28b97 0x1efc412883309ee 0x23c426f897a8187))) (q (q (w 0x13ac28582768d1b 0x2722356c4fd09f2 0x12b468446db9616 0x221c35044ad902a) (w 0x1b8e087843a8dbf 0x1b6a372c17700d1 0x347c4a846db825e 0x353400946e79246)) (q (w 0x307a375caed0502 0x2782376c4b9018e 0x1c7413b46ef949e 0x12dc08e816a8deb) (w 0x1bee3ce83d6823b 0x12f435a85351191 0x77c2d044bd8652 0xa660bb82988dfb)))))) (q (q (q (q (q (w 0x134a29dc05f0a75 0x32fc0a5408d811a 0x1b3c559414b8846 0x12e409f8d468847) (w 0x4fe25b8a2d14fe 0xf9a269c4c91bc9 0x16d462a46ff83be 0x347441547039796)) (q (w 0x96e52d825a8e0b 0x27da383ca5b1d19 0x1cdc0ca470b858a 0x13644be470f8726) (w 0x1c866bf86ba8e33 0x25aa38cc71911e5 0x172414889a914da 0x26a2391ce5d1356))) (q (q (w 0x26cc362803b1336 0x1c6638c898d0e46 0x1c6638c86d112d5 0x1c6434482e712d5) (w 0x1c8e31383d68e33 0x1e6c0f0800907d9 0x92421582090e8e 0x3a5429e8409062a)) (q (w 0x286c3dc88af17ce 0x2aa450988270ff2 0x22cc64387cf0faa 0x1c64487885b0c42) (w 0x92634989b305da 0x25040c182dd0fe5 0x2dfc4d58c2f1116 0x26bc2d787cf144e)))) (q (q (q (w 0x243c14889a90492 0x25ac34989b30e32 0x21044b54249935a 0x26a412489290e5f) (w 0x26aa124c6970522 0x1824041473b96fe 0xafc1428b7d155a 0x295a041c16f04d6)) (q (w 0x1c6430d473f8c52 0xa444d4872f0492 0x20c2ef461b8c9a 0x1c6448782911352) (w 0x186c02c89b3061a 0x1cec124803f0cfe 0x186c4d782911352 0x164420892880b3))) (q (q (w 0x1664b582911352 0x1ec2124c69712a9 0x13ac3d5429182de 0x281c2d445df84ee) (w 0xb34148461b8d02 0x268426788f88523 0x2ec2166ce07195e 0x12c2dd44cf878e)) (q (w 0x2682025c2610b8e 0x2dea33fc9b70a86 0x109459a47198d2a 0x24442a1890c884b) (w 0x1cbe3a483d68a87 0x19fc0978d230ca1 0x1cee6fa86bf05c6 0xde41f683070bc1))))) (q (q (q (q (w 0x35d428e81310be2 0x1afc1718b7b09ce 0x20141c28df519f2 0x1e741ec8a7f0352) (w 0x124627848d0676 0x91c3fc883119f2 0x1ca4171873b15be 0x164409785fd0d7e)) (q (w 0x37dc5bd81c70cfe 0x2dec5ae8df5036a 0x1dec5f181c28093 0x4c65bd87190d7e) (w 0x30ba024c7190091 0x150c6fb82290752 0x1243688b47028a 0x19fc35f813105c6))) (q (q (w 0xe0c5bd41318e32 0x1a12024c0490262 0x2012098c6891516 0x6ba1bcc0d919ca) (w 0x1a5c4b1415b82b6 0x6b611c81ac835f 0x8e62c7835716c1 0x38c401c84df1379)) (q (w 0x169a1abc8ff1312 0x4f41bc43838756 0xf621bcc4b50972 0x4421d4cdb716da) (w 0x385c19380610426 0x4c06a8449075a 0x1a2c51c8d9b1686 0xea425a8e4b05ba)))) (q (q (q (w 0x190c700411181ae 0x4441a782b11b72 0x35c0a683a9096a 0x35e16e8039027e) (w 0x4464bb8a9906ad 0x4fe55883370f49 0x2fc44de876b12ed 0x84e0a5849e829b)) (q (w 0xd5c088888112ee 0x33cc4c48e13029a 0x2d3c27887b88223 0xe45c7414d9426) (w 0x6241abc8eb12ca 0xea647589650efe 0x260c1368bdd1aa9 0x1b1426c89851246))) (q (q (w 0x16423981890d1e 0x9b46ea43ab8d22 0x239447c88fb00f6 0x1a3c0c484730756) (w 0x1b0203dc69100b2 0x16943e78a4d029a 0x1a2470282e71d5a 0x2f4c13685910ed6)) (q (w 0x1ec4ca89251326 0x1a3c097803f0d8a 0x1ee34880590312 0x24340b788991165) (w 0x2f1a1d5c9a11346 0xf662068d4b067a 0x15241ec8591153d 0x62409783ab08f2))))))) (q (q (q (q (q (q (w 0xb9c05682c70506 0x287c24e839d057a 0x14b43b584990d12 0x1b140c4807b0072) (w 0x1a4402c868f007e 0x4441d4807b9082 0x4421d4c1110d26 0x107413443ab8d26)) (q (w 0xc4422040918122 0xf66242840484d3 0x1b7a008cb490021 0x1a5c443440d8d2e) (w 0x4bc5c186de8893 0x13c62e78ae0893f 0x13dc0928437068d 0xd1a21bc23309ea))) (q (q (w 0x8cc69084f7024a 0x150452687870d7a 0x1af421b86b88a3b 0x12ea21bca4d0f0e) (w 0x8c24a45438562 0x1a5c24f467f804e 0x24fc0b782568d8b 0x19c2a488f1121a)) (q (w 0x11cc3d7870d0cfe 0x12142618a8f0a1e 0xfa12bc0590a1e 0x353c49144c380a6) (w 0xf645bf823e8cff 0x163c2fc4719890a 0x1d0e1ec873b96fe 0x17e4566848f16c1)))) (q (q (q (w 0x27fc370812b089e 0x1c4433e88330f9e 0x36441358713169e 0x2dfc33f848516e6) (w 0x33b45c5820b0e86 0x2f8c38c805908e6 0x19fa227c9ef07b2 0x12143898d9104d6)) (q (w 0x113c412873b08e6 0x113e38c805907b2 0x113c1ed843d1201 0x128a227c9ef17c6) (w 0x32c406c84910126 0x20ec57d84b70686 0x9ac412853f072e 0x1b7c24f82e90de2))) (q (q (w 0x43434b88871b22 0x29b43618d8b0b9e 0x16412b84730a1e 0x19fc029803f0d32) (w 0x27bc369869d090a 0x1b4c5ee844f07b2 0x27ba049c3d913de 0x24e04983d90ed6)) (q (w 0x2d3c37b859f0929 0x36614487570ebe 0x4366a88d9d0609 0xf64049884113dd) (w 0x34c212bc9670127 0x1a9a174c69d1456 0x95432680830626 0x24e41748907057e))))) (q (q (q (q (w 0x822041c96f04ae 0x34941f383e503f6 0x3944b880af142e 0x4a4090869700b2) (w 0xee41a3803f18b6 0x1f341468969076e 0x15bc2d68bbd0382 0x1be43b088b707c2)) (q (w 0x1f645138a130e4a 0x21345b887cf0fae 0xaf40b7858f053a 0x241c60880410d12) (w 0x3963678c3f12ca 0x1f740e083e102b1 0x13c19f83410e7a 0x221c3048697007e))) (q (q (w 0xaf40b7858f0c9a 0x241c60880410d12 0x4863678c3f12ca 0x14e44b886971cdd) (w 0x9f409080e50c56 0xaf461f890702de 0x2b52072c6cf0d12 0x1dbc5a78187082a)) (q (w 0x1d5c0de83e1177a 0x9b43e6873d0fba 0x1a5c02c803f009e 0xaf40b7858f0d2a) (w 0x25a2027c6cf0d12 0x22dc3ac853f00ea 0x1f3c5268a270d82 0x13c4b881bb0c56)))) (q (q (q (w 0x25940b7804101ca 0x1b3c61f8c11120e 0x34c4041896f109a 0x94c4b6404f8d3a) (w 0x25b203ac965009e 0x137c47340839be6 0x349c0c2809a81cb 0x203c4f28a4d1022)) (q (w 0x4a662a8b928243 0x11a4233877d041d 0x1bc3aa41bb85aa 0x95661d830484a7) (w 0x24ea12bca2f09d5 0x1ca449b40e581ca 0xea426a8942851b 0xee649e88e70126))) (q (q (w 0xea4515869d0e65 0x168a227c0e51286 0x1a5c0e3448f873e 0x1724536893889ab) (w 0xf449e459f889e 0x113c2e4864d0b3a 0x167c2b3403d8b3e 0x250c6f8803d1292)) (q (w 0x236201ec8e70b3e 0xf42e28a311532 0x250c01c8dde889f 0x113c473893b01ca) (w 0x84c44040e58772 0x24ec1dc8b910427 0x3944a2869d109e 0x1a4c14640e59272)))))) (q (q (q (q (q (w 0x253401e8939113a 0xa0201ec0e50752 0xdec52f8ce10266 0x105c46440e584c2) (w 0x18e4337428d84c2 0x113e02e85148773 0x7ca28ac34f06fd 0xa8a0f9c3051b3a)) (q (w 0xe4a0a8c15104ea 0x1c9c0d2427590a2 0xcdc293459d8b1e 0x37fc73a45279692) (w 0x2324130837b0efa 0xa4e149849c8b3f 0x345c2e7ca790169 0x55c2c1859f06ca))) (q (q (w 0x232429581bb0daa 0x23cc271897c82af 0x57a02cc0591362 0x181c10a415f8d2e) (w 0x984170837a86cb 0xd2e1a5834c8b3f 0x4a435a8589154d 0x4b41a3434d8daa)) (q (w 0x30bc5fd8bc90b13 0x17e631685970e4e 0x1c1a315c26b1121 0x1eaa316c6d5180e) (w 0x2bbc151447d88fa 0xf3e1e683ce8cff 0x33ea353c57313c1 0x1b0e0d187df0efa)))) (q (q (q (w 0x1c22203c271080d 0x1421446e18016 0x1654982730136 0x6540aa8009162d) (w 0xcc4138847c82ab 0x10a610a8cf08663 0xf961f583e50b95 0x38621f5c03f12c1)) (q (w 0x60c5e08995028a 0xb743f985051332 0x264c34c89670ed6 0x1a5c34981110126) (w 0x4440498adc88fb 0x172e4f585ae8a0b 0x20ba37bcb7f0071 0x1a8c1ce83070cd2))) (q (q (w 0x140c57d8a6f0932 0x329c24f88331062 0x25a409788870a92 0x1dac5d38b7f0dee) (w 0x1a7427888d28cd3 0x1dac34b8669009e 0x207413144f188fa 0x24b4497892311ca)) (q (w 0x13c44384f10846 0x1643348b890ed6 0x19a4174869708fa 0x11f43b580590d2e) (w 0x1edc0af823a84c7 0x57e131869d05b2 0x8ee2848541093d 0x98c02c869712da))))) (q (q (q (q (w 0xba619c81f285b3 0x11f424c88130a76 0xebc02f82e88673 0x16f40d480f50672) (w 0x3d62e287f10dd6 0xd4c15683cf0025 0xab62e2868b06aa 0x18fc61185b919d5)) (q (w 0x171415680f50502 0xab65e7896c81eb 0x14244b48479086d 0xbb407a86bf12da) (w 0xab440f82d9053a 0x98c224815f0d3a 0x127207ac69700b2 0xc1c12380f11916))) (q (q (w 0x19444ce81d90a06 0x329c5a686a11c6a 0x293450988270ff2 0x2b1c3e787d51552) (w 0x16dc11d89b9136e 0x51434b812f0d16 0x316416e83490fe6 0x11f4224815f01ea)) (q (w 0xed2078c26300b2 0x1afc35c842d1c16 0x20c453782ac81eb 0x3d6443805901ea) (w 0x221c4db881d1369 0x374447b415f9712 0x2c4440f8a4d1792 0xed216cc0590a12)))) (q (q (q (w 0x1ae416c88f909be 0x1644438da51062 0x1a5c07a815f0a82 0x98c078805908fa) (w 0x205428486c481eb 0x98c34e80590af2 0x1a5c11440f181e2 0x3d423e829d01e2)) (q (w 0x2052078c6990756 0x106c2f440f5946e 0x11142c2415f884e 0x10fc4b4422988a2) (w 0x17bc1d54263854e 0x1a5c4c9869900b2 0xb664bc898f132a 0x16440a6c14d0f9d))) (q (q (w 0x9ac45982dd8b96 0xb641d48841124a 0x264c34c8059132a 0xf41b8890b0d2e) (w 0x1d4c60c42d981e2 0xa1412b831305d3 0x37437c8761030a 0x3ab445185af0fb2)) (q (w 0x1a6402c88870b22 0x44432686971326 0x249415f826b0312 0x23bc020803d1936) (w 0x25e41b8890b05b2 0xeaa06ec96701e2 0x37606e82bf8126 0x23e216cc3671339)))))))) (q (q (q (q (q (q (w 0x11e426487130b22 0xce6135805912d2 0xce619c8e851339 0xa7c4108b5b1a22) (w 0x16444382ad104a 0x1a5c078803d0222 0xedc19c84b086cf 0x17244b484790b7e)) (q (w 0x60c41287b50d7e 0x16444382ad06ce 0xf434981110d2e 0x1a5c0e3882101e2) (w 0x7cc02f83ae838f 0x3c4323835d033a 0xce65bf85c90d2e 0x172419c80810219))) (q (q (w 0x98c0668b98821b 0x191c1db81830962 0x1f603f807d1a6e 0xe542dd82290895) (w 0x152403e8d73021a 0x12645f9896908f2 0xa7c2e4803d093a 0x20cc3da8b5b00b2)) (q (w 0x1a8c18386df0a06 0x29bc3498111110e 0x4bc26a859b1062 0x71c34b80dd16fe) (w 0x159c36e407d81e2 0x37437b85c90d0a 0x33443dd869300fa 0x20c44438da480fb)))) (q (q (q (w 0x28c434b85411d4e 0x162066c6930222 0x25b4066810d8d32 0x71e54b8110819b) (w 0x12dc3f080790609 0x1aec29f8b7b0676 0x28dc4db81c70d72 0x4bc34c805906fa)) (q (w 0x1d0418d82e3028a 0x4440788697019a 0x37437b80798d26 0x152403c884112d2) (w 0x25cc6288622819b 0x14442898907109a 0x9f4176849f0d46 0x29bc03e812f0222))) (q (q (w 0x3a9c41a88d11062 0x1e44208b7f019a 0x221c08686970d26 0x1e634b86930222) (w 0xe7448a80cb0935 0x1a84281882f0ca6 0x2bec3868a6f1962 0x9ac24288331062)) (q (w 0x268c0a688b28197 0x329c63589a1121a 0x16413580cb0d72 0x33621e80cb8506) (w 0x32c06683db1201 0x3c401e86f7058e 0xea42b6807900fa 0x1a5c06e8b7f025e))))) (q (q (q (q (w 0x9ac16e40cb8d32 0x26e44958911158e 0x1a4c088823b136e 0x1e403e80f1007a) (w 0x32e08686970196 0x32c2e2807d11b1 0x32c54c80f100f2 0x1a5c44383aa80f3)) (q (w 0x28dc495407980f2 0x1e434b80751ade 0xafc1b8896680fb 0x33651580388197) (w 0x2f8c45d807d0219 0x1a5c01d8111110e 0x3d203ec0cb019a 0x4bc088888700f2))) (q (q (w 0x70c02c80dd8d2e 0xec066807d0d2e 0x374086407d8196 0x24c56e80390197) (w 0x33634980790222 0x33403c80f10425 0x2104329892481bb 0x2d844b3898f0fba)) (q (w 0x264c4c8890b146e 0x1a6444b898d10a6 0x3c403e8b89007a 0x444443809300f2) (w 0x1f634b80cd0312 0x1e44b740dd81ba 0x20744b840f581ba 0x221c03c8b8901ea)))) (q (q (q (w 0x1a5c06681890222 0x78203ec0dd00fa 0x1a4c06540cd8e5e 0x37653289688197) (w 0x23542ed40f580fa 0x32e065807d01ea 0x6345b485490219 0x24bc4968d6d1202)) (q (w 0x3c401e8841124e 0x32c03e80790d2e 0x1642a4856081eb 0xf4483818d0d32) (w 0x1f44b480f10d2e 0x51607a807912de 0x1a7403c82e51a61 0x32c1d480f51242))) (q (q (w 0x1f42be40cb828a 0x34ea07ac3a90126 0x1c444ff8e27185e 0x9ac03e86971712) (w 0x1e406580f1007a 0x243471b8238828b 0x3c401e814508f2 0x32c07a807d0d2e)) (q (w 0x221c45140f580b2 0x267c48984791712 0x1a5c01e805901ea 0xea406580f100fa) (w 0x1b4c5ee869900f2 0x32c03c83a9009e 0x1d45f184ac81eb 0x1f403c86970d3a)))))) (q (q (q (q (w 0x25a203ac0f50196 0x1d408881d50106 0x23d203ac0f500fa 0x24442cb897f147a) (w 0x1a5c4ce89b5136e 0x32c135807d00f2 0x1d407a80f1007a 0x2a32041c4c900eb)) (q (w 0x20c47c88ed0b2e 0x1e472c80750d2e 0x1f403a868d00ea 0x22040a587c480eb) (w 0x634541870a80f3 0x9cc47589070b1e 0xedc4b78075007e 0xcf4440852b034e))) (q (q (w 0x2dfc03a803f053a 0x1a5402c407d9456 0x2dfc02789208107 0x25a2027c3570752) (w 0x9cc1528c1f18ce 0x32e03a803f007a 0x21bc29f800d0965 0x1f40658b5b1066)) (q (w 0x13c211803d10f2 0x28ac3428689057a 0xfc1ab8b7f0d9e 0xea4049896700ea) (w 0x3ac17f404f84ce 0x32e269868c80fb 0x2dea078c0031061 0x3d602481110d22)))) (q (q (w 0x13e20a2c69100b1 0xbea0a5c6ad0a0e 0x9cc0ec8b091bd2 0x53603a803f007a) (w 0x1ca20c4c5a10295 0x260a01dc1110076 0x369456f80590d2a 0xaf400189f8834f)) (q (w 0x23b450f8923067a 0x1b4c420803d0d12 0x134c4bf83a90ed6 0x70e0278075007e) (w 0x23b419e82c10111 0x210401e8a1f1246 0x1d401f83a90ed6 0x2260e1897b009e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,229256563482677),(2,567654464948745912604771971550828539658264),(3,123156577083445),(5,1842008533760098308),(6,1049465171914481850),(7,32644612943664154335805460),(8,945820345710614876698974838814),(9,13825851550),(10,1062978718233084015),(11,8560068465856640999560),(12,981874339568910491),(13,981891931754954907),(15,129758010237125),(16,131945355190313),(20,137),(21,1116927346164015145),(22,12080996517),(23,115456548321307236879417374),(24,237712598388891333078536126468),(25,76472860116367493561753769),(26,1603402427918024811),(27,127008694264015),(28,1121528263711842517),(29,75263897380746717958209595),(30,16711598134),(31,16711630906),(33,12396644407632502292552),(34,105563922088092),(35,614054530138126393590352691218),(36,1121519466879885407),(37,77380144857963515126227113),(38,1711436585461309493),(39,2040000),(41,131952670105653),(42,1842014031989407748),(43,1753209),(44,1785946),(48,13691617436),(49,1044962119425368233),(50,102815612354600),(51,4612194976868434878468),(52,869297544567791780),(53,71939646596770361905701022),(55,222656339492894),(56,15704465514),(57,120960573808661),(58,2039995),(59,959373385405841557),(60,1035946126090879156),(61,1139547610023469242),(62,94904034426425971558400031),(65,1925210),(66,68010010277526237934272670),(67,8892344070555909496992),(68,16711950408),(69,1085491219281592478),(70,279806791444479166608707043369),(71,11437526317883642535977),(72,77380107905922523425407125),(73,16711131221),(74,13909408043658937589764),(77,8458710684607684723173633831485464),(79,10404224894390134603803),(80,105561236906037),(81,544997683426353208),(82,7822248249101363986583),(83,596758434229893701691321483425),(84,106663500800151),(85,873787398487720084),(88,77380144857966262831554733),(90,990909029030469794),(93,16912449657),(94,13209003792540432826438),(95,3579060195906585813017),(97,8518921546956674294852568243142660),(98,116559172567189),(101,1753185),(102,23576193511987594215571486),(103,1342130966160039973),(104,83419239239165634297397269),(105,12886392953),(106,968380584794800279),(107,616566683636660407734885605557),(108,2211010453457959771250509704626196),(109,963871487609323683),(110,1753280),(111,93095110286487161814868021),(113,14094681628726513729576),(114,42540184510209612748996195609388425385),(115,71032915189935411398230174),(119,106115154436265),(120,210564865810485),(121,15237474504785585840163),(122,136904231796831),(123,14093794414105383624759),(124,76473450340096064073752635),(127,4888650044064751854962995279298734),(130,72846082585455016682102953),(131,37782326334113491792052244),(134,1531994),(136,16913473660),(137,102265185853589),(139,633901471185425953764293410992),(140,77379517592082922199253168),(142,72543851211628248382734485),(144,113944431604402645790695448),(145,4612100382032457539620),(148,76473450493249244509110465),(149,14094708618988599263263),(151,136905305702511),(152,1153058409912516801),(154,77380144799406823090684060),(155,74961887156150509528399954),(156,873803341943267476),(159,115456548208702953215082526),(162,2072666),(165,7017953911644213732114844082192388),(166,777501607092711397077351202878),(168,107605835413450544845873187),(170,4036884102509738602490587085209888001314062375),(171,596755108872088886688158752937),(172,4132421980222996709406),(173,1035923583082487973),(174,102266259726501),(175,1071985918763180202),(178,1603340848153141321),(181,98966516719765),(185,188182603630526434778720468996),(186,105016045346974),(190,72846488364281742715338916),(191,39216972425023949205077171292744253602),(192,98967590576290),(196,470966914614799556340997362478123650924548),(202,10846928735012546469922),(203,10847144907794660253730),(204,10847144912193109418018),(210,69293758047160185673788709002958569476),(211,126037305911864475857461320),(214,100067035119783),(215,138554236698682),(216,126456052408487),(218,8389533799),(219,115461271264317937090822203),(221,8892344068356080853173),(225,16710819912),(228,940872212367771638941302087684),(231,596756921522908011636685324451),(237,9445818456959310553295),(238,1139516820879220900),(243,1116994974384062515),(244,13356577748428912558122),(245,968382783616680085),(247,1058459173606678686),(249,4746658321255195987923600290365594),(250,77380144799410671918268608),(251,1135043461243666541),(254,8781713157805254959274),(255,1080990365681426472),(256,255039224581425708654999519236),(258,1085496718383702182),(260,1747438439814627332),(262,51177793126404014208789262432135839748),(263,72846082585455016682127541),(266,1769956437951479812),(267,9445800424966601416864),(268,837768494858059833),(269,130305819451548),(270,136353669906501),(271,264946674236686412472698241028),(273,229253677752355),(275,10920972421984172711972),(279,14094645568593279131684),(280,136355146301539),(281,25636356143),(282,869297544702107805),(287,136904634491092),(290,1135039062928752751),(292,129206978265146),(294,1369121227842879528),(295,1369155862660497452),(296,1369155862660481064),(297,167680758104094),(298,7896062250843532247191),(299,1788045606406217762),(301,626468994028900554141009780900),(306,8302034753246813757629),(308,309508586679016413513128443908),(314,30830486299436118354182174),(315,1783467236833591300),(316,1860040527677186083),(317,1022656044101626310457158811652),(320,132507192058014),(321,117659824365620),(323,1823999633479925764),(326,596758131887785350791488250025),(327,1835222),(328,544964695325745172),(329,990909028694925477),(332,824258248953847956),(333,948299853193923863182257569851),(335,105565331554361),(336,1677910021),(338,6288116494234482923782149209735209),(340,102261695660090),(342,14020534407897295978587),(343,15033761832),(344,8781690619464139595927),(345,1805985234970443780),(348,7932973756138441334953),(358,8855491115349254373432),(364,4746638510286443924781748821303392),(367,220457316237342),(372,980537975756995558561114521608),(377,1715972625379713127),(395,1085496718316200105),(400,869297544567824553),(401,224855362748446),(403,112163139592373),(405,1139543211641413805),(407,139101912670389),(408,69288098611140460453352136186829979652),(409,923343489412317364),(411,213860246470686),(419,2877975834164675854366),(421,113262651236539),(422,626470506440697811568388743356),(428,121510330646676),(431,113812272791734),(432,9445818463005819003055),(433,117660227412026),(434,14499703851815465615364),(436,138552827412601),(438,14094348402495188680798),(439,16644751572),(442,1062977619862659244),(443,1035896640953155644),(444,7932991765588611604648),(449,881511234578519723293373120548),(451,208915598319661),(452,3320792278522405650501),(457,217708537167902),(459,563010433809350718),(464,973128469260990032959909281796),(468,16711950460),(471,13691822274),(472,195724143591492),(473,7121267470700773654676),(476,72846488553457669969150128),(477,1135029165176619094),(478,1927594522087743541),(479,138554371817629),(480,1612345298024849487),(481,12027664488512367419458),(482,104575662488404121520398365),(488,9482747956308877836347),(489,1873598612337680487),(491,215509513912350),(492,1835093),(495,107602220184906511168380982),(496,1612345298024783945),(497,1765463285496799278),(498,264946674236677399775751061508),(499,1751936541212688388),(501,12483231802),(504,64987621986560912378994857),(511,8560329694975859384478),(514,1835220),(515,14647012061241271402500),(518,208919759659100),(522,225330175238654026754770034692),(523,8892389116999288594608),(524,1769950939722170372),(528,9445818464106941358256),(530,252559716987521837669936152580),(532,277323052425806766473933455364),(536,15827743316089871400992),(537,12765561280206010441799),(540,52178243255080958149180773441946755098),(541,237712598388891330329757057028),(544,23576857671343687828996100),(545,23576857594774246886965252),(547,9298280541413795692713),(551,9445813953359347622045),(554,1153045214429700177),(557,1013423178809458849),(559,1139534415682609309),(560,12396716465226540220488),(565,123159329751244),(566,131956429430988),(567,52178243255081260602010120081843200026),(570,59152836550375828698353982977071194140),(571,544970193487962153),(573,14094708706400042156087),(577,14757800630218742456355),(580,1663173),(581,14021128846213328314451),(582,215509514051643),(583,1603340847549063235),(584,1765463286167887918),(585,210013633863759),(587,14832672917),(593,216060678782980),(596,1860104847563882551),(597,15385070979222629425188),(599,13909926024142915027038),(606,77380587548286189078749353),(607,441404446032224311),(608,14363033721),(609,1121528261094211637),(611,15034138745),(614,2804202359321729925138),(615,1058464123825193155),(616,14227873865),(619,98964167139369),(626,14765695179),(629,1787979085415464964),(639,1720571884666183783),(642,1135044011403034836),(646,14765695045),(650,77378373745326066140307616),(653,130304208838818),(654,1022569605868661915266578858038),(655,57491017589530227767376192838092308498),(659,7748821340807896200923446633545732),(660,121510733455532),(668,4612172440176251281444),(670,1657393389933281360),(673,71939609662749817773220023),(679,210014304919631),(681,29017724957496355705962526),(689,8376912496917237589239450678476830),(690,210013029621815),(692,62129588224062),(695,1612349146650714147),(697,213862461562910),(703,72846451614928575923609761),(708,3505232689414258737198),(709,9445818456959444705440),(716,213861655527428),(718,8458710699116233602738718129750020),(719,77380144655278989490167977),(720,225328059175747842285173432324),(727,1603350194001715241),(728,229256563843149),(729,1711436585461620827),(736,136905305579689),(743,990909029768667298),(751,8458007468476313027856074497294340),(752,594249001847615632919595925564),(760,13577312605488443662409),(764,14094924819811480846377),(765,1711436585461260333),(767,69288544848913867081129281626046824485),(768,13134590733973237112873),(770,14021182889409192509485),(776,14094708654722727190559),(777,242663753972343489486328840217),(778,138554573168874),(779,4612194985665668710460),(780,131957302050973),(781,544994933103591460),(783,4464621031426389106729),(785,22971841336692315527544836),(786,132507192090782),(789,14094708618988599287855),(790,626470506366910835274355843232),(798,307042983687591149205452980228),(802,227054654545955),(804,4612231004014105788445),(805,131407344877727),(809,126035128862781461175377924),(810,7707625168553189606517103621685252),(815,1711498158917771317),(817,8892398120349648781472),(819,8892380105951139299488),(825,51176981748309780735544665969199874052),(830,237501088940082),(831,767594763966490349742003249202),(833,8032611661429480801512135193804826),(835,235231277369251942769885536290),(851,14353287323231518646302),(852,118211795665044),(857,8486470657240907301013),(865,8671010164367865340073),(875,7600927854263769931926),(877,131957099790447),(879,208922913775708),(880,222855202075917003447540531204),(881,237712598388891330330898038788),(882,869297544567791779),(883,14020363264514386133064),(884,131405465510039),(885,8892375605649576747166),(886,11437949708475417690167),(887,207265324294199),(888,4612194985665668808784),(889,4612122917622981779509),(890,1247538881176502276),(893,181974409265182),(894,2170443155649904483204641665015812),(895,117571983858024474969522180),(896,3416427),(897,5132046387251260567783839265988781),(898,9335137992516583260341),(899,9335115474518916300993),(900,123313754401981196552126482),(901,93695551328666362029875225),(902,3449141),(903,23576045938032805247467550),(905,231453774987314),(906,136904298733752),(907,1044962119492493478),(909,77378779596215884910428319),(910,3252501),(912,60480052248614),(913,1765473183785664542),(915,1720571877149917263),(916,123157383282747),(918,1711436584387567645),(920,3514715),(921,1135039062929227830),(923,3252519),(927,508966135480573993),(930,544992184458739750),(932,3219755),(941,3481963),(945,128656686538949),(947,15033704603),(949,136904298733751),(951,3383611),(952,3416379),(956,3547451),(958,113262651236535),(961,188421),(962,2031828),(963,3383643),(965,3023205),(966,3252549),(967,131404995747998),(968,4464621033075992297528),(969,3252551),(970,242661032893111665791353634836),(971,8855491066420986871864),(972,98961885569076),(973,3187019),(974,3219787),(977,3416411),(981,229254751731762),(983,3449173),(985,3383639),(988,199019188805706),(990,69823694298985043343114423),(992,1603340847884378153),(996,72844901930781155104465056),(997,3514721),(1000,9445746393866909114528),(1001,9445818463007429746864),(1002,3481957),(1005,126457663250629),(1008,12215083159),(1011,1139528917520531638),(1016,1071984270166909123),(1017,869297544769233062),(1023,14429184071),(1025,37782916629923850497703956),(1026,7158165462447820128407),(1027,4612194957624632320041),(1029,7932973754488771240105),(1034,1135039062929571936),(1037,2031840),(1041,195720318378052),(1045,9335137998564702724284),(1046,8560329699925608095927),(1047,13135135721761327120452),(1052,195720250826797),(1053,4612172461069388365874),(1055,563016481458847800),(1056,136904298733749),(1057,1603407919570575428),(1066,131953945608298),(1068,100067638714425),(1072,579387977797812130688010534940),(1075,14094393464879741386811),(1081,544994935116857380),(1082,37782326334113491792052260),(1091,15704498285),(1093,196819762864166),(1095,544994935116832809),(1096,14094708618988599263279),(1102,139104932602037),(1107,11363464596172743024660),(1109,995364245246713912),(1119,229255422951492),(1124,959378883769442473),(1126,210030746722351),(1128,3481969),(1130,136905372475573),(1134,15436701895),(1136,508965588275281993),(1257,74962256307206961366515768),(1258,869299193969549478),(1259,3121509),(1260,127008492937411),(1263,8892344074954492879025),(1264,210014103363639),(1265,2761035),(1266,3383607),(1267,4464575970687882510377),(1268,72846082535912671397879968),(1270,71939609532131683140452521),(1274,13135216819544397938756),(1277,3984978655114875707442),(1278,15906545869),(1279,3481959),(1281,272379151208766884959312298025),(1282,544968543952085028),(1284,210014305001551),(1285,210013230948383),(1287,1630363545428901930),(1291,1630371791967707210),(1292,4464607518428148195369),(1293,1630365194897940522),(1295,102266796671027),(1296,207265123156018),(1297,195720318345252),(1298,76473450493255290950525103),(1306,11363446581224343371796),(1307,563010433809391707),(1313,195719982514212),(1317,544996034964029478),(1318,3383679),(1320,544997684231520312),(1321,2924853),(1322,1067470222628659369),(1325,139101912703165),(1329,869299193969549462),(1332,123709488029855),(1334,136904768757953),(1335,3416445),(1336,107605761446326966176481300),(1338,1153058409308233897),(1339,9445746397715535069340),(1342,3481897),(1344,1711436585461522509),(1347,77380144655278989020307616),(1348,77380587377136758183862432),(1353,25636233278),(1354,8523323609692205654185),(1356,136905372786881),(1357,25703686200),(1358,89464975092337560468619289),(1360,3449209),(1361,23892639749),(1363,139104396091548),(1364,3416421),(1365,66527836225592),(1366,3416373),(1367,4612194979067458134084),(1368,25636249679),(1371,113262516822174),(1375,869297544769233046),(1376,76473450290568017609162921),(1378,196819494158374),(1379,107603032030833776471711840),(1380,196820165517382),(1383,25637543998),(1385,123710025162926),(1388,14094645568593681834025),(1390,1135039062929473620),(1391,1878102211830980715),(1394,963872586918969395),(1395,195719647174733),(1396,1607845546419511351),(1397,27918278712),(1398,1085495069049020623),(1400,14021128846211247677481),(1401,1486240109874995269),(1402,1139516820879220884),(1403,9445602263833278406807),(1404,1139547060199948383),(1405,3449189),(1406,100066833408057),(1407,959372835851509917),(1408,869299193969451174),(1409,1085495069048692899),(1410,828759099802173604),(1411,72846599188873469018726559),(1412,11476992165),(1414,77380144848956865627390128),(1415,14228652153),(1416,208915598762076),(1418,104576178997238185388007450),(1420,4058562950183015301158),(1423,1080987620057161932),(1425,131407411994782),(1426,1603350193397932105),(1427,123157852536928),(1429,13577312605488510935113),(1431,11437260581316170539030),(1432,8634085149369223168093),(1433,15033909306),(1436,14094352926437996282007),(1437,210563725279268),(1439,1135035764393869423),(1442,1071983718196240547),(1444,210014304690223),(1445,210014305083486),(1446,199019188805674),(1447,227055728476210),(1448,1612349146650828835),(1449,1071984270166532259),(1451,3449191),(1452,1053908840372183093),(1453,3449143),(1455,14362673192),(1456,13208364209366475661353),(1457,93090424309049696622772249),(1458,563010432869826620),(1459,208915598680141),(1462,8523364145387386757278),(1463,11363464597822077575204),(1466,11437260581316170539046),(1467,25569468472),(1468,563016481123303480),(1470,32644797429120939409686569),(1472,563016480049299512),(1474,114856808138283408859815994),(1475,1724940787072729168),(1476,15705358435),(1478,1693459025088544889),(1481,139103322218668),(1482,139103053717676),(1483,8302025743298779947167),(1485,4169459615996366512183),(1486,1715924790449496119),(1487,1040435979809480854),(1490,208922041360492),(1491,136904701305001),(1492,107606351922296704683540516),(1493,8855392020768249675860),(1494,196819964190758),(1497,122060220784835),(1498,100066363891861),(1499,14094393464880010543198),(1502,196819493969961),(1503,5192893616666457123424463413010607),(1506,126458065084500),(1508,210013902397534),(1509,123159329734855),(1510,563009333357953084),(1511,1711436585126076507),(1512,9445602261084432310432),(1515,4868350291209779315008970356457608),(1516,14020088508102268952667),(1517,1720571884666208359),(1520,954863184681533497),(1521,136905372475561),(1522,1878054926186668085),(1524,13577312605488510738501),(1525,210012828524606),(1526,1612347497383534661),(1527,104575551794423932041486355),(1531,195717969240100),(1532,210013230915615),(1535,1711436583984865309),(1536,1711436584387518493),(1537,11585118260682169860122),(1538,132507057873052),(1540,102262702153786),(1543,208915598368813),(1547,1720437187243630647),(1548,752757008528485587979675664392),(1549,210013029621791),(1550,114856808255410536155144250),(1551,1396148323836420118),(1554,1071983718196240559),(1555,15033958521),(1556,102262702350394),(1557,136901613387830),(1559,1612347497383387177),(1560,210012828319775),(1562,210013633601583),(1563,1878059874593038386),(1565,14362566807),(1566,633893007081312119729127932060),(1569,123157785550906),(1570,968378385838825631),(1571,11363739317399145783337),(1572,4464594007626648838185),(1573,1085496718383702214),(1574,10182981076687983411221),(1575,210014305083454),(1577,139103322153108),(1579,1603340845535633449),(1580,1040437629345521833),(1582,129208052138042),(1583,1117021365884354671),(1584,12886433898),(1586,1603410125640269892),(1588,1139515721300426910),(1591,1603340846676647972),(1594,105564391546937),(1595,15348659377334850609202),(1596,102266125508775),(1599,71335294173754012357468323),(1603,68726657818669),(1604,92367097618472),(1606,131405465313438),(1607,9335133470768839245880),(1608,842274297670394025),(1609,11275280424),(1612,544968544220520489),(1616,1008859096914763817),(1617,1080969476370210990),(1618,92367097372725),(1619,210014103625815),(1620,15906414786),(1621,1603350193733214249),(1623,544997684500004920),(1624,23891640325),(1626,1053954476615459010),(1627,810740300024061992),(1628,76473450484245342916714665),(1629,15436030054),(1630,1058473471284469929),(1631,13691838661),(1633,138553498501241),(1637,1135039062929260602),(1638,7084387493898837803064),(1640,136904701288617),(1642,1044962122244219075),(1643,116561320050837),(1650,107214598815895),(1651,8560329690579020873890),(1652,968387181864665239),(1653,1044962121573056710),(1654,1711436585126027349),(1658,195721459228708),(1660,1657386792527847503),(1661,1040437629546848425),(1662,210014103330863),(1663,210014304657455),(1665,846777897163497635),(1666,1860040527677186101),(1667,9298240000219713241181),(1669,123709353795741),(1670,107214464581781),(1671,131956831395864),(1672,11437233557519181594646),(1674,1603402427918024807),(1675,855785096552456355),(1676,1720437186975457367),(1679,1711436585125765173),(1683,1396148323836420134),(1685,138554573111320),(1686,195720318345284),(1688,138554573111488),(1689,1080966173539803194),(1694,131956428710000),(1696,1139547610426122409),(1698,14094852751220917452831),(1700,563010433742258268),(1701,4058725100662133604402),(1707,126458870571110),(1711,228705801035831),(1712,968380583385489559),(1715,1013430876867526815),(1716,72846562344937564031951017),(1717,614074481177551579073395228692),(1719,1053968768722395188),(1720,9150666026737168875640),(1721,105563922088085),(1722,117660831694999),(1723,117661100269719),(1724,131955623403632),(1726,138554573111368),(1728,123709890928812),(1729,14094276342697295568950),(1730,100066162565269),(1735,107605761603952953134563373),(1737,74960485212608110951465124),(1739,112163139592379),(1740,563016481123041336),(1741,1040435979876753583),(1742,127558852403371),(1743,105565331071033),(1744,1040432131384615062),(1745,123709353722004),(1746,1878069771338784859),(1750,113812339941562),(1751,8523364145386782736542),(1752,1040435979809628329),(1755,8523364145388058042551),(1757,114857103286218826661691484),(1758,1085494516742807721),(1760,1071983719337189542),(1761,991317),(1763,58337459986447837458366600),(1765,2031830),(1767,138554169589859),(1772,13135162773048992120900),(1776,126458199482470),(1777,1135006073419169829),(1779,1135043461647220856),(1783,1117015867252473951),(1793,1711499812682047580),(1794,954865387798429759),(1795,131955757621360),(1797,14362091593),(1799,8191322743263917785246),(1800,114856217842503288603115616),(1802,869298094457921700),(1803,918840439138066596),(1805,37783101322573158076080181),(1807,72846488535439421625344175),(1808,126039814934830807392305226),(1809,76168968220261088685293666),(1810,72846562344933714600403120),(1812,206721072414841),(1814,138554573144173),(1815,869297544702009494),(1817,11584929111147557642266),(1818,1711499815500619836),(1820,815246651719729315),(1821,139104932602039),(1822,1071985917487825005),(1824,13909898972857128288324),(1825,123159530913850),(1830,16913268860),(1831,131957100691567),(1833,136905372475575),(1834,11363739314099469885459),(1835,70124486763725866201800840),(1841,52178243255090629814032643203130474515),(1842,1121524415822520373),(1844,1135009372893577279),(1845,206720401211513),(1847,864793395117137981),(1848,846777897163530409),(1849,14094393462680987287646),(1850,9445818463006825767088),(1852,1324112719359836199),(1854,117659824758836),(1856,106663500767381),(1859,2842939),(1860,6369414459848786694579663816376346),(1863,8855491099960051826794),(1864,1080966177231274096),(1866,13577366650333441122352),(1867,9335115474518916210869),(1868,2974043),(1872,123159664394313),(1875,1720507014755909726),(1876,15200387365153664311332),(1878,954862088324022309),(1886,126450683093065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c34482e7000d 0x1d401f89230112 0xaf423d8c2a800f 0x20c43b281c312f6) (w 0x1c36381110006 0x1d401f8923009e 0xfc7328d7c838f 0x1b440e3868b00ea)) (q (w 0x13c49180070d8e 0x71e2a28654800f 0x9cc19e81a718ed 0x23b42fe803d058a) (w 0xfc2e4890901ae 0x4444c2897f00ea 0x1a2c46a8089113a 0x25ec027800705c6))) (q (q (w 0x235444e8d7d0386 0xfa003c04f000e 0x226027807507a2 0x25e404983a90809) (w 0xea41ec4007800e 0x3a8400341a78126 0xcf41528b5e8387 0x1a2401e82bd05ce)) (q (w 0x1d94136804f0ed6 0x1d401f83a90006 0x20c468c41d58506 0x26d44ce89b90006) (w 0x1b4c36881111256 0x13c03a803f0d8e 0x84c0ea81c28427 0x1e20eac059000e)))) (q (q (q (w 0xba2109c04f0ed6 0x2d3c0c3860904ae 0xb2c3ab81bd16fa 0x242c06f8ead0082) (w 0x1c4ca8be3178a 0xc34136804f00b2 0xea449280030e7a 0x69c4778075007e)) (q (w 0x1a74326850481bf 0x37e10980df0752 0x69c06f82131321 0x38ec729881481bf) (w 0x37c4c7804f00f2 0x34aa06fc1a703aa 0x394c06f800709be 0x1e602780791c76))) (q (q (w 0x37c0d3ce0b000d 0x1344003407980f2 0x22203cc0df00f2 0x1e402781310b82) (w 0x1a541df8d0c8113 0x127424c801f1952 0x37e03c823f0d22 0xfc06f85210e51)) (q (w 0x22411f8be300ea 0x1b44342804f00f2 0x24aa03cc089009e 0x20c40018927098a) (w 0x1c03a803f0aca 0x172422340498092 0xfc394804f1532 0x1e454c803900ea))))) (q (q (q (q (w 0xe401d869d009e 0x13c03a803f1532 0x1e64003403980f2 0x4444038039124e) (w 0xb6201dc075007e 0x1a3c03d8e3b0196 0x13c03a803b0d22 0x130c480403b8072)) (q (w 0x1ad201dc0750076 0xe40d3407b8232 0x24ac65089108113 0xaf438a803b0112) (w 0x1d4748804f0076 0x22654c804e8077 0x44201dc0790076 0x3504536803d0092))) (q (q (w 0x13c01d85c9174e 0x1e201cc03900f2 0xe4202403b8112 0x1e453a8baa8093) (w 0x24c01d804f0da6 0x1d402483a90072 0x101402788410073 0x13c46a80388077)) (q (w 0x13c44e80388093 0x1c26f881480f3 0x16ac03c80491082 0x34aa03cc04f0072) (w 0xe403c889d0092 0x3d203cc5ab009e 0x22602780391082 0x4428885130885)))) (q (q (q (w 0x29bc60786a119f2 0x129442e873f18ee 0x26e444e81110bfa 0x361408f833d04e6) (w 0x20cc3b488d10d52 0x23d41628c1f16b6 0x334406b803d1222 0x210403c89b50092)) (q (w 0x1d401f8039009e 0x14fc04484b7018e 0x53471c40118076 0x20c424c87710a52) (w 0x185419e89e1003e 0x1a54402803d025e 0x33441e585b701ae 0x22742a08059001a))) (q (q (w 0x22434584b5096e 0x1d401f853f0022 0xec027803905c6 0x27f41ba400d8092) (w 0x5340b0817900c2 0x342b288310ee2 0x16dc01f803d067a 0xde41e580770d16)) (q (w 0x334406b86a90182 0x13c17180750092 0x17a2008c03b0072 0x1a6c0af801f89ca) (w 0x5e403089fd0022 0x1dc3b8814d02c2 0x16d41e585b71062 0xde419e85650182)))))) (q (q (q (q (q (w 0x334406b803d0d52 0x340248075007e 0xec171889d0d16 0x1a006c04f0072) (w 0x1e400689b51d7a 0x1e02780391082 0x13c01c88410386 0x242003c0070196)) (q (w 0x1fd2006c0070db2 0xe7445f40118646 0x2f644eb85ae8073 0x272448c89bb1266) (w 0x24ba01dc00713a2 0x1c042f18915111e 0xf65c486811022 0xab201fc00712e9))) (q (q (w 0x1c6e54049910e 0x1c6cf8974809f 0x1dc1ac80b480eb 0x13ec093809e80f3) (w 0xa40e8408989ea 0x27e00385d08127 0x1732063c0070ba5 0x1c4e140cb800e)) (q (w 0x37e00388fc81af 0x265a07ac0071265 0x1c4d24111800e 0x49e00389868233) (w 0x2732097c00713a1 0x1c4a54131800e 0x57e00389c8829b 0x26ea0b0c00710d1)))) (q (q (q (w 0x1c48c41a7800e 0x70e00382ea837b 0x206a0eac00715f1 0x1c0154213800e) (w 0x8a60038d708057 0x36ea11cc0071b25 0x1c1b7423b800e 0x95e00389d2847f)) (q (w 0x7da131c0071bcd 0x1c10e41f7800e 0x99e0038d6a843b 0x8c2141c0070f09) (w 0x1c09b4231800e 0x11e0038046826f 0x37ba0f3c00703cd 0x1c62f42a5800e))) (q (q (w 0x3c60788564800f 0x162050c0a11241 0x32dc0de42ad8a02 0x4ce0998174857f) (w 0xfaa069c0d3007d 0x35e409841758432 0xb1e6f080d68433 0x1b5a16cc2d71cad)) (q (w 0x2b4c70742dd85aa 0x5ce012817285c7 0x4ba12dc05f04b5 0x2ec09742e59c46) (w 0xba658f846c85cf 0x55a09ac05d0269 0xc3c134415785c2 0x7265b381c884d3))))) (q (q (q (q (w 0x1c0a175ccb10741 0x125c04842ff80be 0x39617080e48123 0x19ca161c2c30c55) (w 0xf2c67340018002 0xfcc02c4339803a 0xd662af805886af 0x1621aec52100b1)) (q (w 0x155402c43678a46 0xdc62ab805886df 0x1621bac55900b1 0x149402c437987ee) (w 0x1661fd805886fb 0x6a07dc4e701f5 0x139c00c401b89ce 0xe86273869a8033))) (q (q (w 0x3921d4c4e70ad5 0x19ec04440e58b8e 0x613780008113 0x1c5a071c0e304a1) (w 0x9b43ca42518352 0x12d42ad84048757 0x5d400188fe876b 0x23921e7c27d059e)) (q (w 0x116c1c043d189c6 0xf6e16d826101de 0xfce0af85ed0261 0x1dc41e280e91c65) (w 0x1f42b943f78f46 0x3a4221407d8bb2 0x18c42eb84f901d6 0x11fc0c443fb8c5e)))) (q (q (q (w 0x6262f384f503be 0x108e33d84f30605 0x3ac27e867b0605 0xfec285821507ae) (w 0x18bc31885d90bae 0x109e3d187710a82 0x229a216c69307d5 0x10de07a814d053e)) (q (w 0x2b0411e81cb04b5 0x11ac04f867106c2 0x4c12f86cb161a 0x1b2c35a8b950a6a) (w 0x96e6348c3c847b 0x96c03d82db013d 0x14dc11e80810fa6 0x1b2c35a8b9504be))) (q (q (w 0x192c23580b08103 0x2e5429a808100fe 0xbea03fc6cb0d6a 0x30dc24082090dfe) (w 0x20c46a583f70ee2 0xbea040c0f7067a 0x11fc3b882fd0dfa 0x3de3608d4b1062)) (q (w 0xc042ee81df0295 0x8f63d187710297 0x8f427984ef0311 0x6f211ec7a30e02) (w 0x2eb40c182011602 0x49c11e87dd07c2 0x16440b0847f0902 0x13f2100c5f70bea))))))) (q (q (q (q (q (q (w 0xf1410f85e705f2 0xef438987310fd2 0xcec19f83410402 0x9b4040814d01ee) (w 0x1fc183832901ea 0x5842f580d7000e 0x17dc2fa8591034e 0xfac0a281d502be)) (q (w 0xfcc088803f0d26 0xb2c068407f83ee 0x1fa43868b6f0516 0xacc10f871f0bce) (w 0x20613680e905f2 0x1c342d380730515 0x1efc0a540d195f6 0x5bc06880810ee6))) (q (q (w 0xd040a68dbd037a 0x58407b833f067a 0x4442fb85f50b22 0x3443b9408184da) (w 0x142c104844100fa 0x17dc2fa859107f6 0x1f60b7862f04da 0xc0417d80e90881)) (q (w 0x1f402581bc81a3 0x176406887770e62 0x9b4040861d0c5e 0xc1c358832901ea) (w 0x17dc2fa81a702c2 0xfac0a281d50d96 0x342025c1110d26 0x18bc2ec83fb1d0e)))) (q (q (q (w 0x58407c80f680fb 0xdec19d80f68103 0x177406840f7857a 0x1dbc3c3818907d2) (w 0xa143ae87570eb6 0x2040de816f01ee 0x16440d3816100fa 0x5140ea85f70bea)) (q (w 0x14d4281869307d6 0x17ac35a8b9504be 0x3a6427a407d8d96 0x53c27583e5141e) (w 0x3ac19b822102fe 0x57c220830301da 0x58413b820907d6 0x13e417886c08103))) (q (q (w 0x1fb43ad8731106a 0x57c04083e9141e 0x13ac6a5408187d6 0x3460a281df05de) (w 0x179c1f484410d81 0x1dd43b8875b1062 0x57c2c880d10102 0x97c281814503aa)) (q (w 0x9f436586b5172a 0x1a4c1f5830b04ee 0x171c586408182c2 0x2e5412f85350102) (w 0xc0a040c6cb0d6a 0x11043e180eb0ef2 0x18bc2ec83fb0ae6 0x1f418582090102))))) (q (q (q (q (w 0x7542fb85f502c2 0x44434983eb028a 0x1fc02586b50a06 0xfc36585eb02be) (w 0x19fa03ec3f303ee 0x109c336876505fe 0x97c36585eb0c3a 0x17742114081867a)) (q (w 0x1e8c38081890e26 0x1b0441988310ee2 0xb540a6833d0102 0x1f407a807b057a) (w 0x17d42c881a702c2 0xfac0a281d50bee 0x2e5412f85030d26 0x57c03f804b0d6a))) (q (q (w 0x4440fb86cb0bd6 0x1ea03ec3f3007e 0x79c13680f505aa 0x1ad45ca825f00fa) (w 0x1a4c1f5807f0096 0x17ac088803f0d96 0x12e1f981f702be 0x12a03dc2cb01bd)) (q (w 0x15cc35d404b87b2 0x1fe11580cc80fb 0x2d441e0818f02a9 0x280a040c5971116) (w 0x98404940cd867a 0x279437681188127 0xebc3ab8479072a 0xa7c19984370756)))) (q (q (q (w 0xfac183814d01ea 0x3b609a832e81a3 0x1b2424e80ad01a2 0x14b424c86930a5a) (w 0x2892068c1451056 0x113456987db0c82 0x4643f3849904ca 0x11a407a82c10c26)) (q (w 0x344383832901be 0x5141f581e7067a 0xfcc296882b0d26 0x12c2f581f70462) (w 0x17644f040d1829a 0x82207bc7131066 0xbec08180eb0d4e 0x17d40b080f70606))) (q (q (w 0x20cc33e87790bee 0x51419e84730e26 0x4440a6815f0462 0x3460f383eb01a2) (w 0x37a075c3991969 0x3440fb40f78582 0x221c349812e81a3 0xb140df40d181a2)) (q (w 0x6c05440f98082 0x96412086708037 0x15ec358837e8153 0x5bc1658ea88297) (w 0x1ad407a83071a0a 0x98409481bd1d2e 0x1b542338e7508a2 0x4a606f869307d6)))))) (q (q (q (q (q (w 0x2d8c183882b0221 0x34140b78757050a 0xad407a82bd04da 0x6f40a3813d1512) (w 0x4a43be83db0752 0x51436a811908f2 0x4a606f869307d6 0x11a433a8e1f013d)) (q (w 0x964077814b0e0e 0x1b540948ad3069e 0x3442f581f70462 0x14c42c141298096) (w 0x7dc36a8a5b08d2 0x7da0a5c1290096 0x162c3be414f8a5a 0x52c09486d506fe))) (q (q (w 0x7dc5c9825f01a2 0xed408c41558096 0x12141368d4b0a92 0x29415b417f88e6) (w 0x7740bd80c502b6 0xfac0bf80f515ea 0xd3c3be836b0f1e 0x1874242833b0692)) (q (w 0x51c14080d70b2e 0x364136842c82b7 0x6f407a80b902de 0xdec15e82db05aa) (w 0x160406f834d02b6 0x14cc239825f02aa 0x140c0fb83671726 0x12c36a80d102be)))) (q (q (q (w 0x7da05cc14b0252 0x12c36a80b90d6a 0x7da05cc14b0bd6 0x4a402585eb0c5a) (w 0x7dc1958a7681a3 0x1b5405c81110252 0x53c02580d10292 0xfc02580b90222)) (q (w 0x2e608683ea8097 0x37a068c27904f5 0xa0461240d989b2 0x3b40b541298026) (w 0x314c08d86c90972 0x366c67482b481db 0x12e02583f28237 0x24da0a5c8590299))) (q (q (w 0x32a424c414f8d2e 0x56e34b83ea82ab 0x153a0bfc6290499 0x62622b8627170e) (w 0x52c42c80f701e9 0x1654103817281ef 0x1ae20a5c5a30b52 0x5ce67f8bf90e46)) (q (w 0x357a0c7c6290e45 0x2f2c1dc41bf8006 0x2c920efcc4b082e 0x1c820fbcb6713ae) (w 0x64e1a186350326 0x171c337841f0931 0x1da100c3ad04c2 0x64086423d9a06))))) (q (q (q (q (w 0x49a00cc31b060a 0xbdc27b42419656 0x1c4025424d8cf6 0x6a60d480da84b7) (w 0x73409d823706b5 0x8de0cd8d17056e 0x36a13cc5cf00c1 0x32c0eb40db8336)) (q (w 0x5dc2e741d78052 0x4d6364813484f7 0xa5c35a80c1154d 0xaf43648135065e) (w 0x5ec63a42858a5a 0xa5c14a80c100c2 0xa7e01f82bd065e 0xaf414a827b18e9))) (q (q (w 0x9ee296829f007e 0x75c0e9819f1945 0xa145eb80290196 0xfc63a802904f6) (w 0xa7c02f82bd00ea 0x74e13d852d0526 0x202c055813901f5 0xa6425083ad01aa)) (q (w 0x5dc11b405d80ba 0x3ee0e982128157 0xba209cc6130231 0x2a6c75341d3883a) (w 0x1140e985850a7e 0x314c0608a690932 0x34c01f80fb0e0a 0x3ee3478213009e)))) (q (q (q (w 0x3ee07d852d0425 0x314c24c86ab0121 0x4d407d832f0a6a 0x24610980fb065e) (w 0xb3207dc07f1435 0xe74048868f0142 0x4d601f852d0932 0xfc04880a1191d)) (q (w 0x12640e985850a7e 0x314c5348d730a5a 0x248a09ac0d3026a 0x67c0e841d787a2) (w 0x8dc7208b8c846f 0x6042f586610cca 0xb8c076805b1056 0x741ca8d0d0b1a))) (q (q (w 0x1a3c0fa8d730052 0x34c5348c530d92 0x13c24c839d026a 0x7601f80910a5a) (w 0x57c0d382a511c1 0x25b202dc1270262 0x2460508ccd0a82 0x7601f801d184d)) (q (w 0x9da076c4dd0785 0x13ac2d0874b0872 0x9bc203413584da 0x241430f89368303) (w 0x16ea0fac95b12ba 0x32a42c683950cb2 0x14b46298499022a 0xf7c4a34115954e)))))))) (q (q (q (q (q (q (q (w 0x3ea11bc93b1292 0x313c3108cf9025a 0x4431b40fb9696 0x9be1ba80128023) (w 0x2344526883901f5 0x203c55487010446 0x2e4a07dc811102e 0xdbc25a427b82f6)) (q (w 0x9ee13d8294850b 0x24b214cc4010559 0xba14fc95b00a6 0x7458742b59122) (w 0x29c4423401d807e 0x8e0138023004a 0x16442fb816d0b49 0x9e4f18460804b))) (q (q (w 0x1f9a0b6cc171b05 0x27f424c83af0796 0xb06296801d1d2e 0xaea08ec0370239) (w 0x314c366844f02d6 0x29a400981ab13aa 0x6ae00e80370efa 0x77406089fd0435)) (q (w 0x314c296801d1d2e 0x156c3ed81ea83bb 0x126422781d30b06 0x5b6310816c8437) (w 0x313a07dc5ed01f5 0x26a15dc9931c0a 0x349c2128c1f0192 0x26840b68954859b)))) (q (q (q (w 0x257a0b6cbb70a92 0x312448b41f583ea 0xb8e4a489c71382 0x7436684bd0505) (w 0x261427188fa85d3 0x3dc54d816c85e3 0x12bc29f811c85ef 0x1a4c17b8c530d02)) (q (w 0xbc417480f7028a 0x1a0424380fa85ef 0x247c4ae825712a6 0x95e54d82ba81f7) (w 0x2794322809b128d 0x20444078a21149a 0x95c26d84730d02 0x1a4c0a28a1f01f6))) (q (q (w 0xbc417b823f094a 0x26e34782e901ee 0x5b44198aa11cd5 0x3ee0a286931c0e) (w 0x5bc2d38a531469 0x271c48b89310b22 0x3a3a0b6c0f71292 0xb0407b816d195e)) (q (w 0x1a4c24c80ad073a 0x26c07d852d18a6 0x7204dc68f0506 0x86c019c52d0066) (w 0x314c04d801d0d9a 0x2aaa07dc04f0a5a 0x17ac57e879108aa 0x14b400e86cd1d2e))))) (q (q (q (q (w 0x2474066890082db 0x3dc50f8e8f053e 0x7d4171805302da 0x26c727869301f6) (w 0x23e460b88e680a7 0x203c26d8a4d11d2 0x39ca066c68104ae 0x3a0425b853f1676)) (q (w 0xa5466b80c502c6 0x3a5c14b85eb0c32 0x9ec00e83291712 0x74194869305c2) (w 0x316029804f0136 0x14c10c86930199 0x332062c0c501ee 0x1a4c0fa82e315fa))) (q (q (w 0x1a3c06280530136 0x26e0d5804e80a7 0x13c062c21b18a5 0x14b400e86cd0136) (w 0xafa029c05303ba 0x3bc569409b89ae 0x14c14140cd803a 0x3ee0db895880a7)) (q (w 0xe22029c0530425 0x32bc504854109ba 0x244448a8b4b0f72 0x203c52688110e02) (w 0x144f0416d8d02 0x7d61778c4e836f 0x8661c984eb0aa5 0x49a10dc77d0235)))) (q (q (q (w 0x14c06f81a709be 0x49c0ea88e0847f 0x75602981a70262 0x74366852d0189) (w 0x27ec0a240c5847e 0x1a4c1f5826d024e 0x12c07a80c50222 0x49a062c05302be)) (q (w 0x208a06cc05301b2 0xe741f5853f15d2 0x1264349811d029a 0x4442968c530356) (w 0x57c36d80c501b2 0x1a3c029823f0096 0x3140198282818b 0x1a3c0ea815e8067))) (q (q (w 0x1c1a019c0530066 0x14b408a8cb908d2 0x171c00e86cb0506 0xe02062c2130066) (w 0x24ba06cc14706a2 0x1acc3f3411596b2 0x33422f8a76823b 0x314c1958499023a)) (q (w 0xcc36582830a5a 0x13c10980c5003a 0x7419487048067 0x3362ca85a4818b) (w 0xa1c02087551831 0x6ae06484cc823b 0xe9418586f51899 0x942d38b6f0512)))))) (q (q (q (q (q (w 0x5bc2c88aa9155a 0x156c3de87da83ab 0x29dc0f583730266 0x1ad4383832d010e) (w 0x126424e832b0d9a 0x1452099c52d003a 0x117c2c68ad30cca 0x4cc55386af0292)) (q (w 0x7600e852d0d9a 0x315c2d3859104b5 0x5bc144875d0faa 0x287c1ce8c930d1e) (w 0x127400e80ad0932 0x14b434981d7009e 0xa0c10980530136 0x2b4007401d8066))) (q (q (w 0x12c06f82cb093a 0xcc0de816f0d1e 0x14b434983eb04da 0x7407a82310426) (w 0xa0a007c2830d1e 0x3c029801d818a 0x7400740538426 0xb0409c401d8426)) (q (w 0xcf4162808d01ae 0xfac0ee814d03ce 0x4c4141869301be 0x6f40af8231003a) (w 0x3c347814500a6 0x12da007c2130066 0x2b64481401d86de 0x22c71240338586)))) (q (q (q (w 0x3645828625033e 0x14e36a826105b6 0x147c1f3838d1a89 0x2ffc5f58209034a) (w 0x16c400187a30a92 0x88c4668a6f070e 0xc4c0b885388117 0x2b603d81bc811b)) (q (w 0x34c2062c00f11fd 0x153427e4133801e 0xa441f78139812e 0x63c558853c828b) (w 0x4ac67f819f87ae 0x2b407a41dd84d6 0x7ae12c8012815b 0x169457382070875))) (q (q (w 0x2f3c0864223821e 0x7041ee8474847f 0x81c12585a90cae 0x29f446888111552) (w 0x14443118681102e 0x43c05180950b66 0x1a044088a6f0d46 0xad20e0c83f0bfa)) (q (w 0x221a125c33d0256 0x5440cb42578106 0x9cc19e8d271122 0x2aa410a86230e6a) (w 0x203c4f28a4d1022 0x1adc5f741978d02 0xfbc73c82a3054e 0xe4c3ce84a30e6e))))) (q (q (q (q (w 0x19e42c9812b033e 0x33d443986510cee 0x2aa42fe82070406 0x205c46888110f46) (w 0x203c5268cff13ca 0x65c41f85110d02 0x1a8c08780a30a22 0x17f4340881114de)) (q (w 0x7545a74197907e 0x2fdc0208181041a 0x16443aa8c191312 0x121431e828704ee) (w 0x1060078aad1552 0x241205dc00f0175 0x2a741c141d58d2e 0x66400480010b2a))) (q (q (w 0x5bc117824f0372 0x1d543c681d50003 0xc14382770e72 0x2ffc44386090c0e) (w 0x29f452680230176 0x203c5548a6f155a 0x12143408811102e 0xa740eb85ab0506)) (q (w 0xbc34b8e688013 0x16ac02085f51396 0xb0c48d881714fa 0x203c52689e50c22) (w 0x28d4502810b0416 0x25343408811155a 0x2ab40118de3001e 0x3c34088111552)))) (q (q (q (w 0x13ac2a58562805f 0x18440c2869f07ae 0x5bc00081b9140a 0x205c53e8aad1552) (w 0x17cc40789e5149a 0x9dc3c68739042a 0x181c1438755049e 0x1a044088a6f17fe)) (q (w 0xcc0ea80418c12 0x8c01788870006 0x2ab453e8a4d13ca 0x204440b880f1552) (w 0xa0c24286810012 0x78a004c1d70b56 0x11dc18186bb045a 0x1e041f38319012e))) (q (q (w 0x21b414382090e9a 0x6ba017c00f0216 0x2622019c00f0612 0xba085c00f074a) (w 0x20443b8891b0066 0x3c340880f149a 0x204414884ab0216 0x373c2c885950b26)) (q (w 0xb94340861b0cf2 0x240eb891b1bc6 0x2c54555402f801e 0x28d41eb80970a96) (w 0x8bc33b85990c22 0x2ab40b7888f0002 0x293440b8a7d0f46 0x82410a880f13ca))))))) (q (q (q (q (q (q (w 0x1e3414387550e72 0x1444537838704ee 0x1a044088aa91962 0x2b4a000cb790a26) (w 0x2412019c6d5177e 0x32c4329800100ca 0x20442848aa90006 0x16ac242868116f2)) (q (w 0x75c1418009005e 0x1a0437789628013 0x19d430e8281160e 0x9842e386d51ad2) (w 0x3c726402f801e 0x36f44a6802f00cb 0x42e00789cf0bd6 0x42c0ccc00f12ed))) (q (q (w 0x33540aa410b8012 0x171c4c484cb134e 0x17920aac00f139e 0x1d2c1c981e107d2) (w 0x5a423c84eb059a 0x272c2d287ab186e 0x36040fc860f1b9e 0x6cc2d5802f02aa)) (q (w 0x2aa413589cf10da 0xb0c30888110e02 0x3c40789e5149a 0x75c085828300ca) (w 0x273c0048dbd129a 0x42e0cc8681001e 0x17ac44386391ad1 0x68404941558b8e)))) (q (q (q (w 0x35a45a980ff0a36 0x2aac35e861d0676 0x4a0dcc2610b8e 0x12dc1eb8af70442) (w 0x6e429f854b0a9a 0xc1c10a804f006e 0x55435086a30a22 0x55652682610daa)) (q (w 0x194c0aa885512bd 0x2aa414184850046 0x2ffc4078003155a 0x15b44088a6f070e) (w 0x17ac0ef888682ab 0x38443298b268373 0x121401181b9179e 0x29bc5568aa90506))) (q (q (w 0x9842e381551022 0x75c00481551a7a 0x358425b41558216 0x32f45a98daf15a6) (w 0x171c66a86391896 0x213432989708373 0xa0c24280dd0372 0x1a5c04840dd8ada)) (q (w 0x25cc06e8049062e 0x75c4088a6f02aa 0x3fa004c10b0012 0x76421089ed1b2e) (w 0x98450b85e50c3a 0x1a02024c5910daa 0x194c40840098012 0xda2048c56d0d02))))) (q (q (q (q (w 0x322448640dd801e 0x1a8435186e315e2 0x8c06e838704ae 0x20445548a6f155a) (w 0xa0c2b684850d02 0x240868e908047 0x42e0b5849a81ff 0xf2c2348149075e)) (q (w 0x12d425b85830b0e 0x1b54011815586de 0x240eb835d01fe 0x2bc448840238506) (w 0x4344b140ff96ce 0x5ae00787290012 0x5bc26e878d1751 0xc54157843b04ee))) (q (q (w 0x32c41c386a301fe 0x2de44088aa914de 0x5ac12b84850d02 0x8c141800903ae) (w 0xefc654810a8047 0xdbc0dc8cd5096e 0x36f44a6802f01ba 0xa0c1ae89cf0b8e)) (q (w 0x11a414c402f801e 0x335400e85830fc2 0x13c1b780370372 0xd742e38dbd0daa) (w 0x4344af40ff8506 0xbc34088110006 0x54413a402f81fe 0x3fe19e8d271526)))) (q (q (q (w 0x240eb802f0425 0x3c17340238046 0x42e0118198805f 0x39bc04188871b31) (w 0x8c004810b021a 0x60c04e8d108013 0x195c0b7817e8047 0x1e340218ba90a7a)) (q (w 0x85413b87550f4e 0x20fc6588511050e 0x234455480a30bfa 0x29bc2fd8bff102e) (w 0x1aa021c6811022 0x12d2035ca691646 0x4e4148409d95a6 0x19e42cc83ef10c2))) (q (q (w 0x223c1cf822f0cee 0x1e8c48a882f02de 0x203c526881714fa 0x2aa465882090f36) (w 0x1a044088a6f17fe 0x16640a283368217 0x8bc5fb86770cf2 0x29f43d1816f111e)) (q (w 0x32c44078a4d102e 0x1e6c34088111552 0x1ac30889028273 0x194401b8ceb031e) (w 0x132c09c80e3121a 0x85410487510216 0x10c65885110ca6 0x15b424285fd107e)))))) (q (q (q (q (q (w 0x205c4688aa90146 0x2ffc40789e5149a 0x1a044088a6f0bf6 0x180c2888b7880d7) (w 0xa0c063806a8217 0x2ec004864d03ae 0x257462c894680d7 0x255462c893e828b)) (q (w 0x5ac361814e82d7 0x31844a7414f828a 0x19440c78611029e 0x132c10a875101c6) (w 0x17f40218cb10ca6 0x2aa42b68283090a 0x2794526881711a2 0x17ec5ff8003101e))) (q (q (w 0x75c340881114de 0x6cc00480bb0216 0x3c661806b80d6 0x10e2d98042829f) (w 0x194c10481391221 0x17f465885b30086 0x2aa45378bff0bf6 0x1a04051810b1022)) (q (w 0x31640ee89428087 0x27942fd8e11042a 0x25b453788d1149a 0x204440b880f10ba) (w 0x1a0408585090a26 0x53c02185fd107e 0x75c141848500d6 0x4b437d40438012)))) (q (q (q (w 0x313c115843515e6 0x27d40f487b91696 0x20c007864d1396 0x1c044078a4d00d7) (w 0x10c34088111552 0x104441740a38012 0x38d436f8cb10dc6 0x193414184851c5a)) (q (w 0x204453785fb1552 0x15b4041800f0d02 0x28c021800903ae 0x5bc26e8ba88217) (w 0x1a044088aa902da 0x300428b82770f1a 0x38b456386df1962 0x2aa43268283090a))) (q (q (w 0x1a044088a6f0bf6 0x42c0eb80090146 0x10c041410b801e 0x4ac129410b8216) (w 0x514314862701c6 0x103c4b8853d0cae 0x88c37186530cf2 0x279465885fb1c6a)) (q (w 0x29bc00188d1149a 0x204440b880f1552 0x38b40d9883f0d02 0xa0c242800f0c9a) (w 0x28c021800903ae 0x10c041856d0216 0x38c30882528273 0x195c4a186290c4e))))) (q (q (q (q (w 0x25b40188c590a7a 0x17ec2fe81b31c22 0x195c2b88172828b 0x1d5462c80e31276) (w 0xa1c10a895112ca 0xc540a28b6709ba 0x279465885fb0d46 0x29bc00188d1149a)) (q (w 0x204440b880f1552 0x12142fe883f0d02 0x28c08581390366 0xa0c0eb80090086) (w 0x10e1858c988013 0x2d840968477068d 0x233459f8aab0d76 0x3c4e2858f0e4e))) (q (q (w 0x10c623863c8147 0x19340d7800f10da 0x378c5218413126a 0x3c2ea89c51236) (w 0x28642c48aaa8087 0x273c010824514a2 0x233439380a30086 0x2aa455689ff149a)) (q (w 0xb944088817101e 0x163c48d89350d02 0x860078009138a 0x285c35d82ef0d0d) (w 0x293469687c10d46 0x61c5548a6f0e02 0xf4408880f0316 0x35bc3408a4b1556)))) (q (q (q (w 0x24496892f1202 0x194c48a403d910e 0x1a044478811108a 0x121401e88871712) (w 0x84004856d0506 0x4340208000807b 0x244c4ad816f045e 0x63268003090a)) (q (w 0x11e43d582710115 0x205c4ff80830b1e 0x2a8c40787b3149a 0xc12488111552) (w 0x42c789ff0e4e 0x203c5268aa91546 0x1a04408881714fa 0x20440018c5c8003))) (q (q (w 0x119c0f540418d02 0x1b54312866b0cda 0x161c5ff835c8087 0x47c0a3855d034a) (w 0x177a045ca6f070e 0x3f421d816904fe 0x30145bc8a230d46 0x22c04f80430bd6)) (q (w 0x1042c787270b62 0x15b424286d50002 0x203c526881713fe 0x29bc1c38aa91546) (w 0x253a000c6811022 0xa0c00080030d2e 0x600486811022 0x400186971995))))))))) (q (q (q (q (q (q (q (q (w 0xf40eb86811022 0x600780090042 0xcc2010c09f0085 0x1cdc3808ca70102) (w 0x1e741dd87270726 0xedc29f812d07c6 0x272c05e8aab0d76 0x27fc408886d167e)) (q (w 0x1a044078a4d102e 0x182a01ec00f138a 0x123c0c040419b1e 0x1fbc275860b0f56) (w 0x163c43683230726 0x5c40b48aa9138a 0x183408b4081801e 0x1af416d80530676))) (q (q (w 0x1b54308854d129a 0x168a029c00f04c2 0x1eac5f280890816 0x13ac02883a515ce) (w 0xb7c1c980810e56 0x21b40b1816900a6 0x1e8c55489c50b1e 0x146007864d0baa)) (q (w 0xe4c3f781810081 0x106007886d0646 0x7141a087f312c5 0x10c4a686bd0396) (w 0x47c308854d00a6 0x2fdc2f584130082 0x2aa40288a230b4e 0x23344f28811155a)))) (q (q (q (w 0x293440b89ff0e4e 0x27142c78681101e 0x20c007864d0baa 0x2aaa020c00f1312) (w 0x273c1228ac90ffe 0x233401e80dd0082 0x203c526881713fe 0x6cc4e2858f0d02)) (q (w 0x24d40008199001e 0x2f42000c00f0012 0xf625a8ad30afe 0x58c0168e3d1445) (w 0xb6c01e8b0511ba 0x2444df404184c2 0xa0c242885f125a 0x3452021c0010012))) (q (q (w 0x1a0428188111552 0x221c141804316f2 0x3bc04e40438002 0xc7c019866280a3) (w 0xce602852f0292 0x30c2029c0091975 0x1c9c2d881a50882 0x2065378c0f0b1e)) (q (w 0x204404083110c91 0x203c526881713fe 0x81c2d240898d02 0x2542045c6090d46) (w 0x20c04486971812 0x1a044088aa91546 0x14c02180010012 0x10e23f81348003))))) (q (q (q (q (w 0x35ba032c00100c9 0x282c555891f0d2e 0x205c4ff859d0a8e 0x29bc045880f149a) (w 0x163c34088111552 0x103448f40919256 0x194048872d0a32 0x20445548aa314de)) (q (w 0x24ac02980090d02 0x137401340918002 0x11fc27c857507de 0xf9a013c5190a82) (w 0x3cc5218e550716 0x2c9c4ac409d82de 0x204400184850ca6 0x142428e40a38d02))) (q (q (w 0x2f40868c28817b 0x28c600859d17f2 0x203c526881713fe 0x163c537808b0006) (w 0x244088aa91546 0x2f614180010d02 0x19ec148809d1899 0x14241f784f8813b)) (q (w 0xe3c07640f388fe 0x3cc24181950e8a 0x131c25280bd013a 0x1af45e481e5024a) (w 0x1cdc3c9874d0f42 0x8242a38bf90e3a 0x9dc14380550566 0x23340518c010b3a)))) (q (q (q (w 0xa0c24285b10e4e 0x27fc3d18aad0002 0x2a8c4078a4d102e 0x2aa4537808b0012) (w 0x1a0440880030b1e 0x181c28b8b788003 0x14c00080908013 0x1384062400180ca)) (q (w 0xc143f084b680a7 0x146405b810680cb 0xd92048c30d04da 0x2bec175409d8c12) (w 0x14e441280af02e2 0x24404e86a304ce 0x3d41f5830d02c2 0x11ba048c00f025e))) (q (q (w 0x41c43a876f0202 0x2746008519103e 0x28e186826d0c12 0x1dbc60181011899) (w 0x209440f80cf0e26 0x28c35182670a72 0xf5c38e874d0122 0x2334505839300de)) (q (w 0xc343ee88310e4e 0x5841f5826d0006 0x3c2c780f5025e 0x69c24285d50d2e) (w 0x282c0b4870e8123 0x14e4393888b119a 0x6fc5be87dd1062 0x163c1368003061a)))))) (q (q (q (q (q (w 0x57c0038a370172 0x4bc2d580910096 0x24600781a701ea 0x246a051c00f12c5) (w 0x3c19a40af801e 0x3b600789bc817b 0x273a079c00f1389 0x3c49a40fd801e)) (q (w 0x41e007812e8203 0x21b2085c00f1299 0x3c7344117801e 0x4be0078e2c824b) (w 0x341a09ac00f04c5 0x3c56e4139801e 0x5260078732828b 0x34aa0a7c00f1c41))) (q (q (w 0x3c122416d801e 0x36007800c82e7 0x332a01dc00f0075 0x3c1e7417f801e) (w 0x3e00783a0830f 0x8140a681831a4d 0x1d9439485c71b7a 0x3d408383eb0006)) (q (w 0x4141809101ae 0x13ac0c087128317 0x168c13b8169073e 0x60657d8b250b4a) (w 0x5320c5c6970315 0x36f400587090de6 0x1ca441180990716 0x20940b48afb0e26)))) (q (q (q (w 0x9b41868d1f0a72 0xa0c24283eb04ce 0x69c07a810702c2 0x8fc083400b8002) (w 0x8c04940998002 0x171c25284850dc2 0x8cc31780468047 0x8c2a08a370902)) (q (w 0x9ac0958b4f0716 0x58c0b48dbd029a 0x16bc67a8823037a 0x207c57d8b5b149a) (w 0x5841418099104a 0x2c00080f5020e 0x62c025815f0462 0x69c141809101ae))) (q (q (w 0x15d2005c4a50002 0x8e03681410852 0x1b671780ef19d1 0x2462b98cfd066d) (w 0x5345058b4901fd 0x24e08381b50bfa 0x24c36186db0481 0x1fe441881bd15f6)) (q (w 0xc40388250eca 0x41c09885fd009a 0x208c59585fe8127 0x20d459d8afb11a2) (w 0x321c2fe88331062 0x185c18a82088133 0x244093845d03ee 0x2645fc8b4b0a8a))))) (q (q (q (q (w 0x57c11886db190e 0x58462c814d0d2e 0xfac08381310bfa 0x2460d381350126) (w 0x2660d3809302b5 0x24404c803b0219 0x69c07a809307d6 0x40058131026a)) (q (w 0xee6de814c8017 0x33ea005c00b051d 0x2f340a680918676 0x24e083830d01e2) (w 0x2c04cc001007d 0x13ac20a86828017 0xf5a078c26d1076 0x1c9c46684411862))) (q (q (w 0x163c00187dd1062 0x584289809d02b6 0x35c08386070c12 0x1c4c3b7804281ff) (w 0x48c412881f02d2 0x5841f5823b04da 0x3fc34b80f5020e 0x175407a80d70b1e)) (q (w 0x41c04186070c12 0x89c1eb40ff8002 0x1aec549809d0a9a 0x1cf441885130d7a) (w 0x5bc00181230056 0x3fc0dc81bd02b6 0x5842fe81310106 0x2c00080f5020e)))) (q (q (q (w 0x3c457380428057 0x5a457d87130ede 0x207c39388cd02e2 0x1f744188539104a) (w 0x9b4001830d1a3e 0x6e40de40438b1e 0x10c29c80d702de 0x17540838161061a)) (q (w 0x407a808302b6 0x532015c02b0016 0x134361881f0952 0x3d408383eb0452) (w 0xac09a86970262 0x13fc06b402b8002 0x57c32988310fba 0x3d40b0856d020e))) (q (q (w 0xd740aa4043890a 0x6f2078c6d50506 0x207c0b784a90076 0x41c1868d1f0a72) (w 0x12201dc00101ea 0x171c10f81810fd2 0xc5405b88028093 0x31dc09583430092)) (q (w 0x37c093814d04d6 0x20c43b2808d1b7a 0x5842b681070ca6 0xd2c078848501ea) (w 0xdc000803b07d6 0x47201dc2830016 0x209c58880df0a22 0x49c29c87d5062a))))))) (q (q (q (q (q (q (w 0xec0de816f0b5e 0x8c4326804301e2 0x194c39e804b011a 0x2c2b6810702be) (w 0x121400080f502c2 0xc5429c403b8506 0x17c4071821502de 0x124419b81270e9e)) (q (w 0x14f4217812d044a 0x1b6c5a58c4f0ca2 0x1fe4418803b0262 0x12c0af808d0ca6) (w 0x58414184850056 0x2c2b680f5020e 0xae2005c04f0002 0x1441a4806d078e))) (q (q (w 0x85c2bd80648057 0x26201dc211063a 0x277c38d400b8016 0x51c36a80870b0e) (w 0xd5462240498aba 0x1cb4505859c80a3 0x197c2f4406594de 0x7343ea802d104e)) (q (w 0x237456281830082 0x364312803d076e 0x314016c6d504c2 0x1f740ba82cf11ee) (w 0xa404d802b030e 0x2c15e80f70142 0x4545f68376807b 0xc343ee88ed007a)))) (q (q (q (w 0x26c0158175030e 0x3dc16780c511ee 0x75c00582130142 0x1f74014802c807b) (w 0x3dc01581750006 0x41c021800b057a 0x37c16581bd0506 0xfc06b800b01ea)) (q (w 0xae0278213007a 0xac07b8dbd0135 0x1ec07a402d8016 0x3dc6de80ac807b) (w 0xae016800b0056 0x2c01580a1007d 0xb626b803c8057 0x201ecb8512b1))) (q (q (w 0x10608080c5059e 0x23ea021c5511835 0xac4988001059e 0xb3c47b406d836a) (w 0x104000806d125a 0x1b601b821a8083 0x3dc03dc0410426 0x2fa2046c001057a)) (q (w 0x2664d08dd90c42 0x398a04dc3411861 0xc340c082eb0b2a 0x16a2056c74915f6) (w 0x5c46c0828b00e6 0x5a4066407383f2 0x1cc05680e91d12 0x20c04d819f0e92))))) (q (q (q (q (w 0x1c343b780990baa 0x209440f8b4915f6 0x17f402687f91062 0x2b944bd8003061a) (w 0xa74109885702d6 0x10462c8e070506 0x129c5a5404d8056 0x207c2c88831169e)) (q (w 0x1b9c4c1800304da 0x132c015812f12a2 0xc340488bcc8007 0x132c62c89510bfa) (w 0x13400180830a92 0x1046528c591c0e 0x407b808d0056 0x372001c08d1cfa))) (q (q (w 0x415e80f700f6 0xac09a80038006 0x180c22c86f08083 0xfac36d8e1a809b) (w 0xb40de8c590d86 0x3dc07a812708ba 0x17f402081a70016 0xc083802b0262)) (q (w 0x316404983ea80e7 0x1cc152802d037a 0x2c07b804101ea 0x41c01581310bfa) (w 0xaf403640038006 0x2c07b80410006 0x2840004003809e 0x6001803f0006)))) (q (q (q (w 0x2174040400384fa 0x144c4ff8a4d136a 0x204440b880f0a12 0xaa2005c6811702) (w 0xae00082d715be 0x26fc4db808b00c9 0x45378aa915be 0x20c020cb89005b)) (q (w 0x2aa455182d700e7 0xfc2015c02b0002 0x23241d684cf0efa 0x309c11e80410002) (w 0x2ccc0058307052e 0x205c4ff82d70056 0x2aa4551880f149a 0x2e00086811022))) (q (q (w 0x256c48285f90551 0x2a8c16a80728057 0xae01580011552 0xac62180891aad) (w 0x293440b89ff184e 0x20445548aa3101e 0x3b2005c00b0d02 0x30a005c00b00a6)) (q (w 0x40c0418541004e 0x2e0436f8b110212 0x1c9c5fc81a50a32 0x27fc52687cb0116) (w 0x2a845548a6f0f46 0x204440b880f1032 0x19342c786810012 0x256c425893712b2)))))) (q (q (q (q (q (w 0xb2013c00302fe 0x2aa45518b89149a 0x205c40789ff0106 0x417086811022) (w 0x26d42a0836c8057 0x2a8c4078a4d0112 0xac34088111552 0x9e0058027184e)) (q (w 0x1aec50584e10009 0x20444078a4d13ca 0x3b408581250d02 0x23c4a140058146) (w 0x29bc60780651222 0x22442a284428057 0x243968a0b04e6 0xac4da894506da))) (q (q (w 0x205c4ff8a6f181e 0x2a8c40789e5149a 0x310c34088111552 0x12940058005004e) (w 0x1d8c1ab80ea800b 0xa1408982ad0106 0x3192004c36f14d2 0x12641ce8083110e)) (q (w 0x2044554800b86ba 0xae0028681004f 0x60c0d880151495 0x221c0b18b050912) (w 0xe7469685a70bd6 0x2aa413082e10b1e 0x5600086811022 0xc942f580a713d1)))) (q (q (q (w 0x140c6c08b790dbe 0x204453780150932 0x253c340826102ae 0x56000817f12b6) (w 0x44b781571381 0x8f2016c0950112 0x12d423183c704ca 0x2b4c009852b00ba)) (q (w 0xb5c53480ef1192 0x2a8c01640418002 0xac34088111552 0x2512016c005002a) (w 0x5401580890952 0x2a8c407802d000a 0x5634088111552 0xae426808912dd))) (q (q (w 0x76c7128c8d1609 0x14ac4fe8293028e 0x4142cf8a8708d2 0xb6000826105c2) (w 0x5ec0bb8d8104f1 0x1ac07e40538002 0x66400081570082 0x293440887011552)) (q (w 0x862020c681101e 0x349c09587ab0322 0x10408582730aca 0x29344f28c350e4e) (w 0x204440b880f13fe 0x45c2b684a50d02 0x54079858f0146 0x2424c4015800a))))) (q (q (q (q (w 0x82004c35d093a 0x17e44ae8041980a 0x342c0bf895b120a 0x203c526881713fe) (w 0x2a8c044405d8002 0x1ae34088111552 0x270456f8041137d 0xb5402e809500d6)) (q (w 0x20445548aa31a16 0x2453480150d02 0x253a020c001000a 0x24020802b8056) (w 0x3e44a84041800a 0x32ac08f88e902b2 0x19344668493031a 0x256c482805d126e))) (q (q (w 0x29f44088aa902fe 0x203c526881713fe 0x30dc20c405d804e 0x440c280c907ae) (w 0x349c60f854b1122 0xdb4090827313c2 0x26c0448913128a 0x1294013805d012a)) (q (w 0x203c4f28a4d000a 0x1a044088aa91546 0x2a008c041002a 0x2aa400280110056) (w 0x2b4a005c6811022 0x17c4fe8a770152 0xb5468589d5041e 0x385a008c0010376)))) (q (q (q (w 0x383c53b852b02f2 0x1df41a7855b03b6 0x46858a690022 0x5cc5ed40118daa) (w 0x293440b89ff01e6 0x440cc4027901e 0x279a013c681004e 0x9c085812504e6)) (q (w 0x2c07980a3015e 0xf5a002c005002a 0x122c068400b813a 0xc4437183a30412) (w 0x203c5bc86a31a5a 0x2aa42c78a6f0116 0x5612b86811022 0xa0a013c12b0aa5))) (q (q (w 0x2a4c0134005800a 0x29344f285651122 0xd8a013c33d04e6 0x19400a402b800a) (w 0x29bc045881713fe 0x16c44078a4d0b1e 0x20445548aa30112 0x14163802b0d02)) (q (w 0x6da002c00501ba 0x27945268811067a 0xde41564015901e 0x212404a89488057) (w 0xc04586228083 0x456f895c80bb 0x1ae284896c80cb 0xb5c06d40739c06)))))))) (q (q (q (q (q (w 0x2544ca407b8002 0x2543c18c1e8103 0x7d45a640898082 0x38d472181391662) (w 0x2044a9408d8dbe 0x23e139824a8103 0xe9c0a540919292 0x257c4a889531502)) (q (w 0xc35086a3021e 0x105c23540939a66 0x9840dc8aed0772 0x4410940998b8e) (w 0x250c04789588143 0x7ba051c0050b56 0x32fc03b841d172e 0x17a40d685c31b82))) (q (q (w 0xdc24e84990912 0x26600080990c72 0x203c52689e50145 0x140c28480990d02) (w 0x1432680830baa 0x15dc4ec80788147 0x360412f80b118fe 0x431c86d50132)) (q (w 0x1a941838213014f 0x28600280a10146 0x264053852b064d 0x2ddc05040998002) (w 0x3046d182128143 0x40508c050c1e 0x171c14640a18506 0xfe42f440a38002)))) (q (q (q (w 0xecc0f8806100ee 0x6ec0d48e1f0162 0xb5457f86390daa 0x28402740a78002) (w 0x5415080948143 0x10404d8091183e 0x175400285ab007a 0x29344088a6f0106)) (q (w 0x56340880f13ca 0x142d5809112bd 0x4c0d08dc6807b 0x126401481d3172e) (w 0x342c029803705c2 0xf445580418002 0x1b0c25285d5002a 0x203c4f28a4d000a))) (q (q (w 0x22200ac0a10d02 0xf4044c80f13ca 0x279452680830baa 0x24c048c681101e) (w 0x2aa40d986c3002a 0x284340881114de 0x190c3f84015800a 0xecc08d80770127)) (q (w 0x416a8251105a 0x212c0e08904812b 0xf400186810112 0x20c2ea8485012a) (w 0x1a0440789e5149a 0x1400a80a1018e 0x46c04980d4807b 0xb54128882d14c6))))) (q (q (q (w 0x24460e40898002 0x20445378083007a 0x5406380890d02 0x7c200ac0050142) (w 0x17c1fa85e900f6 0x2a5407788c90c86 0x13a01ec00114aa 0x17f46584015802a)) (q (w 0x7bc0fe801e80f7 0x301409483cb00f2 0x18e401b8d0b14d2 0x34c00282130002) (w 0x13c00a8b0f002a 0x12740068498803f 0x2064298080801b 0x380c281850f001a))) (q (q (w 0x29bc041801500e6 0x3600f86811022 0x164400acae700b9 0x1b7c351810f12ba) (w 0x1c200fc8871962 0x470a816319ea 0x1ce047894680bb 0x1644111856d0425)) (q (w 0x1cc34088111552 0x279452680050b56 0x20445548cb1101e 0x1ce00688870d02) (w 0x2044554801f00ba 0x1b7c35183070d02 0x1214326800d110e 0x8f96ee)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,53),(2,126456320434232),(3,128658296471663),(4,8302003224199654989914),(5,37782953604471292107653124),(6,1058448175403049016),(7,15704997979),(8,8892344071655957995703),(9,13825851550),(10,7708197100478153795519596789465092),(11,8560068465856640999560),(12,477902286040486009566215258268),(13,5977456734395329339483),(14,123709487759450),(15,14021128906141946847290),(16,596758434229916221888481525918),(17,3925083617560566476540705699400723282578841604),(18,195720250761257),(19,124825133055443863945543735),(20,137),(21,8191345273358091763802),(22,633898146196749706356252459177),(23,124),(24,237712598388891333078536126468),(25,596758736461348602051422593211),(26,1603402427918024811),(27,127008694264015),(28,229261395722338),(29,42540103353333192141736384283379417261),(30,581901641826377310421101502633),(31,1572984),(32,594281042625091020085534400681),(33,210012559859743),(34,105563922088092),(35,36270652577777240387076114),(36,72846082635005607900831903),(37,15704457325),(38,4612194985664594944073),(39,214),(40,968376736571383967),(41,1013427025489469596),(42,1842014031989407748),(43,1753209),(44,113813078171738),(45,1080992568463507576),(46,107603031891226587076468857),(48,13691617436),(49,1044962119425368233),(50,15385638502053501182010),(51,4612194976868434878468),(52,869297544567791780),(53,1008911878036627547),(54,8523409190180424712375),(55,222656339492894),(56,15704465514),(57,253200323461683139452179583537265840185400),(58,12886392889),(59,959373385405841557),(60,117111008960674),(61,195721459277829),(62,1752110268949184542),(63,23576378033471526839533598),(64,113950113890699564274114644),(65,1925210),(66,68010010277526237934272670),(67,8892344070555909496992),(68,8671014676765062209719),(69,1711563579859943469),(70,7748821412441437157201566556962941),(71,596751481356728722215106461752),(76,4888645093211510583210685727514806),(78,1769983380348436484),(79,15638249640),(81,8892389116448324722857),(82,7822248249101363986583),(83,328071418704598586963209698346385024671912),(85,475425196925424183191956381832),(87,11275305000),(90,990909029030469794),(92,8053801018),(93,1015929),(94,864795044787617948),(95,3579060195906585813017),(98,1015832),(99,16108036264),(101,16108036326),(103,1342130966160039973),(106,968380584794800279),(107,15436021862),(111,983064),(114,633898146602650122576448626857),(115,71032915189935411398230174),(119,106115154436265),(124,89463204123841691059011609),(125,115461271264317937359962208),(130,72846082585455016682102953),(134,1531994),(136,14228062292),(140,14362280022),(147,983112),(148,8892371088304913178782),(152,16107110512),(153,16108011712),(154,16108011640),(155,8486340043500696617042),(159,115456548208702953215082526),(162,131956832108628),(164,131956831862838),(165,881445951772531728233001189404),(166,12214796342),(167,15385665550040081219658),(168,107605835413450544845873187),(174,102266259726501),(175,15704457322),(176,983045),(178,1603340848153141321),(182,16108011544),(190,72846488364281742715338916),(196,508966137359884361),(201,6912663599),(203,20771641885506632210699051339773968388),(211,15033368672),(212,1040449174016286883),(213,188186835276727959201666768919),(221,8892344068356080853173),(222,11275272232),(224,2535600816101477954887779837353988),(225,105565532897448),(227,940872212958153028138019700740),(228,114852564986300248021753860),(231,596756921522908011636685324451),(233,131955825451205),(237,9445818456959310553295),(243,102266796179507),(249,4746658321255195987923600290365594),(251,563003836001263689),(255,1080990365681426472),(256,4888650045273899125586748323143849),(260,1747438439814627332),(263,72846082585455016682127541),(265,224),(269,8523364149236348682423),(270,14228062277),(280,15704457315),(282,869297544702107805),(283,13135162773048858689590),(284,7084396501102119682212),(294,104575551798932478733279283),(296,1044962119492493475),(298,7896062250843532247191),(308,37781809897340870790176772),(311,1013432525530710106),(315,1783467236833591300),(321,212),(322,123709488152666),(327,1835222),(333,948299853193923863182257569851),(344,8781690619464139595927),(364,8560113508450185797768),(366,927847638392807574),(377,1715972625379713127),(400,869297544567824553),(403,112163139592373),(411,213860246470686),(412,8560329699925742239912),(421,113262651236539),(428,122609976598618),(430,123709890928730),(431,113812272791734),(439,123710025162842),(440,123710025097306),(446,121510330736730),(457,217708537167902),(459,563010433809350718),(471,13691822274),(472,195724143591492),(473,7121267470700773654676),(489,1873598612337680487),(499,1751936541212688388),(501,12483231802),(511,8560329694975859384478),(514,1835220),(536,15827743316089871400992),(537,12765561280206010441799),(544,23576857671343687828996100),(545,23576857594774246886965252),(557,1013423178809458849),(582,215509514051643),(596,1860104847563882551),(607,441404446032224311),(608,14363033721),(615,1058464123825193155),(629,1787979085415464964),(646,14765695045),(659,7748821340807896200923446633545732),(670,1657393389933281360),(673,71939609662749817773220023),(679,210014304919631),(690,210013029621815),(692,62129588224062),(695,1612349146650714147),(716,213861655527428),(729,1711436585461620827),(743,990909029768667298),(752,594249001847615632919595925564),(760,13577312605488443662409),(768,13134590733973237112873),(770,14021182889409192509485),(785,22971841336692315527544836),(819,8892380105951139299488),(865,8671010164367865340073),(877,131957099790447),(880,222855202075917003447540531204),(881,237712598388891330330898038788),(882,869297544567791779),(884,131405465510039),(885,8892375605649576747166),(896,3416427),(901,93695551328666362029875225),(905,231453774987314),(918,1711436584387567645),(927,508966135480573993),(941,3481963),(947,15033704603),(951,3383611),(958,113262651236535),(963,3383643),(965,3023205),(971,8855491066420986871864),(974,3219787),(977,3416411),(983,3449173),(996,72844901930781155104465056),(997,3514721),(1000,9445746393866909114528),(1002,3481957),(1005,126457663250629),(1041,195720318378052),(1057,1603407919570575428),(1075,14094393464879741386811),(1091,15704498285),(1124,959378883769442473),(1128,3481969),(1268,72846082535912671397879968),(1279,3481959),(1285,210013230948383),(1293,1630365194897940522),(1297,195720318345252),(1307,563010433809391707),(1313,195719982514212),(1318,3383679),(1322,1067470222628659369),(1329,869299193969549462),(1332,123709488029855),(1335,3416445),(1342,3481897),(1353,25636233278),(1361,23892639749),(1364,3416421),(1367,4612194979067458134084),(1371,113262516822174),(1375,869297544769233046),(1383,25637543998),(1385,123710025162926),(1391,1878102211830980715),(1397,27918278712),(1405,3449189),(1406,100066833408057),(1407,959372835851509917),(1409,1085495069048692899),(1410,828759099802173604),(1412,11476992165),(1415,14228652153),(1416,208915598762076),(1420,4058562950183015301158),(1425,131407411994782),(1429,13577312605488510935113),(1431,11437260581316170539030),(1436,14094352926437996282007),(1442,1071983718196240547),(1444,210014304690223),(1445,210014305083486),(1447,227055728476210),(1449,1071984270166532259),(1451,3449191),(1453,3449143),(1456,13208364209366475661353),(1458,563010432869826620),(1459,208915598680141),(1462,8523364145387386757278),(1466,11437260581316170539046),(1468,563016481123303480),(1476,15705358435),(1483,8302025743298779947167),(1485,4169459615996366512183),(1486,1715924790449496119),(1487,1040435979809480854),(1490,208922041360492),(1497,122060220784835),(1498,100066363891861),(1502,196819493969961),(1509,123159329734855),(1511,1711436585126076507),(1520,954863184681533497),(1532,210013230915615),(1538,132507057873052),(1543,208915598368813),(1547,1720437187243630647),(1555,15033958521),(1559,1612347497383387177),(1565,14362566807),(1575,210014305083454),(1580,1040437629345521833),(1591,1603340846676647972),(1594,105564391546937),(1596,102266125508775),(1608,842274297670394025),(1621,1603350193733214249),(1624,23891640325),(1642,1044962122244219075),(1650,107214598815895),(1652,968387181864665239),(1654,1711436585126027349),(1658,195721459228708),(1669,123709353795741),(1671,131956831395864),(1700,563010433742258268),(1715,1013430876867526815),(1716,72846562344937564031951017),(1722,117660831694999),(1723,117661100269719),(1728,123709890928812),(1742,127558852403371),(1744,1040432131384615062),(1746,1878069771338784859),(1750,113812339941562),(1752,1040435979809628329),(1755,8523364145388058042551),(1758,1085494516742807721),(1760,1071983719337189542),(1761,991317),(1795,131955757621360),(1802,869298094457921700),(1803,918840439138066596),(1812,206721072414841),(1818,1711499815500619836),(1848,846777897163530409),(1866,13577366650333441122352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473737 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x34443807316f1 0x24e006800e8123 0x36dc2a1408f811e 0x23e0478282812b) (w 0x1a8c5bc864d00e5 0x221c340881114de 0x18c4a78073801a 0x142e38485011e)) (q (w 0x1cc03240638002 0x204410980090386 0x23c00680630d02 0x34007804f090a) (w 0x25940b289668013 0x18e4438aa912e2 0x34047800915d6 0x3ec5a481c68013))) (q (q (w 0xc1c02e809110ce 0x32c44078a4d0f2e 0x20445548a6f003e 0x221c00484850d02) (w 0x100c1d7405d801a 0x1b8c0638cd50932 0x1402e856d0082 0x221c6588b790a06)) (q (w 0x2aa4537801f061e 0x343cb86811022 0x24c02784850012 0xcec567809480bb) (w 0x2db2032c0011b62 0xadc53184bb06a2 0x1ce052800105aa 0xb5403280c704a2)))) (q (q (q (w 0x12941b78027046e 0x42b68a4d000a 0x234554801f0982 0x29bc4078a4d0e02) (w 0x3402e86811022 0x143c04040058012 0x2de4340805d000a 0x1600688870012)) (q (w 0x2cac32784e90061 0x2d2c242814f0c0a 0x18c4b989650c42 0x2934658800512e2) (w 0x203c5548a6f11a2 0x2de40878811102e 0x221c00487970d02 0x110403e4005801a))) (q (q (w 0x2ac06a40098412 0x68c6d08dc10052 0x31a006c00105ae 0xba00fc0890d86) (w 0x13844884005800a 0x33a416e402785a2 0xb4447a40318002 0xd645d9405d9222)) (q (w 0x19663c8b0480c7 0x1f610980110505 0xa140ed87db0931 0x2322040c6d506ba) (w 0xd7c55b8147010e 0x342c029802d160a 0xb600082610daa 0x1f40168dc317c1))))) (q (q (q (q (w 0x21e1098005057a 0x14043807d15f9 0x90c22d407d80ae 0xc9c08289e906be) (w 0xdc413740878002 0x23603e8c268113 0x974582819b0109 0x342c0298295017a)) (q (w 0xaf4027800114d2 0x2c3c03e808d000a 0x1f40028c7500fa 0x1f6002807d00ea) (w 0x21605782d10189 0xf342ad8b4500e5 0x446de821b0c7e 0x301405340738002))) (q (q (w 0x40ce81ce811b 0x18fc232866e811f 0x8045e585ba8123 0x171c52a82610cde) (w 0x232400040938002 0x2541be85ce812b 0x221c049861d146e 0x24e00080a300f2)) (q (w 0x26e0a482c902d9 0x32c01482d90b9d 0x1f410988c90a56 0x136c0a240a18002) (w 0x28603e816d0142 0x28403e809b0009 0x36041928e708137 0x15c020c0010082)))) (q (q (q (w 0x84c03e8005057a 0x7fa04dc2830136 0x2160428d0f05a2 0x214109806d00ad) (w 0x1457e807d057a 0x34027409b8136 0x36c46d08dad0dd2 0x26c03a807d0266)) (q (w 0x26c63a8001000a 0x1f60868005800a 0x203dc07b10c9 0xb84000409b85ae) (w 0x28e18d80008143 0xb4a052c2970001 0xa5400040a78006 0x2ae16a80008153))) (q (q (w 0x2056ca630001 0x2bfc00040af8f92 0x2de11a80008163 0x205ecdb10001) (w 0x385c00040c19b42 0x31611c80008187 0x2065c3b30001 0xc31140cd95be)) (q (w 0x34e190800081a3 0x206aca550001 0x1dc00040d99a16 0x36e107800080ef) (w 0x206ece150001 0x1b94000406980d2 0x3a60dd800081c7 0x2072c0e50001)))))) (q (q (q (q (q (w 0x173c00040b5816a 0x1e603c800081d7 0x52a000c0190001 0xc0cb40198006) (w 0xe00181c081db 0x221c078c6970009 0x15341a286bc81e7 0x2be3b380ae81eb)) (q (w 0x1f5407588271749 0x58c0788b890b4a 0x14071809500d2 0x143400c406981e6) (w 0x204401c84988033 0xe65bc86810a06 0x25c44b780cd07a5 0x1d401c40f78136))) (q (q (w 0x1a40788b8901ee 0x82034c28301e6 0xe2010c0330092 0x31d401c403395fa) (w 0x23dc17988f881e7 0x2bf402e8027179e 0x221c0348039057a 0xca013c0f11712)) (q (w 0x221c03480270022 0x13c03e80f11712 0x2e24443806901e6 0x52013c28301e2) (w 0x20445548a6f1546 0x1e5c5bc8681021e 0x221c5c48027010a 0x1a400282ed01e2)))) (q (q (q (w 0x1b5405781f2802b 0x35404880e50696 0x38c04a80d304c2 0x9e00280a30b8e) (w 0x1c2012c02501a1 0x20442818aa9006a 0x4457e868116f2 0x13c00a8027110e)) (q (w 0x1ca013c0f10426 0x9c14140338156 0x196c32e8582804f 0x5c0e88ad31b02) (w 0x14c0ce8b531606 0x171c66a80d900f2 0x54109802900ae 0x2de4035807c802f))) (q (q (w 0x221c013801718ea 0x2ce45cf402981e2 0x2db4333835300f2 0x1bac00980450796) (w 0xdc0028a690252 0xec4062403581b2 0x5424c839d006a 0x2aa44078a4d0a06)) (q (w 0x204453786a3060e 0x5c63a8b790d02 0xa40788887004e 0x241c0128970802f) (w 0xa0c00b804e804b 0x25429580ea802f 0x3b4481402781c6 0x1ec7038afd0006))))) (q (q (q (q (w 0x2bf434088111552 0xa600b80150b56 0x1aec4db80cd1061 0xdc158861d146e) (w 0x14419d8013079a 0x26c06080bd1922 0x1f40788887000a 0x106c0754035802a)) (q (w 0x1dc1d683cb0736 0x2840718095014a 0x2aa400c40398146 0x204428185130a22) (w 0x1d47148b790f2e 0x5400280350072 0x1f40788887002e 0x6a00cc0570366))) (q (q (w 0x14458483050002 0x2ac06e8349157e 0x9200dc0a3016e 0x144c2888aa900f6) (w 0x1a045bc87971022 0x5c00282ed18ea 0x6403e80f1110e 0x244400189b8804b)) (q (w 0x4c6ce80008007 0x74c0308d6701d6 0x126406c834b018e 0x3440fc8003006e) (w 0x14242888aa900f6 0x1e5c40885030a26 0x6c57e868116f2 0x5400282ed004a)))) (q (q (q (w 0x3c44438485002e 0x952001c01900fa 0x3741a48abf1612 0xa400280a30156) (w 0x1f400c8003004a 0xe05d8283090a 0x160b384eb169d 0x12a00ac00302c1)) (q (w 0x282c22140178106 0x20cc6558b670e5a 0x2d6c3198aa914de 0xb143858b190eca) (w 0x540c9818d067a 0x13a00cc0df005e 0x9614182130102 0xfd42f4815d00c9))) (q (q (w 0x98407780310c76 0x254306805f0142 0x57c0038d488053 0xa3a018c003005e) (w 0x38405340298052 0xf9c0c88b750556 0x303c04e82090eda 0x29bc6d28b670e5a)) (q (w 0x11fc419883116b6 0x4dc19e85650902 0x6cc014814d03ce 0x14242a0803101ae) (w 0xc1f58025034e 0x10c2014c02f002a 0x72422088290286 0x182450586bd027e))))))) (q (q (q (q (q (q (w 0xd601780150c0e 0x1f2c39680230015 0xd4418883714de 0xbc00a86090c0e) (w 0x93400283928017 0x1e1c50586bd1446 0x209440f883115f6 0x14242c78bcf1b4a)) (q (w 0x5431a86330a82 0x137c0054005805e 0x14243198635000a 0xc01783eb0a82) (w 0x290c1ea800a800b 0x16b40b184eb0866 0x37413b8bbd0ade 0xc4457d8b570f46))) (q (q (w 0x181c4198831060e 0x28dc35c8b650c12 0x1504284858f000a 0xc017801507d6) (w 0x6f40d380d701be 0x79c00c40058006 0xa40de8005029a 0x940d380d70c9a)) (q (w 0x1a5c202800307d6 0x69c28485410062 0x160178003004a 0x2e00880a10059) (w 0x27c07c82470cd9 0x57c30e8c05024e 0x29f44ff8c2f16c2 0x6f40c6870b0ed2)))) (q (q (q (w 0x79c06c833d0016 0x35c2c78011029a 0x1406f83eb0daa 0x2e141804f0006) (w 0x1f4200cc0270505 0xec1a5836b08ce 0x2a424c8d8102fa 0x178c0b1839d03b2)) (q (w 0x2aa43808cf51086 0x1c0a68c2f0fba 0x84008815f0096 0x6f405186d50b1e) (w 0x13c001802f01ae 0xa0c002800b0032 0x5a002c003007e 0x23c04940078006))) (q (q (w 0xbc00281a70142 0x2e001803f0006 0xeb42f48b090185 0x3c60284cf07fa) (w 0x2d14065807700c6 0x2c410d863f079a 0x2c14780050156 0x2a4c5fc80088023)) (q (w 0x6aa004c015067a 0x33d44118b2f0716 0x20cc57d8b5b0e26 0xcf4607872d0012) (w 0x1b82004c02f058a 0x2cbc0a8838b0192 0x2bec5ad87131046 0x49c0fb8009104a))))) (q (q (q (q (w 0x1c041815f0462 0xfac19e81e7090a 0x37c0de814d058a 0xc0178015094a) (w 0x13ac2cc84be800f 0x614064820904ee 0x2cbc5b38c0f0e5a 0x20c45ad8a6f0546)) (q (w 0xcf42a085651066 0x260178015058a 0x2400380bf0231 0x440a681e7058a) (w 0x6f40d383eb01be 0xc01f80030016 0x19d42348086800f 0x36f406a86d51ad2))) (q (q (w 0xfc00285c704c2 0xaa004c003000e 0x36c61d8d75027a 0x140558073015a) (w 0xf2402c84528017 0xd3c3be80890c7e 0x3a4002835d0016 0x2c046800e8017)) (q (w 0x2c40d480cb00ee 0x1c00280ab00e6 0x2ed42c340098012 0xdbc1ae801d093a) (w 0x1460280988017 0x1b54005800f01b2 0xfc0278009000e 0x6c12a40078006)))) (q (q (q (w 0x339425c40099612 0x7b4000400b8796 0x4c06c800b00f2 0xcc01b80490696) (w 0x13c1098005000e 0x61418003007e 0x1600080030261 0x14088821d155d)) (q (w 0x4d2003c003005e 0xba005c0030002 0xf2008c0050bfa 0x4e0058001003e) (w 0x4c1ad800d1aed 0x26c09d80e71646 0x2c06080bd0346 0xbc5ce85b2801b))) (q (q (w 0x1040274013800a 0xfc0508013034e 0xfac041800d029a 0xa0c00580010006) (w 0x58c1ff400d8d2e 0xe740e985a9172e 0x207c35085030932 0xdc25480790f9e)) (q (w 0x4c06f81a7058a 0x6f400f8339029a 0x3406383eb0bfa 0xbc000800b0106) (w 0xfc02780050006 0x1adc18140138006 0x8243a6804d019e 0x1bc02380970166)))))) (q (q (q (q (w 0x18046378495066e 0x1ebc3b7854b0a9a 0x1654033873f15f6 0x209440f86790b26) (w 0x11cc2878ced000e 0x444093821d0106 0x6f42ea83eb0026 0xbc00285fd001a)) (q (w 0x1e34b8003002a 0x36003800302bd 0x117429e80cd0ff1 0x1b6c03681a7024e) (w 0x14006802f0156 0x1c00580030002 0x2d41c283ec8027 0x1234134879d0bc2))) (q (q (w 0x20c40d485f1189e 0x624066835d0ff2 0x4c08c812700b6 0x4411886db0156) (w 0x2c0178001001a 0x1c0018005002a 0x5e00183eb007e 0x1c4c3ad82f50bc5)) (q (w 0x313c2938825104e 0x11c414d854f0086 0x3400886db0232 0xc002802f002a) (w 0xfa00cc001000e 0x5c08880190026 0x1c00183eb0462 0x434007c007001e)))) (q (q (q (w 0x316400480dc8027 0x2ac55f83490146 0xfc00780130016 0x10ac5cd40098006) (w 0xc4402a87a107da 0xe442048e35181e 0xa6c1cb856914de 0x1b6c60b833d1062)) (q (w 0x41188009029a 0x440028003001a 0x2e4003802f002a 0x13b42b4400b8006) (w 0x305c19e829b072e 0x2c004814d0db6 0xbc00680050462 0x400180070022))) (q (q (w 0x18143c5808a801f 0x38d4289851101a2 0x8c400586db1622 0x54002802f001e) (w 0xc00680070002 0x115c0fd807e8023 0x286c07a86bb02a6 0x293467a853d1d2a)) (q (w 0x207c57d88d10eb6 0x49c0088825104e 0x2c004814d0db6 0xbc0068005001e) (w 0x380030002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h76 h100 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473737 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1067 6),(R Z1901 u69 69),(R u50 Z2766 50)⟩,⟨⟨(R u71 Z313 71),Z3951,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1280,(R u57 Z2083 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4032,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),(R Z2324 u105 105),Z3373⟩,⟨⟨(R Z896 u114 114),(R Z4107 u100 100),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1638,Z2476,Z3603⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3874,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u70 Z1947 70),(R u63 Z2808 63)⟩,⟨⟨(R u1 Z386 1),Z3975,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1339,(R (R Z2168 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z4050 u32 32),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1512,Z2356,Z3424⟩,⟨⟨Z931,Z4127,Z931,Z931⟩,(R u50 Z1699 50),(R u50 Z2548 50),Z3670⟩⟩,⟨⟨⟨Z161,(R Z3903 u76 76),Z161,Z161⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z2839⟩,⟨⟨Z466,Z3993,Z466,Z466⟩,Z1378,(R u44 Z2226 44),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z746,Z4068,Z746,Z746⟩,(R u63 Z1550 63),(R u63 Z2385 63),Z3512⟩,⟨⟨(R Z977 u52 52),Z4154,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1763,(R Z2645 u123 123),Z3739⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3929,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1207,Z2034,Z2897⟩,⟨⟨(R u44 Z537 44),Z4012,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1412,(R u44 Z2242 44),Z3318⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4087,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1614,Z2421,Z3570⟩,⟨(R Z1025 u5 5),Z1857,(R Z2721 u61 61),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1076 6),(R u6 Z1914 6),(R u50 Z2771 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3957,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1293 u58 58),(R u44 Z2121 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),(R Z4036 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1486,Z2332,Z3380⟩,⟨⟨Z903,(R Z4111 u100 100),Z903,Z903⟩,(R u1 Z1647 1),Z2485,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3878,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1122 7),Z1958,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1347 u59 59),(R u44 Z2174 44),(R u125 Z3187 125)⟩,⟨⟨(R u7 Z703 7),Z4054,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1520,Z2362,Z3443⟩,⟨⟨Z939,Z4132,Z939,Z939⟩,(R u50 Z1710 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3696⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3909,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1170,(R u71 Z1999 71),(R Z2857 u127 127)⟩,⟨⟨Z477,Z3998,Z477,Z477⟩,Z1385,(R u44 Z2230 44),Z3304⟩,⟨⟨Z781,Z4073,Z781,Z781⟩,Z1561,(R u63 Z2394 63),Z3519⟩,⟨⟨Z986,Z4159,Z986,Z986⟩,Z1784,Z2682,Z3757⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3933,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1215,Z2051,Z2904⟩,⟨⟨Z590,(R Z4018 u76 76),Z590,Z590⟩,(R Z1422 u76 76),Z2278,Z3323⟩,⟨⟨(R u50 Z854 50),(R Z4092 u32 32),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1618,(R Z2433 u127 127),Z3577⟩,⟨Z1035,Z1866,(R Z2749 u113 113),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2793⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3961,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1309,(R u44 Z2128 44),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z661 70),Z4040,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,Z2337,Z3386⟩,⟨⟨Z913,Z4117,Z913,Z913⟩,(R u1 Z1658 1),(R u57 (R u50 Z2493 50) 57),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R u63 Z2821 63)⟩,⟨⟨Z427,Z3985,Z427,Z427⟩,Z1365,(R Z2196 u59 59),(R u125 Z3194 125)⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2369,Z3477⟩,⟨⟨Z950,Z4137,Z950,Z950⟩,(R (R Z1743 u100 100) u114 114),(R (R Z2618 u52 52) u59 59),Z3713⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3916 u100 100),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1189 u32 32),(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,Z1395,(R u44 Z2234 44),Z3308⟩,⟨⟨(R u1 Z795 1),(R Z4078 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1566,(R u63 Z2401 63),Z3546⟩,⟨⟨Z1000,Z4165,Z1000,Z1000⟩,(R Z1795 u100 100),(R (R Z2697 u100 100) u114 114),Z3776⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3939,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1226 57),(R u57 Z2067 57),Z2909⟩,⟨⟨(R Z602 u5 5),(R Z4022 u76 76),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1431,Z2287,Z3331⟩,⟨⟨(R u50 Z863 50),(R Z4097 u32 32),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1623,Z2437,Z3591⟩,⟨(R Z1051 u69 69),Z1879,Z2756,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R u70 Z1938 70),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z377 1),Z3970,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z674 70),Z4045,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1505 u32 32),Z2345,Z3412⟩,⟨⟨Z924,Z4121,Z924,Z924⟩,(R u65 Z1679 65),(R u57 Z2502 57),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2833⟩,⟨⟨Z437,(R Z3989 u32 32),Z437,Z437⟩,(R Z1373 u123 123),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4064 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2377,Z3505⟩,⟨⟨(R Z973 u52 52),Z4143,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1749,Z2639,Z3729⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3920,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1198,Z2023,Z2888⟩,⟨⟨(R Z521 u76 76),Z4008,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1405,(R u44 Z2238 44),(R Z3312 u127 127)⟩,⟨⟨Z814,Z4082,Z814,Z814⟩,(R Z1583 u127 127),Z2412,Z3564⟩,⟨Z1004,(R u44 Z1804 44),Z2704,Z3783⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3944 u76 76),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R Z628 u69 69),(R Z4027 u76 76),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1442,(R Z2300 u61 61),Z3339⟩,⟨⟨Z876,(R Z4102 u100 100),Z876,Z876⟩,Z1634,Z2464,Z3596⟩,⟨Z1057,Z1884,Z2761,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1071 6),Z1905,Z2767⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3953 u32 32),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1286,Z2086,Z3096⟩,⟨⟨(R u6 Z641 6),Z4033,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1454 u61 61),Z2329,Z3375⟩,⟨⟨Z898,(R Z4108 u100 100),Z898,Z898⟩,Z1639,(R Z2482 u108 108),Z3610⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R u70 Z1949 70),(R u63 Z2811 63)⟩,⟨⟨Z391,Z3976,Z391,Z391⟩,(R Z1344 u59 59),(R (R Z2169 u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4051 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2358,Z3425⟩,⟨⟨Z933,Z4128,Z933,Z933⟩,(R u50 Z1701 50),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3684⟩⟩,⟨⟨⟨Z163,(R Z3904 u76 76),Z163,Z163⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2844⟩,⟨⟨(R Z468 u76 76),Z3994,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1379,(R u44 Z2227 44),Z3301⟩,⟨⟨Z752,Z4069,Z752,Z752⟩,(R u63 Z1552 63),(R u63 Z2388 63),Z3514⟩,⟨⟨Z979,Z4155,Z979,Z979⟩,Z1768,(R (R Z2646 u113 113) u123 123),Z3741⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3930,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1210,Z2039,Z2899⟩,⟨⟨(R u44 Z543 44),(R Z4015 u76 76),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1414,(R u44 Z2243 44),Z3319⟩,⟨⟨Z845,Z4088,Z845,Z845⟩,Z1615,(R Z2429 u127 127),Z3572⟩,⟨(R Z1027 u5 5),Z1858,(R Z2722 u61 61),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2777⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3958,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1294 u58 58),Z2122,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4037,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2333,Z3382⟩,⟨⟨Z905,Z4113,Z905,Z905⟩,(R u1 Z1649 1),(R Z2486 u108 108),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3879,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1124 7),(R u7 Z1962 7),(R u63 Z2817 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3982,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1348 u59 59),(R u44 Z2175 44),(R u125 Z3188 125)⟩,⟨⟨(R u7 Z704 7),Z4055,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1522,Z2366,Z3446⟩,⟨⟨Z942,Z4134,Z942,Z942⟩,Z1715,Z2594,Z3703⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3911,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1176,(R u71 Z2000 71),(R Z2858 u127 127)⟩,⟨⟨Z480,Z3999,Z480,Z480⟩,Z1389,(R u44 Z2231 44),Z3305⟩,⟨⟨(R Z786 u76 76),Z4074,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1562,(R u63 Z2396 63),Z3521⟩,⟨⟨Z992,Z4160,Z992,Z992⟩,Z1786,Z2691,Z3762⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3934,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1220 57),(R Z2059 u100 100),Z2906⟩,⟨⟨Z596,(R (R Z4019 u32 32) u76 76),Z596,Z596⟩,(R Z1426 u76 76),Z2280,Z3325⟩,⟨⟨Z856,(R Z4093 u32 32),Z856,Z856⟩,Z1619,(R Z2434 u127 127),Z3579⟩,⟨Z1037,Z1869,Z2753,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1095 70),(R u6 Z1924 6),Z2794⟩,⟨⟨Z368,Z3963,Z368,Z368⟩,Z1312,(R u44 Z2132 44),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z664 70),Z4042,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,Z2339,Z3388⟩,⟨⟨Z916,Z4118,Z916,Z916⟩,(R u1 Z1659 1),(R u57 (R u50 Z2496 50) 57),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R u63 Z2823 63)⟩,⟨⟨Z428,Z3986,Z428,Z428⟩,(R (R Z1370 u89 89) u123 123),Z2214,Z3200⟩,⟨⟨(R u71 Z720 71),Z4060,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,Z2371,Z3491⟩,⟨⟨Z951,Z4138,Z951,Z951⟩,(R Z1744 u114 114),(R (R Z2619 u52 52) u59 59),Z3716⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3917,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1191,Z2005,(R Z2883 u64 64)⟩,⟨⟨Z513,Z4005,Z513,Z513⟩,(R Z1401 u32 32),(R u44 Z2235 44),Z3309⟩,⟨⟨(R u1 Z798 1),Z4079,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,Z2404,Z3547⟩,⟨Z1001,Z1800,(R (R Z2699 u100 100) u114 114),Z3778⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3940,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1229 57),(R u57 Z2070 57),Z2910⟩,⟨⟨Z610,(R Z4023 u76 76),Z610,Z610⟩,Z1433,Z2294,Z3333⟩,⟨⟨Z866,(R Z4098 u32 32),Z866,Z866⟩,Z1625,(R u44 Z2440 44),Z3593⟩,⟨(R Z1053 u69 69),Z1880,(R u50 Z2758 50),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R u70 Z1940 70),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z379 1),Z3971,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2165 u105 105) u108 108),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u70 Z676 70),Z4046,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2346,Z3413⟩,⟨⟨Z926,Z4123,Z926,Z926⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),Z2835⟩,⟨⟨Z440,(R Z3990 u32 32),Z440,Z440⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4065 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2379,Z3508⟩,⟨⟨(R Z974 u52 52),Z4144,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1752,(R (R Z2641 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3921,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,Z2025,Z2894⟩,⟨⟨(R Z522 u76 76),Z4009,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1406,(R u44 Z2239 44),(R Z3313 u127 127)⟩,⟨⟨(R u65 Z821 65),Z4084,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1584 u127 127),Z2413,Z3566⟩,⟨Z1009,(R u44 Z1810 44),Z2707,Z3784⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3945,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),(R u57 Z2078 57),(R u57 Z2928 57)⟩,⟨⟨(R Z630 u69 69),(R Z4028 u76 76),(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1450 u61 61),(R Z2301 u61 61),Z3341⟩,⟨⟨Z882,(R Z4103 u100 100),Z882,Z882⟩,Z1635,Z2465,Z3598⟩,⟨(R u6 Z1060 6),Z1889,Z2762,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),(R u6 Z1909 6),Z2768⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3955 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1291 u58 58),Z2117,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4034,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1475 u89 89),Z2330,Z3376⟩,⟨⟨Z900,(R Z4109 u100 100),Z900,Z900⟩,Z1640,(R Z2483 u108 108),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3876,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R u70 Z1950 70),Z2812⟩,⟨⟨(R u65 Z396 65),(R Z3979 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1345 u59 59),Z2170,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4052,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,Z2360,Z3437⟩,⟨⟨Z935,Z4129,Z935,Z935⟩,(R u50 Z1705 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3689⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3905,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1158,(R u71 Z1994 71),Z2845⟩,⟨⟨(R Z469 u76 76),Z3995,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1383,(R u44 Z2228 44),Z3302⟩,⟨⟨(R Z760 u32 32),Z4071,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u63 Z1553 63),(R u63 Z2390 63),Z3515⟩,⟨⟨Z981,Z4156,Z981,Z981⟩,Z1769,Z2678,Z3746⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3931,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1212,Z2040,Z2901⟩,⟨⟨Z548,(R Z4016 u76 76),Z548,Z548⟩,Z1416,(R u44 Z2247 44),Z3320⟩,⟨⟨Z847,(R (R Z4090 u32 32) u100 100),Z847,Z847⟩,Z1616,(R Z2431 u127 127),Z3574⟩,⟨(R Z1028 u5 5),Z1860,(R Z2725 u61 61),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),(R u6 Z1918 6),Z2782⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3959,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1295 u58 58),Z2124,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4038,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2334,Z3384⟩,⟨⟨Z907,Z4114,Z907,Z907⟩,(R u1 Z1653 1),(R Z2487 u108 108),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3880,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1126 7),(R u7 Z1965 7),Z2819⟩,⟨⟨Z421,Z3983,Z421,Z421⟩,Z1353,Z2181,(R u125 Z3192 125)⟩,⟨⟨(R u7 Z706 7),Z4057,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1523,Z2367,Z3470⟩,⟨⟨Z945,Z4135,Z945,Z945⟩,Z1724,(R (R Z2615 u52 52) u59 59),Z3706⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3913 u32 32),(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1184 u32 32),(R u71 Z2002 71),Z2859⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,Z1390,(R u44 Z2232 44),Z3306⟩,⟨⟨(R Z787 u76 76),Z4075,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1563,(R u63 Z2398 63),Z3524⟩,⟨⟨Z998,Z4162,Z998,Z998⟩,Z1789,(R (R Z2694 u100 100) u114 114),Z3763⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3935,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1223 57),(R Z2060 u100 100),Z2907⟩,⟨⟨Z599,(R (R Z4020 u76 76) u100 100),Z599,Z599⟩,Z1428,Z2281,Z3327⟩,⟨⟨(R u50 Z858 50),(R Z4094 u32 32),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1620,Z2435,Z3582⟩,⟨Z1041,(R Z1874 u5 5),(R u50 Z2754 50),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1097 70),(R u6 Z1925 6),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z370 1),Z3967,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1317 u89 89) u122 122),(R Z2142 u58 58),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z670 70),Z4043,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2341,Z3390⟩,⟨⟨Z919,Z4119,Z919,Z919⟩,(R u65 Z1670 65),(R u57 (R u50 Z2497 50) 57),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),(R u7 Z1973 7),(R u63 Z2824 63)⟩,⟨⟨Z431,Z3987,Z431,Z431⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2372,Z3500⟩,⟨⟨Z952,Z4141,Z952,Z952⟩,(R (R Z1745 u100 100) u114 114),Z2626,Z3719⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3918,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1194,Z2011,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z516,Z4006,Z516,Z516⟩,Z1402,(R u44 Z2236 44),Z3310⟩,⟨⟨(R u1 Z804 1),Z4080,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,Z2409,Z3550⟩,⟨Z1002,(R u44 Z1801 44),Z2700,Z3780⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3942,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1231 57),(R u57 Z2072 57),Z2911⟩,⟨⟨Z618,(R Z4024 u76 76),Z618,Z618⟩,Z1439,(R Z2297 u61 61),Z3335⟩,⟨⟨Z872,(R Z4099 u32 32),Z872,Z872⟩,Z1629,(R Z2459 u64 64),Z3594⟩,⟨(R Z1055 u69 69),Z1881,(R u50 Z2759 50),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2806⟩,⟨⟨(R u1 Z383 1),Z3972,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1322,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3158⟩,⟨⟨(R u70 Z677 70),Z4048,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2348,Z3415⟩,⟨⟨Z928,Z4124,Z928,Z928⟩,Z1693,(R u57 Z2505 57),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),Z1979,Z2836⟩,⟨⟨Z443,(R Z3991 u100 100),Z443,Z443⟩,Z1375,(R u44 Z2224 44),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4066,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1547 63),Z2380,Z3509⟩,⟨⟨(R Z975 u52 52),Z4145,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1754,(R (R Z2642 u113 113) u123 123),Z3735⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3923,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,Z2028,Z2895⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,Z1408,(R u44 Z2240 44),(R Z3314 u127 127)⟩,⟨⟨(R u65 Z824 65),Z4085,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1585 u127 127),Z2415,Z3568⟩,⟨Z1019,Z1812,Z2710,Z3786⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3947,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z633,(R Z4029 u76 76),Z633,Z633⟩,(R Z1451 u61 61),(R Z2302 u61 61),Z3353⟩,⟨⟨(R Z894 u114 114),(R Z4104 u100 100),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1636,Z2470,Z3601⟩,⟨(R u6 Z1063 6),Z1890,(R u50 Z2764 50),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R u6 Z1912 6),(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3956 u100 100),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1292 u58 58),(R u44 Z2119 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4035 u32 32),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2331,Z3378⟩,⟨⟨Z902,(R Z4110 u100 100),Z902,Z902⟩,(R u1 Z1644 1),(R Z2484 u108 108),Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3877,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R u70 Z1951 70),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z399 65),(R Z3980 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1346 u59 59),(R u44 Z2171 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z701 7),Z4053,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1519,Z2361,Z3441⟩,⟨⟨Z937,Z4130,Z937,Z937⟩,(R u50 Z1707 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3690⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3907,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,(R u71 Z1997 71),(R Z2856 u127 127)⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,Z1384,(R u44 Z2229 44),Z3303⟩,⟨⟨Z775,Z4072,Z775,Z775⟩,(R Z1555 u32 32),(R u63 Z2392 63),Z3517⟩,⟨⟨Z982,Z4158,Z982,Z982⟩,Z1783,Z2680,Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3932,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1213,Z2045,Z2902⟩,⟨⟨Z580,(R Z4017 u76 76),Z580,Z580⟩,Z1419,Z2276,Z3321⟩,⟨⟨(R u50 Z849 50),(R Z4091 u32 32),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1617,(R Z2432 u127 127),Z3575⟩,⟨Z1034,Z1864,(R Z2726 u61 61),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),(R u6 Z1920 6),Z2783⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3960,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1307,Z2126,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u6 Z653 6),Z4039,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2335,Z3385⟩,⟨⟨Z911,Z4115,Z911,Z911⟩,(R u1 Z1655 1),(R u57 (R u50 Z2490 50) 57),Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3881,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1127 7),(R u7 Z1967 7),(R u63 Z2820 63)⟩,⟨⟨Z424,Z3984,Z424,Z424⟩,Z1356,Z2183,(R u125 Z3193 125)⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2368,Z3472⟩,⟨⟨Z947,Z4136,Z947,Z947⟩,(R (R Z1742 u100 100) u114 114),(R (R Z2616 u52 52) u59 59),Z3710⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3915 u100 100),(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1187 u32 32),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z490,Z4003,Z490,Z490⟩,Z1391,(R u44 Z2233 44),Z3307⟩,⟨⟨Z792,(R Z4077 u32 32),Z792,Z792⟩,Z1565,(R u63 Z2399 63),Z3545⟩,⟨⟨Z999,Z4163,Z999,Z999⟩,(R Z1794 u100 100),(R (R Z2696 u100 100) u114 114),Z3775⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1225 57),(R Z2063 u100 100),Z2908⟩,⟨⟨(R Z601 u5 5),(R Z4021 u76 76),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1430,Z2283,Z3328⟩,⟨⟨(R u50 Z860 50),(R Z4096 u32 32),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1622,(R u44 Z2436 44),Z3589⟩,⟨Z1043,(R Z1875 u5 5),Z2755,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R u70 Z1935 70),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z373 1),Z3969,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1318 u89 89) u122 122),Z2161,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z673 70),Z4044,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1502 u32 32),Z2343,Z3403⟩,⟨⟨Z921,Z4120,Z921,Z921⟩,(R u65 Z1673 65),(R u57 Z2499 57),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z2829⟩,⟨⟨Z433,Z3988,Z433,Z433⟩,(R (R Z1372 u89 89) u123 123),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z723 71),Z4063,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2374,Z3501⟩,⟨⟨Z963,Z4142,Z963,Z963⟩,Z1746,Z2630,Z3725⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1196,Z2017,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z519,Z4007,Z519,Z519⟩,Z1403,(R u44 Z2237 44),(R Z3311 u127 127)⟩,⟨⟨(R u1 Z811 1),Z4081,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1582 u127 127),Z2410,Z3563⟩,⟨Z1003,Z1803,Z2703,Z3782⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3943 u76 76),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1232 57),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R Z627 u69 69),(R Z4026 u76 76),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,(R Z2299 u61 61),Z3337⟩,⟨⟨Z873,(R Z4100 u32 32),Z873,Z873⟩,Z1630,Z2463,Z3595⟩,⟨(R Z1056 u69 69),Z1883,(R u50 Z2760 50),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R u70 Z1946 70),Z2807⟩,⟨⟨(R u1 Z385 1),Z3973,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1333,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3178⟩,⟨⟨Z686,Z4049,Z686,Z686⟩,Z1510,Z2351,Z3417⟩,⟨⟨Z929,Z4126,Z929,Z929⟩,(R u50 Z1696 50),(R u50 Z2547 50),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R u71 Z1988 71),Z2838⟩,⟨⟨Z457,(R Z3992 u100 100),Z457,Z457⟩,Z1377,(R u44 Z2225 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4067,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1549 63),Z2382,Z3510⟩,⟨⟨(R Z976 u52 52),Z4153,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1760,(R (R Z2644 u113 113) u123 123),Z3737⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3927,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,Z2033,Z2896⟩,⟨⟨(R u44 Z531 44),Z4011,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1410,(R u44 Z2241 44),Z3317⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u127 127),Z2419,Z3569⟩,⟨Z1022,(R Z1822 u52 52),Z2713,Z3787⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3949,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1274,(R u57 Z2081 57),Z3052⟩,⟨⟨(R u6 Z635 6),(R Z4030 u76 76),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1452 u61 61),(R u125 Z2305 125),Z3372⟩,⟨⟨(R Z895 u114 114),(R Z4105 u100 100),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1637,Z2471,Z3602⟩,⟨(R u6 Z1065 6),(R Z1900 u69 69),(R u50 Z2765 50),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
