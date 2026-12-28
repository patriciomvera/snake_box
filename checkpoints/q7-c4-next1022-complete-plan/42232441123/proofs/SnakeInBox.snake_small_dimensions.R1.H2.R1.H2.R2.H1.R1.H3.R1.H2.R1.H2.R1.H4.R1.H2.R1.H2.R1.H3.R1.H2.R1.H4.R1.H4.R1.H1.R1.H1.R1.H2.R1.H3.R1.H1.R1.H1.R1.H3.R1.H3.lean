import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 1417261) (lf 120410282221763) (lf 8389501035)) (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 103916265447589) (lf 1745091) (lf 8255266875)) (node (node (lf 102815008792731) (lf 128654135607336) (lf 102815008792731) (lf 102815008792731)) (lf 8389107771) (lf 14967070923) (lf 3211535)) (node (node (lf 93469629776035) (lf 14630649946) (lf 93469629776035) (lf 93469629776035)) (lf 6644359235) (lf 1585318751787155488) (lf 3195211))) (node (node (node (lf 172037) (lf 11274616837) (lf 172037) (lf 172037)) (lf 15906218149) (lf 7315628109) (lf 69826572574827)) (node (node (lf 10134659219) (lf 12080021521) (lf 10134659219) (lf 10134659219)) (lf 104465954168982) (lf 990910679573102740) (lf 139104060407996)) (node (node (lf 6241624093) (lf 139650057355316) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 6241820701) (lf 3473689)) (node (node (lf 30239321546787) (lf 138555109113976) (lf 30239321546787) (lf 30239321546787)) (lf 117111747322053) (lf 565285) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 15435874309) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 6376005711) (lf 131407411994799)) (node (node (lf 117110136348821) (lf 15704342545) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 48934106603593) (lf 140754602934462)) (node (node (lf 4228112411) (lf 126456320278586) (lf 4228112411) (lf 4228112411)) (lf 8523341855) (lf 8523604059) (lf 3309867)) (node (lf 8486285992611741450374) (lf 127007486173379) (lf 7584145449) (lf 3359083))) (node (node (node (lf 1417373) (lf 11274616839) (lf 1417373) (lf 1417373)) (lf 97318323159184) (lf 16040714439) (lf 203417839222834)) (node (node (lf 819742003734659206) (lf 14362001432) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638576050203) (lf 136903762026697) (lf 3416479)) (node (node (lf 270367) (lf 119860995244116) (lf 270367) (lf 270367)) (lf 1144019321196298398) (lf 140202699612319) (lf 3391803)) (node (lf 58826892337187) (lf 119310502109321) (lf 109412288176133265261609002) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 129207314768067) (lf 68727060930637)) (node (node (lf 270353) (lf 917511) (lf 270353) (lf 270353)) (lf 103366442524836) (lf 1761427) (lf 1711436586065690684)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 1810525) (lf 3326223)) (node (node (lf 3557072931) (lf 128658296356966) (lf 3557072931) (lf 3557072931)) (lf 13624713411) (lf 811075) (lf 3440975))) (node (node (node (lf 1220741) (lf 12214255621) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 14832738507) (lf 69826572574799)) (node (node (lf 1237139) (lf 12482723857) (lf 1237139) (lf 1237139)) (lf 1515577) (lf 1540279456911376406) (lf 1720444884832075870)) (node (node (lf 10805813397) (lf 117659958689846) (lf 10805813397) (lf 10805813397)) (lf 851282596235411612) (lf 139103053766861) (lf 3195163)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 131407143297191) (lf 3391835))) (node (node (node (lf 237585) (lf 917509) (lf 237585) (lf 237585)) (lf 12819226791) (lf 6375989319) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 16643981329) (lf 47830433718291) (lf 47830433718291)) (lf 66524279021593) (lf 8120901719) (lf 17249059064)) (node (node (lf 6375858207) (lf 138550948364346) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 6376054815) (lf 3375413)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 925737) (lf 3285391))) (node (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (lf 3557187603) (lf 5436465225) (lf 17181909208)) (node (node (lf 31337759301653) (lf 917528) (lf 31337759301653) (lf 31337759301653)) (lf 105016045559963) (lf 52233044189259) (lf 3547567)) (node (node (lf 10805821584) (lf 136353669906516) (lf 10805821584) (lf 10805821584)) (lf 4228358177) (lf 1004422578034032798) (lf 3350935)) (node (lf 10994520702001000833058) (lf 972888033719779464) (lf 131407546245323) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 1089543) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 1679437) (lf 139104127639757)) (node (node (lf 1319057) (lf 16912449543) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 981886983818403986) (lf 116560312827956) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107765) (lf 6241869853) (lf 3277077)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 1663171) (lf 7181459523) (lf 3342673))) (node (node (node (lf 188423) (lf 13422362629) (lf 188423) (lf 188423)) (lf 7449468971) (lf 15906513101) (lf 69826438324303)) (node (node (lf 46730922074131) (lf 14227767313) (lf 46730922074131) (lf 46730922074131)) (lf 3825655849) (lf 122610110881991) (lf 1720444884026638398)) (node (node (lf 14832607389) (lf 12214730806) (lf 14832607389) (lf 14832607389)) (lf 4228341815) (lf 1135028616763703500) (lf 3522851)) (node (lf 100617059377319) (lf 47834057990211) (lf 130857387475110) (lf 3408225))) (node (node (node (lf 368645) (lf 16912449541) (lf 368645) (lf 368645)) (lf 1450033) (lf 14027448523) (lf 7584211025)) (node (node (lf 47832446984211) (lf 17046683665) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280873) (lf 8120901717) (lf 3195139)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 69825364451415) (lf 3506485)) (node (lf 101716168335497) (lf 48933703852103) (lf 8121098281) (lf 3482023))) (node (node (node (lf 1302673) (lf 13422362631) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 7583965257) (lf 8523849851)) (node (node (lf 84628054252200188107210760) (lf 98967321215016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104466222637210) (lf 12765570287955624935450) (lf 3227913)) (node (node (lf 2885984291) (lf 126458199326806) (lf 2885984291) (lf 2885984291)) (lf 1441185969645944864) (lf 6376103969) (lf 3506497)) (node (lf 129204227498147) (lf 50033081294923) (lf 130857723322538) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 1089553) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 5436448837) (lf 130307833036972)) (node (node (lf 1812111379) (lf 196625) (lf 1812111379) (lf 1812111379)) (lf 11437233557518980268054) (lf 12544200349672429617172) (lf 139104127525053)) (node (node (lf 4093911069) (lf 128654940913716) (lf 4093911069) (lf 4093911069)) (lf 95509714816837451367415836) (lf 68725718605901) (lf 3326231)) (node (node (lf 774711505958748292) (lf 139653681234026) (lf 774711505958748292) (lf 774711505958748292)) (lf 5704851525) (lf 7315677253) (lf 3490133))) (node (node (node (lf 1237127) (lf 14362001413) (lf 1237127) (lf 1237127)) (lf 91277957943850287122169894) (lf 8707854109071898132676) (lf 110620845065368920025317422)) (node (node (lf 46732801187861) (lf 14630469649) (lf 46732801187861) (lf 46732801187861)) (lf 3825639465) (lf 122609976533143) (lf 141304358756543)) (node (node (lf 2214846487) (lf 109963645616186) (lf 2214846487) (lf 2214846487)) (lf 4228309039) (lf 1135028616360984732) (lf 3457321)) (node (lf 127005338427555) (lf 113812943986883) (lf 843849) (lf 3514795))) (node (node (node (lf 1679505) (lf 1187847) (lf 1679505) (lf 1679505)) (lf 7583703085) (lf 13893198023) (lf 13577312605488510795824)) (node (node (lf 84023517546408279781031942) (lf 12214255640) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531963) (lf 5973286937) (lf 3285391)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 140200551833775) (lf 69825364418639) (lf 3424567)) (node (lf 828759099802173576) (lf 110514274869385) (lf 61030211084331) (lf 3424627))) (node (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 11363464596172608782356) (lf 114912791167120) (lf 8523833451)) (node (node (lf 50031738740763) (lf 116559507521576) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 14967087323) (lf 3260685)) (node (node (lf 87650737709102135901454371) (lf 138552827412566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4765294659) (lf 6241787937) (lf 3178821)) (node (lf 129205167022243) (lf 12175256455500821782594) (lf 1941613) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (lf 7315234859) (lf 129206375243971) (lf 68726792478797)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916265447573) (lf 1745043) (lf 8255135803)) (node (node (lf 102814874558611) (lf 11275206696) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 14967070875) (lf 3244303)) (node (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (lf 6644392003) (lf 1585317652275527712) (lf 3244363))) (node (node (node (lf 303109) (lf 11275378728) (lf 303109) (lf 303109)) (lf 15906349229) (lf 100344827939109294114947140) (lf 62129856929871)) (node (node (lf 10403094675) (lf 12080783412) (lf 10403094675) (lf 10403094675)) (lf 101167352037526) (lf 1761367) (lf 2089087)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 8389369933) (lf 3490073)) (node (node (lf 56628540153895) (lf 139654620758136) (lf 56628540153895) (lf 56628540153895)) (lf 918844288368394372) (lf 1603340847549022244) (lf 3490135))) (node (node (node (lf 79791760605864921497911300) (lf 15436128358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 5302214727) (lf 140203773485263)) (node (node (lf 954848892909928580) (lf 15704662122) (lf 954848892909928580) (lf 954848892909928580)) (lf 3825541145) (lf 66526426882133) (lf 140203706269886)) (node (node (lf 6375596059) (lf 128655343566906) (lf 6375596059) (lf 6375596059)) (lf 34638576148527) (lf 6376087583) (lf 3440941)) (node (lf 8486322021408760414342) (lf 127008023044291) (lf 6912811049) (lf 3391851))) (node (node (node (lf 1679517) (lf 11275395112) (lf 1679517) (lf 1679517)) (lf 3691421747) (lf 16040845519) (lf 2039929)) (node (node (lf 963857191810515078) (lf 14630469656) (lf 963857191810515078) (lf 963857191810515078)) (lf 94905178124558541550665770) (lf 119311374647496) (lf 3449251)) (node (node (lf 2214830105) (lf 126458065109076) (lf 2214830105) (lf 2214830105)) (lf 1144019321196232862) (lf 140202699579599) (lf 3440955)) (node (lf 58827831877675) (lf 119311039013001) (lf 109411845445267746617638954) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 401425) (lf 1106032) (lf 401425) (lf 401425)) (lf 103366442524820) (lf 1794243) (lf 1711436586065559612)) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 6241869909) (lf 3178773)) (node (node (lf 29140078370853) (lf 15435956326) (lf 29140078370853) (lf 29140078370853)) (lf 1614019) (lf 811043) (lf 3178833))) (node (node (node (lf 1351813) (lf 12214902838) (lf 1351813) (lf 1351813)) (lf 4228259887) (lf 15906480331) (lf 69826572574767)) (node (node (lf 1269907) (lf 12483436602) (lf 1269907) (lf 1269907)) (lf 3825655861) (lf 12617996333166656798742) (lf 1720444884832075838)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 1135011022429847708) (lf 139103053766813) (lf 3244315)) (node (lf 88859811120685952352403462) (lf 47833655337027) (lf 15973802182) (lf 3440987))) (node (node (node (lf 368657) (lf 1089648) (lf 368657) (lf 368657)) (lf 16040452263) (lf 7449731143) (lf 1076488969238724782)) (node (node (lf 30238650343447) (lf 16644186232) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974313) (lf 5973401625) (lf 17249042680)) (node (node (lf 86441664369572614550798358) (lf 139650460008506) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705567) (lf 8523604047) (lf 3391797)) (node (lf 3288670247) (lf 1646665) (lf 991305) (lf 3309935))) (node (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (lf 3959873587) (lf 7583965263) (lf 17181909176)) (node (node (lf 48929945346069) (lf 16643981336) (lf 48929945346069) (lf 48929945346069)) (lf 103916399583387) (lf 52233044189211) (lf 3383707)) (node (node (lf 10805805200) (lf 138552693194836) (lf 10805805200) (lf 10805805200)) (lf 4094107697) (lf 1144036915530088606) (lf 3375425)) (node (lf 10994736874783114616866) (lf 972891882211819656) (lf 131407546245291) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 1106053) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 5436448843) (lf 139104127639725)) (node (node (lf 1450129) (lf 16912539772) (lf 1450129) (lf 1450129)) (lf 1499191) (lf 1531274456747122756) (lf 141304224653533)) (node (node (lf 1946378261) (lf 117659824472116) (lf 1946378261) (lf 1946378261)) (lf 8389107757) (lf 51133398294605) (lf 3162391)) (node (node (lf 99517145063587) (lf 15704391786) (lf 99517145063587) (lf 99517145063587)) (lf 1613893) (lf 7181459491) (lf 3375445))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 4228243495) (lf 14832738501) (lf 69826438324271)) (node (node (lf 46732801122323) (lf 14228267092) (lf 46732801122323) (lf 46732801122323)) (lf 3825655833) (lf 122610110881943) (lf 14093884496544365527102)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341807) (lf 995415378645057692) (lf 3211559)) (node (lf 127005338443943) (lf 56630687883331) (lf 130857387475110) (lf 3440993))) (node (node (node (lf 9887797121271134814212) (lf 16912523388) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719401) (lf 14027448519) (lf 7584210993)) (node (node (lf 47832447049751) (lf 17046839422) (lf 47832447049751) (lf 47832447049751)) (lf 101717040857256) (lf 5973385241) (lf 3219847)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 140200551866551) (lf 52232909938719) (lf 3522869)) (node (lf 101716168319113) (lf 5436416071) (lf 7583899689) (lf 3506545))) (node (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 101553901283135817486237712) (lf 8389615723)) (node (node (lf 84628054252200188107194376) (lf 100066832859176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855787295844155546) (lf 12765696389844770185242) (lf 3178765)) (node (node (lf 3422871587) (lf 128657222615126) (lf 3422871587) (lf 3422871587)) (lf 1441185969377509408) (lf 6376071201) (lf 3522881)) (node (lf 129205167038635) (lf 58829979623499) (lf 1071986469458493610) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 1187973) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 6241787981) (lf 138554371571884)) (node (node (lf 3422724115) (lf 1187864) (lf 3422724115) (lf 3422724115)) (lf 11437260579666835849238) (lf 14832836821) (lf 140754468831452)) (node (node (lf 6241394717) (lf 12080513076) (lf 6241394717) (lf 6241394717)) (lf 103916399665325) (lf 68725718605853) (lf 3375385)) (node (node (lf 810742502000967812) (lf 16643981424) (lf 810742502000967812) (lf 810742502000967812)) (lf 5704884293) (lf 7315677221) (lf 3539285))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 1695823) (lf 110621361578709332299202606)) (node (node (lf 83417800140907063963435012) (lf 14630920282) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3825639449) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 4228309023) (lf 1826911) (lf 3162411)) (node (lf 127005875298467) (lf 127007083520195) (lf 843817) (lf 3539297))) (node (node (node (lf 1286277) (lf 1187975) (lf 1286277) (lf 1286277)) (lf 7583703081) (lf 14966972619) (lf 1007715)) (node (node (lf 100615985488019) (lf 12482723864) (lf 100615985488019) (lf 100615985488019)) (lf 34638710399003) (lf 8120901657) (lf 3293443)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833759) (lf 69825364418591) (lf 3506487)) (node (lf 828759099802157192) (lf 119311039013063) (lf 61030076801099) (lf 3506547))) (node (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (lf 11363446580124630417428) (lf 114912656949392) (lf 8523833435)) (node (node (lf 50031738707987) (lf 117659019165736) (lf 50031738707987) (lf 50031738707987)) (lf 4094124085) (lf 122610379350171) (lf 3293453)) (node (node (lf 11208532131) (lf 139652339056726) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 1585318752055656528) (lf 3211591)) (node (lf 837765199746654370) (lf 12175328513094859710530) (lf 7584194667) (lf 3506557))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 3288703013) (lf 129207314784459) (lf 8389533805)) (node (node (lf 1187857) (lf 15704342535) (lf 1187857) (lf 1187857)) (lf 101716973625493) (lf 1794263) (lf 2072701)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 14698504347) (lf 3260687)) (node (node (lf 24741763391523) (lf 138553095848026) (lf 24741763391523) (lf 24741763391523)) (lf 11880144576919061954627) (lf 843875) (lf 3260747))) (node (node (node (lf 565253) (lf 12080021509) (lf 565253) (lf 565253)) (lf 1433647) (lf 14027432139) (lf 62129856929839)) (node (node (lf 1220755) (lf 12214255633) (lf 1220755) (lf 1220755)) (lf 855785096552431766) (lf 1540282755513507910) (lf 69827243663455)) (node (node (lf 12684861595) (lf 109963377180726) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 8389369885) (lf 3522841)) (node (node (lf 56628540137507) (lf 139654889193596) (lf 56628540137507) (lf 56628540137507)) (lf 954873085387358340) (lf 1892455) (lf 3539287))) (node (node (node (lf 756683911430455428) (lf 15704342533) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226795) (lf 6375989323) (lf 140203773485231)) (node (node (lf 1237015) (lf 917521) (lf 1237015) (lf 1237015)) (lf 8120639529) (lf 48934106603545) (lf 141304359002361)) (node (node (lf 4228112407) (lf 12483166266) (lf 4228112407) (lf 4228112407)) (lf 34638576148511) (lf 6376054863) (lf 3457327)) (node (lf 8486322024707362447494) (lf 127008023109831) (lf 991345) (lf 3441003))) (node (node (node (lf 1679533) (lf 12080021511) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 8781650092566125297862) (lf 206716306915384)) (node (node (lf 963870385950048390) (lf 15435874328) (lf 963870385950048390) (lf 963870385950048390)) (lf 94905178124558541550665754) (lf 136354006221012) (lf 3482023)) (node (node (lf 270365) (lf 128657088397396) (lf 270365) (lf 270365)) (lf 1144019320927797406) (lf 140202699579551) (lf 3522875)) (node (lf 58827831894059) (lf 972891882211819716) (lf 109412288176133265261412394) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 57349) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 1053955576194228418) (lf 8389501005)) (node (node (lf 663569) (lf 16643981319) (lf 663569) (lf 663569)) (lf 101167217803412) (lf 1794195) (lf 14020088513050138345532)) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094074925) (lf 6241869901) (lf 3195157)) (node (node (lf 3557105701) (lf 136354877866086) (lf 3557105701) (lf 3557105701)) (lf 13624729795) (lf 7181492323) (lf 3211601))) (node (node (node (lf 1613957) (lf 12482723845) (lf 1613957) (lf 1613957)) (lf 7449485359) (lf 14027432133) (lf 69826438324327)) (node (node (lf 1220629) (lf 13422362641) (lf 1220629) (lf 1220629)) (lf 31339772813337) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 12684861589) (lf 126456051843126) (lf 12684861589) (lf 12684861589)) (lf 1135011022027194524) (lf 139103053717709) (lf 3277083)) (node (lf 100616656707747) (lf 47834058006599) (lf 15973802150) (lf 3318163))) (node (node (node (lf 630801) (lf 16643981317) (lf 630801) (lf 630801)) (lf 16040583343) (lf 7449862223) (lf 1144045712696787118)) (node (node (lf 47830836387863) (lf 16912449553) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 66526426882073) (lf 3162371)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 8523603999) (lf 3424565)) (node (lf 89462576903014139050622984) (lf 44535120453701) (lf 991273) (lf 3342703))) (node (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (lf 3691405347) (lf 5436448841) (lf 140754200232120)) (node (node (lf 84628054252200188107210772) (lf 16912449560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015911211163) (lf 52232909840411) (lf 3178761)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (lf 1441185969646010416) (lf 1144036915261587614) (lf 3408193)) (node (lf 10994736881380184383522) (lf 972891882211803272) (lf 130307900137643) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 139269) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 5167996997) (lf 138554371817676)) (node (node (lf 1712273) (lf 17046683655) (lf 1712273) (lf 1712273)) (lf 11437260579666835947558) (lf 1531274456747122708) (lf 141304224653501)) (node (node (lf 6241361947) (lf 119858847760436) (lf 6241361947) (lf 6241361947)) (lf 8389107741) (lf 68725718605909) (lf 3211543)) (node (node (lf 99517413499043) (lf 136355146301546) (lf 99517413499043) (lf 99517413499043)) (lf 46734412128323) (lf 893027) (lf 3391829))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (lf 7449468967) (lf 15906480325) (lf 69826438291535)) (node (node (lf 29139004497941) (lf 14362001425) (lf 29139004497941) (lf 29139004497941)) (lf 8120639543) (lf 14967038151) (lf 141304358887647)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 1135028616763703452) (lf 3227943)) (node (lf 127005875314855) (lf 56630687948871) (lf 925799) (lf 3473761))) (node (node (node (lf 1286289) (lf 17046683653) (lf 1286289) (lf 1286289)) (lf 7583703087) (lf 14966989007) (lf 62129856716849)) (node (node (lf 84022336846697872777953286) (lf 11274616856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136351858475176) (lf 48933972287513) (lf 3227907)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 69825364451407) (lf 3359031)) (node (lf 792726454291169416) (lf 4899528713) (lf 1925227) (lf 3359091))) (node (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (lf 1482805) (lf 114912858317001) (lf 8389615707)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 12765696388745191309338) (lf 3195149)) (node (node (lf 6644097059) (lf 14362214486) (lf 6644097059) (lf 6644097059)) (lf 1441184869865881632) (lf 6376005665) (lf 3547567)) (node (lf 102816082649251) (lf 58829979639883) (lf 129758144315562) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 196613) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 7315529805) (lf 1957999)) (node (node (lf 1812127763) (lf 11274616849) (lf 1812127763) (lf 1812127763)) (lf 105015777091751) (lf 14564368533) (lf 140754468831420)) (node (node (lf 4093878293) (lf 136351522422836) (lf 4093878293) (lf 4093878293)) (lf 103916399665309) (lf 6241820749) (lf 3408153)) (node (node (lf 810742502202318980) (lf 16912449648) (lf 810742502202318980) (lf 810742502202318980)) (lf 97926090784102505085681668) (lf 6644342821) (lf 3359063))) (node (node (node (lf 1630343) (lf 14630469637) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 5436465227) (lf 140203773485287)) (node (node (lf 83418980732527781374738436) (lf 15435874321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8120639541) (lf 1777753) (lf 140754603065566)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 8523341879) (lf 6376087639) (lf 3195179)) (node (lf 127005875364007) (lf 127007486189767) (lf 8121098343) (lf 3375461))) (node (node (node (lf 1417349) (lf 196615) (lf 1417349) (lf 1417349)) (lf 91882494582086001678942224) (lf 16040714443) (lf 1007667)) (node (node (lf 118209782145171) (lf 13422362648) (lf 118209782145171) (lf 118209782145171)) (lf 33539064487963) (lf 136903762043093) (lf 3326211)) (node (node (lf 2214846489) (lf 139651399532616) (lf 2214846489) (lf 2214846489)) (lf 860289795624386718) (lf 140202699612375) (lf 3522871)) (node (lf 1400875) (lf 114912455614601) (lf 61030076801067) (lf 3539315))) (node (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (lf 11363464594523139899412) (lf 1761493) (lf 8523833403)) (node (node (lf 10404224882845128286226) (lf 119858042454056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124077) (lf 14832853195) (lf 3326221)) (node (node (lf 11476967587) (lf 126458467762266) (lf 11476967587) (lf 11476967587)) (lf 6644342851) (lf 1585318752055656480) (lf 3227975)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 68727060930667) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 129207314800843) (lf 7584194637)) (node (node (lf 139273) (lf 15704580202) (lf 139273) (lf 139273)) (lf 103915996881045) (lf 1761475) (lf 1711436586065690716)) (node (node (lf 102815008776339) (lf 138549740404776) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 999920078253801626) (lf 3293455)) (node (node (lf 29139809902627) (lf 139652607492186) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 876643) (lf 3391821))) (node (node (node (lf 1122437) (lf 12080685108) (lf 1122437) (lf 1122437)) (lf 3288719403) (lf 13758980293) (lf 69826572574823)) (node (node (lf 10403111059) (lf 12215001142) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 1540282755513507862) (lf 69826438225983)) (node (node (lf 14832345243) (lf 116560447045686) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 139103053766869) (lf 3162395)) (node (lf 56628540203047) (lf 954875284410613892) (lf 61029808365639) (lf 3359067))) (node (node (node (lf 900799099506311300) (lf 15704563818) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040452267) (lf 7449731147) (lf 140203773452495)) (node (node (lf 30238247673875) (lf 1187952) (lf 30238247673875) (lf 30238247673875)) (lf 8120639513) (lf 5973401673) (lf 17249059068)) (node (node (lf 6375596055) (lf 136351925076026) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 8523604055) (lf 3178801)) (node (lf 1384489) (lf 7896134315035445444742) (lf 925769) (lf 3457387))) (node (node (node (lf 918828892453732484) (lf 12080701492) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187619) (lf 1712209) (lf 141303956054201)) (node (node (lf 18143619768341) (lf 15704342552) (lf 18143619768341) (lf 18143619768341)) (lf 94905178115550791936065562) (lf 1794139) (lf 3514795)) (node (node (lf 270361) (lf 14227996756) (lf 270361) (lf 270361)) (lf 4228358193) (lf 1144036915530088654) (lf 3178813)) (node (lf 58827831861283) (lf 936859236700815496) (lf 109412288167125515646877738) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 1105925) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 1053962173398212802) (lf 8389500973)) (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 981902380739608722) (lf 14020088513050138345532)) (node (node (lf 981871590655615122) (lf 109963242962996) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094074909) (lf 8389369947) (lf 3227925)) (node (node (lf 3557138469) (lf 138553901154406) (lf 3557138469) (lf 3557138469)) (lf 1630403) (lf 6913024067) (lf 3244369))) (node (node (node (lf 73735) (lf 12483338298) (lf 73735) (lf 73735)) (lf 3154468903) (lf 14832771277) (lf 61030076833839)) (node (node (lf 29138736029715) (lf 13422960712) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136309) (lf 14564384967) (lf 14093884496544365527102)) (node (node (lf 14832345237) (lf 128655075131446) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 139103053717661) (lf 3408159)) (node (lf 127004935774371) (lf 56630687899719) (lf 15503769766) (lf 3375457))) (node (node (node (lf 237573) (lf 16644087928) (lf 237573) (lf 237573)) (lf 8781505959783715651750) (lf 100949364644900102929465414) (lf 1144045712428351662)) (node (node (lf 47832447000599) (lf 16912621692) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 5973385289) (lf 3187075)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 52232909938767) (lf 3473717)) (node (lf 101716168335525) (lf 48933166964805) (lf 598057) (lf 3457393))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 7583965261) (lf 16711876792)) (node (node (lf 84628054252196339615170568) (lf 17046683672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104466222637226) (lf 12765696389844770185290) (lf 3211529)) (node (node (lf 2617548835) (lf 119861129461846) (lf 2617548835) (lf 2617548835)) (lf 1441185969646010400) (lf 6376104025) (lf 3440961)) (node (lf 102815948431523) (lf 1663051) (lf 130857723322570) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 1187845) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 6241755211) (lf 138554371817644)) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (lf 11437260579666835947542) (lf 1531272257522401300) (lf 141304224522429)) (node (node (lf 2214830101) (lf 126455917625396) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 51133398294557) (lf 3277079)) (node (node (lf 99517413531813) (lf 138554169589866) (lf 99517413531813) (lf 99517413531813)) (lf 5704818755) (lf 811045) (lf 3424597))) (node (node (node (lf 1122439) (lf 14228168788) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 15906611405) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 14362484822) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136281) (lf 14967038103) (lf 141304358887615)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 8523341883) (lf 1135028616763637916) (lf 3309863)) (node (lf 100617059360931) (lf 98531217785703672605851654) (lf 991335) (lf 3490145))) (node (node (node (lf 1417361) (lf 17046741118) (lf 1417361) (lf 1417361)) (lf 3288703017) (lf 16040730831) (lf 7583965233)) (node (node (lf 84023517438318590189256710) (lf 12080021528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136351858458792) (lf 66526426865689) (lf 3260675)) (node (node (lf 14966579351) (lf 13422690376) (lf 14966579351) (lf 14966579351)) (lf 140200551866527) (lf 69825364451359) (lf 3408183)) (node (lf 828755251310133384) (lf 119310502125765) (lf 61030211084363) (lf 3391859))) (node (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 11363464596172608782372) (lf 114912791199888) (lf 8389615675)) (node (node (lf 50031738724379) (lf 109962437656616) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 12765696389844702937114) (lf 3244301)) (node (node (lf 3422904355) (lf 136353804124246) (lf 3422904355) (lf 3422904355)) (lf 1597507) (lf 6241853473) (lf 3391811)) (node (lf 129205167055019) (lf 58829979607107) (lf 130857655943338) (lf 3441021)))) (node (node (node (node (lf 73733) (lf 1089560) (lf 73733) (lf 73733)) (lf 12684992677) (lf 6241755205) (lf 62129856929895)) (node (node (lf 3422740499) (lf 11275477032) (lf 3422740499) (lf 3422740499)) (lf 104465954168998) (lf 14832803989) (lf 140754468700348)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 139100906021045) (lf 8389369941) (lf 3424537)) (node (node (lf 1368103) (lf 17046683760) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 892997) (lf 3408215))) (node (node (node (lf 1122313) (lf 14630821978) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 5436465223) (lf 131407411994831)) (node (node (lf 117110136283283) (lf 15436226662) (lf 117110136283283) (lf 117110136283283)) (lf 31339638497305) (lf 5973401685) (lf 140754603065534)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 8523341871) (lf 6376087631) (lf 3260715)) (node (lf 6715398561535624495238) (lf 127008023060679) (lf 7584145481) (lf 3424613))) (node (node (node (lf 1679493) (lf 1105944) (lf 1679493) (lf 1679493)) (lf 97318457409680) (lf 14966972615) (lf 811059)) (node (node (lf 118209782210711) (lf 14227767320) (lf 118209782210711) (lf 118209782210711)) (lf 67624059232283) (lf 136903762043081) (lf 3350935)) (node (node (lf 2214846489) (lf 117661971955796) (lf 2214846489) (lf 2214846489)) (lf 1144019321196298414) (lf 140202699612367) (lf 3359035)) (node (lf 58827026571307) (lf 119310502125705) (lf 109412288176133265261609034) (lf 3252619))) (node (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (lf 11363464596172608667668) (lf 1794261) (lf 8255266907)) (node (node (lf 10404368998033204142098) (lf 126455112319016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124061) (lf 14832853147) (lf 3162383)) (node (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 1585318752055590944) (lf 3342663)) (node (lf 1053944579064430763) (lf 129206509478091) (lf 62129722712109) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x269e4b484bf12ed 0x26a626884c912bd 0x17144c549a7934e 0x16d44cd49ab8b6e) (w 0x26be4d589ad931a 0x26c64b185bd12cd 0x16ba4d9c1930519 0xad433249b5835e)) (q (w 0x26e637187f6936f 0x1c024ddc70100dd 0x1c03786d10fde 0x6960d281a7137b) (w 0x18144dfc3110d11 0x270e1a386aa9383 0x2716309861100cd 0x1af24e3c6c50d7d))) (q (q (w 0x20043aa49c98d8a 0x1b343f686f29397 0x273e00389cd80a6 0x1bd2366c6cd000d) (w 0x1c0437ac0530da6 0x88c215806693a3 0x27124e9c5f10bee 0x14a403349d58646)) (q (w 0x1234245801a93af 0x1c0c789cc93b3 0x276e3758792939b 0x2776370874b04f1) (w 0xa5a4efc9db0f39 0x2b424a49e1819e 0x34c06881a493c7 0x279e215869a93cb)))) (q (q (q (w 0x20a4f4c0e3054d 0x20043e049eb849a 0x177a4f6c7f10f83 0x17824f7c5870c02) (w 0x17da4f8c5870bf6 0x118404149f383f2 0x11844f549f58c92 0xdbc073829693d7)) (q (w 0x1d243b5875904f2 0x1ffc40286eb0dc6 0x162400349f784c6 0x279a4fcc6d30da2) (w 0x19fc33049e78852 0x10a421b85f493f7 0x9da4fec1310a6e 0x1cfa4ffc265060e))) (q (q (w 0x280e3968a018f92 0xa8a502c3bf0b5d 0xed42524a07859a 0x1f7c3be454f8a9e) (w 0x28263f388048efb 0x8413d4a0b8f42 0x283e1328a0d8046 0x203c1a8834f0105)) (q (w 0x1bac3af4a11902e 0x3f434180fe8ebf 0x1c0c3ef87349427 0xc406806f0356) (w 0x19dc42841ab902a 0x143c3454735905a 0x285e40087fe942b 0xb443374a198fc2))))) (q (q (q (q (w 0x28763fa87949437 0x1e6450fc7b90ea1 0x1e62511c27b1443 0xb2c1514a258dce) (w 0x286650c8664944f 0x28a637087e30cc9 0x16dc4204a2b8f2a 0x21242df8830945b)) (q (w 0x1d4e3748752945f 0x28a613d8a290e95 0x1d22518c5410d59 0x137c3344a339396) (w 0x28de26e8668946b 0x28e60128021092d 0x19ba51dc1b50545 0xb3c51d4a3d859a))) (q (q (w 0x290626e866e947f 0x1f8c521c7f50fe5 0x291e2da8848948b 0x1f52524c51f0931) (w 0x292e33087491002 0xa82526c3010d15 0xb343354a4f859a 0x294e18f82f094a3)) (q (w 0x295616781cd1041 0x19c4416835310a9 0x1ffc3564a578cee 0x112c3544a598dd6) (w 0x29643a44a5b894a 0x297e270866e94bb 0x284e02780011425 0x1c04530c7ef0e51)))) (q (q (q (w 0x20b2531c06f01fe 0xbe41808a6585e2 0x29a623e883494cf 0x1e540128021092e) (w 0x1a7a535c71d0dc2 0x1aaa536c50905f2 0x3ca537c6ad089a 0x59c010801f14d6)) (q (w 0x29c64148a6b8566 0x19a2534c4d314d1 0x1f9c3b74a73897a 0x1fb43934a758fca) (w 0x29e6534883894ef 0x29c253dc6e30fc9 0x1daa534c83914d2 0x29f63aa8a719002))) (q (q (w 0xbda53fc3bf0975 0x28243554a81848e 0x2a0e26e8a1a9413 0x1fa4542c7b90e45) (w 0x1d2a543c66501e6 0x2a2e3b68a898fea 0x20d2546c2cd0cd9 0x150423e857d0a16)) (q (w 0xc0442886c510aa 0x125c41a4a8f86de 0x20945478a8d09ba 0x1e543b787b3141e) (w 0x1c7c37086e30e96 0x8400f80f30e3a 0x276c3ff4a0f804a 0x142c3568499151f)))))) (q (q (q (q (q (w 0x8454188350a82 0x1b9c3fd4a83804a 0x1264548c7990d16 0x11f4180850f106a) (w 0x2a0c42a86c510a2 0xaec16188251042 0x2a0e50780250042 0x160c549c6e30f65)) (q (w 0xaa43354a958f2e 0x2a661248082952f 0x283c1548a830cd5 0x3f441c816714f2) (w 0x1c54369872901fe 0x2034534829301b2 0x2134027813f0002 0x2a0e544871c941f))) (q (q (w 0x8400f80f304fe 0x285c3d74a9b8046 0x29e415d8a9a953b 0xcbc16d8a4f104a) (w 0x59c062884d141e 0x1c54369872901fa 0x2034534829301b2 0x283e027813f0002)) (q (w 0x6d45134a9f89b6 0x2a8e2e888211543 0x2a96010801f150d 0x209451381b51459) (w 0x2a9416482c11042 0x28b61df85aa8593 0x29a40b380c50591 0x1af2507ca9f141e)))) (q (q (q (w 0x2a7e2b18a698c8e 0x15642a8822d14c5 0x440686ad0d56 0x20b2531c04f102a) (w 0x2144533830106a6 0xdcc53188550d8a 0x1ab2533c0f506de 0xd4c1784aa58a8e)) (q (w 0xbec5288824954f 0x3d417c8aa7105a 0x2aae0da85ac9553 0x18dc0e688411042) (w 0x1b4c380806f046a 0x154430e80ff0e52 0x1ab453186ab0ab2 0x8c00f8001101a))) (q (q (w 0x1bac3ff804f102a 0x1c8437287390e36 0x73600f802101e6 0x2a6c0e68aa910a9) (w 0x1dbc5338a51104a 0x1c7c37586e30ffe 0x8400f80f30e36 0x163430085a2839b)) (q (w 0xdac18c823903da 0x13c01280230006 0x1ffc37587bd00a2 0xe40386e50e8a) (w 0xc1b882551091 0x1c0439f806f0c6e 0x1b3c36986d90ece 0x1c9c394872d0876))))) (q (q (q (q (w 0x203441680fd1422 0x1dac02788150002 0x2102001c7ff0dd6 0x208450381b5148e) (w 0x73415d82c3104a 0x283c06788290996 0x736062813f02ce 0x28e20f6c9b90f2d)) (q (w 0x29921b5c51f1522 0xaec54d82f905b6 0x1d3236cc32f01ea 0x1b6441247019372) (w 0x3140e6832f149e 0x283c26580cf1052 0xb1c54341cd82ce 0x734164884c8db3))) (q (q (w 0x283c06788290996 0x20f20e6c167018a 0x152c35842c9890a 0x36453588388e7f) (w 0x1b4c38a880d0002 0x4fc0e68a130e52 0x19c442a400194f2 0x1b4e265800081b3)) (q (w 0x20b418c8aa701b1 0xcbc1b782f905be 0x1dbc13d8825149e 0x1c7c37086e30e96) (w 0x8400f80f30e3a 0x1974028804f0046 0x151c358404f81ea 0x19f400188490c4e)))) (q (q (q (w 0x1b1439a4003865e 0x2104001885506a6 0x281c52781b5033e 0xb0c54b88251042) (w 0x1b3c3b3804f0576 0x2132001ca130e4e 0x20a436980030db2 0x59c0e68001019e)) (q (w 0x314010801f027e 0xe25e8a1a8003 0x19ba027c7010d15 0xb3c3374051897a) (w 0x73631a86a881b3 0x29e216fc10b05ed 0x59c07943198996 0x1b6623e88388da7))) (q (q (w 0x1e5424c850b0591 0x59c079871d0dc2 0x20d40128021003e 0xb2641c83190db2) (w 0x19ba36cc6050d0d 0x16fc42447278552 0x1e543fa87b08e53 0x1d9e54a84988e6b)) (q (w 0x208451f87291081 0x20c415982c31052 0x314164872709be 0x6ac52a42c99072) (w 0xd9c23586270542 0x1604354832f067e 0x212442a85470d5a 0x2a6c18888510d8a))))))) (q (q (q (q (q (q (w 0x20a40118a3d104a 0x1ecc38d86eb0ffe 0x1b9439c871f0dc6 0x7c01080f30e42) (w 0xc0441641ab82ce 0x2154362835310a2 0xa84197836f154a 0x1dbc38d86eb0ffe)) (q (w 0x84079871f0dc6 0x6ac3338167003e 0xc4454d41ab9052 0x20f429e84f286cf) (w 0x142424c88350a4e 0xd9c17c88510d3e 0x1e5452888251536 0x1c7437586e10f4e))) (q (q (w 0x8400f80f30e36 0x3340d58167004a 0x20a406280010632 0x28ba000c2c9019e) (w 0x28e40d5c83509c2 0x2a943ff86eb0f26 0xcbc1a9836790aa 0xc041b581aa8dcb)) (q (w 0xd9a0d5c6e5105a 0xcbc0d588510d8a 0xb0c41081b51082 0x6ae3938a4f140e) (w 0x20921b3c4710b01 0xb920d5c1ab0576 0x6ac335436b860e 0x20a400082a90632)))) (q (q (q (w 0x606282c9019e 0xc7c144817b13b1 0x19f433d882d107a 0x295c42886c510aa) (w 0x745278a07059a 0x1c7436941ab901e 0x1b9613d874b0dc2 0x7c0d588250576)) (q (w 0x6ae32e80230042 0x7c372472194a2 0x209432e80230042 0x6ac54b88290e42) (w 0xb2406788290002 0x1c22000c319018a 0x1b4a0d5c06f0dbe 0x19943f486e70e46))) (q (q (w 0xadc164c021003e 0x1b7e0008319109a 0x1b9601280211491 0x21242de8aa31081) (w 0x1b7c4148825018a 0x28a22dec001109a 0x1b7e011802104c6 0x21342de82c10591)) (q (w 0x1a22000c3190002 0x20043ce42c98c0a 0x16f63f387a08633 0x2a94384ca0b0949) (w 0x1c8e1d787218a8e 0x151c393c33d0d59 0x1ce62fc86588e53 0x1a1c3a5ca170fe1))))) (q (q (q (q (w 0x1bac3ce84a4901b 0x6000881c901f 0x2a9240ac19f0b59 0x67c14a4831868e) (w 0x283e2d683311373 0x15f2508c3a90b65 0x67c2d94a138a7a 0x28be33d87269453)) (q (w 0x16aa523c2bd0cc9 0x1f543304a49877a 0x295e3f88a558dd6 0x14ac4eb4a638d1e) (w 0x16e42dd88f693af 0x254c2e788fe94cb 0x240a532ca6514cf 0x3ca535c9570b9e))) (q (q (w 0x20ca53cc2bf0082 0x173c4574a878b9e 0x2a562da89709523 0x171c54bc5c911ed) (w 0x10cc1d34a9b94d6 0x2aa64f3840a9547 0x270a556c1b503b1 0x1a2c3f886eb0ffe)) (q (w 0x109c1d34aaf8ce2 0xcdc3574ab18712 0xfdc1f989ce8d5f 0x13cc27780f701f6) (w 0x1a6a559c1e303ce 0x2aa61c88aa909fa 0x231c55ac5c7115d 0x2ae61f388ae956f)))) (q (q (q (w 0x1a2a55dc0b704f1 0x17144634abd8622 0x1a1a560c8cb157f 0xebc2524ac38c02) (w 0x1b3636786cc958b 0x125c1d4839307cd 0x171c46346cf894a 0x2b2605b8494958f)) (q (w 0x231a565c2c10cc9 0x1bcc0294acd8c42 0x2b3e17d836e8de7 0x125a568c1670b01) (w 0x22cc44d8ad3816e 0x22bc16884e11146 0x16e42d081db1196 0x12f4049808f0b6e))) (q (q (w 0x2d413c4ad58306 0x2b563ca8ad495af 0x231a56cc263052d 0x8141ba4adb8b6a) (w 0xea4254420b8416 0x27464e8806e95bb 0x1d62368c7ef0da1 0x22ca504c2951412)) (q (w 0x171c45784e115a6 0x138a569c795097a 0x149c56fc3a907ce 0x22ec3d1869b0952) (w 0x19cc33f86e7119e 0x33c14c86610eb6 0x12f404a808f0946 0xe6445946e79136)))))) (q (q (q (q (q (w 0x2b8626f84dd115e 0xe4c57086e7116d 0x98c463861915a6 0xb4445388a31136) (w 0x67c0da82a90cce 0x2afc46581d503b6 0x16402b8ad5117e 0x230c2c38093011e)) (q (w 0x1a6a373c7d70306 0xbe41444ad38d8a 0x1a04135866095ab 0x19cc300868895c7) (w 0x2b8c455831f119e 0x125c056828f05f2 0x22cc4618587097a 0x229c2e788af09c2))) (q (q (w 0x2b41464ae5859a 0x200438d4ae7892e 0x13845484ae98eaa 0x2b9425e8ae71166) (w 0x1f5c3ca81830b42 0x227c0c688a30fe6 0x17344654a918dce 0x1b9e373889f1522)) (q (w 0x2a460678331052d 0x2b9633986010d1d 0x227c0ed82a90cc9 0x60c049808f0b9a) (w 0x12f437386e10fc6 0x2bae166828895cf 0x2bb6049808f03b5 0x231a577c26b052d)))) (q (q (q (w 0x2bce44f8af18b92 0x27ec24b89db0fa9 0x1b0405b855d1176 0x234c26e8ae11166) (w 0x33c197833d116e 0x67c1318299052a 0xb3c0ea88a71136 0x24c047818d113e)) (q (w 0xaa40c18587097a 0x59c07647d58cce 0x2bca4fdc4bd13b7 0x1d5c3ea88a305a2) (w 0x232c46186e70dc2 0x59c44d47d595ce 0x2bd60c1828c95c3 0x59c02082c301e5))) (q (q (w 0x12f426f88af1136 0x2bde362866a8083 0x229c19582a106c6 0x27ec06280cf0512) (w 0x1c402b80550586 0x10445b818300e6 0x226c44f8af5015a 0x2bb444f818d1146)) (q (w 0x7b43474af58306 0x234c56686aa95f3 0x229c150832f06a6 0xb0c4fd80c5019e) (w 0x233c45b86731136 0xa24056831f0082 0x6344518af5051a 0x232c3ea8aed113e))))) (q (q (q (q (w 0x1b8438e880315ce 0x10646181830dce 0x1b9e28f8af90929 0x2ada3eac5470d51) (w 0x1f524fdc8b309c2 0x1b1446388d30c42 0x1ba63748772959b 0xd9a3b9c2c70cc9)) (q (w 0x1714465436782ce 0x2bb61d483e695cf 0x6ec2d74af5894a 0x2bee0dd85b295f3) (w 0x27ea57ec15f0b01 0x1fdc3718797092a 0x27ea57fc4bd0d0e 0x230c3398aff0a3e))) (q (q (w 0x2bfe168866a93f7 0x229a580c2cf0545 0x129c06280cf147e 0x1e843674b038f3a) (w 0x201437586e30f26 0x1b3e04a808f0ffe 0x1aa2086c48d0219 0x1b3c46386e38c42)) (q (w 0x230c46986790a8e 0x2adc27088b3097a 0x233c566869a960b 0x1e4c24a85090a3e) (w 0x9f2566cb030dd6 0x142445184951442 0x1a7434d831f05f2 0x1a0446788ab0d8a)))) (q (q (q (w 0x22fc566865d0ce6 0x17242da8619113e 0x104461805900ae 0x22cc3678b051136) (w 0x9f625e8ab709c2 0x231a367c3190e91 0xb3c556427d84fa 0x233a510c093011e)) (q (w 0x231c2fd86c513f6 0x28cc14b49fb9186 0xcbc451826304f6 0x19ac36082a905a2) (w 0x288445380cf13f6 0x17242da889f117e 0x14ec44d8041118e 0x15ea020cb0504fa))) (q (q (w 0xe64249427d8a7a 0x1d455485ee93f7 0x1b3e36782789467 0x129a554c3eb115d) (w 0x2ac0874acd819e 0x1f82581c07100aa 0x13e42994b058632 0x15f227cc05900aa)) (q (w 0x1b843d88b0782ce 0x1e5605b84950f2a 0x1ebc2be4b09897e 0x129c585c79d0dd6) (w 0x226c586c0cf02ce 0x15f454987e4961f 0x1f9616381670cca 0x2a4e44d80b71145)))))))) (q (q (q (q (q (q (q (w 0xe6425289df0925 0x1fd43eb4b11875e 0x1ee43ad4b138f3e 0x135c3b94b158f46) (w 0x1dce515849489af 0x28ae4048a250925 0x20143acc7e70eb1 0xcf43938295162f)) (q (w 0x2c6e238857a9633 0x134c5834b1d899e 0x2c8626f866e963f 0x2c8e1df84df07d5) (w 0x22fa592c095011e 0x23c1f54b278b6a 0x19e43714b29812a 0x2cae17888aa8dc7))) (q (q (w 0x9da3f2c4db0fc9 0x63413b4b2d84c6 0x2cc652187b0965f 0xc44599c57d0d16) (w 0x2cde23e84f8966b 0x1a1c59cc74b0d51 0x2cf630288c69677 0x1ffc37587f10db1)) (q (w 0x1d4038856c8dd7 0x149c2b44b3f966e 0x2cdc27c807500e2 0x2d0e18c87ae9683) (w 0x1a2a526c6771499 0x1a425a2c677060e 0x233c2848b478c0a 0x2d2617c88c71682)))) (q (q (q (w 0x226a570cae10af9 0x14245878b4b8996 0x2c3e59b88b70a76 0x1b843d88b4b15c1) (w 0x14ec2848a4d0fe6 0x2d044678b37116e 0x2a9c27d8536969b 0x1541968b4d1156)) (q (w 0x2cfc5a0805900ae 0x2a325a0cb0f114e 0x2afc46584f90936 0x2d3658788a71682) (w 0x1b8414587f31691 0x2b8407187b1017e 0x2d3435c8a4f0996 0x229c5a082cd1136))) (q (q (w 0x2cfc55f88cb161e 0x14ec27c8b37116e 0x13e6284807110b6 0x14e4370c47f0a6d) (w 0x2c3e02c805515c3 0x2b8259bc9ed0bc1 0x16402a8ac10d8a 0x2b0e3398ac295c3)) (q (w 0x2cfe33985fd0d0d 0x15f25a0c7b90f6d 0x14f45834b49953a 0x16424d8532969b) (w 0x1c0c037449b80aa 0x5400c848e8e07 0xcf458a8296891f 0x2d3e06782b3159a))))) (q (q (q (q (w 0x9e25a8c3370d55 0x1f3a3ccc799143e 0xea42524a1f8fa2 0xcbc19b8b2a96a7) (w 0x2d560d785ac9657 0x2d5e02a80590a6d 0x13cc55280f51655 0x1fd43dc87a91012)) (q (w 0x150433d87b10f6e 0x2a945818b2a8f6f 0x2c6a581c8bb0cf6 0x2d2c2524b1b898e) (w 0x2c6c4578b290752 0x2c0c40287e70f42 0x1a5c24d85090f6e 0x1b144698541118e))) (q (q (w 0x22da3dbcb571176 0x19a43db8b0388fa 0x1642998ac10936 0x59c2c1449b80aa) (w 0x2ca61cc84988f6f 0x1d72595c6790d55 0x121424d475d8eea 0x1f9c38f4b4b916e)) (q (w 0x2d5e36286688e3f 0xb445acc5c9113d 0x19ac46380411526 0x2d2c24d85271166) (w 0x1aa41d487089527 0x151c31086790b56 0x2a4c36288d30c9a 0x230c0398075118e)))) (q (q (q (w 0x1aa2549cb4b097a 0x2d6e3d187b91012 0x15429c84e11569 0x15602c8a93118e) (w 0x2aa23dfc7e70f7d 0x1ebc2528b1b0752 0x1ffc3f388010f42 0x19e42a386a9100a)) (q (w 0x1b1446988c70c42 0x149c4598669097e 0x126c04a808f0a12 0x28845ac4a939696) (w 0x151c40686e29553 0x231c2fe867311a6 0x2d2c2848ae1119e 0x19a446180551526))) (q (q (w 0x18f435e405580aa 0x1e5e3f387969527 0x2ad634381ed0925 0xbd2570c6050732) (w 0x2d760fc85f50d32 0x129458d83a91571 0x1f9c40087a10f5e 0x25404788050ffe)) (q (w 0xcbc0dd89e88f43 0x1e8441886ad114e 0x234c2a388c70cfa 0x12fc25180710a12) (w 0xe9c2468b4b1166 0x22ac29380590916 0x276427e84ff16ba 0x126c587881b10b6)))))) (q (q (q (q (q (w 0x1b14549449b80aa 0x15427c8b0f0936 0x126e338868680ab 0x125227cc6710fa9) (w 0x15459347a181ce 0xd4c1534055918e 0x1ffe13282768fab 0x35438287c90e2d)) (q (w 0x15456048ab80de 0x276636586bc80ab 0x27a63308b130949 0x2ae64c184e112a1) (w 0x2b3237fc7ed0dfd 0x2622571cae31626 0x1032587c5850b0e 0x253a589c5070722))) (q (q (w 0x223c0414b4b8b72 0xd6c2b286c096bb 0x994131892296bf 0x27ee26789fa96c3) (w 0x2d8e4a685b912c5 0x15ea54cc03b1531 0x19821e7c3cf079a 0xcc414a47d78fae)) (q (w 0x2d9e1588b6584d6 0x30a5b4c3011285 0x4b61468289025a 0xd8a5b5c4bf0925) (w 0x1941944b6d82b2 0x10fc2524b6f80c6 0xfb25b8c5450b02 0x14b403341d383a6)))) (q (q (q (w 0xd444f54b738a5e 0x2dde2ad86ac96eb 0x149434581190af9 0x1e725bcc7f70f66) (w 0x2b341b78a7194e2 0xd7a5bdc2b302ce 0x18621afc36100fa 0xa9a1b0c06300c2)) (q (w 0xd1c1724b7d8376 0x6d414f4b7f84d6 0x185403286169703 0xbbc09289d28c2b) (w 0x18144b3461785ee 0x2e162da89669707 0x7e41774b8792c6 0x2e2e31686a89713))) (q (q (w 0x1a225c6c61d0d85 0x2b325c7c7f50fe6 0x33c46f4b919416 0x2e56284857c9727) (w 0x19d45cbc50f0d0d 0x2e6e0bf82ee9733 0xbba5cec17d0335 0x1b440034b9f83ee)) (q (w 0x2e8633886888da3 0x12aa5d1ca430f3d 0x33c1568299162a 0x1f443da4ba584c6) (w 0x143c4b047b58f9e 0x2e9e2fe86888f9f 0xb263fa87f30591 0x1bea3f9c5510949))))) (q (q (q (q (w 0x9e237dc0530f5a 0x1ab205ac0b5062e 0x8d414a43178a9a 0x85c0fe4235846e) (w 0x1bfe37f806e9753 0xbc25d5c1f305dd 0x49c1784bad82a6 0x2e3e5c787e2975f)) (q (w 0x259a3e1c7f50f85 0x1f9c3a64bb18b8a 0x2ece2da89628e9b 0x259a27cca1909f1) (w 0x16ba5dac94d0b8e 0x2e3c3324bb78752 0x1f1e3e887c6971f 0x27825dcca9d0b01))) (q (q (w 0x2b3446f4bbb855a 0x101c31f85ee977b 0x2f061e285b2977f 0xcb25e1c5bf1299) (w 0x4c429c8bc580ca 0x59c15d836e978f 0x2f2e108825e9793 0x2f360c9819703f9)) (q (w 0xa6c0cf8add0b61 0x20043aa879d15bb 0x133406786650fc2 0x1e760168ab08eab) (w 0x66a0ccc02b0331 0xb41d1419b8056 0xe9e01683a68747 0x70a0e0c03b0381)))) (q (q (q (w 0xac0ce41c38076 0x97e049825e833b 0x7120dfc03b037d 0xe407241c58076) (w 0x38e01c80e281cb 0x27aa070c03901c1 0xdc02349eb807a 0x5ae048816a808f)) (q (w 0x5a2022c0370089 0x24c13040918122 0x30e01480c282d3 0x11ea130c09508ed) (w 0xb41d24477812a 0xf1e01e83c6874b 0x11e21e4c03d0791 0xb45514479812a))) (q (q (w 0x2a8e0498bca88f7 0x27ba558c2131739 0x19c44df49ef8ce6 0x2ee01080ba937f) (w 0x11ca021c01f0085 0x941ce4473811a 0xe7601a83b6804b 0x3520d4c0330351)) (q (w 0x19f44e140d58062 0x2f601080bc876f 0x35a12ec08b04b9 0xf44fa40d78062) (w 0x27d62648a469387 0x2dd2157c2af0dbd 0x19f441846df807a 0x28ce3628a329063))))))) (q (q (q (q (q (q (w 0x692357c67d0d5d 0xc44f241a58066 0x27de15689f693cb 0x1d52523c6811565) (w 0x19cc5314755856e 0x1b5636a800694c7 0x1a36bc6d7000d 0x1b7400346db8db6)) (q (w 0x1b7637c8052800f 0x14a37bc6f700a5 0x1c1403740538dfa 0x1be383806e8df3) (w 0x5e20a5c72f0295 0x1d0c10741798e62 0x8e63a28238841f 0x108a1c2c7770709))) (q (q (w 0x1e2422744238f0e 0x1bf63ec8660889f 0x1982382c7db0cc1 0x1f4411c46618fba) (w 0x1c1e3dc87a28473 0x1d92392c7750e49 0x1dd40bc472f8eea 0x1cc640087a682f3)) (q (w 0x1ea23a1c7f50ec1 0x1fd41c247458fea 0x108e3fa8422870b 0x1bf23b0c7f50fad) (w 0x1fb438946fd8fce 0x1cee3f6873a8e27 0x1cf2386c7ef0e19 0x1fbc3c0473d8fde)))) (q (q (q (w 0x1bc63ef86f08ecb 0x1b52387c7df0e1d 0x1f243c246d58fbe 0x1b5e3e486d68eeb) (w 0x1be236ec7c90db9 0x1eb436d46f98f92 0x1be3d6806e8db7 0x1a38cc7690e31)) (q (w 0x1da402940078ed2 0xe601c801a80a7 0x6a03dc07b0035 0xec00d4037806e) (w 0xf601e801a8077 0x6a03bc0770035 0x216c00d407980f2 0x1dde43f801a8ed3))) (q (q (w 0x6a3c0c86f0035 0x220c00d478590c6 0x1e2642f801a8f0f 0x6a3d1c8670035) (w 0x221c00d47a790e6 0x1eb644b801a8f53 0x6a3dcc88f0035 0x21ac00d47c99126)) (q (w 0x1f5e43b801a8fa3 0x6a3ecc87b0035 0x3c041401b9116 0x460088082801f) (w 0x20a009c0130105 0xbc02140839026 0x9c0234043810e 0x1160138044808f))))) (q (q (q (q (w 0x2ac211dc23b1545 0x9c01b47db8056 0x1da640d8768806f 0x1dda041c81b0105) (w 0x20bc3c04777907e 0x1e1641187848f03 0x1e223c3c8430f0d 0x209c3d14789903e)) (q (w 0x1e9e41987a68f47 0x1eb23d4c8470f51 0x213c3dc47ad90ae 0x1f2642987c88f73) (w 0x1f5a3e8c82b0fa1 0x20ec3ec47d7906e 0x6e425801a8fb3 0x1b9a3eec4c11621))) (q (q (w 0x29f41b646e7897e 0xac40d182950fbf 0xdd23f3c26b0662 0x17da3f6c1670586) (w 0xdb23f7c5ef042e 0x2cba3fac3310562 0x662400c2650572 0x204e146828b043e)) (q (w 0x186a40dc18d13fd 0x16ca417c5ef0fde 0x1a2241fc03d0076 0x19dc302881b0e02) (w 0x132c475481b860e 0x19dc36c484792ee 0x214e28787768db3 0x216e26484db11c1)))) (q (q (q (w 0x217e33a8677127d 0x24aa431c0dd0541 0x15f2433c8e3019e 0xac446c486b8996) (w 0xacc46a486f8586 0x211a437c86f11e6 0x2c5414c484790b6 0x21de32e84a710e7)) (q (w 0x252a43dc15701c5 0x15b243fc6770ce2 0x159a441c07b00ee 0xa322b3c56b00fe) (w 0x15b22b5c02b0052 0x118c327888780fa 0x223e1a386ac9117 0x224e30286011325))) (q (q (w 0x24ba44bc7271245 0x2a8e44789310dc6 0x225c558c3370d59 0x2ace287897e912f) (w 0x2c4633a867312fd 0x2362597c1670afd 0x23725bac8db111e 0x2e7647488e50b7e)) (q (w 0x2f2e33b86731285 0x116c2fb87ef03f5 0x6e42d94bcf8102 0x91c125818097a3) (w 0x2f560a9810e97a7 0x2742255c0cf0955 0x185a5ebc46f08d6 0x117c1f54bd983f2)))))) (q (q (q (q (q (w 0x9ac14a4bdb88aa 0x25ec29e898697bb 0x15042a3896e97bf 0x225a5efcbdf17c3) (w 0x19ec49f4be38cfa 0xbec4004be58cfa 0x26ec38680ba9003 0x17342e2890297cf)) (q (w 0x2fae53089ba97d3 0x297619b8a5d1001 0x2fb64b0853d12bd 0x2fbe48a853d1225) (w 0x124a5f8c58512c5 0x1dfa5f9c51d0736 0x110c003c39d000e 0x2cc0034443806a))) (q (q (w 0xd424984950732 0x1e2c585890b0a 0x223c5fac7611005 0x2fe626988e097ef) (w 0x2fee2c2858b0885 0x3f413386d50e55 0x129c5fd813f0ec2 0x2fac07e4bfd894a)) (q (w 0x1f0452385e097d7 0x9943b047c18e62 0x1f9e12d87e697ff 0x4c00780110eed) (w 0x18f44a148bb9176 0x30062c285871282 0x300e47a85c91289 0x301604680890b01)))) (q (q (q (w 0x1bda603c4e10cd1 0x2f2446a4c098e1e 0x246a605c80b0dd2 0x3ec4e74c0d8b92) (w 0x303660688f0981f 0x2f4608c6d70e21 0xd2c1a489d09827 0x305e5668930982b)) (q (w 0x1aa260cc461078d 0x163431687611006 0x30761a382969837 0x307e12d82b906d9) (w 0x2f24610c6e91015 0x131c4a64c23954a 0x2d0c58d4c25897e 0x1c5e36b8716984f))) (q (q (w 0xb8a614c1310a65 0x30ae3b187ab148e 0x1f82616cb410af5 0x1cd4249480f901e) (w 0x264c2388954985f 0x30ce12d87ec9863 0xc0c61ac18b04ed 0x30de12d836c8607)) (q (w 0x15ea236c46d0af5 0x16443b04c3988ce 0x22f444089d09877 0xbec60586ac987b) (w 0x30fe2698ac89817 0x15ea620c5cf1299 0x23a2621c47109b2 0x173c4a84c45963a))))) (q (q (q (q (w 0x29762a08a5c988f 0x288e05b8a23187d 0x25f4624c5b51301 0xc0e13283029897) (w 0x3136290851d0de9 0x259a627c9c50d39 0x314e47c8c518b92 0x7ac173809901fd)) (q (w 0xea173ca610e7a 0x9e239ec013001e 0x9941828c558172 0x316606788d498af) (w 0x316e17d816106dd 0x2f2462eca8b04f1 0x164437e4c5f816e 0x318e2c3897298c3))) (q (q (w 0x280e07f8a0303d5 0x1b545008c6103d5 0x1992500c72b0e5a 0xe542494c6589a2) (w 0x319e0598772872b 0x267a634c5871329 0x1e6424a4c6b8b92 0x31ae635890898db)) (q (w 0x317a637c331126d 0x5fc0fd4c7185f6 0x31d66268c3e98e7 0x27e263bc547094d) (w 0xe5436849f98b16 0x188448d43958de6 0x189c48b4c799232 0x161c48c4c7b9236)))) (q (q (q (w 0x1bfc1ca89ba98fb 0x156438481cc872b 0x31fe22584a4839b 0x12522acc55914b5) (w 0x2cc07f4a5b8166 0x315e1328c5704f2 0x3ba640c09d094d 0x1b4a077c751150a)) (q (w 0x1602369c021003e 0x18b44c64c8388d2 0x321e04b84a6990b 0x15f2236c52308d9) (w 0x322e3fd8c899682 0x1ee2157c2af1051 0x15144dd4c8d8022 0x27407f4c8f8292))) (q (q (w 0x147c3e74c91827e 0x324e073857c8f9f 0x1e8a64ac51f1499 0x228c00780130022) (w 0x32660b3836e992f 0x290c5264c9b8602 0x136c3324c9d9006 0x328619b8c9a993f)) (q (w 0xb8a60ec26b1839 0x80e18486890406 0x31c2651c1dd0be1 0xc1456b4ca584ca) (w 0x108437a430584ca 0x329e3a1876c95af 0x99417d8bc905ca 0x32ae2d589709953))))))))) (q (q (q (q (q (q (q (q (w 0x16ca656c1b7053d 0x106c2be4caf837a 0x6f42d6441b8b02 0x32ce0cf8a109963) (w 0x13ca65ac74509ed 0x17244824cb781ee 0x278265dc99b1973 0xbec5e44cbd868e)) (q (w 0x32da660c337197f 0x2fa465d4cb78a22 0x9e405780fe97d3 0x1be43a6872d060a) (w 0x3304654862b0ede 0x21f445c898105f6 0x1aac53785410a9a 0xcdc33e82650d5a))) (q (q (w 0x1ba46604305857e 0xc161828ca99016 0x1ab465dc54111c5 0x330e182867d066e) (w 0x1cec3668c3b03d5 0x2640c380bd0e16 0xb8c181816504a6 0xdb413c87ff05ca)) (q (w 0xcdc17d82b906de 0x19f413288891092 0x161437e41eb8e86 0x307e17d8c1e8e77) (w 0x1ba40f58c3b866e 0x2014401880b0e9a 0x11fc24883051986 0xc163b78cc083d7)))) (q (q (q (w 0xc16182874d1001 0x280a558c67d1561 0xb8c04c8113030e 0xc0c13c87ff05ca) (w 0x1dbc3b6874d0e86 0x1aac1b6862b0c42 0xcdc17d82b904b6 0x9944748ab10a9a)) (q (w 0x315a661c4e70cfa 0x94c04c81871402 0x1ffc17282e30606 0xae462d836d04f2) (w 0x2224424833705f6 0x1d3433e826512ce 0x202c3a186e91876 0xc1466188051006))) (q (q (w 0x29744c0430589ce 0xb9c4dd4a018cfa 0x18ac310887d1172 0x44c0c381430a82) (w 0xb9435686ab14de 0x285c13c87ff0606 0x1db43b5874d0e86 0xae412d836d0ede)) (q (w 0xc14500833705f6 0x26720c3c67d04ca 0x7ac0c342e78b92 0xcdc33e8c0a830f) (w 0x11fc47e41eb830e 0x7ae0c381eb0a82 0x2354181c2bb1949 0x61c19b81eb11f2))))) (q (q (q (q (w 0x7ae0468bd6830f 0x2d12182c60511d1 0x2cc42bd4a018a1e 0x2f7a52ec50f168a) (w 0x2e0a605c47d08fe 0x17244444b838a3e 0x315e38082789877 0x1d5a380c7011689)) (q (w 0x1d3413c4ca59486 0x59408f857c9987 0x33161d584a4823f 0x1eea2c8c5910da9) (w 0x61c6354cc78dd2 0x326619b8c989993 0xdca665c1a317b9 0x23c2666c2c302ce))) (q (q (w 0x16d448b4ccf8b92 0x334e2e9890e99a3 0x1a1a664ccc91819 0x324c2534cd59662) (w 0x1e5c2de8b41092a 0x335e40288091927 0x16f43cb87a1094d 0xc2430586888f43)) (q (w 0x336617d8c368613 0x1aaa289c5130925 0xc42544cdb8c42 0x18ac3554cdd806a) (w 0xca21a4c67d0692 0xaec55d43298446 0x337e12a836c9577 0x1ff2670ca250e09)))) (q (q (q (w 0x1cc4277472f8e5e 0x146c60a4ce38fe2 0x1c943d24c158a32 0x2834077881c99cb) (w 0x7e010801f0002 0x240a077c5bd0951 0x130c2534ce78c0a 0x15562aa86a899d3)) (q (w 0xb6014802d0941 0x33ae00880130071 0x2be057826904f1 0xa621d5c3ab0951) (w 0x26ea676c2970466 0x382677c4490292 0x191c3614cf1829e 0x14546364cf38ac6))) (q (q (w 0x1bd46774cf5860e 0xb3414f4cef806a 0x162c133876099ef 0x27360c489cc99f3) (w 0x99e2c582670df9 0xbba012c4150049 0xd440714cfb86a6 0xb34503829f0142)) (q (w 0x33fe32f827699fb 0xbc417a82451751 0x340e18087e69a03 0xbda682c5b51321) (w 0x1d5a683c2f1042a 0x342614b89dd93ba 0x267a685c4c51591 0xe1c1e44d0d8b6a)))))) (q (q (q (q (q (w 0x34462858c3e9a1f 0x19a689c75d0cc1 0x26f268ac325064e 0xf224dec3b3076a) (w 0x2f8a229c38f08a6 0x277c61f4d178a8e 0x6a4efc4bf159a 0xe5c4e74d198c0a)) (q (w 0x171c00d49cf8736 0x347639a857c9a37 0x131405b86cf1599 0x347e2da87868d9f) (w 0x6a3fac25b0fe9 0x347c00d4d218b92 0x76c11e825e9a3f 0x174013802b03ae))) (q (q (w 0x16242c586cc847b 0x2c0048d209a47 0xb243b64d25801a 0x349e26f8a868593) (w 0x2af2543ca05150d 0x16642494d298ce2 0x290c3438a1d0ec2 0x2d4633e8b508b33)) (q (w 0x2af2695c33d0529 0x17c2696c665148a 0xc3413b4d2f83ee 0x14f458d4d31831e) (w 0x18a42a586a89a67 0x34de0ea88229a6b 0x476090811d0929 0xdbc08d81170929)))) (q (q (q (w 0x18a439f4117823a 0x1cfe19a8c5a823b 0xcbc62dc53b0d85 0x34ee52a87e09a73) (w 0x212a67ac0b719e9 0x34fe3dc8d3d8b8a 0x1ee46a0c5c50035 0x351606984a69a87)) (q (w 0x1f5a1fcc37b07f1 0x2c004851f08fe 0x130c3324d47801a 0xcbc07a82f09a93) (w 0x150433d86ad09e6 0x35362cb827a9a97 0xd361a680cb052d 0xb26a7c6310dfd))) (q (q (w 0x1b8602d805f0dc2 0x212a594c4d51651 0x1e645644b47968e 0x33ba3ccc0b7098a) (w 0x12a428e8521061a 0x9e414b8ced094e 0x2a244e583191592 0x3b438e871b143a)) (q (w 0xaac40c801d016e 0x33c265816704c6 0x2e5434d4cef9056 0xbdc03e81fd0bd6) (w 0x1e042318bd50ad2 0xcbc19886c10d7e 0x1b143ae87b3052e 0x129c42b87a50b7a))))) (q (q (q (q (w 0x11fc3bb853d169e 0x132c0678cef0fae 0x3400580090946 0x98c155805d00b6) (w 0x14ca02ec1671056 0x1b1434f86c109f6 0xcf43c0885705e2 0xa5c17c82fb065e)) (q (w 0x1c6c54489cb04f2 0x16c02f80ed0e3a 0x59c41582630556 0x11f441b84d3016e) (w 0x34005805d0fb2 0x2a0404144fb8012 0x15742b1856517aa 0x215c36286bf0d82))) (q (q (w 0xcbc198833d0f02 0x16c006800b0012 0x12143bb40839056 0x2c004850b0e3b) (w 0x9541ca4777801a 0xa5408e837302de 0x1d6450b86e904f6 0x1ebc3dd87970e9a)) (q (w 0x2064408801d0f66 0x47641582630556 0x4742be85410e39 0x13ec06580c70eee) (w 0x6c26980b702ce 0xc3c18686c510ae 0x20c131866918be 0x1743ec847d106e)))) (q (q (q (w 0xaac004800d0016 0x2a143b8427b9056 0x1e1412d8a7906e6 0x24333801b047a) (w 0x160a1cac00d0016 0x14244258471023a 0xc3418783950d3e 0x317c06580c705f2)) (q (w 0x20ac13182ab09f6 0x20dc26980b702ce 0x137c419808308fa 0x2c02e87d904f6) (w 0x14ca063c009001a 0x317c17c869f090a 0x20c06388570d8a 0x1743ec847d106e))) (q (q (w 0x34005805f0012 0x20ac13182ab00b6 0x1d644f0883a80b7 0xdbc3eb876f08fa) (w 0x20ac13182ab18be 0x16c3e4831102ce 0x176004800b001a 0x323c4dd83ad0955)) (q (w 0xa641d5816f0da2 0x1d642de80af04ee 0x2064408801d0e9a 0x214a00ec0cf04c6) (w 0x3400580091a8e 0x160c238884a80bf 0x20cc00e87b300be 0x11f425e84e11076))))))) (q (q (q (q (q (q (w 0xc440b382ab0dc2 0x2c006805b0f92 0x17419d83390012 0x134c636401d9056) (w 0x17618880b70a3e 0x1f2402e801d0fad 0x34005800900b6 0x7641582630556)) (q (w 0x1c1202dc25b1095 0x26da041c67f0b1a 0x746a140af948a 0x76004800d0016) (w 0x2caa063c3970da9 0xcc4567411d8c42 0x29d41b7416f8556 0x72c69b427b8cca))) (q (q (w 0x9440cf80270056 0x72e1878c54804f 0xaac19d80d3052d 0x7440f425184c6) (w 0xe56188836c803b 0xd5417b41c98392 0x9341b243ab83ee 0x1db45218abc875b)) (q (w 0x1b860fb82f689f7 0x16c2013c02706d9 0x8141b6471d8366 0x30d2102c30d04ee) (w 0x16c1b64777861a 0xa3c16882f90f0a 0x145424a4811851a 0xa3c17c80269033)))) (q (q (q (w 0x7441380290056 0x1a2a013c82b052a 0x1f62419c5150cea 0x68c0678843150e) (w 0xa3416887850f12 0x3400580090056 0xa5c00e88270052 0x20ee4158295033e)) (q (w 0x135c3ec847d0fad 0x340058009019e 0x20ec3dc881f1056 0xa5c013876f14f6) (w 0x20ac006800b0012 0x34f4408884e804f 0xac01387590ede 0xa4006800b0012))) (q (q (w 0x15aa013c01d104e 0x15ae00e88270552 0x9a408c4c51599 0xbe45a340278ad6) (w 0x1e2402d87ec903f 0x34f442782d10f0a 0xbe414687fd0dd2 0xa4015805b851e)) (q (w 0x209c004800d0016 0x1f2402f881f003a 0xcc43c0828f063e 0x2c004802b004e) (w 0x209c4158029001a 0xe5c2494027803a 0x1a2c17c828e903f 0x7441380290056))))) (q (q (q (q (w 0xac02d80270cba 0x2c00e88270052 0xa3a02dc009001a 0xa4015883b863e) (w 0xb428f88369087 0x210c3e4805b0a12 0x209c415826b0f02 0x24005800d003a)) (q (w 0x16f456e4027804e 0xb241b6402d8eb2 0x9ac3c088430f92 0xbe42b5882b0cba) (w 0x1e1400d825b051e 0xa4015828d05a2 0x2c004801d104e 0x1f7c14b405b801a))) (q (q (w 0x15ac41580cf00b6 0x96c3c4828f05f2 0xa3416887850036 0x7441380290056) (w 0x16e006800b0012 0x9c02d8d270fb1 0xac14682d10f0a 0x2400e88270052)) (q (w 0x1dc202dc00d0016 0xdd402f853b1912 0x210c0b387c90d82 0xcc419e878110ae) (w 0x6c12d805b065e 0x199c17c87850f12 0xac146828f05a2 0xa4006800b0012)))) (q (q (q (w 0x15ac00e88271056 0x246a18027097a 0x11ca00ec00d0016 0x1d82013c5830882) (w 0x2c54254402984de 0x8cc114836c8057 0x17e521876c80b7 0x97a114c2490381)) (q (w 0x4f43564233847e 0x14ec360413d8276 0xb2629e84a6847f 0x15ae33d85510d59) (w 0x209e186825503d5 0x129a415c51f187d 0x34843c248378aa2 0x8f4006800b0012))) (q (q (w 0x1e1606f82a6847b 0xa9a421c32f0d81 0x14f4252484b818a 0x9fa429c3af109f) (w 0x34fa42bc30d031e 0x2c0048823059e 0x349411e801d001a 0x2e2a886e28013)) (q (w 0x1afa006c14f01c5 0x1904697401d8c7a 0x1c0638089fe847b 0x129a411c0cf01d9) (w 0x2732224c4a90892 0x1a424e6c39b072e 0x151c2bd4a758622 0xa3c168819894f3)))))) (q (q (q (q (q (w 0x49c0874a878516 0x2b7610981fa959f 0x2d1e163816704f5 0x102a10dc21b04bd) (w 0x15443544b95884e 0x10d41d14bd58cf6 0x31d437780428747 0x2dc0b3885701e6)) (q (w 0x30d604288170ddf 0x27124eac00913a9 0x244e949c58012 0x19e004806693a7) (w 0x4b24ebc00913ad 0x2430b412d8012 0x2dce0048b728c2f 0xf241fc009107d))) (q (q (w 0x2401d403d8012 0x1ee004807a8077 0x1da01cc0090071 0x2444140778012) (w 0x1e600480789107 0x1cf25ecc00917b1 0x24627473d8012 0x31560048cea989f)) (q (w 0x22ea004c0091a29 0x1d423f84a50a7a 0x129263ac07300e2 0x9644e8437986f2) (w 0xa34052812c9913 0x25c4665893c991f 0x68c06788e49997 0x33ae6658295052e)))) (q (q (q (w 0x246a677c61f1231 0xfa268ac90f0b7e 0x38a229c3ed08a6 0x348614f82a302aa) (w 0x34960b285210af9 0x29e6237851d14f1 0x349e13182ab0529 0x44009800f0f11)) (q (w 0x2a443d47899136 0xfec3ba872c90f7 0x34de39a84948eeb 0x34f625f80b91a4a) (w 0x34fe05f80c1021d 0xedc14a861d1451 0x166c67f4347868e 0xeec0dd803c9453))) (q (q (w 0x26ea67fc5ad0b56 0x1aac537813d045a 0x19942b9836e827b 0x1fdc3fe8a7b0dd2) (w 0x15c42b7827a8ae7 0x15be2b9868b04f7 0x4400780130fa1 0x19fc3e04573914e)) (q (w 0x11a408c89d08f83 0x11a6236857b0afa 0x1a7a236c1b30b59 0x2faa193c9c5064e) (w 0x13dc2778141022a 0x3f4138876097d7 0x26ec39686d513f2 0x44c11b86f90e06))))) (q (q (q (q (w 0x1ab422381410132 0x1d1433d84ef09e6 0x10dc09880668283 0x123424587d0888f) (w 0x350e02283e68fa3 0x166c3b04d4789c6 0x354e16880449aa3 0x1a2c304830b0de5)) (q (w 0xc74033430b8d0e 0x355e1448d558636 0xb8a6acc1f90be9 0x5c0614d5b994e) (w 0xa8c11482a09abb 0x357e2fd85de8453 0x19aa6b0c31f05dd 0x343c1f64d63859e))) (q (q (w 0x2fd42b54d0f87d6 0x1d843ab89e09acb 0x35a65218b3e9acf 0x2d226b5c51f167d) (w 0x17c1b74d6d82ce 0x35c60ea8b589adf 0x762569cad3119d 0x17f455a4d7385a2)) (q (w 0x35d63c68472956b 0xbd26bbc31104f1 0x57c2be4d798216 0xa34050812c9af7) (w 0x1ab432e89e09afb 0xdd26bfca171396 0xcf44f04d8184b6 0x36163108b509b07)))) (q (q (q (w 0x1a226c3c0c3051d 0x15626c4c6770602 0x31fa2acc319142e 0x156c253444d889a) (w 0x2dc13f4c7f819a 0xc4c3058b8e9b17 0x2b6c55488be971f 0x95464448bf918e)) (q (w 0x1ab40a284a69553 0x146c28c86f4828b 0x102c4f987688a33 0x16423f84830902) (w 0x1544562451b80ea 0x2b6e50d88a28ed3 0x132c4f08b150955 0xea444d8b030a8e))) (q (q (w 0x325c1f582ab04c6 0x1c403a84e11436 0xcf404a808f00e6 0x1ebc2c044ab914e) (w 0xcf40b382b31afe 0x22dc263889b0a8e 0x12ac457847108fa 0x201439444ab914e)) (q (w 0x2b3432e8c898b7a 0x12fc44d8d7f969e 0x22cc45388b70a8e 0x121445d4d8d8956) (w 0x1c403a87270cf6 0x195c1b94d8f80e6 0x2d0437485810caf 0xcf46c788091016)))))))) (q (q (q (q (q (q (q (w 0x363e159816709a6 0x30d456dc4df15b5 0x1e5c26981c7115e 0xacc2e3874d0e3e) (w 0xc3c56d4c35914e 0x160c2388bd7115e 0x81c12a89bb189a 0x1dbc3d9836f06e6)) (q (w 0x363c2a5854d186a 0x205c26981670566 0x229c19e8859010a 0x226c6c684ab1166) (w 0x1504517408595ce 0x7640bd819a8957 0x1d2c24d419b83b6 0x231a40bc50f0956))) (q (q (w 0x662042caf3010a 0x12fc63b485982f6 0x2b6e0ce8180945f 0x212579ca2115e5) (w 0x320a042cac1117e 0x81c12e48bf8a96 0x108420e858284bb 0x12945d1849a883b)) (q (w 0xe9a5ebc5470a3e 0x126a1c3c3eb070e 0x98c5dd4c358a3e 0x2c0e0678b029777) (w 0x168c3de831918e9 0x233c46186050b0e 0x1b141c983a90c7a 0xfb41f585ad0996)))) (q (q (q (w 0x2c9427088b70cd2 0x2540478abf1196 0x1ef604288d3118e 0x231c049808f1ae1) (w 0x2b4a3dec7bd0306 0x161c3cf87610ce6 0xea446186190952 0x22dc2d685af0c7a)) (q (w 0x15402b8059164a 0x134c560808511a6 0x1560cf87bd1166 0x2d64049808f1ae5) (w 0x12a445b4093918e 0x2b9a3dec3a9077e 0x15413188a30126 0x22da02ac19f118e))) (q (q (w 0x1540cf80cf140a 0x231c5798ae680ab 0x2adc02a88a7157f 0x230c31e8a3280ab) (w 0x17e459e85fb119e 0xa62519c08511a6 0x270413187f70eb2 0xb444538c971606)) (q (w 0x1cc03880751442 0x297c15488c700aa 0x138433486c5119e 0x2144698ac7115e) (w 0x231c461867316b2 0x138433486c5119e 0x2144698ac7115e 0x16b428d8c729187))))) (q (q (q (q (w 0x186c461863d0be2 0x16427086690d8a 0x214469807300ae 0x2a9a02bcac7115e) (w 0x98c14c451b85f2 0x2ade1598c9e9187 0x11fc45b82c91175 0x2adc3f0831908fa)) (q (w 0x1c403a88a71606 0x15c46584db00e6 0xe1c1f64057957e 0x16459288b70082) (w 0x2b04020c095011e 0x22cc05b8ac7115e 0xe9c1f6407180ae 0x16ac51683bb09ca))) (q (q (w 0x198c04a808f00b2 0x18f402b8ac7115e 0x1d604288d300e2 0x98c14c8b150f79) (w 0x288445382b3019e 0x22dc2d58af1113e 0x18f403a88cb164a 0x15404288d300e2)) (q (w 0x22cc2698ac7115e 0x197414c407180ae 0x147c521875d0d0e 0x1ef4467879f0f4a) (w 0x19ac15980cf0d8a 0x15451082d1114e 0x22dc03888a309a6 0x22cc56388af164a)))) (q (q (q (w 0x234c4638a3300ae 0xcbc14d4075810a 0x1e94333875d0d7e 0x540bd87bd025a) (w 0x1cc45381bf019e 0x22cc59288b709a6 0x204a14cc5ab0b5a 0x6ec67f82cd014a)) (q (w 0xacc14c429b8b5a 0xfb403a829b114e 0x1642d583bb074e 0x2144698095011e) (w 0x22bc03888a300aa 0x204a02ac057158e 0xe2c1d34299859a 0x23c02c807507ce))) (q (q (w 0x2b1c4578057012a 0x6414c81be80eb 0x1642d783e7074e 0x16604a808f00e6) (w 0x1d402c85a90125 0x10405680711146 0x21446980550c7a 0x2b0456388af00ae)) (q (w 0x2b0a020c8c7164e 0x316c2be40559486 0xcc45774057865e 0x1c60d6829e80b3) (w 0x17c2020c0411135 0xc7c350407383f2 0x2160be819880eb 0x1fd2047c4c90591)))))) (q (q (q (q (q (w 0xcf4693409380be 0xa661838688812b 0x9e214dc3010fe9 0x1ca21c3c0b7055a) (w 0x324c3fd47bd8ce2 0x54114489b8fee 0xa7a44fc12d1afa 0x151c37148a386a6)) (q (w 0x22be1c8840a914f 0x15ea459c4af0cd1 0x2cb245bc5410a1e 0x231e18888bb8556) (w 0xa2a465c51f16d5 0x1292467c2f9015a 0x1c943cd48d38a8a 0x1cf6008873c9443))) (q (q (w 0x2632519c0411531 0x20fa54cc905036a 0x10400780130022 0x36053800c956f) (w 0x206a524ca49156d 0x4c3c34abf8572 0x1e1e0208011001e 0x2b72560c0a719e1)) (q (w 0x90c6394ac782fa 0x961bd802495a7 0x2dfa56ec63d0b65 0x19f44474ae78cfa) (w 0xa6633b8298911f 0x2fea577c463179d 0xdfc2214af18706 0x2bce3418cb68887)))) (q (q (q (w 0x1dda184c6770611 0xaec02e47778572 0x2c0e2c38d5e80bb 0x30f2592c2d917c5) (w 0xab43674b279082 0x2cb61328cf48d9f 0x306a551c67d1545 0x19dc1014b3d8cf2)) (q (w 0x1e8626287a08407 0x273201ac0351379 0x19cc55a49bd8046 0x2ad62658b7a939b) (w 0x14d25accc8117f9 0x1b3a298c53100c6 0xacc6c1453584c6 0xd1e13583468d9f))) (q (q (w 0x23fa5acccdd16b1 0x1f3c3434b7b8b92 0x1cf6020873c96ff 0x5544f54bcf8496) (w 0x4c00787c897c7 0x26723e4c0410022 0x27825fdc98f0b6a 0x2ba407649dd93ba)) (q (w 0x33c05b816713c2 0x2ff615584bf04c6 0x1afa60dc24d0c95 0x190c35e4c3d8c8a) (w 0xd6461e4c5b8ac6 0x20045458cd8987b 0x31d656688ec98e7 0xb3c17b817f0381))))) (q (q (q (q (w 0x2dc15d89da98ef 0x320e0d8829e93b7 0x9823cac4d30f29 0x254a228c451084a) (w 0x32de2da8c938b8e 0x33664c585b912ad 0xf661ec83dd0871 0xf762dd85b51205)) (q (w 0xf74678cb7b1315 0x246c677891699eb 0x357e41588e899df 0x35c648b882b11c9) (w 0x3156020800f18a9 0x243a668ccd11235 0x35ce48d89170b7e 0x360e2dc85b512ad))) (q (q (w 0x363615983311935 0x363e48588d7121a 0x246a6c8c6051289 0x18429c4d938c0a) (w 0xaac15c88f28a73 0x365e2da89409b2b 0x295c3434d99928a 0x161428f86051b37)) (q (w 0x9f625f827c9b3b 0x367e486826b1215 0x23c26d0c5b51235 0x31e44904da38b76) (w 0x368e6d1891698f3 0x243a5ebc4bf17ad 0x2ce45614da58b8e 0x200c3594b398ce6)))) (q (q (q (w 0x1d2c6c44da78ec2 0x1e842be4da996a2 0x126c3a587269b57 0x19c459d4dad8ce2) (w 0x13062608ae09677 0x36226d7c5c51235 0x36ce5218db18c0a 0x36d61ad8359192d)) (q (w 0x2472608cc110175 0xb1c46b4db79b5e 0x36ee08282f49b73 0x26ea6dec5150935) (w 0x11642d54dbf8a9a 0x370e32486c29b83 0xa9a6e2c01701c5 0xe3420540dd81ba))) (q (q (w 0x4bc1454dc788b2 0x10418f8c4f0d3e 0x104193869a9b93 0x14ac0048c4e864f) (w 0x26026e5c0410a52 0x23f26e6c9450d06 0x1a0c1688dcf8b92 0x37342e289830cd6)) (q (w 0x1a0c1938dcb05b2 0x7ee12281fa9ba3 0x1e02386c70d0e29 0x104008800f0026) (w 0x18f46cb8dcc8e2b 0x2421485ef0f03 0xc9c6e58be51296 0x1046e8869d063e))))))) (q (q (q (q (q (q (w 0x2f943c0894a9b2f 0x1e066e883271b96 0x1af40ac8aef0e29 0x2f944a587810d7e) (w 0x1e066e883271b96 0x250449c83bf15b9 0x9242b485b50b8e 0x1f432286bf0d7a)) (q (w 0x252c6e687810102 0x37441938dcb17ca 0x374e2e488f48f03 0x1a643c0828f0326) (w 0x365c6e689c5025e 0x1046e883271b96 0x73c2d689ae8f03 0x17ac0fc8199150e))) (q (q (w 0x1e046e482f5051e 0x27143098127025e 0x1041938d970d32 0x2674338899e839f) (w 0x19c433d89848d33 0x269433a89868f03 0x151c5a747818f02 0xcf43584b4f8cba)) (q (w 0x37262638ac49b2f 0x1b0a5d6c1591759 0x37361aa82ef048e 0xa8c2d78be30b59) (w 0x10142834be38082 0xc84174806713ae 0x17c2174c0410646 0x350a6e8c041138a)))) (q (q (q (w 0x147c5614d438082 0x328402f8d889bab 0x35560208d549baf 0x28662b584cd1431) (w 0x267a6ecc48901c1 0x2f3c1534ddb867a 0x15845ae4ddd8d7e 0x32325aec0410abe)) (q (w 0xa3a646c0410026 0x2434e8ddf8442 0xef42d84de18082 0x34ee69d8d489bc7) (w 0xbd41778151159d 0x275602089d4959f 0x274a4e2c0411389 0x10403349d38082))) (q (q (w 0x27ae02089ea80cf 0x112023c041008d 0x1044e140458082 0x275e02089d69387) (w 0x1b7a30bc0410c2d 0x1045b946df8082 0x4e020801296e7 0x42007c041001d)) (q (w 0x1045ec40118082 0x313e0208c4e97b3 0x351a004c0410011 0x1046ab4d478082) (w 0x354e0208d529aaf 0x2852020c041088d 0xbba223c4e710be 0x19c0a8832103de))))) (q (q (q (q (w 0x6846954a15821e 0x16ca0d0c2b104da 0x191c3618de588be 0x37a62e289749bcf) (w 0x186a6f5c32116e5 0x27541118ded8856 0x27426f7c9f30be2 0xc840334df187e6)) (q (w 0x5440874df38646 0x192435f4df585ea 0x654192828e9bef 0x26ec28c830a9bf3) (w 0x1ab453785570dfe 0x1f8c52183090d06 0x14663f08a170692 0x1a0c60a86ff0615))) (q (q (w 0x1552184c34b0612 0xd2428c83090c52 0x1f8c3f08a43142e 0x11f46f443098d06) (w 0x16b460c85ae8617 0xd2e2e488fa8693 0x292a28cc6050935 0xa22537c8010b0a)) (q (w 0x96c6664c158326 0x111a6fdc8fb1833 0xd646e14dfd9486 0x380610a81fe9bff) (w 0x142c1cc8c2f04f9 0x1a6c2968008985f 0x19fc49f4e038d3a 0xad446c4e058d02)))) (q (q (q (w 0x138406c4e07858e 0x2eae1908baa9c13 0x2b4a705c2cf0089 0x2b5a706c5f70fde) (w 0x2af4104813d0236 0x20141ca836f137e 0xc44338876f0fee 0x4f63198d4e8237)) (q (w 0x1b0a104c0cf13b5 0x192462a439586a6 0xd6414f4ad78c8e 0x290c5cc4d4f837a) (w 0x384603081989c1f 0x320a709c12d0186 0x190c3614e158596 0x75c10c825e9c2f))) (q (q (w 0x37f43b641d783b2 0x1f626fec3011936 0x1f66009800f0022 0x1da70cc2cb1701) (w 0xd6c5be84870912 0x9340084e1b81be 0x1eb270ec46302b2 0x16ca3d6c00f0026)) (q (w 0x2f3c2d743c38786 0x3886188836e9c3f 0xe23c2c35b0f09 0xa9c06e8ad70786) (w 0x37c56b40dd8f0a 0xf0e3238de281bf 0x4a3c2c50b0f29 0x3f26f1c35906b6)))))) (q (q (q (q (q (w 0x1cbc1724a7794ee 0x37425c8bd08e5f 0x7f206ec1bd054e 0x54c17b8bad042a) (w 0x12e63ce83e6842b 0x303a711c249037d 0x18f451640f781ee 0x389631e86c2981f)) (q (w 0x389e29e84c90949 0x26ea3d6c0110f59 0xd921a1c343068a 0x53c17b43458492) (w 0x35546dd4e2982aa 0x38ae19180669b77 0x25cc716c51f1399 0x257a717c95f12ea))) (q (q (w 0x132c46f4bf997f2 0x23e25fccbf9097e 0x17144d04e318b92 0x151c4bb4e33933a) (w 0x19c433989989c6b 0x262c1d789569c6f 0x267c2a38974875f 0x38ee2a389709c73)) (q (w 0x38f64d2854712f1 0x305271fc2d10511 0x32144ca4c1585a2 0x19c433c8996990b) (w 0x25942c689629c83 0x246c18188e89c87 0x32fc4724e45928a 0xdaa723c941122e)))) (q (q (q (w 0x16d44a2436b84ca 0xd6c1ac80109c93 0x5640a885069c97 0x390672089a49c9b) (w 0x393e12682450be1 0x1aac71c86271c75 0x38dc7204e518d5a 0x258c2dd88f89c6f)) (q (w 0x394e2e2899e9c83 0x224c4cb85fb1339 0xd541ab80109cab 0x39660fa81809caf) (w 0xcae03180650655 0x252448f8801120d 0x397644986889cb7 0x397e245848d00f1))) (q (q (w 0x2f2c4a48681132d 0x398e72989a29cc3 0x39964a586811331 0x399433e86791285) (w 0x25742e3899e9ccb 0x122c246807a9ccf 0xaf415589329cd3 0x39b6007801a9cd7)) (q (w 0xd72737c5c51289 0xbec1724e718102 0x1b4c40e4e7384ca 0x247413282e48da7) (w 0x332c47d4e75928e 0x189c4a24ccb9252 0x193455b4e779282 0x17662ec82e29cf3))))) (q (q (q (q (w 0x267a73dc48d00ed 0x35541474e7d9a0a 0x2cee2a38b3a9cff 0xa3a740c24d0d79) (w 0x23ba741c12f0262 0x25b4742c9210f2a 0x3a26664894a9d0f 0x3062745cc4311bd)) (q (w 0x55462a4e8d94fa 0x17d4203864e9d1f 0x3a4672781f30be2 0x3a4e4c5862d1325) (w 0x3a4c31386211311 0x1a2c5618b689d27 0x3a56293847a96d3 0x252274bc3371285))) (q (q (w 0x134c4b44e99866e 0x308464c4e9b91d6 0x25cc74b8aa49d3b 0x3a8643d82a69d3f) (w 0x17d25b0cb611b3d 0xcf44914d9f83e2 0x3a962da89309d47 0x263a753c1970511)) (q (w 0x181414c4ea98b6e 0x25145a2891a9d57 0x1a2c33b8d909d5b 0x1f43274eaf8d22) (w 0x3ace0c881809d63 0x3ad64a0888f1259 0x189c498888f1289 0x17144984eb59d6a)))) (q (q (q (w 0xe275cc9331d6f 0x34401a4ebb8142 0x2f4441f41a7834e 0x9ac499483f956e) (w 0x3af6198892697a3 0x257a75fc3311261 0x2f4c72f4ec18a3e 0x3b0e13589e89cbf)) (q (w 0x24b20dbc1b7054d 0x332a762c925158a 0x332e49e89290662 0x3b1e46f8c3311f1) (w 0x3b264b98acd11cd 0x3b2e4b88acd11c9 0x2512766c2cb0511 0x53c2834ecf8dc6))) (q (q (w 0x38d671a89a29da3 0x2502768c1571da1 0x147c49d4ed3866e 0x31bc4a54ed59292) (w 0x3b5e053803898df 0x3b664a281871235 0x2a8e5518ecf1285 0xa92316c62d1da5)) (q (w 0x3a5a767c73d18aa 0x24e2316c6ad0c5a 0xc444864edb866e 0x2af44864edd8602) (w 0x2d9a76fc68b0602 0x34a44864b678346 0x21fc34583011296 0x3b8e28f898e9dc3)))))))))) (q (q (q (q (q (q (w 0x25e2772c51f1339 0x3b8c4b14ec19d82 0x253c267895e9dcf 0xcc44964c25984a) (w 0x23fc40089169dd3 0x3bb61d789749dd7 0x3bbe4988c1f11e5 0x38a443c081110d)) (q (w 0x374c76c4ef19da2 0x39640084ef39992 0x262477189cc9cb3 0x259277ac98b12c6) (w 0x6bc72c4ef78a3e 0x7e417b4e598326 0x264c6c089009df3 0x3bee1888ba69b03))) (q (q (w 0x25e277ecee512cd 0xcf44964e2f9c5e 0x3c066ed89309dff 0x39e22c8c5910e05) (w 0x39e603c807b00ee 0x19cc2fe8b37174d 0x2e9e2e488f2966f 0x118c2d94f039262)) (q (w 0x42417b4f0588be 0x3c2619e892e9e0f 0x24ba175c2eb0be9 0xcf44994f0b8e4e) (w 0x3c2c3718f009e1b 0x63447c46e38d5a 0x18b43544f0f9222 0x3c462c389968c5b)))) (q (q (q (w 0x3c4e4aa85cf1201 0x25d4498853511d1 0x171c4ad4f1592ce 0x3c6628f89269e2f) (w 0x3c6e4ad85cf120d 0x267278ec4630c99 0x17244834f179e2e 0x3a267798e889e3f)) (q (w 0x23a40c682bf0e01 0x240c4ce89451236 0x1c06745894c857f 0x249a745c74d118d) (w 0x2532790c8f90346 0x13fc6834f2388e2 0x3c9e19b8c6e9e4b 0xcb2794cac31311))) (q (q (w 0x9140fe4f2b843e 0x14e2796c2f105ea 0x3c646453980ca 0x203640686aa991b) (w 0x101c2f8824b0c9d 0x3cbe6ac81f90302 0x3cc61a8834f0021 0x2af2799c51f1299)) (q (w 0x3ccc4ad4f359746 0xc6c0858d869e67 0x268a79bc0611a0e 0x189c77f4f0d9e1a) (w 0x3bfe35686a91e02 0x3ce6183826505c5 0x201a79dc0c90069 0xb1c46a4f3d8f8e))))) (q (q (q (q (w 0x84c04242c5858a 0x3cfe0f98066810b 0x1bd429283150d15 0x19c42a5854d1376) (w 0x183c1898ba08a4b 0xbbc0828f3e8c1f 0x243504f3f85e2 0x3cfc5d58e2a9e83)) (q (w 0x22404583729c57 0x11cc0b0857e9e7f 0xd3c6464f439376 0x11cc57e4f4586a2) (w 0x14c37a87911376 0x1e463c68f4280a7 0x17d257ecdbb00cd 0x1f5a6ddcafd080a))) (q (q (w 0x29344a04f438a3e 0x23404485829e8f 0x3d2e2a3894e9e93 0x30a5c5c6791715) (w 0x4342834f4d802a 0x3d3e1328a54821b 0x36ea7a8c24505e1 0x25d26ddc19902fa)) (q (w 0x148c24d4f538b6a 0x602304c6090a47 0x372c1934f5583f2 0x3d5e2a38d969b97) (w 0x1a7a7acc67d17fd 0x2cc4de4f5b93aa 0x4c00787d6937b 0x24f27aec3571cae)))) (q (q (q (w 0x3d7e4bc8ec1149a 0x3b527b0c55d0d79 0x3d8e34886890cee 0x3d961aa8bd900f1) (w 0x3b5477b86011b11 0x265a7b3ce6116d2 0x9ac3b04ef79dee 0x3d3e3408f4e9ed3)) (q (w 0x362417185f91945 0xc0433b8a430e86 0x3ce633b8f389947 0x24ec7908bdd124d) (w 0x18c21b810c9e43 0x3db67b489309ed7 0x262c4a08ee70db1 0x3c0088d189edf))) (q (q (w 0x1a2c1808d909a33 0x101c4174f718d0e 0x3dce20387ee905f 0x3dd603f807d0c95) (w 0x3b327bbc2fb1235 0x13f43f74ecd832e 0x10142f747ef93ae 0x30fc46c4f799e82)) (q (w 0x280a7bdc9271216 0xdb41b78227026e 0x87c0928066826f 0x280e03f8e70844f) (w 0x239a738c16711cd 0x10327bec97313c2 0xcc43974f7f88ba 0x9ac33b83011b12)))))) (q (q (q (q (w 0x3e0628f8d9a8e5f 0x342606880b31a11 0x367a4dec0b91379 0x13f64eb84fd0c26) (w 0x34847c1c17b0075 0x227e246848b113e 0x23ea7c2c7070e09 0xb3444f4f878b9e)) (q (w 0x3db43ab8b66913f 0x1c527c4c9031262 0x16d47c44f8b8c86 0x25b41cc895c9f1b) (w 0x3e463a58c349f1f 0x3e4e749861f1331 0x1b0435e8a031835 0x259c3cc88e89f2b))) (q (q (w 0x1e644774f9792ea 0x186a7ccc96d12f6 0x3a641814f9b886e 0x25ac4d288ed123e) (w 0x1fc7584e999292 0x30f41ad8f8a9d63 0x349a7c5c6c10d7a 0x393408647df8fbe)) (q (w 0x3e7e67084929f3b 0x1d9a7d0c5c91211 0x11c47d1c0b702ce 0x3e9e2e789089f4b) (w 0x1ba47634fa992ba 0x24110869c9f57 0x3e727d6c52913ae 0x1b14360869b06c2)))) (q (w 0x3ebe245847a9f3b 0x3c3c483030fad 0x190c6da8de31c96 0xd6c126832f1f16) (w 0xdb58d82 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(1,136901345747033),(3,6896264405177887310378793408307204),(4,139101912670389),(5,14093884491596361850967),(6,14362566807),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,106663500726384),(14,1153061708111863998),(15,396347557091360773),(18,1459212463790161989),(19,7140240110045216009737335701307424),(20,1878068121399910419),(21,1400667868462891030),(22,8539483772414766191041708695150614),(26,2089303612203088261587729672962052),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,130306960498860),(33,145140367032329),(34,1376393),(35,1638537),(39,1391681012522254396),(40,16711614553),(41,263407902646040780536378379386683486816157022134779908),(42,229256563875932),(43,106394881037472254000619552),(44,1396148323836420118),(45,1441184869865873447),(46,562996686222671897),(47,3121473),(51,13691617436),(55,14942214005766452543494),(56,855785096552456355),(57,1071986469458370723),(58,1139540462862295221),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1927599471299616818),(66,11476992165),(71,1540297599121809430),(72,1319070),(73,14056927923913879904297),(74,1396185707164639270),(87,209465085984823),(90,93091900048575593386844185),(93,10182836931263069331474),(94,10182981046451145187346),(97,116558702747794),(99,119989023854011543407607812),(106,10256632915856673923090),(107,10256777031044749778962),(108,136903694672041),(110,631421359645211193615417008303),(111,9408915964910835785879),(112,100066162565266),(113,117658348609682),(114,117659959222418),(119,1896063827473645590),(123,15121510078609214046209153087049875460),(134,67103500542403732950991004),(139,102770500979814154577051677),(141,8518926508084899576100688876322820),(142,1720444884228071486),(143,1585318751786737685),(150,954864288220348562),(155,3568263526443546791099684667418792828747341842),(158,117572721930475793989894150),(160,4650225346454036132294450151119633031211565060),(162,945889557857630066377086394399),(165,125731753507048062728749078),(180,11879678120),(181,1319068),(183,1441184320042999840),(188,130869835760325128897200163),(195,92367500042293),(204,94569275629730),(205,6789212563826609037448),(206,98967590600869),(208,1396185707164540963),(210,2089281327771555914135819929124868),(211,17115575191170419306506276129692844036),(212,10847144907794660253730),(213,15089787958356128956422),(219,855784546259722390),(223,819750800968704162),(224,1035923583082487970),(225,1035927981128999074),(226,1035927981531660455),(228,792319406362154828956076138533),(229,11363577186163293044765),(230,38387896242237607397417030),(231,1153060608599826555),(233,65289669010055928265121957),(235,828758000290545800),(245,279798931323641768027426439172),(246,3121493),(253,860289794953273506),(257,114859537981652103437107245),(258,96725429042773705840017453),(260,84628054391840915627352089),(261,1441182670104338464),(263,126941195826498353548836900),(266,70730388551099426396192927),(269,12685025454),(275,112162870960283),(276,8486331036854419472534),(281,12819243180),(282,11437481256048577101871),(284,128452426897000134244384806),(285,1450155),(286,1062978720179380399),(287,140754602672223),(296,1396163716932083743),(302,11216124833512066236456),(303,11879694508),(304,14027440332),(307,231455385362467),(317,4464539958933763620920),(318,12986922209090860654672),(332,1711436585125765173),(333,11806479219253901189161),(343,819721658540924933),(351,9297996781647626633308),(354,11275280441),(356,1540281106246066198),(367,986392784549527699),(371,16912449577),(372,76473229060259465408258235),(373,8707921659766699942043),(385,382840057146810393),(386,8389500952),(388,7646782895129759473395760938139652),(389,14295179350),(395,1720444884831682591),(396,3383639),(403,1153060608600146101),(404,1067457028019355804),(405,138552223965370),(417,118477608298068373619736582),(418,1144019320927740062),(419,945879890288338208386951086135),(420,1040449175090118822),(421,117659019386966),(422,93696436745360302324047897),(431,139650796044470),(432,15906717853),(435,12987016786332369887257),(437,94905289075240060961857562),(444,12617996333166656790595),(450,15385025950923876761667),(451,93090424327065194845323289),(458,1148548761762881719),(462,12027736546106405347394),(465,130305551278274),(466,116561655931074),(467,116561924366530),(469,1148547110146531482),(470,1144045709810909342),(471,1035937872974897223),(475,1720444884026351671),(481,1148544912465666214),(483,963883583378350274),(484,1035945575865442498),(487,12986931216838931570757),(492,71334740848004541286244489),(494,1376359),(508,12175256455500821782597),(525,1585318751787130912),(526,1585326998124339232),(529,126034501605920164077453380),(545,30830375736082308503060484),(547,1711470121371525180),(548,1540279456911450134),(550,1540292101362344015),(551,126941269766614630185648198),(552,1712331),(553,8486475169087140429960),(564,32154429945816230233684603901816223710809642024964),(566,130857387286697),(569,12396716465226540220488),(571,14027423944),(572,14027440328),(573,121510263562434),(583,119861130461347),(589,1711437685778645084),(597,210015244476471),(604,7822356347589263671432),(608,37783433377468488107073609),(619,206716306890777),(636,38388007003778937642475576),(637,1445724208050700341),(638,1139539913173852323),(649,12544195846072802320452),(652,1711437685778686044),(653,1148520721598857277),(657,1711437685778645069),(658,63140905975316892338747881808950509572),(664,138553297944788),(666,28412966877251568434323481),(668,138553297895597),(679,12618036867212637823055),(682,14093884496544365502543),(684,15237582629112881274959),(691,139652943790294),(693,1720444882751512638),(695,37783433413498932715552824),(697,927841590474686518),(712,17780432595306561345418996226648489988),(716,126035128930333256831377458),(734,3449175),(748,6368978706467923512339789586587698),(772,1711437685778686029),(775,208915733127213),(778,16913375466),(779,1071985916682657962),(790,115461049885353759655018590),(811,11806425158466388033568),(816,237502699683890),(844,139654889169008),(855,1720444884026638395),(870,14351864145614343290884),(871,11437553330685045260313),(872,14499438098204019703812),(873,153937533927429),(874,14647012050793696116740),(875,14794586003383372529668),(876,1711436585461579835),(877,14942159955973048942596),(878,14794631044877875544068),(879,1076469725167837367),(880,1058450378587496602),(881,115461787773128907523309662),(882,1531292598688980997),(883,37783433354947741056729108),(884,3547457),(885,1724947384947843164),(887,3791545958151017445236805292038890948005068804),(888,3252489),(889,14315015698961427202052),(890,14499483139698522718212),(891,14610163604140780027908),(892,14794640053176776130566),(893,14942204997467551956996),(894,231455385731122),(895,14351918195407746891782),(896,106393294446356674414084180),(897,14610172612439680614406),(898,235303676428338),(899,3514711),(900,1724930340235698246),(902,2285845),(903,3252501),(905,3186967),(906,927843789497942074),(907,10293580449398241935364),(908,3350807),(910,1071983718196175017),(911,3449113),(912,4686022482261115977790),(913,38387896242237607397367870),(914,3547417),(915,1720444884831944759),(916,1720444884831887415),(919,563009331009085466),(920,3383643),(922,2892117),(924,13577871053491706396720),(925,231455385772082),(926,113261375971486),(927,1441184320110108703),(929,3416379),(930,3416411),(933,3137917),(934,3449141),(937,3547445),(938,71939609207815877536702489),(940,3449143),(942,3547447),(943,3383611),(944,229256362475570),(946,3219787),(947,27808540860943397254594580),(948,103367843513966311968006217),(953,4464526445387645911060),(954,10441334570166161858626),(955,1387137825644060713),(958,3252551),(960,139654889947259),(962,423388398456578073),(963,1035941175671111782),(964,113261375897624),(968,533621239635708683153523776462564964302854),(970,423388948212391961),(971,3449173),(972,227807264501303328064137478169),(974,14228742341),(976,127242910916704578211946521),(977,873797294629208116),(979,900826588974825544),(980,1053948976305422442),(982,1144027566728003710),(986,3023201),(987,1585317652275527705),(988,1116999371088609400),(990,1720444885033214007),(991,3449189),(992,4605253625684767295239665572372161529819217924),(993,3416427),(995,3481963),(996,1135020367473262716),(999,119860995530845),(1000,120408738381878),(1002,1148520721598955670),(1003,954869784503271508),(1004,963883581633183830),(1005,12080996517),(1006,3800452668132514504777),(1007,18740564065547416613814310),(1010,66526762467353),(1011,4169428064409286533161),(1014,1441184869328953369),(1015,1139541563380834523),(1017,12618144953603694714950),(1018,11806425146921314607145),(1023,11363464597822077575204),(1024,169328750534697),(1030,38388007008282538612064318),(1031,1697908742471475270),(1032,12617996332616766644249),(1033,828761848514101396),(1034,15973802023),(1035,572025879401291831),(1036,12544348970109601751060),(1037,4612194957624632320041),(1039,1531274456747122755),(1041,693273021577830176428665282580),(1043,2292112849937077314198357474852868),(1045,1531292598487392281),(1047,9298230999068242993356),(1048,1720444882482847799),(1049,1711436583985127484),(1051,12618144953603694714902),(1053,1139513522209980564),(1055,71939609590682877617750162),(1057,140754602934335),(1059,16644751449),(1061,104465886920727),(1063,1540281106246066246),(1065,12618036867212637823049),(1067,1387139475112828948),(1068,94569275646117),(1069,14362288217),(1071,119859250700411),(1073,968378385838825619),(1075,981884780365406231),(1077,12986931216839870775321),(1079,12215189561),(1081,12654718666383810674710),(1083,304561662667983292341269348374),(1085,14967029911),(1087,139650460000379),(1089,9371950409822120460434),(1091,139652943757487),(1093,1144045712428490966),(1095,1720444882952609847),(1097,15704498285),(1099,14094150241908870299742),(1101,115153652720558836355342361),(1103,616563660879385009242865311912),(1105,1148520721666203814),(1107,1720444884228071511),(1109,1582161660512826952449269436645382),(1111,119860593524939),(1113,140754200223943),(1115,12987079853769784754256),(1117,1387141674270367780),(1119,12987079833428014211104),(1121,11437233557519181594646),(1123,1387177408398270500),(1125,1531292598621872196),(1127,101167216959509),(1129,1540279456911450182),(1235,136353804877913),(1236,117661972242521),(1237,1884281),(1238,16644882552),(1239,2031846),(1240,126458065264724),(1241,828761848581218452),(1242,127006881947811),(1243,206716306915383),(1244,11437733460926311882802),(1245,14462598659850004201478),(1246,25692219556204164505796614),(1247,1711437685778645045),(1248,1711436586065731637),(1249,1148549312122773662),(1250,139104127639708),(1251,1148557009912447166),(1252,1148557009912447198),(1253,3383607),(1254,37783101309053563638030404),(1255,1724175665335251888982071854546948),(1256,1582216129875072045039775274549252),(1257,1071985916615409820),(1258,1139541013624758459),(1259,139103053766828),(1260,1148556460089524446),(1261,10330573044777358663702),(1262,1764723158218520291320311362822164),(1263,28413151353713248679927833),(1264,93694961032856553415655449),(1265,1531305793096974421),(1266,2089303614319446410256819423412228),(1267,140754468577483),(1268,36875853483471386224148530),(1269,131404995747998),(1270,3121515),(1271,1630371791967707210),(1272,13355992210650044391466),(1273,1071985917487964323),(1274,206716306907189),(1275,14130485216627453763609),(1276,1769969080590188548),(1277,186923151433801),(1278,9298217480572712231082),(1279,11363757331797856657444),(1280,1711436583984914485),(1281,113812272791734),(1282,127008023060646),(1283,1121496924677259414),(1284,314473646274547786197221392422),(1285,3137879),(1286,1387139475112869893),(1287,93700532710676800060448818),(1288,130857387212871),(1289,12986922209090927779872),(1290,626463553862685261213461602450),(1291,3383679),(1292,38387859294705713016143897),(1293,136903694655657),(1294,3416405),(1295,3481969),(1296,2793753),(1297,27808430049859721188638745),(1298,3514709),(1299,824258248953872534),(1300,11363685296194319745077),(1301,1724929240724054084),(1302,130857387614409),(1303,1540300897388240918),(1304,1720444884831920190),(1305,113262516822174),(1306,140754200223945),(1307,140754200223957),(1308,186922882998277),(1309,1040432681274646678),(1310,136903694672053),(1311,1121523313090568342),(1312,136903627808952),(1313,3416445),(1314,3121529),(1315,57491281268285738268900803298793144324),(1316,1071983718397493406),(1317,169882734575666),(1318,208915598639163),(1319,1121500773102297238),(1320,140754199961781),(1321,1139515171880214682),(1322,227057339220018),(1323,209465153175602),(1324,1860056473280430142),(1325,12544200349672429494291),(1326,37782400260718969076801589),(1327,136903493492920),(1328,3219739),(1329,37782916841616125345628210),(1330,15436677288),(1331,126457260343398),(1332,1153061707843354831),(1333,13423149168),(1334,140754467659837),(1335,4501469457185899954217),(1336,2810177),(1337,17181909081),(1338,1711436585126035509),(1339,14351828114618972332050),(1340,106390158108037231843909709),(1341,3449209),(1342,2629943),(1343,8523395679932774949014),(1344,1076464777096978586),(1345,2531609),(1346,3514649),(1347,9187325324954648723604),(1348,3416373),(1349,2629941),(1350,1153058408301519029),(1351,3137877),(1352,93694961019345754533543961),(1353,1153061708111864030),(1354,126458199416918),(1355,109962437992520),(1356,9150409311109021220904),(1357,1638568),(1358,3137889),(1359,1153061707843297487),(1360,1040432131384615062),(1361,14094366416893698367582),(1362,1720444884831887422),(1363,1148521271623344282),(1364,2292105426830165765949484571869188),(1365,130857387352233),(1366,8523224525002375504008),(1367,38388006954229444257472567),(1368,210015244501051),(1369,1053962167961600093),(1370,3468379733113864380441),(1371,1071983718733037726),(1372,8043757814362546061384),(1373,11363577188362316300313),(1374,1711436586065559605),(1375,563012079788138537),(1376,12215083159),(1377,208915598762076),(1378,12618036868861905264713),(1379,102266259726501),(1380,12544200349672429494297),(1381,1693419986250801177),(1382,12617996333166656675865),(1383,8154442768665032343698),(1384,1585318751787155481),(1385,102266125508775),(1386,101167217803325),(1387,1148549312122437783),(1388,11437260579666835972118),(1389,6641602579141110317219),(1390,1148547113099509926),(1391,65592121875434663782187079),(1392,37783433377468488174182473),(1393,264948790558036187700512874521),(1394,1711436585058926652),(1395,11585127268431583174682),(1396,2547993),(1397,1121499673590669476),(1398,936859236566106183),(1399,1058468521871622306),(1400,3652793136153727483908),(1401,1558297154224087069),(1402,846813858430293966679389700183),(1403,140204713124024),(1404,127006882062499),(1405,1071983718196240547),(1406,8080592741425252499626),(1407,140754199945385),(1408,1121496923871953046),(1409,13355992210650044391498),(1410,3088727),(1411,1585318752055656473),(1412,3468402264857574285337),(1413,1544786355409322016),(1414,3468402265407464333337),(1415,15705358435),(1416,128657491206267),(1417,70730351792736862132076698),(1418,2810167),(1419,3137847),(1420,38387896201687616417316902),(1421,12987016786332638437449),(1422,12987016786332638421065),(1423,1585318752055631897),(1424,136903627710648),(1425,9187518998432739565704),(1426,1720475121737252923),(1427,569483248557709473859642834972),(1428,12544200348022356516884),(1429,1720444884026744894),(1430,309512516130751096919064748057),(1431,1585318752055590937),(1432,3121505),(1433,37783433291900095253938208),(1434,37783433291900095253880864),(1435,37783101322572609528234026),(1436,4686036005155968368732),(1437,4686036005156035461207),(1438,572015983461122098),(1439,1711436585461702748),(1440,3514721),(1441,2892119),(1442,1711436584052023349),(1443,544983937584693273),(1444,1724930340504141856),(1445,117661166788694),(1446,12986922209090927779865),(1447,4686026985860743225369),(1448,210015244632123),(1449,1540340480276627543),(1450,130857387237539),(1451,140204713124056),(1452,312067686534668462601639123765858933922431044870692868),(1453,1544804499364626526),(1454,9408956492909703970936),(1455,1153061706769293471),(1456,102266796671027),(1457,126458065911892),(1458,1396148323836420134),(1459,1396172513293557801),(1460,14020579440595034914908),(1461,1531274456680013892),(1462,1144036913717919918),(1463,112712626946228),(1464,12988048107348435787808),(1465,139103053717676),(1466,115459278781717465495486488),(1467,14093884496542821761055),(1468,15495828038945962917917),(1469,126455112409190),(1470,1040435979809480854),(1471,14020507397294648148076),(1472,1040435979876753577),(1473,116556622045277),(1474,14227923028),(1475,15436775508),(1476,1058450378654703779),(1477,1720444883825385566),(1478,140202632265839),(1479,37783433413508830065000493),(1480,14130629347210839908377),(1481,954810955395948567),(1482,981897982089142466),(1483,1711436586065690715),(1484,208915598770267),(1485,855787295844130979),(1486,15436677144),(1487,1058450378654703791),(1488,1711437685778645052),(1489,3121495),(1490,232759326963731764562383650841),(1491,100066833342518),(1492,1067481766225600674),(1493,1139539911093215405),(1494,122608164495519),(1495,995399983871516829),(1496,14228070484),(1497,126458065199188),(1498,14228717652),(1499,15503507527),(1500,1724930340235640864),(1501,11437373172956055117849),(1502,103370979419924796610871351),(1503,1062978720179642575),(1504,1071983719337287846),(1505,954873079749468244),(1506,1135019818724262044),(1507,1135028616360861876),(1508,1441185969645985817),(1509,128655343722619),(1510,8633891473697612832933),(1511,131405465313438),(1512,1116992771199557683),(1513,131403384914083),(1514,1720444884026613847),(1515,4686036004055114489926),(1516,1071985916682657955),(1517,1004421478052601992),(1518,11437260581316170539046),(1519,139652608213087),(1520,119861129764959),(1521,1040436529632567462),(1522,119859250716795),(1523,12961027758101871238702025169201922054),(1524,2031784),(1525,3858194992761130064343556777338086281344843782),(1526,981902380738797652),(1527,981902378591313972),(1528,126458065084500),(1529,186922882998349),(1530,210564664803378),(1531,38387896219722905916203058),(1532,14363033689),(1533,16913318012),(1534,3210116308882340356121),(1535,1878068121399943221),(1536,1148549309102055482),(1537,12483625018),(1538,193520355442705),(1539,140754200207561),(1540,10219838514597906743300),(1541,17047396447),(1542,12080971828),(1543,1148547113099649225),(1544,1338767789881998520019520950681604),(1545,1703885825068828578298268649308164),(1546,1121499673456353443),(1547,103369872696348465932460057),(1548,1441214007326613529),(1549,1076488969238724799),(1550,11437553315291949621270),(1551,11806425148020826218537),(1552,3137857),(1553,38387896170165717896175641),(1554,117661972889689),(1555,12654975393005866508361),(1556,995415378645057725),(1557,38365778471049785308177503025115709798418175016964),(1558,1932095923363184720),(1559,3357703786016807714889),(1560,128656283091025),(1561,1441214007192395801),(1562,1711437685778645077),(1563,11806425148020893351977),(1564,1585381974108504152),(1565,335879),(1566,1153061708111470767),(1567,1531274456545533977),(1568,116561655005225),(1569,12987016786332638322713),(1570,12986931216839736893464),(1571,119860189937705),(1572,14630576218),(1573,15436824666),(1574,14499559723433250127876),(1575,1153060608599883932),(1576,14227767337),(1577,14228455508),(1578,113261375897751),(1579,14056689230934203318292),(1580,756652569845366807),(1581,1153061708111732943),(1582,11843079942089057124372),(1583,25691961333322777471893529),(1584,1896082520513470514),(1585,128657222557782),(1586,206716306890808),(1587,36573400640615595303673875),(1588,136355146301539),(1589,17047027838),(1590,227807566732758231721431154708),(1591,1144016572148334655),(1592,25691961328819177844523033),(1593,4169243416274607185961),(1594,103372455294561980798132279),(1595,5050889501158213557734320394002586),(1596,1144042960293060660),(1597,1035926878865449012),(1598,128654940856372),(1599,12618144951954359705625),(1600,12617996333166656446483),(1601,855785096552505513),(1602,9150639029325103300719),(1603,12617996333166656397331),(1604,1544804499364438071),(1605,1715923141249400864),(1606,1117005968963780728),(1607,116560582058148),(1608,1270064574820999191),(1609,126457259892838),(1610,208915598581819),(1611,927840490963058740),(1612,11806488197316097802265),(1613,11806479191216354689049),(1614,210564866080827),(1615,206716306653209),(1616,11806488233050225704985),(1617,126039298403418813279723570),(1618,3121463),(1619,2629947),(1620,1724948480231120921),(1621,1071974372346740822),(1622,855785096552505507),(1623,1071983718196240559),(1624,130857387352239),(1625,130857386434599),(1626,15385134048311459266586),(1627,15436677233),(1628,136350717116529),(1629,119855291031576),(1630,767561210961707746907247755289),(1631,1441185969578876953),(1632,1441221703706779673),(1633,15532428756830967447572),(1634,12617996333166656823363),(1635,2892097),(1636,139650057699387),(1637,767592345487607844760214749240),(1638,1441185968840581145),(1639,98967321714740),(1640,15436513332),(1641,900818889104326697),(1642,1589839396126687324),(1643,115758115630366150942695449),(1644,15436677232),(1645,14093884496544566960190),(1646,188022394642439),(1647,11806425148020893351983),(1648,187474920620082),(1649,14056968475004438798410),(1650,2810137),(1651,92367366234152),(1652,12618117933655130808342),(1653,6288116494234482923782149209735209),(1654,11437233557518980341782),(1655,1053968768722395188),(1656,15436415078),(1657,1148544913002586302),(1658,1884328),(1659,1121500773102297254),(1660,229256362106915),(1661,1148521271623344298),(1662,75263528319747961593839765),(1663,1071983718397567122),(1664,8744810636617775857818),(1665,4612194981814089474089),(1666,139653412798577),(1667,104466155413658),(1668,1764780104064937907077560326832147),(1669,12544200349122673680409),(1670,17046683751),(1671,69521204585165703364550792),(1672,1531273906789720089),(1673,170982246203442),(1674,109963243216948),(1675,14094150241908870012987),(1676,7600932352364160983149),(1677,106663500726345),(1678,1535779156154581024),(1679,126456857641106),(1680,963871487609323666),(1681,1751954682080706564),(1682,1585318751787196445),(1683,1396149973036736550),(1684,1711437685778513973),(1685,11437553313642615029798),(1686,37783433413497285192908853),(1687,1071986469458370735),(1688,1387139475112869933),(1689,12987016785233059700809),(1690,1720444884832100431),(1691,1589821251902939156),(1692,140203705229375),(1693,36876702051712625482858546),(1694,3468402264857574285341),(1695,8043739782374401204373),(1696,106663500726393),(1697,936859236700815528),(1698,12617996333166656675871),(1699,65592121875434663916896424),(1700,1693419986183954488),(1701,115465181766875636000587867),(1702,11363640236558076231700),(1703,1148544910922014895),(1704,1878068122138066981),(1705,136901614280841),(1706,112162871140533),(1707,918837140670292132),(1708,1062978718233223331),(1709,97020798308884142606401578),(1710,116561320050837),(1711,1531292600299593781),(1712,1139515171880214698),(1713,140754199961769),(1714,38387896219721258527866930),(1715,302086991478226068282542538777),(1716,1878069771674411100),(1717,1711436585461702741),(1718,1724930340504141849),(1719,1715905546915610656),(1720,12544821897001226256469),(1721,126457260441652),(1722,14462751801482010001480),(1723,11363757330148387864596),(1724,986391685037899923),(1725,12986931216839937875993),(1726,954864288220348567),(1727,4685896381471549480985),(1728,96722699402059845588156448),(1729,1638503),(1730,1720444884228071483),(1731,7822266263499604983954),(1732,208915598770235),(1733,93090424327065744601022489),(1734,1441220604195168281),(1735,11806753976772442693684),(1736,102262970884154),(1737,98964436000820),(1738,100066832883765),(1739,1720444884026638391),(1740,15436562490),(1741,4612235516962132426802),(1742,4612235519711246983218),(1743,1062978718233108643),(1744,12080439348),(1745,126455918166068),(1746,109963243298868),(1747,38387896273768302816772146),(1748,572025879535648827),(1749,1042451902018818544239901319193),(1750,4686036004055584309303),(1751,12080586804),(1752,208915598811195),(1753,229256563925051),(1754,5192928280196851864075109553070260),(1755,16644472884),(1756,98964167139380),(1757,584378731015118026148848926885),(1758,14020097521898660520021),(1759,118479416223113229988134918),(1760,130857387548875),(1761,1148544913472209071),(1762,117660831694999),(1763,119860459299015),(1764,1540287703718486089),(1765,1153060608600137909),(1766,1148539963388158127),(1767,119858042642522),(1768,1139541563380416668),(1769,102265856598074),(1770,208915598762069),(1771,4686036004053235204121),(1772,118209715093655),(1773,139645493436471),(1774,77380661222659848177696918),(1775,1067456477927940244),(1776,9445872488607349317780),(1777,1148531167764930743),(1778,1071983719874158758),(1779,1148544912465576102),(1780,14362288214),(1781,1139532216055341243),(1782,138554371563692),(1783,8781708628914578210979),(1784,145655974592827369775372087065332959723524),(1785,139101912670395),(1786,65893504672012992762839186),(1787,1153061707843092655),(1788,1139510223138218132),(1789,96721961532300747241668633),(1790,56219662707960338922799129),(1791,1148544913472151727),(1792,1053946229137195179),(1793,1153060608667197621),(1794,119859250684011),(1795,12214804537),(1796,1121513418693992617),(1797,136901614297225),(1798,1071985917487956135),(1799,229256563884123),(1800,92370051023005),(1801,64079857656638373778071698),(1802,855784546662473897),(1803,1148547112495603902),(1804,1040435979809628329),(1805,1148544913002389663),(1806,131406606360739),(1807,1076487318360604830),(1808,11806479191216153337888),(1809,860287595661549730),(1810,1148547113099706558),(1811,1540297599121809478),(1812,102815747006615),(1813,9335110967619680190651),(1814,4612194984015059132484),(1815,76170960675835008472760388),(1816,116559507759188),(1817,16913465468),(1818,1144050659156230239),(1819,139654890078331),(1820,139652338942047),(1821,1035945570563047519),(1822,1144052858179518559),(1823,1121499673456353444),(1824,126458065649748),(1825,1053968770869780564),(1826,837768494254301246),(1827,11806952137355070062654),(1828,12483092538),(1829,1148531167496429731),(1830,990912328102305951),(1831,129758144225455),(1832,115461787755132101199872062),(1833,17046683769),(1834,16913350765),(1835,1148531167496462499),(1836,69823066983575850637877406),(1837,11364329358777843515516),(1838,1711496509650845756),(1839,131406337794212),(1840,138554170097787),(1841,17047683198),(1842,139653681725563),(1843,17047289982),(1844,14698537122),(1845,136351656124469),(1846,7600932352364429688944),(1847,12483239994),(1848,15704342561),(1849,11585104751532957933594),(1850,6369290690027802051187708329951258),(1851,1035930177400332346),(1852,9371999958763870371986),(1853,120409543688351),(1854,17047535742),(1855,918837140468826260),(1856,1153061707239121071),(1857,121508182917277),(1858,9371756706652920447061),(1859,9371900851529957752924),(1860,139650460450984),(1861,1896084166291136548),(1862,1400681610680279065),(1863,113262516879511),(1864,628944875251336105737189810349),(1865,128658296529007),(1866,1139532216458059970),(1867,1053944575909773375),(1868,9372081013111265853564),(1869,136353669906521),(1870,14130777950603501305881),(1871,115461049813296165617090666),(1872,1004420377399976102),(1873,837769594772381754),(1874,12214657078),(1875,846777897163530409),(1876,138553901154425),(1877,1711436585461309493),(1878,14020363264514386165852),(1879,1711470121371533372),(1880,139654017630367),(1881,779216205366214819),(1882,115460902113240587350958174),(1883,12214804534),(1884,16644489270),(1885,106663500767381),(1886,954863182198333499),(1887,100063074836539),(1888,1135024768069378134),(1889,302086991736597595948224831543),(1890,846820507485345285507501449270),(1891,11806871062661676302396),(1892,103371791617105891190046775),(1893,103371644043151102490378295),(1894,846777347407716521),(1895,7600914343464887763102),(1896,990912328102043799),(1897,1035930177400258623),(1898,1135023666812919866),(1899,106663500800151),(1900,837768498012741744),(1901,900822188578897983),(1902,102266662002749),(1903,14020363264514386247772),(1904,14020669512591273336924),(1905,1135033556780425301),(1906,138545982054485),(1907,1135033564162474077),(1908,1035927976698961979),(1909,11364230276286700634171),(1910,1035945575462076487),(1911,96720780940651990471852085),(1912,8117553798411898249362),(1913,1144016572014461055),(1914,623992510446736220109597769796),(1915,1135035763185762397),(1916,1058450378587398298),(1917,14020088513050474012725),(1918,138552693096541),(1919,115461787755114509013827678),(1920,139650191458367),(1921,12215189558),(1922,127008559980710),(1923,986392784549527711),(1924,1053942376886517823),(1925,115461049669148541612539998),(1926,1144050657008746559),(1927,954862088324022309),(1928,138554169589859),(1929,128656283598954),(1930,64685353588586624837976117),(1931,16913072252),(1932,954863184950042678),(1933,138551888248956),(1934,1144045712696926382),(1935,138549740404849),(1936,6288071919930440816244659912687672),(1937,954873079749312593),(1938,995415926924337325),(1939,1144016572147818555),(1940,14020579464784290562140),(1941,1135011022027137180),(1942,8633923006041897058458),(1943,628944875251336105736921186467),(1944,927846539149631651),(1945,1135023667752443976),(1946,1544803399852851253),(1947,66196510899174945850761380),(1948,11585118262331840045098),(1949,17115575191167699038926685329665687556),(1950,3137899),(1951,175926021652497),(1952,1139540462862434485),(1953,7822293274650800529501),(1954,9150512907099087233144),(1955,14020561426196525269084),(1956,193520221224977),(1957,963880279943667784),(1958,116559172567189),(1959,1860045476553252917),(1960,846779546028302490),(1961,14362140758),(1962,1058448727910678691),(1963,1720444884026581047),(1964,1878070870179012661),(1965,9445872506752915439803),(1966,77076843347766401886961748),(1967,14020660520787329368150),(1968,1153061708313092311),(1969,114857250977268305184522300),(1970,77077802709064273244840082),(1971,14020660531782445645949),(1972,1878068121399943223),(1973,71637046152936537535758494),(1974,15385404279683673767995),(1975,114857251058347396222132326),(1976,1711470121371779164),(1977,1071985918628978861),(1978,131407344877727),(1979,98963563192379),(1980,76473339803783100488179893),(1981,12544740833311136120886),(1982,767593554413067105440985702450),(1983,1076488967493869762),(1984,4612235516962132369458),(1985,106663836426386),(1986,188574432247858),(1987,117659019165769),(1988,55012323447975127961845819),(1990,6715371514644797341755),(1991,1144030867007455301),(1992,1724948484660756565),(1993,9371999958208678322279),(1994,77380661348782630594101430),(1995,529902414015067369668849606706),(1996,5152261941742055863886334543700018),(1997,138554371711148),(1998,5172640921855320707682888484208826),(1999,36875853474464186835173426),(2000,139649252049009),(2001,27808540860943397254766617),(2002,279802257419356881676166144025),(2003,139649252048969),(2004,139651399876734),(2005,15975835223320034967612),(2006,9445872497955748356261),(2007,121510733447365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e5a722ce4512cd 0x246c7bb82b904ca 0x3baa7c5c903128a 0x17a42834a8b9516) (w 0x3bae36289c90d36 0x23827cbc6e9197d 0x3ec649e895f0606 0x3ece2c283991f3d)) (q (w 0x2ca27daca571dbd 0x7b44154b29816e 0x3ee602e88ee9f6f 0x30a7ddc0350949) (w 0x4b27dec0a30246 0x12342458d211f06 0x3efe10f80669a43 0xa2c146832b044d))) (q (q (w 0x3d6440142279f7a 0x3ee44904fc19562 0x99402e88e49f73 0x1b3a7e1c963122e) (w 0x3f1613587610eae 0xaec05b8cc30235 0x19bc26f8d829987 0x3f26363866a9f8f)) (q (w 0x36827e5c51f1f69 0x2e147e58e4904ca 0x19dc7244fcd8b0a 0x3f0c4a04fcd9f9a) (w 0x17446d4fc39f9a 0x3dc439d87f69f9b 0x3f3e5c3851f0cee 0x9ac2da8d211261)))) (q (q (q (w 0x23727e7cfc31f9e 0x3f4e4748fd18b8e 0x3f1e7248fc71f9d 0x24b44a98b211a41) (w 0x1ba42c18d8d08e2 0x59c3fd87fd1682 0x25044c58f6f11ca 0x12f45c3851f1f8e)) (q (w 0x3e327e3cfc30cde 0x39242c28f8d8cee 0x23746c689249f9f 0xb341688fce9fab) (w 0x36327e7cfc31f8e 0x239449687fd0dd2 0xb347e789411ede 0x3dbe5fd8fc31f8e))) (q (q (w 0x24444b3881b11f1 0x3e1e7c3894e9037 0x23d47e1c5cf1271 0x3f3e54a89749f8f) (w 0x2a4613582b31521 0x3f5e18082651985 0x2a427ecc5bb1205 0x237c64d8fdb94fa)) (q (w 0x237c159895f124e 0x23627eecebd124e 0x7ac2c14fdf8662 0x36d66da86bc9fc3) (w 0x3f8e6608c211549 0xdd44dd82591899 0xc645a0876d16e2 0xccc3a487511512))))) (q (q (q (q (w 0xc0c55d8c6d066a 0x12fc0b380b70576 0x2bb23a8c2fb04ca 0x3c42548393007e) (w 0x2874542870716d6 0xacc54887570eb6 0x2bb625f8167019e 0x3f9615582b311ad)) (q (w 0x23ea7ebc3371fad 0xab44ee4fe78b82 0x151c6d542ad816e 0x170c2df890293bb) (w 0x293402f8ca08b87 0x2e4e5c9895e80bf 0x249c4858c7111b1 0x3dbc3628f9498e3))) (q (q (w 0x32fc53e8bba9943 0x257c48888df14fb 0x3ec67d889129b57 0x23926d5cdab124d) (w 0x3fae1568fe98b6a 0x31c47f58aed11ad 0x2d847228fb11b56 0x24347f589229fdb)) (q (w 0x39147f68fb11276 0x313c17c8b6109c6 0x1424294852b04c2 0x190c1ae81511dd6) (w 0x1b04126832f1942 0x121433582a91392 0x32867b786c50cd2 0x272422e8faf1f39)))) (q (q (q (w 0x306c271845707ce 0x19ac7058669090a 0x2724650835b13d6 0x36d47b786c50d82) (w 0x306e7b786c51942 0x306c6e582cd1f29 0x306e7b786c50cd6 0x2a6a650c5c71271)) (q (w 0x3e644904db589be 0x23bc18189209c17 0x3dbe19b8e449dd7 0x18627cacca11289) (w 0x2ad44984f998856 0x2ad64ba88e91c72 0x257c46f8a91124d 0x3ebe765892c9f3b))) (q (q (w 0x305a7f5c2cd1a41 0x2fe44ba88e91c72 0x3fb67b68802982f 0x25d44ab83370e45) (w 0x306c73e4723928a 0x3dbe7b789449fdf 0x1d444724ff18b6a 0x258c4b889171fe7)) (q (w 0x25044208881117a 0x3fc67f78f6f1fe2 0x2dc41d986d11ae9 0x129413882730b02) (w 0x16f437e8b4117e6 0x2ac440288090f2e 0x38e433e858502ce 0x262c4b3897511d2)))))) (q (q (q (q (q (w 0x2fe44a288491112 0x20142de8eca8767 0x16d47288e3b125a 0x35d65fc867d1e4e) (w 0x189c2a38b911b2d 0x250449e88db1246 0x2fe41d98feb1aea 0x3fc41e58fef1836)) (q (w 0x262c33e87228767 0x16d4391cc25128a 0x1c8c6498fef0766 0x23721d9cfef0766) (w 0x1c8e76d890f0606 0xeca60dcc4d1b7d 0x151c5c543b3890a 0xcfc31b86b0989b))) (q (q (w 0x35d61d989ae8c6f 0x15246dfc1610af9 0x5842ba8fba9fd7 0x6b41ac81d68aeb) (w 0x14846364fbb80e2 0x22c1ba4fef8172 0x11ac2bd4ff18112 0x19dc52b8b449feb)) (q (w 0x1025a2c2650a3e 0xe245ca40418446 0x12de25b887a8713 0x3c9a1fcc41507f1) (w 0x131c429441585b2 0xdae33b836a90a7 0x3d9243dc5a51f25 0xb6468b4b958c8a)))) (q (q (q (w 0x2d3e2658b4e9a2f 0x276a13ec50b04f9 0x19ec51849db89a6 0x34660098d189463) (w 0x34f253cc4bf14f1 0x1946f04d3d8a42 0x85603e82149bc3 0x3726f7c1f91bdd)) (q (w 0x13245a340dd8c92 0x3bee3398efa968f 0x732793c4bf1fdd 0x285408841cd876a) (w 0x28565e58b688223 0x1f7a5b4c6851ec5 0xaec62f47df8556 0x1b8e35186e29797))) (q (q (w 0x11a2615c67f1855 0x2242ba4469980a 0x14e60280528aeb 0x1bba0a0c0210281) (w 0x10ac6e346ef8576 0x2adc12285f71c9e 0x1af42b28a330b66 0x18f47b0801d153e)) (q (w 0x8560ac8214848b 0x348206ec35901b9 0x98c1564c05890a 0x317e33d8d64855b) (w 0x30ba088c0150221 0xb646fe4c2f897e 0x35963518e509a43 0x3bca6fec67d1f89))))) (q (q (q (q (w 0xc446614e518d46 0x82625f82089987 0x1252779c0b90929 0x1ee27b0c0b90a42) (w 0x16023dcc48b091a 0x10c41304f6383d6 0x39245a28b849ecb 0x36ae75e8daa968b)) (q (w 0x99455d880111a9 0x138c3364f9385f6 0x9e40c48c129f8b 0x1f5a609c2ab1176) (w 0x1d4447647d78022 0x23344bc899d1122 0xaec46c485190a2 0xbec2da8f149123))) (q (q (w 0x3fbc6b183dc9fdf 0x29b44ef4fef8d8a 0x3fbc4284a6d8a6a 0x35d45a28b850a76) (w 0x4c00887a690a3 0x3f0468647a7801e 0x39246ba853b10a2 0x3c00987d690a3)) (q (w 0x1e2453685728faf 0x17f46458686968b 0x250c73089491daa 0x21044408ff29a1b) (w 0x258c4c588bd1282 0x21464288d7592e2 0x35d27e0cb151775 0x23ba428c8510b0a)))) (q (q (q (w 0x21444d74d759576 0x9ac7c28acc90a3 0x3f2e5b08fca9fdf 0x9ac52a87f11929) (w 0x59c6454c958cee 0x3c6446c8a4d1917 0x3f2c50d84bd192a 0x32565fd8f8d0cee)) (q (w 0xb3c35c8c831d9d 0x1c2c05d4ecf9ac6 0x34942be86cd02ce 0x33741bc827304e2) (w 0x2d0451c88cb092a 0x1fec3cb85bd0dfa 0x147c33b8a4d0fee 0x9ce1d9853b097e))) (q (q (w 0x25d41ac8e151fcd 0x325413989130fb2 0xecc29d855f0ac2 0x38542e0890684e7) (w 0x247c3e4899d06b2 0x157c29d8c9504e6 0x2a42139c3b30ac2 0x3e2264acacd162a)) (q (w 0x2bfc2da89930d02 0x30127c4cda11b96 0x3e246d08f8d859a 0x3bfa139c2730d8a) (w 0x16d44cf867d1fda 0xecc5c282730a76 0x16f45174da190a2 0x2a940628f89900a))))))) (q (q (q (q (q (q (w 0x267c527867d066e 0x221c5b685b51236 0x36847a982730766 0x9ce7248851170a) (w 0x12fc4968c9511c9 0x2b44094da192e2 0x1fdc3cb8e49892a 0x1b14771898f1b62)) (q (w 0x32b467b824b0d7e 0x368416683591c2a 0x14ec2af85610f0e 0x12fc48b89410766) (w 0x32b64c5897112c6 0x3145278f691259 0x201440185bd145e 0x26445b6867d1562))) (q (q (w 0x250448b8cad110e 0x2144139896312e2 0x2c3a139c3b30a76 0xc9a656c6c51b96) (w 0x16141394da18d8a 0x11ac0b38be69b97 0x3fac2bd857d012e 0x2d0424a84a71a4a)) (q (w 0x1fdc3fd87970b7a 0x2204771898f1e8e 0x89465684bf117a 0x14ec2af85610f0e) (w 0x32445734787922e 0x1b54379872b05fa 0x344573c58b1a46 0x3141c08a4f125a)))) (q (q (q (w 0x28bc2528a791a4a 0x20242de87431682 0x2db455888051006 0x262c3c388871322) (w 0x25c44a08917097e 0x22044b18841117a 0x214427382731b96 0x2ea139c3b30a76)) (q (w 0x208a1d9c16702ca 0x59c1598a9115d2 0x9ce13989ae8f0f 0x214633e826b17ed) (w 0x2ba633b867d1349 0x15f25b6c9bd04ed 0x296c31b857b0aea 0x99c50b8b410dca))) (q (q (w 0x1fc43fd87970b7a 0x147c3388abd0fee 0x2f622bac547097e 0x1ab4354832f0c3a) (w 0xa5c0d384a494b7 0x1d642de82511a4e 0x31dc15341a78556 0x14e47cd4be78542)) (q (w 0x31de2da88e897ef 0x23922bac5751ea5 0x15d44b88e3b1612 0x15d673e8b870a3e) (w 0x39a2648c3551eb9 0x32b6203864313e6 0x7dc5ca84090bed 0x1e5c6af44098c8a))))) (q (q (q (q (w 0xd541ab8d18972b 0x3be4245801a9abf 0x34ba6e5c109091a 0x357c6e58d190c8a) (w 0x1a444c985f9195a 0xc445ca87f71baa 0x122c73d4b959dca 0x2e562da8b949a33)) (q (w 0x1a443fb87971ae1 0x3b9c4c583110c0a 0x2e565c38273172a 0x34660848ef91a31) (w 0x42e204810b0755 0x2fea1d5cb9517f5 0xeae66883ab0aea 0x822204cd0b11d1))) (q (q (w 0x24c447482098e4a 0x3f642048d630f36 0x15d629d88428813 0x24c44748f1517fa) (w 0x1a7c17c8fd91ac6 0x1b144c584090a12 0x2ff42ba8a6c8813 0x358c49688e50aeb)) (q (w 0x10242da8b7b0d8a 0x1d343774409970e 0x3f3a421c7970e3e 0x102666883ab0812) (w 0x16f46e4884311d1 0x71c25f88c51092 0x3b4424680e294db 0x38ac15089d7080a)))) (q (q (q (w 0xcbc78082cf1756 0x106c1868052972b 0x18d447481671792 0x9cc1e58b950d62) (w 0x18dc44488490756 0x102471c898b133e 0x201462689931b06 0x267c536876f0f66)) (q (w 0x38e469e84bf1316 0x262c7ec8409170e 0x234442188ee80a7 0x276c67284a68757) (w 0x123401d4635897e 0x18de580848b035a 0x24b2536c5b500a5 0x18d406780c50c6e))) (q (q (w 0x2dec4c8854711ca 0x2e1c204805314da 0x58c2be40539f9e 0x14e0298cd082c7) (w 0x10262b083570d81 0x18de4d28e3d1b2d 0xce619c825506e5 0x1a2a536c30f03d5)) (q (w 0xc4428f805d0cba 0x7f202ec9a511de 0x3442544b959a0e 0x31543ea8572989b) (w 0x1ce435047d58e7a 0xdb41b982f90af2 0x147c58645798a12 0x122c2468d1e8e73)))))) (q (q (q (q (q (w 0x361c7488dba99cb 0x305417a8105138a 0x7e400a831f1ac2 0x2e24140866a9a0f) (w 0x222c2838109075a 0x2bf47cd842b13e6 0x64c0ca889f1b76 0x339468386c703f2)) (q (w 0x39f2445c27300a6 0x2b45fd86e70ce2 0x38fc16882f9051a 0x185a373cb870bf2) (w 0x227c0e282490496 0x222c79781810dce 0x14c67281f91a0e 0x395c68c461784e6))) (q (q (w 0x32b4672810b0022 0x24d230bc2730c2e 0x18de35486710c6e 0xeba373ce930d61) (w 0x3cb21d7c4a5196e 0x38fc14581971f7a 0x1b9e2a386e69117 0x227e77185b51dc9)) (q (w 0x14a656c6c715fd 0x351c1f24d079f1a 0x20141e485bd075e 0x39341b286e70102) (w 0x358421a8431065e 0x6540be8afd1f32 0x5403a83611b0e 0x185c72084bf0032)))) (q (q (q (w 0xc7c60a8d070a8e 0xebe672805304e6 0x14ac4eb81951b0d 0xebc73e46e7802a) (w 0x9cc029831f0dce 0x3c7c4ce43af99ca 0x200c5218c350dcf 0x395474985470d52)) (q (w 0x2e1c71b8cad18d6 0xebe30b8053075e 0x3eb410b8d791b0d 0x1a7434f836113ae) (w 0x254a57ec31f0d8a 0x3417b4ce59b06 0x341e1398353149e 0x341c0fe82131e6d))) (q (q (w 0x341e13983531c2a 0xce2685c26f0da9 0x151438182b302ce 0x3b2c7f586d511ca) (w 0x2d04374826f04da 0x1fec3fe8f810b7a 0x2b0c33983970fee 0x2624496898f1dea)) (q (w 0x16d44208881117a 0x8ac01a48bd897e 0x3fac254837506de 0x9b415980cf02ce) (w 0x16f45a086e904de 0x1fec3fe8f8111d2 0x24c434886730fee 0x267446288491326))))) (q (q (q (q (w 0x227c25f88bd1316 0xebc57e8e5505f2 0x9cc0298617161e 0xebc683888b0457) (w 0x14c168861704e6 0x1a461a980708c2f 0x2e1c30b8c150456 0xebc029827305a2)) (q (w 0x8ae7388d8080a7 0x168a029c05319e9 0x9b40634025804a 0x1e5c37e849304de) (w 0xebe0c185a2818f 0x1252029c0531f9d 0x8243d24617951e 0x21417742099022))) (q (q (w 0x227e6708c3e9117 0xcb245ecc570d15 0x87c0ce4a8f8446 0x14e2428052843f) (w 0x2b62541ca8313b5 0x171c4924ad98556 0x37ca683c93119c3 0x23c2697c6a10872)) (q (w 0x320a6a3c2ab0562 0x134c3774c83869e 0x39c461885808ddf 0x35c61318fb89abf) (w 0x24426bcc6c70cd1 0x1c8c49c4d8195b2 0x237c15989268e47 0x2c9475186b09b2f)))) (q (q (q (w 0x3bac4b64dbb9d6a 0x23526e5c94b18de 0x10b41304e1582ce 0x242a1f4c3eb07d2) (w 0x330a216c935157a 0x136446f4cc384c6 0x134c46e4e3b899e 0x3ca71dce3b129a)) (q (w 0x35c44904e3f816e 0x39f67db8d289ae3 0x3a4628f890b11b2 0x39f275ac8431009) (w 0x3d4417a4e7d8a3e 0x3b9e58b88969da3 0x211444288c113a1 0x18c030861a93a3))) (q (q (w 0x1b6636c8eac9dd7 0x22f613182ab1179 0xa82752cea51259 0x341534ef5801a) (w 0x3cde63b88e49e5f 0x20321c3c263070d 0x28cc150480d8ce2 0x1e27a3c2cf1602)) (q (w 0x3d4624681f50916 0x24dc490853511dd 0xbda7aec96d12f6 0x1d2c5d04f699ea2) (w 0x2fd27cdc6710d5a 0xc441564bf584c6 0x25ec49b892111de 0xc7c34f42ad92da)))))))) (q (q (q (q (q (q (q (w 0x320e1678c829f5b 0x3d1e6418c551e8d 0x16ba448cfe51121 0x16ba7dbc3c70076) (w 0x275a7dcc5ad08c2 0x11746e04f259e4a 0xf1c4da8fb69b83 0x16bc5e785aa9f6f)) (q (w 0x12342458fb69f97 0x3d5e3848f569fb3 0x2e027eccfd900a5 0x184c3504fe7859e) (w 0x1a8417585069fdb 0xbae7158611080a 0x38ae33783df03b1 0x151c33c858713d1))) (q (q (w 0x3fce4948937125e 0xdd27abc5471ead 0x15c41d58aa90ede 0x3d7449085490a8a) (w 0x3d5c42a889511a2 0xcf45e543ab8a42 0xeac4bd891311c2 0x3c5448d45219fe6)) (q (w 0x2fe429045719c72 0x25b47ab89268a43 0x2fe42908f1592be 0x236475a88a68a43) (w 0x242c4528829125e 0x244a75ac929126e 0x2fe475a82630756 0x288c47043ab8a42)))) (q (q (q (w 0x14867058f571226 0x98c4908f571225 0xeac75a85218a42 0x38ac15485711e2a) (w 0x19c17c8bf90822 0x4141778eb30306 0x3d4472f82411cb2 0x1874326807d1ed2)) (q (w 0x26d40d783a90b5a 0x1234175848b1cf2 0x3f9c7ec83cb038e 0x3c1a1d5cf2500a6) (w 0x382e2d9883f02fe 0x6e40bf8f07156d 0x35840ce4e598b5a 0x3d4472f82ef0642))) (q (q (w 0x122c73c8e590c9a 0xeac029848d05d6 0xeae310896485d7 0x2b82175cf2505d5) (w 0x1f2400d851f0ce2 0x443eb87a70f5a 0x30941e3883f0c82 0x20fe70f883e8f5b)) (q (w 0xf45ec86410021 0x14c68c848b107e 0x10e47df4e1f891a 0x397c082850505de) (w 0x382c3268f691ea2 0x122c0298e79074a 0xbac70f8615091a 0x122c1e34e0b88f2))))) (q (q (q (q (w 0x1932705ce0b1d6b 0x3c1e2d785ab0496 0x41417782811e55 0x193472f8f691ea2) (w 0x3c1c1dd8e791cb2 0x14c70f8e0b0cd6 0x382e175848d0d8e 0x346411e80130f59)) (q (w 0x14a3d6c48d00a6 0x171c7a54e1f9e0e 0x1eb475a8e1e9cbf 0x1eb61758e0b17ee) (w 0x4c008803d107d 0x20fe2468d19047a 0x396427f8a810c99 0x20fc78383bb1cf2))) (q (q (w 0x14c7058bf70f5a 0x16b2175c2eb091a 0x23c227fc243048e 0x117477847ad99a6) (w 0x2a6a41fcafb16fa 0x334e7dc8a81835e 0x1ea68ccda51235 0x14c175848d19a6)) (q (w 0x382e4da8a9a99a7 0x1f7a669c48b19a5 0x3c2448087df84b6 0x34aa70fc9191326) (w 0x39e63b087571a8e 0x19e473c82631819 0x31ac7818e1f0b0e 0x1b9c2a38f9a9c3f)))) (q (q (q (w 0x38bc7818e55067a 0x266471689a49c5f 0x12f4717896d133e 0x387c03a86c70cd2) (w 0x350c1c983a7086a 0x20fc5cd89b505f2 0xef4246848b00f6 0x115c31f8fb9033e)) (q (w 0x20403f8cd31492 0x239a1d3c2eb00a6 0x3c24497891917fa 0x350a41fc96512e6) (w 0x39a400c89b508f6 0xef45248457074e 0x20403f805319a6 0x16ba175c48505d6))) (q (q (w 0x247a01dc03b007a 0x25e449a88ed0a6a 0x3c647bd43a79c7a 0x265c77b8b3a8a6b) (w 0x5ac0ad4b3b92e6 0x387e67b8cd381ca 0x38b6246848b0075 0x1a8417a81051389)) (q (w 0xba617484fd03f2 0x161c2ef8f3d1655 0x38be31086790bf6 0x24222b8c571107e) (w 0x267c49089370fbe 0x141c1f78571107f 0xbe418f8df30a52 0x67c0d7817f05ea)))))) (q (q (q (q (q (w 0x12141748f31065e 0x15c602982eb1c5a 0x15c273cc24d0c99 0x39e42d68a330212) (w 0xbac0298e2d05d2 0x28cc4f585ac85d3 0x38b402945719f96 0x241c3ef891e93d7)) (q (w 0x1a663388699126a 0x10b649a8f190859 0x10b414a82631a31 0x201440187591486) (w 0x350c41f86990d56 0x10b62d789b5033e 0xab428f85211d21 0x6040c18f15074e))) (q (q (w 0x187421683a90b52 0x10146aa8def0f3a 0x19a425e848508a2 0x1b1c029866b0552) (w 0x17d2156c2f903f2 0xbd41568e4d0082 0x424798832f03f2 0x2422156c0530ae2)) (q (w 0x1ba41158cdb186e 0x2ad43f887fd142e 0x395437382f90d12 0x16b40d7817f05ea) (w 0xaa41568e371cf2 0x42436384850cd6 0xba419780530ae2 0xab617589eb1e62)))) (q (q (q (w 0x7bc17a42e99cd2 0x14a44eb8df303df 0x117422c8afa874f 0xe9e1d38506885b) (w 0xd94290c1bb1f71 0x14c156808100fe 0x27ca156c2eb05d2 0x25e2174c4070c7e)) (q (w 0x18c5e242eb897e 0x1a665e38b130d13 0x2552175c2eb12d5 0x2a6a3efc9570c42) (w 0xeac4b341b38366 0x20fe1a589748757 0x27ae22f84630b55 0xbda519c2ad00a6))) (q (q (w 0x193472c4ab5972a 0xbda5cac1591df2 0x2f1600881f50ae2 0x25d25e3c64d0b59) (w 0x12144414c37894a 0x220e24682ad0916 0x140c5e2807d1729 0xab40298a331106)) (q (w 0x220e19e8934855b 0x2ad2519c4e30cd1 0x1d6456c4b9580fa 0x336e141866e978b) (w 0xf0632383c10b55 0xf042b88dc30025 0x346615680530076 0x3ee40d78a491535))))) (q (q (q (q (w 0x4402982ad0c8e 0x3b1c4b34def9a32 0x39e61aa8dc29c6f 0x14c73c848d1bdd) (w 0x1ce43c44def855a 0x1f543eb87c9097e 0xeec2d547398fb2 0x1e8a03cc64900f2)) (q (w 0x1ad439c8afd168a 0x4c3eb8ab70c7a 0x14ec02980790fb2 0xab46f7855f0aba) (w 0x4c68d87a68e73 0x19240d985ac8f47 0x157c02987a30367 0x1ce61568def0e72))) (q (q (w 0x4472b86491cb1 0x2bf61688e2a8f47 0x3c1aa84ff05bd 0x157c02987a30e72) (w 0x23e239cc2ad1bde 0x19246584b459882 0x14c68c855f0faa 0x310639c8293055a)) (q (w 0x2df40dd8ad70b59 0x12346204ad786a6 0xab4029873915ae 0x2b5e1ab8b948e73) (w 0xc7470f4c418212 0xbdc242869902fe 0x1b142468c4105e2 0xd5c08484091c4a)))) (q (q (q (w 0xab439c807f0ac2 0x2f74498469980a6 0x204446d4739928a 0x310649e893b1246) (w 0x3f2a68cce131025 0x23d268dcdc1071a 0x2f8c5c04def8ba6 0x20ba709c1b5059e)) (q (w 0x1904236482f8c7e 0x3966169866a9c3f 0x1a3a75ac31104ed 0x1dbc3fb8d8f0622) (w 0x362453a890c8d1f 0x1ba46bb8d8e9de3 0x2d843fb87fd0e9a 0x29f44bc4d779de2))) (q (q (w 0x252449a88ed123e 0x1ba475a8d8e94fb 0x2d843fb87fd0e9a 0x3ab43028ef09d6b) (w 0x3bc67ed8d8c9d5b 0x23a44988975128a 0x3c0e2708a1a9def 0x29f649a833114f9)) (q (w 0x5940b88099026d 0xc447108f3906d6 0x5c662b8a74826f 0x29d413182ab18ad) (w 0xc4445e4c578622 0x157c2b08012917b 0x3c5615c88d49e13 0x241c4a48c73123d))))))) (q (q (q (q (q (q (w 0x75e0da81d698e7 0x5c2792c3591bed 0x334a0b8c2630622 0x3bdc4ce4f2b8212) (w 0x3ce67ed8c189def 0x241c4a488ed0662 0x16aa79ec93512f2 0x5941b7438d871a)) (q (w 0x24d46a38c729e97 0x252479c88ec98e7 0x3ce649a8979120e 0xc445e4813711b5) (w 0x3ad43af86e91b1e 0x35dc75687f10ffa 0x265430089a0826f 0x24943fa88f69aef))) (q (q (w 0x3ab6324846c9b1f 0x2a245218a151cb5 0x3d4636586c09cb7 0x178a7abce070cc9) (w 0x88c7cc45e38cb6 0xca61b083288cb7 0x107e20f84190af5 0x3d767a080091bbd)) (q (w 0x17920afc15f03d5 0x212c49845e38bc6 0x1fa4542882301da 0x23a456582c102ce) (w 0x208a160c9751236 0x39722f2c1670566 0x27b633985df13da 0x2b2e7ba81510d85)))) (q (q (q (w 0x23aa4ecc64713b1 0x4c6a047878f0e 0x377a7cccc8d0022 0x339c4834ddf8082) (w 0x3e6e2e6890299cf 0x23aa7dfce25135d 0xd640db4fd99522 0x3fce0fe8cfa9fb7)) (q (w 0x26ba7fbc1b50785 0x140c7b441b38366 0x1a7c194869a8a07 0x3da679189668653) (w 0x27d27fcc5cb12ad 0x17144ba8c37160a 0xb7c12185b10752 0x14ec6d787a300f2))) (q (q (w 0x15744d385610abe 0xd5432481b308fe 0x1924236890480f3 0x1e603c899b0b92) (w 0x1f820d9c5871e9d 0x25144fa85871e9e 0x36bc2e289751326 0x1c7216fc0790aba)) (q (w 0x17244f489050752 0x9944bb86490b0e 0x266c48e89470d02 0x14ec03c82df132a) (w 0x26bc23f855d134e 0xb7e1aa850280f3 0x3db4236c3591c31 0x1c741d484a50f3e))))) (q (q (q (q (w 0x19242c385cd1206 0x17144c989450d02 0x15744d38de90a76 0x140e03c82df08fe) (w 0x11b44bb8ec31265 0x1724482871d0752 0x26544cd86810b0e 0x192416f8503128e)) (q (w 0x11fc2ae89a70a76 0x36aa03cc9af00f2 0x353a16fc6491962 0x82446d446d859a) (w 0x24f429d8ecf1246 0x1d744dc85b08413 0x351c4f486610752 0x1a042c385038662))) (q (q (w 0x1e8e5b08ba70696 0xd2a4dcc4bf1279 0x32cc25249f5897e 0x32ce3ac85bd052a) (w 0x211448c875111cd 0x25cc4a188c1110a 0x1c741d489e8908b 0x1c764ba86490a76)) (q (w 0x11b44988ae311d1 0xb7e16f893a910b 0x82648682091ba5 0x27d43248cb10f45) (w 0xb7c104853b1d5a 0x2bfa104c2df108a 0x23d468682df8d8a 0x1e8e46d85c902ce)))) (q (q (q (w 0x11fc03c8ead00a5 0x235464a88f2908b 0x1e8c422834b0b92 0x14ec104846d17f2) (w 0x11fc02986990ac2 0x8262ae855f00f2 0x1fdc3628f671339 0x2004498874d1e4a)) (q (w 0x99438e89030a06 0x12fc324853b1236 0x259c4a2868112ea 0x161c44289930b0e) (w 0x25d44c98945097e 0x14c34c820912ce 0x157429d847f00f2 0x8262c38d3a80f3))) (q (q (w 0x25aa281ca451ecd 0x3ca238ec93b1fba 0xaf469647a39dc6 0x1bfc18986f2908b) (w 0x221628f8d251fd6 0x23062db84d711c9 0x387c1d484a511f5 0x157c29d85d11f96)) (q (w 0x11fc2ae89a70ac2 0x17463f0831900f2 0x3afc49882b50e71 0xea456e8caf033e) (w 0xc642e88945186e 0x42c29d87e11396 0x11fc2ae89a70c8a 0x6e43e845d180f2)))))) (q (q (q (q (q (w 0x19942d682b5037a 0x15744d386450ba2 0x32e20dec07908fe 0x1e40de899b1c3e) (w 0x182c5b441bd935e 0x15ec20f81eb110a 0x3b5469288cb1fd6 0x174651c89451292)) (q (w 0x24a2305c0af1259 0x15c2057cf5f015e 0x11fc02985610abe 0x1fd4651876c8fa3) (w 0x19144938ebd04d6 0x24ec362896b0602 0x259c70f88f90216 0x14c03c87d1003a))) (q (q (w 0x2442442c47f037a 0x23e4442846d157e 0x42c49d896712d6 0x387c3e8801d0d8a) (w 0x1e40de847f00a6 0x15842af8fca910b 0xa52479c47f00a6 0x12943d2875d102a)) (q (w 0xcc415888f30752 0x252449a890704d6 0x42c2ae853b12f2 0x1f4400e86c50c8a) (w 0x6f423f80531c3e 0x3fd42e8429580f2 0x16f450e8a430f66 0x3f2c1d484a50f3e)))) (q (q (q (w 0x22a44a2893d1daa 0xc445545d190da 0x119c5a98d42902b 0x15ec1c98d8f10db) (w 0x2d0437488cb1636 0x1fec3fe87970b7a 0x387c28f8a4d0fee 0x22ae180847f00a6)) (q (w 0x9ac1588cb30fed 0x24c44818ebf149a 0x387c32288ab1dca 0x22142e8847f00a6) (w 0x14c3e8801d0d8a 0x89403c810b037a 0x14ec2ae855f0ac2 0x24a158c29508fe))) (q (q (w 0x25d447d80938602 0x17441588f5f1252 0x157c2ae853b052a 0x1b1408582250ac2) (w 0x14c70f87d1003a 0x221403c81bd08fe 0x14c3228cb0852b 0xa6c47d42b188fe)) (q (w 0x1ba425f892912ea 0x17c42fc8d890ffa 0xa544dc82eb09fe 0x1b1470f88850562) (w 0x6f402987d1003a 0x11fc03c810b0c8a 0x35045ae40798aba 0x157c784800f0022))))) (q (q (q (q (w 0xad4104410b8ac2 0x8261328208837b 0x2ec20c83131811 0x232c5728c870af6) (w 0x290c18c8b4116f2 0x1f843f48a7b143a 0x21144db87730fc6 0x19cc25f82b50fca)) (q (w 0x42e03c810a852b 0x1e2214dcc3907cd 0x12fc29d8573192a 0x1c543eb855d0fb2) (w 0x15842af847f0d32 0x1e22158c10b00f2 0x1f5c29d85091612 0x315439e8a07192e))) (q (q (w 0x1f641588a070652 0x2b7434c8c550aba 0xf423f80530e7a 0x1e40088f09001e) (w 0x42c362855f0ac2 0xe4c5a0829a8563 0x13044e687fb0f4e 0xac43e48f43167e)) (q (w 0x1c5400d87a90d02 0x42c029869915ba 0x4401b803d097e 0x3c243ec873d001e) (w 0x157c2b080790fae 0x6e23f853b0aba 0xde03e80810ae1 0xdb201ec2fd0de9)))) (q (q (q (w 0x3cfc55486f505fa 0x1d5c7ec4079822e 0xa6e34087610217 0xde00d80371b85) (w 0x26ea158c4510971 0x26ba03cca3900f2 0x15246a24037806e 0x106623f89b085d7)) (q (w 0x16dc30587a3131d 0x1c0c01a88d28973 0x9b42de80c705d6 0x37547c087f704de) (w 0x2324446884d1aee 0x2654339858d0a3e 0x17147fc40359342 0x114427283e485d7))) (q (q (w 0x269c05743e58f3a 0x11462e38958815f 0x11fc02986490b59 0xdc0298dc30492) (w 0x114201bc01b08fe 0x3fe44cd44c18b8a 0x191c7cc44e58982 0x17242e289048abb)) (q (w 0xbc41918f2a8abf 0x1b0c01b855d0212 0x3ee22b0c48d0036 0xdc5244573835e) (w 0x16de2b0835709ca 0x191c2aec00f0ab9 0x15841ab80370b6e 0x16de0b388dc8ac3))))))))) (q (q (q (q (q (q (q (q (w 0x257c48986ef11c1 0x2a1425486d3116a 0x1fa450e8a890632 0x174633287e30fc2) (w 0x17ec42187c50bc5 0x25a44ca891d11d6 0xea42e8884d1192 0x269c26083cb07ca)) (q (w 0xb021f2c1c707de 0x266c48d88e9016e 0xaa416b83e512ce 0x2df41d388a3018a) (w 0xbdc55a81dd02fe 0x191c3ea810914a6 0xa4c1ca83530c3a 0x11fc4d380370ac2))) (q (q (w 0x2d5471642c18036 0x8d42268078874f 0x1e21f2c26b0662 0x7940f3844311a6) (w 0xf9406885e10bbe 0x1ba43ae8331052e 0x1c143838a250cc2 0x9ac34086fd0f8a)) (q (w 0x9ac2c3829a80f3 0x25dc4ca8933128e 0x6f214dc2c10b8a 0x264c498868104d6) (w 0x259c4ba899b128a 0x6f6160847f0536 0x1bfc36680d10891 0x2a841658d7c8537)))) (q (q (q (w 0xf940c98e6887cb 0xf965508c5508fe 0x2234426875111d5 0x251c23f89691192) (w 0x38641ad83e48893 0x112448e855f07cb 0x356c60f4449806e 0x994340833303ca)) (q (w 0x11244bb444d85f6 0x11260de82c10b8a 0x1a0448d82bd0411 0x392c6f18e6c8413) (w 0xf947cd455f86b6 0x266c4a289930412 0x6f4224896712ea 0x26bc23f80370582))) (q (q (w 0x8261da88d2837b 0x1572160c35b0fad 0x1af453480370812 0xed60de86cb0036) (w 0xad4180856f0529 0x267477289450662 0x231442489931262 0xed40578e6112ce)) (q (w 0x2be2e2847f037a 0x269c0de84b90831 0x3d42057c0af08fe 0x6f400d829586a6) (w 0xb0436043e5815e 0xdc00d86cb14d2 0x2bc23f89b108fe 0x17142af42c1837a))))) (q (q (q (q (w 0x6c3658a690d82 0x2be0de80af006e 0x140a204c1bd1d52 0x10241f281bd08fe) (w 0x2be05782c11182 0x147c5218d770d0d 0x2654339847f12d2 0x6cc4a342c19342)) (q (w 0x247455e87f1076a 0x268428f89950ce6 0x6f423f80af12d2 0x1bdc0ef85e68367) (w 0x124c08b8bf307f2 0x1e5c3e387830e06 0x161c3fb87f9018e 0x22344268d771baa))) (q (q (w 0x2654339851f1192 0xacc47541df9342 0x323421d81df076b 0x139c1a983571266) (w 0xb043d88feb0eda 0x25a44d0851f006e 0x11fc4d380af12ee 0x6c0de8f51065e)) (q (w 0x2640f38c1083bf 0xb941718c610226 0x21344998a9104d6 0x3232172c977111a) (w 0x1254172835b13b2 0x1fdc3f887970ebe 0x77c4a38301149a 0x3d4419781b304ea)))) (q (q (q (w 0x265433989690a3e 0x2bc16087571342 0xdc23f89a7037a 0xfe44f741b38036) (w 0x31c3e384930f06 0x18bc3fb87f90f2e 0x223442680351baa 0x16344d086730a3e)) (q (w 0x263410484e7132a 0x6f44bb82c10f3e 0x269c0d980af12d2 0xa54499403588fe) (w 0x2bc0d98273006a 0xd60de801b08fe 0x1b5414d80d119d9 0x39a2057c6f70de6))) (q (q (w 0x18f41ab8ab705d2 0xd401b89af1c4a 0x38944d541b38036 0x283a0dec0350036) (w 0xad433287e11396 0x11fc493893b04d6 0x8263f78e4c83bf 0x11fc4d381df1361)) (q (w 0x2f7446d41df8366 0x272c2d68755033e 0x3adc15a8d490fc2 0x77c0de81b3065e) (w 0x18f44d741bd935e 0x2ada0dec035037a 0x77e712863d06b6 0x6f400d8037135e)))))) (q (q (q (q (q (w 0x237a0decde9006a 0x16b214dc911197e 0x101c7b985f715a6 0xd40de86430366) (w 0x5fc0df41bd935e 0x2a245b684928583 0x1d5c50742e5943a 0x28441c242e984d6)) (q (w 0x1ee43668d23035e 0x63c0c489bd0de6 0x21345f98801120a 0x9e450e88c9111a) (w 0x342417d8a8904ee 0x39ac17d8f2705d2 0xba6499826b12ee 0x271409980ad0f0d))) (q (q (w 0xe1600487ef1ef2 0x10141c282e91239 0x11fc4b4820907de 0xcbc31e894712ee) (w 0x38946468151029a 0x42a104c1df1266 0x9ac10489a11946 0x269c01b81df1266)) (q (w 0xcbc31e894712ee 0x11fc0de82731c4a 0x42e01a81b30036 0x2b4c2d983bd08a1) (w 0x101c7b985f71336 0x6f4139863d0216 0x121423f80350366 0x42e7748e46806b)))) (q (q (q (w 0x6ce26d84d111bd 0x39ca0decd81124d 0x19442c142098e86 0x2e4c0158f9c84e7) (w 0xae4af893b124e 0x2ff44868aff1ba5 0x24f44a2892311b6 0x3e7c1cd807885d3)) (q (w 0x226434085870bf6 0x239c474881d10ba 0x37ea03cc26b11c2 0x3ec43b08aff0eda) (w 0xe161358aed18c6 0xe161c28aed12e9 0xe143408aed12e5 0x12f433582a900f2))) (q (q (w 0x2e9a1c2c3cb0cd2 0x2364181890b15fe 0x196c72643e59262 0x14241fcc69b0d3e) (w 0x169417483e5070a 0xac1ed8135065e 0x12f4534848b078e 0x270c242835b0cd2)) (q (w 0x1b0402989c90c7a 0x1a641d4801b0d8a 0x16ba015c47f006a 0x29a401b82e98e7a) (w 0xd4029801b0d8a 0x382a204c02b08fe 0x123424580770056 0x11fc01a80530812))))) (q (q (q (q (w 0x14a474a82611a86 0x123403b89b507f2 0x1b1453486c10916 0x14c00d89c90c7a) (w 0x1024015847f006a 0x191c4e182e88057 0x14c01b801b0d86 0x1ea03bc03508fe)) (q (w 0x122c2468ab70a42 0x1dc1ae86b700a6 0x11fc01a8699006e 0x6c534857080f7) (w 0x1dc01a847f00a6 0x3a0c6c3407780f6 0x351c3ab8bdc80f7 0x12347db8a9a85d3))) (q (q (w 0x1fc23f80530916 0x366a1fcc03500ee 0x249c204c26b0b0e 0x39844b589651276) (w 0x248c693890c8833 0x11266a38bdc8877 0x10ec2248eef1215 0x10ee72d87570eda)) (q (w 0xfb4147832b04c1 0x124c24a8393015a 0x199c50a87f70f2e 0x2fe4022812d1e72) (w 0x3bdc72a84190876 0x3d9c6528448825b 0xcac6c386e7174e 0x142476a8b1300c6)))) (q (q (q (w 0x67c7c18ef7025a 0x544245848d0b5a 0x1b0c1d3832f06b6 0x1fc01586990036) (w 0x11fc02983f900ee 0x30047c0412d806a 0x1e5c29a42619292 0x98453e868f0e5e)) (q (w 0xcae72a8e610e3a 0x56c031812b1625 0x4ae03f80e519a6 0x6c5b0832b01ea) (w 0x1dc246812d0d6e 0x11fc01a86990056 0x160c12d8e148657 0xe4c1f684670cb2))) (q (q (w 0x1e5c50f8b410926 0x28543fb87f90ff6 0x199c6a982d11e7a 0x2fe477b812b044e) (w 0xfe400d84190656 0x123409686b70c3a 0x1a6401580771caa 0x29f2195c47f006a)) (q (w 0xe9e76a871d0a3e 0x147c11382d11e79 0x3bf41d3871d0256 0x11fc34c801b0656) (w 0x1adc015803500ee 0x1fda095c48d025a 0x1b9c5fc8f6701de 0x2df41d480c5107e))))))) (q (q (q (q (q (q (w 0x38b40958e1315f2 0x1a64029812d0d6e 0x3be01a802b08fe 0x4ae23f80351466) (w 0xf6c130838518e1 0x169457f89b516c2 0x19ac15486691cc2 0x1e2096ce550832)) (q (w 0x1ba46e983e51936 0x4b479e8f670ffa 0x12f41e585a50832 0xaa472a8ef70cd2) (w 0x2bfc79e40798cd6 0x1e41d3871d0a3e 0xd6c0958e2d1dee 0x3bc36086bd065e))) (q (q (w 0x11fc34c80530036 0xd403b81350056 0x3a2c3fb4077890a 0x3be437813680f3) (w 0x101c5df8f6b105d 0x4ae71281df06b6 0x14e45fb8ad30be1 0x4d640d893a825b)) (q (w 0xba2077c0ef18e5 0x3bc76a8f191946 0x17542738ef718e6 0x88c6c3869916c2) (w 0x17e430d820100c2 0x6bc0bf817b0be2 0x393473d8405091a 0xcbc2d6819f025a)))) (q (q (q (w 0xac095835d0916 0x14c03b8e250c7a 0xd434c80370036 0x243200dc48508fe) (w 0x192435e402b9f9a 0xde2e48900806b 0x1de5218e550d0d 0x77a077c3530d81)) (q (w 0x23a2095ce2506b2 0x4e414b412d856e 0x188458141378276 0x6c49f413b8cf2) (w 0x9d42238ee103bf 0x72469542018622 0x1d343ac86e904ee 0xcf4694811b0ffa))) (q (q (w 0x13ec1b641c98622 0x1292111c31104b6 0x1b4403785450762 0x89e0d487330e6e) (w 0x261c5ef850f1619 0x11fc15642618946 0x19a174cc6f056f 0xa2c6ab80c10442)) (q (w 0x1bc41ea80428657 0x12a419c8c190e06 0x2a14383876f01e2 0x1d6c3ac85450a92) (w 0xadc4a58a91192a 0x234444a899f05d2 0x23bc1598167019e 0x2a0c6ba42e9926e))))) (q (q (q (q (w 0x11fc4b6438591de 0x252c13282fb070a 0x6d448443859242 0xdd4197825b054a) (w 0xaec0b3899f1796 0x35d4544876d1b96 0x994477805312da 0x314490894b05f6)) (q (w 0x9f44c342a5870a 0x137c029896d12f6 0x3f821c2c0d91c12 0x267c0e583390416) (w 0x150c3a986e90f62 0x3a1c511879b143a 0x59c2858d1109a6 0x23bc4b6889510aa))) (q (q (w 0x372a0e5c92104c6 0x72c4c343a7855a 0xb4416789370552 0xf5416883a687ab) (w 0xf5633783a7859e 0x94e12983331999 0xf963e7850b1309 0x25d21fcc7cf1d5d)) (q (w 0xf9a203c9810592 0xef61de841988ea 0x33a21f2c3e50929 0x18145bf443b960a) (w 0x114621b85328893 0x12e62b4801b0ad9 0xe7c00983b90831 0x26142858a12873f)))) (q (q (q (w 0x12e21dcc96b12f2 0x3704206441982ae 0x140e0208e02881b 0x25aa290c5930ec1) (w 0x14d63e789850a16 0x24da0b1c51102c5 0x2dc4b68e091176 0xc3415d820b04fe)) (q (w 0x33c26582c88417 0x15766108cbe8a73 0x157e33c867b12fd 0x15865a88ea30d55) (w 0x5ba2b4cdf305e1 0x24aa2b6c2fb18ba 0x2f14402456f8a82 0x15b22e8c727067a))) (q (q (w 0x2884079456d84c6 0x18be180868c8c17 0x2382324c41517b9 0xcf4495465b960e) (w 0x1a0662388fc8ce7 0x206424b839912b5 0x1bc6433896e8d1f 0x105663784151d45)) (q (w 0xbd417781510759 0x1c1e2e788fc8e0b 0x2c3238ac5f91741 0x2d2425547338a16) (w 0x59c26985410e7b 0x24d44b589a5130a 0x119c591475591da 0x269471e8d7e8eb7)))))) (q (q (q (q (q (w 0x1e1e5c887bc8f07 0x28640980a11a31 0x1e264bc850f12dd 0x12aa3c1c7831269) (w 0x1e0c476479d953a 0xf617f803c8f07 0x225a17fc1e505c5 0x14da3d1c7f1142e)) (q (w 0x132c3c3453780c2 0x1ea661688088f0f 0x14f449b801b1255 0x6c46847b98a8e) (w 0x6c4c047bd9172 0x252c2628c948f8b 0x24dc4bd896d11de 0x1f462e389808f93))) (q (q (w 0xb4459087d592a2 0x19ec0a086a88faf 0x1f661b084508283 0x24e401a83570f4d) (w 0x1e542b6853b047e 0x237449280b702ce 0x19ac54f82a9059e 0x15b600d89510a16)) (q (w 0x1e9e28585410f29 0x237439182ad12a2 0x1c8e4ae890f0922 0x8fc47b832f1831) (w 0x1e6c374856d12ae 0x25442858d110f2a 0x243c46e87230036 0x19d40f68abc847f)))) (q (q (q (w 0x25444ad8f331a22 0x2374391801b0d8a 0x26922b6c90f0922 0x31923f2c96d0a3e) (w 0x10ec6a447ef856a 0x23b426587828877 0x14d43aa478392f2 0x160460d85828eab)) (q (w 0xdcc103833908e2 0x206e45f833d06de 0x20be03081f31ba1 0x1e1a442ca2b0955) (w 0x322451747878a8e 0x2c32455c0cf169e 0xec68f48bb8a7a 0x4c00780110077))) (q (q (w 0x1ecc3cb8d10801f 0x20dc2a88b5a8023 0x23061328a6e8027 0x154c06682090295) (w 0x1a0c07c815d066a 0x5762858a228297 0x752104c9c50d41 0x87412f42118422)) (q (w 0xcd62a08ab0843b 0x232e0b384d90b05 0x16ba469c6051731 0x27ea479c349071e) (w 0x142c62189ab8e6a 0x1d1450b8d4a9363 0xfa24dbc7b10f5e 0xb3452f49cd97b6))))) (q (q (q (q (w 0x5440fe8d6093b3 0x1844680810f00fa 0xa2c19580bf0182 0xc7c1688c151d4e) (w 0x283e6fa8d6093eb 0x30ba4d5c9ab1639 0xc7c5074a1188e2 0x4bc0be8a86941f)) (q (w 0x85c5b9806700f6 0x1a7434f8437159e 0x4bc5434a13863e 0x28c6f0412f80c2) (w 0x4bc62780671a02 0x1a7434f8437002a 0x149c1564a21863e 0x2884509801b1447))) (q (q (w 0x2a1a509c31f0d3e 0x5f4109812f0186 0x127c147412f80f6 0x2b3c0978b730426) (w 0x284c362831f1446 0x85c23f8a0e825f 0x84e097807500c2 0x343c69f83a30941)) (q (w 0x120423e847f0b5a 0xd941a280811eca 0xb346a986670e0a 0x254a1a2c2f502a2) (w 0xe8e472898b06ce 0xd14145847f1a7d 0xc7c6b082f502a2 0x284c09780750d8a)))) (q (q (q (w 0x7f412181d8868b 0x11c0be80850c22 0x199c27082890656 0x5f6509823b063e) (w 0x1d423f89f51535 0x27d402283ec83b3 0x7f621a843108fe 0x186406081f9150d)) (q (w 0x5f40ec81fd00ce 0x4bc03a831f068a 0x204205417d8426 0x18c1b083650bee) (w 0x1c14507801902a2 0x2140cc8d6105ea 0x26020ecc31f0442 0x24b20fec67b0c4e))) (q (q (w 0x84e4b889631156 0x121c1c584531535 0x7e40df85ad0076 0xd8417a8ed10bd6) (w 0x7641478d871f7a 0xb441668d530cce 0x4bc03a86c5063e 0x766509817d0d32)) (q (w 0x84e47282131321 0x15aa11dc8ab18ed 0x8ec495850b0c2e 0x19ec31380128477) (w 0x25844b389271726 0x1ccc477423b8476 0x8ec49b896d130e 0x3d4c1098bdf17f2)))))))) (q (q (q (q (q (q (w 0x121c1c785ab0426 0x9f2109c32f0d32 0x8ee2b588091682 0xd162da898112ce) (w 0x261c1c2850b1a6d 0xd167a9834512da 0x25f44b1823b1955 0x119c23b83451322)) (q (w 0x33f42b38465036a 0x3d1c243838f17f2 0xcbc01d821306a2 0x17ac0fc85ed010a) (w 0x18c1b082f505e2 0xa2c05680c31f7a 0x5f434c81d90512 0x1b1418f812f00ea))) (q (q (w 0x34cc1ce412f9426 0x59c39588e90efa 0x15f421f80fd06fe 0x9f47f584f309de) (w 0x2c320becd250a16 0x239c49781d98996 0x284c36282b68427 0xade166828a8477)) (q (w 0x3d721a2ca590f5d 0x2a1c03280610a66 0x8ec0978015063e 0x1ac40fe86ac8477) (w 0xe161cc88dc83fb 0x8ea1c7c5c712a1 0xd9211dc12f014a 0x120c11d44658102)))) (q (q (q (w 0x127c6fc412f825e 0x118c360423b96e6 0x3c3a23bca030d7e 0x9d417d82771f26) (w 0x17b61ad800e893f 0x24ba30bc5b512f9 0x15f230cc901059e 0x8dc35647338992)) (q (w 0x230c43442378d52 0x3a019c0310066 0xd6e1ac835b1fee 0x15aa4fac73b1009) (w 0x20da384c5510e12 0x11a2501c56b1416 0x67c5044469846e 0x28b41df861d0b5e))) (q (q (w 0x24f413589289413 0x13362668acc941f 0x2cd2509c04703ad 0x14f40b3850f0cea) (w 0x246c474899d0996 0x2352510c98112ea 0x2a444724a238b92 0x25ba515c941125a)) (q (w 0x19f4341897b0036 0x29662e289809467 0x1aa2537c6211335 0x4b44984a7d97ca) (w 0x2a0e285892a825b 0x123455bc48b0075 0x16b47dc864c957f 0x2b767b4857a959f))))) (q (q (q (q (w 0x1962571c54112b9 0x4c47047b58f6a 0x3c12572c8ef11c6 0x3a6a576c00f037e) (w 0x18844734b058366 0x2f4c2d64b1391de 0x8447594b1b8372 0x163c3b041918322)) (q (w 0x163e6718b988423 0x7e417a4b238a1e 0xa0c0288494966b 0x70467b4283815a) (w 0xb34114807d02aa 0x36f40f6881896a7 0x238c1cc8fa29033 0x25442388951099e))) (q (q (w 0x2f7c48a8981146a 0x2d7651a8e3a96b7 0x4bc284854116b5 0x232a5adc6990a62) (w 0x2db64cf8b6988e2 0x28d44ae850911de 0x23bc6888a1d0f62 0x2f7c5ad89871242)) (q (w 0x2d6e34c8531025e 0x2e866b98c3f1739 0x246c46b8b69121d 0x20e1318082977f) (w 0x2604498898b1326 0xce41038a6c978b 0x24941b98bc90b06 0x2da43698031028e)))) (q (q (q (w 0x81e44889db02ce 0x2364472808311cd 0x2efc5e2820711c6 0x289439286e90f62) (w 0x2d745d0879b143a 0xc3c4134083946a 0x51c5e4858306e6 0x2f1407680330da6)) (q (w 0x272c39286e90f62 0x1e6c50e8a2502ce 0xaa405b8c3f0f26 0x2382019c4d30cd6) (w 0x2fbc01988e30a7a 0x3c32386430106 0x1b04126832f06ae 0x14245ad86bd01de))) (q (q (w 0x14ec34c8531025e 0x28d454f8b628067 0x25b44af86c11922 0xcc4b085410a7a) (w 0x2aa2019c6990a76 0x2fe45864083861e 0x14245e18a3512be 0x259c6b1892711be)) (q (w 0x249c586895e81db 0x358c51a88df17f2 0x3b44b141478a12 0x159400740ed8066) (w 0x15963608df7040f 0x12ac4b68a9f1922 0x138c38087af142e 0x19ac33482cf124e)))))) (q (q (q (q (q (w 0x25844b3814701da 0x3b601986990a12 0x3a0a3ca9f0ac9 0x51c2b2c35706aa) (w 0x1e544714827953e 0x311411f4a25922a 0x1e5c5a08bbf187e 0x19ec35688051012)) (q (w 0x209c743833d144a 0xcc0978509146a 0x8fe34c853101da 0x196c640817d0949) (w 0x16f43a28b4109e6 0x1c9c40288031012 0xb647438a250cf6 0x564524417d8d32))) (q (q (w 0x18f45498e1f003a 0x74423d83e694db 0x29a422f84550782 0xd5c1aa800f0786) (w 0x54c2478b948783 0x1afc36086470972 0x138c0be8a6d0782 0x19ac33484bd047e)) (q (w 0x14c409785090b4a 0x5f607680330d32 0x245c47289df12e1 0x2c343ca8912847f) (w 0x14242da823e8783 0x1a6429888e9025e 0x4bc2848bf90782 0x3b401986990a62)))) (q (q (q (w 0x26ac46e417d82fa 0x26c448743c191d2 0xf043ca891b122a 0x14240be8a350783) (w 0xcc34c8531025e 0x2c24494417d81da 0x14246b188d91216 0xcc34c8531025e)) (q (w 0x12620bec17d01da 0xf0e05b81671a3a 0xf0c24cc9ab11d1 0x26c448a43c38732) (w 0x1c8c24c83c31236 0x4bc28483c08787 0x5f40768a350066 0x2362019c6990a62))) (q (q (w 0x2382076c90b0f2a 0xf06489817d8f2a 0x15ec07e843d0ee9 0x384c4b1443d9fd6) (w 0xbbc0a883648933 0x26dc2be436585ea 0x235c48a877582ce 0x189c47249b197f2)) (q (w 0x3b447482cf1702 0x15ac197833d0f2a 0xf3c5ac49df97aa 0x129427984ef06f2) (w 0x2d0451c8f6116d6 0x20243cb85bd0e8a 0xb644ef88051006 0x2f7c512817d0cf6))))) (q (q (q (q (w 0x25843ba88de82fb 0x2fe474389b102fa 0x1b14097850917be 0x1a6429880330d2e) (w 0x2f24041837282fb 0x174440580cb0dd2 0x364493833d0956 0x2cbc26f846f08d6)) (q (w 0x20d445888750e02 0xaec0b385410cf6 0x189c24c408391be 0x285c25586a9124e) (w 0x5f428480830f5e 0x25b42a0867b12ce 0x258429880330d8a 0x27ec4ab40838d32))) (q (q (w 0x262c4d589528197 0x1ec419c8fe0879f 0x12543cd8a1d0dd2 0x98c5e5830f061a) (w 0x137c06c856f0ce6 0x20f42a685bf12a2 0xaec0b384d310fa 0x254224cc0b70a82)) (q (w 0x2da42c1803f0eb6 0x287439287b101e6 0x25f461f81670f36 0x134c15d80b70932) (w 0xfe2a0898111c6 0xb3c5b48b210ad9 0x72c50e89370f62 0x267c47782bb1a22)))) (q (q (q (w 0x1c9c07640f3930e 0x15b426f80d901db 0x287450b87b1163a 0x1c5c06b41cb8f26) (w 0x13cc1c1813f013a 0x1bf43a2817509de 0x174440288031632 0xaa47bd80ed04c6)) (q (w 0x128c26f8b2101b2 0x30fc42e881d0cf6 0x3b471d83c281db 0x3cc01f867b0396) (w 0xcc0be80830d8a 0x1a642848531025e 0x3b43ca88e881db 0x1424079803f144a))) (q (q (w 0x14c401986c5025e 0xfe041817d0d32 0x26dc041cb1f11ad 0x244448a89210a82) (w 0xcc3628697007e 0x1a642848531025e 0x31ec1978fe68067 0x1c9c48586a90d5a)) (q (w 0x19ec04187af142e 0x4bc656403f922a 0xfe3518699007e 0xfc2a087d71229) (w 0x233c419403f8d32 0x1ec43cb8a430d1e 0xed8f66 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(1,136901345747033),(3,6896264405177887310378793408307204),(4,139101912670389),(5,14093884491596361850967),(6,14362566807),(7,13825851550),(8,1589820701945536537),(9,38387896273764454123626518),(13,2089179),(14,1153061708111863998),(15,396347557091360773),(18,881511234947517659560595226660),(19,7140240110045216009737335701307424),(20,1878068121399910419),(21,6862999512078061355058),(22,8539483772414766191041708695150614),(25,1121517817478733993),(26,1153061707843354799),(27,128654135664746),(28,106663500767378),(29,13020446866),(30,14499483149046451929092),(31,5050852369606126932118148014055476),(32,15906611389),(33,145140367032329),(34,1376393),(35,1638537),(39,1391681012522254396),(40,16711614553),(41,136904634491092),(42,229256563875932),(43,106394881037472254000619552),(44,1396148323836420118),(45,1441184869865873447),(46,14020669548871532847157),(47,4686035995257142181913),(51,13691617436),(55,14942214005766452543494),(56,855785096552456355),(57,1071986469458370723),(58,1139540462862295221),(59,15385719593231113470044),(60,1715940181196316708),(61,8154415747066865418386),(65,12987318527507672244276),(66,11476992165),(71,1540297599121809430),(72,1319070),(73,14056981996246466486313),(74,1396185707164639270),(80,7822248249101363986583),(87,17176050708345997806291394274155232019613418779577232843128836),(90,93091900048575593386844185),(93,10182836931263069331474),(94,10182981046451145187346),(97,116558702747794),(99,69958675696880839187531772158881611780),(101,1531333831985692757),(106,10256632915856673923090),(107,10256777031044749778962),(108,136903694672041),(110,9408879931715770310831),(111,9408915964910835785879),(112,100066162565266),(113,117658348609682),(114,117659959222418),(118,7160314572321919689082770851299413),(119,1153061707239088311),(123,15121510078609214046209153087049875460),(133,96722551909213838699708475),(134,67103500542403732950991004),(136,9335034398176925941915),(139,102770500979814154577051677),(141,8518926508084899576100688876322820),(142,1720444884228071486),(143,1585318751786737685),(149,9408897950512796254391),(150,100063679217721),(151,139104932552885),(154,64079931439111066505347128),(155,11437233557518980227103),(157,1630372891680661578),(158,117572721930475793989894150),(160,69293757475222517943071197891028713478),(162,945889557857630066377086394399),(163,1153061707843297470),(165,3357699267021869670425),(174,27506198594956063894962201),(175,2292112845403273377191477546893316),(177,12986931216290182045721),(180,11879678120),(181,1319068),(183,1441184320042999840),(184,37782916774039038707802132),(188,130869835760325128897200163),(195,92367500042293),(200,779215655409049736),(204,94569275629730),(205,6789212563826609037448),(206,98967590600869),(208,1396185707164540963),(210,2089281327771555914135819929124868),(211,4694447076246081615878405675588543264948617220),(212,10847144907794660253730),(213,15089787958356128956422),(217,14228070489),(219,855784546259722390),(222,93699573259375107755196438),(223,819750800968704162),(224,1035923583082487970),(225,1035927981128999074),(226,1035927981531660455),(228,172884213449391228194947663930077747396612),(230,4686022490507520434255),(231,1153060608599826555),(233,65289669010055928265121957),(235,8523224525002241286280),(236,423388948346626073),(239,140200215527482),(245,279798931323641768027426439172),(246,3121493),(247,846779545894019226),(253,860289794953273506),(254,14094294326858765549630),(256,14020363234275601367093),(257,114859537981652103437107245),(258,96725429042773705840017453),(259,1148540514956066990),(260,1139539913106489500),(261,435612610088987546716072703758708678852633),(263,126941195826498353548836900),(264,1878068121735553074),(265,8633895939908676845655),(266,1053964920901877919),(269,12685025454),(270,15906250926),(271,103915929796773),(273,309521886228221840827305336873),(275,31240734955747024382098370479569070210443013832708),(276,8486331036854419472534),(277,11806970141853008494648),(281,12819243180),(282,11437481256048577101871),(283,1720444884831944751),(284,128452426897000134244384806),(285,1139532216055275683),(286,1062978720179380399),(287,569517102243911594495095513143),(290,1153061708111864023),(296,1396163716932083743),(297,1441184319506030617),(302,11216124833512066236456),(303,11879694508),(304,628939431063284681851355455513),(307,231455385362467),(313,12987016795678487281696),(317,4464539958933763620920),(318,1585317102452645968),(321,102767881997072032582041685),(330,9408974521052310233271),(332,1711436585125765173),(333,11806871069256799731771),(338,628948803669872959987597607038),(342,1144051209248342203),(343,819721658540924933),(344,954874734923268232),(347,1121499673590669460),(351,9297996781647626633308),(352,819750801170038951),(354,11275280441),(356,1540281106246066198),(367,1148557009911980201),(370,567606275931139396653426319205436106080262),(371,16912449577),(372,76775977010466042359251031),(373,1638521),(383,777463220856599546766528233519),(385,382840057146810393),(386,8389500952),(388,7646782895129759473395760938139652),(389,14295179350),(395,1720444884831682591),(396,3383639),(403,1153060608600146101),(404,9445872505102641086644),(405,71636714043979869497786549),(410,210015244476475),(412,11806425144722022850592),(417,118477608298068373619736582),(418,1589840495638200382),(419,945879890288338208386951086135),(420,1040449175090118822),(421,117659019386966),(422,93696436745360302324047897),(429,9408879919619531792553),(431,139650796044470),(432,15906717853),(434,9371792768990950310058),(435,12987016786332369887257),(437,11585118262331840045082),(444,12617996333166656790595),(450,109956867596312),(451,11363577188362450542617),(452,119860593516741),(454,130857387516099),(455,119860190126170),(458,1148548761762881719),(462,12027736546106405347394),(463,7564070400960079577224),(465,12987543765763828203608),(466,116561655931074),(467,9372067502312316543102),(469,1053958869560975444),(470,1144045709810909342),(471,1603372184301748292),(473,1243022086671343634),(474,136347495374903),(475,1720444884026351671),(476,871585958027287738181166497824),(478,8523328119890110873736),(480,7896017163163836006485),(481,5152348599360925084385891580575829),(483,963883583378350274),(484,1035945575865442498),(487,8486403049913269846101),(490,9372067504513151737982),(492,71334740848004541286244489),(494,1376359),(498,102767992808157902369628180),(500,972890782700191880),(508,14020507397298741813308),(515,12618554848791361159190),(516,37783433354958736642760759),(518,1053969320089575618),(522,139650460467263),(524,122609909481623),(525,1585318751787130912),(526,1585326998124339232),(527,1585318751787130949),(529,126034501605920164077453380),(534,1040445327000658083),(541,4464535452037144838166),(542,32154218088736844192799426168134458004792840249362),(545,30830375736082308503060484),(547,1711470121371525180),(548,14020507397294648148081),(550,4169446078257637482537),(551,126941269766614630185648198),(552,1067474622353146012),(553,8486475169087140429960),(562,1144028117624864926),(564,285878490688016077780938724137827662803484845048643588),(566,9408961000904961990831),(569,12396716465226540220488),(571,1153061706232447158),(572,14027440328),(573,121510263562434),(583,119861130461347),(589,1711437685778645084),(591,93095110286450876052054066),(597,210015244476471),(603,1826967),(604,122609909481630),(608,16644636785),(614,12618117933655130562585),(619,206716306890777),(626,2031816),(636,38388007003778937642475576),(637,1445724208050700341),(638,1139539913173852323),(639,15503581355),(641,9445872497955345768629),(649,12544195846072802320452),(652,1711437685778686044),(653,1148520721598857277),(656,1878068122003849251),(657,1711437685778645069),(658,63140905975316892338747881808950509572),(664,138553297944788),(666,138553096568925),(667,1135028616763637933),(668,1540281106178695193),(679,12618036867212637823055),(682,14093884496544365502543),(684,15237582629112881274959),(686,1724912746103218201),(687,128657491222651),(688,14094150241908870299758),(690,140201558532283),(691,139652943790294),(692,1139522868662984858),(693,1720444882751512638),(695,981884782848499766),(696,127007418998942),(697,127007485927587),(698,633902378469559494555789074457),(700,7464719092237684909621568034242608),(711,37783433354951589817442378),(712,17780432595306561345418996226648489988),(716,126035128930333256831377458),(731,13422362657),(734,3449175),(737,11275133001),(744,4686022485557503238166),(748,6368978706467923512339789586587698),(753,13355938164705535279146),(754,10330573045877004509204),(758,1148531167496429742),(772,1711437685778686029),(773,103064173001323283021463560),(775,208915733127213),(778,16913375466),(779,126458467852378),(780,9187532492732100952104),(790,115461049885353759655018590),(791,14020088513050138345531),(794,3468379745757778092054),(795,945862966101698942509477904478),(804,93701122785810777024946214),(811,11806425158466388033568),(813,12987471649895002865750),(816,237502699683890),(825,981884782848458815),(832,119860190576730),(836,138552223965364),(840,9408681751889541669027),(844,136903896236219),(855,1720444884026638395),(870,14351864145614343290884),(871,11437553330685045260313),(872,14499438098204019703812),(873,153937533927429),(874,14647012050793696116740),(875,14794586003383372529668),(876,14020363264514386001979),(877,14942159955973048942596),(878,14794631044877875544068),(879,1076469725167837367),(880,1058450378587496602),(881,14094366414690984083550),(882,1531292598688980997),(883,16912810108),(884,3547457),(885,1724947384947843164),(887,56498437496288963642952000015119286276),(888,981902378725490711),(889,14315015698961427202052),(890,14499483139698522718212),(891,14610163604140780027908),(892,14794640053176776130566),(893,14942204997467551956996),(894,231455385731122),(895,14351918195407746891782),(897,14610172612439680614406),(898,9372022453122037629098),(899,119858042454089),(900,4685882870672667492414),(902,2285845),(903,3252501),(905,3186967),(906,1711498159052529724),(908,3350807),(910,9298122900030587584596),(911,3449113),(912,4686022482261115977790),(913,9372067495714910543944),(914,3547417),(915,1720444884831944759),(916,1720444884831887415),(919,563009331009085466),(920,3383643),(921,12987052815129657401376),(922,2892117),(924,93698614028645889986723878),(925,231455385772082),(926,38386863175031533095804960),(927,1441184320110108703),(929,3416379),(930,3416411),(933,3137917),(934,3449141),(936,2292127712471325035389964752306180),(937,3547445),(938,9372081016411545583740),(940,3449143),(942,3547447),(943,3383611),(944,229256362475570),(946,3219787),(947,27808540860943397254594580),(948,103367843513966311968006217),(953,4464526445387645911060),(955,1387137825644060713),(958,3252551),(960,139654889947259),(961,1144052858179993724),(962,423388398456578073),(963,572025877991710745),(964,1135026967226851414),(968,533621239635708683153523776462564964302854),(970,423388948212391961),(971,3449173),(972,227807264501303328064137478169),(974,194072325873719),(976,127242910916704578211946521),(977,14057256753761451196510),(979,572007186159804441),(980,1724930340504141904),(982,900818892795813940),(986,13023910283277224247344),(987,1585317652275527705),(988,100061934182454),(990,8456454161),(991,3449189),(992,4605253625684767295239665572372161529819217924),(993,3416427),(994,17113677914),(995,3481963),(996,76774685706857888080707678),(999,119860995530845),(1000,14630469705),(1002,14631370842),(1004,1067481769380102356),(1005,12080996517),(1006,3800452668132514504777),(1007,1053952272491208776),(1010,1144052858045317213),(1011,4169428064409286533161),(1014,1441184869328953369),(1015,206716306890807),(1017,12618144953603694714950),(1018,11806425146921314607145),(1023,11363464597822077575204),(1024,169328750534697),(1030,4686036005156035461182),(1031,1697908742471475270),(1032,12617996332616766644249),(1033,828761848514101396),(1034,193134968324319696343904960528),(1035,572025879401291831),(1036,38388006945221697126178836),(1037,32156604313393848626523430403768919993237821767684),(1039,1531274456747122755),(1041,693273021577830176428665282580),(1043,1153061707843297467),(1045,1531292598487392281),(1047,1139541563380555949),(1048,1720444882482847799),(1049,1711436583985127484),(1051,12618144953603694714902),(1053,1139513522209980564),(1055,14362673238),(1057,8539112346276597712080431336259588),(1058,4612235524108555321397),(1059,16644751449),(1061,104465886920727),(1063,1540281106246066246),(1064,572011035054530615),(1065,1540287703517159497),(1067,1387139475112828948),(1068,94569275646117),(1069,14362288217),(1071,119859250700411),(1073,968378385838825619),(1075,981884780365406231),(1077,12986931216839870775321),(1078,846811742625516076461525229649),(1079,12215189561),(1081,12654718666383810674710),(1083,304561662667983292341269348374),(1085,1144042955796766823),(1087,139650460000379),(1089,1135007170179334207),(1090,38386789383549989161566263),(1091,139652943757487),(1093,855787295844139173),(1095,1720444882952609847),(1096,100067638190133),(1097,15704498285),(1099,14094150241908870299742),(1101,115153652720558836355342361),(1103,36875853474462535420100633),(1105,1148520721666203814),(1107,1720444884228071511),(1109,572004987136565273),(1111,119860593524939),(1113,140754200223943),(1115,12987079853769784754256),(1117,3394610785512998756377),(1118,4612235508163153403924),(1119,12987079833428014211104),(1120,549495783347888169),(1121,11437233557519181594646),(1123,1387177408398270500),(1125,1585317651738599449),(1129,208915598811227),(1145,127007955943590),(1235,136353804877913),(1236,117661972242521),(1237,508958441114083401),(1238,16644882552),(1239,2031846),(1241,828761848581218452),(1242,127006881947811),(1244,963872580812054586),(1245,14462598659850004201478),(1246,25692219556204164505796614),(1247,1711437685778645045),(1248,1711436586065731637),(1249,1148549312122773662),(1250,139104127639708),(1251,1148557009912447166),(1252,1148557009912447198),(1253,3383607),(1254,1004421477649924232),(1255,1724175665335251888982071854546948),(1256,579387977797812130688010534940),(1257,1071985916615409820),(1258,1139541013624758459),(1259,139103053766828),(1260,1121513418693992629),(1261,1261054628464893974),(1262,1042451903236303653104731725849),(1264,93694961032856553415655449),(1265,1531305793096974421),(1266,2089303614319446410256819423412228),(1267,140754468577483),(1268,36875853483471386224148530),(1269,15503974607),(1270,579393721376191069620806434876),(1271,1630371791967707210),(1272,13355992210650044391466),(1273,1071985917487964323),(1274,210564664844338),(1275,14130485216627453763609),(1276,1769969080590188548),(1277,186923151433801),(1278,9298217480572712231082),(1279,11363757331797856657444),(1280,1711436583984914485),(1281,4685882870672667426838),(1282,127008023060646),(1283,1121496924677259414),(1284,4685768993413637039553103083790386),(1285,3137879),(1286,1387139475112869893),(1287,963872587053187123),(1288,508956791511097417),(1289,8523296583146639048873),(1290,1711496513744511068),(1291,3383679),(1292,38387859294705713016143897),(1293,136903694655657),(1294,3416405),(1295,3481969),(1296,1135026967227564144),(1297,11275214872),(1298,8043591115753512452181),(1299,824258248953872534),(1300,11363685296194319745077),(1301,11438017255881013248087),(1302,130857387614409),(1303,1540300897388240918),(1304,210015244476478),(1305,117655999266875),(1306,140754200223945),(1307,140754200223957),(1308,186922882998277),(1309,1040432681274646678),(1310,136903694672053),(1311,1121523313090568342),(1312,136903627808952),(1313,3416445),(1314,3121529),(1315,57491281268285738268900803298793144324),(1316,1071983718397493406),(1317,169882734575666),(1318,208915598639163),(1319,1121500773102297238),(1320,140754199961781),(1321,1139515171880214682),(1322,227057339220018),(1323,209465153175602),(1324,14630723674),(1325,115461086585174478713471070),(1326,37782400260718969076801589),(1327,136903493492920),(1328,3219739),(1329,37782916841616125345628210),(1330,15436677288),(1331,126457260343398),(1332,1153061707843354831),(1333,13423149168),(1335,1116962534630219883),(1336,2810177),(1337,17181909081),(1338,1711436585126035509),(1339,14351828114618972332050),(1340,12987079847172446527565),(1341,3449209),(1342,14094294359295969312862),(1343,8523395679932774949014),(1344,127007016149155),(1345,981884780566716470),(1346,3514649),(1347,9187325324954648723604),(1348,3416373),(1349,11843845622203148976187),(1350,1153058408301519029),(1351,1135037410910306460),(1352,1396163717200535577),(1353,1153061708111864030),(1354,126458199416918),(1355,109962437992520),(1356,9150409311109021220904),(1357,1638568),(1358,3137889),(1359,1153061707843297487),(1360,1040432131384615062),(1361,14094366416893698367582),(1362,1720444884831887422),(1363,1148521271623344282),(1364,2292105426830165765949484571869188),(1365,130857387352233),(1366,8523224525002375504008),(1367,38388006954229444257472567),(1368,210015244501051),(1369,1053962167961600093),(1370,8633932013241286017178),(1371,14698168466),(1372,8043757814362546061384),(1373,11363577188362316300313),(1374,1711436586065559605),(1375,1794210),(1376,12215083159),(1377,208915598762076),(1378,12618036868861905264713),(1379,102266259726501),(1380,12544200349672429494297),(1381,9408893446363412684955),(1382,12617996333166656675865),(1383,1144042963716128934),(1384,1585318751787155481),(1385,102266125508775),(1386,101167217803325),(1387,9408893422719886155930),(1388,1396149973036736534),(1389,6641602579141110317219),(1390,106393294446346228919369812),(1391,65592121875434663782187079),(1392,37783433377468488174182473),(1393,1144024262890971208),(1394,628939434309898140120049188886),(1395,234974297003670316004045373371446145005264809475751940),(1396,139654889168955),(1397,1121499673590669476),(1398,69823694150352510267965598),(1399,1058468521871622306),(1400,3652793136153727483908),(1401,1558297154224087069),(1402,846813858430293966679389700183),(1403,140204713124024),(1404,127006882062499),(1405,1071983718196240547),(1406,75263048758444140826796198),(1407,140754199945385),(1408,1121496923871953046),(1409,13355992210650044391498),(1410,16644735065),(1411,1585318752055656473),(1412,3468402264857574285337),(1413,1544786355409322016),(1414,3468402265407464333337),(1415,15705358435),(1416,128657491206267),(1417,1144042955796766744),(1418,2810167),(1419,3137847),(1420,38387896201687616417316902),(1421,127005338402979),(1422,12987016786332638421065),(1423,1585318752055631897),(1424,136903627710648),(1425,4612235516961863983178),(1426,1720475121737252923),(1427,569483248557709473859642834972),(1428,12544200348022356746265),(1429,1720444884026744894),(1430,309512516130751096919064748057),(1431,1585318752055590937),(1432,3121505),(1433,37783433291900095253938208),(1434,1058449279075770522),(1435,37783101322572609528234026),(1436,4686036005155968368732),(1437,623992509856440410850940780650),(1438,572015983461122098),(1439,1711436585461702748),(1440,3514721),(1441,2892119),(1442,116561655693396),(1443,544983387828879385),(1444,1724930340504141856),(1445,117661166788694),(1446,12986922209090927779865),(1447,572024778480082969),(1448,210015244632123),(1449,75264118597542821405933727),(1450,130857387237539),(1451,140204713124056),(1455,1153061706769293471),(1456,102266796671027),(1457,126458065911892),(1458,1396148323836420134),(1459,1396172513293557801),(1460,1585329197415997465),(1462,12987651811472283607065),(1463,112712626946228),(1464,12988048107348435787808),(1465,139103053717676),(1466,115459278781717465495486488),(1467,14093884496542821761055),(1468,15495828038945962917917),(1469,126455112409190),(1470,1040435979809480854),(1471,14020507397294648148076),(1473,116556622045277),(1474,14227923028),(1475,15436775508),(1476,1058450378654703779),(1477,1720444883825385566),(1478,140202632265839),(1479,37783433413508830065000493),(1480,14130629347210839908377),(1481,963886874127425559),(1483,1711436586065690715),(1484,208915598770267),(1485,855787295844130979),(1486,15436677144),(1487,1058450378654703791),(1489,3121495),(1490,232759326963731764562383650841),(1491,100066833342518),(1492,1067481766225600674),(1493,1139539911093215405),(1494,122608164495519),(1495,995399983871516829),(1496,14228070484),(1497,126458065199188),(1498,14228717652),(1499,15503507527),(1500,1724930340235640864),(1501,11437373172956055117849),(1502,103370979419924796610871351),(1503,1585377032077541428),(1504,1071983719337287846),(1505,954873079749468244),(1507,9371999958764675776678),(1508,1441185969645985817),(1510,8633891473697612832933),(1511,131405465313438),(1512,1116992771199557683),(1514,1720444884026613847),(1515,4686036004055114489926),(1516,1071985916682657955),(1518,11437260581316170539046),(1519,139652608213087),(1520,119861129764959),(1521,1040436529632567462),(1523,616563659809352239834249511062),(1524,2031784),(1525,3858194992761130064343556777338086281344843782),(1526,981902380738797652),(1527,981902378591313972),(1528,126458065084500),(1530,1724945734069313589),(1532,14363033689),(1533,16913318012),(1535,1878068121399943221),(1537,12483625018),(1538,986404878976213173),(1539,140754200207561),(1541,17047396447),(1542,12080971828),(1543,1148547113099649225),(1545,3434429106416349445111423792840035259767635972),(1546,1121499673456353443),(1547,12618716978384658153584),(1548,1441214007326613529),(1550,11437553315291949621270),(1551,11806425148020826218537),(1552,3137857),(1553,38387896170165717896175641),(1554,117661972889689),(1555,12654975393005866508361),(1556,995415378645057725),(1557,4683302148164768178864988335905138314336845828),(1560,128656283091025),(1561,1441214007192395801),(1562,1711437685778645077),(1565,335879),(1566,1153061708111470767),(1567,1531274456545533977),(1568,103371053738379729923981370),(1569,12987016786332638322713),(1570,12986931216839736893464),(1572,14630576218),(1573,15436824666),(1574,12617969311017995788307),(1575,1153060608599883932),(1576,14227767337),(1577,14228455508),(1579,4612172457768370216980),(1580,756652569845366807),(1581,1153061708111732943),(1583,4685914397519326462002),(1585,128657222557782),(1587,36573400640615595303673875),(1588,136355146301539),(1589,17047027838),(1590,227807566732758231721431154708),(1594,103372455294561980798132279),(1596,1144042960293060660),(1597,1035926878865449012),(1598,128654940856372),(1599,12618144951954359705625),(1600,12617996333166656446483),(1601,1121499123834806441),(1602,9150639029325103300719),(1603,12617996333166656397331),(1605,1715923141249400857),(1607,116560582058148),(1609,126457259892838),(1610,3468384250457319989273),(1612,11806488197316097802265),(1614,210564866080827),(1615,206716306653209),(1616,109963645952058),(1619,2629947),(1620,1724948480231120921),(1622,1144052860528795817),(1623,1071983718196240559),(1624,130857387352239),(1626,15385134048311459266586),(1627,15436677233),(1629,119855291031576),(1630,767561210961707746907247755289),(1631,1441185969578876953),(1632,1441221703706779673),(1633,21104029944754542999250156606690738180),(1634,12617996333166656823363),(1635,2892097),(1636,139650057699387),(1637,767592345487607844760214749240),(1638,1441185968840581145),(1639,98967321714740),(1640,15436513332),(1641,549710061984640715279513632914),(1642,1589839396126687324),(1643,115758115630366150942695449),(1644,15436677232),(1645,1121515067156111509),(1646,188022394642439),(1647,11806425148020893351983),(1648,109963377516598),(1650,15436677192),(1651,138549740281896),(1653,6288116494234482923782149209735209),(1654,11437233557518980341782),(1655,1053968768722395188),(1656,15436415078),(1657,1148544913002586302),(1658,1884328),(1659,1121500773102297254),(1660,229256362106915),(1661,1148521271623344298),(1663,1071983718397567122),(1664,8744810636617775857818),(1665,4612194981814089474089),(1666,139653412798577),(1667,13423263798),(1669,119988322814695694584037380),(1672,1531273906789720089),(1673,170982246203442),(1674,109963243216948),(1675,1720475121737195579),(1676,7822248249101363986578),(1677,127007217705118),(1680,4612095880082298961945),(1681,1751954682080706564),(1682,1585318751787196445),(1683,1396149973036736550),(1684,1711437685778513973),(1685,11437553313642615029798),(1687,76473265944734366996922555),(1688,1387139475112869933),(1689,12987016785233059700809),(1690,1720444884832100431),(1692,140203705229375),(1693,36876702051712625482858546),(1694,423386199433322525),(1697,936859236700815528),(1699,98967321255991),(1700,1693419986183954488),(1702,11363640236558076231700),(1704,1878068122138066981),(1705,136901614280841),(1706,112162871140533),(1708,1062978718233223331),(1710,116561320050837),(1711,12987561780162606121048),(1712,1139515171880214698),(1713,140754199961769),(1714,14094348417884660645950),(1715,302086991478226068282542538777),(1716,1878069771674411100),(1717,1711436585461702741),(1718,1724930340504141849),(1719,1715905546915610656),(1720,9371756706655000764471),(1721,126457260441652),(1724,139654890201304),(1725,12986931216839937875993),(1726,954864288220348567),(1729,1638503),(1730,1720444884228071483),(1732,208915598770235),(1733,93090424327065744601022489),(1734,1441220604195168281),(1736,102262970884154),(1737,98964436000820),(1738,100066832883765),(1739,116560447045689),(1740,15436562490),(1741,4612235516962132426802),(1742,4612235519711246983218),(1743,1062978718233108643),(1744,9408979025202566103221),(1745,126455918166068),(1746,109963243298868),(1747,38387896273768302816772146),(1748,572025879535648827),(1750,4686036004055584309303),(1751,12080586804),(1752,208915598811195),(1753,229256563925051),(1754,136903762043048),(1755,16644472884),(1756,98964167139380),(1757,14094348402495188885598),(1758,14020097521898660520021),(1759,1585318752055656479),(1760,15503843531),(1761,1148544913472209071),(1762,117660831694999),(1763,119860459299015),(1764,1540287703718486089),(1766,1148539963388158127),(1767,119858042642522),(1769,102265856598074),(1771,4686036004053235204121),(1772,118209715093655),(1773,139645493436471),(1774,77380661222659848177696918),(1775,1067474619869798548),(1778,1071983719874158758),(1779,1148544912465576102),(1781,1139532216055341243),(1782,138554371563692),(1783,837761897251545146),(1784,145655974592827369775372087065332959723524),(1785,139101912670395),(1788,1139510223138218132),(1790,4685914395318424100889),(1791,1148544913472151727),(1792,1053946229137195179),(1794,119859250684011),(1795,12214804537),(1796,1121513418693992617),(1798,1071985917487956135),(1799,229256563884123),(1800,92370051023005),(1801,136904701305001),(1803,1148547112495603902),(1804,1040435979809628329),(1805,1148544913002389663),(1806,131406606360739),(1807,129208119845033),(1808,11806479191216153337888),(1809,860287595661549730),(1810,1148547113099706558),(1811,1540297599121809478),(1812,102815747006615),(1813,75263048758445790094237862),(1814,15503941794),(1815,572019282264277054),(1816,116559507759188),(1817,16913465468),(1818,1144050659156230239),(1819,1441268440266080316),(1820,139652338942047),(1821,14228717657),(1822,1144052858179518559),(1823,693273021504043199034315448328),(1824,126458065649748),(1825,1053968770869780564),(1826,954865387664441406),(1827,11806952137355070062654),(1828,841854843980238908360313471061),(1829,1148531167496429731),(1831,129758144225455),(1832,102266662355071),(1833,17046683769),(1834,16913350765),(1835,1148531167496462499),(1836,1153058406019793064),(1838,1711496509650845756),(1839,963880279943815263),(1841,17047683198),(1842,139653681725563),(1843,17047289982),(1847,12483239994),(1848,15704342561),(1849,11585104751532957933594),(1850,6369290690027802051187708329951258),(1851,1035930177400332346),(1852,1148544913472184495),(1854,572025877857476633),(1855,918837140468826260),(1856,1153061707239121071),(1858,9371756706652920447061),(1859,9371900851529957752924),(1860,139650460450984),(1862,1400681610680279065),(1863,113262516879511),(1864,6715425560590581145654),(1865,128658296529007),(1867,1053944575909773375),(1868,9372081013111265853564),(1870,14130777950603501305881),(1871,115461049813296165617090666),(1872,1004420377399976102),(1874,15436529718),(1877,1711436585461309493),(1880,139654017630367),(1882,115157047326842945460961316),(1884,16644489270),(1885,106663500767381),(1886,954863182198333499),(1887,100063074836539),(1888,1135024768069378134),(1890,846820507485345285507501449270),(1891,11806871062661676302396),(1892,103371791617105891190046775),(1893,103371644043151102490378295),(1894,846777347407716521),(1896,103366643802266),(1897,1035930177400258623),(1899,106663500800151),(1900,837768498012741744),(1901,900822188578897983),(1902,102266662002749),(1903,14020363264514386247772),(1907,11474712583442113970270),(1908,1035927976698961979),(1909,16913375389),(1910,1035945575462076487),(1912,562997786136993817),(1913,12544200349672429494301),(1914,963874786211455131),(1915,1135024766325276784),(1916,1058450378587398298),(1917,1711436585461702709),(1919,115461787755114509013827678),(1920,139650191458367),(1921,1121513418693976233),(1923,1144042963716391110),(1925,115461049669148541612539998),(1926,1144050657008746559),(1927,954862088324022309),(1928,138554169589859),(1929,128656283598954),(1930,92362802372632),(1931,16913072252),(1933,138551888248956),(1934,1144045712696926382),(1935,138549740404849),(1936,6288071919930440816244659912687672),(1937,954873079749312593),(1942,8633923006041897058458),(1943,963874786144207003),(1944,927846539149631651),(1946,1544803399852851253),(1947,1884184),(1949,17115575191167699038926685329665687556),(1950,76170222679954783218925681),(1951,175926021652497),(1952,1139540462862434485),(1954,9150512907099087233144),(1955,9187406393047214530718),(1956,193520221224977),(1957,1441185969646010397),(1958,116559172567189),(1962,1058448727910678691),(1963,206720400826456),(1964,1878070870179012661),(1965,9445872506752915439803),(1969,479136349876886212587577843496484547379204),(1972,116561655005265),(1975,954865387664564336),(1976,1711470121371779164),(1978,131407344877727),(1979,98963563192379),(1981,12544740833311136120886),(1982,767593554413067105440985702450),(1983,1076488967493869762),(1986,188574432247858),(1987,117661167321174),(1988,1724948482110431254),(1989,64685353606638411709284444),(1990,1121516717967073461),(1991,1144030867007455301),(1992,1724948484660756565),(1994,13423296570),(1995,1950092727471743001),(1997,11275280496),(1998,11437945212580626333755),(1999,36875853474464186835173426),(2000,139649252049009),(2002,279802257419356881676166144025),(2003,139649252048969),(2004,139651399876734),(2005,15975835223320034967612),(2006,1153060607593242805),(2007,103371644043195083492409432),(2008,7896161328935352320062),(2009,36876037941904923930730546),(2010,56221692002963822270447666),(2012,15503843494),(2013,9408668240539964170376),(2014,14228349077),(2015,1148554260193722558),(2016,12654858281820885524505),(2017,109963645501481),(2018,9445854479708478570680),(2019,109963646402618),(2020,139654890201272),(2023,15436791894),(2024,13422698520),(2025,1638424),(2026,11806817027163534458939),(2027,2576175530365434110226118603751428),(2029,1148518522038804630),(2031,100059786469400),(2033,38387896170165717829066777),(2034,12080062519),(2035,1121523313560445097),(2036,15435964440),(2038,1139539913106489517),(2039,302086991736597595947486601241),(2040,175925887434769),(2041,631420149132809441467375648930),(2043,9408879922918737764521),(2044,13422764144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc1268afd0b61 0x35f40aa819706c6 0x3ce5508e19036a 0x5f6590812f0f92) (w 0x261c0e5c2ad0549 0x12440be8e870a16 0x261c2858e84854b 0xa9624882a500a6)) (q (w 0x12444cf817d1a09 0x3cc174417d85a2 0x12fc0be8bdf00a6 0x2c844bd812f0922) (w 0x3c0c4b6417d85a2 0x16147f7417d82fa 0x5f45ef82a48933 0x12440be81cb1642))) (q (q (w 0x3d8a0e5c491074e 0x1ecc67682510416 0x1444544875d0dd2 0x2c343cf87a50b7a) (w 0x21544c38bdf0a72 0x132c1558263112a 0x11fc0b3897b019e 0x24dc4cf847d11de)) (q (w 0x24840e5896d1c12 0x309c429417d82fa 0x82e28589868397 0x4bc3e482e917bd) (w 0x2041b142a592f6 0x3e3415242e980fe 0xe9e1a786e0854b 0x1294254853d10cd)))) (q (q (q (w 0x1a3e1888d8a8adb 0x1a5e24484870075 0x3ef2370cbf50e4d 0x11642fb470188fa) (w 0x190c62d86670976 0x544560800f0ac6 0x116617782f506ca 0xb3422c81f90d2d)) (q (w 0x21438082f488b3 0x116622c82890516 0x17c42fb842b0815 0x1c5e24384850e03) (w 0x2040fb82ef049a 0x18fc5e0445988b2 0x17c422e85f48eb7 0x9ac6898bdc8eeb))) (q (q (w 0x154428a8dac8f93 0x248448589131222 0x1fc23247d7922a 0x33c2628a0288cb) (w 0x2156474893112ea 0x1932433c2cf1f91 0x5457c8cff08c2 0x986265826088c3)) (q (w 0xd2244acb311a65 0x14f464a43498032 0x26c658a8538919f 0x3dd44dbc4630971) (w 0x277e36286c10d7e 0x14ca275c4eb16d1 0x30a434e45338036 0x35b45584a6d8d36))))) (q (q (q (q (w 0x12ec03f8dd89583 0x1a5a4e6c9cd07d2 0x3e244534afd97b2 0x151c00d892096b3) (w 0x3a5adc91317de 0x2d7662d8c3d16be 0x1a723d4c7a91561 0x15ea228c69f08a2)) (q (w 0x33320afc57d02be 0x2d7e19b83351842 0x237a5b5c5511561 0x1543d84385870a) (w 0x12ec06f82d29703 0xefc36386b50cde 0x3fba5cac4df146a 0x24ec4af89271c86))) (q (q (w 0x2f06168828a9743 0x38144a1868312fd 0xe606d8038978b 0x1af206dc79511c9) (w 0x2c225e5c6bf02b2 0x34444704bd38a16 0x2216285888497b7 0x244c494855d0e4d)) (q (w 0x157620a893d11c2 0x23e44b188c11221 0x23044b84be59276 0x230649e891311f6) (w 0x1f225f7c54112c1 0x2dbc5364bf38662 0x34444874bf58d3a 0x12441cc838512a2)))) (q (q (q (w 0x200446b4bf78926 0x136446d4bfd91aa 0x2bbc22f8afa9803 0x2a4c0ac84b908ee) (w 0x37c2577c01d0c7a 0x142c4fd4c0987ea 0x236c688890c9823 0x209a60dc93f1276)) (q (w 0x344448b48278d8a 0x5f2610c8e512fa 0x2da2613ca350d8a 0x308428587358e6a) (w 0x25f44c5896312a6 0x1c8c4a64c2991ca 0x82e105896c8e47 0x22ce34b88b31369))) (q (q (w 0x30b619487d917e9 0x2a7c72588b31cb1 0x12bc2d548b38d2e 0x4d45968bfc953f) (w 0x2efc7f28e3b1836 0x1e5c3a68b411ef6 0x217c76f87f70ff6 0x38425d41358d02)) (q (w 0x4d472b8357078a 0x1ae424486971e36 0x121423e86c50a6a 0x38645986b7153e) (w 0x4d672583c515f5 0x1adc09a8b5501c1 0x2852070c6971166 0xbda244cf171d6a)))))) (q (q (q (q (q (w 0x1f6c03384890202 0x18540ea84390306 0x270c154825f081e 0x16b43378dc31c4a) (w 0x6441d284af096a 0x1a5c4da81af1c26 0x33cc23c8047090e 0x121436285310a6a)) (q (w 0x2a6c070814708fa 0x190c322800e81c3 0x60410c8168828f 0x2da44ad4169849e) (w 0x26120c8c99d11da 0x2dc1c242198cfe 0x93e71d84950926 0x242a23cc85f1dbd))) (q (q (w 0x30a2243cfe51122 0x11f407084851b06 0x260433f899281c3 0x12d63ec83288913) (w 0x12ee65f8c1f11a9 0x23c2340cb5d1859 0x235a35bc2bb0586 0x30fa35bc6b71e2a)) (q (w 0x176477805d03da 0x7b628585410785 0x173c47c43c38e0e 0x38ec7d483c30e0f) (w 0x445b643c38e46 0x25b44c388ef0416 0x15bc0d68b008023 0x276c40d8581018a)))) (q (q (q (w 0x287439286e90f62 0x59c05b84970f36 0x22e447184710576 0xe644c0883d10fa) (w 0xcbc0fe420b83da 0x384c1678c2900e2 0x1ebc50b84ab124e 0x25845f781670b02)) (q (w 0xf0c10588df1ed2 0x1a5c71d87230022 0x46070847d090a 0x244449084d303d9) (w 0x121400888d7122a 0xf3a008c0e108fa 0x12bc33740e18b72 0x7220fec697136a))) (q (q (w 0x7120e4c2630572 0x1704478420b8492 0x266433f89868787 0x29c08744af8abe) (w 0x91c67d82f70646 0x118c7ba864b1bba 0x29e1a980ef0d7e 0x118e244867f0c2d)) (q (w 0x19fc4c485b50911 0x157c231897e8abf 0x2c4410c899688c7 0x157e36285748433) (w 0x15be2c08b431599 0x29a401a8357001d 0x67c43b40358d82 0x19a42d886f1097a))))) (q (q (q (q (w 0x24544b7892b0556 0xd4c29d8827025e 0xd5c007845f0d76 0x1b14231803506aa) (w 0x15d65e284af0432 0x25cc47389b11ef9 0x19fc48c892f0556 0x197419783530aea)) (q (w 0x8642318827025e 0x25922bacbc5095e 0x3c4c0ae866909c2 0x1b1432e8901031a) (w 0x246425788e70576 0x2f1410c812f0cfe 0x25942708c308b73 0x1864334855f0ade))) (q (q (w 0x132c2dc81c70cd6 0x24644b988e71ce2 0x14ec413812f0cfe 0x8643628463006a) (w 0x2ae22dccbc5095e 0x59c4b0856f08e2 0x24ac47184bd0abe 0x25bc6e78fe70cd2)) (q (w 0x14ec2ba85b9122a 0x118c2448827006a 0x12bc10c812f0d8a 0x1a6210cc663178a) (w 0x6c732846388fe 0x1f468d42198432 0x122622e864d1efe 0xe36244838d0819)))) (q (q (q (w 0x11fc00d82ad1d11 0x6c215838c881b 0x8aa215c47f00a6 0x1ba460b8b0310de) (w 0x200c40585bd0f86 0xa9430e8561100a 0x3c27f81b902d2 0x8647c6835f19a6)) (q (w 0x140403182f907de 0x2dbc2428bf90a0a 0xec21586a1055a 0x14c1c683fd0802) (w 0x26ca0b4c01b08fe 0xec0b483fd85a2 0x18c2008b6f0186 0xab421586a1071a))) (q (q (w 0x5a623f80530036 0x138c1ed83bd1e0d 0x239c455892e871b 0x1f2449e43bd92e6) (w 0x161c390892907b7 0xef410c8f070752 0x1fc22a810c877b 0x38040c0819f077a)) (q (w 0x19bc15482811636 0x105462982a5071a 0x11421c8bf91f1a 0x14c00d82ad090a) (w 0x318c1ed438d88fe 0x2b7c39043bd9252 0x11410c82a5097a 0x6c23f82ad082a))))))) (q (q (q (q (q (q (w 0x6040cf83bd097a 0xaa41408b1b1c02 0x2944334866b082a 0x8641c684310d2a) (w 0x14c00d82ad090a 0x221c086428188fe 0xef21c6c01b00fa 0x1c84337819f0552)) (q (w 0x19341d483d70b5a 0x4321dec2191e0e 0xe341de807f13d6 0x2fe47c68415054a) (w 0x121400c8281074a 0x11fc029801b055a 0x30c0b48df900ce 0xfb41a4410d88fe))) (q (q (w 0x10d4218866702f6 0x1a7c350828b051e 0x12146fc8067021a 0x11fc061804500a6) (w 0xd847a0410d956e 0xff455b428180c6 0x11fc14080c3021a 0x15cc0d78bc68187)) (q (w 0xab4242838d1c5a 0x3a2423f80530036 0x11fc15680c302d2 0x2d54744410d8036) (w 0x122c443803b1e3a 0x1a840928507090a 0xab4061810d06c2 0x11fc02981690036)))) (q (q (q (w 0x23a46fe89308187 0x1c8a086c94512ea 0x47474f41698b8e 0x248c455893c8503) (w 0x30a152c93b11b6 0x9ac7ca40c3891a 0x171c4ba438d9a0e 0x1ec0ca803a874b)) (q (w 0x253a03dc48b091a 0x3dbc4cf4195874a 0x31f465f88e6874b 0x202c3b086e90b0e) (w 0xcdc24282811006 0x11fc15683a50432 0x229c49e42818036 0x171c4218485100a))) (q (q (w 0x236c416890d09a6 0xa044a188a91276 0x6c23f82ad074a 0x3e92140c40d038e) (w 0x25744908f8f097a 0xf544b688ef02fa 0xef600d82ad074a 0xef41408e1316c1)) (q (w 0x14c00d82ad081a 0xa06061850908fe 0x275c140832500f5 0x2aba03dc47f0186) (w 0x25cc49e8ec10c42 0x30e71e85471252 0x23b449a8fef12f1 0x290c6208e5d1e22))))) (q (q (q (q (w 0x2a8c40288030b7a 0xa040618e388503 0x26943f284088187 0x30c4cc894b126e) (w 0x6c65640c39caa 0xc04015428180f6 0x30c5b0871d1d32 0x28d40b4402b97f2)) (q (w 0x6c15686c7074a 0xaa061c28100f6 0x1ec10c80c310ce 0xae140801b055a) (w 0x24a2061c01b0d8d 0x11fc01541698f72 0xa062708e668057 0xac2156c2631d49))) (q (q (w 0x2d3c2e842b19b8e 0x267c71c8975019e 0x1a643d38980877b 0xef423e8967074a) (w 0x9d416788e91262 0x2c840f643bd933e 0x267c1d286991302 0x259c47484d304ea)) (q (w 0x2be434b41ed877a 0x5642b843bd877e 0x218c0dd8d1887ab 0xf5e1668e1319ee) (w 0x28d451686c51729 0x13e027827687b7 0x2bb425c845b13e5 0x2a4c5778bcb06aa)))) (q (q (q (w 0x1b82200c63d003a 0x14bc62744098cf6 0x1dd4205440d8d3e 0x2dcc3098d9f03e2) (w 0x1cca0f8c4810a5a 0x38e208cc1190242 0x486251853d0f8a 0x10ae007863f1491)) (q (w 0x10c6261880f1a91 0x1156574887f1291 0x10aa244cc011271 0x21544c0448b9c3e) (w 0x150447e448d92ce 0x130e12d8b5e895f 0x24a2246c48d133d 0xea2b8c551067a))) (q (q (w 0x237a241c4830902 0x25ac4b0893b1a42 0x237458689248aeb 0x340c47d45b9929e) (w 0x24a44bc8971127a 0x3afc69089808c97 0x19364ce894511d2 0x28aa35dc3311a41)) (q (w 0x1d642de8ccb158a 0x33c46e471d90de 0x3ebc76284a7158a 0x1ee626588ba8e47) (w 0x237449287c58a1e 0x2a407247d992a2 0x206e0b388ec901f 0x2614495807914e9)))))) (q (q (q (q (q (w 0x5340994079922a 0x376c6618966829b 0x267c48d88e91262 0x212444488c5133a) (w 0x210e44189a4905b 0x311242acc2112c5 0x39da431c8dd1976 0x206a43fc6a91562)) (q (w 0x11c469985810a1e 0x218c47748838a7a 0x261429e897890c7 0x22462858dbe910f) (w 0x5c615980b702e1 0x23a446a8c1f11b5 0x38e00a80e29167 0x39200ac015021d))) (q (q (w 0x5c08740e5802e 0x2a6054803a802f 0xea051c0a30075 0x2ac01d40a5814a) (w 0x41e083803a8157 0xea081c1030075 0x13f455f403b817e 0x43e31e85ee817f)) (q (w 0x7c227ec47f1809 0x29cc4d340bf817e 0x179626585e483e3 0x1a3a317c6770c5d) (w 0x9ac65e468f8576 0x22ee0a98aca9173 0x88a324c2930c91 0x1e1c13042238572)))) (q (q (q (w 0xae6265856e84c3 0x1c8a2b7c4bf0e41 0x28e400347218946 0x1c8e3518efe800f) (w 0x250231bc6a30c6d 0x12441f2410b8216 0x3ce70480f287cb 0x27b2053c01b014d)) (q (w 0x1a8c2ae49878baa 0x26660188ae68abb 0x124a305c60b0929 0xbfa1e6c3cd07a2) (w 0x1b5436887030686 0x188c2c842ff84d6 0xd0e2f185e70c4a 0x39920d4c7370351))) (q (q (w 0x15346bd43d18036 0x18ac19f86aa8b23 0x179e1a08b768bc7 0x1141df8a3d1399) (w 0x252a311c4df1436 0x6d415341df83be 0x115400d885e8c4b 0xf445e247379292)) (q (w 0x236c5a6893c87a3 0x234a42fc4bd09be 0x269e29e85151136 0x1ca426585471721) (w 0x26ce49e89b1969e 0x140c19349c391b6 0x2c2c4294503881a 0x2cc45b449d78a7a))))) (q (q (q (q (w 0x275e28789d693db 0xcbc2528a711831 0x2afc57c8b7d0752 0x3e344868635018a) (w 0x236c1528e1311ea 0x151c4dc89450922 0x252c6cc8485127a 0x142c31ac93f0036)) (q (w 0x229c70f89429373 0x1ebc1678a1703ae 0x151c4d885811246 0x59c6f7847d127a) (w 0x366446d80470912 0x26e449d84710796 0x297c1668e508913 0x11f449e89b11246))) (q (q (w 0x248a4a1c8db038e 0x23d4704847d1366 0x122449c88db1286 0x23d2244c9b91276) (w 0xae449185d31ac6 0x24e446d847102ce 0x11f449e853d180e 0x24fc28789490d8a)) (q (w 0x250e4dc893b0036 0x26ce4a5847d1385 0x25144a184891295 0x5560aa80e28913) (w 0xb340dd829f140e 0x13744dcc4831287 0x3f0a4e1cd99147a 0x1ee449f4a7194be)))) (q (q (q (w 0x24f44d984890036 0x29c447a8a1b09ba 0x270e46d89c31246 0x77e4d887b903bd) (w 0x270e4e182d11805 0x1b144d98e131245 0xb3c6018d990cd6 0x11f449e81df1246)) (q (w 0x26ce60188db0912 0x24fc3dc847d1279 0x382449184150036 0x1ff43748bc91f2a) (w 0x243446d84890402 0x26cc4a48edd1806 0x121449f42019386 0x2da43d78a170956))) (q (q (w 0x252c15284df1272 0x1224337866b0d8a 0x236c14989450402 0xb44594890c854b) (w 0x24ec20a8c1911ea 0x1ecc3cb82930402 0x24e45b487bb0dd2 0x23d64a288db0912)) (q (w 0x1b1460d8aff1f8d 0x1ecc3cb88f50036 0x2514244893916d2 0x23d610088db054a) (w 0x273402281d11409 0x366447a84df077e 0x24f2152c2a50526 0x122415281df83be)))))))) (q (q (q (q (q (q (q (w 0x12240ef42a591b6 0x188c65041df91b6 0x36646c88171121a 0x2514100893b0912) (w 0xa944a481df11b6 0x77e1228aee82e3 0x250c3cb8e131c91 0x24343d982cd0c46)) (q (w 0x134c0b387950afa 0x248c100893b0912 0x2f7c6cc8f9502e2 0x19bc33584df0d8a) (w 0x9162738f9511b6 0x248c4a282cf1ba5 0x18d4122817182e2 0x24f2122c2011276))) (q (q (w 0x35e426984df13ba 0x1fdc7ca88db1276 0x364434387fb1682 0x9144a484890e6e) (w 0x80600d894b0402 0x24fc0b8885f0cdd 0x1a1c3fd8b410402 0x9144a487371b22)) (q (w 0x389a0b8cf950912 0x1ab2100c5ab0752 0x5a122c5570682 0x52152ced7029e) (w 0x5120a7c2a5029e 0x26d434b41458ab6 0x12261368520854b 0x20c2290c0b70c15)))) (q (q (q (w 0x3cd42524557962e 0x132427c455b8a1e 0x98c525838689f3 0x1bcc16e8a768c6b) (w 0x1d842798139013e 0x129c08c87331e92 0x81a08cc7450992 0x83408c41398ac6)) (q (w 0x290c18c8b410d16 0x143c3f187e10fd2 0x35bc34541198a7a 0xb761a08316840f) (w 0xc5e2a980cd094d 0x143c59185db1b35 0x3c7148b7c8993 0x35640fc842d1e62))) (q (q (w 0x333a11ec23d0906 0x154e76c8171030e 0x29322b1c1a317e5 0xaec3cc47378a2a) (w 0x2374487826505f6 0x2947088d5c8f33 0x1f2242fc813191e 0x93474747c98b0a)) (q (w 0x23d6091814e849b 0x26044748d111235 0x24e623882b8921b 0x4e249fc69902e1) (w 0xd5635e86bf06aa 0x1cca35ec5c511d1 0x136c29e82c901ce 0x252623e89748e67))))) (q (q (q (q (w 0x259c3ac89311172 0x61c7eb811b059e 0x23a4154899f066e 0x5c446288491112) (w 0x143c16782be8237 0x1a1415489810c9a 0x46e08d801b04ea 0x61e0c680d91205)) (q (w 0x91437f813d0aa9 0x137424287ce831b 0x22244248468848b 0x3e9c2c885411886) (w 0x218c3458687041a 0x1e5c50b87b10fee 0x1e042498793143a 0x255a106c7070d0a))) (q (q (w 0x290c46942bf952e 0x22dc2aac7b108d3 0xafc1068f8f08e2 0x12f426e84df048a) (w 0x1c1c1cc89668e0f 0x137c12282bf041a 0x1f52106c4bd09ba 0x265a106c20d09be)) (q (w 0xafe4c7899d0c3e 0x2552383c9a711c9 0x264245bc9530c3e 0x3e5c3d2487b90f6) (w 0x2c544f0485390a6 0x245446b890b0a72 0x263e7e085389173 0x25d448d89919262)))) (q (q (q (w 0x255a4d9c8e91302 0x187c6af48b7916e 0x142c06549c38746 0x26044c889748197) (w 0x18844bf499191d2 0x306448049dd9302 0x4bc7858e971c26 0x1eec63c8a170dd2)) (q (w 0x134c2be87950f5e 0x2c4c73885410a16 0x188474986a30432 0x278603d89dd0756) (w 0x24bc4d8847d12e5 0x2aac310803694e3 0x18744f08b1314e2 0x27863108e930d46))) (q (q (w 0x19ac4b989b10c31 0x31e473e83ab146e 0x18844cb81c715fe 0xdc35189e10d8e) (w 0xde3518b130c42 0x179e2f38a0b18fd 0x186635186851af1 0x1b1c231811b0cd5)) (q (w 0x9d430c84dd1442 0x46e34280370d46 0x1b1c3c38a511261 0xdc47484dd12ea) (w 0x1a8c08d8c790d0a 0x46e34286a31af2 0x39541d583a917ad 0xdc08d89750d0a)))))) (q (q (q (q (q (w 0x118e749861d0b56 0x28f42318e131b69 0x188c54d44639d26 0xfc1c646199d26) (w 0xb4433782451f3e 0x1f7c26a83990c32 0x23a474982190c46 0x118c13a811b0756)) (q (w 0xfe01b89930b0e 0x4364c985870219 0x277441b8ba31b79 0x1a1472a810d0d32) (w 0x33c08d83ab098a 0x118c498803f12ea 0x61a01fc03711d2 0x1d3424a868f097a))) (q (q (w 0x145441987f70f2e 0xc444a2869913ba 0x2124444882d1fae 0x31e405b8685118a) (w 0xdc47486a3007e 0x23a201fc11b0756 0x1ec4ee83ab0f4e 0x31e401b803f133a)) (q (w 0x1504560410d8d46 0x28f40b884bd0a16 0x23a41d5810d025e 0xfc4ce807b13ba) (w 0x6140bc410d806e 0x67c2c981e104e2 0x281c36886f31206 0x331437f89bb1542)))) (q (q (q (w 0x16f42f380c50192 0x202c288850d1406 0x2b044ba87df100a 0x13742708337066a) (w 0x4bc51e8171097a 0x231442488890432 0x264c318863311d2 0x2774749810d0a82)) (q (w 0xdc01f899d00f6 0x5e665483348237 0x25d43ef83d30fe5 0x12f426e84e10b02) (w 0x4342a088e902ce 0xfc4ce807b13ba 0x2d0440285bd006e 0xfac54d41859012))) (q (q (w 0x1ec4ee87f30752 0xdc022803f133a 0x59c2c084671292 0x1ec4ee854111d2) (w 0x16f401f899d021a 0x3644048b41100a 0x25220c3c037030a 0x43447481870996)) (q (w 0xf4c2394187806e 0x25d426587f30b02 0x1dc42de8b4108fa 0x240c12b87ed0ede) (w 0x1bcc197830d1fce 0x61c0c686ad0f16 0x222410c85110a1a 0x18c431988c51092))))) (q (q (q (q (w 0x31e42a081671326 0x2774749810d0236 0x1a8c01f899d00f6 0x2ad20c3c03711d2) (w 0xea45be80f5195e 0x101c3f980c509e6 0x1ec42de874512ea 0x25d4265857d0f66)) (q (w 0x59c30e821908fa 0x31e40bc89450a82 0x2774749810d0236 0x267447486a300f6) (w 0x4360c38037007e 0x132c2d883c512e9 0x2d04337857d053a 0x1ab40078809030a))) (q (q (w 0x434197834f06a2 0x31e40bc8945030e 0x8640b385410236 0x1a8c4748e930c3a) (w 0xfc4ce807b13ba 0x25241d5410d806e 0xdc47484d30996 0x28b401b8a6a8237)) (q (w 0x5c20c2ce930c3a 0x7b463c812f1582 0x11f41d5850b030a 0x277435188e90a82) (w 0xdc01f899d00f6 0x26c44ba403f8236 0x23a40868931007e 0x28dc7224037806e)))) (q (q (q (w 0x271c19786c506aa 0x259c2858f8a807f 0x13844298956821b 0x5c42d8898b021a) (w 0x117c1a9829d059e 0xfc4ba84b91322 0x6c4c088e91236 0xcbc4e4866b1796)) (q (w 0xfe3628669138e 0x16c44c5858d0ac5 0x240c12484b90962 0x5c41ae84771262) (w 0xfc0978a5105a2 0x2f2c334866b0552 0xfe36289c9138e 0x290c3a185d90d19))) (q (q (w 0x3afc1808d8d0eda 0x1db208dc93104d6 0x6c4c0850f00aa 0x267c30e803f133a) (w 0x15610c8993006e 0x134c2be80770f61 0x1ee44ba847d12ce 0x59c00d89810a1e)) (q (w 0x18744c9803f133a 0x24c401b899f0432 0x16346cd407791d2 0x1bcc3e586030c76) (w 0x14fc2a186ff00de 0x2314424888900ee 0xc4c00d89810a1e 0xdcc116836f062a))))))) (q (q (q (q (q (q (w 0x267449882b300aa 0x86430e8993007e 0xdc4cf88e902ce 0x1cb407e84f480ab) (w 0x1e4203bc6f91812 0x15f41f984d90dea 0x59c03b85430b1e 0x1fec5a087f10e62)) (q (w 0x163a03bc50f0d0e 0x8b403b853f07ea 0xdbc1b98313062a 0x143c34387fd0dd2) (w 0x1541378e5502ce 0xacc46288491112 0x267428789310236 0x86430e8993007e))) (q (q (w 0xdc4cf801b1302 0x11f44b3405591d2 0x59c2be84d300ef 0x1b0c29d8b8111d2) (w 0x1ee44ba8055065e 0x260428788e91262 0x264c01f899d0036 0xdc4cf82190c3a)) (q (w 0xd4c2598a4e80ab 0x1e5c065411b872a 0x259c08d8a150fee 0x26042878a4109be) (w 0x264c01f899d0036 0xdc4cf82190c3a 0x46e02a8a3d059a 0x18bc346851b1289)))) (q (q (q (w 0x13bc27985d701ea 0x15f43d88a430e8a 0x12f408d89750a7a 0x23a40b38055147a) (w 0x264c01f899d0a1e 0x6c4c082190c3a 0x288202ac037133e 0x46e30e803f0036)) (q (w 0x1fdc3cb882b00ed 0x15448d811b157a 0x260401f899d0a1e 0x23a44c9899f0036) (w 0xfe01b861d0432 0x1954361853b0afd 0x59c7108375065e 0x2d04374861d0622))) (q (q (w 0x15615d87fb0ffa 0x2cfa03bc919157a 0x864287807700aa 0x28b45df411b807e) (w 0x6146b487b0830b 0x86403b811b19de 0x1de287803f0c3a 0x46e55e8efb1565)) (q (w 0x2acc287861f12f9 0xfc30f8b7a830b 0x6c03b897c830f 0x239401b803f10f6) (w 0x2dfc4f688b680ef 0x1dc1688a411642 0x61410c818711ca 0x187c01b887b0036))))) (q (q (q (q (w 0xfa03bc03f0bfa 0x3d455341878b92 0x1a34279894105f2 0x1ec452187450c5e) (w 0x14f43dc857d125a 0x1dc0b389710996 0x26244be85fd11ca 0x21ec00d81850432)) (q (w 0xfa03bc03f006e 0x1de03b81858b6a 0x258c5a084e11385 0x5c472383030ee2) (w 0x271c19789c90a76 0x1b144728669097a 0x21ec30e8077057e 0x6366778037007e))) (q (q (w 0xd54496898f12e1 0x1b14677818d014e 0x1dc15f89c7065e 0x21ec00d897d0c3a) (w 0x6364728037007e 0x137c3b88b410745 0x11dc47f84b91832 0x63409782cd05a2)) (q (w 0x14ec3358bcb11ca 0x18744e3832f1392 0xafc3628669097a 0xdc01f887b00ee) (w 0x1a1c0c84077830a 0x28743cb87b10fee 0x16b45168a80830b 0x63603b861d0d2e)))) (q (q (q (w 0x27220c8c0371ccd 0x2f7c15c41ed88be 0x17f45cb422d92f6 0x16b40dd84828493) (w 0x379212bc61d00ee 0x564335800f053a 0x27244e386c506b2 0x2d04328827c84e3)) (q (w 0x25444ad8d6b0ff6 0xa764aa894d129e 0x23f448388951ad5 0x14d42e988f911f6) (w 0x25945708996857f 0x309410c829d057e 0x138c06c429d8a6a 0x6c14e803e857f))) (q (q (w 0x63412b82bf0322 0x64403b861d04e2 0x253c1b388e084af 0x5644f584b8853b) (w 0x23820acc9c9138e 0x2cfc3fd8b4116d2 0x25cc4a789790f12 0xc4e2638882861b)) (q (w 0xd762538d390059 0x64400d85c70fb1 0x24e21b3c257007e 0x24d444388ed1036) (w 0x1dc0ac836712b6 0x6c12b818d0c3a 0x129212bc03f0322 0x9bc13685bd0886)))))) (q (q (q (q (q (w 0x2e642648b230fee 0xea4626426f8a7a 0x177412885ab0686 0x16f43e385930bb6) (w 0x1fdc3fc86fd0eb2 0x17f430e811b04c6 0x6c12b830c84a3 0x1dc0c6819102b2)) (q (w 0x23b20c8c61d007e 0x261449a85350f72 0x247c7818f1e84af 0x1d843cf8c74861b) (w 0xc3649a830d04c6 0x95c18684cb11d9 0x221c0c882191e22 0x271a12bc03f031a))) (q (q (w 0x3e82186c9c907aa 0x64401f803702fa 0x63412b81590687 0x269212bc61d00ee) (w 0x26921b3c01b00f6 0x38621a1c0370686 0x30cc483838d86b6 0x125405682b705f2)) (q (w 0x1eec48f87970dd2 0x14d41dc8b090f66 0x23b4265888712d6 0xeac7048f1e8757) (w 0x95c1a182711036 0xfc01b861d06ce 0x95e0c8818d00ee 0x5a446c8c8b167d)))) (q (q (q (w 0x12e473c4271925e 0x238a1a1c08100fa 0x7642fe881d04de 0x16f41ae426f8426) (w 0xb45a0805686bb 0x25fc59f87f70ff6 0x132c06781670f72 0x132c138402d8036)) (q (w 0xd9e13184c880af 0x132c0b385550af9 0x23f429e850f11aa 0xdc0c389090036) (w 0x1fda1dcc257007e 0xd6c7f3435d86ba 0xb6159802c878b 0x9c4137853d11c6))) (q (q (w 0x86452f87cf17f2 0x6342d2803f0c3a 0xf1400d82570796 0x9be03b81910772) (w 0x235c2fe853d06cd 0x2452138c8e711c6 0x1ef441e887d04a2 0x132c0168ab30a1e)) (q (w 0x6c30e821904e2 0x9bc168803f006e 0xb603b82570772 0x24ac46c850f00ad) (w 0xfc00d83c5005a 0x95c0c8818d00ee 0x35c44b6402d8772 0x24dc3638c0715fe))))) (q (q (q (q (w 0x1a141dc802d10ce 0xb60c8803704ae 0x86448980550235 0x15600d896f0a1e) (w 0x2fe43fd8b4104e5 0x59c02a8f0316fe 0x25cc2fe821911c2 0x25ec00d896f0a1e)) (q (w 0xb401b803f0322 0x61c47d403f831a 0xfe0c6802d007e 0x25ec01f815912f1) (w 0x1dc01b861d005a 0x9040eb402d831a 0x3a01fcaab155a 0x1561778351069e))) (q (q (w 0x17c42fa845d0815 0x7e44e98b3480af 0x54400a40778906 0xb344a1885e82b3) (w 0x59c16180f0830f 0xb241298f3a831b 0x16f4374884f062e 0x64626587b30f76)) (q (w 0x12320ebc6c714a1 0x15c433942419e02 0x24c4548897484a3 0x1d2c6de425391d2) (w 0x1e0434c845484af 0x9c62cc880284df 0x1d644c28a91127d 0x33c26288050026)))) (q (q (q (w 0x210c49a89790d56 0x9ce137896b11da 0x5c42b08db31005 0x31ac139826f0d32) (w 0x1aa412886aa84e7 0x56c030816a84a3 0x101428285010c36 0x6e470685f10856)) (q (w 0x2afc2d6880f02fe 0xd7c139861d006e 0x1a6451a81d71dee 0x6e63638c6b00a6) (w 0x274a139c7a31ee1 0x6fc76881f7063a 0x16ac2d683bb0156 0x18743758636862f))) (q (q (w 0x9bc635848f062e 0xc5e3aa8bdf0a6a 0xdc72a8b391675 0x31ac3aa8273062e) (w 0x6e45ef853504de 0x3a944d88f36806f 0xdc12043179f9e 0x75c0dc8c6b062e)) (q (w 0x26ea01bc6c7146a 0x3ec07b89f907e2 0x6402b41b98b12 0x9067ad869a83af) (w 0xc5e1208deb0819 0x15ea1b3c5431121 0x12921dcc46b0a7e 0x23121e9c4ef15e2))))))))) (q (q (q (q (q (q (q (q (w 0xf5652182990c0a 0x23a21f8c2bb1131 0xfce13c82bb1382 0x2f415d8d5113fd) (w 0x1bdc38780990922 0x19dc54483f30042 0x99410183d5060e 0x1d0c19b836b022a)) (q (w 0x290c4df8d290842 0x259c55d88e8822b 0xc1c08a89c10407 0x290c1328a890cee) (w 0xc1e5008980822b 0x4545218eab133d 0x181418341158036 0x4565218299022a))) (q (q (w 0x1f9402e8cad1241 0x31ac4b68e6702fa 0x8b2140c28100bb 0x5f44ae847108fe) (w 0x11f449b86c702ce 0x17406c866911de 0x1766358281133e 0x9c2be417d9cc6)) (q (w 0x26043f98974804f 0xa062e488c4845b 0x12fc28f8cd51e91 0xc1e1888ff08533) (w 0x14821b5c5b5164d 0x224458850b09a6 0x171446243d5810e 0x14f42a387bc87e7)))) (q (q (q (w 0x2d040288f48880f 0x27442fe86590fa6 0x234025861d0c7a 0x1ac034804d0092) (w 0xfcc464808b00da 0x1ee455588a480a3 0x22745208899116a 0xfcc46487bd0502)) (q (w 0x10862e388c4881b 0x2c8445a86050531 0x10344588421115a 0x2344287867500a2) (w 0x23143de83f31192 0x228427d830680a3 0xa0444e82a905a2 0x143c02883f31192))) (q (q (w 0xae2028c7bd0cea 0x229451b88b5080e 0x228415482cf07aa 0x1b1457f866b1132) (w 0x23443de8051119a 0xfcc4648089011a 0x38fa028c281113a 0x11f450288b11c76)) (q (w 0x1b3c69388b5033e 0xdcc3b7871f0eb2 0x2264452833d04c6 0xaa416882cf1142) (w 0x232404580870112 0x144140889d07e6 0x2c842e388ac810f 0xfcc46488c50117))))) (q (q (q (q (w 0xcf451d88a48533 0x1ba45178f3f018a 0x16043d987bb0b7a 0x23414c88b5080e) (w 0x19bc25e80510112 0x22741f988c9010e 0xfc45242998502 0x226445a80471362)) (q (w 0xfcc464847d14be 0xfe0288281113a 0xfc45883f10531 0x2ee4552403f810e) (w 0x226044808d080e 0x19f4044808b1169 0x228409788a9066e 0x21c33784bd007e))) (q (q (w 0x1441f988c9118a 0xfc65688a0810f 0x22741f988c9010e 0xdac02886a30502) (w 0x12c0368049009a 0xfe462806900d6 0x2b4a024c6c51ac5 0x1ee44bc404b80ca)) (q (w 0x1364c2893511da 0x238c26588730ad9 0x19d44b786f11256 0x132c5d240518cba) (w 0x16ac0f6830c80d3 0x1a629e806880d7 0x33c26582b310ed 0x1b64bc8887126a)))) (q (q (q (w 0x19d402882b31255 0x19d4476405180da 0x1e7a028c05111c6 0x12f4474856d08d2) (w 0x1b647183a91436 0x156c043c48317f1 0x23b429e806d11ae 0x6c02888e111c6)) (q (w 0x67c0d7869700d6 0x2aac2d583a90b5a 0x6bc043406d8c7a 0x234c4ba40878b5a) (w 0x143c3dc87b11486 0xd5c69081708113 0x25d45b4894f0856 0x196c29d8e25065e))) (q (q (w 0x143c3dc80870112 0x16b470f81af0d2e 0x21e03682b30c7a 0xfbc5cc85f9021d) (w 0x1ec4521874509de 0x143c0b384cb0afa 0x14404381691252 0x6bc34b806b0036)) (q (w 0x16ac1d485ad033e 0x21e036863d1556 0xd744c084830891 0x1bc449582b30996) (w 0x6c028808712de 0x67c0d7869700d6 0x2aac2d583a90b5a 0x14d2028c06d0c7a)))))) (q (q (q (q (q (w 0x261449a87b90906 0x6c036805112f2 0x2aac2d681af0d2e 0x1582028c63d00d6) (w 0x1aa2036c2510d32 0x3efa043c3b702d2 0xd5c5d686c10d8a 0x38641658be28113)) (q (w 0x142c4af408b836a 0x61c0508228811b 0x9b46854187859a 0x9b62da888883db) (w 0xa92140c4cb10b9 0x171c4388299877e 0x9b444085c910c2 0x171c44442a59112))) (q (q (w 0x382461d8860860f 0x2172186c30710e2 0x21d438d803113b6 0x4bc079435d861a) (w 0x63443083c5195a 0xd7443282cd10ba 0x21e40178031097e 0x22041838871054a)) (q (w 0xc3443a871b04da 0xacc26580f0831b 0x2174017803102ce 0xa9443c818d10d2) (w 0xa0466e402f8e36 0xbc18c82a510f2 0xbc2e2888c805f 0x13443b9402f9112)))) (q (q (q (w 0x2f444a340318a16 0x23a4467897481e3 0xa8c0aa829e831b 0x356421481d682ab) (w 0x25e40e4892884db 0xbc41c891311f6 0x26c446e41c9807e 0xa964d888d68503)) (q (w 0x27920d2c03f0349 0xfc5234307807e 0xfc379430d805e 0xdae01f86f486bb) (w 0x1b721dbc03f0df5 0xfc03743d5807e 0xfc0d5406f805e 0xbc37f41ab805e))) (q (q (w 0xfc38143f1807e 0xfc4dd43f3805e 0xbc3664407805e 0x108601786d4881b) (w 0x10a601f802f1855 0x1b5a224c02f0da1 0xbc36d4455805e 0x7ae01781ea88bf)) (q (w 0x1f02231c02f13f1 0x2faa234c02f007e 0xc22246c02f007e 0x4f2184c03f005e) (w 0x348a09ec02f007e 0xfc07b44b1805e 0xbc29240f7805e 0xfc37744b3807e))))) (q (q (q (q (w 0xfc01789bc898b 0xbc01f8aa88993 0x31e01780c689ab 0x13d601f802f0ea1) (w 0x304a27dc03f1331 0xfc0d34501805e 0x141601f8814834f 0xb9601f802f05c9)) (q (w 0x2be017803f015d 0x89e017803f044d 0x146e017803f139d 0x506017803f0281) (w 0xf20afc02f02bd 0xbc604403d807e 0xfc17f4521807e 0xfc0c842ff805e))) (q (q (w 0xbc01f81b88323 0xbe01781ec807f 0x262a0dcc40d06b9 0xc3c7a541ed8b0a) (w 0xa06140894e8a4b 0x244a2aaca2b12e1 0x156e4b7895f17b6 0x129c25f833d0379)) (q (w 0x20143cb80068ac3 0x14f400d8982800f 0x26522b1c9771c6a 0x224c343457194de) (w 0x16362708a9a8aff 0x17b22b8c02d0ae1 0x6bc1a4435986b2 0x25f43e2892c8693)))) (q (q (q (w 0x1f14498459991ca 0x16c647489751302 0x16c42e987d9129d 0xd261a484828baf) (w 0x120c23e81bb11e5 0x176e01e84068bb3 0x5c419b8cc11165 0x17b63da85808bbb)) (q (w 0x180e48d8ebf1321 0x12e40078e810d81 0x15e626a85788c33 0xa9648582a51225) (w 0x2a9a090c12112e9 0x14da30dc3531e5e 0x8ec241453780ca 0xd8e75883628477))) (q (q (w 0x187e23e8f031dd9 0xee01d8b531b89 0x249446e8ef1129d 0x18be29e88e28c43) (w 0x78e0f281e30a41 0x5ce0b981770471 0x796040807d0971 0x8e64c0860514e9)) (q (w 0x2dc24a87970fee 0x160c29281ea8973 0x59c49586730672 0x309c5908591059e) (w 0x164615d8981107a 0x208c5dd8369070d 0x28921c3c2bb016e 0x24ac6b186c517be))))))) (q (q (q (q (q (q (w 0x215c2c8896f070e 0x1c943a986e90f62 0x1e4c3cd8a1d1396 0x2dc13a82bb1592) (w 0x134c3ea84b9130a 0x181444d849a870f 0x1745ef89810937 0x286c26f896f0006)) (q (w 0xe1c48a87d112a2 0x151419c83f28973 0x76406386e90a92 0x161c3fb87fd0566) (w 0x8644bf857f1256 0xc41e8051071a 0x59c4c084df12de 0x1f444a88a1b0972))) (q (q (w 0x260430b8387122a 0x25bc4d8892a8007 0x171c4a884df01e6 0x2bfc33786c500ba) (w 0x4bc4c082d11896 0xe1c48a8003130a 0x285c394400391c6 0x2584781838e818f)) (q (w 0x19ba1c3c9810006 0x1ba1c7c6631572 0x7ac3a08b2f088a 0xcec0c481e9016a) (w 0x2cdc4f782631b1a 0xb449580790b0e 0x95412c8e0912fe 0x2f241ba895100a2)))) (q (q (q (w 0xaec0b38b690d8e 0x1814342883d0622 0x1fdc3a688e31302 0x1fec5a087f90f8e) (w 0x25f411c87fd0dd2 0x25841c389151892 0x384c4be406f8006 0x238c4d8892b0b6a)) (q (w 0x11f4362896f00ba 0x25844c0806f130a 0x301c3ea406f8006 0xc4b0806f00f3) (w 0x46c2c38a568007 0x1444c2821912fe 0x98c4d8805d0d8a 0x11f44b789811256))) (q (q (w 0x1be624897d1c26 0x245416887d1071d 0x1be471807900de 0xe03785350005) (w 0x25bc48a855f1255 0x1b141e28c2715fe 0x312c03789610d46 0xc3e8895111c6)) (q (w 0x22ac14c896e8007 0x312c03789611256 0x1743e8895111c6 0xe6258e130006) (w 0xe0018dcf1301 0x184c0dd81f915b5 0x1be097823d0906 0x2a1a03cc629080d))))) (q (q (q (q (w 0xd84228423983e6 0x4440f7423d8d3a 0x14b45b985271be6 0x17400d80028223) (w 0x4821bac5470a7a 0xdd44b943878c0a 0x11161ba8a94871f 0x2f7c01a84b98242)) (q (w 0x138472f452d8a76 0x1a6402e8e390cd2 0x2382296c52d0036 0x17433582a91bae) (w 0x14b40b883870036 0x2a4c5ef454586ea 0x14ec1c784b90a8a 0x1cbc27689868973))) (q (q (w 0x6a2276c3010b0e 0x13b40b441a988be 0x14ec3608a6906b2 0xb42968171070e) (w 0x6c00184b90baa 0x15161ba834a88bf 0x14b40b883871b51 0x17425c85d5005a)) (q (w 0x12e61ba88fa870f 0x28822a3c37512e1 0x3bda2a4c6850b82 0x152452881690fce) (w 0x14b40b883010d0a 0xe1c22f85470036 0x2bfc2da8a208a5b 0x117c2a3852d0972)))) (q (q (q (w 0xe1e34283870036 0x14a22fca571b11 0x1a14061452d88fe 0xf1450940c3870e) (w 0x6e21c3c2cf1bfe 0x298a05cc0b30172 0x30c00184e90b0e 0x1f1c1318b03071e)) (q (w 0x17f4188811b0ff2 0x19d43428a2116b6 0x1441c7802d0006 0x30c5ef838702d2) (w 0x2b544c3411b8a76 0xb43428e550b0e 0x30c5ef8051071e 0x5a0dcc11b05a2))) (q (q (w 0xbbc09180a306ae 0x2f345438f2d0147 0x5c44c3834305f2 0x65c72a84ed0b0e) (w 0xc34281b90326 0x5a4028838f005a 0x14ec0618bdf070e 0x28c14541b98236)) (q (w 0x1edc47040a39e5a 0x152423384388a93 0x171c4a78f030a62 0x28c6aa853d12ea) (w 0x64c0cb85a30726 0x286c25e82d10306 0x1a1430a83ef0236 0xe1c0b484ed02e2)))))) (q (q (q (q (q (w 0x2d043fb87bf0a76 0x1f1c2f081dd0ff6 0x6e42748ac30ff2 0xc33a8587005a) (w 0x2f7c028838f0c02 0x3c0c5f640a38186 0x86c14181db008e 0xd0c0518289051a)) (q (w 0x13b43fb81710f2e 0xe3c01686011586 0x2f7c1c3816900a2 0x13a408d82d10a76) (w 0x111406180030372 0x30c001853d12ea 0x2a9c47a8a4e8147 0x53a061c2b706a6))) (q (q (w 0x28c2a2411b824a 0x79436141b98242 0x24d419c83f083b7 0x10c37482cf0dda) (w 0x150c305879b1642 0x2dc68888870a7e 0x14d44b584d30f2a 0x71c1e5801b0006)) (q (w 0xd4c5ec40438576 0xa260bd81c08507 0x24d41c7c3c50dcd 0x16ac0cf83a900d2) (w 0x247c00d80030b5a 0xe3c78b40699e2e 0x1e7c7888760871f 0xe3c49a853904c6)))) (q (q (q (w 0x25e448f88ed0432 0x1a21c7c01b0006 0x23b44bc838f0c7a 0x11f402183da80d3) (w 0x267478b891f00d2 0x132021c81b11da 0x267400d85350756 0x10c31189791036)) (q (w 0x222c73f404d9e2e 0xe84056832f05f2 0xfb44118c191866 0x1e9423387250dd2) (w 0x24d479e85390572 0x241c0228a3d0552 0x132c78184e114be 0x188c4438979009a))) (q (q (w 0xc476881b0086 0x10e4ce8f170036 0x2fea026c2430581 0x119438040438086) (w 0xae62ab8c1c80d3 0x10c3638d630f05 0x14a160c2e7120e 0x39c1b942e79c26)) (q (w 0x5cc28d849701d2 0x12c4315833f0dfa 0x179c06484d5080e 0x16aa074c35d0f2e) (w 0xe5c0a041738c3a 0x28744028493092a 0x154a0a0c79f0b7a 0xb9e34c82e7006e))))) (q (q (q (q (w 0xb0419fc6c71469 0x80a021cf170086 0x4a40b542039496 0x237c2858fb28253) (w 0x27ea160ce3b11ba 0x24441c7c50b0e6a 0xeae48d88d7121e 0x1b1402e8ae30e79)) (q (w 0xc0c1d5838f15fe 0x10c0b3850b1c76 0xacc24883311a42 0x3ddc05b8c6c871f) (w 0x1743628aff1236 0x142c4ab8399110a 0xcc4690804304d6 0x124471d838f0566))) (q (q (w 0x15045a4888e871f 0x1fc406388e087b7 0x147c55e8e7d1d22 0x1a14248826f00ba) (w 0x1e7458f40c784ea 0xfb62a088d71216 0x17428f8685195a 0x282c40844398006)) (q (w 0x126c4984445911e 0x3e42222c51f088a 0x25d4494888f0c0a 0x2dd41358270892f) (w 0x147c24b844511b2 0x5c424281b917f2 0x9bc02e84390d32 0xcfa138c6850922)))) (q (q (q (w 0x31e13880c70d0a 0x99c01080b30885 0x2c8c3eb8bd71032 0x12fc46986050fee) (w 0x1a640e48a210006 0x147c0dc8273006e 0x174342849104de 0xcfc2d280c70796)) (q (w 0x166c40c40b38d0a 0x134c05b889f02ba 0x98c28f8f371b2a 0x9bc01b8cd11d4a) (w 0x124402980030d0a 0x2ce06380b300ba 0x1e5c4fd8b1f11b9 0x15044048b41100a))) (q (q (w 0x3dc2063c51f00ba 0x1a14248826f0d32 0x574063800282bb 0x31e28f88031486) (w 0x1ab20e4c4ab1249 0x1fdc2be868b06d2 0x27ec50e87970f62 0x147c2a081c9099e)) (q (w 0x174342849104de 0x298420340c7818e 0x1e5c4fd40ff81fe 0x31c001815d0fee) (w 0x5c20e4c51f0166 0x1ba40e486991faa 0x31c001815d0ffa 0x2ce05984910a3e)))))))) (q (q (q (q (q (q (w 0x31e04c811301f9 0x15046888b1d121d 0x576001890d10c6 0x726342833f0021) (w 0x2a320aec15d00b9 0x384c242820d0d8e 0x83605981c90d0a 0x150459080e119c9)) (q (w 0xb3410680530006 0x174248851f0392 0x50451740e18166 0x35941978a4f018a) (w 0x2cc02e826f0a3e 0x124402980030372 0x335c3428fcf097e 0x147c7e784bf1e6e))) (q (q (w 0x293a0e4c0e10372 0x1ab44a1832f0142 0x6e402e826f059a 0x124434281c90166) (w 0x278c15b40a181c2 0x1e5c521868b05f2 0x309405088051006 0x1244137851f006e)) (q (w 0x32b407080b30d0a 0x1a1443340a18d0a 0x264453843c8393 0x196c20f837b0226) (w 0xf9424984ef09e6 0x1e5c50b87311682 0x14643fb87f10ff6 0x154c0018a2105b2)))) (q (q (q (w 0x19a40f884e305ce 0x724342826f0d8e 0x2cc07081b90142 0x286248851f00ba) (w 0x2c7c69280990175 0x1cc45a0849509e6 0x1fdc3f887fb0f2e 0x1e5c3fb8b7e8167)) (q (w 0x19d428f8491049e 0x2ee050801b0006 0x137c05d8a511ae5 0x2ee0508b5d1126) (w 0x137c0238fbb0d2d 0x2a6c05080bb0cce 0x2af46c940bb89be 0x288a070c6751732))) (q (q (w 0x243461083c31056 0x147c07087f70f2e 0x386050801b0006 0x2ec0e4c0d9147a) (w 0x83658f88e88177 0x19ac16782cd01c1 0xd4c77a8aa681c3 0x6c419847905f2)) (q (w 0x93c17c80c2849f 0x19d428f8f711066 0x28405d801b0006 0x3860e480e10cce) (w 0x196c10687a11fd1 0x1fdc3fd8b410afa 0x6e40e484bd01c2 0x350a05dc51f0176))))) (q (q (q (q (w 0x129446e83a9078a 0x124c1c985bd0f42 0x1fdc05d84710f2e 0x15ec233857d0142) (w 0x12445fc81b90cb6 0x83428f87fb1682 0x147c0dc87fb1682 0x1a144698a2081c3)) (q (w 0x284070801b0006 0x285431e85f08393 0x11b457580c3158e 0x1a1c17c85f90392) (w 0x19d428f80e11066 0x2ec050801b0006 0x38609a86968187 0x38209ac63d1c4a))) (q (q (w 0xf5c0e4c3590c8e 0xd645be8696849f 0x1b0a06fc64701be 0x2ec06180df01c2) (w 0x37409c40df8142 0x28406180df01bb 0x123c71140bb8176 0x16b424781be8187)) (q (w 0x273206fc01b03b6 0x11454d84df077e 0x6145fb40e18176 0x124471d851f0d0a) (w 0x6fe16881fc830b 0x1444498299030a 0x6c001867501c2 0x132446340e18142)))) (q (q (q (w 0x124c7bd8b1f11ae 0x1e5c3a68b41092a 0x147c2bf87f70ff6 0x2ec00d80030cea) (w 0x12440708bf90372 0xf520c2c0a100a2 0x1c444f8840d03c2 0x2cc04c82130e16)) (q (w 0x3494106841f06f6 0x125424984f30cb6 0x1f1c3988b410dca 0x1fe43f887fb0f2e) (w 0xb42bf8b230fee 0x147c449818504ea 0x2ec00d80030cea 0x12440708bf90372))) (q (q (w 0x16b2059c0a100a2 0x6c31e80df0186 0x2c7c511820c8187 0x30c2bf87fb1682) (w 0x6c00186750a3e 0x3840dc80bb0142 0x3344059c0b30922 0x227c1828d9a8187)) (q (w 0x6c00186750a3e 0x161415680df8142 0x38605d80b30186 0xaac06f8597009d) (w 0x38449682630622 0x2cc06186750a3e 0x28400d80030176 0x37e35d88d48187)))))) (q (q (q (q (w 0x7ba070c1a30f91 0x616030831b02b2 0x8342be8d6b1ce1 0x28743cb87b10fee) (w 0x12445fc81b90a3e 0x76e0598cf48347 0x15ec32d846715e9 0x16c20f0c49117f2)) (q (w 0xbe459981671fd2 0x125405681db1782 0x147c2488bf90346 0x2ec00d80030cea) (w 0x30c05081b90166 0x56c0728eba8347 0x10f2072c1291f7a 0x196c08f8c8706f6))) (q (q (w 0x125424984ef09e6 0x1e5c2de87311682 0x10443fb87f10ff6 0x147c17c8d550d16) (w 0x12445fc82d90cea 0xbbc07282388253 0x6e40018129175a 0x30c24785d50176)) (q (w 0x3c1ab84910036 0x2840d186450c86 0x1fdc469820c83df 0x147c50e87970f62) (w 0x6e4050801b0006 0x88415885f283fb 0xa3c6a9806503e6 0x1254056828b150e)))) (q (q (w 0x123c5fc812903fa 0xc28f84910baa 0x30c05081b90036 0x832094c1a303de) (w 0x3b41e781a38b6a 0x6c001851f05a2 0x30c05080b30372 0x12440948c250d0a)) (w 0x3b609480b314ca 0x24c447484bf0931 0x4a60b8898b12ea 0xf7c26b1b39))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,188421),(1,16711893082),(3,948291994401234025709048487989),(4,139101912670389),(5,14093884491596361850967),(6,14362566807),(7,13825851550),(8,136903627702452),(9,38387896273764454123626518),(10,981874339568910491),(11,981891931754954907),(13,2089179),(14,1153061708111863998),(15,396347557091360773),(18,881511234947517659560595226660),(19,871611341558240394439928905760),(20,1878068121399910419),(21,136904902926505),(22,16712024175),(23,1787965339641208836),(24,544985588395606036),(25,1121517817478733993),(26,1153061707843354811),(27,76776087826054971146018984),(28,873798943896756375),(29,41376886852917065294689314159499337877),(30,1769956439092584452),(31,16451042332821105475138180444626051076),(32,15906611389),(33,16913473660),(34,1376393),(35,1638537),(36,1148557009911996585),(37,112712425496743),(38,100067035119783),(39,309521885453314471244692078628),(40,1148554809949610153),(41,136904634491092),(42,927844889882189994),(43,8707921668563799654570),(44,1396148323836420118),(45,1441184869865873447),(46,17047691390),(47,4686035995257142181913),(51,13691617436),(52,628945479714191856112353329322),(53,1148557009912447207),(54,945861453542462867421828956270),(55,626472924181683593033033375912),(56,855785096552456355),(57,1071986469458370723),(58,1139540462862295221),(59,8781708642108717629594),(60,14462819373070820950046),(61,139104932937947),(65,12987318527507672244276),(66,11476992165),(67,115460311799385593230508091),(68,9408979017502830321823),(69,127005875413161),(70,963886874731700310),(71,1540297599121809430),(72,1319070),(73,14056981996246466486313),(74,1396185707164639270),(80,139654687858773),(81,1121513966301847647),(82,13020446869),(83,77380661434353223074275511),(84,13020446871),(85,13020446875),(87,255943100278764930461218867810893535906276386671919108),(89,136904700829781),(90,93091900048575593386844185),(92,210472778704296257388619669508),(93,136901479604309),(94,10182981046451145187346),(95,1139539913173803171),(97,136901278277717),(99,1270046982769172501),(101,1531333831985684565),(106,10256632915856673923090),(107,10256777031044749778962),(108,136903694672041),(109,8485961692751606751285),(110,1148544913539522743),(111,50779496519692858167844904),(112,36876037806780990244708393),(113,117658684211351),(114,549710062796333495964539281557),(116,174856002897215396427781845218907887120892653959647930708819894276),(118,1121513967509807189),(119,1153061707239088311),(120,1116994974384062515),(121,5152348603289970918692665712615593),(123,225328059175747842285173432324),(127,27203708840586732533669906),(129,873801142919995547),(131,873801142920011931),(133,11806952137355204919398),(134,64685353606638411709284443),(135,1148547663124029642),(136,9335047913925221048476),(138,229256563482677),(139,102770500979814154577051677),(140,62642404904658560582902641595825881092),(141,119859452272791),(142,1720444884228071486),(143,1585318751786737685),(144,14362214495),(148,5050889508411731568389609875030101),(149,9408897950512796254391),(150,100063679217721),(151,139104932552885),(154,9408897950512796328119),(155,11437233557518980227103),(156,140202699579566),(157,1630372891680661578),(158,1751970081485447198),(160,103670074928338122572496981),(162,115465033918167732309385247),(163,140203773485214),(165,3357699267021869670425),(166,66497967581804913314971796),(167,119857237680279),(170,963871487609323683),(172,981889733067243675),(174,7140250056488079053788705817591893),(175,58488323959582046972862191590659268612),(177,12986931216290182045721),(180,117659958763574),(181,1319068),(183,1441184320042999840),(184,16711630906),(185,15503769711),(188,572007184414973977),(190,2080894),(194,8043640706482677588131),(195,75263528432337952278118562),(198,7895710916739638714423),(200,7159945633243404843426568395235332),(202,14362935382),(204,94569275629730),(205,6789212563826609037448),(206,98967590600869),(208,1396185707164540963),(209,1585323699992232021),(210,255039224581488759049782706180),(211,573052621612070509750781942820867097772036),(212,252559716987521837669936152580),(213,224855362748446),(217,14228070489),(219,855784546259722390),(220,136903559979103),(222,93699573259375107755196438),(223,1121523315238150313),(224,1035923583082487970),(225,1035927981128999074),(226,1035927981531660455),(228,1148544913002455223),(229,34155954856781406968406089),(230,4686022490507520434255),(231,1153060608599826555),(233,65289669010055928265121957),(235,8707921668563799457955),(236,423388948346626073),(237,136900472971349),(239,1153061708111863994),(240,7140254996157207012618055604469845),(241,264946674236744958718098243588),(242,14967029935),(245,34155142983842989261160452),(246,15435956323),(247,37783433377474535286595639),(248,140751851389017),(253,860289794953273506),(256,12618644930130361409623),(257,64077569949586369752244274),(258,96725429042773705840017453),(259,37783433282876401445699616),(260,1139539913106489500),(261,1035932929870856359),(262,1585328647794557013),(263,126941195826498353548836900),(264,1878068121735553074),(265,8633895939908676845655),(266,1053964920901877919),(268,16712024187),(269,12685025454),(270,15906250926),(271,103915929796773),(273,37783433377468486429089833),(275,465523227389857536287581480735079500234756),(276,8486331036854419472534),(277,11806970141853008494648),(278,103371201321307078564446278),(281,12819243180),(282,11437481256048577101871),(283,1720444884831944751),(285,139103053717685),(286,9445872505102507081916),(287,569517102243911594495095513143),(288,1153060608600146107),(290,1121515618656297053),(292,14020088513050474012763),(294,131405465510039),(295,77078208519431042895372469),(296,115460459517483607888183406),(297,1396233544443756603),(299,14130777986340917829717),(302,11216124833512066236456),(303,11879694508),(304,9371927842888534646809),(307,231455385362467),(310,71335294322393141763981475),(313,56221765798948967241465948),(317,4464539958933763620920),(318,1585317102452645968),(320,963880279943479351),(321,9408911463508352622755),(324,1035923583082487973),(330,9408974521052310233271),(332,127008023060649),(333,11806871069256799731771),(334,106393368233332969252257878),(338,963870387896049716),(343,819721658540924933),(348,4685864840329158909974),(351,9187442435589269807273),(352,64080447686700615575420952),(354,11275280441),(356,1540281106246066198),(366,210015244730399),(367,1148557009911980201),(370,8457992612289479325017725217423381),(372,139651869827258),(373,1638521),(383,3501383071744371886189833775923639871424577540),(385,382840057146810393),(387,255041945107354298127053152260),(388,113945944534685603877838852),(389,14295179350),(390,856686849419560108615469981700),(393,12987642797126136291401),(395,1153060608600088763),(396,3383639),(403,1153060608600146101),(404,9445872505102641086644),(405,71636714043979869497786549),(410,210015244476475),(412,11806425144722022850592),(417,1148544912935313583),(418,1589840495638200382),(419,945879890288338208386951086135),(420,1040449175962583209),(421,117659019386966),(422,93696436745360302324047897),(426,1153061708313059515),(428,140201558532279),(429,9408879919619531792553),(430,1747438439814627332),(431,139650796044470),(432,15906717853),(433,9372022476212050280622),(434,9371792768990950310058),(435,1585317102519754783),(437,1769956437951479812),(442,16710885463),(444,12617996333166656790595),(450,116561654882328),(451,9408961000907579252905),(452,119860593516741),(454,9408879919618994905257),(455,616554592090509479571622387737),(458,1148548761762881719),(462,12027736546106405347394),(463,7564070400960079577224),(465,12987543765763828203608),(466,1144030866068373616),(467,1058448729051619482),(469,954873084245663796),(470,1144045709810909342),(471,1603372184301748292),(473,1243022086671343634),(474,136347495374903),(475,1823999633479925764),(476,12987016785233059709007),(478,127008023060663),(480,7896017163163836006485),(482,9408961000906169966761),(483,963883583378350274),(484,1035945575865442498),(486,12544200348022893781063),(488,15704998011),(489,3858494445896480774334961771992575814588841988),(492,71334740848004541286244489),(493,38386789383549987416629280),(494,1376359),(500,972890782700191880),(502,55012766192339899206246452),(504,213860246470686),(505,217708537167902),(508,14020507397298741813308),(510,1121495824360300692),(512,77380661353286779440382120),(515,215509513912350),(516,4685914399168862281781),(518,1751936541212688388),(522,139650460467263),(524,122609909481623),(525,1585318751787130912),(526,1585326998124339232),(528,1787965338231652356),(529,126034501605920164077453380),(532,69786640229296210093274538754003320836),(533,1058472919515381918),(534,1040445327000658083),(536,4464535452037144952888),(541,4464535452037144838166),(545,30830375736082308503060484),(547,1711470121371525180),(548,1769950939722170372),(550,4169446078257637482537),(551,126941269766614630185648198),(552,9445872496306011209884),(553,8486475169087140429960),(554,1805979736741134340),(556,75264303209102596143227048),(559,4612235516962132156466),(560,76775423662197475787522211),(561,216060678782980),(562,139651869827254),(564,68623626614880074489707731788935684100),(569,12396716465226540220488),(571,1153061706232447158),(573,121510263562434),(577,1745058),(579,12215287865),(580,1878068122003890211),(581,1058472919515340958),(582,57491585504429490332954477926166151186),(583,119861130461347),(591,93095110286450876052054066),(597,210015244476471),(599,981877086267105320),(601,940872817863775675576148656132),(602,633901773417015979155779961012),(603,1826967),(604,1121513966234492968),(605,11806672874038079479861),(608,16644636785),(609,4685981951511857799193),(610,6896781920933711382196289064345604),(614,12618117933655130562585),(618,34155032438489284604035076),(619,206716306890777),(626,2031816),(629,106389641518140023011237913),(634,34155364520420507123916804),(636,4686036011203483590712),(637,3501389876062725722850045164994092956263792644),(638,120408872771765),(639,15503581355),(640,419241834279339531873953099711918366670852),(641,1153060608600088757),(642,23576045938027306682605586),(649,12544195846072802320452),(656,264946674236686412472698241028),(657,1711437685778645069),(658,1441185969377550365),(662,16711991515),(665,1148539415243096220),(666,138553096568925),(667,138553297944749),(668,1540281106178695193),(675,1121522765414580319),(679,12618036867212637823055),(682,11438017271274445127782),(684,15237582629112881274959),(685,12544767872503234592854),(686,529894558580180398503828897878),(688,56830784891723875007662753030561259542),(689,136353804124255),(690,140201558532283),(691,139652943790294),(692,1139522868662984858),(693,1720444882751512638),(694,12618554831197564493894),(695,4686022481711225946174),(696,128651384258671),(697,127007485927587),(698,76170370371003156592574520),(700,33618106122227064919112920654886496389370168442884),(703,1711496509650845788),(710,136903762026664),(711,37783433354951589817442378),(716,8486484158689108082775),(728,981902378725777520),(731,13422362657),(732,64684910866718960070099016),(734,3449175),(737,11275133001),(744,4686022485557503238166),(747,8043744296420999405609),(748,127007888834743),(749,23576857662336488708489220),(750,11807037705747185000501),(753,1720444884832100399),(754,1261055728110739476),(755,4686022482261115658265),(758,279807698323455451099623194656),(769,8043744286525260431419),(772,1711437685778686029),(775,208915733127213),(780,1153061706702373022),(781,9408803351278772478118),(783,75264118732650810293747783),(784,7896107283537109516347),(785,1121523315238314165),(786,1040435979809530006),(790,115461049885353759655018590),(791,119853143482392),(794,36875853442923594267402265),(795,115461713896080620137594974),(804,11438125272444625674278),(805,623991300930503732871916560470),(806,9298140900135176896568),(811,11806425158466388033568),(813,12987471649895002865750),(816,237502699683890),(832,5192928284427465011902608148193460),(836,138552223965364),(840,9408681751889541669027),(843,1761442),(844,136903896236219),(855,1720444884026638395),(859,12080971833),(861,4612095878432830185497),(862,991256),(871,11437553330685045260313),(873,153937533927429),(876,14020363264514386001979),(879,1076469725167837367),(880,4686022487759143755829),(881,14094366414690984083550),(884,3547457),(894,231455385731122),(896,8781708644858772078762),(898,9372022453122037629098),(899,569490201172561461469342523477),(900,4685882870672667492414),(902,2285845),(905,3186967),(906,1711498159052529724),(907,1071985918360535210),(908,3350807),(910,8539463960239818881333824655654985),(911,3449113),(912,103371643980144688172302423),(913,14094348400292474601566),(914,3547417),(915,1720444884831944759),(919,563009331009085466),(920,3383643),(921,871613155279011211360468148245),(923,1711436583985127483),(924,93698614028645889986723878),(925,231455385772082),(927,1441184320110108703),(929,3416379),(930,3416411),(934,3449141),(937,3547445),(940,3449143),(941,1058472920455176358),(942,3547447),(943,3383611),(944,229256362475570),(946,3219787),(947,27808540860943397254594580),(948,103367843513966311968006217),(954,129758144356522),(955,1387137825644060713),(958,3252551),(962,423388398456578073),(964,1135026967226851414),(970,423388948212391961),(971,3449173),(972,60452932222976994352627771),(980,4685896383670640050235),(982,900818892795813940),(991,3449189),(993,3416427),(995,3481963),(1005,12080996517),(1006,3800452668132514504777),(1014,1441184869328953369),(1015,206716306890807),(1017,12618144953603694714950),(1018,11806425146921314607145),(1023,11363464597822077575204),(1024,169328750534697),(1030,4686036005156035461182),(1032,12617996332616766644249),(1033,828761848514101396),(1035,572025879401291831),(1039,1531274456747122755),(1043,9408979025202297626811),(1047,1139541563380555949),(1048,1720444882482847799),(1051,12618144953603694714902),(1053,1139513522209980564),(1055,14362673238),(1058,4612235524108555321397),(1059,16644751449),(1061,104465886920727),(1064,572011035054530615),(1066,12544821917897786294374),(1068,94569275646117),(1069,14362288217),(1073,106394844053971487930621976),(1077,12986931216839870775321),(1078,846811742625516076461525229649),(1079,12215189561),(1087,14094348402491497857118),(1097,15704498285),(1099,14094150241908870299742),(1105,1148520721666203814),(1107,1720444884228071511),(1111,119860593524939),(1116,539796869894437979275106091058),(1117,1148546563276267675),(1118,4612235508163153403924),(1119,12987079833428014211104),(1120,69521130672073223246397526),(1121,11437233557519181594646),(1123,1387177408398270500),(1125,1585317651738599449),(1129,208915598811227),(1158,1531343732153909333),(1185,9187518997881305866403),(1235,37783101236993770509738009),(1236,117661972242521),(1237,508958441114083401),(1238,16644882552),(1239,2031846),(1240,69824827285529),(1241,8043744286525260431422),(1242,127006881947811),(1243,131406606549150),(1244,9187518997883319148725),(1248,1711436586065731637),(1250,139104127639708),(1251,1148557009912447166),(1252,1148557009912447198),(1253,3383607),(1258,1139541013624758459),(1259,37782732302112296318607392),(1260,1121513418693992629),(1263,77078356174458872433131710),(1267,140754468577483),(1268,36875853483471386224148530),(1272,13355992210650044391466),(1273,1071985917487964323),(1274,210564664844338),(1275,14130485216627453763609),(1278,9298217480572712231082),(1281,4685882870672667426838),(1284,4685768993413637039553103083790386),(1286,1387139475112869893),(1287,963872587053187123),(1288,508956791511097417),(1291,3383679),(1292,38387859294705713016143897),(1293,136903694655657),(1294,3416405),(1295,3481969),(1296,1135026967227564144),(1297,11275214872),(1299,824258248953872534),(1300,11363685296194319745077),(1302,130857387614409),(1303,1540300897388240918),(1304,210015244476478),(1305,117655999266875),(1307,140754200223957),(1308,186922882998277),(1309,1040432681274646678),(1310,136903694672053),(1311,1121523313090568342),(1312,136903627808952),(1313,3416445),(1314,3121529),(1316,1071983718397493406),(1318,208915598639163),(1319,1121500773102297238),(1320,140754199961781),(1321,1139515171880214682),(1322,227057339220018),(1324,14630723674),(1325,115461086585174478713471070),(1326,37782400260718969076801589),(1327,136903493492920),(1330,15436677288),(1331,126457260343398),(1333,13423149168),(1334,9445872506202018709708),(1340,12987079847172446527565),(1341,3449209),(1342,14094294359295969312862),(1343,8523395679932774949014),(1345,981884780566716470),(1346,3514649),(1348,3416373),(1349,11843845622203148976187),(1350,1153058408301519029),(1351,1135037410910306460),(1352,1396163717200535577),(1356,9150409311109021220904),(1357,1638568),(1358,3137889),(1362,1720444884831887422),(1363,1148521271623344282),(1365,130857387352233),(1368,210015244501051),(1370,8633932013241286017178),(1374,1711436586065559605),(1375,1794210),(1383,1144042963716128934),(1384,1585318751787155481),(1385,102266125508775),(1387,9408893422719886155930),(1388,1396149973036736534),(1390,106393294446346228919369812),(1393,1144024262890971208),(1394,628939434309898140120049188886),(1397,1121499673590669476),(1401,1558297154224087069),(1403,140204713124024),(1406,1071985918360404155),(1407,140754199945385),(1409,13355992210650044391498),(1410,16644735065),(1411,1585318752055656473),(1412,3468402264857574285337),(1415,15705358435),(1419,3137847),(1420,38387896201687616417316902),(1423,1585318752055631897),(1424,136903627710648),(1426,1720475121737252923),(1429,1720444884026744894),(1431,1585318752055590937),(1432,3121505),(1433,37783433291900095253938208),(1434,1058449279075770522),(1438,572015983461122098),(1440,3514721),(1442,116561655693396),(1443,544983387828879385),(1445,117661166788694),(1448,210015244632123),(1450,130857387237539),(1451,140204713124056),(1452,4685981960309830230038),(1453,117659824545844),(1454,1153061708111732919),(1456,102266796671027),(1457,126458065911892),(1458,1396148323836420134),(1459,1396172513293557801),(1461,1720444882751512635),(1464,12988048107348435787808),(1465,139103053717676),(1468,15495828038945962917917),(1469,126455112409190),(1470,1040435979809480854),(1473,116556622045277),(1474,14227923028),(1475,15436775508),(1476,1058450378654703779),(1477,1720444883825385566),(1478,140202632265839),(1479,37783433413508830065000493),(1481,963886874127425559),(1484,208915598770267),(1485,855787295844130979),(1486,15436677144),(1487,1058450378654703791),(1488,318542515083837816112944865384311502307353),(1489,3121495),(1491,100066833342518),(1492,1067481766225600674),(1493,1139539911093215405),(1495,995399983871516829),(1496,14228070484),(1497,126458065199188),(1498,14228717652),(1499,15503507527),(1501,11437373172956055117849),(1502,103370979419924796610871351),(1505,954873079749468244),(1508,1441185969645985817),(1509,140754603065503),(1511,131405465313438),(1513,3468397761257946914841),(1514,1720444884026613847),(1516,1071985916682657955),(1518,11437260581316170539046),(1519,139652608213087),(1520,119861129764959),(1522,69521056885096928408191060),(1523,616563659809352239834249511062),(1524,2031784),(1526,981902380738797652),(1527,981901275522916436),(1528,126458065084500),(1530,77380587570806937269780660),(1532,14363033689),(1535,1878068121399943221),(1539,140754200207561),(1541,17047396447),(1542,12080971828),(1543,1148547113099649225),(1544,186923084324937),(1546,1121499673456353443),(1547,12618716978384658153584),(1548,1441214007326613529),(1550,11437553315291949621270),(1551,11806425148020826218537),(1553,38387896170165717896175641),(1554,117661972889689),(1555,9335174015815238623358),(1556,8486484175186816303206),(1558,77380587561799738015039668),(1561,1441214007192395801),(1562,1711437685778645077),(1575,1153060608599883932),(1576,14227767337),(1577,14228455508),(1579,4612172457768370216980),(1580,756652569845366807),(1583,4685914397519326462002),(1587,36573400640615595303673875),(1588,136355146301539),(1590,227807566732758231721431154708),(1597,1035926878865449012),(1600,12617996333166656446483),(1601,1121499123834806441),(1602,9150639029325103300719),(1603,12617996333166656397331),(1607,116560582058148),(1609,126457259892838),(1610,3468384250457319989273),(1612,11806488197316097802265),(1614,210564866080827),(1615,206716306653209),(1619,2629947),(1622,1144052860528795817),(1624,130857387352239),(1626,15385134048311459266586),(1627,15436677233),(1631,1441185969578876953),(1632,1441221703706779673),(1635,2892097),(1636,139650057699387),(1637,767592345487607844760214749240),(1639,98967321714740),(1640,15436513332),(1644,15436677232),(1645,1121515067156111509),(1647,11806425148020893351983),(1648,109963377516598),(1650,15436677192),(1651,138549740281896),(1653,6288116494234482923782149209735209),(1656,15436415078),(1657,1148544913002586302),(1658,1884328),(1659,1121500773102297254),(1660,229256362106915),(1661,1148521271623344298),(1664,8744810636617775857818),(1667,13423263798),(1672,1531273906789720089),(1674,109963243216948),(1675,1720475121737195579),(1680,4612095880082298961945),(1682,1585318751787196445),(1683,1396149973036736550),(1685,11437553313642615029798),(1687,76473265944734366996922555),(1688,1387139475112869933),(1690,1720444884832100431),(1693,36876702051712625482858546),(1694,423386199433322525),(1697,936859236700815528),(1699,98967321255991),(1702,11363640236558076231700),(1705,136901614280841),(1706,112162871140533),(1708,1062978718233223331),(1711,12987561780162606121048),(1712,1139515171880214698),(1713,140754199961769),(1714,14094348417884660645950),(1715,302086991478226068282542538777),(1730,1720444884228071483),(1732,208915598770235),(1736,102262970884154),(1739,116560447045689),(1744,9408979025202566103221),(1745,126455918166068),(1746,109963243298868),(1747,38387896273768302816772146),(1748,572025879535648827),(1751,12080586804),(1752,208915598811195),(1753,229256563925051),(1755,16644472884),(1756,98964167139380),(1757,14094348402495188885598),(1758,14020097521898660520021),(1760,15503843531),(1761,1148544913472209071),(1764,1540287703718486089),(1766,1148539963388158127),(1775,1067474619869798548),(1779,1148544912465576102),(1782,138554371563692),(1785,139101912670395),(1791,1148544913472151727),(1795,12214804537),(1796,1121513418693992617),(1799,229256563884123),(1801,136904701305001),(1803,1148547112495603902),(1804,1040435979809628329),(1805,1148544913002389663),(1806,131406606360739),(1809,860287595661549730),(1811,1540297599121809478),(1812,102815747006615),(1813,75263048758445790094237862),(1815,572019282264277054),(1816,116559507759188),(1817,16913465468),(1819,1441268440266080316),(1821,14228717657),(1824,126458065649748),(1831,129758144225455),(1833,17046683769),(1834,16913350765),(1835,1148531167496462499),(1836,1153058406019793064),(1838,1711496509650845756),(1847,12483239994),(1848,15704342561),(1849,11585104751532957933594),(1850,6369290690027802051187708329951258),(1854,572025877857476633),(1855,918837140468826260),(1862,1400681610680279065),(1867,1053944575909773375),(1870,14130777950603501305881),(1872,1004420377399976102),(1874,15436529718),(1880,139654017630367),(1884,16644489270),(1886,954863182198333499),(1887,100063074836539),(1891,11806871062661676302396),(1892,103371791617105891190046775),(1893,103371644043151102490378295),(1894,846777347407716521),(1896,103366643802266),(1897,1035930177400258623),(1901,900822188578897983),(1902,102266662002749),(1907,11474712583442113970270),(1908,1035927976698961979),(1909,16913375389),(1913,12544200349672429494301),(1915,1135024766325276784),(1916,1058450378587398298),(1917,1711436585461702709),(1920,139650191458367),(1921,1121513418693976233),(1926,1144050657008746559),(1927,954862088324022309),(1936,6288071919930440816244659912687672),(1937,954873079749312593),(1943,963874786144207003),(1952,1139540462862434485),(1954,9150512907099087233144),(1955,9187406393047214530718),(1958,116559172567189),(1962,1058448727910678691),(1963,206720400826456),(1964,1878070870179012661),(1972,116561655005265),(1976,1711470121371779164),(1978,131407344877727),(1979,98963563192379),(1981,12544740833311136120886),(1986,188574432247858),(1987,117661167321174),(1997,11275280496),(1998,11437945212580626333755),(1999,36875853474464186835173426),(2005,15975835223320034967612),(2006,1153060607593242805),(2008,7896161328935352320062),(2010,56221692002963822270447666),(2012,15503843494),(2014,14228349077),(2018,9445854479708478570680),(2020,139654890201272),(2023,15436791894),(2024,13422698520),(2025,1638424),(2029,1148518522038804630),(2031,100059786469400),(2033,38387896170165717829066777),(2034,12080062519),(2035,1121523313560445097),(2038,1139539913106489517),(2041,631420149132809441467375648930),(2043,9408879922918737764521),(2044,13422764144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1a0f9c9a711b1 0x4a40b881f303de 0x2ec05981b901da 0x28400d80030cea) (w 0x1cda05dc49117f2 0x2fe405d865b1662 0x3b40b8851f0922 0x28400d80030372)) (q (w 0x2ee1f78d588143 0x28426f8a1b03b5 0x3b60598cb70186 0x3b607680b319b1) (w 0x3b426f8a1b19e9 0x28605980c30142 0x714105824b17b1 0x288c47440b38386))) (q (q (w 0x3b67758a8e8187 0x15aa04bc097052d 0x1a240eb412984ae 0xdba0e1c1f91712) (w 0x29ec37486650aee 0x1c9a0e2c8051016 0xad419e81c504f6 0x19fc37e8428838b)) (q (w 0x1bf42c982fe83b7 0x3e407d83f707ea 0x1d7c39884f309de 0x24a20f7c7f70fe2) (w 0x2d0423e816910d6 0x249c49888d30ff6 0x6c495850f0142 0x341a0f9c8d902ce)))) (q (q (q (w 0x1b1a0fecea50532 0x249c3428c0703e6 0x248a0f9cce10142 0x2c24541869909ea) (w 0x24a40b488d91052 0x3a2105c92703fa 0x13541b882fd007a 0x28bc20d8d2516e2)) (q (w 0x202c2de8b410dd2 0x179c40288071012 0x105449b867d1a2e 0x2bfc09786c51246) (w 0x20a4493820b1216 0x7f449484cb02d2 0x23640f9893502ce 0x105433e8fe2807b))) (q (q (w 0x2c0a074c9371246 0x99c3e187f30886 0x201440180c90b7a 0x24bc01686e30026) (w 0x132c0b485a51052 0x242c23f892b0cf6 0x23640fe89291e06 0x301c36289371d4a)) (q (w 0x24d42e38925007a 0x7442d740c983e6 0x201452d41d187d2 0xea43f985bd0906) (w 0x324245807f03a2 0x3a423f892b0cf6 0x1384362890b126e 0xf452f8c071e06))))) (q (q (q (q (w 0x7cc49a85c7124a 0x24a426581691d4a 0x2e9c49888d903fa 0xb4c52f403d9262) (w 0x306416d8c328193 0x5a60f5858081d3 0x2f3a0e8c03d1d71 0x17d42f88eb108ba)) (q (w 0x12a4067862e83e7 0x19943f08319094a 0x10ea0fec47f0616 0x52606982970292) (w 0x260a105c369004d 0x3fa001c00314b2 0x8c40a180990226 0x1d0c13c82e31ce6))) (q (q (w 0x9943b7876d0e9a 0x47c0b4409985f6 0xbbc08d82a681ff 0x44e123824b074e) (w 0xbbc17b8323029d 0x50e0c98482823f 0x15408dc11b05ed 0x5a65aa8482829f)) (q (w 0x20ea110c58909f5 0x1d6c02a41238246 0x15634b81bb03f2 0x52118c15315ad) (w 0x2e2477c8153024a 0x446297811082a7 0x8e634b81f90ee9 0x148a04bc09b012d)))) (q (q (q (w 0x106c1ae409b883a 0xc3c13c425796f2 0x9c615e8d3084df 0x39ca13dc05d1345) (w 0xab6198816f194e 0xa02158c171128d 0xb3c2c642b78b8e 0x1ba169c66b0cd2)) (q (w 0x1b14053406f9c26 0x84011827e814f 0x5841a0836e8047 0xb6e28580da84ff) (w 0xa173c9170a82 0x173c25742ff8f0a 0x29ac7e882ff15c6 0x4bc0018e130756))) (q (q (w 0xbfe24880a10086 0x2d04249839303c1 0x201440487970b7a 0x142c2488bf917aa) (w 0xb4022883f03c3 0x244c0468794860b 0x3140098ae5061f 0x2fe418282cf1476)) (q (w 0x19ec17f83bd17be 0xb409780030922 0x243217fc0a10086 0x1aa440287970b6a) (w 0xb4097867b05ce 0x2e1c02e80030a82 0xd4c7f38bb2860b 0xb3c7e480430142)))))) (q (q (q (q (q (w 0xcfe02180a112ce 0x106c2be832f0af1 0x59c15d81630542 0x4c46f80c5019a) (w 0x20d4167895f0a9e 0x201c50f88050b7a 0x202c37488091682 0x189c001867b0d52)) (q (w 0x3365f7896712c6 0x2c847b48ad111bd 0x2d0416784bd019a 0xc33d86a91012) (w 0x2fbc4b389630c4e 0xb3c34c805d0cde 0x384c19f812f1222 0x1b1412080a6819b))) (q (q (w 0xffc1f08d2e82c7 0x37cc10d819b08ea 0xa1a0c6a10642 0x3d409943698a16) (w 0xda424a84f3015a 0x1d141a089c513aa 0x24440288030f2e 0xcbc1a88d651e8e)) (q (w 0x4bc64182cf0542 0xc066805d0cf6 0x2f7c18280d9097a 0xcc70981630d32) (w 0x3f3a048c33f057e 0xe2066c05d1406 0xd04697800f0806 0x37cc4ea83e107c6)))) (q (q (q (w 0x2eac178825f0336 0xc066832f00e2 0x12f40978c83059e 0x1a640b1830501b2) (w 0x3406280331c26 0xe619f82bf0122 0x1c6190821b0335 0x1a84030821d0335)) (q (w 0x2c8402380710412 0x384c0b183050072 0x320c19f812f0066 0x2a6c01cc699059e) (w 0x38ec0ae8adc808f 0x1c602e80030a82 0xe402383bd19e9 0xa7c0fb81c08123))) (q (q (w 0x33601c8699023e 0x114208fc90d12cd 0x10ac54d4133975e 0x57601c8351069e) (w 0x257c04689ab129d 0xea40b9419b92ea 0x285c3f986a9043b 0x19ec3d987af0b7a)) (q (w 0x243c3ca886284bf 0x1a8c2bd820d08e2 0x142c5a2429f95ba 0x2f7c0cd825f053e) (w 0x4bc01c80030d46 0x1aa14fcc250d32 0xc8c0b5406b8c7a 0x41c05482f102b6))))) (q (q (q (q (w 0x32c42d58a490776 0x10bc2198d42820f 0x199c12081331be6 0xa8415385a907d2) (w 0x41c31f8039008a 0x1ac2b3805d053e 0x1a64048848f02ba 0x2b94187895e82b7)) (q (w 0x18740ad80c50026 0x19ec14f8bf9020e 0x1ac02e8bdf0ace 0x4bc001848f02ba) (w 0x3ba009c6990122 0xe7c2298eb10cce 0x37cc05484b70716 0x3477c82f1019a))) (q (q (w 0xe402280130122 0x3615386990226 0x902066c34f0225 0x2a423d82290cce) (w 0x115c1f583e70716 0x341a886df001e 0x4c06681c1008a 0xe434c8091091e)) (q (w 0x142c32d400d808e 0x16d408f40cd83c2 0x1ab4402879710aa 0xd4c02e8bdf0cf6) (w 0x4bc34c8003065e 0x1aa454e80cc820f 0x189c06d41138cf6 0x3904285811318f6)))) (q (q (q (w 0x25d206dc04517f2 0x259c474891b17a6 0x271c02e8bdf01b6 0x4c0068047020e) (w 0x24409780390006 0x4843c2400d8d32 0xc4b388e91236 0x123a009c699025e)) (q (w 0x1b1407740478d32 0x41e17f805c81b7 0x1afc06d8231136d 0x11c08386c506a6) (w 0x11e00680910d32 0x29c02e85b505cd 0x4bc34c8003008e 0x314c048800d0026))) (q (q (w 0x284629400d8072 0xe400680430027 0x1a1436382d2801b 0xb2432d4039801a) (w 0x201440485bd1682 0x2466aa832a808f 0x29e26384d911c1 0x41e0dd81ad19e9)) (q (w 0x3d5410f8fed0339 0x11f416781548227 0x47e083800d19ea 0xd3c27f814f036d) (w 0x1bc08384611f72 0x3401c8043023e 0x120c006811f0bb2 0x2df410a4039801a))))))) (q (q (q (q (q (q (w 0x28dc32389b70832 0x271c06d8163062e 0x1be1a9800d0d8a 0x1db43e389f10455) (w 0x224c72e8e0f0ff2 0x53c30d81dd05f2 0x33dc6f38a210552 0x2df40dd847d1146)) (q (w 0x10c33a8353001a 0x36e01c802d0006 0x41e0bf811b1735 0x46e7ba81570729) (w 0x3408d847d01c5 0x22ec00a411b8072 0x3f6c5cd8be7024a 0xd4c06d811b054e))) (q (q (w 0x34241803900de 0x47e241800c8237 0x293c0abca8f0385 0x7e40a381251c52) (w 0x47c1418b891df2 0xe41a9806f0236 0x2e240fc89fc80df 0x33dc0838a4e8237)) (q (w 0xcb2083c03906a6 0x49c00a411f8262 0x41c08f8aa71176 0x44429b811b01b6) (w 0x1bc01c8353001a 0x120a037c00d0906 0x1bc167800d0d22 0x4947f940398072)))) (q (q (q (w 0x11fc01c406f80c2 0x51c1d6400d801a 0x36e38a80428073 0xfbc0dc850f09dd) (w 0x290c3a280db1ab2 0xd5c02e86ab1006 0xc7403b861d0072 0x120c23e8b3505f2)) (q (w 0x10c33a832f001a 0x41e23f8003025e 0x9b208dc6c5062d 0x3b2020c1f90082) (w 0x120c59a89d5020e 0x3d5427081d281db 0x26d40d783c71c56 0x1eb208fc47d0032))) (q (q (w 0x67c2d48d43012a 0x20143ac811f0226 0x26cc119864f0d66 0x1a2402e867b17be) (w 0x109c212861d1cae 0x1cc727877500ca 0x10407681d71ab2 0x120c0fc8b3508fa)) (q (w 0xf423f8003020e 0x3baa032c32f001a 0xe438084650236 0x18c02b8151001a) (w 0xbb423f848102b2 0x129a02bc48300ca 0x2f6424140639f0a 0x4940ab406580ae))))) (q (q (q (q (w 0x1282076cef91712 0x1fc1c4804119b6 0x35645c48125002a 0x15c2418ef908fe) (w 0x1c843c4865a820f 0xff414688590b5e 0x138424e8667078e 0x16f43d88107097a)) (q (w 0xfbc27b87ab0e8a 0x3d4240800d1ab2 0x3be4092801500fe 0x6e423f80030cea) (w 0x2e2418d847d0086 0x2a6a083c0570906 0x120c270849d07fa 0x3d5450d80b28227))) (q (q (w 0x18f408984a1050e 0x3408384350d8e 0x355423f804100ca 0x10602b84831712) (w 0x1d1406d80bb09ed 0x17431b88031486 0x187400680410d82 0x3d417c815300ca)) (q (w 0x15c2418ef91712 0x6e423f80030cea 0x11fc076847d0086 0x200a020c0570906) (w 0x19ec12883ef196a 0x271402e8c0b1ab2 0x49407a80410236 0xc2418b891df2)))) (q (q (q (w 0x19430e847d08fe 0x29fa020c00d00ae 0x934327801109be 0x3d477c8e4f1c3a) (w 0x296c401874509ee 0x1dd4039848f025e 0x17433d8d5907de 0x7e4136869b0d8a)) (q (w 0x150402086990006 0x9b434d86c500ba 0x10434c81f90006 0x1b1401c80688023) (w 0x2cd409381010482 0x444ea89c51712 0x1a64006801903f2 0xe442fb40118082))) (q (q (w 0xe602086990e02 0x34ac25381cd060d 0x16f442a86d30ab6 0x20143cb871f0eb2) (w 0xf43918bf9090e 0x2f7c001805d0cf6 0x66c19e870880af 0x16ac1d483bb184a)) (q (w 0x98c6684065807a 0xf45ef806500ae 0x1961bb805d0006 0x4bc34c800d0d2e) (w 0x2940a640698d8a 0x3c080806905e2 0x44020803903ee 0xe634989c513aa)))))) (q (q (q (q (q (w 0x1194032810305e1 0x10434c800d0072 0x271434b86c5025e 0x1c1201cc01113aa) (w 0x275400680390bd6 0x388c17940398d8a 0x190c2b2404d809a 0x29242da885480d3)) (q (w 0x20243cb8b4100e2 0x26cc03f86ad100a 0x17433d8bdf065e 0x16b41e440718006) (w 0x2dec1088056814b 0x2942d58da304c6 0x1c435680651006 0xf402e8bdf0cf6))) (q (q (w 0x3419789b30006 0x8fc4b140578d32 0x15c2008cf480cb 0x3b4434b82f50bd6) (w 0x49c02686990266 0x27544e28509001a 0x904019812f0022 0x1b0201cc0410072)) (q (w 0x2f7c4e486c500d2 0x13602086990a76 0x3f202bc12f1819 0x108439580c704de) (w 0x13bc04e813f0706 0x5d43a6874509e6 0x2c6440288030002 0xaac39385d10812)))) (q (q (q (w 0x174034c67b04c6 0xc006803d05b2 0x15c02680410d32 0x43c4f38a6c80af) (w 0xf7402b86c500ca 0x10434c800d007a 0xe60268039025e 0xb6403483ed1221)) (q (w 0x1a64001800d007a 0xcc12086c500ba 0x134020812f0072 0x15842858b928073) (w 0x1c9c40285bd0eb2 0x23401e805d0cf6 0x142412086c50006 0x1a64006804d0072))) (q (q (w 0x4434b812f0082 0x237c25e8b068023 0x20245a084591436 0x2af4488868b05f2) (w 0x2fbc39388031486 0x19d4006803d00ba 0x10434c85350006 0xe600880430142)) (q (w 0xe44af826111bd 0x10434c800d007a 0xe600880430142 0xf44af81d911bd) (w 0x1a6429a81b9001a 0x10400880430142 0x15e0288f0e809b 0x1c609b833b040d))))) (q (q (q (q (w 0x2f2405e870d01ad 0xaac0de8525012e 0x19d439d409d9222 0x13c02b896304c6) (w 0x2af418882ab0fee 0x3401e891104c6 0x1a6400186750a6a 0x4402180a10072)) (q (w 0x2845c240578082 0x2ce02080110086 0x1cc4f981851bd9 0x258c31e8afd0d2e) (w 0xe402680570166 0x10c05080410d32 0x6e45de40118022 0x1fdc14c85bd12be))) (q (q (w 0x12f42e38249129a 0x3401e8a1b12ce 0x259434c80030432 0xe662888f90022) (w 0x259410c858714a9 0x259c77d87f10022 0x2444131801112ca 0xe6006803d0072)) (q (w 0x8645c9858700c5 0x2444131801112ca 0x7c434c8bed025e 0x10c413895f0d8a) (w 0x106006803d0072 0x1745f785870811 0x10c09789110082 0x3401e89650072)))) (q (q (q (w 0xe634c80030022 0x150458f806911ad 0x2d0400182d90a16 0xf419e86ab1012) (w 0x4410c802d001a 0x1a640508043025e 0x13602e80390083 0x1b14097800d1cb1)) (q (w 0x13401c80a10086 0x1d4c2d0827680af 0x98c2c386611f3e 0xf040ec821311ae) (w 0x3401e80030a16 0x4bc34c80110432 0xaa417c80a10086 0x15c019866b0d3e))) (q (q (w 0x1b140f880350a76 0x284021804d104e 0x11f41a440358072 0xe601a8c07006a) (w 0x16f437e85871d91 0xd341178520809b 0x4ec19e82050a4a 0x25cc4ba88e113e2)) (q (w 0x239a02bc263141a 0x18e29c86fd0b0e 0x16f43a6800300ae 0x202c37488030f86) (w 0x1d6415282631a56 0x1ec10c8251100a 0x1b1402e8011005a 0xe4006803d090e)))))))) (q (q (q (q (q (q (q (w 0x18a01cc03508fa 0x3ac62b40578b7a 0x143c02b88e10cb6 0x15e13188930006) (w 0x762031c7591186 0xc48988d70a1e 0x1fdc0dc848700c6 0x224c5cc87fb1682)) (q (w 0x3401e80430006 0x2882031c0110432 0x16c038818f03d6 0x2cbc18888c7016a) (w 0x1d640dc878911c2 0x1ba403187fb1682 0x121c1318a0d0ffa 0x224c5cc87f70e9a))) (q (q (w 0xf401c80430006 0x1a60088219001a 0x16bc1d480570959 0x1fdc2de81b900d2) (w 0x18c0cf87fb1682 0x86400188931732 0xf401c80430022 0x14e446b4057801a)) (q (w 0x1fdc2de80571226 0x4400188931732 0x3401e80390086 0x16da01cc0110056) (w 0x15e2bd857d08e2 0xe601a847d0071 0x16c4031c7b100ad 0x6e40018e0f0a1e)))) (q (q (q (w 0x12f426e88930056 0x4bc50d8f030086 0xd4008800d0072 0x235429c88fa8073) (w 0x1a42e485b080d3 0x188c4498e0f0f3e 0x10c0068039007a 0x4bc008801b0006)) (q (w 0x1e7c2eb80688167 0x84c4b940b59c1e 0x6e42d880b50bfa 0x143c008800d007a) (w 0x6c00180b308fa 0xe401a812f0086 0x200c4498e0e8167 0x4410c85410dc6))) (q (q (w 0x2cc021800d00ba 0x11fc00140b3825e 0x2ce01a80b3016b 0x3406480391535) (w 0xd601a80b30072 0xe63628c071535 0xb02020c04100b9 0xeac00182630c6a)) (q (w 0x1b14613869f05f2 0x3401e80410d46 0xd40088b0f0432 0xcc09786990006) (w 0x309a019c0a10086 0x171c16d89530a82 0xd401989171316 0x10c09786990006))))) (q (q (q (q (w 0xd45c340338142 0xce23e80330083 0xcc059c03519e9 0x2ee2cc80428067) (w 0x3401e89b111c9 0x2f601a803312e2 0x3460386c50175 0x6c01a803312e2)) (q (w 0x324c33180bd04f6 0x26ca05dc0351316 0x9ec09789df065e 0x23a42d889b10086) (w 0x3401e866312ea 0x16d401980350022 0x2cc01580bb001b 0x10602080118022))) (q (q (w 0x3600886990019 0xd42a382db122d 0x4434c80030066 0x1040508043025e) (w 0x11f45a5400d801a 0x307462c8cca8023 0x5c401e826b19d6 0x92c4e34033801a)) (q (w 0x9ec57580430512 0xcdc17c830119ee 0x198c60c87ed065e 0xd612d800d02e2) (w 0xbec13286830405 0x2fd2020c00d02e2 0x1ad455540b3801a 0x2ee167866b070e)))) (q (q (q (w 0xee409803b0451 0x5c401e886f00b1 0xb243d2875d001a 0x2f625189b90006) (w 0x1b1477b82490085 0x357c5ea827b0176 0x2f457f8f03005a 0x16f452187b3100a)) (q (w 0x128c33182c90f3e 0x5c4001868306ea 0x3c0c7e940bd801a 0x143c0f7868c818f) (w 0x9ac34183010bfa 0x6340638a228193 0x340b8803d019e 0x26e405e80030946))) (q (q (w 0x286c06140bd8946 0x2f605e84bd0996 0x172063c4a31371 0x5c4341837504e6) (w 0x10c28780c7001a 0x24c06f40db8006 0x36c028886f1ee2 0x128c0218ef70a1e)) (q (w 0x340b880030d06 0x36e063803d017a 0x16f429c8f031445 0x340b88831100a) (w 0xadc00180c7007a 0x20c4402875904a6 0x36c28186c500ba 0x2f400684a302e2)))))) (q (q (q (q (q (w 0x2f623f80c7007a 0x1fd41c082fd015d 0x45c4288a790342 0x1ba425288e911aa) (w 0x1e5c3ac85bd1682 0x45c980cf01a6 0xae440288091016 0xf420a8b2504d6)) (q (w 0xaa416882cd17f2 0xdd4251800d02e2 0x34411040af80ba 0x129c53c8d2510a2) (w 0x5c401e8f9d1472 0x1742738375001a 0x128c05e8bf90036 0x20142de87590f2e))) (q (q (w 0x20245a088030e86 0xdc3638fc4818f 0x2f405784a3195a 0x20142de8c16806f) (w 0x5c427e8b25018e 0x1741ba84a3001a 0x31e05e801b015e 0x16042be850b1e45)) (q (w 0xe6407488f6819f 0x1ba424984f3070a 0x1ec43dd87970e8a 0x2d1428580570f66) (w 0x1a0c1ba84e31436 0x340b880c70006 0x36e25180bd17f2 0x2be3378b57015d)))) (q (q (q (w 0x97c066821d0949 0x142c1ba84a30282 0x239c7ef8428819b 0x9ac64a804d103a) (w 0x294411e803d05f2 0x33413d86c500d6 0x5c434183750cc6 0x128c05e8bf9001a)) (q (w 0x13606380030a16 0x200c428874507a5 0x29f401e800101a2 0x1740798141106e) (w 0xf7c33581730d8a 0x142c0268d53008a 0x31c001868306ea 0x128c5fc800d02e2))) (q (q (w 0x2f406d80af0796 0x3cc26188f8808b 0xb3452886c500ba 0x11446f8c95007a) (w 0xdd4006817101b6 0x2f45fc80c70006 0xe3407940458946 0x125406580ad1026)) (q (w 0xb344a187b30f2e 0x634285803d041a 0x340b8804512ce 0x2fe4063800306ea) (w 0x3e72022c4a3017a 0x1ba401b8e370176 0x29343fb87fd0eb2 0x10c29a80a10602))))) (q (q (q (q (w 0x128c05e80c7008a 0xa01bc00d02e2 0x1b1c01e801b0d76 0x297c60382a9059a) (w 0x340b8895f11c2 0x188c02180a1006e 0x91402f88de808b 0x1743638669146e)) (q (w 0x10c050800d02e2 0x5c475e8574809b 0x17e02180a1001a 0x193406f80931499) (w 0x21bc01e800d02e2 0x6c00180430a1e 0x1b1a026c86f009a 0xb345288a41049e))) (q (q (w 0x6c69080028127 0x1b1c46f8ebd1b2e 0x1341688aff1482 0x28400681710126) (w 0x36cc3d8404d8086 0x23844ba84d9053a 0x114026894f0372 0xdc00681710086)) (q (w 0x13630e8aaa808b 0x652049cf030691 0x11ac2ed40af806e 0x160420d83391932) (w 0x1d645a086e9069a 0x1c9c40288091016 0x326205dc2b302ce 0xacc0b383390bb6)))) (q (q (q (w 0x18741dd80a4817b 0x19240368347033e 0x1dbc3b58759142e 0xf402e800d02e2) (w 0x1efc23183ae80db 0x3943d980b10522 0x181c60a85830ece 0xbe4237851d0736)) (q (w 0xce464c80bd080e 0x1ec245807f00da 0x14ec5f0854b0a9a 0xd7c0b382b30176) (w 0x3cc470803d141e 0x174049895f015e 0x2bfc50d86c5097a 0x5c4519883905a2))) (q (q (w 0xdc0228975001a 0x17840f185de808b 0xdc022883e80db 0x188c54d81bf006f) (w 0x37244ab4037806e 0x2d0402b865b1316 0x3dc43fb87fb0b7a 0x59c02b88e8808b)) (q (w 0xc043fd8b331682 0x340b886771ee2 0x12f402181b90a1e 0x19bc26e801b0006) (w 0x131c38e87b280ff 0x3bdc32581b90626 0xb44166847d0c42 0x5c400d800300fe))))))) (q (q (q (q (q (q (w 0x1fe0218037001a 0xca049cee70065 0x21bc0494033962e 0x24e02e800d082a) (w 0x143c0068c9d02e1 0xc19a80430006 0x17400681710a5a 0x1fc36340a5806e)) (q (w 0x112057ca3700ff 0xdc168866d097a 0x6e400681710cee 0x10c00d80030a1e) (w 0x2c60b388e8808b 0x2f628781cb13ae 0x16e402b8cc70069 0x2f44ab88dd11ee))) (q (q (w 0x2d2c28781b9006e 0x72c0084035897a 0xd454686211dee 0xdc006817114ce) (w 0x6c001850f0372 0x1fc05280450086 0x5ec1464011815e 0xec337849d02aa)) (q (w 0x174c0904035859a 0xf404982810972 0x17433e8037006a 0x5c400885030d8a) (w 0x132c1164035801a 0x23a430f897508fe 0x16d428186c500ba 0x302c43f88050b7a)))) (q (q (q (w 0x340b8805d0cfa 0x4401a85030d8a 0x131c1d14035806e 0x2d0401a895312e2) (w 0xdc605887f1012 0x140c362805d0cfa 0x11f400681710022 0x5c433b80928023)) (q (w 0x1a201ac1b9001a 0x1d642de855516ce 0xee01e800d02e2 0x143c01d87f71ee1) (w 0x19dc01a801b0006 0xd600681710086 0x105433e80331ac9 0x5c428186c500ba))) (q (q (w 0x21bc23e8037001a 0x11f401a80111e06 0x28f401b80111e06 0x15f2008c01109c2) (w 0x237c0b38bf90372 0x5c452687fb1682 0x2c84019c0a1001a 0x2c8201ac0430a6a)) (q (w 0x123c0c3403b859a 0x234023404580a6 0x20142de8bf9106e 0x184445785f6808f) (w 0x323c0cb8ad303e6 0x293c0d882e906c6 0x21fc02380c5144e 0x358c362805d17be))))) (q (q (q (q (w 0x1a0c01a803b008a 0xdc00880530006 0xd6166800d02e2 0xee4b38f230f51) (w 0x1e5c5a080570195 0xec43f88051012 0x38ec00681710d06 0x14c001805d0a82)) (q (w 0x59c1a280ce8077 0x142c46f8967066e 0xec2a08e3b0d06 0xc006817100ba) (w 0x368429a403b80a6 0x2d7427140458a12 0x2d0446540478cda 0x259c4a68f230ff6))) (q (q (w 0x10c0508f7111be 0xec02280470d8a 0x4402980030d06 0xb340068171006e) (w 0x2846cb4035806a 0x2d8a022c04300be 0x299202bc011006e 0xf40068171071e)) (q (w 0xc16088e480bf 0x1a402f805680d3 0x1a0c01a803d04d6 0x14c00681710006) (w 0x3b2a02bc0370022 0x2f7c42881410b0a 0x2bfc5fc86c500ba 0x365c437850b1642)))) (q (q (q (w 0xc00681710552 0x15c01a8045007a 0x17e01b801100a6 0x39c1be81a511c9) (w 0x307409b83b9012e 0x125451c84930c92 0x20243cb87591682 0xf6c35681ed100a)) (q (w 0x17420a854110a2 0xf413586830d8a 0x1fe285800d02e2 0x1a0c39d87b30345) (w 0x340b8803d04d6 0x2bfc67a40938a16 0x17c01a804500fe 0xdc00880530006))) (q (q (w 0x3f7c07088d480ff 0x12f42698a1b11ca 0x5c4001868300fe 0x14c01a803d001a) (w 0x1fe02f80370022 0x286c47c8e8d1e41 0x2fc46b3895f09be 0x258c46f89671d7a)) (q (w 0x9ac02b805f00fe 0xc3418035007a 0x340b8801100a6 0xdc67a4011806e) (w 0x12f45f68ba0806b 0x3c0c50d8b2111be 0xdc006803505a2 0x15e27380110432)))))) (q (q (q (q (q (w 0x314a02fcf031709 0x15e02b805f13b2 0x17202fc0370a59 0x2bfc59086c5010e) (w 0x1bf4402803505a2 0x340b8803d04d6 0xb401b8b0f0432 0xc02b80a10086)) (q (w 0x68a03fc01100be 0x17443f88091682 0x358c59086c517be 0x4410c8037001a) (w 0x28402180030a16 0x15c03f8cf5059a 0x15e01b805f0006 0x11a202fc03719e1))) (q (q (w 0x1ebc016898b0bf6 0x151c001850b163e 0x3c0c590805312c6 0x340b882cd00be) (w 0x26244728841161e 0x17e01b801100ae 0xb445908d6712e1 0x33c4006817104d6)) (q (w 0x17c01e8ee90566 0x5c4587805711ca 0x4410c8037001a 0x17e26588dc80af) (w 0xd203fc01b0005 0x13644a7408785be 0x59c2be84cb014b 0x395470787b1173a)))) (q (q (q (w 0x21c02181b90a1e 0x4401b801b0006 0x1ec021408780ae 0xe8a03dc0a317c2) (w 0x339405381950ed2 0x16f402b802b0006 0x18b44048b41100a 0x86402e803500f6)) (q (w 0x4401b8087001a 0xae520803a8023 0xac05082df0085 0xdc02b82d10022) (w 0xdc02b8b63006a 0xd416880111482 0xd6263805e8023 0xd601a80a511c1))) (q (q (w 0x63c265833302bd 0x13c0618a0d0976 0x1fdc3a686b704ca 0x1ff437487fb1682) (w 0x3476e81710db2 0x30cc46b40378022 0x1ba476e803711e2 0x5c400886d90ffa)) (q (w 0x1fc43988af3001a 0x6e428786d90696 0x301c36280431442 0x6c00186831536) (w 0xde008800d02e2 0x340b880111991 0x13da01bc037009f 0x2974021405781ee))))) (q (q (q (q (w 0x5c400d80030d8a 0x3b4c7f1405f801a 0x5c433e897111ca 0x17c169407b801a) (w 0x254c03d847104f6 0x198c01a8e130a8e 0x262c48b80371c12 0x17e01b8e130022)) (q (w 0x6e4287811500c5 0x6c00186c50086 0x18e01a800d02e2 0x23744a78edb1fc5) (w 0x16fc00681710cfa 0x17c01b8e0900ba 0x21c031866a810f 0x18e01b8e09059e))) (q (q (w 0x21e33e83371845 0x9ec00d8af71441 0x23a47bb8975010e 0x340b8866300c6) (w 0x345401b82cf0022 0x4401b8e0900be 0xc2858082806f 0x28bc0628a3f00a6)) (q (w 0x201440485bd1682 0x5c402e8ab11992 0x244c01b8911001a 0x333a02fc01116b6) (w 0x10c02f86c51ac6 0x44488891b0142 0x1d3424f405f806e 0x83a041c26500c7)))) (q (q (q (w 0x7ac47385ff0316 0x9ec19982e100d6 0x12ec39f84f304fa 0x1dbc3d587b30bba) (w 0x34f446a825b0106 0x7c34182fb0f2a 0x99433180110d6e 0x10c1ba800d02e2)) (q (w 0x2fe4008810d0066 0xbec636401f801a 0x7c13288e1016e 0x17c0088d630d6e) (w 0xdc5fc800d02e2 0x317c1dc8006803f 0xcdc12f86ad0e12 0x1745ef83a50782))) (q (q (w 0x994008801f0d8a 0x340b8868300be 0xcc0218bf909ce 0xf147d54007806e) (w 0x21c2be827b0f76 0x2fb446f82fb02ce 0x198c003896712be 0x139c02f800d02e2)) (q (w 0x7aa003c03717f2 0x17b4226874d0eee 0x25942fc825b0ede 0x1a6c47c8ec7005a) (w 0x9ec36283c500d6 0xbec0b3814b010e 0x259c41a8bed11be 0x142c29a808d0a22))))))))) (q (q (q (q (q (q (q (q (w 0x198c5fc80070a12 0x5c402f8265006e 0x13a003c4e7001a 0x1c001801b1c26) (w 0x3e1c5088798800f 0x6c001850b021a 0x440068171009e 0x1c01b84e301b2)) (q (w 0x7c0038bb4803f 0x1240214007806e 0x2e1c0038cf50142 0x1ea00fc037000e) (w 0x1745ef8ab113ea 0x1a0c02f8265003e 0x5c400380530006 0x38c2003c037001a))) (q (q (w 0x259c4a684df01b2 0x11f4003401f800e 0x7e2e1801f005b 0xb3c0038a411709) (w 0x11c25a401f803e 0xb44b340338166 0x3b1c031876e806f 0x99417d8e130d6e)) (q (w 0xdc016891112c6 0x440068171003e 0x384c1de8a9a803f 0x6c13d402d800e) (w 0x1b1401940378006 0x14c008800d0056 0x1c1678491005a 0x299400f80a10086)))) (q (q (q (w 0x1b14340402b805a 0x10c0038011001a 0x124401680530142 0x137c06c8cc9003e) (w 0x340b880070056 0x16146d340078022 0x202c374810b0c4e 0x14c00185411b76)) (q (w 0x5c433e841516c2 0x441d2800700ba 0x2d84504401f801a 0x174243867d082a) (w 0x440068171007a 0x7e23e801f000e 0xaac13c80710139 0x1ba423e8ebd1222))) (q (q (w 0x1fdc3fe874d0eb2 0x28476e850f088e 0x2d8401e8c270086 0x1a8c2518011000e) (w 0x7c00d80030d06 0x23e2015c00d02e2 0x143c4b389110446 0xcc434180110142)) (q (w 0x1c01e800d02e2 0xb45ab8042805b 0x7c00d800309be 0x30b200fc47d0056) (w 0x11f4008800d0d8a 0x6c02880450036 0x2d42015c47d000e 0x2d0445f802d8132))))) (q (q (q (q (w 0x59c05d817913ee 0xa6c46f82fb0ee2 0x19f44888835129a 0xc0c7e940339c76) (w 0x10541d284870066 0x7c23e802b00ba 0x44003803d16c2 0xe946d2800d02e2)) (q (w 0x4400f847d0056 0x7c54d402b801a 0x14c614402b8056 0x11f400f80110056) (w 0x169400f803a8057 0x272019c47d0056 0x22f43ac86e90e7e 0x24443fb87fd0556))) (q (q (w 0x28476e83f91d7a 0x128c00880430a6a 0xc3418007007a 0x11f401585a500a6) (w 0x2f0a01dc00d02e2 0xf400f8069071e 0x169402980030d06 0x2d840b8847d0056)) (q (w 0x7e008800d000e 0x7c48d81ed0081 0x169402980030022 0x1b1472c847d0056) (w 0x1c00880330076 0x2f941ba8092803f 0x4400385a51182 0x6c0018683003e)))) (q (q (q (w 0xae0068171009e 0x151c4b1850b00c9 0x7c003803d0022 0x12d2019c01b0006) (w 0x3436280b30802 0x6c00f80070022 0x4e0098043009e 0x4c027802b0065)) (q (w 0x23fc5458c1e8027 0x6c30189171dd2 0x7c0068171000e 0x10a015c3dd0022) (w 0x4c3b681150072 0x76a009c00d02e2 0xca448085090b0e 0x2d840b886c50802))) (q (q (w 0x4425c802b001a 0xc00f80071042 0x162c01f402b8036 0x143c7da872f0b1e) (w 0x954015804319ce 0xdb425c882104b2 0xbec009873f0fea 0xcc4001868316c2)) (q (w 0x6c301803d1a8e 0x7c0068171000e 0x6c3018ccf0022 0x7c0068171000e) (w 0x69c11340138022 0x4e009804e8057 0x1c008801f0549 0x9ec00d88b88067)))))) (q (q (q (q (q (w 0xcc45b086630066 0x1c01e800d02e2 0xce008801f1226 0x1c01e80111fc9) (w 0x1a0c33e80368073 0xde00681710cc6 0xaa019c0390065 0x344069833117f2)) (q (w 0x16c40285bd0572 0x202c37482ab05f6 0x16247ac402b9062 0x149401584910a02) (w 0x20c4401880b0dd2 0x71c00f8375010e 0x25c69580230026 0x1d640088b6104f2))) (q (q (w 0x1d343ff81890662 0xaac006817105f6 0xae0198007007a 0x4400680370ab9) (w 0xe600f802b000e 0x23845e489f70059 0xac01c85410a96 0xbec198801f006e)) (q (w 0xf4155800d02e2 0x2382015c033000e 0x1dbc4028cc1154a 0xcc400f80370056) (w 0xf4019800d02e2 0x7c470402b800e 0x1dbc2da810a805b 0x4400f80070c06)))) (q (q (q (w 0x9ec00681710036 0x113a01cc6630056 0x143402b84d50762 0xc3429081e703d6) (w 0xe40288e71103a 0x18641ba8bcb0c3a 0x10c3628477005a 0xdb412c8255088e)) (q (w 0x32fc39f852502de 0x1dbc3d587f705c6 0x4c5b080370ec6 0xcc15582fb0662) (w 0x6c3018003007a 0x1c331802b04f6 0x4400f800d02e2 0x12f45db856c805b))) (q (q (w 0x239c064804316ae 0x16f4008801f0c06 0xdd417d874d0046 0x67c00d80031776) (w 0xaac016875917ba 0x1c01e83310066 0x4c028800d02e2 0x4e331802b04f6)) (q (w 0x2eec009873b11c9 0x441988b61006e 0x340b8802d0eb2 0x4e003803d0066) (w 0xd44a784eb0539 0x2d0402186c5180e 0x1db43b882ad022a 0x23847d88bc902ce))))) (q (q (q (q (w 0xbec01e8331006e 0x6c30180030066 0x1c331802b04f6 0x4400f800d02e2) (w 0x3671980078026 0x6c006867102f9 0x4e0d587cc8023 0x7600386cb0039)) (q (w 0x4400186751c65 0x1c5f44011800e 0x2ac0378016803f 0x6d40d68ab51176) (w 0xd4c00d82a7003e 0x1c25b82948047 0xb600386ca8057 0xe52011c02b0045))) (q (q (w 0xd4c0a7824703ca 0x1a5c011801b0102 0xd4c00d814f03ea 0x5a015c0230102) (w 0xbbc17b80ab024a 0xac1538fdb0486 0xd4c00d802300fa 0x6e00389ae802f)) (q (w 0x24ca011c00705ad 0xae0038e07076a 0x2e7a019c007108d 0x2c1201ac1390d72) (w 0xb1c64f4037800e 0x1c9c11b85048073 0x156424a84a7190e 0x5843cb85bd142e)))) (q (q (q (w 0x2ccc3fb87f102ce 0x263201dc51f0d16 0x1c475403d800e 0x106003891c807f) (w 0x25da021c00712d1 0x1c4ac4045800e 0x12600389a0808f 0x24ca027c0071335)) (q (w 0x1c4ca4051800e 0x15e00386c880a7 0x241202dc0071099 0x1c16a405d800e) (w 0x18e0038a9880bf 0x39d2032c0071b6d 0x1c4d64069800e 0x1be0038f0c80d7))) (q (q (w 0x1302038c0071e89 0x1c272407b800e 0x20e0038c688103 0x158a043c00701e1) (w 0x1c642408d800e 0x24e2838002800f 0x4204bc2bd1b71 0x2ec4021409d839e)) (q (w 0x28e05f84828143 0x16a052c12d009d 0x8405c40a7855e 0x2ae06e81348043) (w 0x1b2057c2e518d9 0x19d408c406d8cfe 0x1a1400889c08167 0x2e62428002816f))))))) (q (q (q (q (q (q (w 0xa05dcabf0005 0x14a400140bd880a 0x30e2938002817f 0xa063c1090005) (w 0x14ac00140c9820a 0x32e273840e8007 0x123a066c4e70815 0x139c00a40cf89ce)) (q (w 0x8e42b28b88802b 0x104c1fd40d38d2e 0x320427984f10cfe 0x1dfc3b2871901aa) (w 0x35621f839d0ef6 0x3d0424180610a65 0x385c1ff842d03f6 0x18f42f8810f08b6))) (q (q (w 0x3340258ea080c3 0xe4403083590256 0x1fc0ef802d0156 0xb631e85f1021e) (w 0x33cc6e18e1b001d 0x2a4151404b81ba 0x17ec027406182aa 0xc0c01f40a980a6)) (q (w 0xb7409e86aa8157 0xb2c04240cd8cf2 0x294c7de828b051e 0x15ea042c31f1ac2) (w 0x5c02840d988e6 0x1a8200bc2630562 0x6d456740db9be6 0x12e0e4804a81bb)))) (q (q (q (w 0x19a06fc0e316f9 0x1e2070c5ef017a 0x171c02340798c56 0x3960dd815481c7) (w 0x39e02e82c3007d 0x11f424181ad02a9 0x3ae1c6801a81d3 0xaa076c0571f59)) (q (w 0x39e07382a901d2 0xb12078c2c70d79 0xaa401580e701d2 0x39e02b869e8057) (w 0xac40b2806d0169 0xbe418f836f04fe 0x2cba079c33d00b6 0x150401f81670cae))) (q (q (w 0x3cc34f85090186 0x1a8c041802b00ae 0x1ba44048b410152 0x47440187c31016) (w 0x13c0298051067a 0x50c02f40c38ae2 0x2b4079c28b051e 0x1c9415885e5063e)) (q (w 0xcc29c87a5192a 0xfc23e8045011a 0x30c13d807f00a2 0x3d623e80448187) (w 0x30402f81431cfd 0x1d410486110122 0x23464a405f863e 0x11f401f80450066))))) (q (q (q (q (w 0x30c028805f0562 0x2d202fc0c30146 0x1dac50b86af0a82 0xac417c85711932) (w 0x24616580e880eb 0xd4c5cd82431751 0x39a061c61b19f6 0x7c02f808101d6)) (q (w 0x17c075808081fb 0x3f418f807504f6 0x1d600f802b007e 0x7a07ec5c900b9) (w 0x1d45b983251d9a 0x15c281407580be 0xa2c165801e8203 0x28c10480c10207))) (q (q (w 0x2a92051c05f00ea 0x9ec19b867d1d3a 0x11418f82b105f2 0x21b2082c03f08fa) (w 0x6443b785810b7a 0x13c02d805d1866 0x24401e803f02ce 0xcc016848302da)) (q (w 0x114082807f011a 0xac4040847d0742 0xbe418f80090d2a 0x17c03a85030146) (w 0x2c4a2402d8056 0x15442b58ab11d2e 0x25d46c2893c8017 0x39a005c00b12e6)))) (q (q (q (w 0x7f40e8405f8476 0x6bc5db40758066 0xac00d848300ea 0x37fa03ac01f005a) (w 0x60410b81ff03ca 0x640dd8061050a 0x1d4061801b0906 0x8ec23e805f0d42)) (q (w 0x17c08180f300bf 0x82406080f280bf 0x824060810300be 0x51c417405f80be) (w 0x8ec02f40758112 0x252c548897a80bf 0x2512048c8ef126e 0x25d2051c5c51d7e))) (q (q (w 0x28c2e288e9168e 0xc7c17c802d08fa 0x15ac4ba40a380be 0xcdc4a240c1933e) (w 0x2dac47740c3933e 0x5f2073c8e111b6 0x40450b847d0016 0xb401586650fc2)) (q (w 0x17c23e8033063e 0x3ac00f400b816a 0x28c00580810057 0xb642d8f568017) (w 0x37403e834f01bd 0x640dd80610046 0x17e02b83168047 0xac40208179007d)))))) (q (q (q (q (q (w 0x1f615d803e80c3 0x1232051c0c905e1 0x1d82002c00506fe 0x1df404f839d0b4e) (w 0xfcc00280010892 0x5143f984a7080e 0x156411b86ad0d52 0x1f843a28a170632)) (q (w 0xc2c42d86650fc6 0x120c0b6847d012e 0x120a000c0b50cf6 0x20c37080510046) (w 0x402080b50cf6 0xf2c16c8c0b08fa 0x92002c00b0102 0x60420681830ef2))) (q (q (w 0x1740ee83f7035a 0x1f0c2dd85e10bbe 0x201440182690f7e 0xf40038b8b167a) (w 0x20c3708051000a 0x5b424880a900a6 0x16c05a867b0906 0xb6460580010082)) (q (w 0x17c00580810796 0x6b4425400582fa 0x1ab444b84a7065e 0x33243f08a170632) (w 0xc2c42d80010cca 0x19ec6058483012e 0x2d4030847d016a 0x1404083cb0016)))) (q (q (q (w 0x98c0e8400182fa 0x6c4da801e800b 0x1f8418c8e270752 0x25c42d830b0cca) (w 0x11f4000807f0016 0x98c4f440078906 0x752011c04500a2 0x3bc3ed869507b2)) (q (w 0x12dc71485690436 0x2c5be8f2f0c36 0x3c2b2811108fa 0x7c0d785af0ae6) (w 0xcc01140258906 0x32c2d783a9004a 0xd0c00f8573035e 0x120c00c800b00ca))) (q (q (w 0x20c23e808d0102 0x1fc00380530cfe 0x159200cc01b0002 0x18f45ec89f31b82) (w 0x424180190036 0x8e2c481a88033 0xac403f868317fd 0x403280070032)) (q (w 0xfbc21140258016 0x3dc2fb850d08de 0x1624514859d0c7a 0x77402780250106) (w 0x144198806905c6 0x1d0c03f868300b6 0x2a2413b8189031e 0x64158826505f6))))) (q (q (q (q (w 0x2c0008065000e 0x10645c6806c804b 0x3fdc01f86250296 0x2a4029807b06b6) (w 0x234579804f00b6 0x5a202fc07f008a 0x20c02f40618c7a 0x174012847d00c2)) (q (w 0x2a243a287c31002 0x19400380190562 0xfa012c00b0002 0xbec02883311792) (w 0x6415880250eda 0x1a6003800b00ca 0xfc019816701fd 0x234027873f00b6))) (q (q (w 0xbec13b818f04f2 0xccc66f403384ca 0x1b423e803280db 0xce15882fb009e) (w 0x13c2e4805f00b9 0x18f4555405f8f8e 0x1cc402f807b81fa 0x11f4019874f0e92)) (q (w 0x1db43d8804f00d2 0x19400c82b1004a 0xce003800b0002 0x2d940d480d101e9) (w 0x16c02887f500b2 0xbec027806d0b4a 0x17202cc2b100ca 0x16202fc63d1556)))) (q (q (q (w 0x162c2c4804f00f6 0x1d5c3b680330106 0x64003800b004a 0x194003807d0002) (w 0x3402000c01b0016 0x18e2003cf4d1f7a 0x2e0a482350026 0x382009c46300f1)) (q (w 0xe6c2894019938a 0x11940fc8716804b 0x36a019cafd0d2e 0x31c04980bd0bd2) (w 0x166320863f001e 0x2d9202ac31f00a9 0x7e43824069856a 0xc7c02a80330d2e))) (q (q (w 0x1e0038dde8067 0x7a02ac0010141 0x344011406d9556 0x2b6469385c90dc2) (w 0x8e02d806f00a2 0x1e621f84410861 0x1ee1b9825d06dd 0x16ca049ca2d0035)) (q (w 0x145c77940bd877e 0x32e18f869c8193 0x21242e584c511d1 0x1f8c5448a1d038e) (w 0x1942e287e9150a 0x28401b80970cca 0x1c03340d1803e 0x34418f80ed086e)))))))) (q (q (q (q (w 0x342003c00106c2 0x402b80070196 0xb1c2e6807a800f 0x1fac37488e90162) (w 0x135c47440678c66 0x3343a3806680f7 0x1ec3f08a170d56 0x2841e889930186)) (q (w 0x400385c502fa 0x19e0378b2a800f 0x11c058c299003d 0x229c02280c38b8e) (w 0x1c027817d00a6 0x27c0bb84428197 0x2345ac84a50ec2 0x10c02d8bf9008a))) (q (q (w 0x172402e82990cf2 0x16f43e185df0bc2 0x11c06588051006 0x402780830b8e) (w 0x14c33c85710152 0x6c2d2817d000e 0x112c4e5800a800f 0x1fbc218865d0fc2)) (q (w 0x3c0449880a50d5a 0x5f4090897500da 0x259c00385a50baa 0x246a005c61d0002) (w 0x5f439c80950066 0x2944988f01000e 0x67c05e8ff8812b 0x1f844e5861d012a)))) (q (q (q (w 0x1b4000896700f6 0x3e6a005c61d0016 0x10ec06282a7036a 0x2741978f01012e) (w 0x4844ba86a90d62 0x1ee0be896700ae 0x2567808a310171 0x1ec04a83bd0101)) (q (w 0x4003817d0016 0x29ec01c88e88017 0x313a005c00b100a 0xc9c00180bf0012) (w 0x2e2e2800a8013 0x209201cc7ef03a1 0xc120407b814e 0x313a04ac82f0032))) (q (q (w 0xe00180bf1be6 0x2c00d409f8482 0xcbc04282b08017 0x12ac02886ad066a) (w 0x2160048541013a 0x20245a08b1f007d 0x14242a08085013b 0x10c02b83270012)) (w 0x1c005817d0002 0x10b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072789),(1,9445872505652464017498),(2,12214247475),(3,17047724266),(4,1153060608599826522),(5,17047724153),(6,2064508),(7,13825851550),(8,2064507),(9,38387564236879121132699652),(10,734173611150237787),(11,77078319213354046896644147),(12,9335124487212507562074),(13,230),(14,1148556459217051838),(15,168),(16,25692477869176789232009237),(17,28319426665673124516962767021767918273202827411490),(18,1531273906991308877),(19,871611341558240394439928905760),(20,1878068121399910419),(21,140201222922421),(22,206722548809849),(23,1787965339641208836),(24,544985588395606036),(25,76776124656503170081972405),(26,77682892808186038754705595),(27,1736793),(28,206720400826453),(29,314474553411778487720541331516),(30,15436021862),(31,983064),(32,12080578612),(33,14228062292),(34,14362280022),(35,13422755912),(36,16912449656),(37,140203236450487),(38,127005875314799),(39,983152),(40,12214796342),(41,15704457322),(42,2072660),(43,2105598),(44,626469901867134561410113560666),(45,983045),(46,11275272232),(47,9408897950510178304040),(48,1148547113099632809),(49,824250549083619368),(50,1474612),(51,115461787538911489860419691),(52,1396182408898207782),(53,1884280),(54,15973802167),(55,139650191523903),(56,927846539149631608),(57,1071986469458370723),(58,9408979017502830321837),(59,8781708642108717629594),(60,4464503925739973369912),(61,100067638444037),(62,8053530677),(63,2089050),(64,200),(65,15704457315),(66,17047724213),(67,102266796179507),(68,9408979017502830321823),(69,127005875413161),(70,14362280031),(71,1540297599121809430),(72,11438125357665502019710),(73,15973671113),(74,9445872507302670983258),(75,12080586809),(76,53337748059692798934392496456385101877),(77,114860939943243541180424224),(78,1724944634289553493),(79,1153060608599875674),(80,1736788),(81,855787295844048986),(82,12214730809),(85,540478688689872949),(87,1032469801304868081667202785330),(88,15503909065),(89,7646777942160528969850236833464324),(90,1744986),(91,208915598811189),(92,1761370),(93,1327194),(94,1071983719337238694),(96,14094456504274710650942),(97,127008022397041),(99,102815008776282),(100,12544195846072802123805),(103,117661972586587),(104,14228553849),(105,9408902456310976970939),(106,17377114133784285746302248934326255563887537773931951070314519),(107,10256777031044749778962),(108,7140240110045179116249188416454728),(113,13422755953),(114,1040449174016286883),(115,14094456504279676706840),(116,117110337888425),(120,991289),(144,14362214495),(145,9334894773944160854171),(148,38388006945221697059070014),(163,140203773485214),(190,2080894),(204,94569275629730),(217,14228070489),(226,4686022500403460407351),(232,1490998),(236,423388948346626073),(256,12618644930130361409623),(261,7140240110045105311251897596239933),(299,69792340225181871265773973620478181380),(307,231455385362467),(312,1387175209240772653),(317,17046683768),(318,1585317102452645968),(332,127008023060649),(344,12483231802),(366,210015244730399),(373,1638521),(388,113945944534685603877838852),(396,3383639),(403,1153060608600146101),(419,945879890288338208386951086135),(426,1153061708313059515),(430,1747438439814627332),(434,9371792768990950310058),(435,1585317102519754783),(437,1769956437951479812),(444,12617996333166656790595),(454,9408879919618994905257),(473,1243022086671343634),(475,1823999633479925764),(486,12544200348022893781063),(489,3858494445896480774334961771992575814588841988),(504,213860246470686),(515,215509513912350),(522,139650460467263),(554,1805979736741134340),(559,4612235516962132156466),(577,1745058),(579,12215287865),(580,1878068122003890211),(581,1058472919515340958),(601,940872817863775675576148656132),(614,12618117933655130562585),(636,4686036011203483590712),(668,1540281106178695193),(695,4686022481711225946174),(696,128651384258671),(703,1711496509650845788),(734,3449175),(753,1720444884832100399),(772,1711437685778686029),(775,208915733127213),(843,1761442),(855,1720444884026638395),(871,11437553330685045260313),(873,153937533927429),(905,3186967),(915,1720444884831944759),(919,563009331009085466),(921,871613155279011211360468148245),(930,3416411),(940,3449143),(941,1058472920455176358),(944,229256362475570),(970,423388948212391961),(971,3449173),(993,3416427),(995,3481963),(1006,3800452668132514504777),(1015,206716306890807),(1030,4686036005156035461182),(1032,12617996332616766644249),(1035,572025879401291831),(1039,1531274456747122755),(1047,1139541563380555949),(1053,1139513522209980564),(1058,4612235524108555321397),(1069,14362288217),(1097,15704498285),(1129,208915598811227),(1236,117661972242521),(1250,139104127639708),(1253,3383607),(1272,13355992210650044391466),(1288,508956791511097417),(1291,3383679),(1292,38387859294705713016143897),(1294,3416405),(1302,130857387614409),(1308,186922882998277),(1313,3416445),(1314,3121529),(1322,227057339220018),(1341,3449209),(1346,3514649),(1348,3416373),(1352,1396163717200535577),(1365,130857387352233),(1412,3468402264857574285337),(1434,1058449279075770522),(1440,3514721),(1473,116556622045277),(1479,37783433413508830065000493),(1484,208915598770267),(1489,3121495),(1496,14228070484),(1514,1720444884026613847),(1516,1071985916682657955),(1532,14363033689),(1543,1148547113099649225),(1544,186923084324937),(1547,12618716978384658153584),(1562,1711437685778645077),(1587,36573400640615595303673875),(1603,12617996333166656397331),(1660,229256362106915),(1672,1531273906789720089),(1690,1720444884832100431),(1693,36876702051712625482858546),(1702,11363640236558076231700),(1732,208915598770235),(1736,102262970884154),(1748,572025879535648827),(1751,12080586804),(1752,208915598811195),(1758,14020097521898660520021),(1766,1148539963388158127),(1795,12214804537),(1799,229256563884123),(1804,1040435979809628329),(1811,1540297599121809478),(1815,572019282264277054),(1833,17046683769),(1838,1711496509650845756),(1847,12483239994),(1854,572025877857476633),(1909,16913375389),(1916,1058450378587398298),(1962,1058448727910678691),(1963,206720400826456),(1976,1711470121371779164),(1981,12544740833311136120886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xbec04c865306d9 0x1a94353809f0562 0x10402786290a82 0x27c05582b08133) (w 0x2c021800700ae 0x1ab40be40a78002 0x6419180a28153 0x1e5401f4019905e)) (q (w 0xcdc15880190a16 0x402180a9065e 0x1c005817d0c3a 0x19f404a82b08147) (w 0x26405140958cf6 0x2c30e80950082 0x28e0be8057000e 0x1b601e806d090d))) (q (q (w 0x8c2d985c900c5 0x1142b782670752 0x102011c759007a 0x11a031c00b014e) (w 0x8c0318c11145a 0x1040008043009e 0x1c005803d012a 0x8e3cb817d00ae)) (q (w 0x64031cd11007d 0x8c19783370562 0x26405188050f2e 0x18ac042804100da) (w 0x15c0be861d0c4e 0x4021804f000e 0xcc15840198016 0x15045ea86af008a)))) (q (q (q (w 0x5f402b80070012 0x14242a0809d0016 0x15c0be83270012 0x2c0008043000e) (w 0x27c15840098032 0x15040038057066e 0x162011c00b02fa 0x19f404a82b10006)) (q (w 0x14ec2a080230d56 0x64005805702fa 0x3be405d4003800e 0x190431f800f018e) (w 0xac4354867b012a 0xc35886af065e 0x1c00c805702fa 0xcdc05540038016))) (q (q (w 0x27c020817d0562 0x4021800700ae 0x10c031800b0012 0x2c00480410002) (w 0x6c00188050f2e 0x134460880d88007 0x2d043f18a1d0a16 0x204401f40078fd2)) (q (w 0x2e40f802e8013 0xeca00cc02b05d5 0x1e3c22a80270e22 0x94249800b072e) (w 0x122401487611682 0x1f8c3f485cb143a 0x142c2c3867f0062 0x264c49880a50fde))))) (q (q (q (q (w 0x42e2884912ce 0x2e13a800300fe 0x2c00cc0190005 0x5ec0918b348017) (w 0x8e18f875b0d2e 0x3c01189c501a5 0x51c1aa80351b9a 0x1fa007c31f0112)) (q (w 0x8e02a80030a16 0x122c03a80cf0331 0xc044807f0002 0x8044a74027863e) (w 0x2240a3807f004e 0x20ec00d8003063e 0x287418c8495015a 0x172c01c87e30fc2))) (q (q (w 0x9e02a800b0046 0x2c013800f0035 0xf4c69d400f8006 0x25d4341826b190e) (w 0x172c2e289450242 0x287424a8a390e8a 0x1f8c3f08319056a 0x67c05e40278072)) (q (w 0x17144a2895700d2 0x6c00185cb0c7a 0xe43f089cb004e 0x2840e8800300fe) (w 0x3c00580010046 0xf3406a400b8032 0x23c13e873306f2 0x124c24a853d1c4e)))) (q (q (q (w 0x401b400f8a16 0x2a4401f400b8016 0x2340ec803e8033 0x4021850b00a2) (w 0x2c022800300fe 0x11c508804e8047 0x11400f807f071a 0x8c00180010086)) (q (w 0xac01140278016 0x9c01e87dd008e 0xc03f850b011a 0x2c0008043008a) (w 0x171c14c80468047 0x8c061804e804f 0x2e005806b0016 0x3532011c0011761))) (q (q (w 0x9c467c85890042 0x1f8c5448a1d004a 0x1d82010c65f0cca 0x19943f18021000a) (w 0x1e42bd4005812e 0x2d040908975000e 0x942e2850b0fd2 0x1e33287e3143a)) (q (w 0x272c14b85c50415 0x1c25180d71ef6 0xd741b587130f1a 0x942e580af04e2) (w 0x32454487e100f6 0x142c6338d110cba 0x2d041b387e3143a 0x1fc03286650fd2)))))) (q (q (q (q (q (w 0x19403f80a1000a 0xc00081b3012e 0x3c4ba40058016 0xa4c03f83670096) (w 0x1d142e283190b4a 0x28743f48b410fc2 0x2c04b86650fc6 0x6c0118003000a)) (q (w 0x18a002c001006e 0x22003c07f143a 0x9c0288045011a 0x260278043003e) (w 0x1140468b09007d 0x1c3cf80090096 0x19403f80430a16 0xc00280010016))) (q (q (w 0x136c47440018036 0x1600080108007 0x1e0008265002d 0x124046803b0089) (w 0x26000800504f6 0x2952005c0010019 0x1e0028083000e 0xfa004cbf90011)) (q (w 0x124020827b1cfa 0x3600080d10086 0x104006806300fd 0x147c34387f70f2e) (w 0x12402786050086 0x36000800501a2 0x2672007c0b30cc9 0xc33240118002)))) (q (q (q (w 0x71455589308007 0x216c27c88450c3a 0x2674188847d12ea 0x346d78001000a) (w 0x133200bc99f003e 0x171400b40218aa2 0x25d442d800e802f 0x18342ca863d0126)) (q (w 0x204424807f1126 0x1fdc53d8002801f 0x1fc008800f1732 0xd5c00e4003802e) (w 0xa007c0010916 0x1782001c01b0b8a 0x143434011800a 0x7600289f0802f))) (q (q (w 0x1aa2011c0010091 0x143934025800a 0xa60028b8e804f 0x3972017c0051a69) (w 0x147b84031800a 0xd600285e28067 0x15fa01cc00505b9 0x1422f403b800a)) (q (w 0x60008eea807b 0x95a023c0050911 0x1340284005800a 0x11f40468027004a) (w 0x174035827b001a 0x2dc3f88a170b92 0xc0208023009e 0x14429c803e804b))))) (q (q (q (q (w 0x1c022807f00be 0x16f42e4801b08fa 0x13c46987f70fe2 0xc0208023001a) (w 0x10a003c02500fe 0x18241b540098012 0x24c2006c02f080e 0x8e4ba88e90042)) (q (w 0xe6d782bd0005 0xc020807d000d 0x12cc1f880048007 0x20a41848930800b) (w 0x9670787e2800f 0x1992013c08b0005 0x943324041806e 0x24f2025c85b0093))) (q (q (w 0x8646d89230042 0x13649d8d911b79 0x6c0268347000d 0x272c50b87e31486) (w 0x82003ce530fc2 0x863f083190612 0x1fa015c02b0005 0x184449847d0096)) (q (w 0x224c024404b8036 0x7a024c07f181e 0x82026c01b004e 0x3040488a191072) (w 0x1f8450b89cb01ce 0x11f40268415005a 0x1c0204021816a 0x6c02683bf0172)))) (q (q (q (w 0x2e0c01940078042 0x10601087e31486 0x39ba026c9a90cc9 0x1343f18a431b12) (w 0x1340208021000e 0x12c003c021000e 0xdc0244021803e 0x13452280328083)) (q (w 0x8405080410a2a 0x20400d800700fe 0x86011899e800f 0x1e07880070015) (w 0x8e3328a450075 0xa019c2cb0005 0x3864001403b8326 0x18f403984828007))) (q (q (w 0x1604d80048083 0x3d52024c03301d1 0x5201dc03b035e 0x45ec807706ae) (w 0x1fc020863d0906 0x140b2800c8003 0xd4014802f0072 0x1f8c5218a7b182e)) (q (w 0x2d043f08319142e 0x163f48a850da6 0x1454249859f1b79 0xc642e28020801b) (w 0x11f405a802d0fc2 0x1200ac01b004e 0x6c01b80270172 0x290c703817d001a))))))) (q (q (q (q (q (w 0x2847ab87e3143a 0x6c0138015006e 0x36013801a800b 0x11f444980250059) (w 0x6c003807f0002 0x604080050056 0x1e00d800f000d 0x145400380f10045)) (q (w 0x20400080370142 0x2c00f800500fe 0x42002c05b0003 0xcbc3e382ef03ba) (w 0x147c61a880d0ff2 0xbe4000800b0086 0x1e000827b0012 0x14e2004c001009d))) (q (q (w 0x2400588d31746 0x24302800a8023 0x1d64367803e802b 0xac40438db10fee) (w 0x9c05c804500a2 0x2400580010036 0x8401d80ba8043 0x8600d800104f6)) (q (w 0x6c00080710005 0x3ec009803c8047 0x146d4872f01f2 0x144043800b0012) (w 0x8413d8015001a 0x112006c0010562 0xcbc021875b0252 0xc0da80490046)))) (q (q (q (w 0x6c0058001002a 0x46008803e8027 0x34009881700a1 0x413d8021002a) (w 0x6c030800d8016 0x28b400c80448027 0x3431e8aab00a2 0x1d64040801b0002)) (q (w 0x10c28a80170fee 0x1fc00a82b10026 0x3c0058001001a 0x4071801b001a) (w 0x14a006c01f0012 0x36a2007c00d0002 0xac4009c27b0ae2 0x540058001001a))) (q (q (w 0x20c05a8006802f 0x5c05c827b0ae2 0x3400a800f0002 0x11f40728482800f) (w 0x5e00d801f0066 0x1fc450b85410d61 0xcbc00b80431b7a 0x15c4003801f0006)) (q (w 0x2c00d800104f6 0x4a001c00d002a 0x3400580150002 0x89402381e8800f) (w 0x7741db83650e82 0xc400e82f9062a 0x105c52187c30c1e 0x19c4068e2f1006))))) (q (w 0x15c400382b100de 0x24001805104f6 0x2c002800f002a 0x1fc001c001001a) (w 0x1440088044800b 0x204058801a800f 0x2401580068013 0x20400280010006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  intro h32 h48 h50 h52 h58 h59 h64 h76 h105 h112 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1057,Z1883,(R u50 Z2758 50)⟩,⟨⟨(R u71 Z313 71),Z3967,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1306,(R u121 (R u105 Z2098 105) 121),(R u57 Z3123 57)⟩,⟨⟨Z609,Z4043,Z609,Z609⟩,(R u32 Z1485 32),(R u105 Z2313 105),Z3384⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4136 u120 120),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1656 1),(R (R u48 Z2460 48) u64 64),Z3663⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3905,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2808⟩,⟨⟨(R u65 Z396 65),Z3983,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1371 u89 89) u123 123),(R Z2169 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4062,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,(R u48 Z2342 48),Z3436⟩,⟨⟨Z900,Z4165,Z900,Z900⟩,Z1730,(R u52 (R u50 Z2557 50) 52),Z3719⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z2845⟩,⟨⟨Z466,Z4005,Z466,Z466⟩,Z1391,Z2225,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4084,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1544 32),(R u48 Z2385 48),Z3524⟩,⟨Z947,Z1784,(R u52 Z2654 52),Z3801⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3945,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1215 u96 96) u120 120),(R u71 Z2003 71),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z521 u76 76),(R Z4022 u76 76),(R Z521 u76 76),(R Z521 u76 76)⟩,Z1442,Z2263,Z3331⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4114,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1583 u96 96),Z2424,Z3591⟩,⟨Z1011,Z1840,Z2722,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1073 6),Z1895,Z2767⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3971 u120 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,Z1490,Z2329,Z3390⟩,⟨⟨(R u50 Z854 50),Z4153,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u65 Z1673 65),(R u57 (R u50 Z2496 50) 57),Z3683⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3909,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),(R u70 Z1940 70),Z2814⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3987,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1375,(R (R Z2194 u41 41) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4067,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1528 u96 96),Z2363,Z3443⟩,⟨Z921,Z1746,Z2639,Z3735⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3931 u120 120),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z2850⟩,⟨⟨Z478,Z4009,Z478,Z478⟩,Z1395,(R u48 Z2229 48),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u7 Z706 7),Z4088,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1549,(R u48 Z2389 48),Z3563⟩,⟨Z952,Z1798,(R u52 (R u50 Z2660 50) 52),Z3823⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3949,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1226 57),(R u48 Z2016 48),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z530,(R (R Z4028 u76 76) u120 120),Z530,Z530⟩,Z1457,Z2278,Z3339⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z4120,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R u32 Z1590 32),(R Z2430 u112 112),Z3613⟩,⟨(R Z1025 u5 5),(R Z1849 u116 116),Z2729,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),Z1905,Z2787⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3975,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1321 u122 122),Z2117,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4052,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1494 32),(R u48 Z2333 48),Z3417⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,(R u105 (R u65 Z1684 65) 105),(R u57 Z2505 57),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1126 7),(R u70 Z1947 70),Z2820⟩,⟨⟨Z425,Z3993,Z425,Z425⟩,(R u32 Z1380 32),Z2201,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4073 u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1535 32),(R Z2376 u112 112),Z3486⟩,⟨Z929,Z1757,(R (R Z2645 u116 116) u123 123),Z3759⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3935,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1163,(R u71 Z1988 71),(R u52 Z2865 52)⟩,⟨⟨Z490,Z4013,Z490,Z490⟩,Z1416,(R u48 Z2235 48),Z3319⟩,⟨⟨(R u71 Z726 71),Z4104,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,Z2394,Z3569⟩,⟨Z985,Z1804,(R u52 Z2665 52),Z3830⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3955,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1234 57),(R u48 Z2028 48),(R u57 Z3106 57)⟩,⟨⟨Z552,Z4032,Z552,Z552⟩,(R (R Z1477 u89 89) u125 125),(R Z2298 u41 41),Z3353⟩,⟨⟨(R u1 Z798 1),Z4126,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2439 48),Z3618⟩,⟨Z1037,Z1854,(R (R Z2748 u113 113) u125 125),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),(R u6 Z1918 6),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u1 Z373 1),(R Z3979 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1346 u59 59),(R Z2143 u58 58),Z3204⟩,⟨⟨(R u6 Z647 6),Z4058,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1506,Z2337,Z3430⟩,⟨⟨(R Z894 u114 114),Z4161,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u50 Z1707 50),(R u50 Z2547 50),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1132,Z1952,Z2829⟩,⟨⟨Z440,Z3997,Z440,Z440⟩,(R u32 Z1386 32),Z2214,Z3247⟩,⟨⟨(R u7 Z691 7),Z4078,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1539 32),(R Z2381 u112 112),Z3512⟩,⟨Z937,Z1773,(R u52 (R u50 Z2650 50) 52),Z3763⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3940,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1178 32),(R u71 Z1997 71),(R Z2883 u64 64)⟩,⟨⟨Z500,(R Z4017 u76 76),Z500,Z500⟩,Z1428,(R u48 Z2241 48),Z3324⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1578,Z2399,Z3575⟩,⟨(R Z1002 u116 116),Z1829,Z2704,Z3837⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3959,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1292 u58 58),(R (R Z2062 u112 112) u120 120),(R u57 Z3116 57)⟩,⟨⟨Z596,Z4037,Z596,Z596⟩,Z1481,(R u105 Z2303 105),Z3376⟩,⟨⟨Z814,Z4130,Z814,Z814⟩,(R u1 Z1644 1),(R u48 Z2450 48),Z3632⟩,⟨Z1048,(R Z1874 u5 5),Z2753,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1067 6),Z1884,Z2761⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3968,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1307,(R u121 (R u105 Z2100 105) 121),(R u57 Z3124 57)⟩,⟨⟨Z612,(R Z4044 u120 120),Z612,Z612⟩,Z1486,(R u105 Z2315 105),Z3385⟩,⟨⟨Z845,Z4137,Z845,Z845⟩,(R u1 Z1659 1),(R (R u48 Z2461 48) u64 64),Z3665⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3906,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),Z1926,Z2809⟩,⟨⟨(R u65 Z399 65),Z3984,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1372 u89 89) u123 123),Z2170,Z3211⟩,⟨⟨(R u70 Z664 70),Z4063,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,(R u48 Z2343 48),Z3437⟩,⟨⟨Z907,Z4166,Z907,Z907⟩,(R Z1742 u114 114),(R (R u50 Z2566 50) u58 58),Z3722⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,(R u71 Z1148 71),(R u7 Z1971 7),Z2846⟩,⟨⟨(R Z469 u76 76),Z4006,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u32 Z1392 32),Z2226,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4085,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1545,(R u48 Z2386 48),Z3530⟩,⟨Z948,Z1786,(R u52 Z2657 52),Z3803⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3946,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1220 57),(R u71 Z2004 71),Z3052⟩,⟨⟨(R Z522 u76 76),(R Z4023 u76 76),(R Z522 u76 76),(R Z522 u76 76)⟩,Z1450,(R (R Z2271 u76 76) u112 112),Z3333⟩,⟨⟨(R u48 Z752 48),Z4117,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1584 u96 96),Z2425,Z3593⟩,⟨Z1013,Z1843,Z2723,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),(R Z1900 u69 69),Z2768⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3972 u120 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2107 105) 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z625,Z4048,Z625,Z625⟩,Z1491,(R u48 Z2330 48),Z3412⟩,⟨⟨Z856,(R Z4154 u120 120),Z856,Z856⟩,(R u105 (R u65 Z1675 65) 105),(R u57 (R u50 Z2497 50) 57),Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1118 7),(R u70 Z1941 70),Z2815⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3988,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u32 Z1376 32),(R Z2195 u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1531 u96 96),Z2365,Z3445⟩,⟨Z924,Z1748,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3737⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3932 u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u7 Z1977 7),(R Z2855 u120 120)⟩,⟨⟨Z480,Z4010,Z480,Z480⟩,Z1403,(R u48 Z2230 48),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z709,Z4089,Z709,Z709⟩,Z1550,(R u48 Z2390 48),Z3564⟩,⟨(R u52 Z958 52),Z1799,(R u52 (R u50 Z2661 50) 52),Z3824⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3950,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1229 57),(R u48 Z2019 48),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z531,(R Z4029 u76 76),Z531,Z531⟩,Z1462,Z2280,Z3341⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z4121,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R u32 Z1598 32),(R Z2431 u112 112),Z3614⟩,⟨(R Z1027 u5 5),(R Z1850 u116 116),Z2730,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u6 Z1909 6),Z2788⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3976,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1322,(R (R Z2138 u41 41) u58 58),Z3198⟩,⟨⟨(R u6 Z638 6),Z4053,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1496 32),Z2334,Z3422⟩,⟨⟨Z873,(R Z4158 u120 120),Z873,Z873⟩,Z1693,(R u57 Z2506 57),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2821⟩,⟨⟨Z431,Z3994,Z431,Z431⟩,(R u32 Z1381 32),Z2203,(R Z3237 u59 59)⟩,⟨⟨Z682,Z4074,Z682,Z682⟩,(R u32 Z1536 32),(R Z2377 u112 112),Z3500⟩,⟨Z931,Z1760,(R (R Z2646 u113 113) u123 123),Z3760⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3936,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1168 32),(R u71 Z1991 71),(R u52 Z2866 52)⟩,⟨⟨Z493,Z4014,Z493,Z493⟩,(R (R Z1422 u76 76) u96 96),(R u48 Z2236 48),Z3320⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1573,Z2395,Z3570⟩,⟨Z991,(R u52 Z1805 52),(R u52 Z2666 52),Z3831⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3956,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1235 57),Z2034,(R u57 Z3110 57)⟩,⟨⟨Z553,Z4033,Z553,Z553⟩,(R Z1478 u125 125),(R Z2299 u41 41),Z3372⟩,⟨⟨(R u1 Z806 1),Z4127,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2442 48),Z3619⟩,⟨Z1039,Z1860,(R Z2750 u125 125),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),(R u6 Z1920 6),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u1 Z376 1),(R Z3980 u76 76),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1347 u59 59),(R u105 Z2144 105),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z648 6),(R Z4059 u120 120),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1512,Z2339,Z3432⟩,⟨⟨(R Z896 u114 114),(R Z4162 u120 120),(R Z896 u114 114),(R Z896 u114 114)⟩,(R u50 Z1710 50),(R u50 Z2548 50),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),Z1958,Z2831⟩,⟨⟨Z442,Z3998,Z442,Z442⟩,(R u32 Z1387 32),(R Z2221 u123 123),Z3257⟩,⟨⟨(R u7 Z694 7),Z4079,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1540 32),Z2382,Z3517⟩,⟨Z939,Z1775,(R u52 (R u50 Z2651 50) 52),Z3764⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3942,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1181 32),(R u71 Z1999 71),(R u57 Z2923 57)⟩,⟨⟨Z512,(R Z4018 u76 76),Z512,Z512⟩,Z1431,(R u48 Z2242 48),Z3325⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1579,Z2401,Z3578⟩,⟨(R Z1003 u116 116),Z1830,Z2712,Z3840⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3960,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1293 u58 58),(R (R Z2063 u112 112) u120 120),(R u57 Z3117 57)⟩,⟨⟨Z599,Z4038,Z599,Z599⟩,(R u32 Z1482 32),Z2306,Z3378⟩,⟨⟨(R u65 Z821 65),Z4131,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),(R (R u48 Z2456 48) u64 64),Z3644⟩,⟨(R Z1051 u69 69),(R Z1875 u5 5),(R u50 Z2754 50),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1069 6),Z1886,(R u50 Z2764 50)⟩,⟨⟨Z315,Z3969,Z315,Z315⟩,Z1309,(R u121 (R u105 Z2102 105) 121),Z3158⟩,⟨⟨Z616,Z4045,Z616,Z616⟩,Z1487,(R u105 Z2320 105),Z3386⟩,⟨⟨Z846,Z4138,Z846,Z846⟩,(R Z1661 u41 41),(R u57 (R u50 Z2490 50) 57),Z3666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1110,(R u70 Z1935 70),Z2810⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3985,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1373 u123 123),(R (R Z2191 u41 41) u59 59),Z3225⟩,⟨⟨(R u70 Z667 70),Z4065,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,(R u48 Z2345 48),Z3439⟩,⟨⟨Z913,Z4167,Z913,Z913⟩,(R Z1743 u114 114),Z2594,Z3724⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3929,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1150 71),(R u7 Z1973 7),Z2847⟩,⟨⟨Z474,(R Z4007 u120 120),Z474,Z474⟩,(R u32 Z1393 32),Z2227,Z3291⟩,⟨⟨(R u7 Z703 7),(R Z4086 u120 120),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1546,(R u48 Z2387 48),Z3540⟩,⟨Z949,Z1789,(R u52 (R u50 Z2658 50) 52),Z3805⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3947,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),Z2005,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z524 u76 76),(R Z4026 u76 76),(R Z524 u76 76),(R Z524 u76 76)⟩,Z1451,(R (R Z2272 u76 76) u112 112),Z3335⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4118,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1585 u96 96),Z2427,Z3596⟩,⟨Z1019,(R Z1846 u116 116),Z2724,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1077 6),(R Z1901 u69 69),(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3973,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2109 105) 121),(R Z3182 u64 64)⟩,⟨⟨(R Z627 u69 69),Z4049,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1492 32),(R u48 Z2331 48),Z3413⟩,⟨⟨(R u50 Z860 50),Z4155,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u65 Z1679 65),(R u57 Z2499 57),Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3911,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1120 7),(R u70 Z1944 70),Z2817⟩,⟨⟨Z421,Z3991,Z421,Z421⟩,Z1378,(R (R Z2196 u41 41) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4071,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1533 u96 96),Z2372,Z3446⟩,⟨Z926,Z1751,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3933,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R Z2856 u120 120)⟩,⟨⟨Z481,Z4011,Z481,Z481⟩,Z1405,Z2233,Z3317⟩,⟨⟨(R u71 Z720 71),Z4102,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1553,(R u48 Z2392 48),Z3566⟩,⟨Z972,Z1800,(R u52 (R u50 Z2662 50) 52),Z3825⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3951,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1231 57),(R u48 Z2022 48),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z550,(R Z4030 u76 76),Z550,Z550⟩,Z1468,Z2291,Z3351⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,(R (R u32 Z1609 32) u64 64),(R Z2433 u112 112),Z3615⟩,⟨(R Z1029 u5 5),(R Z1851 u116 116),Z2736,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3977,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1344 u59 59),(R (R Z2140 u41 41) u58 58),Z3199⟩,⟨⟨(R u6 Z642 6),Z4054,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1497 32),Z2335,Z3424⟩,⟨⟨Z876,Z4159,Z876,Z876⟩,Z1698,(R u52 (R u50 Z2542 50) 52),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2823⟩,⟨⟨Z433,Z3995,Z433,Z433⟩,(R u32 Z1382 32),(R u105 Z2207 105),Z3245⟩,⟨⟨Z686,Z4075,Z686,Z686⟩,(R u32 Z1537 32),(R Z2378 u112 112),Z3501⟩,⟨Z933,Z1763,(R u52 (R u50 Z2648 50) 52),Z3761⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3937,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1172 32),(R u71 Z1993 71),Z2869⟩,⟨⟨Z495,(R Z4015 u76 76),Z495,Z495⟩,(R (R Z1426 u76 76) u96 96),Z2238,Z3321⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,Z2396,Z3572⟩,⟨(R Z1000 u116 116),(R u52 Z1809 52),Z2700,Z3833⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3957,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1269,Z2038,(R u57 Z3111 57)⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),(R Z2301 u41 41),Z3373⟩,⟨⟨(R u1 Z808 1),(R Z4128 u120 120),(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2444 48),Z3620⟩,⟨Z1041,Z1866,(R (R Z2751 u113 113) u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3903 u76 76),Z35,Z35⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2806⟩,⟨⟨(R u1 Z379 1),Z3981,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1353,(R u105 Z2147 105),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4060,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1513,(R u48 Z2340 48),Z3433⟩,⟨⟨(R Z897 u114 114),(R Z4163 u120 120),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1715,(R u50 Z2551 50),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R u7 Z1962 7),Z2843⟩,⟨⟨Z443,Z4003,Z443,Z443⟩,(R u32 Z1388 32),Z2223,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4080,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1541 32),(R u48 Z2383 48),Z3519⟩,⟨Z942,Z1778,(R u52 Z2652 52),Z3775⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3943 u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1186,(R u71 Z2000 71),(R u57 Z2925 57)⟩,⟨⟨Z516,(R Z4020 u76 76),Z516,Z516⟩,Z1434,Z2252,Z3327⟩,⟨⟨(R u32 Z745 32),Z4112,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1581 u96 96),Z2420,Z3579⟩,⟨Z1004,Z1832,Z2713,Z3841⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3961,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1294 u58 58),(R u121 (R u105 Z2093 105) 121),(R u57 Z3118 57)⟩,⟨⟨(R Z601 u5 5),Z4039,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1483 32),(R u105 Z2307 105),Z3380⟩,⟨⟨(R u65 Z824 65),Z4134,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1650 1),(R (R u48 Z2458 48) u64 64),Z3645⟩,⟨(R Z1053 u69 69),Z1880,Z2755,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1071 6),Z1892,(R u50 Z2765 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3970,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1312,(R u121 (R u105 Z2104 105) 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,Z1488,(R Z2326 u125 125),Z3388⟩,⟨⟨Z847,Z4139,Z847,Z847⟩,(R u65 Z1670 65),(R u57 (R u50 Z2493 50) 57),Z3672⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1113 7),(R u70 Z1938 70),Z2811⟩,⟨⟨(R u65 Z405 65),Z3986,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2193 u41 41) u59 59),Z3231⟩,⟨⟨(R u70 Z668 70),Z4066,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,Z2361,Z3441⟩,⟨Z916,(R Z1744 u114 114),Z2606,Z3733⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3930,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2849⟩,⟨⟨Z477,(R Z4008 u120 120),Z477,Z477⟩,(R u32 Z1394 32),(R u48 Z2228 48),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u7 Z704 7),Z4087,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1547,(R u48 Z2388 48),Z3545⟩,⟨Z951,Z1794,(R u52 (R u50 Z2659 50) 52),Z3806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3948,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1225 57),Z2011,Z3097⟩,⟨⟨Z528,(R Z4027 u76 76),Z528,Z528⟩,Z1453,Z2276,Z3337⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4119 u120 120),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1589 32),(R Z2429 u112 112),Z3598⟩,⟨Z1022,(R Z1848 u116 116),Z2725,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1079,(R Z1904 u69 69),(R u50 Z2771 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3974,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1320 u89 89) u122 122),(R u105 Z2112 105),(R Z3183 u58 58)⟩,⟨⟨(R Z628 u69 69),Z4051,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1493 32),(R u48 Z2332 48),Z3415⟩,⟨⟨(R u50 Z863 50),Z4156,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u105 (R u65 Z1681 65) 105),(R u57 Z2502 57),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3912,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1122 7),(R u70 Z1946 70),Z2819⟩,⟨⟨Z424,Z3992,Z424,Z424⟩,Z1379,(R u105 Z2198 105),(R Z3235 u64 64)⟩,⟨⟨(R u70 Z677 70),Z4072,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2374,Z3462⟩,⟨Z928,Z1754,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3758⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3934,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1158,Z1979,(R Z2857 u120 120)⟩,⟨⟨Z484,Z4012,Z484,Z484⟩,Z1410,(R u48 Z2234 48),Z3318⟩,⟨⟨(R u71 Z723 71),Z4103,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1571,Z2393,Z3568⟩,⟨Z979,Z1801,(R u52 (R u50 Z2663 50) 52),Z3829⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3952,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1232 57),(R u48 Z2025 48),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z551,(R Z4031 u76 76),Z551,Z551⟩,(R (R Z1476 u89 89) u125 125),(R Z2297 u41 41),Z3352⟩,⟨⟨(R u1 Z795 1),Z4123,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2436 48),Z3616⟩,⟨Z1035,Z1852,(R (R Z2747 u113 113) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),(R u6 Z1914 6),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u1 Z370 1),Z3978,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1345 u59 59),(R (R Z2141 u41 41) u58 58),Z3200⟩,⟨⟨(R u6 Z644 6),Z4057,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,Z2336,Z3427⟩,⟨⟨Z882,Z4160,Z882,Z882⟩,(R u50 Z1701 50),(R u52 (R u50 Z2545 50) 52),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z2824⟩,⟨⟨Z437,Z3996,Z437,Z437⟩,Z1385,(R u105 Z2209 105),Z3246⟩,⟨⟨(R u7 Z688 7),Z4076,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1538 32),(R Z2379 u112 112),Z3505⟩,⟨Z935,Z1769,(R u52 (R u50 Z2649 50) 52),Z3762⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3938,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1174 32),(R u71 Z1994 71),(R u52 Z2878 52)⟩,⟨⟨Z496,(R Z4016 u76 76),Z496,Z496⟩,(R (R Z1427 u76 76) u96 96),Z2239,Z3323⟩,⟨⟨(R u71 Z730 71),(R Z4109 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1576,Z2398,Z3574⟩,⟨(R Z1001 u116 116),Z1827,Z2703,Z3835⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3958,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1291 u58 58),(R (R Z2061 u112 112) u120 120),(R u57 Z3112 57)⟩,⟨⟨Z590,Z4036,Z590,Z590⟩,(R (R Z1480 u89 89) u125 125),(R Z2302 u41 41),Z3375⟩,⟨⟨(R u1 Z809 1),Z4129,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1640,(R u48 Z2448 48),Z3623⟩,⟨Z1045,Z1869,(R (R Z2752 u113 113) u125 125),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3904 u76 76),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R u6 Z1923 6),Z2807⟩,⟨⟨(R u1 Z382 1),Z3982,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1370 u89 89) u123 123),(R u105 Z2150 105),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1514,(R u48 Z2341 48),Z3434⟩,⟨⟨Z898,(R Z4164 u120 120),Z898,Z898⟩,Z1720,(R u52 (R u50 Z2553 50) 52),Z3718⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z2844⟩,⟨⟨Z457,Z4004,Z457,Z457⟩,Z1389,(R u48 Z2224 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1543 32),(R u48 Z2384 48),Z3522⟩,⟨Z945,Z1780,(R u52 Z2653 52),Z3778⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3944 u76 76),(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨Z519,(R Z4021 u76 76),Z519,Z519⟩,Z1438,Z2257,Z3328⟩,⟨⟨(R u48 Z746 48),Z4113,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1582 u96 96),Z2422,Z3589⟩,⟨Z1008,Z1834,Z2721,Z3854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3962,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1295 u58 58),(R u121 (R u105 Z2096 105) 121),(R u57 Z3122 57)⟩,⟨⟨(R Z602 u5 5),Z4042,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1484 32),(R u105 Z2309 105),Z3382⟩,⟨⟨(R u65 Z830 65),Z4135,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),(R (R u48 Z2459 48) u64 64),Z3651⟩,⟨(R Z1054 u69 69),Z1881,Z2757,Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
