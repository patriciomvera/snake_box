import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157382692916) (lf 57349) (lf 57349)) (lf 91880723694654925561987088) (lf 5704933395) (lf 8523833435)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819341499) (lf 16980353243) (lf 3195139)) (node (lf 15101075617) (lf 141300197744817) (lf 495453140528414790) (lf 3211591)) (node (lf 483375) (lf 1679555) (lf 1144045712696787118) (lf 11274616856))) (node (node (node (lf 10000343173) (lf 12885819456) (lf 10000343173) (lf 10000343173)) (lf 3557187603) (lf 121510599237781) (lf 68727664771132)) (node (node (lf 10182981059645083369476) (lf 17046683760) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 139101174472891) (lf 69825498701911) (lf 3326229)) (node (lf 29139809902597) (lf 811075) (lf 66527500754985) (lf 3178845)) (node (lf 3288703013) (lf 14027432133) (lf 811059) (lf 11275624488))) (node (node (node (lf 22541666164743) (lf 917571) (lf 22541666164743) (lf 22541666164743)) (lf 101716973625493) (lf 16711885013) (lf 69827243532351)) (node (lf 10403094669) (lf 69823350956091) (lf 53332689952801) (lf 3227943)) (node (lf 56628003282983) (lf 14295801989) (lf 1007723) (lf 3244397)) (node (lf 3288719399) (lf 7449862223) (lf 1859763) (lf 15436374118))) (node (node (node (lf 1216014781417381894) (lf 139652204838996) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 16711622837) (lf 53332555817045) (lf 141304359002337)) (node (lf 1826971) (lf 17114325179) (lf 13060772241828601151522) (lf 3178813)) (node (lf 468400752277356552) (lf 15638143173) (lf 1135037413930401964) (lf 92368640737296)) (node (lf 8781505959783715618958) (lf 62128917192781) (lf 17114783975) (lf 13087604776)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080513076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318524493969) (lf 14698586323) (lf 16980599003)) (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 35738222026805) (lf 139103322218701) (lf 3293443)) (node (lf 123708011454609) (lf 141300197695665) (lf 131407277777063) (lf 3342663)) (node (lf 10994736881380318609442) (lf 1794255) (lf 62129856716849) (lf 1597464))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 1532083) (lf 8117540287063797563540) (lf 141304224768221)) (node (lf 117110136283269) (lf 106115557138605) (lf 12913153249393756520526) (lf 3326235)) (node (lf 99517413531813) (lf 1859779) (lf 15638257833) (lf 3211615)) (node (lf 7315234853) (lf 15906480325) (lf 2056437) (lf 12886237248))) (node (node (node (lf 9740061023700435124228) (lf 16912449603) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 9002857885867424759956) (lf 6376104027) (lf 69827176415294)) (node (lf 14832378005) (lf 1432213955031851054) (lf 53332622835744) (lf 3195179)) (node (lf 10847144907794593103878) (lf 12027736550504854511682) (lf 2056427) (lf 3211631)) (node (lf 7449468967) (lf 14966989007) (lf 2040053) (lf 1925283))) (node (node (node (lf 13892722831) (lf 1925206) (lf 13892722831) (lf 13892722831)) (lf 106115288703145) (lf 68725987057749) (lf 141304358772929)) (node (lf 1318945) (lf 2089151) (lf 15637979301) (lf 3326269)) (node (lf 101716705222821) (lf 972891882010476680) (lf 62129856897071) (lf 116557896908816)) (node (lf 62125695688745) (lf 12396716465226540220432) (lf 141303956299993) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 106114751766673) (lf 50583239802948) (lf 16846119099)) (node (node (lf 46730922074131) (lf 16643981419) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311925) (lf 14832804045) (lf 3211529)) (node (lf 417827) (lf 9445602264933595545760) (lf 9076870068535266394310) (lf 3260747)) (node (lf 1925293) (lf 1053962173398220994) (lf 508967238281003056) (lf 15435874328))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 29140480991253) (lf 9003002018649834291348) (lf 139104127525053)) (node (lf 1677885448) (lf 139101174472877) (lf 140202833862863) (lf 3178789)) (node (lf 12148088997) (lf 1679557) (lf 2040041) (lf 3318163)) (node (lf 15906250925) (lf 8707854109071898083468) (lf 2056439) (lf 1597603))) (node (node (node (lf 11342585993) (lf 14227783764) (lf 11342585993) (lf 11342585993)) (lf 12416606375) (lf 8255168603) (lf 141304358887615)) (node (lf 990895282853200020) (lf 140200686117051) (lf 141302345474257) (lf 3326251)) (node (lf 15503581351) (lf 126457663250626) (lf 62129722466349) (lf 3342703)) (node (lf 12819243183) (lf 13893165199) (lf 16980549845) (lf 16644333688))) (node (node (node (lf 44532435656713) (lf 17046683734) (lf 44532435656713) (lf 44532435656713)) (lf 1116998273120764072) (lf 12839492374438441861204) (lf 141303956119745)) (node (lf 53330676293649) (lf 35738356260897) (lf 1062977070576468132) (lf 3326271)) (node (lf 8560118005452542083208) (lf 1044953874766004360) (lf 69826438291503) (lf 9664552976)) (node (lf 26941055115281) (lf 15101206733) (lf 9445854497302812229816) (lf 136350717116456)))) (node (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (lf 864788446912512144) (lf 119311307530437) (lf 68727731888189)) (node (node (lf 46732801155093) (lf 17046683755) (lf 46732801155093) (lf 46732801155093)) (lf 11658900736126696767532) (lf 1826911) (lf 3211535)) (node (lf 1466531) (lf 1597507) (lf 9076870067985174806694) (lf 3211601)) (node (lf 1532067) (lf 7315529805) (lf 1007715) (lf 16643981336))) (node (node (node (lf 4765048839) (lf 876611) (lf 4765048839) (lf 4765048839)) (lf 29140413874196) (lf 5839142982) (lf 9445872513899808129212)) (node (lf 155037179789339) (lf 16980091061) (lf 17114587343) (lf 3309861)) (node (lf 11611185285) (lf 1613957) (lf 1925227) (lf 3309923)) (node (lf 15906349229) (lf 7449747535) (lf 2056419) (lf 1335382))) (node (node (node (lf 13758505101) (lf 15772319828) (lf 13758505101) (lf 13758505101)) (lf 1515687) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 1564833) (lf 12953575599) (lf 9445746397716005126304) (lf 3227955)) (node (lf 57727112224777) (lf 15638143175) (lf 16980484301) (lf 3342715)) (node (lf 11745419407) (lf 1712209) (lf 16443416757) (lf 17046986878))) (node (node (node (lf 2951695242168969035784) (lf 15033303136) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4094124059) (lf 139103322218715) (lf 1157564758855778496)) (node (lf 1581217) (lf 35738289143840) (lf 1892455) (lf 3260741)) (node (lf 368675) (lf 745551) (lf 140203773452463) (lf 138548129792016)) (node (lf 35737416572945) (lf 1008921229322190992) (lf 2056315) (lf 12080144436))))) (node (node (node (node (node (lf 155653) (lf 126455917625396) (lf 155653) (lf 155653)) (lf 91882494582086001678942224) (lf 6107619411) (lf 8523833403)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685107355) (lf 123709890928845) (lf 3227907)) (node (lf 12953329809) (lf 106115557171377) (lf 495453140528414758) (lf 3227975)) (node (lf 876591) (lf 1794253) (lf 62129856946281) (lf 12080021528))) (node (node (node (lf 11074084997) (lf 136352327729216) (lf 11074084997) (lf 11074084997)) (lf 11289668610479358230546) (lf 134704738771093) (lf 563017030879117372)) (node (node (lf 12147925125) (lf 138555109113976) (lf 12147925125) (lf 12147925125)) (lf 12685107381) (lf 69825498701903) (lf 3162395)) (node (lf 29140078338053) (lf 1614019) (lf 66528037642281) (lf 3277149)) (node (lf 4094042157) (lf 14832771277) (lf 679987) (lf 12080021539))) (node (node (node (lf 22541666164741) (lf 1597552) (lf 22541666164741) (lf 22541666164741)) (lf 103915996881045) (lf 16711950553) (lf 69826438225983)) (node (lf 14832328845) (lf 69823350956079) (lf 53332555735073) (lf 3309863)) (node (lf 56627600613383) (lf 1630279) (lf 1941739) (lf 3260781)) (node (lf 4228259887) (lf 7449731087) (lf 1728691) (lf 876579))) (node (node (node (lf 1216014783430656015) (lf 15033172054) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12953526441) (lf 68725987057755) (lf 141304359002305)) (node (lf 14966546575) (lf 17114325179) (lf 1892579) (lf 3244349)) (node (lf 97318121824421) (lf 15638143185) (lf 1957999) (lf 98965710602256)) (node (lf 1450033) (lf 53331750395921) (lf 2089207) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 136351522422836) (lf 1335429) (lf 1335429)) (lf 106114751783057) (lf 119860996235458) (lf 16980598971)) (node (node (lf 369322658980069395) (lf 139653412798566) (lf 369322658980069395) (lf 369322658980069395)) (lf 68723839311931) (lf 15101305037) (lf 3326211)) (node (lf 1335331) (lf 141300197630113) (lf 128108608413863) (lf 3162443)) (node (lf 1433773) (lf 1925327) (lf 62129722499121) (lf 14227767320))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 1482805) (lf 9003002018649834406036) (lf 141304224653533)) (node (lf 116560313360516) (lf 12953559221) (lf 12913288357932669026382) (lf 3178785)) (node (lf 95119098552453) (lf 1613893) (lf 16712016103) (lf 3244383)) (node (lf 7315365933) (lf 13758931085) (lf 2007267) (lf 548899))) (node (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 9002839869819446395028) (lf 6241869907) (lf 69826371108926)) (node (lf 14832607381) (lf 1432213954964701230) (lf 53332488618016) (lf 3244331)) (node (lf 11745435815) (lf 12027664488512300269574) (lf 1941613) (lf 3244399)) (node (lf 7449600047) (lf 16040730831) (lf 16712114389) (lf 917539))) (node (node (node (lf 13892968591) (lf 917590) (lf 13892968591) (lf 13892968591)) (lf 136902151184565) (lf 68725987057741) (lf 141304224751841)) (node (lf 35736342700049) (lf 17114325167) (lf 15906414757) (lf 3162431)) (node (lf 6789194545579406164104) (lf 1044949476048404616) (lf 69826572574799) (lf 9664380944)) (node (lf 62126769446959) (lf 15101206735) (lf 141303956283577) (lf 11275165736)))) (node (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (lf 106114751733905) (lf 50583239802900) (lf 9372081034554964132026)) (node (node (lf 46732801122323) (lf 16644923512) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311917) (lf 16980353237) (lf 3293449)) (node (lf 811043) (lf 9445602264933595480224) (lf 9076870068535266394278) (lf 3293515)) (node (lf 1433763) (lf 1679437) (lf 508967238280806448) (lf 876568))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33538661720085) (lf 52232641470535) (lf 9445872513900345131228)) (node (lf 2147688456) (lf 16980123837) (lf 15101321423) (lf 3195173)) (node (lf 11342749829) (lf 13758931077) (lf 16712016041) (lf 3342687)) (node (lf 12684992677) (lf 1695823) (lf 2023651) (lf 14227767331))) (node (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (lf 1515699) (lf 4501428942933745877018) (lf 9445881521099734106334)) (node (lf 990895282853200012) (lf 12953575599) (lf 9445746397716005191888) (lf 3178801)) (node (lf 1035923583082487970) (lf 14564253893) (lf 13429788193594314407980) (lf 3252619)) (node (lf 11879702671) (lf 16040845519) (lf 16980549813) (lf 16912449571))) (node (node (node (lf 44533509529617) (lf 126458870415456) (lf 44533509529617) (lf 44533509529617)) (lf 1531963) (lf 12839492374438441861196) (lf 1157564759124410592)) (node (lf 1297089471455625232) (lf 35738356162593) (lf 1099005867595432100) (lf 3350935)) (node (lf 8560118009301034123400) (lf 647245) (lf 110620845065368920025317422) (lf 15771762704)) (node (lf 62125695672361) (lf 14027432081) (lf 9187586568371679461560) (lf 138549740404776)))) (node (node (node (node (lf 2483200005) (lf 126456722931776) (lf 2483200005) (lf 2483200005)) (lf 864788446778294416) (lf 119311307530389) (lf 68726792364093)) (node (node (lf 46732801122309) (lf 17047576702) (lf 46732801122309) (lf 46732801122309)) (lf 11658900734477227950124) (lf 53332690034775) (lf 3178773)) (node (lf 1859747) (lf 565315) (lf 1908841) (lf 3244369)) (node (lf 1925307) (lf 6241755205) (lf 1007699) (lf 16912449560))) (node (node (node (lf 315272865576452103) (lf 1925187) (lf 315272865576452103) (lf 315272865576452103)) (lf 32988905898004) (lf 6308945990) (lf 9335178535360133824700)) (node (lf 1532059) (lf 16980091053) (lf 1843297) (lf 3326245)) (node (lf 12148056197) (lf 14295867589) (lf 893035) (lf 3342691)) (node (lf 15906218125) (lf 6375989319) (lf 2056403) (lf 15033172003))) (node (node (node (lf 13758472325) (lf 14227996756) (lf 13758472325) (lf 13758472325)) (lf 1107989974287270054) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 1826977) (lf 140200686117039) (lf 9445746397715736690848) (lf 3277107)) (node (lf 468400752277372964) (lf 14564253833) (lf 16980484269) (lf 9663873040)) (node (lf 16040452263) (lf 62128917192783) (lf 17114800375) (lf 98967321215016))) (node (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8254890043) (lf 15101305051) (lf 1157563659344150720)) (node (lf 1843361) (lf 35738289045536) (lf 61029808365639) (lf 3293509)) (node (lf 483373) (lf 876635) (lf 131407143362735) (lf 139647641436176)) (node (lf 62126769446953) (lf 1728595) (lf 8523849851) (lf 13087703092))))) (node (node (node (node (node (lf 548869) (lf 12080472116) (lf 548869) (lf 548869)) (lf 91882494649641645491191824) (lf 5839151123) (lf 114248139091603012690067514)) (node (node (lf 7674638256168252833928) (lf 15435956326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224227824150620029082) (lf 139103322218709) (lf 3252619)) (node (lf 15100813457) (lf 141300197728433) (lf 468430992672604198) (lf 3260743)) (node (lf 483363) (lf 1925325) (lf 62129856946257) (lf 12885426200))) (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 1482931) (lf 134705007206549) (lf 68726725247036)) (node (node (lf 14295408773) (lf 139654620758136) (lf 14295408773) (lf 14295408773)) (lf 139100906021045) (lf 69825364451415) (lf 3277083)) (node (lf 10773096719422698307588) (lf 1630403) (lf 16712016103) (lf 3293533)) (node (lf 7315267629) (lf 15906513101) (lf 67076786634802) (lf 12080930868))) (node (node (node (lf 22541666230281) (lf 16643981379) (lf 22541666230281) (lf 22541666230281)) (lf 6936804533563976614036) (lf 136354476007636) (lf 69827176546398)) (node (lf 14832607387) (lf 1432179870104240174) (lf 53332622934096) (lf 3326247)) (node (lf 10846892702916925472774) (lf 56630687948871) (lf 1958123) (lf 3309933)) (node (lf 7449485359) (lf 4058707078566841466894) (lf 9224480056518695862450) (lf 1925155))) (node (node (node (lf 1216014783430647814) (lf 15435874390) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16711688377) (lf 68725718605909) (lf 141304358969569)) (node (lf 1826959) (lf 1564847) (lf 15906709701) (lf 3277117)) (node (lf 128104447402149) (lf 15638143113) (lf 69826572574823) (lf 105562780467216)) (node (lf 35737416622121) (lf 62128917192721) (lf 2023655) (lf 11274993704)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 106114751766697) (lf 1744981) (lf 17114816731)) (node (node (lf 1220629) (lf 917611) (lf 1220629) (lf 1220629)) (lf 68723570860085) (lf 16980386013) (lf 3350935)) (node (lf 303139) (lf 7121298999747529801888) (lf 127008828350631) (lf 3195211)) (node (lf 1417379) (lf 1794243) (lf 62129454063665) (lf 704536))) (node (node (node (lf 11074183301) (lf 704579) (lf 11074183301) (lf 11074183301)) (lf 33538661834789) (lf 9002984002601856041108) (lf 141304224653501)) (node (lf 18143619751945) (lf 139101174472885) (lf 140202833862875) (lf 3293473)) (node (lf 11611218085) (lf 1459208065340948484) (lf 136904835915945) (lf 3277151)) (node (lf 11879686309) (lf 15906611405) (lf 2007251) (lf 1597475))) (node (node (node (lf 9731907717) (lf 17046683715) (lf 9731907717) (lf 9731907717)) (lf 9002857884217955877012) (lf 8255152219) (lf 141304358985967)) (node (lf 846764701211852940) (lf 12953575611) (lf 141302345490653) (lf 3260715)) (node (lf 127005338443943) (lf 12027736546106338197510) (lf 68727060930637) (lf 3285391)) (node (lf 4058562945784431820814) (lf 14966972615) (lf 16712114357) (lf 1335408))) (node (node (node (lf 113261375783055) (lf 16643981398) (lf 113261375783055) (lf 113261375783055)) (lf 136901614280873) (lf 68725718556749) (lf 141304224751809)) (node (lf 53328528744465) (lf 1581121) (lf 1099008067021586628) (lf 3211583)) (node (lf 8560118009301034123428) (lf 1044953874094915720) (lf 69826572574767) (lf 123154966773776)) (node (lf 62125695688721) (lf 14027448465) (lf 9445854497302812360920) (lf 15771959336)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 864788446912544936) (lf 46734747664404) (lf 2072701)) (node (node (lf 29138736029701) (lf 16912449643) (lf 29138736029701) (lf 29138736029701)) (lf 68723570810925) (lf 16980353229) (lf 3326217)) (node (lf 1351843) (lf 9445602264933327044768) (lf 9076843046387410583718) (lf 3342667)) (node (lf 1532079) (lf 5436448837) (lf 508967238012370992) (lf 1925144))) (node (node (node (lf 2617319431) (lf 15435874371) (lf 2617319431) (lf 2617319431)) (lf 32988906012708) (lf 51682885648454) (lf 9445872513900345131196)) (node (lf 17593863929864) (lf 12685058221) (lf 17114603743) (lf 3227941)) (node (lf 99517413499013) (lf 1745093) (lf 1908905) (lf 3162467)) (node (lf 11611185293) (lf 5436465223) (lf 2023635) (lf 14228414548))) (node (node (node (lf 9731940485) (lf 126458065109076) (lf 9731940485) (lf 9731940485)) (lf 12819308711) (lf 14967087323) (lf 9445881521099734106302)) (node (lf 990895282853150860) (lf 1581247) (lf 8302034753247350751392) (lf 3211569)) (node (lf 1384489) (lf 13356277897) (lf 13429734148749316948012) (lf 3187075)) (node (lf 16040468655) (lf 16040714383) (lf 2007253) (lf 16912769148))) (node (node (node (lf 2951623176328392572936) (lf 15033262176) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228358203) (lf 12839492372788973043788) (lf 1157564759124410560)) (node (lf 1297089473536073744) (lf 35738221944865) (lf 1099008066618687652) (lf 3178821)) (node (lf 8560118009301034107016) (lf 745549) (lf 110621361578709332567638062) (lf 9664593936)) (node (lf 35737416605713) (lf 123709085556881) (lf 9445854497302006923448) (lf 139649252048936)))) (node (node (node (node (lf 4630683653) (lf 12885778496) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 117112149942421) (lf 68727664902236)) (node (node (lf 10182836929063844724740) (lf 16643981424) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 106115557187765) (lf 69825498701915) (lf 3277077)) (node (lf 1351717) (lf 581699) (lf 66528037642343) (lf 3293521)) (node (lf 1053944579064430754) (lf 7315497029) (lf 1007667) (lf 17046683672))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 101716973740197) (lf 15101272277) (lf 9445872510601273245884)) (node (lf 1794203) (lf 9298023808194401697964) (lf 53332690051153) (lf 3162407)) (node (lf 6641602578041397330052) (lf 117111747289221) (lf 909419) (lf 3178861)) (node (lf 8707709976289488437388) (lf 7449731143) (lf 2056371) (lf 15033720928))) (node (node (node (lf 13758734477) (lf 136353669906516) (lf 13758734477) (lf 13758734477)) (lf 12953526453) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 1269903) (lf 17114341567) (lf 9445746396616225063072) (lf 3309875)) (node (lf 468396903785332744) (lf 15637995657) (lf 15906480301) (lf 9663963152)) (node (lf 16040583343) (lf 53331750412305) (lf 16712130791) (lf 105564391079976))) (node (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228341811) (lf 139103053766869) (lf 3162371)) (node (lf 12953329809) (lf 35738154827808) (lf 56631493189671) (lf 3342661)) (node (lf 876589) (lf 12175328519692063703106) (lf 140203773255855) (lf 286744)) (node (lf 62125695639569) (lf 5839167571) (lf 8389615707) (lf 116560312827956))))) (node (node (node (node (node (lf 155655) (lf 15772057652) (lf 155655) (lf 155655)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 17114833147)) (node (node (lf 1812111379) (lf 136354877866086) (lf 1812111379) (lf 1812111379)) (lf 1548349) (lf 15101305045) (lf 3260675)) (node (lf 15101075617) (lf 106115288670369) (lf 495453140528185382) (lf 3293511)) (node (lf 876603) (lf 1695939) (lf 62129856946225) (lf 548888))) (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (lf 12550840499) (lf 9003002018649834406084) (lf 141304224768237)) (node (node (lf 14295670933) (lf 139654889193596) (lf 14295670933) (lf 14295670933)) (lf 16980091067) (lf 69825364418639) (lf 3293467)) (node (lf 10773132750418740527108) (lf 1728707) (lf 1908967) (lf 3342685)) (node (lf 4094009381) (lf 14832738501) (lf 2023669) (lf 12885426211))) (node (node (node (lf 9739988966106397196292) (lf 16644595832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 9002857885867424759972) (lf 1794139) (lf 69827176546366)) (node (lf 12684894357) (lf 1432213955031851066) (lf 53332622934048) (lf 3162411)) (node (lf 10847144907794660253730) (lf 56630687883271) (lf 1925347) (lf 3342701)) (node (lf 4228243495) (lf 14027448519) (lf 16980582645) (lf 1335403))) (node (node (node (lf 11745239183) (lf 876630) (lf 11745239183) (lf 11745239183)) (lf 16711622825) (lf 53332555767885) (lf 141304358969537)) (node (lf 999903581619568782) (lf 17114325167) (lf 15906709669) (lf 3309885)) (node (lf 128104984289447) (lf 1044953874766020804) (lf 62129856897103) (lf 13087408144)) (node (lf 26941189333009) (lf 12396644407632502292496) (lf 2039929) (lf 123156577386536)))) (node (node (node (node (lf 13020446852) (lf 139650057355316) (lf 13020446852) (lf 13020446852)) (lf 97318390276241) (lf 51132995510293) (lf 17114816699)) (node (node (lf 29138736029715) (lf 1925232) (lf 29138736029715) (lf 29138736029715)) (lf 35738221977645) (lf 139103053717709) (lf 3178761)) (node (lf 319523) (lf 9445602264933595545776) (lf 131407143297191) (lf 3244363)) (node (lf 1532077) (lf 1925339) (lf 508967238281003088) (lf 15033171992))) (node (node (node (lf 13221666949) (lf 1597526) (lf 13221666949) (lf 13221666949)) (lf 33538661834773) (lf 9003002017000365523092) (lf 141304224522429)) (node (lf 2147688468) (lf 12953559213) (lf 15101321435) (lf 3326241)) (node (lf 99517145063557) (lf 14295867589) (lf 15638257833) (lf 3293535)) (node (lf 12685025453) (lf 15906480269) (lf 2007219) (lf 1335363))) (node (node (node (lf 11342520453) (lf 17047249022) (lf 11342520453) (lf 11342520453)) (lf 9002857885867424645268) (lf 6376087635) (lf 141304358887647)) (node (lf 990879889287708812) (lf 12953575611) (lf 141302345474265) (lf 3309867)) (node (lf 15503532199) (lf 15503843527) (lf 68727060930605) (lf 3309935)) (node (lf 11879702695) (lf 16040714439) (lf 2072821) (lf 16643981347))) (node (node (node (lf 1187857) (lf 16912449622) (lf 1187857) (lf 1187857)) (lf 136902151184553) (lf 12839366271999406669900) (lf 141304224555201)) (node (lf 53330676293657) (lf 35738356260913) (lf 1099008067021586596) (lf 3277119)) (node (lf 8560081976655523119240) (lf 1044953874766020744) (lf 69826438291535) (lf 126453501706256)) (node (lf 35737416605737) (lf 123709085573265) (lf 9445854497302812360888) (lf 11275206696)))) (node (node (node (node (lf 4630585349) (lf 12885606464) (lf 4630585349) (lf 4630585349)) (lf 797232803100295312) (lf 50583239688212) (lf 68727732019261)) (node (node (lf 46730922074117) (lf 16913358972) (lf 46730922074117) (lf 46730922074117)) (lf 11658630518499585720364) (lf 9298167940976811344076) (lf 3162383)) (node (lf 1368227) (lf 9445602263833815416992) (lf 9076870068535266164902) (lf 3178833)) (node (lf 1925295) (lf 6241787981) (lf 508966138500743216) (lf 917528))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 32988906012692) (lf 6308946002) (lf 9445872513900345000124)) (node (lf 155035032051730) (lf 139100905971885) (lf 17114587355) (lf 3260709)) (node (lf 12148121765) (lf 14295801989) (lf 16712016041) (lf 3228003)) (node (lf 15906218149) (lf 6376005711) (lf 2023603) (lf 704547))) (node (node (node (lf 11611021453) (lf 14227955796) (lf 11611021453) (lf 11611021453)) (lf 1564857) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 1319067) (lf 17114341567) (lf 9445746397716005191840) (lf 3309873)) (node (lf 26940786647049) (lf 14564335815) (lf 13429788191944845393964) (lf 3219847)) (node (lf 12819226791) (lf 8781650092566125265038) (lf 2007221) (lf 17046683683))) (node (node (node (lf 2951695242168969052168) (lf 15772418144) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4094124083) (lf 123709890978005) (lf 1157564759124213952)) (node (lf 1319057) (lf 35738289143856) (lf 1099008067021340836) (lf 3227973)) (node (lf 385069) (lf 876621) (lf 140203773452495) (lf 136349106503696)) (node (lf 62126769446957) (lf 15101206673) (lf 9445854496202495295672) (lf 105565196386356)))) (node (node (node (node (lf 4630814725) (lf 15772155968) (lf 4630814725) (lf 4630814725)) (lf 3959857203) (lf 134705007239381) (lf 68727664902204)) (node (node (lf 10182981044251920580612) (lf 16912449648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12953559227) (lf 53332690001999) (lf 3293461)) (node (lf 29140078370853) (lf 680003) (lf 62129454243881) (lf 3162451)) (node (lf 1417261) (lf 7315628109) (lf 811091) (lf 11274616867))) (node (node (node (lf 13745036271623) (lf 1925315) (lf 13745036271623) (lf 13745036271623)) (lf 103916265447589) (lf 136904298930389) (lf 2089087)) (node (lf 14698373275) (lf 1564735) (lf 53332690051105) (lf 3211559)) (node (lf 1368103) (lf 13758931077) (lf 876643) (lf 3195245)) (node (lf 1433647) (lf 5302181903) (lf 1859795) (lf 15435874339))) (node (node (node (lf 918828891648401540) (lf 138552693194836) (lf 918828891648401540) (lf 918828891648401540)) (lf 12416622761) (lf 1810525) (lf 141304359002361)) (node (lf 1564827) (lf 1564859) (lf 1859683) (lf 3326259)) (node (lf 468400752277372936) (lf 14564335813) (lf 139104127393965) (lf 10939924496)) (node (lf 16040452239) (lf 62127843434513) (lf 2040055) (lf 11274838056))) (node (node (node (lf 7674638247921714299016) (lf 139653010145376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8254906427) (lf 14832853205) (lf 3187075)) (node (lf 15100813457) (lf 106115691421857) (lf 61029808136231) (lf 3162439)) (node (lf 385059) (lf 1695949) (lf 1076488969238724782) (lf 1335320)) (node (lf 62126769446929) (lf 6107603027) (lf 8389615675) (lf 12080300084))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d2302c5410c09 0x18ea454c345093e 0x26405748ab8926 0x9142d7824e915b) (w 0x28c09a82b5048b 0x28c0978244915f 0x22ce2fd86489163 0x104245ac3fd086d)) (q (w 0x67245bc61d0b36 0x1922168c2d105b6 0x19a426e48b98b36 0xeae1d5805e9177) (w 0x18e631e85a90c71 0x2231ec099046d 0x13da45ec0410086 0x1b2278c4f10b56))) (q (q (w 0x1704289406d83be 0x159432344f78b6e 0x12cc2578390917f 0x230e2d184369183) (w 0x109c215802f001d 0x10c42d68428918b 0x10c62dd842a8853 0x18ca463c5d10c66)) (q (w 0x104a464c5d10c0e 0x19ac40c48cb87fa 0x19c441248cd8cda 0x2092467c8cd10fa) (w 0x672468c87d0202 0x1ff2167c2cf05b2 0x2052469c80b0882 0x1e3a46ac8230882)))) (q (q (q (w 0x18da46bc7990886 0x208a46cc6070cc6 0x209246dc87b0202 0x209a46ec6670cbe) (w 0x237e46e88a70cda 0x17d62fb85a70be9 0x1a642fbc7570e19 0x14000806506fa)) (q (w 0x1d0e3a68742800b 0x2362470c6070c6d 0x10d2471c2ad0ba6 0x172c2f648e587fa) (w 0x12d433484d691cf 0x197c2f648e98202 0x23b628e859491d7 0x228c45286631045))) (q (q (w 0x14dc2fa48ef91be 0x23ce298879891e3 0x1e1247ac5350fb9 0x23e63c088f784c6) (w 0x10d447dc59b0c89 0x23fe197842691fb 0x2382480c6070c69 0x16dc12449038cc2)) (q (w 0x241e106819c920b 0x18ea484c32f0851 0x21c2485c45f0a96 0x171c406490d8bb6) (w 0x177c2f9490f8b9a 0x672488c90f0a6e 0x174442e4913836e 0x17443fe49158b8e))))) (q (q (q (q (w 0x1cc438949178ba6 0x24660c4837d0d9e 0xefe1df83c311f9 0x1b421e1c1290489) (w 0x18da368c1890d1a 0x67247ec2b90ba6 0x1744215491b8c16 0x12441c8491d8926)) (q (w 0x6b40ce491f88fe 0x1f44423800e9243 0x248e1fe8414908f 0x145a492c6070f39) (w 0x249e0a785178bca 0x672494c2b90491 0x170c217492b85c2 0x4c419a824d125b))) (q (q (w 0x197c2f7492f8bb2 0x45c0b849318bb6 0x18043244933822a 0x24de2408390926b) (w 0x62249cc5a30829 0x176c2f846cf8d9e 0x24f624688fc9277 0xf3422a83a70721)) (q (w 0x24a21d3c4db09ba 0x2312494c2250ba6 0x29421448c5923e 0xe440078491065e) (w 0x2422462c8c50812 0xcd421649098922 0x24fe0fd82fa923f 0x1ea4a0c54b09dd)))) (q (q (q (w 0x3a417e494380aa 0x251e2fd8620928b 0x1e0a4a4c3a509d9 0x17242f9494b84c2) (w 0x75c0e7830c929b 0x20543338860929f 0x254e19a84f292a3 0x3a4aac4090721)) (q (w 0x255e2488429014a 0x247a4acc5a3046d 0x23124adc5cb0882 0xc941a788c58882) (w 0x172c3ca895d822e 0xdf42fb874892bf 0x181c32949618ae6 0x25963a9868292c7))) (q (q (w 0x13b24b3c0090d96 0x25ae2a589698656 0x13b427981b70ac1 0x6c40db817492db) (w 0xadc0ce496f8ac2 0x259438742a5854a 0x25b24b2c37d0012 0x89412549718682)) (q (w 0x25d6250843492e7 0x18724bbc54b09d9 0x11724b5c41112d6 0x15642764979817a) (w 0xa9c15d819c92f7 0x24de24a8936854f 0x157c4bec02f0761 0x2ec1c8819d001e)))))) (q (q (q (q (q (w 0xa9c06a80d3017a 0x154007497f926e 0x4c4277498192fe 0x260607b89809307) (w 0x1a2a4c2c02d0379 0x250430e468b8d1a 0x924051800e8d1b 0xa443c1894b044a)) (q (w 0x8a42e24987850e 0x262e4ba879c9313 0xcb24c6c3fd0cce 0x1c2c4c7c67f0dea) (w 0x261c312499186fa 0xc40074987822e 0x261c4a089771327 0x45c192879b08d2))) (q (q (w 0x1e142e4850d0a16 0x257c3c5878d131a 0x28c49449418686 0x250432f898a930f) (w 0x257c3c5878d07fa 0x21c05b49418686 0x17ec30e40878826 0x263608e84f29317)) (q (w 0x182c1c8855f0339 0xa9c31c86370c12 0x25dc30e4937926e 0xff41a1897492ef) (w 0x13ca4cac95f0f16 0x26543c649978656 0x17e431049958f3a 0x1e1414882550caa)))) (q (q (q (w 0x265423482651296 0x17bc287895f0f16 0x17244a0850b0bba 0x1264472878c9333) (w 0x23961a186070ca6 0x265447289990f35 0x17744af878b1282 0x3bc26348e58a1e)) (q (w 0x257e2e485ec9283 0x265604c85a30471 0x17b41a9846912ed 0x95432a85a90bf2) (w 0x26662e485ee92ef 0x143c28585dd12ee 0x3bc17c49778a1a 0x17b24cec2911337))) (q (q (w 0xa4417e499f8882 0x3bc4d1c1fb1343 0x1f8c46a88d3134b 0x11040a7826504c2) (w 0x142c2f385ed0bde 0xba432a49a78bba 0x177428789a70b52 0x26a6220885a934f)) (q (w 0x26a42f685cb10b5 0x25dc4d3850b0bba 0x183c0ce497791ca 0x26ae2208850934f) (w 0x7ec4d6c4410fc5 0x179c469829105fa 0x26c62a7861e935f 0x179c46a80ef135d))))) (q (q (q (q (w 0x17b413282611352 0x17240a7850b0bba 0xabc16748d591ca 0x3e44d4c317062a) (w 0x26ce1f284c8935f 0x235428585dd1331 0x1a14341800891ab 0x4742e4868c936b)) (q (w 0x8dc11d859d0d1b 0x26624dbc4690522 0x172427649b984ca 0x26f634682389377) (w 0x26dc41385dd1371 0x2644bb850d0a16 0x104a4dbc8d511ca 0x26f423489b98b46))) (q (q (w 0x11a42fd850d0a16 0x23544728099136e 0x26f60818312936f 0x26fe0eb81cf061d) (w 0x25d24dcc9b90471 0xd0c3ff89c187fa 0x271602280b29387 0x17bc4e3c261101d)) (q (w 0x270a4e4c50b0bba 0x17242f789c904c2 0x17744bb88d5136e 0xa4431048d58a16) (w 0x26de1ce861c92ef 0x15524e1c16309e1 0xdf4385867f0e7a 0x272e016800e9393)))) (q (q (q (w 0x6724e6c225048d 0x2ec06949cf829a 0x259e4b3818893a3 0x26e24b9c26112e5) (w 0x4744cb49d38132 0x265e04c89d3082e 0x2644eac59d046d 0x1f6c4ebc9770522)) (q (w 0x1b2c0c449d98fba 0x104c2cd861c8d97 0x2776387837c93b7 0x6724efc29d0339) (w 0x1882151c2b50546 0x278e20889e18b36 0x279647e85bd0499 0x279e30684b712f1))) (q (q (w 0x2124f4c9390471 0xb412449eb81ee 0x27be0d9824893db 0x27324f8c0990471) (w 0x156c27749f384c2 0x27de195841493eb 0x19fe33f867d0011 0x9224fcc2d50619)) (q (w 0x98415189f31396 0x22f405a49cb844a 0xdf438786850d06 0x1a161a184388d07) (w 0x19f6004898f0cf9 0x21bc387c3fd0d09 0xff44ba88de917b 0x27ee16b8654931f))))))) (q (q (q (q (q (q (w 0x11a44fec0991195 0x2806195841093ff 0x131a4d3c549134d 0x17e44b54a0388d2) (w 0xba450184990cba 0x1434287850b0bba 0x3bc23483fd0b92 0x28160a889ca92d7)) (q (w 0xc944b5889b101e 0x203a4b5c5c9022e 0x1fda503c89b1396 0x281c333881f1396) (w 0xc944b5811702a2 0xff41a189750b92 0x43408889f092d7 0x281e25b865c9397))) (q (q (w 0x27fc4b54a098c1a 0x17ec34689d292d7 0x275c40b866710e2 0x25ac234850d0a16) (w 0x2812346c8e511aa 0x282e2e48117064a 0x25ac34687ff10d2 0x1a3647288bd11aa)) (q (w 0xc3245ec1171409 0x18544c7496b81fa 0xd0c346866d102e 0x281637682c4931f) (w 0x171c286850b132d 0x26362e3898c932f 0x88421a849f0d05 0x1054195898d13e2)))) (q (q (q (w 0x1f5c426814f0fea 0x197c286850b1132 0xff44cb846108ce 0x25d41a1809901de) (w 0xe42341c34307fa 0x25fc06983f3017a 0x3c02a82a701ee 0xc94022876b10d2)) (q (w 0x2636114828492ff 0x1f941a7897f0169 0x117c341814f02a2 0x3bc08b8099132e) (w 0x1ffc4e0880e8d07 0x261c007497f8686 0x25fc08b832504c2 0x1a3432f898f0d06))) (q (q (w 0xff421c468391ca 0x263e303865492ff 0x24da4cbc869126d 0xc944cb89c11136) (w 0x9544c781170686 0xd3c2f7850f02a2 0x177434685c70d06 0x99440b46838a16)) (q (w 0x110442c89368d1b 0x45c2f68325069e 0x1a0c2e3850b0bba 0xf64264493782a2) (w 0x197c43084a1132f 0x283e19889ba941b 0x1da442c83251301 0x128450684c907ca))))) (q (q (q (q (w 0x45c0a8834f10a2 0x3bc42d865f10c2 0x1a0c49b866d102a 0x2836220898191ca) (w 0x182431488ff0721 0x26ea314c9550b8a 0x171c4ab86290a86 0x17cc128834f066a)) (q (w 0x45c2ee8325141a 0x26042e3850d0a16 0x11042f94629926e 0x13ca4aac261126f) (w 0x17744aa49578682 0x282a4aac5cd0a16 0x2556341895510b2 0x17244dd899309dd))) (q (q (w 0x143408b83250a96 0x3e406a49818a16 0xebc0db813d005a 0xd4c4dd84f312da) (w 0x45c2ee85c90be6 0x9940a7850d0a16 0x117c1438291102a 0x217c42c861d0c3e)) (q (w 0x1a0c4aa87fd0c52 0xba432e49819302 0xbf2505c4991327 0x26944a84a0d83f6) (w 0x53c3f189810bf6 0x1ff4314885f11aa 0x2356472868312aa 0x216a4c0c0950169)))) (q (q (q (w 0x2572341c68311aa 0x231246ac6830b96 0x23162e58117064a 0x257611b859d0c41) (w 0x13ba351c7550d45 0x207c46a416382c6 0x177413289369423 0x284434185cb0a16)) (q (w 0x284e1a084289423 0x18a6314889711a9 0x1fd250ac335084d 0x197250bc7e50942) (w 0x201c4624a1985c6 0x2556341834f12aa 0x1fb417e81fb111d 0x2844077829111aa))) (q (q (w 0x17cc13388e512aa 0x172c28585dd0882 0x187a314c6290d06 0x1ca2341c54f052a) (w 0xaf22fbc37d0bee 0x183c50c42838506 0x23960fc82fc91ab 0x132a4aac4690995)) (q (w 0xaa44ef4a1187ca 0x286609d824a93bf 0x257a50dc56d0c89 0x15744dd495f8886) (w 0xf342f6839106a6 0x15242d4860d134e 0x54412a86550cb6 0x142c19285dd022e)))))) (q (q (q (q (q (w 0x17744cc850f0a1a 0x9842f742558a16 0x110c2f64a1d8b9a 0x9544af887e943f) (w 0x956314850b0bba 0x13cc011855d0279 0xfc419883711376 0x248a4afc4430b92)) (q (w 0xcd44308a218132 0x21c44af896d0656 0x143428581170b92 0x21fc335822b1136) (w 0x257e0a782550c52 0x288e27983a909dd 0x16424afc95f0f39 0x9842f94a258a96))) (q (q (w 0x257c4078a278b9a 0x21fc22185dd0a16 0x1574507495f8c52 0x19740ce860d0722) (w 0xc942ee811711aa 0x21dc287850d0a16 0x18a412a895f0cca 0xdc2287c151069e)) (q (w 0x23144294a0f8046 0xba44af48c58132 0x18a443b88c49453 0xe4425b850e918b) (w 0x199443b83250662 0xd3c314825512be 0x157410a80848a1f 0x25b44dd805907e6)))) (q (q (q (w 0x1db4058803d0a1e 0x231417e80e901d6 0x143428582910b92 0x55432f887d10ee) (w 0x199c40c887903f6 0x9544af86650f1e 0x28a40a8834f0c52 0x20042e688bc8a17)) (q (w 0x199443b83250a16 0x142e314825512be 0x18a4285814f0fcd 0x95612a895f0cca) (w 0x17d2285c5cb126d 0x14c42f9450d8a62 0x177c45ec4430a1f 0x102c2e248c58b92))) (q (q (w 0x15241c78547107e 0x257e2cf8500926f 0x82c4ef4a298872 0xb42515c3150622) (w 0x28b618883170422 0x20a517c06b01cd 0x15943224a3180ce 0x172c21f85f09467)) (q (w 0x14942718514946b 0x15c06a4a378bba 0x7540d782169473 0x27ca51dc3150622) (w 0x277a4f6c22513da 0x17ba4f9c2ad112e 0xabc0ce4a3d8a4a 0x12d432b4a3f853e))))) (q (q (q (q (w 0x28f62ee8a3c9483 0x2462521c3cf0b01 0x202a522c56f0ae2 0x138c2894a478b92) (w 0x292e2ef894c9493 0x1372526c5990a01 0x29462448a4f87e2 0x2302529c5fb0c89)) (q (w 0x13d2460c7fb100e 0x122c26e4a558486 0x2966274842c94af 0x296e2b183430a31) (w 0x253252ec45f0851 0xc5252fc5dd0a4a 0x277c1678a61839e 0x8441674a638552))) (q (q (w 0x782532c311062e 0xb3c1058a6780ce 0x299415489df14c6 0x277c108831694c7) (w 0x42451582db05a2 0x29a60a8825a85b7 0x29ae337848d0c6d 0x96a536c0bb0509)) (q (w 0x912537c5e305ae 0x342538c0210046 0x152c27a4a738176 0x216c2b2885494eb) (w 0x89c0e8892094ef 0x93e18b8249049e 0x24862d585c1048d 0x17041254a7989de)))) (q (q (q (w 0x1a2c0044a7b8b56 0xb4c530825a8d17 0x16a42d389fa94c3 0x22840fe877a94fb) (w 0x28662eb8a1894ff 0x96a495c2e71255 0xb9c32a8a8183b6 0x92a541c5e30c0e)) (q (w 0x15942c849ef93de 0x295652a863a950b 0x1dd2543c5630cb9 0x352544c1fb03f2) (w 0x17e431d4a8b8052 0x7f43cb4a8d8a96 0x1a41eb4a8f8eb6 0x1de40fe889e9523))) (q (q (w 0x1da40fe885a9527 0x2a5e242842a952b 0x2a6615882a10339 0x195254dc5cf0c69) (w 0x17ec3234a9d8b7a 0x2a862a68990953f 0x195a551c5b909e9 0x2a964d3819d05c6)) (q (w 0x93c2de85430c69 0x93e15683110492 0x196632c85b10cb5 0xeaa036c3d500d9) (w 0x152430943ab8056 0xd4619283508c27 0x102a2bfc5450afd 0x45c0a9440b864e)))))))) (q (q (q (q (q (q (q (w 0x16062a2858082a7 0x4f22b0c5430ac1 0x17344b9413d822a 0x25ce2ef8a1c8cb7) (w 0x155a50ec5451485 0x14ec2aa45578a76 0x154e29d85528aab 0x5220a2c10f0289)) (q (w 0x43c0a34149821e 0x88e0888222828f 0xcb2203c31f080d 0xc741a5432d8636) (w 0xd2618e83488697 0x15d21a6c31d0699 0x14f42b945758a7a 0x138629f84e08ae7))) (q (q (w 0x49a092c10d0249 0x17544a94127821a 0x27d62e789f492a7 0x255a4f6c26113d9) (w 0x99c48849578baa 0xe9e19183a69223 0xb6a4b7c54312dd 0x3f453242db8cd2)) (q (w 0xefe25383be9487 0x2a824b8c5d512e1 0x14f45224aa18a76 0x298e07e8a62948b) (w 0x22344c6890011 0x1a1c00446818d02 0x1a1e36381888013 0x622363c6c90311)))) (q (q (q (w 0x1b6411141898d9a 0x1b3636d82228d93 0x88a36cc6dd0445 0x1c2c1be42238dbe) (w 0x1b76386837c8db7 0xdf236fc71106f9 0x1c541be470b8e26 0x101e38f840686fb)) (q (w 0x1382386c73709c1 0x1ce427047118e76 0x138639a84e08e27 0x1baa302c7590c09) (w 0x1d5434b46eb8eaa 0x1af63aa86bc8d2f 0x1a1a37fc7550dfd 0x1d5436d46878eaa))) (q (q (w 0x101e3aa84068db7 0x1aca270c75509c1 0x1d5c39f46b38eae 0x1a063ab86808e2b) (w 0x1b72363c7570d8d 0x1d4c35a46dd8eae 0x1b063a986c08d6b 0x1c0a37bc7530ded)) (q (w 0x1d4c36447038ea6 0x1c363a9870c8d93 0x1be235bc74d0d6d 0x1d3438246f98e9a) (w 0x263a680088e0b 0x1b7a0c4c74d0311 0x1cc434946df8e9a 0x1a7e398869e8d27))))) (q (q (q (q (w 0x1ab2353c7310d4d 0x1cc437d46ad8e62 0x1c1e39887068df7 0x1c9238ec7310e39) (w 0x1cc4397471f8e62 0x1a2639886888e4b 0x1bc2385c7310e15 0x1bcc35d46f18de6)) (q (w 0x1aa637986a88d77 0x1a52362c6f30d89 0x1bcc35046958de6 0x1ba637986e88d43) (w 0x88a357c6f30d5d 0x20fc00742238de6 0xe1e1c3800e8de7 0x3a193c327001d))) (q (q (w 0x1eb400743238646 0x1cc641e800e8e5f 0x3a18cc319001d 0xca40074325864a) (w 0xe061c0800e8653 0x3a1c6c38d001d 0x20ac00747358fc2 0x1ce6409800e8e6f)) (q (w 0x3a39dc84b001d 0x210c007473f909e 0x1d4e417800e8e9b 0x3a3aac837001d) (w 0x20cc00747578f12 0x1e263fd800e8eb3 0xe42007c767001d 0x341c847678f62)))) (q (q (q (w 0xe463e48766801b 0x1cba379c7c90de5 0x1f1c398472f8216 0xc663d783188e63) (w 0x27b2194c11b0651 0x44c38847678b9a 0x1c4e08987128e23 0x1c32270c11309c1)) (q (w 0x1e8439a470d8226 0x1cde3da87368e6b 0x1cea39cc7a90e71 0x1f6439f473b8faa) (w 0x1d363e6874c8e7f 0x1d523a9c7b90ea5 0x1dfc3ab47558f82 0x1d663de87588eaf))) (q (q (w 0x3a3c4c7a50f11 0xc6c550400f8ebe 0x1eb653a86248ebf 0x10ac2148337064d) (w 0x1f862e884850f63 0x1fee110821f12cd 0x204e11d82370242 0x20ae449800d108d)) (q (w 0x53c417c5e50a29 0x20de0dc86369067 0x20f640485651005 0x92a41fc1ff05f5) (w 0x53c2894843825e 0x7f402281609097 0x27b61698314909f 0x2a865328a990416)))))) (q (q (q (q (q (w 0x91a553c28705f9 0xffc4b24aa9805a 0x24e411b49658802 0x18dc0d8891a9273) (w 0x50c4b3491b8c72 0x181c32b49678282 0x152c2b185909557 0x47409f815a955b)) (q (w 0x844105819c955f 0x24d624e89349563 0x2ace1ed83e106f9 0x2ad655986010c89) (w 0x242e265890b0b2d 0x164255bc22714d9 0x56a55cc53b0a7a 0x1dda55dc10f021a))) (q (q (w 0x2af63e888931562 0x2afe38587450aad 0x1042560c0e9015d 0x12742634ac388c2) (w 0x6041644ac588c2 0x9744e642c7858e 0x2b1e2b185948593 0x1b92564c60b0c6d)) (q (w 0x1a72565c29b0312 0x3dc3b2469d8012 0x2b3e1d68636959b 0x1912568c00d0e71) (w 0x2462546c58f151a 0x13142b5860308ce 0x2b4e49a864b0c92 0x2b5644d800d0e7d)))) (q (q (q (w 0x2b5e02a804d0109 0x104a56cc6631555 0x152c2c74adb88be 0x2b7e16e831295bb) (w 0xc32570c5650a01 0xfb40424ae384ba 0x154026800d15cb 0x2b8e16a8ae295cf)) (q (w 0x163a574c3e10995 0x2252575c53b0a7a 0x2bb629d85410c3e 0x1a1c577c6e1052d) (w 0xb5c339427b84f6 0x9ea578c317061a 0x9ee312861d0a82 0x1872579c2bf0625))) (q (q (w 0x17fc3104af58a82 0x2be656b884695ef 0x2bee2b481410a05 0x2bf60e181c50c8d) (w 0x2bfe18f831b0821 0x932580c6631201 0x1b6c38b4b03844a 0x2104582c3e90e2f)) (q (w 0x9741244b07911a 0xb945334b09844a 0x2c2e1748aaa94cf 0x2c3613e86c90d95) (w 0x189257ac53b15e9 0xa2c57b4b0f8346 0x1a7634e80a09623 0x2c4e02180970169))))) (q (q (q (q (w 0x2c561dd83c10a01 0x2c5e2e982ad1611 0x9742e982ad1399 0x1c8c04884749633) (w 0x2c6e4ee86df136a 0x191258ec2c50c8d 0x192258fc5410a7a 0x2082590c2c10c06)) (q (w 0x227c4508b238cc6 0x27962e989e4964b 0x18ca593c5d910bd 0xee43224b298a96) (w 0xbe2595c4a30992 0xc41914b2d8582 0x2c3e0d28b0e965f 0x2c9a598c67b0cad))) (q (q (w 0x1f544f94b278ba6 0x29c21749f3855a 0x2cbe08a8b2e9667 0x191a568c81f15a1) (w 0xe6445b4b358c06 0xa2c59648b7872a 0x7940f786ce965b 0x2ce615c8b02966f)) (q (w 0x1d4a59dc2c305f5 0x2be259ec869001a 0x1bbc1654af981ee 0x2d062dc865c967f) (w 0x2c225a1c3ff0821 0x2d162ec82ab014e 0x2025a3c5630c89 0x12743854b4980aa)))) (q (q (q (w 0x12744ee4b4b8946 0xffc5614b4d8946 0x2d3e32f89009587 0x277a5a8c45f098d) (w 0x290c5318a2b03ba 0xf8c2654a6381fa 0x46408a824696a7 0x18725abc2ab16ab)) (q (w 0xa4c17e4b598bfa 0x2d76143862496b7 0x2d3a554caa90491 0xfcc1b44acf959e) (w 0x19625afc04d0666 0xb945344ac7958e 0x2d861e5858094d3 0x13225b1c0a70499))) (q (q (w 0xe41a54b15962a 0xcb437d874496cb 0xee41da850096cf 0x12c39c4b15962a) (w 0x7d60fa82fc96d3 0x18925b5c14b04b5 0x158c2814b6d8a96 0x144412a851296df)) (q (w 0x187a12ac5db0c7e 0x1cf42aa4b718522 0xfac26d4b738d0e 0x294a5bbc4b316eb) (w 0xf341a84b798aca 0x2df62e5842c96f7 0x93e33785d3049d 0x10a25bfc5e3131d))))))) (q (q (q (q (q (q (w 0x152c2784b81890a 0x24ee333893a9707 0x292a5c2c663131d 0xf942cb4a4b8a62) (w 0x2e26298894c970f 0x13ca5c5c5650c95 0xf641b54a7b94f6 0x169c2d984f2971b)) (q (w 0x2e46204842e971f 0x17ba5c9c5e315b1 0x13ac2174b958bba 0x16f42e1863b172f) (w 0x18a42894b998492 0x138c4dd46298a22 0x73c03d4b9b8a4a 0x7745404b9d80ce))) (q (q (w 0x2e7e0548a189503 0x11045d0c3350851 0x2e961e9857e9747 0x2e145558a830a12) (w 0x2e9e53785e305ae 0x5442bc8a9d14dd 0xa7c55889ae953b 0xacc24988d89753)) (q (w 0x2eb60f185909757 0x177429284e30c51 0x2ec604c8412975f 0xc3a5d9c56b0c89) (w 0xefc1e24bb58362 0x19b42e385ee877f 0x2ede29885ee878b 0x290a5dcc5310a15)))) (q (q (q (w 0x75451f4a439752 0x3e416e83110cb2 0x176c5554ba9935e 0x2ef60518a189777) (w 0x2efe07e8ab10619 0x28525e0c6670cad 0x10f45d04bc3887a 0x2f1e2428638978b)) (q (w 0x1cd2550c1091541 0x3840674bc98146 0x126c2634bcb81b6 0x2c3c17e4bcd88c6) (w 0x113c2094bcf8526 0x26420a4bd18892 0x16925e9c31b063e 0x19c426b4bd58bf6))) (q (q (w 0x2f662348afe97af 0x2ba5edc2b30c6d 0x14c42f64bdd81de 0x284e0528a1297bf) (w 0x9325f0c335085d 0x17445f04be38276 0x15dc1a7851097c3 0x4c41224be58bc2)) (q (w 0xc7c18e897497cf 0xc7c18e843897d3 0x2fb6258865897d7 0x4f248fc5d5123d) (w 0xacc31c4bef836e 0x2fce2e78bda97e3 0x9a41224bf58cc6 0x12d432c4bf78262))))) (q (q (q (q (w 0x2fee25c865897f3 0x18d2455c5d11155 0x156c2e786070562 0x2ffe35a812497fb) (w 0x254a600c6071279 0xcd42784c0389c6 0x2f862498be0980b 0x23c25f1c0a317c5)) (q (w 0x156431c4c0784de 0x2eee32f8bba9813 0x302e2e3843f152d 0x2f7a606cab10625) (w 0x14942f64c0f8b92 0x304e22185f49823 0x10a260ac10709b1 0x17246084c178906))) (q (q (w 0x3ec26b4c118bba 0x16d427285ec9833 0x231e60588c71702 0x26ca605c33509d9) (w 0x121c5e24c1b81da 0x307e1f884d4983b 0x2fda610c565153d 0x13625fbc08d0556)) (q (w 0x2344914c23896a 0x309e0dd8560984b 0x1352614c4e309e5 0x17445d54c2b8966) (w 0xf241e58658985b 0x109c2dd8632985f 0xe862e883a1074a 0x5824d8c2931361)))) (q (q (q (w 0x6e42b04c31824e 0x30d623d845c9867 0x165261bc1ad13e9 0xc7421a4c3983f6) (w 0x2fa44184c3b863e 0x30fe1488234987b 0x31062e6826b0bdd 0x20fa621c4690821)) (q (w 0x17542134c4581e2 0x13cc5f784ec988f 0x31262d685bf17df 0x165a625c14f02e1) (w 0x1362626c63b0a96 0x15d2627c49907b2 0x178c4c945758392 0x158c628c6071327))) (q (q (w 0x17442134c538932 0x19844644c55890a 0x87411b4c57890a 0x2ed65da890098b3) (w 0x92a45ec5c91179 0x2b8262dc2250bae 0x522570c321063a 0x6d409e4c5d8d82)) (q (w 0x318612f824898bf 0x318e12f813118b5 0x212632c2d51725 0x13c0b84c6781fa) (w 0xda2635c52f18d3 0x3439b4c6d809a 0xb8c55b4c6f90b2 0x4c4113824685c7)))))) (q (q (q (q (q (w 0x241e1038906844f 0xdf255bc5e504b5 0x2622638c39f0892 0x10fc47349898bca) (w 0x31ce018813c91cf 0x140428281c90289 0x31de271883298eb 0x1a2a548c3ed1521)) (q (w 0x1d5a63cc0930136 0x290263dc795001a 0x31f62dd85b50cc2 0x16fc2d685bb14a9) (w 0x31fe4958b7e94ab 0x18cc0dc82810339 0x343a64c818c6e 0x124423f8c83911e))) (q (q (w 0xb4010816a990b 0x1fee3fd823682d7 0x12c095820f02dd 0x32262ae84f4990f) (w 0x18d263bc52918ed 0x120c47f4c8b8566 0xe7c0d48b7291ff 0x18925b9c6210c3e)) (q (w 0xf542bf4c8d8352 0x323411a4c8f83be 0x16f45304c8d852a 0x324e1da834c9923) (w 0x32560868111187d 0x1e8a64bc4a11169 0x318c3cf4c95992a 0x177c5dc4c998a42)))) (q (q (q (w 0x326e3b3872e9773 0x231264ec0a30e5d 0x28343cf4c9f84c2 0x1eec07787cb18c6) (w 0x32741248287193e 0x328613085cd044a 0x3284651c2ab0f4d 0xb4c5b54c9b9936)) (q (w 0x329619584f09943 0x140a64dcc9b0ef9 0x44c0878ca78aca 0x1f2c65387be9953) (w 0x146c089810f0a4e 0x32ae22f8946994f 0x32b62ec80a91085 0x27bc0b2892b04b5))) (q (q (w 0x8943e2810b0496 0x1f2a657c25f0bc6 0x32ce55d8cb183f6 0x9743d38cb58a36) (w 0x1cbc0548caf0f3e 0x329c3eb87b30bb2 0x1cbc05482251432 0x32cc3d34caf8f66)) (q (w 0x97c12e879f196f 0x7ec55d4cb98a36 0x32d429a879e9977 0x5944ef8246996b) (w 0x29bc3e2810b0296 0x1f5c65c8cb50f4e 0x2bc20b2c225194e 0x132c31280e9050e))))) (q (q (q (q (w 0x1d7416d87bb08d2 0x140c2c381fd0b12 0x1efc0a981cf1576 0x5943cf85270f96) (w 0x1f14085810f0bae 0x326c30a851b0226 0x89465c8a6f195e 0x329c3eb8cb50f4e)) (q (w 0xb6e554872e82cb 0x91a657c1311631 0x8942e981310572 0x32d612f81650fa6) (w 0x7ec3d38663174d 0x146c11287cb1576 0x32d43cf81650fa6 0x59412e8cb682cb))) (q (q (w 0x59665a879f0a36 0x5960b28ca70fad 0x1efa5d3c1fd1575 0x7440b64b6f96de) (w 0x1f4c1fe8bd4994f 0x4442ec85d30f66 0x32746314bd58226 0x328c659879e996b)) (q (w 0x1f3c64c8ca3996a 0x8942d382491936 0x10da64cc5e50f7e 0x292265bc65d0932) (w 0x328c1244a4982a2 0xff465b4ca3844a 0x17645ea87b30fae 0x2a040eb8ca30b52)))) (q (q (q (w 0x75e3db8c99044a 0x1d740eb8a8114cd 0x2aec0ae81e3008a 0x1e7c112810d021e) (w 0x75e64c877d196a 0x75c2908a490f7d 0x1f3c1128c991502 0x32d43cf81651936)) (q (w 0x148c3e54165993a 0x326c3e78cb303af 0x9743d38cb50f3e 0x75c3cf416582ca) (w 0x2f5664d87cf196a 0x97411285d705b5 0x42c0b287c513be 0xb6e47d843682cb))) (q (q (w 0x2aec0b28cb10f4d 0x59665a879f17aa 0x1cba47dc0450169 0x148c65d4bd5801a) (w 0x326e2e1824a9933 0x27d264ec5330bdd 0x16fc4a94ca3826e 0x152c143863a9963)) (q (w 0x132c2cb82fd08be 0x7fc1f280f11967 0x4c429a8a78996b 0x1d740f1896a94f3) (w 0x2e9e3cf8ba71576 0x32e62b184990cb1 0x304a65dc4991465 0x17ba65ec5310ce2))))))))) (q (q (q (q (q (q (q (q (w 0x28ca65fc5db0cca 0x1912660c5fb0942 0x3102661c5fb0942 0x11a44654c418cce) (w 0x331e2aa861e998b 0x89a664c5e10cad 0x332e13485d7053a 0x3252666c5630b1d)) (q (w 0x161c30e4c9582ca 0x1efc22f8abb0a06 0x14d4293842f0f3e 0xfec08785d5066a) (w 0x8e404681130b4a 0x4340b287a30222 0x1ecc55dc7cb0a36 0x334607684c6999f))) (q (q (w 0x334e19a85d5085d 0x14142c284330989 0x138c3df851d0a06 0x152c2ea833509da) (w 0x117c243861d0f76 0x1f2c6698113021e 0x16941fd8ccf19ab 0x1f3c11c808d0226)) (q (w 0x43408887b31772 0x33525dcc1650f46 0x1f3c11c808d07f6 0x5943d185a504ca) (w 0x4343d981110226 0x2aec64a87a71772 0x12444b64abb8f66 0x175419a8cd309c6)))) (q (q (q (w 0x1f143e5851d0f7e 0x1cba5dcc6150a36 0x146c2df89530266 0x2ee40468238999f) (w 0x1e8c0868111199e 0x32543d34bb982ca 0x11042ed85f304de 0x1f5c5dc87cf0b96)) (q (w 0x17b25dcc51b0bf6 0x172c22085db0cce 0x333c0eb87ce999f 0x2ee43cf8c950f4e) (w 0x75e28d85fb0fae 0xdac1ec858f0f95 0x32dc21c85630686 0x1e7c0ae803d066a))) (q (q (w 0x43c2f182d704c6 0x44411a8617021a 0x17e40b287a3021a 0x75c2fd87d70b36) (w 0x1ecc55d8c950f4e 0x1f2c63b8ba68c2f 0xd0c2b185030f7e 0x44c0878439196e)) (q (w 0x8d414382d70bc6 0x5943d1810d0222 0x17ec3eb859b0bf2 0x2aec64a87a703ae) (w 0x32da30bc6170f66 0x178c16b852716de 0x75c64a87a70c2e 0x17e42cd85fb0fae))))) (q (q (q (q (w 0x1ecc089810f1576 0x172c2208a1483af 0x2aee1fd86848c2f 0xdf25b7c3a506e1) (w 0x8a412d4ba78de2 0x177c13385f29773 0x5944e587a2992b 0x75e0eb89cb8efa)) (q (w 0x2ba2500c45f1401 0x44411c4ccf88ce 0x33560b287a3021a 0x32762ef82671939) (w 0x335e143808d0475 0x16c42da86370856 0x19ac21f848511ce 0x17440b287a3021a))) (q (q (w 0x75c3e989cb0f66 0x336e249863699b3 0x272c3d984410be9 0x75c3e9866d04ca) (w 0x17442ef899e99bb 0x75c3e989cb0f66 0x33862dd842e99bf 0x338e4e584410f65)) (q (w 0xdc464a80211891 0x117c19a8429084e 0x59426484c707b2 0x12844e587b30ba2) (w 0x1f4c66f865f0fae 0x33743d380ef03ae 0x1df46718cd90f76 0xa1c11a40218a62)))) (q (q (q (w 0x336e3038cda99b3 0x1372518c2091461 0x18042d24cdd8792 0x337e08981110806) (w 0x2502671c39708e9 0x10f454b4ce58942 0x1ecc2e88a9787f6 0x339e0eb87d31396)) (q (w 0x31dc3df851d1951 0xd0c3e58c990f3e 0x33540468ce7086a 0x1cba654c0210f9e) (w 0x7fc397c75d00aa 0x35432082fb0f96 0x3354046849301f6 0x5943d18235050e))) (q (q (w 0x1692673c111021a 0x17440898ce7152e 0x75c3e989cb0f66 0x32a466a8111011a) (w 0x2a5c075872e952f 0x33943dd80fb01aa 0x2342498235050e 0x1f4c086811119aa)) (q (w 0x1e8c4e587b303ae 0xeaa397c77d02ca 0x6ec16a842f181a 0x18dc31c80bb0b76) (w 0x23415980d501a2 0x17443e2810b19aa 0x272c3d984850cde 0x303608081d70fa6)))))) (q (q (q (q (q (w 0x10dc37582c51171 0x8d4673c2990dc2 0x1e9c60687bb0942 0x5e408681110e5e) (w 0x1e8c0eb818502fe 0x5e4673472f82ca 0x12840eb818502fe 0xed42cd897482f3)) (q (w 0x1c8436d817f9656 0x3bc2648ce3072e 0x128466f823502f2 0x1f0c3d5810d0222) (w 0x5943d189cb03ae 0x29220bcc72f0efa 0x1efc0ce81858bca 0x14742b180570176))) (q (q (w 0x164c06a80d10a36 0xbd41cf83970b2e 0x8d436d87cb050e 0x234238875d0e42) (w 0x129c25280e901d6 0x1e9c6548a9719aa 0x117c0bc87bb181a 0x1f1408581110e5e)) (q (w 0x75c3e187ab021a 0x1df40b287a31396 0x240a0bcc0210f9e 0x434088848519b2) (w 0x1f4c4e587b30ba2 0x1f5c0b287a303ae 0xd3c5ea447182f2 0x1efc6698c770812)))) (q (q (q (w 0x29b2397c7c50a3a 0x15e40ce87ab8452 0x138c0a785290a26 0x1f14085892b0bc6) (w 0xdac24c89968f87 0xcd429a80510cba 0x140c28285630686 0x32d43ae87c30f7e)) (q (w 0x15642ad892b0e5e 0x1f2c64c879f0bc6 0x2eac24987a701de 0x8d404682871156) (w 0x181c23887bb0472 0x43c3be81790fae 0x4343e2810b0222 0x272c3d985d10226))) (q (q (w 0x843e781d70fa6 0x2e12010c1650f46 0xb6a085c5e305ae 0x96c2e0843b14b6) (w 0xbf2086c4a10bca 0x11a44ae410f81de 0x44e24a86328223 0x2b5a0b2c5f90cad)) (q (w 0x1eda0bcc10507ee 0xc8438940218042 0x11c6190870c83af 0x1382386c3210e21) (w 0xebc61344e18642 0x1c4e2e38b4e8e23 0x2ff2397cbd30f0d 0x176c620475d8cc6))))) (q (q (q (q (w 0x18a62ee86288efb 0x2f0a3cfc5e514d1 0xe8c1d047a38baa 0x1e9e2ed8bc08743) (w 0x89a3d9c53b18e1 0x10f43f042278bae 0x1eee3038ace8f6f 0x2afa3dfc5d714f1)) (q (w 0x179454e47c38a76 0x1f2e3378aa08f8b 0x86a3e7c5e11661 0x1eea10cc2190316) (w 0xb9c3e2421b8cbe 0x1f1623688b68f77 0x1f4e230846706f9 0x18e44f285bb172d))) (q (q (w 0x29c15c84930c6e 0x50c020815c8faf 0x19f6010867c8fc3 0x17ba45bc66112c5) (w 0x18ca4cbc5df04ce 0xfdc26e49cb95b6 0x2926174865693cb 0x332252dc5e31615)) (q (w 0x1712534c6070cc6 0x51253cc6070bc6 0x1ca42554a97806a 0x213444c8a9d8dba) (w 0x2afe05483249543 0x2b3e1be84650821 0x2c2e010868b0cfa 0x2d3e23689b70821)))) (q (q (q (w 0x8433f869b0139 0x2eae0d08126972f 0x3a5e0c5790cb9 0x135a5e1c773001a) (w 0x197c4b14bd399ba 0x2f5623484c492c7 0x13125fec48d0c75 0x1652227c44b089e)) (q (w 0x2eca606c1c10392 0x12c426c4bb38b36 0xb745204c2787d6 0x98c0a78a6e9883) (w 0x16540d287c298e3 0x8946304c998b1e 0x32a6149862098c3 0x28ba0fac0eb03e9))) (q (q (w 0xcdc6364a2f85d6 0x1804252864498db 0x3356384834c9993 0x8425284a71231) (w 0x18f610f863c99b3 0x33761fa83ef0019 0x18ca66fc66114b5 0x16fc2174ce78ab6)) (q (w 0xe5c2634ce98b56 0x845224ceb8992 0x2b4e0108ad2948b 0x259a409c0211025) (w 0x8433f49678042 0x2601080088cff 0x2592340c0210d01 0x8434549658042))))))) (q (q (q (q (q (q (w 0x26d601089b48d17 0x1b3a344c0210d11 0x8436846cf8042 0x1b2e01086ca8da3) (w 0x1b1a343c0210d0d 0x840c446c78042 0x9ee010827a8313 0x2c3248cc0211231)) (q (w 0x8459b4b0d8042 0x2b2e0108aca966f 0x1a7258dc0211635 0x843fd469d8042) (w 0x2dce0108b728ff7 0x3252010c02118f1 0x1b7c3914c798a66 0x2192671cce319db))) (q (q (w 0x14a42894c039806 0x2852677c4e3029e 0x19fc3474cf18b6a 0x1ae267ac04919e7) (w 0x51267bc1250d12 0x258a67cc6cb0d82 0x128426349638bb6 0x126c23084c699f7)) (q (w 0x21dc006875899fb 0x3406345837c99ff 0x340e24a848118f5 0x11a420b823313c1) (w 0x341e2d085029a0b 0x14bc0b9804f0ead 0x5cc011816c9a13 0x6ec0dc80d49a17)))) (q (q (q (w 0x273e08b89ce9a1b 0x343e36d872108dd 0x8d411b801b19ed 0x344609c84f099ef) (w 0x15ac32283b70b1d 0x2cfe0c48b3e9a27 0x277268ac25f1399 0x15ca68bc49f0936)) (q (w 0x24ac32e4d19838a 0x32b612f8cac9a37 0x34762ec80a9085d 0x347e2dc85c10509) (w 0x1e52690c14f0a31 0x152454d4d238132 0xa3448c4a9b8a86 0x349e2f28cee9a4b))) (q (q (w 0x225a694c4690825 0x150c22f84690c72 0x302e2938c0a9a57 0x34b62a385430baa) (w 0x2162697c4a11165 0x1c0c1a64d319a5a 0x171c31a4d3393ba 0x34de2b285949a6b)) (q (w 0x150c19a85d509d9 0x152469a4d398a8e 0x2640584d358a86 0x34f609f825a9a77) (w 0x34162348d050821 0x17f420982330c41 0xf6c682899107fe 0x197424c84c507c2))))) (q (q (q (q (w 0x341667f867308d2 0x24c38c8bd10db9 0xdc2cf8b0b07ce 0x140c322854d076e) (w 0x2a142fd85950a0e 0x12ec334889b0aca 0xe142a285491a0a 0x20ec29c838f0716)) (q (w 0x57c0908897111e 0x34f4403885902b6 0x175c2ea85c90b9e 0xb540f185a70b5e) (w 0x1bc3f6888f0a3e 0xc240cb8191042e 0x34f64918b3c9a0b 0x34fe1c7838b070a))) (q (q (w 0xcd442c8d231a79 0xe1427482c9100e 0x34f6195838f0716 0x21a469c892310b1) (w 0x13bc6398b09011a 0x150c0c8832b1a7a 0x1c5c1f34d3d8a8e 0x128425383990e2f)) (q (w 0x2a1416d85951992 0x350641d85390aca 0x178c32e80e10199 0x15142a48d411136) (w 0x1bcc016802910d2 0x13d43f6806f0a3e 0x223c2a385431a7a 0x85c16a81e31a0a)))) (q (q (q (w 0xc2c18281970322 0xa1c07e83108617 0x178c32a4d05928e 0x34146a1c89b1a7b) (w 0x21642a2854908d2 0x35161598a9a9a0b 0x2fe2682cd05112e 0x22d44344d478a8a)) (q (w 0x226c32c84991a93 0x151422f86210bf6 0x225c188828710b2 0x165462786449a97) (w 0x351c44d85650bf6 0xc4415988971a96 0x147c68288770212 0x104400e8990989f))) (q (q (w 0x14e41fe88cb1992 0x117c59e85651076 0xf6424c83b709b2 0x2a142ca86450a9a) (w 0x351c44d85650bf6 0x147c1c7838b070a 0x341642c87ed111e 0x141c63d80410695)) (q (w 0x2464381814102be 0x9d41ed849d169a 0x1654322854d0a9e 0x308454289471986) (w 0xe2c1c285650bf6 0x147c41d8539071e 0x33fc6958d431a8f 0xc0c54d88971a0a)))))) (q (q (q (q (q (w 0x78c42c8c4f060e 0xe2c1c285450a92 0x64410b82d5071e 0xc2c3f6888f032e) (w 0xc1e19a84f48607 0x2a6e2ea85470a86 0x313e2a285491a79 0x19142ca84bd1a8d)) (q (w 0x350e2fd85650a3e 0xf646a3c43d09b5 0x19142ca8d4d8932 0x225c2fd888f0212) (w 0x353c6a18cfe9a9f 0x226c2b28d45112e 0xe140f18303189e 0x85c16a838f0716))) (q (q (w 0x223c28f81970322 0x21a2181c30b0fda 0x153c48c430b9986 0x2e361a18b8c9a87) (w 0x96a6a7c66d1a69 0x98c1814d5182a6 0x216429a8d389aa7 0x355e0468cd29aab)) (q (w 0x178c32e4d59815e 0x3b426484991ab7 0x19a467f83e518f6 0xe2c1098bc3189e) (w 0xc0c4478385071e 0x313e2a4854505aa 0x225c6aec6631a89 0x150c2a48c8a9abf)))) (q (q (q (w 0xf944764c8b912e 0x78c3378cff1ac3 0xe3c1c582131786 0xc0c4478565070a) (w 0x322a6b1cc4f1136 0x322e44b8d630b9e 0x322c44982b31a9d 0xc2c67f4c8b912e)) (q (w 0xe2c1c288f10886 0x1362185c565071e 0x14d469c81011a96 0x12641ec83e510ee) (w 0x18542b28a3311da 0x226c18588930bf6 0x2f0c4478d53189e 0xe141c7838b0426))) (q (q (w 0x322c0f182d50606 0x11a42508cd08617 0x19c442c886919fe 0x146c28e88931a72) (w 0x33461c7838b070a 0x33fc6a5c3e50b29 0xe3c1c583850ce2 0x8ea6a7ccd10aca)) (q (w 0x248c30d8991003e 0x1b7439484a91196 0x2164403809917a2 0xf7c29a8d390f7e) (w 0x28cc54288ed0a9a 0x353c44986730976 0x20ec2a1853919a2 0x223c2fd86150aca))))) (q (q (q (q (w 0xc2c1828c7b1136 0x2f0c6a98c4f1916 0xe140f183030426 0x3292181c38f0716) (w 0x1140af430b823a 0xc0c2938882870b 0xe3e3458cd48717 0x117c242898b112d)) (q (w 0x1efe1a1843a87bf 0x1c5a5e1c5e50a32 0x20ec29c846508d2 0x322e4558896989f) (w 0x329618185e51105 0x21a4696897f10b1 0x151c2a285110686 0xc0c441838b194a))) (q (q (w 0x15142a3884a8607 0x13bc63984ec8717 0x151c2a181911097 0x329620285a498e7) (w 0x10425c2c5e11709 0x14e425184bd12ca 0x15245054cd19076 0x64410a4a0b8a8a)) (q (w 0x34e61818cd5832e 0x150c2a485d10c65 0x151c2a189829a9f 0x34e42a28d269307) (w 0x15142f28d209aa7 0x260c4034d218a8e 0x223c28e8d409ac7 0x3ac6a9888303c6)))) (q (q (q (w 0xbf4181881f0f2a 0x3506181881f03c6 0x18ec43b845f19c9 0x1524148889717fa) (w 0x35046b182870a86 0xc0c40f88690f2a 0xa446454d418b4e 0x322e2a18549050e)) (q (w 0x35066a085e31135 0xff42768a010c75 0x322c44b88590b9e 0x150c2a482870522) (w 0x87412d4a018a8e 0x5a608e8169046a 0xcac42c8d231245 0x5a427784f10baa))) (q (q (w 0x150c50082f7057e 0x207c6a081e30a8e 0x96a0b4c8690606 0x175c4c14a01844a) (w 0x5a60b488071307 0x2462645c0ef1159 0x89449b4d418396 0x224a49bc5df0b9a)) (q (w 0x201a6a9c1690886 0x21dc0778937115a 0x354c42c8303103e 0x11043ca81691126) (w 0x3426a9c1691126 0x117c6b1c0d3004e 0x36406f89d70de6 0x225c15e880710b2)))))))) (q (q (q (q (q (q (q (w 0x171c2e685cb04b6 0x99c2ef8c950b5e 0x354c40f819b0322 0x1e5418181691126) (w 0x5a62d7825a81b3 0x66e10f822112cd 0x2d326a9c46913ad 0x4840b04d65936a)) (q (w 0x33ce67980469acf 0x8526b4c1a705f9 0xc0c0cb819101b2 0x35ae07782fa81b3) (w 0x6446b6c1550429 0x1fb20cbc303032e 0x36606c81970a6a 0x91a0cbc4b50cb9))) (q (q (w 0x58a123c5a70b6e 0x3642a3854302ce 0x194e2f1865282c7 0x34e669c85d502c5) (w 0x24e24e1c1671385 0xcac44b82911a46 0x58c4e188070b9e 0x34e442c85431306)) (q (w 0x3640b38303103e 0x8d206cc30319aa 0x15a448c4163823a 0xc0e11982fc82cf) (w 0x25cc13385c918e5 0x33562fd861e9387 0x348e44b82b31a69 0x176c44d8cc110d1)))) (q (q (q (w 0x18a444189991a6b 0x270c2a2888f0a8e 0x270c60949999a46 0x26664cc8c1390ee) (w 0x226c691c4a110d1 0x17bc22f85db098e 0x150c2a485c70c66 0x207c3ca80ef1386)) (q (w 0x354c42c4d399332 0x17bc2e685cb100e 0x220c69c88971a6a 0x151444785470c52) (w 0x266440f87951386 0x27dc4dd49999826 0xff449b88070132 0x150c2ef850b10b2))) (q (q (w 0x24de43487950a8e 0x270e130826718e5 0x2912609c6890d85 0x17ac4e14c7388c6) (w 0x8ea2f5c999126e 0x14c42f54937823a 0x266613a89188bd7 0x24624e1c4a10989)) (q (w 0x178c4fd4d358bfa 0x4f24fdc5450a92 0x118c2624d39805a 0x35c64b284129adf) (w 0x19126b9c21f0469 0x2d0a6bac4a30ade 0x1a1c39e4d7788ca 0x35ee04c89389af3))))) (q (q (q (q (w 0x13d454d832b10b2 0xa1c15c8807027a 0x15240c885cf17fa 0x6463ca85470a86) (w 0x6426bec2c11669 0xfdc07480d915ae 0x1e54075877310ee 0xed45d984348323)) (q (w 0x174c15c8bfc9767 0x2ff26bfc5430a92 0xa1c2e785430a92 0x7ec43b819105fa) (w 0x34c20c8c88f0fda 0x187c1cf837d08ca 0xbc42b586d10c42 0x2c8445986450586))) (q (q (w 0x17ec4d8883b0a72 0x33644344bfd911e 0x15b432182f70516 0x14e42cb85950a9a) (w 0x17ec4d881fb1076 0x17ac449888f0a46 0x360e2c28a9e9b03 0x117c4a3861d05e2)) (q (w 0x12646c083d909b2 0x223c07485fb17fa 0xafc6a38d0497fb 0x23b4610849907b2) (w 0x2ff444185651466 0x7ec2f5889301d2 0x2ff62fd888f0fda 0x2c346a3c089015d)))) (q (q (q (w 0xfec2e24b0d8a72 0x220c38685e50b4a 0x34126c0c5470a92 0x159451988ed1a9a) (w 0x8942eb8b0d1b02 0xb0c40386d101f6 0xbec5968291057e 0x17ec4d88bfd05fa)) (q (w 0x7ec0c888970cea 0x21dc31f853905da 0x224c44787ed0f2a 0x19bc6a241918bd6) (w 0x246413a8a9e961b 0x34161558ae297fb 0x246431e8d45900e 0x36441d853908ca))) (q (q (w 0x17ec3ca86211a9b 0x3606447856b0ada 0x104c2298091016d 0x1b3c48c86a707fe) (w 0x21646c082750c36 0x165c2a7854d1a5a 0x22cc074883b0a72 0x17ec322856b0ada)) (q (w 0x17ac44985230f2a 0x1146274d85911e 0x119448c81a702c2 0x313e1cb883b0a72) (w 0x361e36786ad01e9 0x187c13a8c4f1a61 0x15ac6c285850c3a 0x17ec45986450ada)))))) (q (q (q (q (q (w 0x64440f8b0d112e 0x17ac449852310ee 0x220c3ca87ed111e 0x362605681609b0b) (w 0x21a4195811d1246 0x150c29384ed09de 0x362e69688590a8e 0x2f4448c828d0c79)) (q (w 0x362c2eb88070132 0x15342b6856b10b2 0x165c2ca8d2d0a9e 0x148c3ca883b0a72) (w 0x36362f58893111e 0x353407a81c70709 0x153c2c286af153e 0x20ec4a3861f0f66))) (q (q (w 0x1f141db80e90bf6 0x21dc40f8b0d112e 0x224c44785230f2a 0x2646184d8f8bd6) (w 0x2f44358801d015a 0x14e448c86871686 0x2b46b84c319076 0x71c0af80430082)) (q (w 0x16442a7861b1862 0x20ec29c864304ea 0x224c44785230f2a 0xff42544c318bd6) (w 0x9dc0eb87290b4a 0x1124627870b0dba 0x2a7c2b685850c3a 0x14e43e28d8f1862)))) (q (q (q (w 0x36341db85fb1076 0x207c58688971106 0x17ac449852310ee 0x36146988795111e) (w 0x35c63f681911106 0x2c3444b8c311b1d 0x30c61db8877103e 0x1dcc04280290de5)) (q (w 0x4740b0803d008a 0xf6461888591536 0x28cc4768c210a9a 0x3646b88565150a) (w 0x207c58688970bf6 0x224c29188770322 0x1e543f6888f0bd6 0x11b44cc4c3181d2))) (q (q (w 0x161c30e861f08ca 0x14e445986450ad6 0x3d24ccc5fb1076 0x187c3d98d718d5e) (w 0x26642fd883b128e 0x14e413a8d869b0b 0x11246b8837c9b1f 0x363c54f85870c3a)) (q (w 0x17ec41d85391b0a 0x7a40f9899903fa 0x21dc40f8b0d112e 0x129c4344d71911e) (w 0x1534236861c9b23 0x26646c88d711b27 0x207c58688970bf6 0x223c0f981e910ee))))) (q (q (q (q (w 0x3612698c8831a62 0x207c58688971b1e 0x7cc0f481fd10ee 0x28cc6108d91111e) (w 0x207c58688970bf6 0x2f126b8c88f10ee 0x36164038ae30486 0x251c6cac4491a1d)) (q (w 0x28126cbc83b0a72 0x366613a8a058d8e 0x35c46c885391b2e 0x28cc610858f0a9a) (w 0x225c2fd8d310aca 0x21dc0c8881f161a 0x7a42f588930a46 0x223c3f68c3103e6))) (q (q (w 0x2a7c6c7861e9a63 0x7cc69885890b16 0x17ec61881fd03d2 0x64440f8b0d112e) (w 0x30c63f6888f10ee 0x17ec32281071b01 0x114a698cb0d112e 0x1b3c1ff86a7010e)) (q (w 0x34c430d82751232 0x22cc41d85390a9e 0x17ec322856b0ada 0x21e4478b0d112e) (w 0x187c2cb8275189d 0x223c29187950c3a 0x21a698c5eb1126 0x15b42b58d310a9a)))) (q (q (q (w 0x225c2fd88b30c8a 0x3512043c88f161a 0x112448c863d020e 0x36441d8539128e) (w 0x34c643b8b0d112e 0x2f443708099052d 0x20ec29c89190d0e 0x201c06c8ae29a8b)) (q (w 0x21dc0838d45051a 0x34c46b8c287103e 0x165c2ca854f0ada 0x223c2918b0d112e) (w 0x21c2f588930f2a 0xf9a698c877103e 0x71c0af8d81808a 0x1b7438c81071a9a))) (q (q (w 0x20ec29c89470892 0x225c2c28a9f0a9e 0x223c2918877161a 0x363e2f588930f2a) (w 0x2c2c403808f0825 0x1040808ae312ca 0x9d46a281c702be 0x2a7c6c782870c36)) (q (w 0x20ec29c854f0b0a 0x207c586889701b2 0x1e54447852310ee 0x201a4b2c5eb1126) (w 0x313c083828d15c6 0x187c2c882870ada 0x36469889650c3a 0x2c4c58688970bf6))))))) (q (q (q (q (q (q (w 0x224c3ca888f0a46 0x21dc40f80870bd6 0xedc2b5859492cb 0x2b8c6c9896495c7) (w 0x2c3444b85fb010e 0x224c2918877103e 0x220a043c88f0bd6 0x313e51989659a5a)) (q (w 0x207c58688970bf6 0x2592698c859111e 0x36524b2c88f0aca 0x28126c7c83b0a72) (w 0x47454d4d938a72 0x364c0e3815b1b2b 0x2a7c6c7894704ea 0x225c2a7854d12ca))) (q (q (w 0x2b8c42c881f161a 0x64461880871a62 0x224c3f6852310ee 0x343a4b2c88f0bd6) (w 0x18742cb8449072e 0x21c6988ae312ca 0x225c2fd883b0a72 0x21dc0c8881f161a)) (q (w 0x223c2f588930a46 0x251a043cc310fda 0x9d46a249659a9a 0x19f24b2c81f12ca) (w 0x36444b24ae38122 0x4242c3854d153e 0x7a44cc81fd0ee6 0x207c586889703e6)))) (q (q (q (w 0x35c24b2c88f0f2a 0x344c30e861f08da 0x225c2fd899912ca 0x17ac4498523161a) (w 0x223c0f981e90f2a 0x36124b2c877103e 0x9f454d811d046a 0x251c22f84491232)) (q (w 0x7a406c883b0a72 0x7f43b9810903e6 0x2a7c2a6896510b2 0x17ec04385870c8a) (w 0x64440f8b0d112e 0x366444787ed10ee 0x2a7c0f981e90a72 0x2c3444b80870b0e))) (q (q (w 0x223c43b8191103e 0x161c3228d910fda 0x207c58688970bf6 0x644043888f10ee) (w 0x17ec6cc861e9333 0x14e440f8b0d112e 0x225c0f981e91166 0x1fb4447881f161a)) (q (w 0x2c361fb84d49537 0xf7c54d8499087a 0x4244b288591332 0x207c04381fd0ee6) (w 0x21dc44787ed0322 0x6466bf8806810f 0xb0c26586d11565 0xa1c0d58d2b0582))))) (q (q (q (q (w 0xbf433c82fb158a 0x20ec29c82ed01de 0x223c3ca84bb0c7e 0x25c4c843df8bd6) (w 0x166c30084110826 0xf841ed85850c8a 0x223c41d8539098a 0x159444149658f2a)) (q (w 0x13042ca8d8b1333 0x173c31d845f12ca 0x1e542a185490566 0x17ac449888f0a46) (w 0x57a54dc3df103e 0xacc31d4c31838e 0x150c2a484c708be 0x1524159890a9a57))) (q (q (w 0x58401a815a9a63 0x1f0c4c881a919a2 0x34ac2518d3107c2 0x2a6c5628b130b9e) (w 0x148c3ca883b0a72 0x17ac4498897111e 0x281254dc3df103e 0x14e456986450c06)) (q (w 0x2b4e043888f1076 0x23404c8b17100d 0x132a668c4bf082e 0xe746688d2b873e) (w 0x2b4c24e84a31932 0x7cc2c3858b103e 0x20ec54d81fb03d2 0x1fb42918795010e)))) (q (q (q (w 0x225c2f58893111e 0x207c15988aa9537 0x2b4e2a1854901de 0x353c31d82b30cf1) (w 0x150c2a484c708be 0x17442f584bb0c7e 0x348c3ca889715a6 0x2a6e0438a9b10b2)) (q (w 0x3dc379cad70de5 0xf943b983d901b2 0x17ac44985230b2e 0x180c48c4ad3911e) (w 0xf6c2c486450c02 0x334641d853907c2 0xacc698c5cf0c75 0x152466884c508be))) (q (q (w 0x7cc0f488970a86 0x223c56981fb103e 0x1fb40438a9b1a46 0x132c6c689989537) (w 0x224c44785230b2a 0x3f457949998bd6 0xf942c28773153e 0x3641ef881f1332)) (q (w 0x12ec31f86150ce6 0x11a44b28947050e 0x2ff21efc5eb111e 0x128c1ef81e90b0e) (w 0x11a44a38965093a 0x15342a7883b0a72 0x313c44743df911e 0xf7c42c8d230bf6)))))) (q (q (q (q (q (w 0xc4c081877287bf 0xa4c0d3881f109e 0x286c15f82751232 0x36441d85391166) (w 0x12ec31f86150ce6 0xa1c23584631a26 0x1e541ef861d0c3e 0x224c2fd888f0a46)) (q (w 0x21c54d8d230bd6 0x7ec17b40878fda 0x1524174819687bf 0x226c0cbc5e30a8a) (w 0x19a44fd4585810e 0x26660538bc492cb 0x356a2c2c58510ed 0x226c2a28549057e))) (q (q (w 0x18724fdc499010e 0x34c250dc5fd0892 0x131c17e845f050e 0x1e542a1854901de) (w 0x357440f4a9b8b0a 0x2a6e043889b1536 0x1524176867b1a79 0x12ec043889b0a8a)) (q (w 0x2a6c15f85eb0b0a 0x2b4461823895a7 0x2d144038d9502c2 0x2164569881f15e7) (w 0x223c3f685231a92 0x2ff62f588930f2a 0x131c26484631565 0xb1c3788bfd189f)))) (q (q (q (w 0x1614043883b0a72 0x2b4c54d8897111e 0x357c44d4a9b90d2 0x2bcc42c4ad3810e) (w 0x2a6c6b5881f1a92 0x224c3f685230b0a 0x2bce3ca888f0bd6 0xf943b980f90de5)) (q (w 0x36457984c907b2 0x16144478d6b103e 0x1bce4348a9b0f2a 0xb746ad49fb93f6) (w 0x2a6e24c85450a92 0x1bcc4fd8d6b103e 0x16143ca80871136 0x187c1de8d248de7))) (q (q (w 0x27ee41d85390b1e 0x27ec30d8d950469 0x10dc21d88c30b36 0x352442c81f303d2) (w 0x148c262846b08c6 0x207c56985eb1126 0x223c3f686f303f6 0x21645a288070b0a)) (q (w 0x1bcc0fd881f1a92 0x34d24fdc88f0fda 0x162c261861d0bfe 0x14e44fd83e107b6) (w 0x7cc0f485851076 0x1bcc0fd881f15a6 0x201a4fdc88f0fda 0x17fc5a2861f051a))))) (q (q (q (q (w 0x118c1ed858b1232 0x27ec26384c919d6 0x20ec29c8d4910b2 0x2b4c0f981e90b0a) (w 0x1fb437981fb103e 0xa3430f4585911e 0x2b4e48c89fb8bfe 0x226a2c2c58510d1)) (q (w 0x7ec2c2881f1536 0x223c3f680870de6 0x16166938882810f 0x155a379c4851a9d) (w 0x159416d47ed8732 0x2bce0d189189537 0xbda1c5c52f0715 0x13225fec29303ee))) (q (q (w 0xcac4914cd19566 0x21c6a48d549a47 0x34c66aa80869a4b 0x11ca0c8c0990321) (w 0x129c69ac6df0e46 0x34f6692883b0a72 0x15142a486610ca5 0x232c1cd8d3c8ca7)) (q (w 0x12943ca81911246 0x225c43b86531136 0x16520c8cd250932 0x14e41798d0f072e) (w 0x163a69ec88f1076 0x7dc66c8397073e 0xb0c1608d3d05fa 0x223c41d85390c86)))) (w 0x34f669284a5094e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32039854985043496312889349),(4,1805979735667294212),(6,1053962173398220933),(7,9664757776),(16,15089819494550180372486),(54,16040198287),(67,1925288),(108,1925297),(133,140204713033921),(134,69822476674246443893792855),(135,436884902009765913),(136,4612122914324513988628),(137,9445872513900345131213),(146,1315075283132653572),(147,1315079681447600132),(158,810742502202318980),(162,1324083581899038726),(163,1324114368627277863),(164,1324114368627269638),(169,126455515512999),(177,90713736257586),(178,9445881518899099844731),(179,18777597050402363529304283675741339692),(180,1108020211259736230),(181,6789194545579406041221),(188,123706870472837),(191,4685909891720273322016),(194,130857454854319),(196,1806001728584532012),(200,1058414088596152405),(203,17114685665),(205,2150190453584401461496005454520324),(235,27112816739),(250,292766964148019217),(268,105564995911824),(269,9408979025203169960124),(273,1842004136921817106),(275,846779546632364201),(290,846777897163456660),(291,1112492474403037348),(295,626465669077027716290032435348),(298,9408961004756541432034),(317,37782916774043436552929324),(321,9298023808193998979227),(337,1053946228801650850),(338,9335106447525834768546),(339,1139539361270186146),(355,174830805057599),(356,1098984424568430756),(359,1053948428495978658),(360,9408893426020367302818),(365,69826371108951),(369,1148555356550946997),(385,2398315446753254703125),(387,1099008066618826916),(389,129757941899301),(396,1081411),(401,13221773444),(402,13355991172),(403,14161297540),(404,1859716),(406,178125984538628),(420,1468229559387799623),(421,1468220762757849094),(422,1468229558850871302),(424,15436726471),(446,15053020595190753755202),(448,13758644356),(450,3837138962656239230993),(451,13892862084),(453,135255702692009),(454,14698168452),(455,30830486412040401280090116),(456,119860593524899),(464,9445872495206566863053),(467,633896030576569881606447734944),(469,108313439240333),(479,38387453479846891496267846),(481,6936804533563641110676),(482,9335174032859749425336),(495,508942496182009897),(515,14351972260597132320786),(517,14631469267),(532,990910679573102740),(536,9261364524272049627284),(551,53332421533776),(568,26643054691),(624,26106183779),(632,129757942939812),(635,1071984270166614182),(645,1121531562716471480),(646,140754200232120),(647,1121531563521802424),(651,1071984270166769830),(681,1639378441600868396),(682,1639371844329504812),(683,1639378441399271468),(688,138554371571884),(697,13503521126143398363182),(698,13503584177088541343783),(703,131407076245678),(704,139654017433774),(706,130857655672934),(757,2040043),(762,1153058409375531192),(763,12950091770787864870978),(770,15053110685878018850874),(777,1144052860663316666),(779,136903963353298),(788,9187550532977523703905),(796,1153060608667254972),(798,382838957635182617),(809,1148557008972816606),(812,1153061708313116862),(813,136901345706132),(830,2804215883863232135172),(831,1751936540138848260),(832,1769950938648330244),(833,563017031214342189),(834,13355376722),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,136901613502528),(841,3318025),(842,3350793),(843,3186959),(846,25389877416323669033009156),(847,3318037),(848,3350805),(849,3186971),(851,3318043),(852,3350811),(854,3318049),(855,3350817),(857,3219749),(858,3252517),(859,3285285),(861,3350821),(862,3186983),(864,3252519),(866,3350823),(867,1769972931565568044),(868,1787960941393371154),(869,1783483730447679532),(870,1801471740275482642),(871,1819512527466643500),(872,1842030525603495980),(876,1819486138784964626),(877,14352044320389790793794),(878,14499618272979467206722),(879,14794766178158820032578),(884,3350845),(885,3187007),(888,3350847),(889,1153060608600187093),(891,3252549),(892,3285317),(893,3318085),(895,3187015),(897,3252551),(898,3285319),(899,3318087),(901,14942340130748496445506),(902,27381252195),(903,13355376725),(904,16913375373),(905,1148557009912430780),(906,3219821),(907,262472305868950137102397882384),(910,3318097),(911,3318109),(914,3318111),(919,5704802357),(920,1081451),(922,11275370536),(923,14228160596),(924,12885983296),(925,16912515196),(927,17046732926),(929,3285357),(934,1081456),(937,1081430),(938,15436120166),(939,1081368),(940,15033466976),(942,140204712665261),(943,37783101318059662709923844),(947,136901815607429),(958,1148554809747972277),(964,12080676916),(975,127005942497455),(977,123709823819986),(979,9408965514402811355326),(981,137451705696443),(982,73752813807609391681863740),(984,9003002018649834012820),(985,15053034108739421585474),(987,1139534415078375572),(989,9445881510650816430255),(991,13355434071),(993,37480722203628425615786028),(994,68725181653069),(997,76473192180267822750122129),(999,5172638446277990141194655717916862),(1001,123314344747336099095494722),(1003,1153060609204068533),(1008,3837386660635610390535),(1014,1639378441399312428),(1021,2150098844208105591415719610859524),(1033,2150098844208105591415721020260358),(1045,1117012568181407864),(1047,1044962122311188646),(1049,1044962122311188649),(1051,77380587633871627382128813),(1054,1035926878865449012),(1055,508942496181780497),(1057,73751264213560905203613829),(1059,16644079736),(1061,73753182904654541010337960),(1063,4169432557562009690129),(1108,463924093772251215),(1109,1139548160517644476),(1110,46732801212441),(1111,101167217877125),(1112,846777897163497605),(1113,69827377741886),(1114,6308946005),(1115,9408979023553500029150),(1116,69825297276990),(1117,77077323026176458423279776),(1118,136905708282040),(1119,572024230469492798),(1120,1013432525396541492),(1121,6308945971),(1122,16711950520),(1123,5192923331459341326499108607402132),(1124,9445881522748330311893),(1125,50583374045204),(1126,1157564209166024768),(1127,1157562001754161216),(1128,1134995625105686592),(1129,977380083239649332),(1130,1148553160883421371),(1131,119305065463832),(1132,9408979022452780179644),(1133,1116981226327769152),(1134,1157565308677881920),(1135,1157562001888608320),(1136,9445881522748867182780),(1137,1148557007965921461),(1138,292766963879641105),(1139,9445854497302006997205),(1140,1148541614803321025),(1141,77078356174465470442569944),(1142,4464621033075656753200),(1143,1157494381789249600),(1144,1153058408301527209),(1145,15637348376),(1146,128105990062120),(1147,101716167491608),(1148,101709120864280),(1149,184665178586120209),(1150,1153060609606779061),(1151,9003024536647971258573),(1152,9445881522748867313852),(1153,9408979022453115945148),(1154,9113790554088039424148),(1155,8633945523490613698722),(1156,118761551667348),(1157,42041906573270440252408935167459459104),(1158,136905774579798),(1159,136905640345652),(1160,1121515065813467188),(1161,8744810635517391839394),(1162,139104663568468),(1163,139104663273524),(1164,262470492037476332793191841836),(1165,5192923329947815094563755007525026),(1166,1139529467276443796),(1167,118761551708308),(1168,1022420481855627428),(1169,47834460618772),(1170,139105066270744),(1171,1071984270166769833),(1172,139100570427540),(1173,1148546560659128482),(1174,9003002016999425859732),(1175,8117526762519073726612),(1176,9408979025203170181304),(1177,1044936279962443912),(1178,69825498669118),(1179,90713736257556),(1180,382843355748802580),(1181,9408961008054002262200),(1182,1153060609606820021),(1183,508942496181854240),(1184,436900847075991577),(1185,6493974569610265034885),(1186,88515048603696),(1187,69827377725500),(1188,9003056067342652514500),(1189,136901613223960),(1190,1121531562716496056),(1191,7121289990348647751840),(1192,9482747966750613733440),(1193,127558517170340),(1194,563003285440167968),(1195,1044959372659425413),(1196,45633759518740),(1197,136903493566612),(1198,563000534983155732),(1199,495453140528291910),(1200,2271904730338006202848682145497134),(1201,1148557009912447198),(1202,140203504967873),(1203,2150190453584585897409895756611588),(1204,1099008067021586501),(1205,7121298999747529801873),(1206,76171329700799479589470404),(1207,76171071437359852419358856),(1208,76170960756907506736398469),(1209,140754200363189),(1210,572010484829143110),(1211,563017029805154357),(1212,1126021967399051474),(1213,9335151507164628623556),(1214,71334740861516985945653381),(1215,5839167558),(1216,238708374114467845),(1217,129208187003049),(1218,71333560125763488272449669),(1219,139100570427525),(1220,9224471042172615540923),(1221,69827377856604),(1222,1126004373065261210),(1223,9445881522749001547966),(1224,32039854985043497856811012),(1225,140204511707358),(1226,382851601616109593),(1227,1153058410180968617),(1228,123709823819957),(1229,436884902144081945),(1230,4612122903329531928601),(1231,9445854497302812360917),(1232,562985691106377760),(1233,4612194960922965778464),(1234,37783101264002721608179737),(1235,1148555905367113890),(1236,77379886400858658216100000),(1237,136903760986196),(1238,1121515615501844520),(1239,9445786914167316676770),(1240,563017031214440493),(1241,508960090515308561),(1242,1787965337157812228),(1243,563017029805252677),(1244,414377898519330836),(1245,1121526065158439108),(1246,9445602264933595480209),(1247,9445602263833815408807),(1248,572010484829167686),(1249,572010485164728400),(1250,22542136057873),(1251,1144051206965936180),(1252,277331515939624790701357154348),(1253,633901773896676370955582980116),(1254,1098981675520925860),(1255,8634116660276118233255),(1256,990895284665188492),(1257,414377898519330841),(1258,67623992074260),(1259,4612100396326712680473),(1260,475423382946137693177195593753),(1261,563009333223923732),(1262,14610298737421724516418),(1263,8633945525140149616802),(1264,68725651431484),(1265,563000536661000252),(1266,9445746396616224669841),(1267,140202498285778),(1268,382843355278901268),(1269,936845489248239752),(1270,9445602261634255282336),(1271,9002839869819446468756),(1272,382835108740366361),(1273,869298644079460476),(1274,1139538264241578148),(1275,108307600261140),(1276,869298094524989600),(1277,68726724976693),(1278,414379000178581529),(1279,4612122915425703338009),(1280,1107989974287294630),(1281,563003286044188704),(1282,3910998008641085620268),(1283,9408965512754617868478),(1284,1148553160883396798),(1285,140204243247199),(1286,508942496047636512),(1287,8560262142083107954821),(1288,508960090381090833),(1289,120960776315013),(1290,1098999269854716114),(1291,1144006670839177256),(1292,828761849185075333),(1293,68726725271643),(1294,139654017376430),(1295,9445854497302812360929),(1296,391859901389250585),(1297,1099005867595505828),(1298,1067415241476603952),(1299,1121531562716496053),(1300,495453140528324678),(1301,5192876272810894574414864539975825),(1302,5192928278684144909916849378164881),(1303,9408839390520346411162),(1304,7674633757517434462344),(1305,572024230469492830),(1306,9445854497301537136824),(1307,136904701427878),(1308,8117414164280642797713),(1309,633897540553135672388972970128),(1310,1153058410180960440),(1311,1053948428361777314),(1312,9445881521099733999806),(1313,9445786914167316562065),(1314,314470321470415540720478142508),(1315,134702254981172),(1316,1153061709118619870),(1317,16711876792),(1318,554003234286264390),(1319,9445746396616225038496),(1320,9445872500154570481824),(1321,69827377872990),(1322,76473265944736015861588117),(1323,9445746394416664912032),(1324,73753072152125359902728340),(1325,140754603188446),(1326,972894630654935133),(1327,136904701575352),(1328,77380329122716427379663008),(1329,77379886400858658551644305),(1330,633896029395852146902847193233),(1331,1071953480082833553),(1332,9408979015306088816830),(1333,9335178535359395406012),(1334,1126004373065261234),(1335,1148524020201046182),(1336,846777897163235461),(1337,990895284665188500),(1338,1099002567047020653),(1339,1035944471051493460),(1340,9408979022453182972082),(1341,73753035168549275071447188),(1342,1153061708783009985),(1343,1143993478645424169),(1344,1108016912322150575),(1345,9445881522744840306863),(1346,4685981960860727042096),(1347,9408965512753543889007),(1348,79169199677481),(1349,8117414159882596286597),(1350,42041784819391696973237511897744130128),(1351,79168125870104),(1352,1071978770998018193),(1353,1134986279256465449),(1354,954842291477291049),(1355,1324083581899038729),(1356,9335106449725394895010),(1357,572019281996005463),(1358,311992929976338370547801489474),(1359,69827377872958),(1360,76771438557433324471173196),(1361,1130537662727880868),(1362,633902378211967181993612247202),(1363,103908211294240),(1364,9002857885867424759941),(1365,9445881522749001416894),(1366,1076490610653593648),(1367,752191854459879465),(1368,8633945523490613641361),(1369,123314603042287727034376258),(1370,8275537589216073184804686313168962),(1371,1040435979876712614),(1372,62129588469808),(1373,14161600599),(1374,9150454357554480742416),(1375,959376134184910997),(1376,10804731924),(1377,53332421550148),(1378,572010485097603104),(1379,633902377326325248143867379760),(1380,9445872510600199241915),(1381,37480611392548597437677612),(1382,105563921317904),(1383,8275532635339373413657462557933634),(1384,981897982156210240),(1385,20771378196846996932004104412875571244),(1386,1144034165945630846),(1387,936845490254913669),(1388,9408979023552426025150),(1389,121501739794452),(1390,1067415241476603984),(1391,9445881489759759892640),(1392,572019282063188035),(1393,210472778815035258179799793668),(1394,7637744768020833730696),(1395,70730204146703035830247557),(1396,508960090381459488),(1397,62129588469840),(1398,16912310332),(1399,14314961665113761153068),(1400,623996741465658408674394505376),(1401,2150158270771006118243477641109550),(1402,8389484636),(1403,68725651243067),(1404,1117007068609519736),(1405,4169432591651031081001),(1406,69827176046639),(1407,6174711875),(1408,9408979022453853921468),(1409,1098981675319459988),(1410,277330608654923736974124138512),(1411,4132476041012858945552),(1412,1098984424568430740),(1413,20771337580031890127038055711911231492),(1414,8302034753247350358161),(1415,68725651152941),(1416,68725651284027),(1417,382828510462550021),(1418,3837386691975785865248),(1419,139101174407316),(1420,139101174407332),(1421,168797668150216573936684183442075429158916),(1422,96114288681857373589422126),(1423,8523702366),(1424,69825297129531),(1425,1157565308946219072),(1426,1157494381789184064),(1427,134702322122836),(1428,9445872513900345000045),(1429,572024229395554336),(1430,572025876515348512),(1431,1613989),(1432,5172638446277990208748650128474302),(1433,9003002017000365523125),(1434,69826370846779),(1435,14905446628855839596585),(1436,1139544858291372180),(1437,571992890025566240),(1438,119860593524822),(1439,4649056922773817245740),(1440,9408947493957323702462),(1441,50583642480708),(1442,14295769269),(1443,131400163344478),(1444,7674638256168252850309),(1445,122408425186410819356295234),(1446,119688342092277903713206338),(1447,563017029335531597),(1448,121502545199136),(1449,436899746557460497),(1450,1098981675520925859),(1451,1098984424299995299),(1452,68726725247067),(1453,562985690770808864),(1454,103912238317660),(1455,972890232742617221),(1456,139654017458350),(1457,9002970478057132277924),(1458,1468220762757849127),(1459,200665972908036),(1460,864784046919589952),(1461,9076653869361316356265),(1462,130300517253180),(1463,8744801644812892143752),(1464,563017030878896181),(1465,309521886191391401975291953189),(1466,9445746397715736682656),(1467,1153045214162182304),(1468,572025879736934494),(1469,15436865735),(1470,9187451443338951557268),(1471,1153061709319880894),(1472,9335065929974743072916),(1473,127556503502957),(1474,9408979019154983493822),(1475,4169450606599229276177),(1476,136905708208312),(1477,572019281996005438),(1478,1044942874816946247),(1479,135805256892580),(1480,9003002020299101733012),(1481,1148557008100139198),(1482,9445854496202495418552),(1483,19949194593122984313012228),(1484,5132053810961823121390707389276308),(1485,136905037242564),(1486,6457112614906776092808),(1487,959367887847833733),(1488,120960776315028),(1489,136903963353236),(1490,131407076384942),(1491,11769500150070453567554),(1492,77380661348778230601416866),(1493,1315079681783144452),(1494,797199263834407016),(1495,136905171460193),(1496,414377900465627161),(1497,4685981953163004616783),(1498,5192928284428424143503154749046957),(1499,1153058410315284664),(1500,1107989974488645798),(1501,1148557009912316094),(1502,101167217918085),(1503,579414276066963901516975718545),(1504,77078245480481981489201327),(1505,8781690634855623934039),(1506,123709823819924),(1507,9445872506202488479932),(1508,99517077823528),(1509,122610311659660),(1510,563003285842878496),(1511,563000535318634528),(1512,52232909922324),(1513,9445746396616225054880),(1514,563003286044188752),(1515,75263934305763913476087968),(1516,68725986992195),(1517,9445872513900345000129),(1518,53330676228116),(1519,1153058410315284696),(1520,139102516822164),(1521,1098981675319574661),(1522,1148545463832297679),(1523,846777897163497620),(1524,69825498636355),(1525,712771),(1526,9445881514501254799550),(1527,73753035303663860895252612),(1528,1153060608667254977),(1529,1153060609606779073),(1530,1148557009979408577),(1531,106115020169237),(1532,1153061708313141438),(1533,1153061708312993982),(1534,563012080190865453),(1535,1787953244006555652),(1536,1153061709319774389),(1537,1044952222545002582),(1538,129757943079076),(1539,1153058408301600937),(1540,1153060607593390268),(1541,1099008066954477781),(1542,508963937866604583),(1543,140754200477912),(1544,140754200355032),(1545,1328598175166021636),(1546,9445746397716005126337),(1547,8302007727800557535380),(1548,1153045214564942040),(1549,508960090515251217),(1550,15101239444),(1551,8302034753247350726816),(1552,572025879736934462),(1553,9445881507354093682848),(1554,81919455436868),(1555,9445881507354093674656),(1556,1099005867930976420),(1557,8302025743848535875744),(1558,140204712829121),(1559,1153061706366836926),(1560,3837206520499544596488),(1561,138554371571901),(1562,9224385468831423414426),(1563,1139538264241610925),(1564,4169459613797343305769),(1565,6308945987),(1566,123153825849411),(1567,562985691106394148),(1568,9445881521099733999809),(1569,563003285440184388),(1570,508960088569397265),(1571,990910679573217476),(1572,8560239617486827618436),(1573,8560329682881567031432),(1574,5132068673496107718019775329861680),(1575,1010196855158174857030877593632),(1576,140204713033950),(1577,140204711993439),(1578,9335065929974743187652),(1579,1148557009039925461),(1580,98410317651988),(1581,101167217803412),(1582,1787985130246430726),(1583,810740302977540228),(1584,1098981675319500948),(1585,12148088980),(1586,140204712902849),(1587,7674714826158011154568),(1588,8560118005452542083205),(1589,8523224517305122979973),(1590,7969952820925654245509),(1591,981901280825409620),(1592,1148544911525953705),(1593,21104030009139818081447655068085469228),(1594,88859885128367218314510342),(1595,15503769769),(1596,136905573990569),(1597,119860593524760),(1598,1148557008301613246),(1599,77380661434355422365843618),(1600,5192923331761572821935160869372066),(1601,119860593524848),(1602,121510330744944),(1603,8560068465856640852101),(1604,9003029034199143522468),(1605,436895897461628953),(1606,563000534513369133),(1607,16040902799),(1608,77380513828852892930793632),(1609,1468229559052197894),(1610,1121530463204868265),(1611,69825498636373),(1612,2515298598550982996049172416266306),(1613,9002961468658854166676),(1614,140754200461481),(1615,16711950517),(1616,9076667380160198467753),(1617,1139538264241643693),(1618,549493036447842323),(1619,70124745022643199228035236),(1620,563017029805154349),(1621,121504558719036),(1622,959366238378991749),(1623,139101174407337),(1624,127557644738724),(1625,42041906573247772561218232999414726688),(1626,626473226744648405331644784657),(1627,77078245480485827631571026),(1628,1153061705090981983),(1629,1004372544080191591),(1630,136904298733752),(1631,9408961008055076266168),(1632,4686036006804967399511),(1633,572025879535558743),(1634,563003285574426644),(1635,110016861820450414577287212),(1636,69826371084375),(1637,106115422920873),(1638,1076422440597127248),(1639,508960089911697440),(1640,1010193228122421062065237540896),(1641,120960574963860),(1642,69827377856572),(1643,103913848479780),(1644,2576128491667288936085707345477676),(1645,9445881522748867125436),(1646,8634089656273022886021),(1647,140204712927454),(1648,9261364524271848161428),(1649,2515281262251981731508037960171586),(1650,4685909894469454929945),(1651,9445872513900345000109),(1652,1022438075987951764),(1653,53332622811168),(1654,12876304794493026664514),(1655,135255904018601),(1656,1112523263144820949),(1657,19948161548430509430849540),(1658,19948751844240868136501252),(1659,163426221028544491710826299398),(1660,32038674249289998237229062),(1661,572010485164728352),(1662,436899197473169440),(1663,1008926177124515936),(1664,262470492037476332790507159556),(1665,139103053660184),(1666,106115020226720),(1667,495453140528029734),(1668,8523224521153615020056),(1669,8560118009301034123397),(1670,1067474069577007252),(1671,262472305979671137239970709570),(1672,1062977068563013765),(1673,4686022496006420889679),(1674,1098981675319500964),(1675,119687567288493311217205314),(1676,13503521126143398363185),(1677,631424986976139924156146090146),(1678,8117526774614708363397),(1679,1022421581635739802),(1680,129208120033449),(1681,108307734503444),(1682,1925214),(1683,15973802153),(1684,563003285440184340),(1685,490945691066671136),(1686,15772475605),(1687,572025878663061566),(1688,1925204),(1689,262474119257666047147430658054),(1690,307041169819187842248950251586),(1691,4685981958661636489264),(1692,810742502202318997),(1693,46732801155080),(1694,39048648499722113351209279037268025404),(1695,129198321074196),(1696,2251609936497372893390938420232236),(1697,20771479616327491572077834781940203566),(1699,28039694196755),(1701,4169459613798484017169),(1704,74357424264358696855126184),(1705,4612122914324849532953),(1707,120960574963733),(1708,990909030102990873),(1709,1148555359906676926),(1712,36574175502955781263065105),(1713,990895282853200005),(1714,2576128492272046993798198600974340),(1715,3837161484502867968005),(1716,292760367078350880),(1717,436884902143983641),(1718,864788446912544809),(1719,563003286044237904),(1721,32989308690468),(1722,572024229798355023),(1723,68725584339012),(1724,1643872141999194156),(1725,382843355748802585),(1726,69826370871355),(1727,139103993340085),(1728,831924723608170158328480210953),(1729,4686036006805369921598),(1731,262472304909615844883737878544),(1732,31433842382078812805603349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf646a2c43d09a9 0x3a417985951a93 0x12146928499111e 0x1bce379866f103e) (w 0x1f24057808d0f6d 0x226c3ca86430de6 0x1bce69284990ca6 0x1f2604687c90f6d)) (q (w 0x8dc2ce88bf0b09 0x1bcc6bf88070f92 0x12142e8863b050e 0x194c44d819110b2) (w 0x223c2a185450a92 0x225c6928499010e 0xe6c69a419190ee 0x6460c888688b0b))) (q (q (w 0x128444d85e31415 0x64469288690ca7 0x194e3298d248323 0x216419580991a7d) (w 0x173c69684ed100e 0x146c28e88831306 0x151c2a188970322 0x223c3ca85eb1126)) (q (w 0x34844414191810e 0x25fc3458343068e 0x1e5441d8091012e 0xfdc26c46f3810e) (w 0x1bcc465845f0f93 0x129c2528b4f06fa 0x65c44d86750bf6 0x14e417680eb0ee6)))) (q (q (q (w 0x185469284991076 0xff42f581910f2a 0x318a379c0e910d2 0x225e0438773811a) (w 0x3643798d05103d 0x201a505c87701d2 0x1e5450580af112e 0xe5c2cb4897900e)) (q (w 0xb7433483149417 0x349406c84a51136 0x225e44b8d309a0b 0x251c30f854d1a1d) (w 0x226c2fd84a7094a 0x20ec29c86f3032e 0x223c43488771a4a 0x65e44b81910522))) (q (q (w 0x187c00f854f0249 0xb5418682870476 0x17ec253837d0d76 0x55406c883b0a72) (w 0x98c44781911a4a 0x343c04c8d7b010e 0xa1c30f89470a9a 0x129c379c2d5061a)) (q (w 0x34144b2889b0bf6 0x36441d853904c6 0x21a443b8d25010e 0x225c44781910f2a) (w 0x65e0cb881f01d2 0x153430e83970b1d 0x64469e89469a0b 0x34846ad889a9a43))))) (q (q (q (q (w 0xbe405782bf0132 0x12642a285490522 0x6443ca88691a4a 0x1bca0cbc197112e) (w 0x17ec25384a50202 0x207c13189651136 0x36441d8539032e 0x21a443b8d25010e)) (q (w 0x225c44781910f2a 0x6461438c5881b3 0x65e559854d0b1d 0x366434865301b1) (w 0x14e616182c10d9d 0xe2c49185a712d1 0x34b443488590132 0x14744418983100e))) (q (q (w 0x151c2a180d90a36 0x224c44780870f2a 0x159428340878bd6 0xe2e52688be81b3) (w 0x2fc22a1c3fd169d 0x13c22a2c66f091a 0x5121aec35d06aa 0x166428145478d8a)) (q (w 0x17ae2b28a330a93 0x194e34386e10531 0x2d4a379c5270a21 0xacc189479588d6) (w 0x207e5ff86ca900f 0x20ee0e381cb0a05 0x165a1f4c71d07d1 0x10405848598356)))) (q (q (q (w 0x21de01c815e90d3 0x1652441c34d006e 0x20fa447c3c1076e 0x12d466f483f81d6) (w 0x225e00f81609127 0x49a44dc3bb0871 0x57c0ad80ad1ad2 0x1a2c1a3843892cb)) (q (w 0x260e2a6859692d3 0x11245a147c58f8a 0x293637e837d065a 0xbda5a1c34712fd) (w 0x2d4e36c827d04ee 0x15040c386cd0b49 0x1bf41968ace97e3 0x113622685a4959f))) (q (q (w 0x10d462cc3bd14a5 0x3ac0244cdf894e 0x34860e3815a8093 0x1a2c21c804110ed) (w 0x346668c8b349a4b 0x1b2a5f8c53f17e1 0x18823a5c74b1a32 0x209a68cc4650bfa)) (q (w 0x1b62696c8191126 0x7040a44d3184fa 0x1b6a69ec15d02c2 0x11cc4bf87210776) (w 0x104c20a839b17a2 0x12fc0574d3f87fa 0x353e1fe84131a9b 0x10e46aac03902b9)))))) (q (q (q (q (q (w 0x174c59c4d5b8082 0x29a616e8a689abb 0x1b626afc72108e5 0x19126b4c12702f6) (w 0x17fc6634d718bf2 0x1b6c48c873d198f 0x17fc30f4d7b88ca 0x361618d867c9aff)) (q (w 0x357e36d8d7b1abd 0x1c6c1f3858f1119 0xcb429d853d0dee 0x10c02284bf1322) (w 0x10e405880af0776 0x10545e8831b0736 0x1c6e45a83fd0826 0x132a663c28b198d))) (q (q (w 0x35ee3e98411072a 0x34943458bab1ab5 0x4ec39c4d258d76 0x11b46aec8251aba) (w 0x356a6c5c81d06fa 0x2fc435b8009024e 0x13fc323400982fa 0xbcc0ae817d8c06)) (q (w 0x2fc635c8bab166e 0x16940d3864105ed 0x5845a984fd024e 0xe3c35c8bf102be) (w 0x1d2a5f8c3bb0d12 0x2eac17981fb0d6a 0x356c44181a103ca 0xeec0598bf1068e)))) (q (q (q (w 0x2469287090872 0x13ec13b85a48e97 0x14e43018b3505f2 0x16925f8c1ef166e) (w 0x25945a9864109fa 0xe3c35c8bf105f6 0x1d2c02080ad0d12 0x2342558d8b0c83)) (q (w 0x2fac69280090e66 0xeec11580970122 0x22d422483fd0872 0xeec00487d30e36) (w 0x2fac69288b50872 0x8ac38d80970122 0x262c6ae474b87fa 0x2074252837d073a))) (q (q (w 0x2d4e1ba8a4c92cb 0x2344b28bf18956 0x1ccc45a84390776 0x25c0488beb1a4a) (w 0x1d2c208822b0e36 0x19024b2c81d07fa 0x2fac00484390776 0x2fc41fe80970122)) (q (w 0x1ccc21c83bb0012 0x25c0488beb1a4a 0x22d44b2800987fa 0x1972320c22b0e36) (w 0x178c3038821199a 0x69c0d1816092cb 0x2d3c31285ff052e 0x12641158965104a))))) (q (q (q (q (w 0x69e208839d072a 0x220a14bc0ad0995 0x1adc1a38d5b1756 0x1c2437086e50cfe) (w 0xba40d346e19a4a 0xdf41ca82970dc2 0x10e41dd881d104e 0x25c0488beb1a4a)) (q (w 0x1d2c208822b0e36 0x22d424d84a107fa 0xe5419641a78c82 0x19040d380ef0996) (w 0x2445f58d250dfa 0x1044115871b012e 0x2c220d3c3fd0e96 0xa5e04682ab0bae))) (q (q (w 0x19060ae8bab02bd 0x165c0f48b0f04f5 0x1c6c14b81a68dc3 0xa5e1cd867c834f) (w 0x2642384c0170cf9 0x10e405883bb002e 0x1d2e45a8bd10e37 0x10541cd87eb0fbe)) (q (w 0x69c4b2c3fd0826 0x10541cd874a969f 0x244a3a5c3fd0826 0x13b4279827302a2) (w 0x138c29382230a2a 0x13843f485a50bca 0x264437a834708a2 0xff4196867d149a)))) (q (q (q (w 0xd0c3d087eb0fbe 0x8ac043832b0776 0x2ce43f942238bae 0x12ac39a898b0276) (w 0x244e1ce83750bae 0x13cc59cc13b0e69 0x25a43f484e30a4e 0x175c3ef89130e66)) (q (w 0x88c19584390776 0x103c1fe8439116a 0x2d3c0488097011a 0x19d426c4223834e) (w 0x18fc3b0891387ee 0x2cc25580e901d6 0x1a2c23980370c2a 0x1b7c1be87210e5a))) (q (q (w 0x1fac3ef85e70db6 0x1f7421c83bb0932 0x2fc6224845f0fce 0x1fcc15c8b391605) (w 0x88c2088bf108da 0x24404b808d0bae 0x69c1fe88b5169e 0x2ce66bd837c8447)) (q (w 0x126c05980370d16 0x1f7c3ee822301de 0x2d3c04880970fd6 0x22d41fe84390776) (w 0xaac58441a7834e 0x175c5a7808d034e 0x15045b8881c834f 0x224c40742238a76))))))) (q (q (q (q (q (q (w 0x11ca584c80d1002 0x201438d437b86f6 0x8842d24b4f8636 0x1d2c38485410a7e) (w 0x2f444348b4f0162 0x104c20a839b0636 0x2d3e45a81a707fa 0x129c2fd854306f9)) (q (w 0x2640044bf1894a 0x2640d388b50fee 0x3402f4009969e 0x156430483eb07ee) (w 0x18dc26c80d50376 0x12342a282b30b9e 0x333604381070cde 0x20143fc837916a5))) (q (q (w 0x356e44d837c96a7 0x357640287f907fa 0x2d4c6ae83730955 0x33344068bf10e66) (w 0x20144008d250012 0x23404c80910ff2 0x12640d383fd169e 0x140469e4009916a)) (q (w 0x246436383c10d7e 0x2d3e0ae81610382 0x2d4e04b80430161 0x3bc26540098012) (w 0x203437088089abb 0xe746ae87f718ca 0xdf43e98411072a 0x353c04b80911a4a)))) (q (q (q (w 0xff43fc8805101e 0x126c250849f0932 0x1b8600481a7116a 0x22d437080991a9d) (w 0xdc02440098012 0x1a5421c80b1015e 0x1f6c04c89648093 0x30020d3c1a70012)) (q (w 0x1e3c3ce879b0cc2 0xbac4c746e18f06 0x56a4b2c5e10af2 0x357a600c1c7024e) (w 0x349623289190516 0x1b1a6afc28b1afd 0x34f435f8715198e 0x7bc0fd8d25068a))) (q (q (w 0x7c0b0815d0382 0xcb238ac39b002e 0x35ee35c8cc78df6 0x362e156866f062d) (w 0x24626c6c1fb1571 0x1b2a6c7c3450282 0x5c44b4c5d98ba 0x2fd63038bf4912f)) (q (w 0x3646009801b02c1 0x364e2a0853f0b49 0x8ea0f3c1e70d95 0xdf26cac11f051e) (w 0x6940b04d978c02 0x159466489909b33 0xb541884d9b868a 0x367e2b6864a9b3b))))) (q (q (q (q (w 0x1b2c6c786c11a79 0x9d43244da182ba 0xa5c20a4da38c06 0x1be419642978826) (w 0x1be61cd84730e46 0x264437a834509c1 0x1be430c85a5065a 0xddc1bd46f98736)) (q (w 0xdee16b87a886ef 0x21c16b87a91255 0x7cc0f486ca8e47 0x11b423289dc9b4b) (w 0x79e0f881e69b4f 0x5720f8c5cf11c1 0x1b2c0f381c119e6 0x35ca0f3c787136a))) (q (q (w 0x79c0ad4d73851a 0x56a0f3c78712ce 0x18140d185a509fa 0x1b8c0f382950532) (w 0x18920f3c787136a 0x2c2c2088605873a 0x1872371c9b51b4e 0xa1c49b4da98b3a)) (q (w 0x36b60d387969b57 0x355621c80371aa9 0xbdc17c81f901e5 0x36be08f82330a72) (w 0x34d26d8c49914b5 0xe6c3e18597097a 0x104c20a8bd11b2a 0x36ce0fd888f1b1a)))) (q (q (q (w 0xe546dac39d0b2d 0xe7c5054db79322 0x224c3ce4a0b9a6a 0x36e452d887e9b73) (w 0x317e0148c5e9b77 0x36ec3c786610f39 0x11245054dbb8932 0x36ec3cd4a0b911e)) (q (w 0x2acc6da837c9b77 0x165c1ce87c29b6b 0x47c11982fd0982 0x36346da80211aaa) (w 0xff46d981fb111e 0x8cc6aa4db58936 0x1f4c25f802105fa 0x223c6c68db50822))) (q (q (w 0x36d61fe8db303f6 0xe743e1828f05ed 0x223c61c85970c86 0x36bc6aa4dbd83f6) (w 0xdf438586af0042 0x10442528dbd072a 0x36cc6da8a0b1b76 0xff40fd8d8d111e)) (q (w 0x36b445a81a70f0e 0x36be4b385029b5b 0x1e726d9c66f10fd 0x96a5c9c2d51726) (w 0x20626dac119022e 0x209a6ddc6630cc2 0x1e126d9cdbb1b66 0x12643ce8a5b0cc6)))))) (q (q (q (q (q (w 0x36b445a81a70f36 0x14f43758b1c9b77 0x1c842a081870306 0x10541cd84731a6a) (w 0x129425383fd0826 0x36b40d387870942 0x26420c3cdbb116a 0x1e3a239c4a7094a)) (q (w 0x61c0468785199a 0x12846d68499034e 0x69c3cd8dbb116a 0xdf44478554830f) (w 0x1c8644d89908dd7 0x2c763c382210cf9 0x5042558a450a0d 0x1b7448c84710e52))) (q (q (w 0x1bf41964a4593ba 0x13840a085069b5b 0x36b4368832d0dea 0x1be42d28a450782) (w 0x8dc08f828d0c32 0x11a458e8d930472 0x10545e8841308da 0x2bb2522c3fd0f0e)) (q (w 0x1e1c11687210c2a 0x1be421c422d9aaa 0x29141168d93046e 0x2f44209846d08d2) (w 0x8b61fe8787082a 0x7043c98da1169d 0x5842d0821f052a 0x5c11c823b02ba)))) (q (q (q (w 0x11b411680010242 0x1e1c209841517a2 0xe7433e422d87fa 0x8bc2ce840f0c46) (w 0x26c1fe82311aaa 0x369a311c7870126 0xff46aa89b51136 0x19f63c380930136)) (q (w 0x8bc311841115da 0x8b41fe86150462 0x18941ce86ea845f 0x2c4459b8d19191a) (w 0x1d1c1fe8d930522 0x178c16b86568463 0xa340f3838e8c47 0xdd437184390466))) (q (q (w 0x2fc4118832d06e6 0x1e1c01086890dfa 0x8bc6c980930136 0x24e116840f07fa) (w 0x1e1c0f3c89b1539 0x18141fe8d930463 0x355411989471a32 0xff4117840f0126)) (q (w 0x69c45a8187045a 0x18941ce89908c0b 0x8cc302849f0936 0x1e1c20780931aaa) (w 0x8bc6c9822d0136 0xff40d388b5030e 0xff40108d5a8127 0xd1c06c40218f0e))))) (q (q (q (q (w 0x187c23885550286 0x1ca425585fb0b4a 0x369c38586dd0e8a 0x11a41fe8d930f0e) (w 0x8444d846d0892 0x11b433e811f0466 0x364c04984110892 0x22d40d3822d045e)) (q (w 0x10e2049c3fd030e 0x1b7439484ab02fa 0x1e1c38586c31a7a 0x326410240d982ba) (w 0x10e417c807509fe 0x36425e84bf000a 0x34f40bd818104ee 0x1b64698815d02c2))) (q (q (w 0xc00f80170032 0x1b0c36b86f5065a 0x2f443c3870b0db6 0xff420984150736) (w 0x35a2002c3fd1136 0x46aa8cc70d72 0x10541cd8005000e 0x2002002c3fd0826)) (q (w 0x6643e88191632 0x24c45a81a70009 0x140d38792800b 0x1d60008720800b) (w 0x104c3c38d930b09 0x141fe841517a2 0xff444d81a7116a 0xba45434005916a)))) (q (q (q (w 0x36630385e31932 0x1e5a0a1c1fb1965 0x12f4233879d01b2 0x12643c383fd0826) (w 0x12843cd849b093e 0x1645a81a7000a 0x203c3fb86070c45 0x36443c38db681b3)) (q (w 0x5f4505841082fb 0x1e1c4c8418783f6 0x16e42764205803a 0x1e5c6c68186845b) (w 0x129c252878707fa 0x2c5c3c241878dc2 0x61c0468783045f 0x24c45a81a70f36))) (q (q (w 0x5f42084187800a 0x202461c81fb097a 0x2b6432e87f70ac6 0x201430385e305d2) (w 0x127c24c83fd101e 0x5f2302c49b0942 0x127c3c9879703f6 0x50c3cb417d8936)) (q (w 0x12f425f879d0c0e 0x12841fe817d0822 0x181411786050ba6 0x198c06c4143811a) (w 0x1e6a06cc80f0fee 0x69c00281870286 0x22da002c093116a 0x4f20a1c5e10af2)))))))) (q (q (q (q (q (q (q (w 0x7ec2cb417d8ab6 0x8be2938514830f 0x672168c08705a1 0x21c1d3419d810e) (w 0xb3e04382ce874f 0x26ba302c08712e1 0x21c153467d810e 0xa8e04382a2854f)) (q (w 0x277a361c08712d9 0x21c51f46d7810e 0x1b8604389a88db3 0x2a62371c0871255) (w 0x21c15246eb810e 0x1be60438aa4854b 0x3237ec0871455 0x21c532400d810e))) (q (q (w 0x24ae0438a2c8e43 0x2ac248dc0871235 0x21c573496d810e 0x26a60438a6292e3) (w 0x290a4d7c087177d 0x21c5d449df810e 0x1f2e04387ca9417 0x31fa515c0871901)) (q (w 0x21c4834a2d810e 0x28fe0438cdc920f 0x273a521c0871a35 0x29a44014087810e) (w 0x124e7c7f7101e 0x2252522c1550c2a 0x6a40934a6395ea 0x169413b86cc94cb)))) (q (q (q (w 0x299435886b709c2 0x8142288a1b1a32 0x103c002800915ea 0x226c6aa8007003a) (w 0xff40aa88b50126 0x1bd427085a484ef 0x1144585832d0112 0x1e1c45a83fd040a)) (q (w 0x740aa80050012 0x1e4c45a889b04ee 0x9de1fe81550012 0x35545d588830871) (w 0x1adc1a684388d6f 0x1ca439686b30e0a 0xdd41ce898b0956 0x22d41fe827706e6))) (q (q (w 0x103c0aa80050126 0x226c36d4277803a 0x404e87930d36 0x34ca35bc787000e) (w 0x1adc3c384390776 0x24c5a18b968d9b 0x1c160aa80090f0e 0x3542396c1010f1d)) (q (w 0x8942f182d714c2 0x554004878494d3 0x2a960f1830c9533 0x1d5a558c00d0f11) (w 0x1e0c12e8225177a 0x55454c80930012 0x220e0a088829533 0x1a4434786c70dfe))))) (q (q (q (q (w 0x56c0b080470872 0x220c0af46919aaa 0x27400380470872 0x1bfc34386930d3e) (w 0x1a4409386b10d72 0x1894078829305ea 0x8141ca839d0996 0x126c24f80930012)) (q (w 0x2c445228a63116a 0x7454c815508d2 0x246204ec3fd1886 0x1a465888ca90a86) (w 0x1b1c093814102b5 0x1acc59b86250526 0x2a743948725073a 0x24c45a82770956))) (q (q (w 0x2c4404e80090f0e 0x55454c8411003a 0x7940ad469387fa 0x13f435d86d114ca) (w 0x32a421c85a5149a 0xdd42288a1b0112 0x22d413b86930e0a 0x27400487870126)) (q (w 0x2a64208801d1622 0xff444d83fd02aa 0xeec54e4277916a 0x1a7e1fe81e68d27) (w 0x112404e80090f0e 0x9dc2368155116a 0x9de0aa80090f26 0xa4c4d88b7302b5)))) (q (q (q (w 0xb0c160853903f2 0x13ec3208a9f008e 0x22421c85a509fa 0x129c38586b70e0a) (w 0x12942fd85430d9a 0x1a5435d83fd0126 0x243c3827717e2 0x2260aa8a99116a)) (q (w 0x7940f781fb1a49 0x81420880891b22 0x274004878707fa 0x150c45a84a7094a) (w 0x55454c82770bf6 0x2260aa80090f26 0x22d45e880090461 0x224209846d198a))) (q (q (w 0x10e2049c15507fa 0x105403a8cc50e2a 0x2245e8841308da 0x243c388b51532) (w 0x264203ac3fd02aa 0x1e1c03a8093094e 0x22d45e884150012 0xff4044841308da)) (q (w 0x554004879302aa 0x2a7a002c155000a 0x2bba004c1c9038e 0x2a0452140758d0e) (w 0x24e06c880c8113 0x1e0204ec00d0ea9 0x208206cc005034e 0x3e456641a781f2)))))) (q (q (q (q (q (w 0xc5430789068393 0x23e439686690c46 0x29ba102c77f0f1e 0x290450585bd022e) (w 0x200413185e30cd2 0xb5410288cb0132 0x1e12102c0d9000a 0x9de3fb82319762)) (q (w 0x13ee4078bb10f39 0xc5c154c2a905a1 0xb4418844fd862a 0x13f4103820d0dae) (w 0xc6c667899089fb 0x2c3c0e2827a8c83 0x26443af87c50b1e 0x29ea13dc01d0636))) (q (q (w 0x2fdc06c46958bae 0x269c3d546b79196 0x2bc4103820d120e 0x350a366c0f905ba) (w 0x18940df85ff073a 0x1c1614386d90c42 0x12ec06c85e70d99 0x1e5c38288f90efe)) (q (w 0x1e1c3bf879b1886 0x9ea366c00507fa 0x310c40486410982 0x1b3404b8099101a) (w 0x9ee1fe849f0936 0x12641fe820509f5 0x1adc1fe84fb04f6 0x9ee5c18590840b)))) (q (q (q (w 0xc4418b820d05a1 0x81610288ca8c83 0x93235bc32b0f59 0x13c42e0854b16ba) (w 0x104419588f509e6 0x1f740988825011a 0xff413b85d7000a 0x12aa102c8cb040a)) (q (w 0xc32255c37306ea 0x1c1616786cd920e 0x1c56102849918c9 0x2640468ccd1001) (w 0x13ec5fb84128e53 0x1c561fe80d90e2a 0xc523d6c00d0e69 0x163a3e2c2d1120e))) (q (q (w 0x332c4834883873a 0xb3448348f59b16 0x27b2522c3170622 0x291415086eb120e) (w 0x23415c8be68543 0x9dc00287dd13db 0x1f74465825f07fa 0x1c541fe8277000a)) (q (w 0x1c8c32b4205840a 0x169c48242778bc6 0x8a406b82848e2b 0x2444b440d7833a) (w 0x1c8e1fe87831006 0x13c2482c25f01b1 0x18842a5859d02c6 0x12ec2f3867a949b))))) (q (q (q (q (w 0x1540194a6385da 0x298e531820494cb 0x345c11a8c8d17fd 0x1894310839d0b3a) (w 0x29ee3f987db0522 0x10e254cc2910c49 0x244059868b006e 0x1a52566c3fd01de)) (q (w 0x232c04681310a6a 0x3641fe84110656 0x2b662ce82348d2b 0x2b3439189770f35) (w 0x150c6ae879a95cf 0x53c573837d072a 0x195c2de85f904b6 0x104400e8aff05d2))) (q (q (w 0x29ec2f188cb07fa 0x127c24c80050d2a 0x104400e8aff0936 0x298c10288cb07fa) (w 0x1e6c4bb87828d2b 0x2b341ca837c92ef 0x104400e8aff1aba 0x1fd253dc8cb07fa)) (q (w 0x14482869518c6 0x59234ac8cb011a 0x25dc1748a630bc6 0x126c53d84990f3a) (w 0x59634a8205093e 0x1a5612685c109e5 0x1cea531c5291851 0xa3c3674ae7801a)))) (q (q (q (w 0x318c06c4aef8512 0x2c3e465808d1617 0x2c763c780991001 0xff457f816503cd) (w 0x1c8c39984aa83cf 0x2a6421c834318ee 0x2bfc0b281e7073a 0x232c1fe8411003a)) (q (w 0x59606c8b0f040a 0xd0c63b8723159d 0x25dc04c843907fa 0x5941bc837508a2) (w 0x104400e8aff01b2 0x2c3c10288cb07fa 0x79e56c862082cb 0x22c21bccd7b0249))) (q (q (w 0x96c0a5873b0546 0x8942f182e91b6a 0x104c04c879a88a3 0xff40b28b0f101a) (w 0x28ac2448c7a82cb 0x22dc55585790aee 0x1984303877f0bc2 0x127c24d8a7a8957)) (q (w 0x29ee2ac8c7a92ef 0x4c415c85350d29 0xcac209808d0ba6 0x3640b283fd0822) (w 0x2b3e17586588d2b 0x22630385e30111 0x2bfe3cb80991011 0x2c3e2f082eb1781))))))) (q (q (q (q (q (q (w 0x1d6a5a1c9e71905 0x3a407b84cb07ca 0x67402e8c7a969f 0x35406880bb017a) (w 0x2c3c2bb82a71a06 0x220a02ec77f0c0e 0x13c1b4802107b2 0x10e43ab8343068e)) (q (w 0x158c5a7805d0f22 0x1e0c174865d15fe 0x179c20680d9088a 0x12ec2f186070932) (w 0xcac465808d0936 0x1764bb83fd0822 0x1e940f8c2a703e1 0x7c2441c661091a))) (q (q (w 0xb9c44180990efe 0x2c7424686611556 0x126402e85e31196 0x13ec34a8165040a) (w 0x2b3202ec3fd0d2a 0x4c468a4165812e 0x11442e982b9040b 0x17423480d908a3)) (q (w 0x14d427844fb920a 0x175c0988a628d2b 0x22c418c869e9107 0x36d412d814b0546) (w 0x11b42f1844905d2 0x894482805d01b2 0x1b8c15183c292ef 0x13ec4bb43c385ce)))) (q (q (q (w 0x364482845089f7 0x11b454e445189f6 0x1f1227dc44908d2 0x19a4320829f055e) (w 0xa9c104807a855f 0x15406780d501ba 0x1f16033807a8c83 0x2a720f8c66103e1)) (q (w 0x5946a749778892 0x1f4c049878302cb 0x17424c849f08d2 0x2ca566c4510ff2) (w 0x98c1574b4f807e 0x226c4bb805c96bb 0x2b343fc897787fa 0x2dce228805d08da))) (q (q (w 0x181c32b82e703e1 0x20045b9880d0cc2 0x11443d285e3159a 0x7c602e845f0932) (w 0x20c41fe889b09f5 0x3262173c05d08d2 0x181c32e87970ac6 0x264228c79b05d2)) (q (w 0x127c2f184bd0932 0x174397844908ce 0x353c22844fb83e2 0x178c397849f0932) (w 0x112425e846709f6 0x34fa228c1f100ba 0x8ac2288b1d1062 0x672173c2e703e2))))) (q (q (q (q (w 0x34402b84518176 0xaba27dc2a701aa 0x36d45ae42af81f6 0x2b3616b85e304c6) (w 0x174224846d0d3d 0x7c439782e70976 0x7c404c8d3e8d3f 0x1e6a5aec2e70976)) (q (w 0x1cbc5ae4b739b72 0xb9c0f8869f16e6 0x1fcc63287dc83e3 0x8162eb820485cf) (w 0xb7c0ce469f8556 0x21344bb42df85ca 0x7c402e846908da 0xab4554873e92ef))) (q (q (w 0x203c13185d3044a 0xa825aec827114e 0x2e0e1318b73820e 0x353c43f8db316e5) (w 0x209c1318b5d0132 0x229c3ec80050fea 0x2d760f8879d12ee 0x59624f81650fa5)) (q (w 0x23469a839b0829 0x11241fe89291136 0x25dc453884d00ba 0x2d740b2890503e2) (w 0x1740f8884d0f3a 0x5944bb8d3e8fa7 0x2640f8805d109a 0x1e745ae87d3101e)))) (q (q (q (w 0x2ec366405d83e2 0x241413187f682cb 0x17602e88b483e3 0xc3c103820d01ad) (w 0x14d41b340d785ae 0x1f4e2408ad08d9b 0x2b4214bc01f052d 0x345244dc4b70972)) (q (w 0x82415349778252 0xfcc02c808501aa 0x2e5e2ac8ad096bb 0x1d5a5d4c3a506d5) (w 0x12e467f4bab8146 0x88414b4bbf896e 0x33fa14bc23b082a 0x12b453d4bc1896e))) (q (q (w 0x15a42ca4a7b8962 0xa9c539819c97cf 0x2fde64b805c94e7 0x30a63aa852f1065) (w 0x362621c14f156d 0x2ec3824c7f8d3e 0x318c05187388e0b 0x96a63fc0d918fe)) (q (w 0x17940a788330b82 0x1c140684c8185aa 0xd0c2978c809933 0xff404b87230872) (w 0x1fe43fb8bf101b2 0x320663f805d0f06 0x3266186820d1931 0x342c6cd85291005)))))) (q (q (q (q (q (w 0x202421c87890022 0x1fe436c82070296 0x9c3c44cb38f4a 0x3264106870501a6) (w 0x117c16a8cb3061a 0x40464084150826 0x31fc3d288010fee 0x150c5fb80d907fa)) (q (w 0x3640f8805d0bf6 0x320658b88d098ff 0x1cea659cb1710f9 0x91408a812f049e) (w 0x169c421873a849f 0xb4c0a5822504b6 0x32cc12782ad13e6 0x32bc468424f9902))) (q (q (w 0x6409787589903 0x45458c87d48033 0x52c0b5873a9967 0x81414e89f3120e) (w 0x320400c8cb311ea 0x3645fb8c7f049e 0x89455487388033 0x6441285d30572)) (q (w 0x19bc5b9401998fe 0x1e9440087f7101a 0x31fc5fb80d90032 0x6645a80d903e2) (w 0x2e0a0f8c2850339 0x241c0ba424f8cde 0xa760988ccb0a6a 0xa8c16f85a716d5)))) (q (q (q (w 0x4bc45888af0496 0x25c34548af844a 0xca461448f58122 0x187c2a5869493e7) (w 0x17ec0988205050e 0xff404684150656 0xc6c4c8469580ba 0x2dce1a387909553)) (q (w 0xe6c25086951a69 0xc6c25384a51196 0x1741fe808d082a 0x191a34ac0d91616) (w 0x14e42aa8b0b8ada 0x103c65486911316 0x17ec2a1870b0e8a 0x345409482de8d23))) (q (q (w 0x180469a4129854a 0x2d25c1c3451466 0x1a5445a4bf781de 0x16946988a9e8d2b) (w 0x20cc28b84df0ac6 0x10e40a7852f0686 0x150c5f8870b0e46 0x12943fc83fd0bf6)) (q (w 0x1e0c04b8091094e 0x158c693883c8e47 0xe7c1cb88090b1e 0x105420887231a6a) (w 0x143ed87f907fa 0x17425084a7094a 0x287467747238d2a 0x1d8a614c5e518ee))))) (q (q (q (q (w 0x3ec05a80eb1226 0x232c024845f002e 0xff430a8bf10d22 0x1fe4176863f0bce) (w 0x1e0c25088010932 0x1425284a70e46 0x6634a805d0032 0xe541ce883d0b1d)) (q (w 0x1fe41a1899118ee 0x143ed84a5094e 0x202421c805d0d2a 0x1a5439183fd003a) (w 0x1a442c288ca8d23 0x129425387230032 0x1a543fc805d0942 0x6a411a4019916a))) (q (q (w 0x191c2c382f68d23 0xa4430f86830a72 0x1c2c3cb86958bf6 0x26439784a5094e) (w 0x2dca391c05d0032 0x81c0a584391a12 0x1e1416a8c990db2 0x1dfc07d872311f2)) (q (w 0x105404680990042 0x6400283fd08da 0x8622f805d094a 0x1e42391c0990f2d) (w 0x163c2b185651a4e 0xe7c1cb872311f3 0x1cbc20a80991a6a 0x1294250801907fa)))) (q (q (q (w 0x86010805d094e 0x244e1158b1d0829 0xff448980210821 0x36402e84a10032) (w 0x59636c81648043 0x1612489cafd05ed 0x128418d84a7094a 0x1c6c3ab499180ba)) (q (w 0x1bd41fe832d0022 0x129c2fd85430db6 0x174207831b094a 0x2dce2b685908db7) (w 0x1e5a36dc6db0041 0x232c4c5809b0ebe 0x129c25286db1762 0xff400c805d0042))) (q (q (w 0x1b6c4c880208db7 0x8418d84728db7 0x17436d88cb0136 0xe7447c431b8032) (w 0x232c391831b072a 0x1b6c5d8805d0042 0x22d406c83fd0032 0x8609282388033)) (q (w 0x2ae202ec4af18f5 0x28c45740d9954a 0x143f587c70e62 0xc6e00c8805120a) (w 0x4fc0a785031101 0x96a1cec53f0a7a 0xafc06c447385d2 0x41c44c8647111a))))))))) (q (q (q (q (q (q (q (q (w 0x11a440e887514de 0x187c30e82870522 0x36629e85410a76 0x6418d80990f25) (w 0x2a5c00b8c128db7 0x140428183470162 0x191c15f8ab71102 0x15043c988931132)) (q (w 0x20e429f853d0306 0x11ca0c1c7eb073a 0x11ce25088990bc6 0x1054239818310e9) (w 0x36444a82210db6 0x87400287eb073a 0xc6c29f85410b4a 0x36645a801907fa))) (q (q (w 0x5c024872706ed 0x26420a8bb10162 0x98c40e8b710f26 0x143f583fd01b2) (w 0x6429d85410636 0x1e4c04c8bb11a9a 0x22d400c831b07fa 0x6610386d8800b)) (q (w 0x1f42024ca450dc2 0x36608a87a50cb6 0x27bc15182df16d5 0x8942ef85cd0492) (w 0xc6e45788470307 0x36418d88c51015 0x17ca18dc005011a 0x144a1bbc5370886)))) (q (q (q (w 0x60c400439d943a 0x23406c831b10f6 0x211a18dc4a1000a 0x96c0a582a31162) (w 0x89445285e30786 0x11ce22188f08787 0x291a0c1c1830785 0x1c4401943c3800a)) (q (w 0x4cc391c4f10db7 0x1e2429b804f0672 0x202c40782e91776 0x7fc6a54839800a) (w 0x3640c18838915f 0x23418d8499000a 0x280c077878281b3 0x36606c88b48307))) (q (q (w 0x1d60e581ab00e9 0x25da18dc5c91939 0x20e617282df0546 0x1463180a3108d) (w 0x23e62348cfa91e3 0x20e412d490581de 0x177c11282a30296 0xddc3ac48398b9a)) (q (w 0x20e43bf87d5120a 0x28c2e685df0572 0x24164788c63040a 0x36d241cc8390409) (w 0x177c41c87d905d2 0x208a478c8f1120a 0x1ea2482c0050d3e 0x24142e6883916ae))))) (q (q (q (q (w 0x325c400483991e2 0x39a482c37711e3 0x14dc6344977991e 0x238632f88e09323) (w 0x202c2ef85c91209 0x34a44064905800a 0x265c65f865f1002 0x14cc482880f0786)) (q (w 0x20e440580d907fa 0xd441b540d9800a 0x20e609689f48787 0x364133825f1015) (w 0x11ec41540d9800a 0x6744d382e2920b 0x674107808285c7 0x2a5e25b882a9407))) (q (q (w 0x6725abc0830eed 0x27d40ce4bf18ab6 0x73c15282271242 0x144a0b8c17102ea) (w 0x24cc0b842278ac6 0x6fc0ce41718262 0x127c1a2843a98d3 0x13bc1988c3298ff)) (q (w 0xddc2d9824709e6 0x91e09885370b9a 0x11ca1bbc54d1a85 0x1e9a123c2470cd6) (w 0x171c498447385ba 0x24c615987f68f4f 0x165c2c883b90e2d 0x165c1dc85909903)))) (q (q (q (w 0x34d41cd89229953 0x331e2be865c997f 0x170c4f3882b0972 0x19942f64cdd8b6e) (w 0x123460c4cef8bb6 0x346608380489a2b 0x2a5a482c48b1209 0x11ec5584a978972)) (q (w 0x11e42448ab09a37 0xc442ad82ce9a4b 0xb0c4894d318c6a 0xa444ea8b709227) (w 0x36469ac0991a67 0x2dce0f58b729a7f 0xdb41b883c706a1 0x4cc19c84f0878f))) (q (q (w 0x35364238d438a6a 0x1e640028d3f0a96 0x350a6a7c0051146 0x1b6e09983390db6) (w 0x32526adc01f1271 0x17246aec5330886 0x22f26a7cd4f1ad3 0xbb433d4d7b84ce)) (q (w 0x350c3ac4d8b9a9e 0x1e3c69f854b1b37 0xd42824d3f9a9e 0xdfc1d283c29b43) (w 0xce46a18c4b12de 0x99c3ab8133009e 0x362c69f8d530a66 0x322c3cd43c381b2)))))) (q (q (q (q (q (w 0xf0c43e80d91a7f 0x37c06843c39a9e 0x14a462540df9932 0x1b6e02786da9897) (w 0x1c140694d4f908e 0x1b626c5c20d060a 0x5ae0b5830d0296 0x241407383d106d1)) (q (w 0x1c1426684d1099e 0x5ac10683051b16 0x13c6a7802f004e 0x236c3e882d5108e) (w 0x5ae1e180051046 0x133e23684651231 0x208a0b5c8c502d5 0x5ac133800504c6))) (q (q (w 0x14cc4a6416b8786 0x1b640a58d0a91b7 0x9c6c54905860a 0x117c48280df061a) (w 0xb543de841301f2 0x2c7413785370eb2 0xff40b5887b1032 0xf0c06c822b000a)) (q (w 0x5ae1098ad6804f 0x1e62482cbb10f31 0xff45d8894d800a 0x36401388a308d2) (w 0x2acc2624bb1800a 0x35e66bc85549b17 0x11a406c83fd0461 0x8c601383c3104a)))) (q (q (q (w 0xf641f2816b0eb5 0x12842638bd501d2 0x1e5c23487570f3a 0x9c5d882310cce) (w 0x3b4508416b8f36 0x284664b88ee8463 0xf0c06c816b13fe 0x2ee2013c027000a)) (q (w 0x2dc20b5c9070602 0x211c6a183018a96 0x229400280d90bf6 0x7fc17e43c3800a) (w 0xfdc3bb8bb181d6 0x117c25a80fb09b2 0x21ec1e1889d13ae 0x25344518291004e))) (q (q (w 0x354c06c80051046 0x228c06c8823129a 0x98c68c43c3800a 0xf0c01380050fa2) (w 0xf0c694887a8787 0x3641fe894d0132 0xc6a1e1c0051146 0x3062013c3c3004e)) (q (w 0x2f406743c3896a 0x369e14f8a6c9a33 0x188c53e814b1749 0x2e962d785a914de) (w 0x53c419835b02e5 0x16bc6388ba49b5b 0x34025d2c26f132e 0x20ca638c347068a))))) (q (q (q (q (w 0x1a8c3584db7943a 0xa3c09246a38172 0x6726dcc2370472 0x36f61078dbb8412) (w 0x21ea501ca311405 0x208c477866f0942 0x161420948ef8c2a 0x18541fe8585882a)) (q (w 0x253404c88451b7f 0x229425284a701b2 0x14013887b0cc2 0x3bc45680d89b83) (w 0x9c6e088ef129a 0x27e26e0c8b5000a 0x7fc5c349f98426 0x2d7624a8b5c9b87))) (q (q (w 0x371624682a71205 0x22926e3c28701a9 0x221a6e4c4a114b6 0xd5c0ff8c771a6e) (w 0x1f2426c877707b2 0x227407d848d1a2a 0x353269bc893114a 0x12cc257882b0ab2)) (q (w 0x21ec0138dc11a6e 0x8b43194d37800a 0x8b62e785590662 0x34da6e4c4991b91) (w 0x34de06c894d1916 0x2f431b85ad08b9 0xfac41586090566 0xa826e5c4d907e2)))) (q (q (q (w 0x373e1318dcd81f2 0x181c06b4dd18fa2 0x208a06bc2630542 0x146e08d371ba2) (w 0x20c465f4d37804e 0x8ac58e84a5094e 0x34dc335865f10fe 0x104c06c80270c2a)) (q (w 0x3641158b1d07fa 0x22d469b80270cd6 0x370632f879c997f 0x237c06c8c8b0942) (w 0x9c30a8d370942 0x3272013c8b5197e 0xd1c5144cbf8b8e 0x374e15386369ba3))) (q (q (w 0x12ac0a184791455 0x12ae3bf86071556 0x340c2ad84b90df1 0x181c15386370c6a) (w 0x340c11646358efe 0x2eec25b84b918f6 0x176c2e3863505d6 0x340e69184f28c6b)) (q (w 0xc423e9c4950fa5 0x3e45224dd5859e 0x375e5a38628948b 0x19f418881d11235) (w 0x376e51e88729bb3 0x36726eec5df0bdd 0x23cc31a4d9d8566 0x1d741684ddf8bce))))))) (q (q (q (q (q (q (w 0x378e15988d89bc3 0x2aaa6f2c1bf0afd 0x181c32a8de787a6 0x271607689c49bd3) (w 0x23ea6f5c96d0625 0x9945db48fb81da 0x287a6f6c66d0b8e 0x110c5ef4a1f8a56)) (q (w 0x37b26f7c5c717bf 0x11545584ded8bbe 0x37ce519881a9be3 0x37d60da81ad13d5) (w 0x18ca6fbc3fd15b5 0x12e444d85590fa6 0x237c413860714b6 0x37b42e38615192e))) (q (q (w 0x237e11089f08fa7 0x1f4c40c88cd1bdd 0x37523e9c5df1bda 0x29b40ce48cd8202) (w 0x2e561328b949bdb 0x20aa6eec2651bb9 0x240446c83ad08aa 0x2e146f485790dd6)) (q (w 0x1f443ae82d11556 0x1f4c4a642d18b9e 0xc5c61b82ce8ebb 0x1f4c3cc43178622) (w 0x13b40be84f2929b 0x4ec279417d8b9e 0x148c3cb4c378672 0x253447b8def8f02)))) (q (q (q (w 0x1dfc6e648f78eba 0x1d744a68def11ee 0x24cc48381729b9b 0x37ee29188849bf3) (w 0x148c4504dfd8fd2 0x1f32700c7f51bff 0x38163d08e038a46 0x1154006832302f9)) (q (w 0x38146f08aab1bd2 0x178446c8901075a 0x146c2e784e31c02 0x1bac2bc8b849c0f) (w 0x38047028b859bc2 0x15e42894e079c0e 0x202429187da9c13 0x25346f7875c9c17))) (q (q (w 0x241c043816c8ebb 0x138c66581311072 0x53c0b58d089997 0x4cc5314d098bca) (w 0x23dc6844e0d8672 0x1e443ae8dcd0efe 0x1fac291888c8ebb 0x34260ea857e91ef)) (q (w 0x146e6c51d0f2d 0x26323aec75d129a 0x6124a6c0bb0c16 0x96428a4e0f83aa) (w 0x384e1ce85149c23 0x284270ac21d0f3d 0x372a508c87b0c2a 0x12646e4887b091a))))) (q (q (q (q (w 0x372e3e980f9116a 0x284270bc03d06d1 0x28463e98dcb0cde 0x21e26e5c5231011) (w 0x384270cc523199a 0x122423c8c83069e 0xc5c1898e0f1236 0x173c271810105aa)) (q (w 0x381c25088790bca 0x55428d822b1bf6 0x1470185210a46 0xd7c2794317916a) (w 0x123468a824109b2 0x233408085d31c32 0x37ec271851b1946 0x380c29188790a42))) (q (q (w 0x128418b8dcb0932 0x2aaa18bc005116a 0x37f445085e11bc2 0x55445a8499062e) (w 0x1470185210a46 0x98c52243178566 0x1fbc127887886bf 0x30dc39a4489862e)) (q (w 0x174c28d8dfd09c6 0x22826e5c205119b 0x332c4454dfb81ae 0x1222665c2690a36) (w 0x246a244c8b50942 0xb541898e0f15b6 0x37f43f385cf0202 0xff43948dcf0a36)))) (q (q (q (w 0x22d42508499062e 0x372c24480050a3a 0xc5c00284890a3a 0x372e16a8db48913) (w 0x146c39485cf1a05 0x4542508499000a 0x9a45aa47298236 0x12243d087290ba6)) (q (w 0x1fd2244c8b5062e 0x126418b861505ce 0x1d745088489116a 0xc3c1038c2885cf) (w 0xc5e06b82631116 0x35c1698c291115 0x146fd851d062e 0xb9c3ae8a110912))) (q (q (w 0xb9c63287d885cf 0x284424488b50932 0x147466542e78eba 0x98c53743179142) (w 0xb9e15982e68913 0x142918c9710f1 0x2d5464b87e696ab 0x340e1928c769997)) (q (w 0x14742e788031c1a 0x37ee04c8aff1b9f 0x128425288750e35 0x248c209839b116a) (w 0x202238dc3fd0e5e 0x146fd871b1b9e 0x1ca445a471b9996 0x19bc508875d0e36)))))) (q (q (q (q (q (w 0x1474466471b85ce 0x1c6c5aa82050fde 0xb9c3378a11000a 0x203c04c874a8e53) (w 0x1f6444c884d062e 0x2844002875d1c02 0x1ca2173c2e70cc6 0xb9e173871b055a)) (q (w 0x17840ce80871c11 0xc5e198897a810f 0x147440d8e0d0e71 0x173c41085230fba) (w 0x1f4c1738823000a 0x1c6e291882085cf 0x672394c4810c6d 0x6b4277475d8f56))) (q (q (w 0xfb403e47ab9096 0x16e42fc8dd68fa7 0x25ee6b88636919b 0x263a508c5791459) (w 0x177450f498f8afe 0xfac25984d2943f 0x1f40e9821496ab 0x1322665c08503a7)) (q (w 0x25c40554d7187ba 0x6c40dd80d3017a 0x2d20ddc0f70abe 0x2bba2afc04501d6) (w 0x15644e54dcf8d12 0x12dc25c8c829397 0x181c4e58dd794b6 0x37ee2e383fd1142)))) (q (q (q (w 0x6741d981bf1231 0x1824305855b15aa 0xa3c14486370c72 0x213444c82fd050e) (w 0x2a9c31b4e038fb2 0x8b41738e030c0e 0x117c23385c70a62 0xb9c0778cfd1282)) (q (w 0x2fc63058bf0845b 0x2bbc31b8639037e 0x119c38582fd050e 0x213444c88cb08be) (w 0x3bc67e81fb0fb2 0x2eea701c49f05ce 0x12642e38e0305d2 0x8b617381fb045a))) (q (q (w 0x8b429886350f39 0x177c5ef422d9bf6 0x296a6fdc87f0c6b 0x176c4e58bdf177e) (w 0x171c1fe8dfb0c0e 0x2f74173422d845a 0x19ac32f887f14b7 0x156c16f875c977f)) (q (w 0x72c2c9475d8c76 0x197c5df879c8b27 0x1564089422d845a 0x1e7404c8dde8227) (w 0x8d25dfc22d0132 0x37045df4dfb823e 0x1eb2116c22d0132 0x1b8c5dd8de9096e))))) (q (q (q (q (w 0x1e842e3845f19ce 0x2efe2ed865f0c0e 0x272c5df8db11281 0x2f7c3c087e70132) (w 0x1fd4303865f0bb6 0xb9c2e383fd045a 0x21d44188dbe845b 0x16124a0c4a5094e)) (q (w 0x22d44e5c4a7094a 0x18d44188875177f 0x325c2e3861507fa 0x14c42ef85ec99cf) (w 0x8b246bc8d70b8e 0x325c46b4ce799ce 0x235e1168ce70132 0x22d2673c3990f85))) (q (q (w 0x19ac64b89419282 0x36fc64b8b1c9b7f 0x8b611688d70cd6 0x37a410d8df10c6d) (w 0xbf415f82871776 0x176c30385c71ad6 0x20240fd878301de 0xb9c11687db101e)) (q (w 0x235c5ef880091af 0x8b440785db0b8e 0x2eee02080b291af 0x230626b8a511181) (w 0x18d640085c70c69 0x23065bb8d251181 0x8b446b8c970c69 0x235e0d585908c6b)))) (q (q (q (w 0x197c407866b11e1 0x522116c22d0c6a 0x156c38941499826 0x15ec0c246358576) (w 0x15642ad8ad5033a 0x18dc31c86090c16 0x2fc431c47138fb2 0x263a478c2a70c6e)) (q (w 0x6cc27a498f9bd2 0x2fc632185948367 0x23c2609c1eb15dd 0x15e40c24d25891a) (w 0x370659784ec9b7f 0x2220b3c56702cd 0x62c2ac8a9719ba 0xa1c3ae82e90c76))) (q (q (w 0x232c17e827108be 0x22740fd87d105da 0xb9c30385cf0fe2 0x1641d84089845a) (w 0x1564198849507e6 0x22407787989197 0x21ea044c22d05ce 0x22940448a979126)) (q (w 0x8cc0ad4089845a 0x37c604c879899bb 0x226116880b0112 0x380e1738bdd0f31) (w 0x18dc0c285bd1501 0x179424685cf1a4a 0x6d405580d49c0f 0x27c2704c9f50272)))))))) (q (q (q (q (q (q (q (w 0x614540811d043a 0x189c19c875d09e6 0x381c704884b108e 0x10343cc82710bca) (w 0x138c2e787d105da 0x3ec24682870a4e 0x202c1738e0310f6 0xaec7044e07845a)) (q (w 0x2b5c70782149c13 0x12341fb8e09108e 0xbf407480eb0eee 0x7ec176840d0f32) (w 0xb9c701887b113a 0x8b429384e30fe2 0xff44e542159c0e 0x2e0c21a49cb8c2a))) (q (q (w 0x272c20a84130736 0x854443861507fa 0x22442288911c06 0x202c6f8822d113a) (w 0x116c2054089845a 0x8a44c48285042b 0x116e2b18992850b 0x32b210dc5c70435)) (q (w 0x12e451749cb844a 0x1f5e2eb87d6945f 0x36325c1c6691881 0x41c5664c418a46) (w 0x2f7e2e48bde959b 0x44a61bc5d7186d 0x147454241138b9e 0x290e2f18a42995b)))) (q (q (q (w 0xe3a679c78719e5 0xc74384438f863a 0xa76134829c8e13 0x13f2171c2a305c5) (w 0x98c02444fd84d2 0x2e963338ba48093 0x23c2150c2630541 0x173c69248f18b9e)) (q (w 0x29a612e8a689a4b 0x36b20b5c30902d5 0x14ec1bb4d8d8a5e 0x31c618e8c7086ef) (w 0x1c120b3c53d02cd 0x3e40b2470581f2 0x2d760288b5c82cb 0x12aa06bc66301ad))) (q (q (w 0xc746c744ab8bc2 0x2ece1db8bb29b1f 0x37a64cc0f91931 0x173c69840df81f2) (w 0x1d762e7875c9a63 0x2e62320c00b0c81 0x29c12285d30926 0x13942fa4b998572)) (q (w 0x18cc21f85b5084e 0x171c51a85b1090a 0xdc3844a358cd6 0x91e13682468e13) (w 0x377a255c6610955 0xa9c3ae4dad8cbe 0x190607b86408ebb 0x287e2e3866b143d))))) (q (q (q (q (w 0x50e55581431455 0x296c1308bab1251 0x9844c387589bbf 0x27342738638930f) (w 0x19ac4b982b9091a 0x377c13085c7130e 0x339c2ca44e7845a 0x21fc5ee879c92e7)) (q (w 0xb9c2e38c9d0cbe 0x261c3358cbe930f 0x20e40ce498789ce 0x20e63ae85b90c16) (w 0x265a4a0ca5b1281 0x26424e6c5c70cd6 0x27344a049918266 0x26443ab49418a6e))) (q (q (w 0x1dfc6fb88390296 0x139c4a082670a6e 0x23cc67744e7930e 0x294402e48f38f3a) (w 0x123407d8d1517a6 0x21ec64582e680bb 0x2292173c4e70f32 0x21141fe8615177e)) (q (w 0x2a5c27388910976 0x139c40582e70976 0x15ac2b2838e85cf 0x67430582849283) (w 0x211a4c3c2a505be 0x8942e982b917c6 0x2a42173c4e705ce 0x8e2273c4b90aee)))) (q (q (q (w 0x12c45ba49918242 0x2341308928939b 0xdaa116c22d05ce 0x36fa494c0b3007a) (w 0x138c142819d0a4e 0x4ec4234a5b8dc6 0xb9c04682b91606 0xbac6634a978ba6)) (q (w 0x1a43e94b758972 0x14942bb82548fa7 0x3ec26c425589c6 0x2f8e1f784d8977f) (w 0x2a5a64ec3431c2d 0x31c2044c089045a 0xc6c044422d8936 0x197c64b880e998f))) (q (q (w 0x331e1738099198e 0x96c0b982291b79 0x36b464b879c9b7b 0x176c4754cc7998e) (w 0x331c58e48eb8b8e 0x3ec4604cc785ce 0x19ac17380990886 0x110c02e48c1998e)) (q (w 0x17666388c10cd6 0x17413689ed05cd 0x37c4405405d8112 0x10da044c05d05ce) (w 0x17454b426d8942 0x1484439405d8112 0x14843c840898fce 0x14843f742e78f02)))))) (q (q (q (q (q (w 0x148c43c48c18a3a 0x275254bc7e713db 0x37044fa4cc785e2 0x173c1538a5b0ab6) (w 0x10346df860709c6 0x23046fe851b1c0a 0x30aa4fac05d000a 0x1c3c28a4a5b87d6)) (q (w 0x1428d85e502a2 0x38146928dad89c6 0x27d47008c97152e 0x17400288c11bfa) (w 0x189c6d6875c9a4b 0x325c54b848d1c0a 0x37f44fa8e011a4a 0x189e02e80051182))) (q (q (w 0x3ec3138e091095 0x2a5c246851b081a 0x138c4fa8e01192e 0x142e788c11bfa) (w 0x36b44c3462780ba 0x328c2e78e05081a 0x23046fe84e30c4e 0x189e02e80050a36)) (q (w 0x174c1528ac90339 0x16e42d58636930f 0x1704114808693eb 0x21e0a786e3156e) (w 0x31da564c1dd1851 0x36b63138d258e1e 0x1e426e0cdbf1071 0x14744014ddf8132)))) (q (q (q (w 0x147443c4df19012 0x5ec1448cf69bef 0x1d2e397874a9c07 0x36b46f88797111a) (w 0x1d2a703c05d000a 0x174002851d1102 0x37c4703851d0f22 0x1d2e02e80051b5a)) (q (w 0x26457f851d0f21 0x146d68df10e96 0x329c12d474b80ba 0x18b431889870296) (w 0x13cc2788b8f0236 0x97c11281310b9e 0x27dc15bc205056e 0x1d2c313851b07fa))) (q (q (w 0x1d2c3b9805d000a 0x88411c405d8c4e 0xa3c29c82fa8c4f 0x112c21b462d9826) (w 0x261e1ed874b8e16 0x250616d84051281 0x217450fca1f10a5 0x239e33588e6994f)) (q (w 0x5f4315802d1745 0xcd44a9899f1376 0x138c48a8ca71b5b 0x2f74653c5250bba) (w 0x10244154e0780ba 0x6741a7860b1312 0x17943e881850a22 0x13b44a981b7062e))))) (q (q (q (q (w 0x61629384e3066a 0x10f40be802d1701 0x138c293833512a6 0x38262e1879e9703) (w 0x21ea708c3ef09a9 0x17442e8bdd1702 0x123c3d64e079c0e 0x14946d64e1788fa)) (q (w 0x381c3cc878b0bba 0x381e02e891509c6 0x2e5640a866d1729 0x273a70cc2d71bd1) (w 0x28d24e7c4990942 0x36b45ca4a3584ca 0x17448a84e30a4a 0x2e4a70dc5dd1c0e))) (q (q (w 0x36725c9c4990942 0x2e1446c4d9d81d2 0x1f40ef8a1c9c3b 0xa426483d906d6) (w 0x6144a9817d0046 0x3f42718527066a 0xb4460d8777030b 0x179402e885d122a)) (q (w 0xb4644e8dc90f32 0x18dc189860b1579 0x3b416a84930566 0x217448a82d101d2) (w 0x612168c79900ba 0x198c02e885d122a 0x22744778c1b0eee 0x1e64703882305a2)))) (q (q (q (w 0xb454541859c36 0x149c19a895302fa 0x10a2168c4e30926 0xd044ab88ef805a) (w 0x2af615982d0922b 0x21740c28dc981d2 0x386c703882300ba 0xc4c105891a830b)) (q (w 0x2172703c2b31237 0x61443d805d1702 0x17442d41859c36 0x181c41b88c89c37) (w 0x43441348378ba2 0x23c40a8896505ca 0x20543d482710926 0x387e07785e700ba))) (q (q (w 0xacc189894d12d9 0x25363da82d50ed2 0x2532703ce070ee9 0x3a470f805d157a) (w 0x2af60c280af01da 0x10ba70fc17f0991 0x35419b82a71c12 0x1ce4704c055014a)) (q (w 0x20543d484930ba2 0x179c02e82710eca 0x388607680ef01d2 0x10ea711c0e905a1) (w 0x218425084371282 0x10c168894190b6 0x198c07482b30162 0x2bc710805d10d2))))))) (q (q (q (w 0x1f8a55ec185157a 0x1f74159805d1c46 0x2af60578abd01de 0x100c45c83bd1a81) (w 0x33ac21b843b05b6 0x2462710c4a11642 0x158c0e58cb70806 0xf841ed854b0b22)) (q (w 0xa2415f890b1156 0x7ec17e82fb050e 0x1e743038def0f2e 0x1e4c3c087871c42) (w 0x1743c585d10bca 0xa9c70a82369c43 0x15405280d5050e 0x3c43ad87570926))) (q (q (w 0x9c46ca8e2101d2 0x1e0c3c5877f0f0a 0x385602e85e70f02 0x123e23e848f18f5) (w 0xb6c45c8da31a81 0x117c1da8e1d0f3a 0x1e1c2638ceb0992 0x1e2c2e887930efe)) (w 0x350621b840300ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(4,69827377356839),(6,119860593524869),(7,9664757776),(12,869298643810984098),(16,88253540411943916274876420),(19,9482387620504831451221),(36,1153027618821652640),(46,16979255381),(54,16040198287),(58,274855635860936928313903366196),(67,77077581330115491655917730),(68,8486511172590022500448),(73,8191165085937522180148),(78,1035947774888738918),(107,9408978994413085991074),(108,761165517469425716),(111,66498041368794952853897364),(133,140204713033921),(134,69822476674246443893792855),(135,436884902009765913),(136,4612122914324513988628),(137,140754468946125),(146,1315075283132653572),(147,1315079681447600132),(148,76473560962020311869759650),(158,810742502202318980),(161,348491518001475304881400672119169608286370),(162,1324083581899038726),(163,1324114368627277863),(164,30830043577577798159613956),(169,126455515512999),(177,90713736257586),(178,58337681387911867599700123),(179,279808000370424893023302664236),(180,1108020211259736230),(181,77682560577616235778588834),(184,9335097437577800917128),(188,123706870472837),(190,76473118397796776538341508),(191,4685909891720273322016),(193,54406274005577586855911476),(194,76473081297127649070211092),(195,4169450606598088564777),(196,1806001728584532012),(200,103915861745684),(203,67793163366038864226610669230240669762),(205,2150190453584401461496005454520324),(206,102266259734690),(211,10805444672),(217,9003074081740289450157),(221,5132036479801236232576511822176401),(228,10805051408),(233,4219216620035946988807994658095240),(235,27112816739),(243,563000534983155748),(248,619027450555899340452879679642),(250,292766964148019217),(258,12617949353),(266,14228807835),(268,105564995911824),(269,1148557009912176828),(273,105561505751093),(275,9076843046387410321519),(278,2150190462955126252158753945305092),(279,1108012517094375590),(280,508960090381033489),(290,846777897163456660),(291,136904298635433),(295,1139534413736255650),(298,140204444541135),(310,69825498636370),(315,9445881521098122952768),(317,70124929399977854955749424),(321,9298023808193998979227),(322,619043772641100321959802536123),(331,210474592093057209478716489734),(334,869294245227544712),(336,9445872482559229968544),(337,103915996954786),(338,1139514621721690274),(339,139100905914530),(340,9408708777335999340706),(343,9408852893623251181730),(347,1139538262228377769),(355,174830805057599),(356,1098984424568430756),(359,106115691282594),(360,76473081445757435916910752),(365,69826371108951),(367,12819202210),(369,1148517422460141730),(371,1035920281392979992),(384,1067421839351357493),(385,2398315446753254703125),(387,1099008066618826916),(389,129757941899301),(395,1139544861714432205),(396,1081411),(397,17181909161),(401,13221773444),(402,13355991172),(403,14161297540),(404,1859716),(406,178125984538628),(420,1468229559387799623),(421,1468220762757849094),(422,1468229558850871302),(424,15436726471),(430,129755728085129),(431,1153027620096778402),(443,309519165997544756919495245870),(444,2804215871770080878596),(445,140200551669824),(446,15053020595190753755202),(448,13758644356),(450,3837138962656239230993),(451,13892862084),(453,38387564232378275183771710),(454,14698168452),(455,3763487110841554223108),(456,119860593524899),(462,628947897455209185316324098214),(464,9445872495206566863053),(467,77379554463061318557016224),(469,108313439240333),(479,38387453479846891496267846),(481,1153061707440685272),(482,9335174032859749425336),(483,1044961571884269704),(495,508942496182009897),(500,14942367147398458343440),(515,14351972260597132320786),(517,14631469267),(532,990910679573102740),(536,9261364524272049627284),(550,441403896880578610),(551,53332421533776),(552,95669055668379),(557,140204511576175),(568,26643054691),(569,1148555360644874433),(580,1148524019798319270),(583,1139532216055480344),(597,77078356151939224693358616),(615,2535563671855448907461402672087084),(624,26106183779),(627,1148544912465641617),(632,129757942939812),(635,1071984270166614182),(637,76472675441733133845823633),(638,77380661164108104280064160),(645,1121531562716471480),(646,140754200232120),(647,1121531563521802424),(651,1071984270166769830),(668,14905541226988472623148),(673,563017029469773901),(674,139104060448961),(675,1841997539046645766),(676,554003234286264358),(681,1639378441600868396),(682,1639371844329504812),(683,1639378441399271468),(687,292756517445337105),(688,138554371571884),(697,13503521126143398363182),(698,13503584177088541343783),(703,131407076245678),(704,139654017433774),(706,2515281263158676100723159224303636),(713,4169450593402808041519),(757,4685981958661636603942),(762,1153058409375531192),(763,12950091770787864870978),(770,9298203972522273767557),(777,1144052860663316666),(779,136903963353298),(785,1153061709118423233),(787,29139474219027),(788,9187550532977523703905),(790,1000293939306801604551871209504),(794,140204713124013),(796,1153060608667254972),(798,382838957635182617),(800,76472675419207438120845445),(809,37480611406061045989883948),(812,1153061708313116862),(813,136901345706132),(830,1153027619828400290),(831,1751936540138848260),(832,1769950938648330244),(833,563017031214342189),(834,13355376722),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,136901613502528),(840,490925348289396781),(841,311992929976338370547667230786),(842,122106193817084351813787701),(843,3186959),(846,25389877416323669033009156),(847,12953493673),(848,3350805),(849,161084493742107),(851,3318043),(852,3350811),(854,3318049),(855,3350817),(857,3219749),(858,3252517),(859,73752813663472760914485308),(861,3350821),(862,3186983),(864,3252519),(865,9298258019017209512132),(866,3350823),(867,1769972931565568044),(868,1787960941393371154),(869,1783483730447679532),(870,972891882010476713),(871,1819512527466643500),(872,1842030525603495980),(875,869298644079460514),(876,106115557081250),(877,138549807710341),(878,14499618272979467206722),(879,14794766178158820032578),(880,9445602261634255175840),(881,140200551743650),(884,3350845),(885,1139516821281816738),(888,3350847),(889,1108016365720846534),(891,3252549),(892,77380661402821424854696098),(893,3318085),(894,633883637795502616463772221585),(895,3187015),(897,3252551),(898,58337607600934473249865883),(899,3318087),(900,342312608973602825),(901,14942340130748496445506),(902,27381252195),(903,13355376725),(904,16913375373),(905,5192925808548345748405532554133630),(906,1112492474403037332),(907,262472305868950137102397882384),(909,864757655955570729),(910,3318097),(911,3318109),(912,77378373745326614956474513),(913,76170886807767536089759877),(914,3318111),(916,9445872513900344991932),(918,106113677393944),(919,5704802357),(920,1081451),(922,11275370536),(923,14228160596),(924,12885983296),(925,16912515196),(927,17046732926),(929,3285357),(933,1002763471823784578798152417346),(934,1081456),(937,1081430),(938,15436120166),(939,1081368),(940,15033466976),(942,1139548159443583138),(943,37783101318059662709923844),(947,136901815607429),(953,12148088853),(958,1148554809747972277),(964,12080676916),(970,563003284902903825),(975,127005942497455),(977,123709823819986),(979,1148557009912398008),(981,73753182904654541010378920),(982,981897982156013608),(984,9003002018649834012820),(985,15053034108739421585474),(987,1139534415078375572),(989,9445881510650816430255),(991,13355434071),(993,37480722203628425615786028),(994,6494042131851214160008),(996,9445746397716004733073),(997,9335065917328412917905),(999,5172638446277990141194655717916862),(1001,932333093527847048),(1003,140754468642997),(1008,3837386660635610390535),(1014,1639378441399312428),(1021,2150098844208105591415719610859524),(1027,9445872482560639369376),(1033,2150098844208105591415721020260358),(1039,32038674249289998237212676),(1045,1117012568181407864),(1047,1044962122311188646),(1049,1044962122311188649),(1051,9445881522747256512685),(1052,9335097457368540455074),(1053,468430992672546863),(1054,1035926878865449012),(1055,508942496181723153),(1057,73751264213560905203613829),(1059,16644079736),(1061,73753182904654541010337960),(1063,4169432557562009690129),(1068,4169432579004164341805),(1076,22541666254855),(1083,3837242549296160636935),(1089,127006747828393),(1095,508963938873499696),(1097,17114833121),(1099,468412297619251205),(1101,1148540514217754688),(1108,463924093772251215),(1109,1139548160517644476),(1110,46732801212441),(1111,4169459613798484156433),(1112,846777897163497605),(1113,69827377741886),(1114,6308946005),(1115,9408979023553500029150),(1116,69825297276990),(1117,77077323026176458423279776),(1118,136905708282040),(1119,572024230469492798),(1120,92367097765991),(1121,6308945971),(1122,16711950520),(1123,5192923331459341326499108607402132),(1124,9445881522748330311893),(1125,16980222097),(1126,75869282704328803736100958),(1127,1157562001754161216),(1128,1134995625105686592),(1129,977380083239649332),(1130,1148553160883421371),(1131,4169459613796068098093),(1132,9408979022452780179644),(1133,1121531561642492073),(1134,1157565308677881920),(1135,382835107800752147),(1136,9408979025203170083004),(1137,1148557007965921461),(1138,292766963879641105),(1139,9335174032859749687509),(1140,1148541614803321025),(1141,1148557009912398040),(1142,4464621033075656753200),(1143,8117540287062857785477),(1144,1153060607593136290),(1145,75264635295547308257509400),(1146,15089819494548301324294),(1147,92367097782377),(1148,4686035998007800537120),(1149,436871705521192977),(1150,1153060609606779061),(1151,9003024536647971258573),(1152,9445881522748867313852),(1153,9408979022453115945148),(1154,9150125543098461863989),(1155,869296994543542434),(1156,118761551667348),(1157,42041906573270440252408935167459459104),(1158,136905774579798),(1159,136905640345652),(1160,1121515065813467188),(1161,572024227247915055),(1162,8560307184677793996933),(1163,139104663273524),(1164,262470492037476332793191841836),(1165,42540427918928269018182463084981125265),(1166,1139529467276443796),(1167,118761551708308),(1168,1022420481855627428),(1169,47834460618772),(1170,139105066270744),(1171,1071984270166769833),(1172,8560226107788529762329),(1173,633902376256405123706014400657),(1174,9003002016999425859732),(1175,8117526762519073726612),(1176,1139514621653680180),(1177,1044936279962443912),(1178,69825498669118),(1179,90713736257556),(1180,382843355748802580),(1181,9408961008054002262200),(1182,1153060609606820021),(1183,508942496181854240),(1184,76774611401913203691667460),(1185,6493974569610265034885),(1186,88515048603696),(1187,69827377725500),(1188,9003056067342652514500),(1189,136901613223960),(1190,77380587462706798827044880),(1191,7121289990348647751840),(1192,9482747966750613733440),(1193,127558517170340),(1194,563003285440167968),(1195,1044959372659425413),(1196,45633759518740),(1197,136903493566612),(1198,563000534983155732),(1199,495453140528291910),(1200,2271904730338006202848682145497134),(1201,1148557009912447198),(1202,1153061709319823535),(1203,2150190453584585897409895756611588),(1204,123616465476733269268643844),(1205,7121298999747529801873),(1206,869296994543485073),(1207,76171071437359852419358856),(1208,8043699247229109936261),(1209,20605326119331164377463208779991875628),(1210,572010484829143110),(1211,8818579617206003564698),(1212,1126021967399051474),(1213,633901773675207329294551203934),(1214,71334740861516985945653381),(1215,5839167558),(1216,238708374114467845),(1217,4612194982365254754352),(1218,71333560125763488272449669),(1219,67294459461369186952546179959122133058),(1220,9224471042172615540923),(1221,69827377856604),(1222,1126004373065261210),(1223,77380661434359820144066734),(1224,238718270792957957),(1225,140204511707358),(1226,382851601616109593),(1227,1153058410180968617),(1228,123709823819957),(1229,436884902144081945),(1230,4612122903329531928601),(1231,9445854497302812360917),(1232,562985691106377760),(1233,4612194960922965778464),(1234,37783101264002721608179737),(1235,1148555905367113890),(1236,9445602261634590720145),(1237,136903760986196),(1238,1121515615501844520),(1239,58337681405932864185581713),(1240,563017031214440493),(1241,508960090515308561),(1242,1787965337157812228),(1243,563017029805252677),(1244,414377898519330836),(1245,1121526065158439108),(1246,9445602264933595480209),(1247,9445602263833815408807),(1248,572010484829167686),(1249,572010485164728400),(1250,53329065615377),(1251,1144051206965936180),(1252,277331515939624790701357154348),(1253,117110136447109),(1254,9445881507353825239200),(1255,626452065303857769845063417908),(1256,990895284665188492),(1257,414377898519330841),(1258,67623992074260),(1259,4612100396326712680473),(1260,475423382946137693177195593753),(1261,563009333223923732),(1262,14610298737421724516418),(1263,1153027619828285585),(1264,68725651431484),(1265,563000536661000252),(1266,9445746396616224669841),(1267,140202498285778),(1268,382843355278901268),(1269,936845489248239752),(1270,1008872844031688745),(1271,9002839869819446468756),(1272,382835108740366361),(1273,108862993629286),(1274,1153060608063275196),(1275,108307600261140),(1276,7121289990348245041297),(1277,68726724976693),(1278,414379000178581529),(1279,4612122915425703338009),(1280,1107989974287294630),(1281,515039277629059442638784151688),(1282,3910998008641085620268),(1283,9408965512754617868478),(1284,1148553160883396798),(1285,9445881505703014105250),(1286,508942496047636512),(1287,8560262142083107954821),(1288,77380661434351570115723426),(1289,120960776315013),(1290,1098999269854716114),(1291,1144006670839177256),(1292,828761849185075333),(1293,68726725271643),(1294,139654017376430),(1295,9335174024612069245012),(1296,391859901389250585),(1297,1099005867595505828),(1298,1067415241476603952),(1299,1121531562716496053),(1300,495453140528324678),(1301,633901773896676362166604251298),(1302,9445881522748464136354),(1303,1148531716178313370),(1304,7674633757517434462344),(1305,572024230469492830),(1306,1139547610023633089),(1307,136904701427878),(1308,8117414164280642797713),(1309,633897540553135672388972970128),(1310,1153058410180960440),(1311,1013429776952729733),(1312,9445881521099733999806),(1313,9408965508355497230498),(1314,9445602263833815359650),(1315,134702254981172),(1316,1153061709118619870),(1317,16711876792),(1318,70124929224335269256724533),(1319,9445746396616225038496),(1320,9445872500154570481824),(1321,69827377872990),(1322,76473265944736015861588117),(1323,9445746394416664912032),(1324,73753072152125359902728340),(1325,1013430876934627488),(1326,972894630654935133),(1327,136904701575352),(1328,77380329122716427379663008),(1329,1099005315826131108),(1330,7231862348606625349765),(1331,1071953480082833553),(1332,77380661330747888367894688),(1333,9335178535359395406012),(1334,1126004373065261234),(1335,1148524020201046182),(1336,846777897163235461),(1337,76472675441738631538278548),(1338,1099002567047020653),(1339,1035944471051493460),(1340,9408979022453182972082),(1341,9408979018604825272344),(1342,1153061708783009985),(1343,1143993478645424169),(1344,1108016912322150575),(1345,9445881522744840306863),(1346,4685981960860727042096),(1347,9408965512753543889007),(1348,79169199677481),(1349,8117414159882596286597),(1350,42041784819391696973237511897744130128),(1351,79168125870104),(1352,1071978770998018193),(1353,1134986279256465449),(1354,954842291477291049),(1355,1008898683628757088),(1356,563009333223759925),(1357,572019281996005463),(1358,311992929976338370547801489474),(1359,69827377872958),(1360,76771438557433324471173196),(1361,1130537662727880868),(1362,7121298999747529670705),(1363,103908211294240),(1364,3911115110478942609412),(1365,9445881522749001416894),(1366,1076490610653593648),(1367,752191854459879465),(1368,981897982156111924),(1369,123314603042287727034376258),(1370,8275537589216073184804686313168962),(1371,1040435979876712614),(1372,62129588469808),(1373,14161600599),(1374,626467481986069688538785587220),(1375,959376134184910997),(1376,10804731924),(1377,53332421550148),(1378,572010485097603104),(1379,633902377326325248143867379760),(1380,1144045712495337641),(1381,37480611392548597437677612),(1382,140202833617065),(1383,1153061708313116847),(1384,981897982156210240),(1385,20771378196846996932004104412875571244),(1386,1144034165945630846),(1387,936845490254913669),(1388,67623992074276),(1389,121501739794452),(1390,1067415241476603984),(1391,9445881489759759892640),(1392,572019282063188035),(1393,210472778815035258179799793668),(1394,7637744768020833730696),(1395,1135026966690889852),(1396,508960090381459488),(1397,62129588469840),(1398,16912310332),(1399,14905446628856040955950),(1400,623996741465658408674394505376),(1401,2150158270771006118243477641109550),(1402,8389484636),(1403,68725651243067),(1404,1117007068609519736),(1405,4169432591651031081001),(1406,69827176046639),(1407,98963563388949),(1408,9408979022453853921468),(1409,1098981675319459988),(1410,277330608654923736974124138512),(1411,4132476041012858945552),(1412,810717210481524788),(1413,572024230469156911),(1414,8302034753247350358161),(1415,1148555359436914863),(1416,68725651284027),(1417,382828510462550021),(1418,3837386691975785865248),(1419,139101174407316),(1420,139101174407332),(1421,168797668150216573936684183442075429158916),(1422,1008905279020638229),(1423,8523702366),(1424,69825297129531),(1425,1157565308946219072),(1426,1157494381789184064),(1427,134702322122836),(1428,9445872513900345000045),(1429,572024229395554336),(1430,572025876515348512),(1431,1613989),(1432,5172638446277990208748650128474302),(1433,9003002017000365523125),(1434,69826370846779),(1435,14905446628855839596585),(1436,8275485590897981956027835883208736),(1437,571992890025566240),(1438,119860593524822),(1439,4649056922773817245740),(1440,9408947493957323702462),(1441,9408830384972439847024),(1442,14295769269),(1443,131400163344478),(1444,7674638256168252850309),(1445,122408425186410819356295234),(1446,119688342092277903713206338),(1447,17593863905287),(1448,121502545199136),(1449,46731995848709),(1450,1153045214430691535),(1451,614081130122143145027645145104),(1452,68726725247067),(1453,562985690770808864),(1454,76472122016892924422422673),(1455,972890232742617221),(1456,139654017458350),(1457,9002970478057132277924),(1458,1468220762757849127),(1459,200665972908036),(1460,864784046919589952),(1461,9076653869361316356265),(1462,130300517253180),(1463,8744801644812892143752),(1464,563017030878896181),(1465,4685981960860726730799),(1466,1148555360443424943),(1467,1153045214162182304),(1468,572025879736934494),(1469,15436865735),(1470,9187451443338951557268),(1471,1153061709319880894),(1472,9335092956520309489832),(1473,1148555360443572417),(1474,9408979015304142626978),(1475,4169450606599229276177),(1476,136905708208312),(1477,572019281996005438),(1478,1044942874816946247),(1479,135805256892580),(1480,9003002020299101733012),(1481,9334921749357805625368),(1482,626472924513729499856714235968),(1483,9335119974269313351744),(1484,139102516609205),(1485,136905037242564),(1486,6457112614906776092808),(1487,959367887847833733),(1488,120960776315028),(1489,136903963353236),(1490,1148554809747972265),(1491,11769500150070453567554),(1492,8744801638765108428936),(1493,12147925016),(1494,797199263834407016),(1495,136905171460193),(1496,508942496047505425),(1497,572019280922157135),(1498,5192928284428424143503154749046957),(1499,1153058410315284664),(1500,1107989974488645798),(1501,22542136057863),(1502,101167217918085),(1503,1153045214564942032),(1504,9408848406517774909536),(1505,8781690634855623934039),(1506,123709823819924),(1507,9445872506202488479932),(1508,99517077823528),(1509,122610311659660),(1510,563003285842878496),(1511,563000535318634528),(1512,52232909922324),(1513,9445746396616225054880),(1514,563003286044188752),(1515,75263934305763913476087968),(1516,68725986992195),(1517,9445872513900345000129),(1518,53330676228116),(1519,140754200477921),(1520,139102516822164),(1521,77379554490089513927573649),(1522,1148545463832297679),(1523,4169432591649823129647),(1524,69825498636355),(1525,712771),(1526,9445881514501254799550),(1527,73753035303663860895252612),(1528,38387564205351728073662512),(1529,1153060609606779073),(1530,140204712886465),(1531,436884899660726280),(1532,1153061708313141438),(1533,1153061708312993982),(1534,563012080190865453),(1535,1787953244006555652),(1536,5922721114836959459402475278508036),(1537,1044952222545002582),(1538,129757943079076),(1539,1153058408301600937),(1540,1153060607593390268),(1541,1099008066954477781),(1542,508963937866604583),(1543,140754200477912),(1544,140754200355032),(1545,122105677222655503727239217),(1546,9445746397716005126337),(1547,8302007727800557535380),(1548,1153045214564942040),(1549,508960090515251217),(1550,15101239444),(1551,8302034753247350726816),(1552,572025879736934462),(1553,9445881507354093682848),(1554,81919455436868),(1555,9445881507354093674656),(1556,139653480300713),(1557,8302025743848535875744),(1558,140204712829121),(1559,1153061706366836926),(1560,3837206520499544596488),(1561,138554371571901),(1562,9224385468831423414426),(1563,127558516908165),(1564,4169459613797343305769),(1565,6308945987),(1566,123153825849411),(1567,562985691106394148),(1568,544997684499980329),(1569,1040435979876712617),(1570,508960088569397265),(1571,990910679573217476),(1572,8560239617486827618436),(1573,1040432680335081608),(1574,5132068673496107718019775329861680),(1575,1010196855158174857030877593632),(1576,140204713033950),(1577,140204711993439),(1578,9335065929974743187652),(1579,1148557009039925461),(1580,572025878461669447),(1581,101167217803412),(1582,32040297616812779986280454),(1583,98967322140813),(1584,1098981675319500948),(1585,12148088980),(1586,140204712902849),(1587,7674714826158011154568),(1588,102266125434927),(1589,8523224517305122979973),(1590,7969952820925654245509),(1591,981901280825409620),(1592,262474421489161483201370275844),(1593,21104030009139818081447655068085469228),(1594,88859885128367218314510342),(1595,15503769769),(1596,136905573990569),(1597,119860593524760),(1598,1148557008301613246),(1599,56631359103055),(1600,18777536203173855027162887571324141584),(1601,119860593524848),(1602,121510330744944),(1603,8560068465856640852101),(1604,9003029034199143522468),(1605,436895897461628953),(1606,563000534513369133),(1607,16040902799),(1608,77380513828852892930793632),(1609,1468229559052197894),(1610,1121530463204868265),(1611,69825498636373),(1612,544751954966973252719281979540),(1613,9002961468658854166676),(1614,972891881875234825),(1615,16711950517),(1616,9076667380160198467753),(1617,1139538264241643693),(1618,549493036447842323),(1619,626472924033879932118852436052),(1620,508966138500735024),(1621,121504558719036),(1622,4686017992406793510960),(1623,139101174407337),(1624,127557644738724),(1625,106115020120188),(1626,626473226744648405331644784657),(1627,77078245480485827631571026),(1628,1153061705090981983),(1629,1004372544080191591),(1630,136904298733752),(1631,140754468937897),(1632,4686036006804967399511),(1633,572025879535558743),(1634,563003285574426644),(1635,4538191810746502094868),(1636,69826371084375),(1637,515041091128496350622567727240),(1638,1139534415682609300),(1639,508960089911697440),(1640,1010193228122421062065237540896),(1641,120960574963860),(1642,69827377856572),(1643,103913848479780),(1644,2576128491667288936085707345477676),(1645,9445881522748867125436),(1646,31434322051474522389135381),(1647,572025877991931983),(1648,9261364524271848161428),(1649,2515281262251981731508037960171586),(1650,4685909894469454929945),(1651,37480722203630075017445420),(1652,1022438075987951764),(1653,53332622811168),(1654,12876304794493026664514),(1655,9408961008055076266200),(1656,1112523263144820949),(1657,885524789128048197636),(1658,19948751844240868136501252),(1659,163426221028544491710826299398),(1660,32038674249289998237229062),(1661,572010485164728352),(1662,436899197473169440),(1663,1008926177124515936),(1664,262470492037476332790507159556),(1665,127004935733380),(1666,4612235519711716900941),(1667,495453140528029734),(1668,131407076245681),(1669,8560118009301034123397),(1670,1067474069577007252),(1671,262472305979671137239970709570),(1672,1062977068563013765),(1673,4686022496006420889679),(1674,1153060607929073880),(1675,119687567288493311217205314),(1676,990912325283381388),(1677,8302030241950336450612),(1678,8117526774614708363397),(1679,1022421581635739802),(1680,3837206520499544596516),(1681,108307734503444),(1682,127004935118933),(1683,15973802153),(1684,563003285440184340),(1685,490945691066671136),(1686,1139516267297505344),(1687,572025878663061566),(1688,633901773896446660992952451232),(1689,563009331411722260),(1690,4612172453920750608409),(1691,9150346227178059522133),(1692,810742502202318997),(1693,46732801155080),(1694,88859885123832280323784710),(1695,9297717512835426689077),(1696,344404140697113256756125769946687621824536),(1697,15839076485),(1698,8302034753247149424800),(1699,28039694196755),(1700,8302034753247149031505),(1701,4169459613798484017169),(1702,136355280920696),(1703,1135043456881819768),(1704,74357424264358696855126184),(1705,4612122914324849532953),(1706,3837314625581896466439),(1707,120960574963733),(1708,990909030102990873),(1709,3136216737647807332357),(1710,136905574064297),(1711,68726725025851),(1712,36574175502955781263065105),(1713,990895282853200005),(1714,2576128492272046993798198600974340),(1715,3837161484502867968005),(1716,16711950505),(1717,436884902143983641),(1718,864788446912544809),(1719,563003286044237904),(1720,436900846203306001),(1721,68723436593188),(1722,572024229798355023),(1723,68725584339012),(1724,33853944816841031409844268),(1725,136905708282025),(1726,69826370871355),(1727,68726724984891),(1728,831924723608170158328480210953),(1729,4686036006805369921598),(1730,342311506039324676),(1731,262472304909615844883737878544),(1732,31433842382078812805603349),(1733,1010193228122421062065371955266),(1734,8523413694878959665321),(1735,17614360255194815450199064448174727207),(1736,468400752277233669),(1737,7181320242),(1738,292763115857453076),(1739,123315119627687931564097602),(1740,4021858607171692167176),(1741,129757405847648),(1742,1153060605781278753),(1743,572019281391763503),(1744,3837386691973973352455),(1746,14610330271413866733609),(1747,1126006022466920626),(1748,68726725247027),(1749,103914922221588),(1750,5132066198221377699002591504400552),(1751,149741855825782718108185127149784916967428),(1752,140754603188319),(1753,1157564200911634496),(1754,135252682408099),(1755,76775608134158308070506665),(1756,88253983147315782721110020),(1757,6862986027123340492945),(1758,4990047224107304935452195287081096),(1759,140203303690415),(1760,77078356097896028828934306),(1761,4169450606599229415441),(1762,9408979022453115568290),(1763,990879888884990013),(1764,76473081445760184695980065),(1765,135252883734691),(1766,66527500754968),(1767,2150098845719558045365482201071620),(1768,495453140528324615),(1769,77380587633871626240901282),(1770,77378373745326615627579552),(1771,1153061709319602288),(1772,5192923329947298464132501670740128),(1773,77380440032886441267478624),(1774,1153058410180968641),(1775,1035883995092918293),(1776,1148557006153965730),(1777,1148557009576755393),(1778,131407076245551),(1779,77380661434359820748185790),(1780,9445881522749001294014),(1781,633883637795520633611060773009),(1782,75564874335436931207626914),(1783,92367097765912),(1784,1035926878462746676),(1785,69520318749589712482844736),(1786,936843841323016328),(1787,1008872844031746144),(1788,70124818818631641123307656),(1789,270245118056177705),(1790,1035920281392980070),(1791,1143983582705688617),(1792,1144006672785547369),(1793,163427732407193452979226296326),(1794,92369916469353),(1795,42540427918928269018182448791195353104),(1796,42041784846636052417232559821569532037),(1797,810740300024455220),(1798,134155922120837),(1799,127558852419759),(1800,68010268698602297288294545),(1801,76775866388575340004229286),(1802,42041521078739790962570511624012234772),(1803,9335047913926496157736),(1804,9445881522749001294017),(1805,139102448910423),(1806,77078356151939224357576866),(1807,4685909895568966672416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17946ce8259045d 0x158c379422f89c6 0x8bc331879d05b6 0x8dc08f84e31a82) (w 0x10ec46183430472 0x1e042f28e151726 0x8be0c28abd0f06 0xbea55ec1e51675)) (q (w 0x2cee29c82f91826 0x34f2609c15111e1 0x10f44f24d3d8242 0x1d642498e0893cb) (w 0x35062e887bd0eda 0x25f46374d9d9702 0x2f40dd80690156 0x15c06980d500fa))) (q (q (w 0x74c56b41bb8576 0x12340dd873700aa 0x174429876907ee 0x29406a41d381d2) (w 0xeec1c7497d80aa 0x168c11088c30872 0x8bc6ce81d29b47 0xf405780e904e2)) (q (w 0x6142f380b1008a 0x37451f807c830b 0xf406781d3817a 0x1cd40588055014a) (w 0x1f9c07584850ec2 0x8bc0c287e30fba 0x61605780e900ba 0x158c2888353074d)))) (q (q (q (w 0x13cc2a5885b0b22 0x173c271852709de 0xfdc08e815902ae 0x10c6d187690472) (w 0x2bc07480b1008a 0x1f8c42988690cde 0x179402e84f90ffa 0x138c293895282b3)) (q (w 0x8e451fc11d074f 0x13e405880431b46 0x5643f3880110d2 0x165a6cec22f030a) (w 0x36726d1c1a90342 0x61411781591702 0x8bc5c0878e82b3 0x5660ac805d0f16))) (q (q (w 0x142a0c2c52d132d 0x8be2f2852d04ce 0x6726cec0510c81 0x3dc51841d183a2) (w 0x61633581849c13 0x385602a804b00f5 0x342a710c0a50c81 0x211c11489070a5e)) (q (w 0x179413182d504b6 0x20ca685c7d1029e 0x7dc29c4e238d0a 0xbf417c874b1c4b) (w 0x33942648ceb07b6 0x3672713c0ef0942 0x3ac3b68759014a 0x2f744298493015e))))) (q (q (q (q (w 0x4cc4ab4d9d80ba 0x1ff43c48e2989c6 0x36766ce81589c57 0x19142b187bf0a2d) (w 0x9b6250826d0b36 0x124c39c8b691c41 0x2bc07687bf8eca 0x299a5b4c05d102a)) (q (w 0x2062710c5790412 0x2da60ac8d9d16d2 0x36ea6cecdb70a25 0xb4069816f0176) (w 0x1cdc643864100aa 0x20ca069c7690f6a 0x38a4320c329064a 0x46c0c98d9c990f))) (q (q (w 0x34a6cec14f0bca 0x34e246814f190e 0xd0c28b81d5054d 0x168c08e843902de) (w 0x34c14382370476 0x53c02e80b1007a 0x2b2469340d39b3a 0x3a407580d28a2f)) (q (w 0x1747158893015e 0x2054714873881a7 0x20dc5084ac980ba 0x284624286611b8a) (w 0x2da40ac80d31591 0x15407d81d281a7 0xbe471282fc83a7 0x56429480d29593)))) (q (q (q (w 0x2b0656082a081a7 0x5ac0b9803d0161 0x98c0a785e51582 0x372c5c280d682d7) (w 0x5aa06bc5e504c6 0x34c1318dcb0a52 0x50a069c1590bca 0x181c2f08661096a)) (q (w 0x2b240bb8aee8287 0x2b06344816b9676 0x1e2c3bf852f190d 0x34e0ac80d300ba) (w 0x5662558a7b18ad 0x12ae0a7852904d9 0x29ee14382f51899 0x2ada59dc21f046d))) (q (q (w 0x158c15f85190b82 0x10ec16d88b90686 0x2f6a28cc5e5086e 0x12145b4c7a30b76) (w 0x68417e4c4d8cde 0x39a643c28f0476 0x14ac285445188a2 0x10fc6084d9d8bba)) (q (w 0x1774295899e9b6f 0x38746f4848e933f 0x19ac6db448f85ba 0x267e2e8899e9b6f) (w 0x36ee2e884931ba5 0x371604684851789 0x38a43ac4dd381a6 0x2f0a70ecdd30a52)))))) (q (q (q (q (q (w 0x2d1e2dc85f9168e 0x2f0e24285bb0f45 0xd0419d83910645 0x2b40208ac09c4b) (w 0x582560c08f012a 0x2a5c0fd8ac1147e 0x20c43f3887b10f2 0x38745c0881910ea)) (q (w 0xd5c63b4b8181a6 0x345607d8d1509b2 0x12bc5a3811318dd 0x17468a84990966) (w 0x12643e44d15829e 0xbf407585190ed2 0x5840af8233027e 0x20a40fd85231582))) (q (q (w 0x216c42e80fb10ae 0x123468a82710fc6 0x1745c08853102a 0x261c0b54b8181a6) (w 0x12840778ceb163e 0x4341728dba930f 0x304a5a3c4a1168e 0x149c1d3826d022a)) (q (w 0x304c5a34d158926 0x261c2644b478926 0x261e07784a119ca 0x216a609cd151701) (w 0x304c4148815130e 0x19e25c0c05d1702 0x34c5c0863f1b8a 0x6ec5188a729827)))) (q (q (q (w 0xfc3b481bb87ee 0xf4056816b0d12 0x12340478095011a 0x3ec3da88571052) (w 0x1da402881ba94e7 0x23453980b301d6 0x216c07d87b5091a 0x16420ddc0d300ba)) (q (w 0x190c66c8c390732 0xbdc28c82c30582 0x57c119811f027e 0x7ec2918ac102c2) (w 0x216c0dd82710fc6 0x20a442b885d102a 0x34c02e86791826 0x35020ddcb810c7e))) (q (q (w 0xe3a28cc76d01ee 0xb6c1de8643806e 0x128404780950876 0x2cc020838e94e7) (w 0xe3e21d82db077a 0x2b0631b85bb19a5 0x2342e882b30926 0x4325c0c1bb01a6)) (q (w 0xfec669410d85aa 0xf4c3794c13886e 0x11641d78c6f079a 0x33344fa80d101aa) (w 0xacc24681070a8a 0xd7e3da835e88b3 0x2cc4e280e91299 0xd7c3f1805d14e6))))) (q (q (q (q (w 0x1794159845910a6 0x23427c805d1702 0x246a1afc1bb01a6 0x35468683ab059e) (w 0x98c06f43ab8566 0xb42379c7bd08b3 0x1bcc159894d81f2 0x17442982b30926)) (q (w 0xd7c33780d3011a 0x98c086435f8376 0x234609410d829e 0x1cda379c4930942) (w 0x117c4fac0d500aa 0x3a40af8589098a 0xb6c05980390ed2 0x29cc4a089c50876))) (q (q (w 0xacc08687e30a46 0xd7c25086f310b6 0x18fc04684f900ba 0x4360dd80d3012a) (w 0x342c02e894d10b9 0x40c168435f8566 0x6ec086835e8de7 0x1ff43d287b6821b)) (q (w 0x434069808d00ba 0x389c1438ac08377 0x1fe440280d3011a 0x1743fe8493122e) (w 0x20043fb810d1012 0x19e20ddc10d0376 0x18fc069808d0f6e 0x4343d2805d0ffa)))) (q (q (q (w 0x100c58241bb8376 0x271421b82db077a 0x11621afc4a10876 0x124c15987a5011a) (w 0x33821dec05d0ffa 0x41c2a286370756 0xeae24982b30cde 0x1ede02e8dc90ff9)) (q (w 0x1edc4d986f30ec5 0xef41d58801139e 0x23427c88090566 0x245c3d287fd01a6) (w 0x6ec176810d00ba 0x18242048978821b 0x8bc08641bb8926 0x53c1368852845f))) (q (q (w 0x14b402e822f030a 0x5820c2c10d0b8e 0x174653422f8606 0xc0e0c2810d0bce) (w 0x23c04a80ef071d 0x124c3ae438f8942 0x9b4466811702a2 0xc921d5c4a10a4a)) (q (w 0xcdc19784090722 0xdbc1b8842b069e 0xc9a1b7c52b0882 0xd542df8515022e) (w 0xdbc2158429004a 0xd562ee852b0882 0xc0e18183ab0219 0x13e41c7805d143d))))))) (q (q (q (q (q (q (w 0x2e521b7c05d0fc6 0xc0c1b785c70a56 0x614069810d00ba 0xc0e3948c6e830b) (w 0xcbc31483cb1561 0x14ac1aa85bf0812 0x179c469891d0852 0x124c6db88010b8e)) (q (w 0xd56046805d0ffa 0x34a16cc2d91235 0x4360c2810d06aa 0xbf417c82c1166d) (w 0x30b4626887e830b 0x53c71043558ba2 0x146427d827106df 0x124c07480eb0eda))) (q (q (w 0x37021c7c8190f7a 0xeae3de84930a5e 0x9c43f380450a31 0x21fc1c780b30756) (w 0x34c046810d1ba6 0x50a1aac10d06aa 0x2184429848d0b9e 0x43402e83550f6a)) (q (w 0xbf414387128287 0x124c45085d103fe 0x209c07784bb0cf2 0x12640dd8ad486ab) (w 0xdc518843b07da 0x2134059803d19ea 0x2d743bd80f702aa 0xd543bd80f709f6)))) (q (q (q (w 0x3bc24987d90a5e 0x4fc55b4355904e 0xafc31b815b0b7a 0xbf46b582870466) (w 0x9c43fa8e0103f6 0x12ec33c88a51142 0x2341aa882701de 0x124c2e8808f012a)) (q (w 0xd560a1810d01a6 0x3e41c7c45905a1 0xd5415984930fb2 0xd56069810d011a) (w 0x56c02081c71b9d 0x13ea1d5c23302c2 0x388a1b7c0f706de 0xcdc2178ce907f6))) (q (q (w 0x124c2e8852f0c82 0x27cc55d8a78877b 0xef408c800b0236 0xef604684f90ba2) (w 0x355a1e5c79f09f5 0x127c32144598926 0xfec28cc4370872 0x23c27c80b308b2)) (q (w 0xf2a22cc0ef012a 0x10bc3b281c90b86 0x1ce43ee8337138a 0x36d422c84930ba2) (w 0x23417483bd04e2 0x34c0a18c2d0bc2 0x7ec117435586aa 0x127c3d98592845f))))) (q (q (q (q (w 0x1324344868b15de 0x8c4622803f05fa 0xef607781ff07ca 0x1a41a783ed07ad) (w 0x10ec63784990aee 0xdbc01b8b5d0902 0xef43b48cf501ee 0x1ed442b88290166)) (q (w 0x2054077815500ba 0x23c04a808d01ae 0xeac17e40d780ba 0x25407781fb05f6) (w 0x30221b7c523011e 0x12dc25c8c6f092a 0x20545c28c650cc6 0x20a406b87e306de))) (q (q (w 0x17443087b510ae 0x1741aa885d10b6 0x35e0a180d3021a 0x50e24984410f61) (w 0x23406b85c70fb2 0x258a1aac10d01a6 0x267a1b7c5770972 0x35c1aa83ab8cbe)) (q (w 0xa9c10d830286ab 0x1ed42e3896506de 0xd54430865f0c0e 0x35e06b810d00ba) (w 0x25f210dce0d0f11 0x27143c4876301ee 0x1f6c0fd82fd050e 0x3bc24988090436)))) (q (q (q (w 0x28444008c2d0fee 0x1e9448b810d101e 0x43606b805d0ffa 0x96015802500f9) (w 0x1294015c403086d 0x1e2c6e9878e8437 0x27a181c05d021a 0x27e3c3867f0d36)) (q (w 0x1dfc2558271168d 0x19e4086805d0f16 0x1e7418184bb05da 0xacc1c74303821a) (w 0x34c046849301f2 0x174086878b0efe 0xc0e08683030f0a 0x10da1aac0f709f5))) (q (q (w 0x27e04f836f880a 0xc0c2e8877f0285 0x34c046805d0f16 0x17440ac4143821a) (w 0x50c02e810d0f16 0x10e424f834c82b3 0x1a3c20286ff086e 0x58401a804719e6)) (q (w 0x32d40fd8d9102b6 0x1dfc331848e808f 0x28fc02343038ba2 0x31ea023c7811bde) (w 0x16fc2048be5062e 0x11c29785d117c2 0x1744069808d09f2 0x50c303805d0f16)))))) (q (q (q (q (q (w 0x1e5c3cc81590f1e 0xc0c3c54047821a 0x1e120acc5e100ba 0x50c0868159008e) (w 0x11c1d58142808f 0x11e086805d0f16 0x13742a583d9030d 0x7fc3b0410d8c66)) (q (w 0x1abc079415983f6 0x61e2f18e1881e7 0x174423e8409084d 0xa8406d8c648607) (w 0xd36616882081b7 0xe3e2da85c304b5 0x46c1c884090b89 0xbac51543ab8232))) (q (q (w 0x124c5ed43bd8c0e 0x16ec21343cb8ba2 0x13d469c842e88b3 0x21fc616881888fb) (w 0x12ae2b18bfa891f 0x13ee24285d116d1 0x122608c81170911 0x134a296c63f1a59)) (q (w 0x17c2297c43d07d6 0x31522c9c5df04ca 0x16c447346418b76 0x12142e888c68c87) (w 0x1394320467f887e 0x12142e88bc70c6e 0x315c2588b9689cb 0x1a3e1c883268c83)))) (q (q (q (w 0x315450985bb0226 0x190a34dc4851c4a 0x12142e8863709ca 0x31c48144e5887e) (w 0x3472321c4850ba2 0xcd423e46af866e 0x1c4e3eb87da8de7 0x1c2a394c0e915bd)) (q (w 0xbf456485891992 0x24640e585908f63 0x30b456847b78f86 0x9de44d8276918f) (w 0x24c2466c2b3104d 0xacc13b48e78572 0x23242ac88370c0e 0xc4a13bc493119a))) (q (q (w 0x196407e8563175a 0x131c1f284990ec2 0x12ac2c848cd8996 0x2304466872903c6) (w 0x385c6f485e10fd2 0x240446c854b08be 0x1fbc3ee87f51bc2 0x336a255c5d10f42)) (q (w 0x1dea394c2770ba2 0x23364508a7f170e 0x233446cc0fd1235 0x18e42a5855b059e) (w 0x209c2e884930fb2 0x9dc25587291c02 0x28cc13f82c484ef 0x17e4594427f9716))))) (q (q (q (q (w 0x50c54d881a8957 0x2084250863f0456 0x1ca647382770566 0x28cc04680d30fd1) (w 0x18dc2dd85f919a6 0x174411584c708be 0x34e3f787130942 0x23447d80f91c0d)) (q (w 0x156c2dd82cf19a6 0x131c22f86390c6e 0x1e5c3e684a10ba2 0x34e13b872901a6) (w 0x17443b787c111b1 0x1c4c3eb80468e27 0x17e45198649057e 0x131c4d9845f0c6e))) (q (q (w 0x9dc25085d101a6 0xb6447840d38e52 0x1e5c07687750926 0xb6607485d10f9a) (w 0x11662e884590c6d 0xafc076891b0edd 0x28cc32487910f82 0x124c07486370bf2)) (q (w 0x128431f85d10286 0x1ca413b82d90fae 0x17e46f940d381a6 0x124c3eb86370286) (w 0x2084250863f0ba2 0x34e13b872901a6 0x375a13bc57d159d 0x44e45086070226)))) (q (q (q (w 0x33ac29c817f07d1 0x7bc0fc82f90992 0x223414384a105fa 0x3bc3cb417f8fde) (w 0x34c089817f03f3 0x1eb42238ce28227 0x23242ac85e31bd2 0x33ac15f845f07b6)) (q (w 0x185417c84c70992 0x1fac3ef828700ba 0x44c06987f51b62 0x1f7c4c387da82ff) (w 0x5fc3eb8a0d0f02 0x44c14380d3141a 0x16442b18b7e82ff 0x1e7424988c90a96))) (q (q (w 0x148c17b82bf01de 0x165216cc28703f6 0xfa62b28cad0fda 0x1f5c0a18a9b0f21) (w 0x1e0416c863f0942 0x34c089817f01de 0x174466d88a08227 0x13241af879682ff)) (q (w 0x1fbc446884119d6 0x7e4089817f0942 0x1f5c168417f81a6 0x174466d87f483f3) (w 0x164465c84c685a3 0x240431b854b08be 0x62437742d98c0e 0x6fc1478b3e86bf)))))))) (q (q (q (q (q (q (q (w 0x124c3eb88f1101e 0x9d415f82d90fb2 0x7ec2e88a0d05f6 0x249431b42d99882) (w 0xb4416c80ef0926 0x5fc08980d30ba2 0x138c5f28e1685a3 0x23043038dfd0c6e)) (q (w 0xb4428d85231c02 0xb460bf81130ba2 0xf6c16cc02b19c5 0x131c67584c90ddf) (w 0x2fa4389c05d0c2a 0x1e42394c4a1163e 0x12844bd856503f2 0x174439480ef01d2))) (q (q (w 0x44c0bf82d10926 0x158c51640d381a6 0x232441b854b0b22 0x123c0fd8a970f7a) (w 0x34c3f3887910fe 0x12ac65641138926 0x16ec379417f9466 0x32b42a586330b72)) (q (w 0x11c43981f98ba2 0x7ec08987d70576 0x1f9c43c82b31032 0x11c43942bb81a6) (w 0xaee24982ba85a3 0x7f415f89bd0ed9 0x15940fc864703c6 0x156c2fc804710e6)))) (q (q (q (w 0x1f9c2e886390c6e 0x44c15d80d310f2 0x34c40c84930fae 0x152c65682d083f3) (w 0x21e40fc81fb0226 0x124c3eb86390fce 0x1cd2069c2bb01a6 0x1c4a089c0f715ae)) (q (w 0x3bc3f787eb0fbe 0xaee676847483f3 0x2262168c0431301 0x31044464475963e) (w 0x18de2508e1e8957 0x17ac5c581c704fd 0x1fa45a2804684ff 0x132467186011466))) (q (q (w 0x17430a8e1f098e 0x285c3fa87eb0fbe 0x12ec06987ef0cc6 0x198c50b8ceb0fba) (w 0x1bce25d80d30fba 0x1c4e32281cb0ae5 0x1ca640e86631131 0x17430a8b250dde)) (q (w 0x387c16c46ef9876 0x131c26486ef163e 0x34c02e86151876 0x25f439f46ef8976) (w 0xaec11887ed8ef6 0x213424982b301f2 0x17430a86630f3a 0x20de24d849f0942))))) (q (q (q (q (w 0x2a42464c3fb1ab1 0xd0c1aa808303aa 0x2cc21c808d007a 0x232446cc069015e) (w 0x7241ec88cb15a2 0x6ec11884cb0eca 0x1ea43c282bb0926 0x2c9439488371022)) (q (w 0x1264250849f0936 0x34c02e86150dde 0x25c439f46ef8976 0x198c46681bb01f2) (w 0x2362394c4a10932 0x314433c483787da 0x163c0f185630e52 0xf84265839f0b2e))) (q (q (w 0x33ac24c84a1164a 0x179c30a86ef0726 0x1bbe37984bb01a6 0x138c0238c370e99) (w 0x146c29185211bfa 0x1eb2377c6f30dde 0x9fa379c3f307da 0x15944548cc9174e)) (q (w 0x23362df84f48e53 0x1284519859b0e51 0x1ca41f08a8c8e53 0x1d32394c4a10aca) (w 0x124c159877512fa 0x2366074879701da 0x3b424982b30fd9 0x198c07487ed8f3a)))) (q (q (q (w 0x1d5a473c4bb01a6 0x1e441d380470276 0x1dbc4be875491e3 0xacc47880ed0286) (w 0xacc3948b4501d2 0x239c23a8c3b0ba2 0x12ec069866311b2 0x1fb2394c4930dde)) (q (w 0x34c33187290942 0x1ca637780e90976 0x31443f6c57d0eb9 0x6ec46386070f52) (w 0x232c33c84931136 0x1ca43c280ed0eca 0x1bbc25d80d30bce 0x29c193842e8ddf))) (q (q (w 0x11c2768c370c56 0x23046fe833509c6 0x146c25d80d30ba2 0x1c6c3ee442f9c0a) (w 0x1bbe21786ee8e37 0x24a2394c9c5160d 0x232c5a148c78686 0xf7421a877507f6)) (q (w 0xbf21dac3b3076a 0x22ac02c82871512 0x320c71285590762 0x111c2f1875d16ea) (w 0x223430383b519c6 0x18543f786790f9a 0x12ec06985e700ba 0x117c61d8ceb05da)))))) (q (q (q (q (q (w 0x13241ec86ef098e 0x1bbc0fc8780876b 0x7e462082d883f3 0x33ac61d83b507b6) (w 0x17430a84c70992 0x20dc3d641f98dde 0x124c3d088c91196 0x1d8407b84990376)) (q (w 0x285c30387ef196a 0x7e437785d10f02 0xaec39484ca876b 0x1d72223c88d1082) (w 0xe4c64185e316ea 0x181c24981bb088e 0x185433c87cd0f2e 0xbb425d85e700ba))) (q (q (w 0x111e24d849f0932 0x2acc0bb86f10595 0x2fac1f082750f6e 0xbec14386071216) (w 0x7ec6208a0d0cf2 0x127c24d83b5088e 0x174430a81f90942 0xbb425d80d30bce)) (q (w 0x2dd463d41f98dde 0x334c1aa85b50812 0x232c30384930efe 0xed40528756876b) (w 0x34c2f3875b0cf2 0x3c407782ed0976 0x7e621786ef03f2 0x4921dac5651991)))) (q (q (q (w 0x28c4375442f8036 0x163c1cf82ba888f 0x254047868a8ddf 0x39c06083548e53) (w 0x24ba060ca3100fa 0x1ede24980a70572 0x36a377c6ef0995 0x20de0fc80db8cc6)) (q (w 0x1e5a464c7850efe 0x8ac0a187911536 0x23243ce87851726 0x1e1465787828287) (w 0xdaa0a1c14303f2 0xd0c464c535066a 0x1446718403086a 0x1e5c65a83db0eb6))) (q (q (w 0x174402e86150c0e 0x33ac3c9878703f2 0x50c26384c907b2 0x13243c382d891b3) (w 0x1e7470f8ceb098e 0x1e4c02e861511b2 0x5c629a817085b3 0x23662cf84330a01)) (q (w 0x163c60685470f65 0x71c17d45478996 0x2acc362814503d6 0x2b7427645478a8e) (w 0x232429a833507b2 0xd1c2a3850309be 0x1e4c3c381550686 0x236421c849b093e))))) (q (q (q (q (w 0x1e4465a875b00a2 0x50c0fc85d1008e 0x1e5c30389930ac6 0xb64250879d0932) (w 0xb644e5875685b3 0x6c04f42d983f2 0x16422a3c237046a 0x22ac1f0854b02ce)) (q (w 0xbd4144828f14f6 0x230c2018547050e 0x1e1c2e8805d086e 0x181c3c180470f22) (w 0x50c16c84930f2e 0x11c3c8843b068e 0x2e2c179817e8a8f 0x151c3ce87970cf2))) (q (q (w 0x179c2e880470f22 0xb6424982ed0976 0x78c70a42f38286 0x158c64788ed0eae) (w 0x1e7430389930f2e 0x1e4424c84a10982 0x1d6c3db804705e6 0x50c16c80e901e2)) (q (w 0x25467a414383f2 0x2bc059840505b3 0x10ec1a38c3b086e 0x13241a683e505e7) (w 0xd360a181f902aa 0xd343fb87a501b5 0x25458d40db83f2 0x30ec21b80af0806)))) (q (q (q (w 0x1d321a6cceb098e 0xb541598c99014a 0x7e441087cd04c6 0x1b722a3c4c708be) (w 0x9fc2b286ed1992 0x3f4159830c8d8b 0x1dec13188e78426 0xf94362882705aa)) (q (w 0x1324675854707b6 0x36c0fc8c3b08ea 0x1f0441b881a81b7 0x3f4223830c8a8f) (w 0x1dbc109805105aa 0x13241ec88851366 0x36c40d87c104c6 0xd3206dc04703f2))) (q (q (w 0x2cc21d83dd006e 0x1d321a6c4c905e6 0x22341a643dd809e 0x18540fc81550286) (w 0x111c65a82f2888f 0x36c0fc81550ba2 0x1a72179c6070286 0x10ec0098037080a)) (q (w 0x30ec05980af086e 0xbce0a1805d05e6 0x7e40aa86150699 0x5fa1a6c14308ea) (w 0x1ec45c5867905de 0xd3440786371012 0x179c2e882f308ea 0x132461d82ed0976))))))) (q (q (q (q (q (q (w 0x36c263845f19d6 0xd36518875c85e7 0x1dbc028844781ee 0x7e4303888507ca) (w 0x131c22f84c907b2 0x1a7602382f30f82 0x24d466482c30ae5 0x261c3a5874f19c6)) (q (w 0x200c34e888b0c6e 0x131c67582f31102 0x185406d8c3b0992 0x36e023814300ba) (w 0xaea179cb231b61 0x1bba2b9c49b093e 0x25a234ec49b093e 0x1d2e0578095011e))) (q (q (w 0x1d2c24d8ab30d39 0x319440e474f91b2 0xc7419085008f63 0x31442b187b10e9e) (w 0x126402e861505e6 0xacc55242f38286 0x15cc1cf859701f2 0x226402e86150996)) (q (w 0x1ec625082d5109a 0x1ec41f288e70ef5 0x209c13182d51142 0x7e430a809305e6) (w 0x24e06d84a10932 0x264c0dd87ed1905 0x117c2b983930f9a 0x36c24c805d0c2a)))) (q (q (q (w 0x15d428242f38c0e 0x1d2c2cf843311b2 0x15d636e837d0e92 0x14407b8c8f0181) (w 0x1dd417489930926 0xf642ba83e30f9a 0x11c0fc82f30996 0x126c24f84a10932)) (q (w 0x2104303814301b6 0x36c25088a1111a 0x304629874e8183 0x185402e814301b6) (w 0x1c2c57782fc85e7 0x2ba1f1c3e10b12 0xd1c11080b305b2 0x14fc46c85011b26))) (q (q (w 0x181c65a82f30a7a 0x36c0fc81550ba2 0xb6606081430126 0x20e43bd814b14cd) (w 0x165c0f181ff0a6a 0x132c22f8573073e 0x18543a785630fb2 0xf8c250805d1132)) (q (w 0xb6444c874f0ad2 0x12840fc805d0c2a 0x24c06d849b093e 0x2a1a060c0c10286) (w 0x178c17485010c0e 0xb6618e8321109a 0xf640288493088d 0x32d43b1869d05e7))))) (q (q (q (q (w 0x181c32e85631012 0x20143d285e305d2 0x24c16c80c1101e 0x7e42e8805d0c2a) (w 0x24e06d84a10932 0x32d43b782f30ddd 0x151c32e8563110a 0x222c2f182e90c0e)) (q (w 0x24c44088350f82 0x1264250849f0936 0x17430a804701b6 0xae4049c1f90ba2) (w 0x36e29a89528183 0x30406d85c116c5 0x7e404985d10262 0x2b4444d81ba8127))) (q (q (w 0x181c5188b7507e6 0x1d943ae8051185a 0x178c2498c2d0f52 0x3bc07481f90c0e) (w 0x3060a1809301da 0xacc13189f90ee9 0x7e441082d981d2 0x50c04980ed01de)) (q (w 0xf8e4fc877a85e7 0x111e13182b31536 0xbcc2238a9b104d 0x3bc07481f90182) (w 0x3060a1809301da 0xf8a179cc650f7d 0xbcc41382b304c6 0xbce07484990942)))) (q (q (q (w 0x1dbc159826313f1 0x11c17980c11036 0x3b407780e903f2 0x7e43db81430126) (w 0x3066e687908127 0x50e2638ceb0575 0x18ea15dc00d064d 0x16e42e88ce919ae)) (q (w 0x147440d42f38926 0x14743b743e39042 0x3b418682d90426 0x37c04680af01d2) (w 0x156c16784930566 0x7e404980c104c6 0x13c408e82f281bf 0xadc6f885d109da))) (q (q (w 0x36a15bc51b066a 0xada16cc1150236 0x7e404982d901be 0x124c0528ce881bf) (w 0x7e419a813301b6 0x170c6ab8238856f 0xc9c66942f3843a 0xadc16c80af011a)) (q (w 0x37c1f180ef0926 0x24e04981f90182 0x37e1d38131008d 0x11f2049c1f90126) (w 0x4043ee41b38366 0x180c0f9835e83f3 0x28cc0bf827f0282 0x1c40b0417f8bd6)))))) (q (q (q (q (q (w 0x6ac0d483e705fa 0x2ecc36e87c30e32 0x33246568c390732 0x1a6a038c56503f6) (w 0x19bc19a830316aa 0x1f9c21e84850fba 0xef463e427f8126 0x36ac3ed42b78cc2)) (q (w 0x16ec52a84f50c76 0x296a1afc08d0b7e 0x1eb40ac83bd81fe 0xd7c2a58559195a) (w 0x2f1418182b70fea 0x10f413f83350f46 0x1f9c3d087ef090a 0x20ea13fc0930ba2))) (q (q (w 0x24c3c7435f8b42 0x1c646c0816087c7 0x2ecc3e186dd0352 0x332465685950732) (w 0x25f43ac44478aca 0x24c40c80fd0566 0x36cc22381fd0eda 0x24c43a88310c2a)) (q (w 0x151e20489e68a7f 0x1db45ba88cb19fe 0xa1c15382fd01d6 0x2f022b9c6070f7a) (w 0x181c3de875d16ea 0x158c52185758bc6 0x152c2ac855b0b22 0x17442f185730c76)))) (q (q (q (w 0x181c0fd80930f7a 0x179c29f82ed0cf2 0x2304049887901a6 0x14fe13f83e30926) (w 0x15ce410866f09f5 0x5fa2f5cc2d0f09 0xf64269849908ea 0x1e740bfc5650b1e)) (q (w 0x1744319854b0bd6 0x1e8c2dd843d1182 0x1e1223ac573090a 0x208223ac4750cde) (w 0x14bc56844fb89f6 0xcd41818c2d0c82 0x17443198559087a 0x15ce24287a30b76))) (q (q (w 0x15cc0bf83cb104d 0x1744319854b09f6 0x1e8c2dd843d1182 0xd14362417f890a) (w 0x126456884350726 0xfdc07f84d514b6 0x208422381fd0eca 0x19bc6d98811103a)) (q (w 0x24c30a847502fe 0x10f419a83031182 0x5fe24287a307f6 0x4321e5cb551905) (w 0x15641e581fb128a 0x174422c8633050e 0x10f419a83031182 0x5fc24287a30b76))))) (q (q (q (q (w 0x1c2086c27f0a7e 0x1e1c3cb879d0f26 0x5fc46080930c2a 0xf2e509874c80e3) (w 0x111a23aca130e7d 0xf2c0fd847515c2 0x43433080710956 0x14fc242843d02fe)) (q (w 0x24c30a88c104fe 0x1f04509832680e3 0x21cc24287a3087a 0x1c6038810d8126) (w 0x16d437582ff16d5 0x14b20bfc4590b86 0x2a43ab427f8126 0x11660fb8cac85ff))) (q (q (w 0x13ee04780950d11 0x2c32296c3470875 0x2b84420453f820a 0x17ae3db88088ae7) (w 0x32b2247c093091d 0x1afc0fb86dd0aa2 0x296a0a2c14519f2 0x16fc18b8c7b01f6)) (q (w 0xcd429a87a30606 0xf8c24285d1087a 0x16fc06d43e380e2 0x1a7609886418f46) (w 0x231c02880730ed9 0x32b42c783d91192 0x28a41a18d9b0a96 0x123c2b283350a6a)))) (q (q (q (w 0x33fa039c09310f2 0x2dd42ac85750376 0x181c2f1875d1b36 0x123e04984930f7a) (w 0xf643b680511c11 0x1594656858f03fe 0x20e46cd854b10f2 0x124c247887f0a6a)) (q (w 0x37dc03980930f7a 0x93c41040738126 0x30b413f448f8f9a 0x9fc626882684ff) (w 0x5fc26b427f8ba2 0x10f419a82d90f46 0x19bc1318a9b0932 0x4cc39c417f890a))) (q (q (w 0x9fc247817f0c82 0x1c41f18073090a 0x9fe10f8e0282ff 0xc0c34d8643184d) (w 0x198421e8335178a 0x1c41f18073090a 0xb6421e847485b3 0x1c41f18073090a)) (q (w 0x121421e83ca85b3 0x1cf417783e88607 0xf2e13f868719ee 0x7dc14786911959) (w 0x166445f83cb07d3 0x9fc0a285030b42 0x9e4351427f8aca 0x23c04582371b72))))))))) (q (q (q (q (q (q (q (q (w 0x2dca13cc0030442 0xf2e0bb81eb12e6 0xf6421e83350d99 0x9e41e5827f15d6) (w 0xb6c1a183450866 0x33246e881551452 0xb642b983030aca 0x5fc03880730c2a)) (q (w 0x1a74584427987c6 0x1cc24280930c2a 0x1d8c1fb88c88127 0xd0c01e80eb014e) (w 0x23451480b1015e 0x24c2f58565178a 0x1c4039848504f2 0x1d32049c3e302fe))) (q (q (w 0x24c28e86410266 0x1c41f18073090a 0xb344c64071821a 0x97c2f28a0080e7) (w 0x13ac1264093829e 0x5fe0238070821b 0xc9c13cc0a719a5 0x37c08a80d30c56)) (q (w 0x149c2e8833509da 0xe9c0bf813b09c6 0xc9c3d140d380e2 0x5fc09d80d3090a) (w 0x1c603883a7022a 0x104a069c6870da5 0x14cc41c40df92b2 0x7ec28f859082ff)))) (q (q (q (w 0xb362598e1084ff 0x31e216cc1671b5d 0x16dc53642db8b92 0x12d450543038b62) (w 0x169c2d986c28797 0x10ce23c8c1887c7 0x11d640a8071102d 0x21842a58a770b1d)) (q (w 0x216c2d682b70c66 0x214422e83d9008e 0x1ed407d80bd09b2 0xade304847911fa) (w 0x214222ec51d10b5 0xadc22e8855008e 0x6ec304847911fa 0xa5e2d182968377))) (q (q (w 0x1ffa15bc0ff0f91 0x13ae3fe848f80ba 0x188a0b4c5a702d1 0x17439b4575895a) (w 0x12bc0dd45b780e2 0x182423c8bf28377 0x12345ed44798cde 0x37522f5c66f0b9e)) (q (w 0x2c6412e82ad026e 0x216c29084468c13 0xc4c13281e310ba 0x215c41486150622) (w 0xafc15982a10fc6 0x218442a8a770c8e 0x18240238bc30f16 0x181c2fc866f0976))))) (q (q (q (q (w 0x28d43e842a18bd6 0xa82189c7b500e2 0x29aa150c3130202 0x85c4df825b0b62) (w 0x19bc09b82cf061e 0x1f2c58c8225055a 0x2c9c30a8cb304ba 0xa8442843138c2a)) (q (w 0x12cc242852e888f 0x16ec0d9452f8cde 0x15643198bc70b72 0x12142978e25167a) (w 0x19bc18985cf088e 0x93a0d9c2a108f2 0x6cc150824f8f72 0xa862a486468367))) (q (q (w 0x93e0d9805d049d 0x23404c8b170ffd 0x1e34057831380ba 0x2c2223c1b300ba) (w 0xacc48d876b008a 0x173c2ad82cf091a 0x111c07487e50f72 0x1743c683130a8a)) (q (w 0x6ce33781b3049e 0x93e59e805d18dd 0xc4e251856b0c95 0x2ba223c47f0a8d) (w 0x3362009c0b30026 0x1b2a23cc2930516 0x19e2297cbcf1622 0x151631c863b0c0e)))) (q (q (q (w 0x37ea2a3c1090105 0x118c1be45eb852a 0x12846728ceb0c13 0x1bb416585fb1656) (w 0xb2e07786d10d8e 0x4a2319c005102d 0x97c11285d30f3e 0x1d1c2ab40938126)) (q (w 0x149427941298da2 0x190636c80d48c77 0x163a321c29105ed 0x3ac472469182ce) (w 0x251c25387b28d37 0x167418084f08d3b 0xa4411d8237023a 0x17403888528603))) (q (q (w 0x45c08d85148d47 0x1ffc03884ea8d8b 0x1bae2ec824c8d9b 0x12a2377c39f1a1d) (w 0x100420945f78bee 0x120c1f583908e33 0x1d2626b84db08ee 0xe443a5c483149d)) (q (w 0x19a43a484b1095a 0x1e9405386ea8e93 0xdec4cd899d050e 0x142db87370faa) (w 0xafc08a800b0232 0x46c08a8a2286f7 0x14e2375c4ef0ac2 0x634375474f9696)))))) (q (q (q (q (q (w 0x802375c11b022a 0x2d8c3d240d381a6 0xa1c235891913f6 0x45408c861f0c3a) (w 0x1d4a3cfc7c70f5e 0x1ec600588470b6e 0x1ede2818b650a01 0x25a41be846316b1)) (q (w 0xeb466983fb1152 0x13d42a585610726 0x175419a87b90eaa 0x2540478737074e) (w 0x454005818d0132 0x1f543e387af0236 0x19ec32a47bf811a 0x1f642da82ab06f6))) (q (q (w 0x17e42fd857f19a6 0x158430f837f075a 0xcd43dc84f50a96 0x12ec0c9811b031a) (w 0x146c00588470faa 0x93414386eb0a4e 0xdee08a81190bae 0x1ed423486b713c5)) (q (w 0x175c126828706f6 0x2343bf87bf0f4a 0x1f5408d81150232 0x29d430e46b78f62) (w 0x104c20b859b0656 0x1efe08d811508d2 0x1efc39b80a706f5 0x2c3d887d50bae)))) (q (q (q (w 0x178c65b437b8d6e 0x1f642fc859b05aa 0x2a644c5861d0f52 0x167430c82368f53) (w 0xf6c0f4879e8c33 0x1a0c0b3858f0b22 0x1ee43d484630c32 0xdfc1c9857f13f6)) (q (w 0x146c27a854b0ac2 0x254c19a87550e6a 0x6341d385d501b6 0x1ebc0c9811b022a) (w 0x1e2435b87b10faa 0x223a3cfc00b06f6 0x1bdc39a84c51b4a 0xcb428d853507b6))) (q (q (w 0xcac00f84f11552 0x26e4209841707fe 0x257414687c7022a 0x11a44ed854d0a96) (w 0xdec3c4879f0f6a 0x1ec43ea800b0d6e 0x1724375437b8efe 0x1743a946b78a62)) (q (w 0x45400589530f6a 0x1ade35b85310236 0x16ec1d5437b86f6 0x1bde24384d68757) (w 0x135a375c51b0dd5 0x175c375479f88ee 0x296c19783aa8f53 0x121c21e84290856))))) (q (q (q (q (w 0x1ce45d8800f020a 0x29c12682870556 0x1ea400287370bb2 0x1ee42db81150232) (w 0x2c3bf86b7108e 0x10aa197c37b0f7a 0x121c19785b5087a 0x1439b85d9014e)) (q (w 0x1ef43dc85b70f52 0x2c35b884706f6 0xe441f78d44865f 0x16406880e1088e) (w 0x3c243810501aa 0x63415e82911762 0xdec3de87390332 0x1f5419787890efe))) (q (q (w 0x2c35b88470b6e 0x11242a6869281c3 0x230c310861f0872 0x1f1c3d7859d0b46) (w 0x1f5439c82910c7e 0x211c19787890b6e 0x6361bd800b0d6e 0x23404c80e10e6d)) (q (w 0x1dfc148818d046e 0x1e242db87d50e72 0x2c35b8847065e 0x63610d846e81c3) (w 0x279215ec71f0132 0x1ef407f845f0cea 0x1f644a38bb1001e 0x1ce4148837b01c2)))) (q (q (q (w 0x1e242db87d50efe 0x2c35b8847065e 0x12642c18a528723 0xe443da82b7000a) (w 0x17ec4a3861f08be 0x3c07087d90cea 0x1ce43bf82911762 0xcbc3c4837b0f7a)) (q (w 0x1adc42385b70faa 0xe7436240e18016 0x147437587c10b4e 0x64c08d81170a36) (w 0x64e00586b7108e 0x187c2a585d5060d 0x1f642fd811b022a 0x64c00287370faa))) (q (q (w 0x2c35b88470b6e 0x213c0f48d86822b 0x2cc058823302c2 0xcbc3c4837b0f8e) (w 0x3942a3411b8016 0x10f44f284d50612 0xf4022800f07ee 0x98c3ab87350236)) (q (w 0x45c08c82d5156e 0x41c146829505da 0x1e2408a848701c2 0x1439b87d5065e) (w 0x1adc42385b70326 0x1f041bd87bd0016 0x2bf46a488ec8233 0x2de4682849919b2))))))) (q (q (q (q (q (q (w 0x41c24381190aca 0x1cdc08a8295051a 0x1f642fd8193000a 0xdec3de87c70f5e) (w 0x16dc3ea832f0f12 0x38400586b7108e 0x41c21e8748822b 0x4541bd87bd01c2)) (q (w 0x19a40808c228233 0x142448e048237 0x38408a81190f6a 0x38600586b7108e) (w 0x187a01ac0350161 0x4562a587111b8e 0x38600580e10ea5 0x187208cc51b0d85))) (q (q (w 0x174c53c41938a9a 0x117c31042b7844a 0x24404b8688860f 0xdee2438426865f) (w 0x16021c8c3770c39 0xe7628a851103b6 0xeae4ee87030f6d 0x462215c0670db1)) (q (w 0x14c41f141198bae 0x151e0468a5c8913 0x169e29885c90d85 0x121c3d146939056) (w 0x211c29180050e6e 0xc9c19183290b4e 0xe341c08387167a 0x172c1bd46b781c2)))) (q (q (q (w 0x1ade30a86b686f7 0x93c62a843f1055 0xc8c35b873b0b6e 0xe041c38b3d064e) (w 0x169a35bc0e1071a 0x169a362c441049e 0xc8c1c083290c2a 0x14c40be46eb81c2)) (q (w 0xc8c19486eb0e76 0x1d2607081550456 0x1cdc1938323188d 0xe1c59e8523000a) (w 0x1ea6070838d0702 0x17141148253135d 0x1cfc16a85f90bc6 0x2a644c5861d15a2))) (q (q (w 0x8c400783270652 0xe1c59e85b70e76 0x94e070838d0702 0x10dc21c80430459) (w 0x8e42d182210162 0x152c2a684f5023a 0x1b0c293875504a6 0xca404684250196)) (q (w 0x1439b873b0e62 0x1ea422f83230b6e 0x1d2442385230eae 0xe1c35b8cff167a) (w 0x247c070838d0702 0x2cf40028737064e 0x3841c68381070e 0x32e3a488470a46))))) (q (q (q (q (w 0x149c3658afb0ea9 0x23c6aa86c3136a 0x8e42cc859b012a 0x107c6d4861d191a) (w 0xc64398832908be 0x1d5c00287370646 0x1cec29189fb0196 0xe041c38b3d0b6e)) (q (w 0x1d2442380e1071a 0x1439b832719a6 0x1d244238523167a 0x3841c08387071a) (w 0x8c44f5800e845b 0xd942b087110362 0x254c27a845f06c6 0xca408e85d519a6))) (q (q (w 0x33fc2db83270646 0x2cf400287370d6e 0x3841c68381070e 0x1d5c3a488470a46) (w 0xd944f542538196 0x4f40da81ad06c6 0x152c2ea84f50d86 0x94c427822d001e)) (q (w 0x55411583230652 0x2cf400287370b6e 0x1d5c3a488470a46 0xe041c3838d0196) (w 0x37d427a41b581c2 0x6c44f5422d88fa 0xd9411685610e22 0x23ec00786c306c6)))) (q (q (q (w 0x6d404684230842 0x1439b87570196 0x1d2442385b70a46 0xca40aa86b719fe) (w 0xe3459e83270646 0x8ac0708381070e 0x11042db88468197 0x175429a84270d86)) (q (w 0x2cf419383230652 0x3841c08387071a 0xfe20dac0cb0e6a 0x8b61b3836d00a2) (w 0xe1c19283230a6a 0x32c39a80e10702 0x1b0a0dac1b5090e 0x110442385b70a6a))) (q (q (w 0xc8c19485d5036a 0xe041c3838d167a 0x6d6065873501c2 0x211c69b851d13e5) (w 0xc8c39883290b4e 0x1cdc0658735064a 0xe340da824f167a 0x32e07083870702)) (q (w 0x8b20dac2911761 0x14dc1928323048e 0x1e240708381070e 0xc8c19486c50196) (w 0x3841c08387071a 0x176422f8b32845b 0x1cdc2ec86c2848f 0x32c3c4811901b2)))))) (q (q (q (q (q (w 0x2cf42db83290646 0xe1c1c6822d108e 0x36629a80e10702 0xc9c19180a70859) (w 0x196208cc0050e6e 0x126415f82cb1bca 0x131c5e78d6b0e7e 0x7ec0778ce51622)) (q (w 0x1d5c5a287390cf6 0xc64398843d19fe 0xe041c3838d167a 0x1cd4065878901c2) (w 0x4642f3861501b2 0x1439b80cb0f12 0xe341c08387167a 0xc8c361852701c2))) (q (q (w 0x3841c083290c2a 0xe3419183290d26 0x18540708381070e 0x8b622084268233) (w 0x211c00282470e6d 0xc9c19181190dd6 0xe041c3838d167a 0x466065878901c2)) (q (w 0x20ac22080a716f9 0x46439d85b7049e 0xe3459e83270646 0x1e240708381070e) (w 0x1439b41198196 0x4642e685d9108e 0xe341c08387167a 0x466065878901c2)))) (q (q (q (w 0x169c2ee82b70739 0x148c28f882b0eaa 0x36439a81190a36 0xe3419480cb0f12) (w 0xe041c383250646 0xdea065c0e1064e 0x58c27a40d9887e 0x166c21c41198baa)) (q (w 0x91e2ec8b9082c7 0x1b0a127c6610865 0x8c1b542539292 0x13b40db83a5027a) (w 0x15ac52942b78d86 0x23c3404319911e 0xca633283c2864f 0xd8e641800d0195))) (q (q (w 0x1374256836587e2 0x110c33284d717a6 0x9142748b7c86f7 0xf0e2cc8620871b) (w 0x107e1f783f515a9 0x17ca211c469114d 0x29621c6c5c3071a 0x172c2f885f50b6a)) (q (w 0x18bc1558676884b 0x90c60e83350852 0x109223ec8a50882 0x8fc121847d0882) (w 0x11ac2654243914a 0x1c541c68248884b 0x229440780a70b96 0x90c4e3844110c2))))) (q (q (q (q (w 0x90e43088a5101e 0x2f4712841f1855 0x121c053842901a2 0x34607480eb0ef6) (w 0xe3619a8c490f45 0x17cc2d983350d85 0x18542e5853104ca 0x124c453441f8922)) (q (w 0x79a20fc827083e 0x107c24988a70522 0x107e452845f023a 0x3122018c03111dd) (w 0x2854298847d866a 0x107c274c0310b96 0x2b9220fc8a50456 0x82c36c45b78206))) (q (q (w 0x2294220841e8be3 0x11f623e891e883f 0x2912317c1fb0c85 0x1cfa00cc67d0032) (w 0x2184121841f0266 0x107e29b850a8487 0x124423f85b70019 0x124423f800c8b6f)) (q (w 0x120c23b800c8d27 0x69417e40318062 0x4ec39f46b78356 0x1bae271882e8d8b) (w 0x1cc639f81331c01 0x53c6fc82291885 0x25b40f0473984c6 0x27140a8857b0ef6)))) (q (q (q (w 0x37443f8ad5033a 0x121c248847f0176 0xb3c07c80d5019a 0x4e40ce47498fb2) (w 0x33436780bb037e 0x44014802d0d12 0x3a442688990fb2 0xa5410f8221015e)) (q (w 0x168c21c80370476 0x47403888a70472 0x1cfc438880f0162 0x1d243f0888a8eab) (w 0x1fd413187048e93 0x6fc36589b50e92 0xa541468139033a 0x33422f80bb03ce))) (q (q (w 0x1cfc01480f901aa 0x1d54046808f012a 0x213444c87d90e62 0x21c403888a7023a) (w 0x1ecc30f4705901e 0xddc450473183ce 0x10e41dd8449037e 0x87c46186d90c3e)) (q (w 0x79c11a859d0b46 0x229c08e884d0fb2 0xa1c407887100e2 0x218412186c50e0a) (w 0x25a41dd87308d8b 0x88446180950872 0x8d411d859d0b46 0xeec2248aa08e0b)))))))) (q (q (q (q (q (w 0x1cc607788c30872 0x21fc407843d01a1 0x35ac17d82870522 0x71c59f40d185ee) (w 0x56c068827d0e93 0x228213ec11d1132 0x229c13e875583f6 0x1b14413887100e2)) (q (w 0x1ea643082431bfe 0x229c3d489b11141 0x209c438886100e2 0x1ea62ce82430d8a) (w 0x2cfa398c5a30e61 0x1adc17e82f90386 0x87c0f3839f0e62 0x1fd4098880f0522))) (q (q (w 0x229c08e88990f52 0x209c438886100e2 0x1b22398c2430d8a 0x79417a86cb1a8e) (w 0xbd4700827c85eb 0x17640538c610fea 0xa1c149828b101e 0x1674398861f16e2)) (q (w 0x218403888a71132 0x90c362882710e2 0xbd660e887e84fb 0x22640ad874901a1) (w 0x318470087f5023a 0xa1c149828b014e 0x9f461f880f0bb2 0x209c03888a7023a)))) (q (q (q (w 0x218412188710d8a 0x3bc4cc887e8d93 0x1b2431282fd08be 0x47413e8c3f101e) (w 0x209c4308071114e 0x1b2612188710d8a 0xbd2097c12f0e7d 0xa2c16542f581de)) (q (w 0x307435b82fd10fe 0x71c426889905ea 0x1fd40688e0102b6 0x1c4453812f023a) (w 0x203c36480a710e2 0x229c08e827d187e 0x1b14413886100e2 0x1fd2068c24310e2))) (q (q (w 0x1b1441380d10eaa 0x9f461f880f0262 0x218403888a7023a 0x90c43886c5104e) (w 0x4be1a2843481a3 0x90e067828301a9 0xf0a068c0d10f39 0xcac180427d88be)) (q (w 0xa0e00289230a36 0xb2e2e484e30c75 0x14c448f85bf09e5 0x299217ac441066a) (w 0x121c6a243c38682 0x68c0d0823a8c77 0x1b261f687628d8b 0x11541e483a31561))))) (q (q (q (q (w 0x1cc619d8c168793 0xfbe1fa83ef1561 0x133a1faca3b0ca9 0x180451947558ad6) (w 0x1c0438186dd169a 0x333c58a83aa8dbb 0x123e247880c8757 0x36b42df84930459)) (q (w 0x243c4068531066a 0x1ea62ef848f0ffa 0x1ea23d7c66d0a19 0x179c24788d31222) (w 0x17242988ddc891f 0x32ac26c47a98ce2 0x1954684830e8f63 0x202c33383ca861f))) (q (q (w 0x2f5446943cb8f4a 0x1d8c24c880907ca 0xf2c40089df1416 0x123c3d28a471276) (w 0x202c132880b0cce 0x143c132880a8797 0x202c2e4880b0bbe 0x1f0605e80e68f7f)) (q (w 0x203c25088b511a5 0xf2e3df87ff0796 0x202c1e587a91001 0x1efe2e48a3c8797) (w 0x17c637085f10e41 0x36a370c0bb0199 0xf6426547218266 0x1f2e40087c788be)))) (q (q (q (w 0x98c186842b01cd 0x1fdc3d2821305aa 0x1e0c076876301de 0x125c22b87cb01d2) (w 0x200436683c90746 0xfac68d43c99c16 0x1b0a1e4c3c90746 0x146c19a85d509c6)) (q (w 0x1b341d183c91be2 0x115e4bb865c8793 0x132c3c180ed0d91 0x121c23f88011562) (w 0x1ff41d1845f07b2 0xf261e487ff000a 0x200224bc3eb1561 0x20041d1849708f6))) (q (q (w 0x125e07b80e68747 0x1fdc1d180ef0f8d 0xe8e3c183c90796 0x247c19a85bf0b4d) (w 0xe8c3d143c98882 0x1f2e3fe84090d93 0xe8c25089e7101d 0x1e0c07784c90ffe)) (w 0x20043fe840907b2 0x7cb8f96 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(4,69827377356839),(6,119860593524869),(7,9664757776),(9,2147688453),(12,1153027619828342946),(16,88253540411943916274876420),(18,7674732831760427630725),(19,9482387620504831451221),(21,6308978775),(24,8302007727800624390277),(26,21442154627079),(35,139103724535895),(36,1153027618821652640),(46,16979255381),(54,16040198287),(56,139102516093015),(57,1126006022332702874),(58,274855635860936928313903366196),(67,77077581330115491655917730),(68,8486511172590022500448),(73,1139537711465832610),(78,1035947774888738918),(79,28412966872728175315566596),(96,126451958226968),(101,1081457),(104,139649050722388),(105,262462633281657466569179332624),(107,9335092931772841107481),(108,1121520016569286852),(109,124259109511332),(111,414377898989232148),(112,1335409),(121,1842025026367455248),(133,140204713033921),(134,73753219640495810817704084),(135,436884902009765913),(136,4612122914324513988628),(137,936845490791784488),(138,76171071383292465218822266),(140,71334962244958914821398578),(141,1148541614803255489),(146,1315075283132653572),(147,1315079681447600132),(148,37480722275684918933962796),(151,463922444504809551),(158,810742502202318980),(161,2515281263461055152098503842873376),(162,95043736332073346862786059068083874054226071926398982),(163,1324114368627277863),(164,30830043577577798159613956),(169,126455515512999),(172,756683909819277361),(177,8255103046),(178,58337681387911867599700123),(179,279808000370424893023302664236),(180,134702926594214),(181,122106193763037305243082784),(184,1139511872942579848),(188,123706870472837),(190,76473118397796776538341508),(191,9335174018562205753506),(193,54406274005577586855911476),(194,122106193731489567527477280),(195,1153061709319626945),(196,1806001728584532012),(198,105181232211864157782966348),(200,103915861745684),(201,563017031214661709),(203,67793163366038864226610669230240669762),(205,2150190453584401461496005454520324),(206,102266259734690),(211,10805444672),(217,16980385985),(218,4612194960922965647377),(221,9445872500154771120212),(228,10805051408),(232,860289795288826018),(233,1013395138041413765),(235,27112816739),(243,563000534983155748),(248,619027450555899340452879679642),(250,292766964148019217),(252,1013402285940146216),(258,12617949353),(266,14228807835),(268,105564995911824),(269,8523571287),(273,105561505751093),(275,9076843046387410321519),(278,9187577547977010069700),(279,279805883348121365390372806664),(280,508960090381033489),(289,623988277804270929959900577932),(290,846777897163456660),(291,8117553797861740028052),(295,9408979012007554146520),(297,9298258019017209553092),(298,140204444541135),(310,8560329672983143260247),(315,1153061707239252143),(316,120960574963893),(317,70124929399977854955749424),(318,121504424288316),(319,4169459615997910065193),(321,37783396366882900608983060),(322,619043772641100321959802536123),(331,25692108907273717746401286),(334,869294245227544712),(336,4685968447862754230310),(337,103915996954786),(338,1139514621721690274),(339,139100905914530),(340,9408708777335999340706),(343,9408852893623251181730),(347,5111771404985428570199157386838181),(349,981900731069595810),(350,8214690355266556165292223898001429),(355,174830805057599),(356,1098984424568430756),(357,136904701411492),(358,8302025743848468381841),(359,106115691282594),(360,238713322386694149),(364,10323037394719604420295150453715546521963369480196),(365,16711876777),(367,12819202210),(369,1148517422460141730),(371,1035920281392979992),(377,990909028022788132),(378,1121530461929373844),(383,117110136283160),(384,8560172024452035813396),(385,135802438254779),(387,121504424476732),(389,129757941899301),(391,42540468498610616175906491167111872696),(393,572019281593229374),(395,1139544861714432205),(396,4686036006805034360880),(397,17181909161),(401,13221773444),(402,13355991172),(403,118779396986059571631013892),(404,1148554809278431448),(406,178125984538628),(407,14942245541958624911366),(420,1468229559387799623),(421,1468220762757849094),(422,5132068666242109992932780125855880),(424,15436726471),(426,9335043388883439091857),(430,129755728085129),(431,468430990323638319),(433,14631420108),(434,123709689569486),(439,6308945939),(443,309519165997544756919495245870),(444,2804215871770080878596),(445,1148554809278431392),(446,15053020595190753755202),(448,13758644356),(450,3837138962656239230993),(451,13892862084),(453,38387564232378275183771710),(454,70125999563390689522024580),(455,116011228922022),(456,2535603291981593446170170386497582),(462,76775866388575340004491462),(464,9445872495206566863053),(465,121510062096436),(467,15503892644),(469,1260141845572805990214877411374053060770283552),(474,572019281995980887),(478,1013430876934627473),(479,38387453479846891496267846),(481,7859051647112750104709),(482,9335174032859749425336),(483,1044961571884269704),(484,1135044009590882452),(485,106114952658996),(494,11342520432),(495,508942496182009897),(497,1135042911354323140),(500,314473344153957999514575323181),(503,8302016732799110881332),(506,42540468498610614810775367169288175760),(515,14351972260597132320786),(517,14631469267),(527,1121531561441165481),(529,9372080965826292457557),(530,563003285104599072),(532,990910679573102740),(533,869298642804154511),(535,1315075283132653589),(536,9261364524272049627284),(537,9445872500154973249752),(547,17114554581),(550,441403896880578610),(551,53332421533776),(552,67102393535080832861208718),(555,631424986976103888759909777562),(556,38387859393796452441923629),(557,140204511576175),(558,954829648503300180),(568,26643054691),(569,1148555360644874433),(570,1139516266961862720),(572,21104029996757999467943174895263260718),(574,70125667490454022611173508),(580,1135044011872583876),(583,136901278269492),(587,999903581216841870),(597,66527634661417),(615,2535563671855448907461402672087084),(624,26106183779),(626,9445872513349314060476),(627,1148544912465641617),(628,75263749811297727909527717),(629,139102449467444),(632,129757942939812),(635,1071984270166614182),(637,14942159966418879291398),(638,77380661164108104280064160),(645,1121531562716471480),(646,140754200232120),(647,1121531563521802424),(651,139653480439977),(652,30831187460381592374026244),(662,56631157776391),(663,119688268305298858082418720),(668,14905541226988472623148),(671,1013431976714764433),(673,563017029469773901),(674,626472622282292606750177099964),(675,972894630654484501),(676,554003234286264358),(681,1639378441600868396),(682,1639371844329504812),(683,1639378441399271468),(687,292756517445337105),(688,138554371571884),(697,69825968529475),(698,9445881521098324664513),(703,131407076245678),(704,139654017433774),(706,2515281263158676100723159224303636),(713,1153058410180837569),(723,1135044010463297732),(731,547233879785268486219259510917),(757,562979093835259945),(760,9445602261633315635345),(762,1153058409375531192),(763,262472306053458114634320543810),(770,9298203972522273767557),(772,1010196854899879905402200621122),(777,1144052860663316666),(779,136903963353298),(780,563017579627978772),(785,1153061709118423233),(787,29139474219027),(788,9187550532977523703905),(790,1000293939306801604551871209504),(791,4612194960923569856553),(793,864757655888633920),(794,140204713124013),(795,572010484829118496),(796,1153060608667254972),(797,1013431976244936864),(798,382838957635182617),(800,66498041305732462838710412),(801,562985691710398512),(809,37480611406061045989883948),(812,1153061708313116862),(813,136901345706132),(830,1153027619828400290),(831,9445872513349314060436),(832,1769950938648330244),(833,563017031214342189),(834,13355376722),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,136901613502528),(839,981900731069595780),(840,18777536198221792417160497933645725740),(841,121510330744965),(842,122106193817084351813787701),(843,3186959),(845,292766963879583761),(846,1010197460063820031813394907196),(847,12953493673),(848,3350805),(849,1139533859148005463),(851,3318043),(852,3350811),(854,3318049),(855,990909030104211589),(857,3219749),(858,3252517),(859,59927746158624),(861,3350821),(862,3186983),(864,3252519),(865,9298258019017209512132),(866,29140346839060),(867,1769972931565568044),(868,8301994215352676286516),(869,1783483730447679532),(870,139100301500468),(871,1819512527466643500),(872,1842030525603495980),(875,869298644079460514),(876,106115557081250),(877,138549807710341),(878,6632662411320140293001569326694466),(879,14794766178158820032578),(880,846779545021481100),(881,140200551743650),(884,3350845),(885,127558852591782),(887,269902968640626434002379194434),(888,3350847),(889,981899629007347752),(891,9445746397715736731808),(892,77380661402821424854696098),(893,3318085),(894,633883637795502616463772221585),(895,3187015),(897,3252551),(898,309516142871230884815804071961),(899,3318087),(900,342312608973602825),(901,14942340130748496445506),(902,27381252195),(903,13355376725),(904,16913375373),(905,906210496653181138927253831743),(906,1112492474403037332),(907,262472305868950137102397882384),(908,50583239294995),(909,864783495552901184),(910,3318097),(911,3318109),(912,124259109511301),(913,76170886807767536089759877),(914,3318111),(916,15089733919008555704326),(918,106113677393944),(919,5704802357),(920,1013428677710028948),(922,11275370536),(923,14228160596),(924,8560329687830778683528),(925,16912515196),(927,17046732926),(929,3285357),(932,4649056922773817229351),(933,9445746394417000456352),(934,1081456),(935,2576128492272046993798201755557932),(937,1081430),(938,172884213875458018691234231915361341915180),(939,1081368),(940,15033466976),(942,1139548159443583138),(943,37783101318059662709923844),(947,136901815607429),(953,12148088853),(958,1148554809747972277),(964,12080676916),(970,563003284902903825),(975,77379554490088964776173728),(977,123709823819986),(979,1148557009912398008),(980,16711950529),(981,73753182904654541010378920),(982,981897982156013608),(983,1139547609419489464),(984,633893310382759229058416877628),(985,15053034108739421585474),(987,98531513050719486512644174),(989,9445881510650816430255),(991,140754200355000),(992,999919526551486606),(993,37480722203628425615786028),(994,6494042131851214160008),(995,121510061416480),(996,9445746397716004733073),(997,8080615255568588218420),(999,5172638446277990141194655717916862),(1001,932333093527847048),(1003,140754468642997),(1008,3837386660635610390535),(1021,2150098844208105591415719610859524),(1027,9445872482560639369376),(1033,2150098844208105591415721020260358),(1039,32038674249289998237212676),(1045,1117012568181407864),(1047,1044962122311188646),(1049,1044962122311188649),(1053,468430992672546863),(1054,1035926878865449012),(1055,508942496181723153),(1057,73751264213560905203613829),(1059,16644079736),(1061,73753182904654541010337960),(1063,4169432557562009690129),(1068,4169432579004164341805),(1076,22541666254855),(1083,3837242549296160636935),(1089,127006747828393),(1095,508963938873499696),(1097,17114833121),(1099,468412297619251205),(1109,1139548160517644476),(1110,46732801212441),(1111,4169459613798484156433),(1112,846777897163497605),(1113,69827377741886),(1114,6308946005),(1115,9408979023553500029150),(1116,69825297276990),(1117,77077323026176458423279776),(1118,136905708282040),(1119,572024230469492798),(1120,92367097765991),(1121,6308945971),(1122,16711950520),(1124,959381083128144008),(1125,16980222097),(1126,1099008065612054692),(1127,1157562001754161216),(1128,1134995625105686592),(1129,977380083239649332),(1130,1148553160883421371),(1131,4169459613796068098093),(1132,4058752127208572772435),(1133,1121531561642492073),(1134,1157565308677881920),(1135,382835107800752147),(1136,9408979025203170083004),(1137,1148557007965921461),(1140,1148541614803321025),(1141,1148557009912398040),(1142,4464621033075656753200),(1145,75264635295547308257509400),(1146,15089819494548301324294),(1147,92367097782377),(1148,4686035998007800537120),(1149,436871705521192977),(1151,9003024536647971258573),(1152,9445881522748867313852),(1153,9408979022453115945148),(1154,9150125543098461863989),(1155,869296994543542434),(1156,118761551667348),(1157,42041906573270440252408935167459459104),(1158,136905774579798),(1159,136905640345652),(1161,572024227247915055),(1162,8560307184677793996933),(1164,262470492037476332793191841836),(1166,1139529467276443796),(1167,118761551708308),(1168,1022420481855627428),(1169,47834460618772),(1171,1071984270166769833),(1173,633902376256405123706014400657),(1174,9003002016999425859732),(1177,1044936279962443912),(1178,69825498669118),(1179,90713736257556),(1180,382843355748802580),(1182,1153060609606820021),(1183,508942496181854240),(1185,6493974569610265034885),(1187,69827377725500),(1189,136901613223960),(1191,7121289990348647751840),(1192,9482747966750613733440),(1193,127558517170340),(1194,563003285440167968),(1195,1044959372659425413),(1197,136903493566612),(1198,563000534983155732),(1199,495453140528291910),(1200,2271904730338006202848682145497134),(1203,2150190453584585897409895756611588),(1204,123616465476733269268643844),(1205,7121298999747529801873),(1206,869296994543485073),(1207,76171071437359852419358856),(1208,8043699247229109936261),(1210,572010484829143110),(1214,8117526762517664243845),(1215,5839167558),(1217,4612194982365254754352),(1218,71333560125763488272449669),(1220,9224471042172615540923),(1221,69827377856604),(1223,77380661434359820144066734),(1224,238718270792957957),(1225,140204511707358),(1226,382851601616109593),(1227,1153058410180968617),(1229,436884902144081945),(1230,4612122903329531928601),(1232,562985691106377760),(1233,4612194960922965778464),(1234,37783101264002721608179737),(1235,1148555905367113890),(1236,9445602261634590720145),(1237,136903760986196),(1238,1121515615501844520),(1239,58337681405932864185581713),(1240,563017031214440493),(1241,508960090515308561),(1242,1787965337157812228),(1243,563017029805252677),(1245,1121526065158439108),(1248,572010484829167686),(1249,572010485164728400),(1250,53329065615377),(1252,277331515939624790701357154348),(1254,9445881507353825239200),(1256,990895284665188492),(1257,414377898519330841),(1258,67623992074260),(1259,4612100396326712680473),(1260,475423382946137693177195593753),(1261,563009333223923732),(1262,14610298737421724516418),(1263,1153027619828285585),(1264,68725651431484),(1265,563000536661000252),(1266,9445746396616023343249),(1267,140202498285778),(1268,382843355278901268),(1269,936845489248239752),(1270,1008872844031688745),(1271,9002839869819446468756),(1272,382835108740366361),(1274,66498742345056558267899988),(1275,108307600261140),(1277,68726724976693),(1278,414379000178581529),(1279,4612122915425703338009),(1281,515039277629059442638784151688),(1282,3910998008641085620268),(1283,9408965512754617868478),(1284,1148553160883396798),(1285,9445881505703014105250),(1286,508942496047636512),(1287,8560262142083107954821),(1288,77078356151939224693285026),(1289,120960776315013),(1291,1144006670839177256),(1292,828761849185075333),(1293,68726725271643),(1294,139654017376430),(1296,391859901389250585),(1298,1067415241476603952),(1299,1121531562716496053),(1300,495453140528324678),(1302,9445881522748464136354),(1303,1148531716178313370),(1305,572024230469492830),(1307,136904701427878),(1308,8117414164280642797713),(1311,15503892517),(1312,9445881521099733999806),(1313,9408965508355497230498),(1316,1153061709118619870),(1317,16711876792),(1318,70124929224335269256724533),(1320,9445872500154570481824),(1321,69827377872990),(1323,9445746394416664912032),(1325,1013430876934627488),(1327,136904701575352),(1328,77380329122716427379663008),(1329,1099005315826131108),(1330,7231862348606625349765),(1332,77380661330747888367894688),(1334,1126004373065261234),(1335,1148524020201046182),(1336,846777897163235461),(1339,1035944471051493460),(1340,9408979022453182972082),(1342,1153061708783009985),(1344,1108016912322150575),(1345,9445881522744840306863),(1346,4685981960860727042096),(1348,79169199677481),(1349,8117414159882596286597),(1351,79168125870104),(1353,1134986279256465449),(1354,954842291477291049),(1355,1008898683628757088),(1356,563009333223759925),(1357,572019281996005463),(1358,311992929976338370547801489474),(1359,69827377872958),(1361,1130537662727880868),(1363,103908211294240),(1364,3911115110478942609412),(1365,9445881522749001416894),(1366,1076490610653593648),(1367,752191854459879465),(1368,981897982156111924),(1369,123314603042287727034376258),(1370,8275537589216073184804686313168962),(1371,1040435979876712614),(1372,62129588469808),(1373,14161600599),(1374,571992889958408224),(1375,959376134184910997),(1377,53332421550148),(1378,572010485097603104),(1379,633902377326325248143867379760),(1381,37480611392548597437677612),(1382,140202833617065),(1385,20771378196846996932004104412875571244),(1387,936845490254913669),(1388,67623992074276),(1389,121501739794452),(1392,572019282063188035),(1393,210472778815035258179799793668),(1395,1135026966690889852),(1396,508960090381459488),(1397,62129588469840),(1398,16912310332),(1399,14905446628856040955950),(1400,623996741465658408674394505376),(1401,2150158270771006118243477641109550),(1402,8389484636),(1403,68725651243067),(1404,1117007068609519736),(1405,4169432591651031081001),(1406,69827176046639),(1407,98963563388949),(1408,9408979022453853921468),(1409,1098981675319459988),(1413,572024230469156911),(1415,1148555359436914863),(1417,382828510462550021),(1422,1008905279020638229),(1423,8523702366),(1424,69825297129531),(1427,134702322122836),(1429,572024229395554336),(1430,572025876515348512),(1431,1613989),(1432,5172638446277990208748650128474302),(1434,69826370846779),(1435,14905446628855839596585),(1436,8275485590897981956027835883208736),(1437,32989308690452),(1438,119860593524822),(1439,4649056922773817245740),(1440,9408947493957323702462),(1442,14295769269),(1444,7674638256168252850309),(1445,122408425186410819356295234),(1447,17593863905287),(1448,121502545199136),(1449,46731995848709),(1451,614081130122143145027645145104),(1453,562985690770808864),(1455,972890232742617221),(1456,139654017458350),(1459,200665972908036),(1462,130300517253180),(1463,8744801644812892143752),(1464,563017030878896181),(1465,4685981960860726730799),(1466,1148555360443424943),(1467,1153045214162182304),(1468,572025879736934494),(1469,15436865735),(1470,9187451443338951557268),(1473,1148555360443572417),(1475,4169450606599229276177),(1476,136905708208312),(1478,1044942874816946247),(1479,135805256892580),(1484,139102516609205),(1485,136905037242564),(1486,6457112614906776092808),(1487,959367887847833733),(1488,120960776315028),(1489,136903963353236),(1490,1148554809747972265),(1492,8744801638765108428936),(1493,12147925016),(1495,136905171460193),(1496,508942496047505425),(1497,572019280922157135),(1498,5192928284428424143503154749046957),(1499,1153058410315284664),(1500,1107989974488645798),(1501,22542136057863),(1502,101167217918085),(1503,1153045214564942032),(1506,123709823819924),(1508,99517077823528),(1509,122610311659660),(1510,563003285842878496),(1512,52232909922324),(1513,9445746396616225054880),(1515,75263934305763913476087968),(1516,68725986992195),(1518,53330676228116),(1519,140754200477921),(1521,77379554490089513927573649),(1522,1148545463832297679),(1523,4169432591649823129647),(1524,69825498636355),(1525,712771),(1526,9445881514501254799550),(1527,73753035303663860895252612),(1528,38387564205351728073662512),(1530,140204712886465),(1531,436884899660726280),(1532,1153061708313141438),(1534,563012080190865453),(1535,1787953244006555652),(1536,5922721114836959459402475278508036),(1537,1044952222545002582),(1538,129757943079076),(1539,1153058408301600937),(1541,1099008066954477781),(1542,508963937866604583),(1543,140754200477912),(1544,140754200355032),(1546,9445746397716005126337),(1549,508960090515251217),(1550,15101239444),(1551,8302034753247350726816),(1552,572025879736934462),(1554,81919455436868),(1556,139653480300713),(1558,140204712829121),(1559,1153061706366836926),(1560,3837206520499544596488),(1561,138554371571901),(1562,9224385468831423414426),(1563,127558516908165),(1564,4169459613797343305769),(1566,123153825849411),(1572,8560239617486827618436),(1573,1040432680335081608),(1575,1010196855158174857030877593632),(1578,9335065929974743187652),(1580,572025878461669447),(1581,101167217803412),(1582,32040297616812779986280454),(1583,98967322140813),(1585,12148088980),(1586,140204712902849),(1587,7674714826158011154568),(1588,102266125434927),(1589,8523224517305122979973),(1590,7969952820925654245509),(1591,981901280825409620),(1592,262474421489161483201370275844),(1593,21104030009139818081447655068085469228),(1594,88859885128367218314510342),(1595,15503769769),(1596,136905573990569),(1597,119860593524760),(1599,56631359103055),(1600,18777536203173855027162887571324141584),(1602,121510330744944),(1603,292763115857379348),(1604,9003029034199143522468),(1605,436895897461628953),(1607,16040902799),(1608,77380513828852892930793632),(1609,1468229559052197894),(1610,1121530463204868265),(1611,69825498636373),(1613,9002961468658854166676),(1614,972891881875234825),(1615,16711950517),(1616,9076667380160198467753),(1617,1139538264241643693),(1618,549493036447842323),(1620,508966138500735024),(1622,4686017992406793510960),(1624,127557644738724),(1626,626473226744648405331644784657),(1629,1004372544080191591),(1630,136904298733752),(1631,140754468937897),(1632,4686036006804967399511),(1633,572025879535558743),(1634,563003285574426644),(1635,4538191810746502094868),(1636,69826371084375),(1637,515041091128496350622567727240),(1639,508960089911697440),(1640,1010193228122421062065237540896),(1641,120960574963860),(1642,69827377856572),(1644,2576128491667288936085707345477676),(1646,31434322051474522389135381),(1647,572025877991931983),(1648,9261364524271848161428),(1650,4685909894469454929945),(1651,37480722203630075017445420),(1652,1022438075987951764),(1653,53332622811168),(1655,9408961008055076266200),(1656,1112523263144820949),(1658,19948751844240868136501252),(1659,163426221028544491710826299398),(1660,32038674249289998237229062),(1661,572010485164728352),(1662,436899197473169440),(1664,262470492037476332790507159556),(1665,127004935733380),(1666,4612235519711716900941),(1667,495453140528029734),(1670,1067474069577007252),(1672,1062977068563013765),(1673,4686022496006420889679),(1675,119687567288493311217205314),(1676,990912325283381388),(1679,1022421581635739802),(1680,3837206520499544596516),(1681,108307734503444),(1682,127004935118933),(1683,15973802153),(1684,563003285440184340),(1685,490945691066671136),(1687,572025878663061566),(1688,633901773896446660992952451232),(1689,563009331411722260),(1690,4612172453920750608409),(1693,46732801155080),(1694,727940178934488086356751859717),(1695,9297717512835426689077),(1697,15839076485),(1701,4169459613798484017169),(1702,136355280920696),(1703,1135043456881819768),(1704,74357424264358696855126184),(1705,4612122914324849532953),(1709,3136216737647807332357),(1710,136905574064297),(1711,68726725025851),(1712,36574175502955781263065105),(1713,990895282853200005),(1714,2576128492272046993798198600974340),(1715,3837161484502867968005),(1716,16711950505),(1717,436884902143983641),(1718,864788446912544809),(1719,563003286044237904),(1720,436900846203306001),(1721,68723436593188),(1722,572024229798355023),(1723,68725584339012),(1724,33853944816841031409844268),(1725,136905708282025),(1726,69826370871355),(1727,68726724984891),(1729,4686036006805369921598),(1730,342311506039324676),(1732,31433842382078812805603349),(1733,1010193228122421062065371955266),(1734,8523413694878959665321),(1735,17614360255194815450199064448174727207),(1736,468400752277233669),(1737,7181320242),(1738,292763115857453076),(1739,123315119627687931564097602),(1740,4021858607171692167176),(1742,136904701550776),(1743,572019281391763503),(1744,3837386691973973352455),(1745,508963937866588197),(1746,14610330271413866733609),(1747,1126006022466920626),(1750,5132066198221377699002591504400552),(1751,149741855825782718108185127149784916967428),(1754,135252682408099),(1756,88253983147315782721110020),(1758,4990047224107304935452195287081096),(1759,140203303690415),(1761,4169450606599229415441),(1765,135252883734691),(1768,495453140528324615),(1772,5192923329947298464132501670740128),(1773,77380440032886441267478624),(1775,1035883995092918293),(1777,1148557009576755393),(1779,77380661434359820748185790),(1781,633883637795520633611060773009),(1782,75564874335436931207626914),(1783,92367097765912),(1784,1035926878462746676),(1790,1035920281392980070),(1797,810740300024455220),(1798,134155922120837),(1799,127558852419759),(1801,76775866388575340004229286),(1804,9445881522749001294017),(1805,139102448910423),(1810,119861063303365),(1812,1044962121438535813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202a1c5c5650715 0x1f4630a848f0d9a 0x1fda00ec01d1551 0x1543e947d981f2) (w 0x2b141d547ed809a 0xccc02d83b08757 0x1c4e38986488763 0x9d430e807514a5)) (q (w 0x1d62fd88b3128e 0x20de26d83a309ad 0x284a41cc0ef00e9 0x2943c4489b890e) (w 0x231e2418ab09153 0x346241cc839098d 0x1b644e848e588fe 0x8b2473c20b12da))) (q (q (w 0x3dc03d422d8b96 0x231e23b88c691df 0x742193c095064d 0x17aa0e8c281035e) (w 0x89a140c9b10b3a 0x89e0af8591027e 0x154e343873d0aa5 0x1cf6082848713c9)) (q (w 0x23c642480711051 0x23f62718c370e75 0x4dc27781b90499 0xe1c1ce41b98bae) (w 0x179461b8911864a 0x3843e6491789c6 0x1f3661b832481c3 0x17942898511022e)))) (q (q (q (w 0xa940f8411789c6 0x181c2bc86e3042a 0x138c651891714f2 0x45e08b85d7044a) (w 0x15843618b2f09dd 0x269c2e2840b0706 0x175c11284e30bca 0xbc1914117822e)) (q (w 0x138c09b81b909e6 0x2442017c5d7044a 0xbc08b84e30bca 0x20ba017c4e3186e) (w 0x138c01781510f9a 0x255c191402f81c2 0x32c3a6411789e6 0x175c08b813b0373))) (q (q (w 0xbc07084e3022f 0x7c60518032805f 0x1602017c527005d 0xb2210ac6130712) (w 0x175c16786d7026e 0xb2605181b8854b 0xc8e3c5805d0f19 0x1f8c1c4c05d0fc9)) (q (w 0x1f9c61c88788a23 0x202c00287fe8c27 0x174436474d8ffa 0x11244b047cd90ba) (w 0x191c0e285870782 0x185457682f70c92 0x251c2fd8b71073e 0x120c3d643c18522))))) (q (q (q (q (w 0x4ec065448388ee 0x98c6504245848a 0x22cc0e58a528c93 0x244605d80e6905f) (w 0x37f248bc8e70109 0x198c0c348c19182 0x246e2948e28830f 0x22a2127c4ad049d)) (q (w 0x173c18b40a7814e 0x19fe335867e862f 0x23fa272c66b09c9 0x18342ba48a9887a) (w 0xbd62e582f48aeb 0x2842152c2d30549 0x14ec09442d38ba2 0x13a622084e88253))) (q (q (w 0x154a1e1c0a50785 0x40c47345538a76 0x23ce479879891cf 0x189a47fc9331b79) (w 0x3dc4fa4627811e 0x5fe070817e924b 0x14ba494c5c91b59 0x148c44f452f95ea)) (q (w 0x1474444492f8fe6 0xfc4387836a9263 0x1740278d4312de 0x1c3e19580050a36) (w 0xe6c058870912fd 0x1c2649183fd0826 0x234491870f0155 0x2ae131869f081a)))) (q (q (q (w 0x22d400183bb1551 0x2032387c97f0e12 0x340a499c79b0132 0x377c6f8493b81c2) (w 0x2bfc28e86db1276 0x2f446c98aa89283 0x22d400182210776 0x104c1cd897f0e12)) (q (w 0x146f883fd082a 0x2ac4a0893b0182 0x1b6c002805d0d3e 0x1c3a001c0ab00ba) (w 0x248c209839b08ca 0x37bc0178e0b0132 0xc47b88c1125e 0xe00283fd00ba))) (q (q (w 0x146c04c8d230601 0xbc70540ab800a 0x230402e892f0156 0x2a62055c0050e36) (w 0xa44195840f149a 0x140558dee881f 0x24c444f40ab8006 0x1a7c3428c768d3f)) (q (w 0x1c2602e83fd000a 0x119440e870f0f09 0x248c20982830736 0x1b6c3ab428387fa) (w 0x1c24141808d0132 0xe02e80030156 0x1c3a141cd250155 0x248c2098bd10736)))))) (q (q (q (q (q (w 0x22d41418df10ee6 0xc05583fd000a 0x23422f8d0c8507 0x248c208856101f6) (w 0x220c277832b0662 0x6e2384c5d70262 0x138c384470f9c1a 0x146c1fe80c10f06)) (q (w 0xc055805d000a 0x9341958c248e13 0xa1c10e888114c6 0x364c28e85d70262) (w 0xa0c446880515da 0x1405580030e12 0x1ca001c3fd00ba 0x2ae30886d9017e))) (q (q (w 0x10442098af50039 0x11ec2578bbe803b 0xa0e3718bb8817f 0x72308c0e10dc5) (w 0x19a460a401d8a86 0x1c2605e83628a87 0x1d441be84a50e25 0x112431047139b2e)) (q (w 0x2d841b344498bfa 0x14ac314834f0af6 0x123415c80d48af7 0x205400188168e37) (w 0xce427947519046 0xca2441c5270ee7 0x215247bc487087e 0x163a491c05d00e2)))) (q (q (q (w 0x12bc04e49318252 0x10fc2468bd309ae 0x215449188870cd6 0x139204ec86500ba) (w 0x27433f84e5818e 0x221c21f866b0742 0x219402e88551246 0x27427284dc813b)) (q (w 0x221c21f848d0cd6 0x219402e88551246 0x248c42a88870cfe 0x316204ec86500ba) (w 0xedc52943a18776 0x1ba41be43b98772 0x1fcc03887e289bb 0x71c0e5850689cb))) (q (q (w 0x1c444988608cff 0x1e7e257879e8dd3 0x24ee2e48d5d0fe5 0x2f7a4a0c3ad1735) (w 0x25262ed89458cca 0x233e41288cf0b25 0x31224a6c51f1509 0xcd424380d91426)) (q (w 0x14c4115893b02aa 0xe0c20540d98886 0xd424acc5bf0b4e 0xdc41b380230596) (w 0x14c4221837f07e2 0x1342af877892c7 0x258c2d384e3078e 0x14c449d84bb119e))))) (q (q (q (q (w 0x169e3cd85c90886 0xd4213fc56504fd 0x414040836707a2 0x6b42af877907ee) (w 0x152c2788c5f027a 0x554271888904fe 0x233c115889f1276 0x14c467788a70976)) (q (w 0x169c3cd85c90886 0x24ec0aa85a717de 0x27dc29885c90456 0x36442f886f07fa) (w 0x123c13088bc81b3 0x217a06cc5df01b2 0x23464f8933183a 0x97c42140d981b2))) (q (q (w 0x2f461a427f844a 0x102423b87a287a3 0x169e076877888ef 0x364421cc9710f9) (w 0x99c20f885f10de 0x146c5d288a70bbe 0x32544838d8c883f 0x99c2d785c10452)) (q (w 0x24ee24c8a48919f 0x258e06c80031145 0xff44b485190165 0x22d424f849b1672) (w 0x225405780970122 0x258c43e83fd1092 0x24bc028873892cb 0x1428d82dd0d3e)))) (q (q (q (w 0x209407687791146 0x258c43e896501de 0x19cc024892e8e73 0x3a407788250e72) (w 0x258c43e87d512ca 0x1e6c024c8a3000a 0x259669f880c8e73 0x11cc4128973805e)) (q (w 0x11ce4b1887d0e72 0x2b9c2ae83311735 0x9543ea89a70c1a 0x258c4b2887c92ef) (w 0x2e6c2ae87d505c6 0x11cc25b8ae70662 0x21f45d7857912ee 0x95639c825512c6))) (q (q (w 0x9544b2c2651049 0x176c239864f0bde 0x2ebc2bc89770b92 0x95639c896310fa) (w 0x147c44f44738a36 0x1fcc23988890c9f 0x193e32787f288e7 0x21f432789731111)) (q (w 0x146c47e497392c6 0x1b0c012873a91fb 0x2d84074837f07aa 0x177c54080af0b02) (w 0x9639c85c904ca 0x6741d281df00fd 0x4e45cd86c318be 0x25b419c8883009a))))))) (q (q (q (q (q (q (w 0x138c01282290e76 0x306c3bc85c9175e 0x229c250851b0faa 0x24cc4b1887d08e6) (w 0x1e6c327888911fa 0x227c39c8973104a 0x1ce42928254804b 0x2f422b4255914e)) (q (w 0x324410b40bd8c1a 0xc5418881af07ea 0x17245db41af85ae 0x209413285df11ba) (w 0x258c42142178e72 0x85e10b88a7062b 0xf5630684b70cad 0x250a1fac1210d15))) (q (q (w 0xf4022877901ee 0x73c0ec813f02be 0xba46a8825b0e76 0x229c2ef87f30f36) (w 0x766247822504c2 0x76439c802f091d 0x227c0fd8739004a 0x9618a82170fe6)) (q (w 0x104c2338c7f1551 0x33f45fb8043082a 0x22243cd893301de 0x258c43e83fd112a) (w 0x1fcc10b80250456 0x9418a8254804b 0x258c69f887c804b 0x9439c841f104a)))) (q (q (q (w 0x764013831a83b3 0x9e0128739112a 0x9c24780a30e75 0x9fc39d41d98e72) (w 0x9c487848f03b2 0xada012c0250e72 0x175427183a7066a 0xcc45d484ec804f)) (q (w 0x85e2d68c9a83b3 0x255212ac2b11769 0xff40778411072a 0x1ff43ff84eb004a) (w 0x1fe45dd8ae28563 0x25c20882b101de 0x1ffc3fe83fd0826 0xdf455984248563))) (q (q (w 0xc56627849f0936 0x1d6250846300e9 0x235218dc4a1105d 0x3e418180e700da) (w 0x203c05d829f05ba 0x3b426484990942 0x1b63ff876307ca 0x149c27185d50f55)) (q (w 0xe560f185910a96 0x138c1d38aaf0a25 0x1d342f084118a4e 0x1a2a20fc3cb0bce) (w 0x2acc5dd80af1b22 0x20e41b785970986 0x15ac03a84a106ee 0x158c20f880f0ada))))) (q (q (q (q (w 0x1f6c705874d072a 0x2014139806d0426 0x1ffc2f382ed0ff2 0x78c1e586cd101a) (w 0x27143b1406d8f06 0x241c4b680758fb6 0x1b63d2878300da 0x10f42438a130719)) (q (w 0x10f440585cb18f2 0x103423482b0871b 0xe5607789548563 0x110c46982b11001) (w 0x107e2f383cb0fee 0x121c26a87cb07dd 0xf2c3fb840d087e 0x22cc40743ef8bce))) (q (q (w 0x109624c848f11ee 0x1fdc63c893f0fb5 0x10fc2e585e70796 0x3ac1f7876288af) (w 0xf2c3fb842508ae 0x3a422b43ef8bce 0x133c0c943ef87de 0x22cc14584790ad6)) (q (w 0x2ff417b8b0b0c8e 0x7ec4a4880f0bf6 0xf2c3fb87f9100a 0xfbc3fe848f0bce) (w 0x35ec3ed41938f06 0xe320c9c5df0326 0x107c247438d8bce 0xfbe6b487db0f06)))) (q (q (q (w 0x107e25283770b21 0x107a212ca811aa1 0xb0441e8b79094e 0x64c24787f90586) (w 0x179c1e587f703f6 0x35a43ed88030a3e 0x12d407d8836883f 0xfbc20f880f0cca)) (q (w 0x158c12c8512883f 0x115e29284e30bbe 0x294c25384cf0721 0x20144d884571992) (w 0xb0416185fb0ff2 0x33bc407838d0ffa 0x179c1e587f70b92 0x149424783ef14be))) (q (q (w 0x2f7a0c9c193083e 0x64c404438d8bbe 0xe4607d8a568327 0x32c20c9c1930ffd) (w 0x254a1f7c22d09d2 0x107e2df8c490046 0x107c22bc0a70859 0x5541f783a306e2)) (q (w 0x1fdc15887fd0b96 0x200424785e70796 0x1ff220fc5310326 0x123c158841f066a) (w 0x20042f383cb0fee 0xb6c3ed441f8326 0x107e525894b083e 0x123c1e581830fed)))))) (q (q (q (q (q (w 0x179c46981931002 0x3bc6674183883e 0xdf447a8d2888e7 0x202424d83fd08e6) (w 0x1fe41a383450306 0x234c3ff8783100a 0x1fdc0c98801083e 0x10e424785e70796)) (q (w 0x1ffc2f388d307fa 0x4ac6354183883e 0x99c0a780870f12 0xac43ed85370f4a) (w 0x25d440781831006 0x1ffc469878307fa 0x64c400848f083e 0x4ae2f383cb0fee))) (q (q (w 0x96c32888f9101d 0x249c2d585c1132e 0xd0c133814f1066 0x177c0c188030256) (w 0xac407787db0a6e 0x107c46987ff0f06 0xf2c3fb81931002 0x3122095c5e7091e)) (q (w 0x1b0c1bf88a90062 0x138c1d383350a4e 0xd720c1c43d0baa 0x4b40b68c4b0362) (w 0x53c63b8529010e 0x1ffc4bf87fc810f 0x1e2463b891b0686 0x1d8c0268c668327)))) (q (q (q (w 0xe94427806d027a 0x47462f8801036e 0xe9c0c184ed0d86 0x138c36687db066a) (w 0x1e0c3a685d51012 0x1b60c9812b1016 0x17547128c891561 0x382c293806c8307)) (q (w 0x1b60c9812b1016 0xac60ce89a71311 0x64c0958e0b1015 0x104455684ec86bb) (w 0x20240fd8527066a 0x1fdc1ae874d0baa 0x64c3ed85e500da 0x60a036c4e30256))) (q (q (w 0x1e9430689a70272 0x64e303867a8307 0x1b42068df10e99 0x13621aec12b1016) (w 0x1ff424380fb0d92 0x20342fd88031976 0x202c36686751012 0xf2e176863f0256)) (q (w 0x200220fc83d1985 0x20343ff841f0796 0xf2e095880b0d9a 0xf2a239c0fb0c75) (w 0x226a1e5c35d00da 0x1ff43c48479887a 0x9c4212448f86ba 0x195c32c86db0b7a))))) (q (q (q (q (w 0x1a84050836f0932 0x1fe440283150cf6 0x23400985e306ba 0x1f4440680ef015e) (w 0x4ac40082ed00da 0xba43ff87891012 0x2863c183cb101e 0xbec0e081c50a0d)) (q (w 0x121c05043cb8cfe 0x2843d1835d0ffa 0x10da050c35d0ffa 0x13a605087ff07f6) (w 0x128440782e91661 0x16d417684e90932 0x28436687ff0b76 0x123c400812b1016))) (q (q (w 0x13141cc861c8143 0x2843ec448f88d6 0x1d8c034818289d3 0x1c842dc87db138a) (w 0x27143ed41838b72 0x19c324807489d7 0x264c2de87890306 0x1b464780a10fee)) (q (w 0x443c440758bc6 0x1264296836f0d16 0x107c18a880f00ea 0x1fe440287ff0e9a) (w 0x202428e87d1101a 0x1b4401812b1016 0x164473808080eb 0x12dc25c87631562)))) (q (q (q (w 0x117c40783d907ca 0x12642638b790992 0x1fdc03688030f4a 0x1f4440684e90142) (w 0xc246a841839012 0x25b410986f90452 0x1344a182110416 0x203c2f187890f4a)) (q (w 0xb540c187ff083e 0x203427480a10fee 0x24b2283c06d0fa2 0x5940a5864902d2) (w 0x117c05384eb04c6 0x178c28387630462 0x1e2420f8337101e 0x60c07387ff0e9a))) (q (q (w 0x1fdc16a87a500ea 0x1f4440684e90142 0x4ac40588090a3a 0x239a03ac06d1006) (w 0x1e9403d807d0746 0x3944d3899282cb 0x4e40b28c8f00ce 0x15402683c3101e)) (q (w 0x1ffc3a68789083e 0x203405087f70f4a 0x4ac405851d0fa2 0x3b43b1806d1006) (w 0x1e0c40484e900ea 0xabc2f881ae80eb 0xfc445d40e58cd2 0x20dc2588ab1118e)))))))) (q (q (q (q (q (q (q (w 0x1ff4080843d0cd2 0x2004334857506ba 0x59605087f700ea 0x10f455888c7183d) (w 0x60c1f5863a8307 0x2de424c84770202 0x200c4048165101e 0x20040d9880d00da)) (q (w 0x1d3405087f700ea 0x4ac405806d1be2 0x9e293802680db 0x34a03ac4b508e5) (w 0x2862c78595034a 0x34e06680bb135d 0x1b2095c6d700d9 0xe6c4db4165855a))) (q (q (w 0x12b42588b3c8307 0x17843068656835f 0x1b6447387c4855b 0x8441678910855f) (w 0x21c28b435d92da 0x1b2043c14f156e 0x9ac28743a3805e 0x29a220fc5df0b9a)) (q (w 0x325c45044738cce 0x12c643c886b10b6 0x13f43be852b08e5 0x11046e584b10cce) (w 0x107c2ef826b0886 0x21bc012885e883f 0x107e20f806c88e7 0x14ac53082d51aa1)))) (q (q (q (w 0x177c2c985f50b5e 0x92258cc0704ca 0x13a604c805d198a 0x12c4220886b10b6) (w 0x6e2258c8790f2e 0x12441f144eb814a 0x14c45c4833507de 0x216c220866d0456)) (q (w 0x107c3d484b104ca 0x141e64b886a89fb 0x199c450887909fa 0x13f620f87a90962) (w 0x177c285850710b5 0x199c450853704de 0x1ea443c84b109fa 0x264088441f883e))) (q (q (w 0x107e07c841e8223 0x1f9c3f289ff0fc5 0x13f617681a68963 0x386a1e8c4af07a1) (w 0xa3457b450780e2 0x10f408386f68a17 0xf74070829c8a1f 0xf764608004853b)) (q (w 0x22742838cc50091 0x1401788c08093 0x89414e8b9f10b6 0x2bfc024429d913a) (w 0xc143e240498f2e 0x13402a80d30db2 0x345c6b840d393be 0xfc34589b506fa))))) (q (q (q (q (w 0x2f3405780b3011e 0x34c3ba80ed0f2a 0x1b4024885b014a 0x210444680e1053a) (w 0x227c008879705aa 0x6e40d3889d0a0e 0x34e43c82ed10d6 0x69e0268055055d)) (q (w 0x27140dc877512fa 0x1fbc27e8c8501c2 0x12442d879704c6 0x21e4069825d10d6) (w 0x1fb43ba4049883e 0x13f402489c50372 0x34c13187ef0f2e 0x1b2024c41f10f2))) (q (q (w 0x11e442d40d384ba 0x329214ec89d0006 0xa740dc44fd8442 0x12620f804910d6) (w 0xa763cd8d3b10bd 0x107e3c580030f19 0x145e438800310c1 0x31ba295c54b0615)) (q (w 0x1cc22bacb3d0006 0xc42a4593887a 0x2d1403645ab90ca 0x16f60d4823a8b5b) (w 0x11ca2f8c29519aa 0x248c43245f5968a 0x192635188628c1b 0x1602327c46b18e5)))) (q (q (q (w 0x2db442546518cce 0x18f232bc06d0522 0x2bbc0c246a18512 0xd044a04185957a) (w 0x149427189150c0a 0x2e6c0db82b08683 0xd0419c888312b2 0x36fc07084e30b92)) (q (w 0xbb425d8c110cee 0x23c67b46c98a4a 0x1b240dc46cd846e 0xd061a081b88d93) (w 0x212a207c40f13c5 0x354c42d46d78ac2 0x3bc4d046db913e 0x1b6e36d87968df3))) (q (q (w 0x1f8a32bc4690cad 0x4e432b878b134a 0x383444186db08e6 0x172436481b90882) (w 0xbc036852509c6 0x383c0ef88ee8caf 0xdb450e857b07f2 0x18a425d88eb06e2)) (q (w 0x14942718657062e 0x157c07b876a86db 0xbb41ab8ccb0132 0x214404c855f0ed6) (w 0xb84143828486af 0x6742c082fd0c16 0x14541b5815107da 0xdb42af876b06ae)))))) (q (q (q (q (q (w 0x21440fd80ef0132 0x4e401185110646 0x177419c888318be 0x11c07086290b92) (w 0x1b427186570a4a 0x172438781b9005e 0x195c017804710d6 0x110416d8928850b)) (q (w 0x138c01785dd050a 0xd02142c6570a4a 0xb8601780470882 0x209417089ff1029) (w 0x1e14017806d008e 0x3672142c285102e 0x27143b442e184ca 0x47403f89f10fc6))) (q (q (w 0xe9438882cb06b6 0x1b5c51b821d0752 0x5440ef8a811096 0x17242ee818b1c1e) (w 0x9943df866d14be 0x18a4170802f00da 0xe1a03fc52509c6 0x19441bf86c30672)) (q (w 0x138c31485c900fe 0x1efc33680e10a4a 0x21a03fc28504ca 0x9940708525119e) (w 0x220c1a182b6810f 0x1e343ab89c10672 0x149401784e30f3a 0x19b404386670b92)))) (q (q (q (w 0x1fc3c582650f7e 0x1fe142808705c2 0x17241658685056d 0x1efc336852509c6) (w 0x6e2043c02f04ca 0x214c1fe80870672 0x9943df867110c6 0xc92043c2651b3a)) (q (w 0x38412c8a370672 0x2dbc36141df94be 0x8c29284e30b92 0xbc5cd81b7027a) (w 0x19ac43142858596 0x77c14242e1808e 0x77e0178c1105c2 0x110c33b82591bb5))) (q (q (w 0x21c0ef85c909f2 0x138c2ee85250a26 0xb8606c887c850b 0x3ac1ad8ccb0ed9) (w 0x1c441d289a101d2 0x28740c5884b0dae 0x1b429284e30b92 0x206443c87e703f6)) (q (w 0x10642e242e185c2 0x63c510821510a6 0xdfc36186d70656 0x14541ce815104a2) (w 0x1e3c33b8ddb05c2 0x177427c82850886 0x77c29284e30b92 0x21e017806d010e))))) (q (q (q (q (w 0x214c19d86050371 0x1494271832b1442 0xb2a0a8c02f00da 0x138c2e48151056e) (w 0x102a0a8c02f0a4a 0x6dc1c182b10882 0x17245cd82cb0d86 0x14946df80e109c6)) (q (w 0x77c3c7815106a6 0x12b41564087810e 0x77c221808682a3 0x110c431408780fe) (w 0x1fc0ef8087031f 0x21c023818e810f 0x1c3c03f802f03be 0x25f4065407f8b92))) (q (q (w 0x5ae5a5816a810f 0x18e2065ca130195 0x9943c2418f891a 0x85614986d083bf) (w 0xc52072c10701c9 0xb5c12a42518d16 0x122c23d800c84ab 0x120424a8c6e850b)) (q (w 0xade0518736855b 0xaa165c04d0e7d 0x1a0c569402b8936 0xa44207895c85c3) (w 0x15dc5f6432588d2 0x24ac15486fc8677 0xd061a784e68553 0xd5e03382eb01cd)))) (q (q (q (w 0xd5c066805705c5 0xfc41f582ba86b7 0xdae006868e8577 0x4362e1841d0219) (w 0xdb6245847b06c5 0x205a1c1c6010bed 0x35ba1cec81500ba 0x15ac1bb43a98936)) (q (w 0x102e220847287f3 0xd8a207c45506c5 0x214220cc481092a 0x27341b6441d9aa6) (w 0xdee221866506f6 0x16442cb839702cd 0x10ce3358432872f 0x11dc3d182bb06e1))) (q (q (w 0x33bc3fa4455866a 0x124c509447b8fce 0x122e0d88d108903 0x135a24ac2ab00d9) (w 0x4042218b7706da 0xfc41c844ad8ce2 0x2ddc25684af0f5a 0xe4633881010886)) (q (w 0x1fc3f48cc10fc9 0x12b63f783910fce 0x1f94220805d0fc5 0x282a256c4ad0fe6) (w 0x12b43fa86670932 0x12c403644e78f42 0x1e04273826b84d6 0x1743f9840d0722))))))) (q (q (q (q (q (q (w 0x103413544e7935a 0x26b402e87f30f02 0x3b43b0426b8722 0x12c403684c71352) (w 0x1e0413587e70f42 0x1743f9846909ce 0x1fd433383910fce 0x1f944d6840d095a)) (q (w 0x176c3338c0e84d7 0x285c5bc44ad84d6 0x1fd43f7807f0fd2 0xe4625683910fce) (w 0x1442256c0a50e69 0x33c460744b1985a 0x19b424987f30b8e 0xe443f9851104d6))) (q (q (w 0x9e613c806c84d7 0x144200ec3fd0039 0x21a1c8c7e500e2 0xe443f844e781f2) (w 0x15448b439184d6 0xfc3b086f30a2b 0x2bc01e808f0d16 0xc5407c84470166)) (q (w 0x1e843f587df097e 0x1f8c22f87810022 0x13428a452588d2 0x1d8407c84470de6) (w 0x1cd43c085251836 0x1b43d087ef0fca 0x1fcc23487e3168a 0x9121c8c45f0722)))) (q (q (q (w 0x1241558bc904ba 0x27fc3c0425d80da 0x12c43f987e504ba 0x20421584e684bb) (w 0x1e8402c88e701f2 0x10b2040c3f30922 0x1cd2155c5a90b76 0x12e4034835d12e2)) (q (w 0x8c43b080810f5a 0x1e0407c84470fde 0x1e841c8825d0fc6 0x30bc1b640818fea) (w 0x41c33484db11d2 0x1f8a12ec2dd096a 0x9743f28003087a 0x1fc43fa80810fce))) (q (q (w 0x16a4670408184d6 0xe4600187e284bb 0x245c03e80690d25 0x29402a88e50de6) (w 0x1d840e48735009a 0x1e843c08a171836 0x2043f7863f05da 0x9c1a780308393)) (q (w 0x10f430a802f074e 0x9e39a81c90fce 0x10f43d182bb09a9 0x1264243802f88ee) (w 0x7e401387e91466 0x17ec3f782ed0f42 0x9e0e487e70102 0x1f92018c4831789))))) (q (q (q (q (w 0x9ac3f8802709ca 0x143f24027881a 0x26841d141c98fc6 0x1cd20fcc0ef0b1a) (w 0xaee29384e3186e 0x10ae1488ad916e1 0x13b408e806d0a96 0xcd42ea83a70576)) (q (w 0x143f1852709c6 0x7e603f87f103f2 0x109c2df89150e69 0x1fc215dc5d5066a) (w 0xe46221843d0722 0x152c2ea84e31815 0x1f7414880a6884f 0x12b422089088963))) (q (q (w 0x2446388438895b 0x3bc2098bcd012e 0x9ac3ee87eb0f02 0xff403f87e90726) (w 0x12b43f187f308d2 0xa444ae40918fca 0x3bc04680ae8727 0x12b63c0826b0fba)) (q (w 0x2e8a26ac54d0c49 0x11a43f1845f095a 0x2ef439a44e78fe6 0x9ac4ec8261044a) (w 0x139e3f984e70f02 0x24427383c90fc5 0x1d9c0364091895a 0x9844d0806c895b)))) (q (q (q (w 0x16a455144e7918a 0xf5617483d48a2b 0x1652292cd0506f9 0x1b322bdc56d15fa) (w 0x17ec341828d043e 0x17165f882fa8b1b 0x177644a807110ad 0x1834049c093008d)) (q (w 0x1c402e87b51536 0x17415b8c628c0b 0x3fc1a6460b80e2 0x1da424683f700a2) (w 0x1ed445f883f0bf2 0x1284324807100ba 0x18a60d48cac869b 0x171431cc3991959))) (q (q (w 0x1b3466c82ef05e2 0x51428185a107d2 0x35f4036834d0586 0x374425384a50c16) (w 0x17742b2851d0c0a 0x21540aa861511e2 0x1c402e87b50126 0x33e468386cc8127)) (q (w 0x51427d8812828b 0x32b442d41459ba2 0x20a422e814505de 0x215c16182c10a72) (w 0xa4434e8a52869b 0x51417788ec87d3 0x147429c8cd90732 0xb0436883e90aa6)))))) (q (q (q (q (q (w 0xfa42a98a9b0586 0xb0416186d1069a 0x27720a2c8571052 0x26d442d8cc90aa2) (w 0xa741dd83470dd2 0x2b421b84390e0a 0x214c2d18221012a 0x6a407782350476)) (q (w 0xa3c42b88290d6e 0xa7422c885a853b 0x2dc40d08ad8853b 0x68614786b705fa) (w 0x15445d980f306f9 0x11644768cc9053a 0x11c17e885514ee 0xa3c11588571052))) (q (q (w 0x12ec428885b03ee 0x18e46c7406f80de 0x24c3f181fb1872 0x35f42cc841f0a06) (w 0x29dc28e838b117e 0x8ac037804710aa 0x2184428885b10ae 0xae416489248127)) (q (w 0x24a079c48d00da 0x215453b8cc9028a 0x1bc20f8851008e 0x19ac430881510ba) (w 0x3fc26c86610cde 0xfdc079822b091a 0x24e465836280df 0x1be03784b3095e)))) (q (q (q (w 0x1b2079c2b500d9 0x92c0364135826a 0x926124806c828b 0x1b2125c26100d9) (w 0x22c4036424d849a 0xa762eb806c84c3 0x1b2051c0a300d9 0x90403640a98152)) (q (w 0xad62e6806c8483 0x1b2177c5d300d9 0x9a4036434d8bb2 0x97e12f806c84d3) (w 0x1b2112c22500d9 0x4c4036423d847a 0x4de09b806c8263 0x9c209dc13b00d9))) (q (q (w 0x8ac09e42718456 0x8fe11f806c827b 0x1b215cc2b900d9 0x196c03642a38546) (w 0xfa6538806c8717 0x1b222cc9ef00d9 0x248403644fb9432 0x154e593806c8aa3)) (q (w 0x1b22e6cb0300d9 0x24f403645d391c6 0x17665de806c8baf 0x1b2302c22b1891) (w 0x1f5c036460b98b6 0x194655f806c8c73 0x1b232bc22b1639 0xb8c036465b9756))))) (q (q (q (q (w 0x816102806c85c7 0x1b2337c71500d9 0x8ac0be46779732 0x35e11580d682fb) (w 0x11a0b8c17100d9 0x8ac12140478456 0x1a161158c5e8487 0x1b2123c24700d9)) (q (w 0x7c403642a5854a 0x45e08b806c83e3 0x1b217fc2ff00d9 0x91403642c98592) (w 0x1a3e5cf806c848b 0xfba34ec71b00d9 0x85c03643ef8456 0x9fe13f806c842f))) (q (q (w 0x1b235bca2700d9 0x1abc03645f58bea 0xade15b806c8d5f 0x1b2115c22b08f9) (w 0xd6c03642a98552 0x1b6086806c86b7 0x5c00a89950829 0x217403f8854802f)) (q (w 0x10562718882821b 0x298c271852702fa 0x11f642780f482fb 0x8ea364c8970ebd) (w 0x1e3204dc09b1ab6 0x14d40b9803d1a76 0x1b5e42882070296 0x26469d80411025)))) (q (q (q (w 0x6fc143882d10ce 0x1ba63dc88510db2 0x1ba437ec11f0475 0x1b5c3f2878d0132) (w 0x1ee442886d9050e 0x186434186e88e0b 0x1e343f2809912ba 0x2144143870504c6)) (q (w 0x34ea30cc1b308e6 0x20b411b82970082 0x320214bc8510132 0x1ba6232846d0c36) (w 0x10046c2859b0305 0x26d2200c413082e 0x1ba46d2815711be 0x2d4c02080450802))) (q (q (w 0x148c14b828d1a76 0x11cc41688670976 0xa5e42880990366 0x17dc18681e30631) (w 0x30846828bd1057e 0x219428e856516f2 0x1b5c28b85fb1852 0xa5c3f28263159a)) (q (w 0x20b443384bb0132 0x6cc23988510202 0x1d4a14bc78d0c32 0xa5c11280d30bb2) (w 0x12441b142978092 0x213c3b5440188fe 0x1866176868c88ff 0x2142346c0951321))))))))) (q (q (q (q (q (q (q (q (w 0x16d4046809912b6 0x124419a84888daf 0x12262da86170c2a 0x1dac15f8303135d) (w 0x1f9414388fb0c8e 0x122442882db0222 0x1b5c2b286190f72 0x21ac03f88650bf6)) (q (w 0x32f443142db921a 0x21ba16dc61905b6 0xb6e30c82db0f5e 0x643b588fb0fc9) (w 0x17a4221886313be 0x1b5c30c87b905b6 0x9d457e8af28033 0x335468985911436))) (q (q (w 0x17ec6828a53153e 0x19740c9865885b7 0x17443241938bc2 0x31b44234303821a) (w 0xd961f583648913 0xfae1518a3905c5 0x15fa2f4c04d00f9 0x4846d746179502)) (q (w 0x16fc48f46d782ce 0x45e1b38651022e 0xcc21687111199 0x10b6423813b0152) (w 0x19461ec83e516ad 0xa8a10ac28b0429 0x20821abc35b06ae 0x6cc23a435b8092)))) (q (q (q (w 0x218a382c6a30dd3 0x339a374c86f0dd2 0x33242c885951766 0x209402486e911e2) (w 0x1a7a387c6e90e0a 0x1c14387892f1852 0x92374c63f0dd2 0x1034239402580ba)) (q (w 0x940d988628e0b 0x1c141ce86e90e0a 0x70c0e586e9081a 0x1ba60df81770586) (w 0x366212ac66304a9 0x171c470470f823e 0xb40db813c8e23 0x16d45c789bb16fa))) (q (q (w 0x124c437402d8b66 0x257443745b58522 0xcd429884f10c56 0x24dc42885b508be) (w 0x26ac01685ed011a 0xcd41f785b50b96 0xf1a016c8510a62 0xb411582f50046)) (q (w 0xcd429889ab00fe 0xe7c2aa402d90a2 0xa443108b710457 0xf1e595891885eb) (w 0xfbe29a813109e1 0xa1c148818f10dd 0x15560b38548831f 0x27ea315c5310649))))) (q (q (q (q (w 0x205a0bdc17b0456 0x167430f422b8b6a 0x1c560f48be68b6b 0x195238dc4850c91) (w 0x169c3cd46558dc6 0x1e34076876a8b4f 0xdaa398c5a700e2 0x16cc5a0436b8812)) (q (w 0x25d445244098972 0xd8c46586748b67 0xd9439e82cd00ea 0x1ddc21e8477090e) (w 0x208c07780eb10f6 0x211a166c0e90f32 0x1ce643d843d1136 0x2be41ae83cd0911))) (q (q (w 0x32a244c3ed00d2 0x227407084890802 0x3b43bb82cd01d2 0x21a244c7990e72) (w 0x227407081b9034e 0x3b43bb82cd01d2 0x16b20d3c7990e72 0x347c27a80cd0d0a)) (q (w 0xb3c2b0829f0176 0x2be4108896d0426 0x1084248849307da 0x175407081a70802) (w 0x1ddc16680e9066a 0x12243cc873901da 0x69c0598798834f 0x12142164211807a)))) (q (q (q (w 0x10f410883350baa 0xa1c50687f0853f 0x106c10b82490262 0x22740d385d50b86) (w 0x85e13c85ad1046 0xcd410b80a70851 0x8945538248842f 0x208c0fd81a70baa)) (q (w 0x9e6053889d0b5a 0xfbc0b883ad12dd 0x85c13c87f10a6a 0x211a0b8c211066a) (w 0x85e12680a98152 0x85a13cc3ad1866 0x170413c82178c62 0x175409883ef01b6))) (q (q (w 0x29c1264279866a 0xeb42ea82171866 0x4dc2498560842f 0x254a10bc3ad042e) (w 0x19e211ec5c1047a 0xf341e780d31486 0xf363e3887a859b 0x13c41e7c13b0371)) (q (w 0x5c419a823d042e 0x196416683d6842f 0x1b8c171857d00d6 0x8f643d8b510932) (w 0x131c24c806b07ad 0xaac4d383590afa 0x21ec67d88a5047a 0x69c1e6423d88be)))))) (q (q (q (q (q (w 0xaac11e84008557 0x4dc0d3833501c2 0x5c4120886d053e 0x2a9c2e64217842e) (w 0x1fc4411889d03f6 0x5c413c821701a6 0x2a605485d5034e 0x170c126813b108d)) (q (w 0x2a40538cd30baa 0x8f61438a0c842f 0x69c0698823042e 0x5c63f8889d02e2) (w 0x33a40b8813101b5 0x2a60548335014e 0x35320b8c0a71789 0x85e29a826312de))) (q (q (w 0x85c33d893b098d 0x14d436183e30b72 0x12ec10883350baa 0x26d210bc1a70e72) (w 0x2bc04a808f1776 0x211444884d51a2e 0x21b410b87f1098e 0x22740d387990922)) (q (w 0x117c05488a30e72 0x2bc5dd8728842f 0x1a41ae86508483 0x132c24c877701f2) (w 0x208c20084c70462 0x1e6407082170522 0x1ce444e8211034e 0x85e22f80a91146)))) (q (q (q (w 0x1ce40d38cfb10d9 0x85e10b88a508be 0x190213cc0fd122d 0x2f2c3e78b0f01f2) (w 0xc5214fc4bb0dc6 0xa7c2d942ab8482 0x29466985bb07f6 0x7641d783430372)) (q (w 0xe9c36184ed036e 0x175407084e30a4e 0x85c4368211066a 0x211415541d98e72) (w 0x227445181a71122 0x1fc43cc873910da 0x257c21a429f8152 0xb3624f8567068a))) (q (q (w 0x85c19a84eb19d1 0x36e14f811d01b6 0xdfc1d283511191 0x98c6a6853512de) (w 0x76614f81d90422 0xa4411d808d1a9d 0x228c05481d91046 0x94206dc0db053e)) (q (w 0x4442341d98026 0x85e24980da8423 0x33a41c7872104e1 0x264c05281db19a6) (w 0x384423875d05d2 0x181c10b80a9066a 0x128454d41db81b6 0x229461681da842f))))) (q (q (q (q (w 0x21b406b8887042e 0x2a43cc889d0e72 0x224466841db81b6 0xdbc345889d034e) (w 0x221c29688450422 0x76c24c80db01ae 0x1e64054873910da 0x35e39c886d0056)) (q (w 0x1f744d081e30225 0x1e8401741a78fe6 0x76e07d8487096a 0x3392108c02509c9) (w 0x15943f742518c9e 0x23041bb82da853f 0x294c66484a70fde 0x13e410887df0fd6))) (q (q (w 0xa7e14f82c10586 0x84414f8c210fdd 0xd0e24383bc853f 0x1e045d884b11741) (w 0x1fbc1acc7dd0422 0xd0c3b08487004e 0x2de43f443438fca 0x335426984270932)) (q (w 0x179c0ed87f50cea 0xc4258848300e2 0x84401383430fde 0xd643b040318fca) (w 0x120c013803107ee 0x10f43f287ef0686 0x1c4c37882c48063 0x24644d8896083b7)))) (q (q (q (w 0x339414f8b2108c6 0x1fac1d080270fba 0x123c18d8cc30fbe 0x17ec01887e70942) (w 0x7e44b042c58422 0xa7c31b84c90fd2 0x330c3ef87eb01de 0x17ec250848f0636)) (q (w 0x9c3ee41f98422 0xb144ba840303f2 0x1fba013c0310fce 0x3bc24f84c907b6) (w 0x1f9c01380810fba 0xdc34541f98062 0xdf421d80130166 0xdbc2638ceb08c6))) (q (q (w 0x3bc10887df0fd6 0x1f9c01380810fba 0x332a14fc1f90062 0xcdc02a81f1035a) (w 0x3dc0d387350226 0x3bc01f87610de6 0x1f9c04084470fba 0x9c3fa80710062)) (q (w 0x117c357403f807a 0x2cc42dd85f90c42 0x179c09d824d050e 0x126403880810422) (w 0xc414f82e90bc6 0x8941a680270fea 0x69e09a824c8227 0x1cd209bc1370499))))))) (q (q (q (q (q (q (w 0x3bc057808d0226 0x1f9c01380810fba 0x1ecc6bf41138062 0x26d43458b3f0a5e) (w 0x6844d0808f0386 0x1fac089899d0522 0xa7c0fc82110fbe 0x2cc01f8013015e)) (q (w 0x9c04087dd01de 0x4e3c080310fce 0x118c0d28b2d078d 0x3bc48982fd08d6) (w 0x17ec148894716e2 0x4e00987e4804f 0x562018c4a71465 0x9ac3ee89a10a7e))) (q (q (w 0x121c00987f1087e 0x3ac29f8760807f 0x9ac3ee86b7007e 0x4c3f8843f090e) (w 0x4c3f885df0f02 0x4c29887f0807f 0x134a01fc7ef007e 0x19ac242843306ca)) (q (w 0x1fc421f803f01b2 0x1814116403f8026 0x120429883350d6e 0x44e24985df0882) (w 0x1fc401f87e70122 0x44c3f8403f8026 0xe343f341138026 0x4c3f881130122)))) (q (q (q (w 0x10fc29882ba82b3 0x2443f38159099a 0xfc00987f10226 0xfe01c8cf88027) (w 0x1f92089c2891675 0x13e400987e307ba 0x6961618d9e82b3 0x19120d6c0130a21)) (q (w 0x1f9c234898b0b06 0x17ec3f281c90006 0x2043f781ad0fe6 0x4c3f1807f0fe2) (w 0x1f8c45a87e4835b 0x30342a441f18026 0x15220fcc5650af6 0x1fa20e0cafd0382))) (q (q (w 0x56619281590746 0x1f9c25080810fba 0x7c40e480030a36 0x4c3f187e5004a) (w 0x7fc07584e68423 0x110c29f87ef0ec2 0x12643c0826b0fba 0x2443f387e3004a)) (q (w 0x4c28882110fe2 0x9320f8c1f10fca 0x146c0ac42118276 0x1f8c3f281c9004a) (w 0xe2404841598026 0x4c3f181590fe2 0x12840d683dc8123 0x9ac04087f10fca))))) (q (q (q (q (w 0x4c3f180910fba 0x1fc51987e88103 0xe44298847b0bf6 0x1f9c00187f10b92) (w 0x4c3f180250102 0x117c00e80248123 0x129401285fb03e2 0x14c423d8091094e)) (q (w 0xc3f885c90722 0x2043f380130fc6 0xeaa009c7e50fde 0x12cc5f1401d8aca) (w 0x1be03787688103 0x28b42f186e31bcd 0xb4434481848123 0x1e5c4d1879a82b3))) (q (q (w 0x1be444f41ad8f0a 0x726410879710f2 0x33620f8c3a30181 0x2de46828d7d0586) (w 0x17ec4d885651842 0xa7e1d1879084d7 0x1e4c3c381f104d6 0xefa15dc7850f3a)) (q (w 0xb161dc856f094e 0xaee3cd82bb0f2d 0xaee15d80710645 0x4a1a1c6790c71) (w 0xf0414f43599a4e 0x1e1c3cb8a9f0aca 0xa7e16a8785057e 0x1e72102c2050025)))) (q (q (q (w 0x352a14fc29f05d2 0xdfe3cb875b151e 0x4321c4c46913b5 0x13e403f88a308d2) (w 0x218402e8870821b 0xae425687528723 0x4c60988012874b 0x6433780c91a61)) (q (w 0x1e3429885ef0b62 0x1ee42e382b30cda 0x3e46ec40198c32 0x171c3dc82b30032) (w 0x1e9a00cc6190cda 0x18b437e40c98a62 0xf6c38582fb0a72 0x147c23384611872))) (q (q (w 0x2642b280ef03f6 0xebe0b584c68757 0xe941d5859507c2 0x21c42b28b891356) (w 0x147c41688670192 0x4c0fd807f10ca 0x1e34077886b0bbe 0xeba064c019102e)) (q (w 0x219c2ca83e101de 0x4c0fd851f105a 0x159400c88170f1a 0xebe03f886510d6) (w 0x1e3400983ab0059 0x219c416807f10ca 0x21ac00c8817075e 0x171c11e8900805b)))))) (q (q (q (q (q (w 0x156c32a43ab8cbe 0xeac2a585910ac6 0xb443886070cbe 0x1ee407780c90496) (w 0x7ec03f88650a3e 0x1e3400c881710d6 0xe32016c5df0026 0xb443180c98cd6)) (q (w 0xe3632f8cbf005b 0x1a424c89111405 0x117c20c84c707da 0x14dc47f814b02fe) (w 0x3dc02882670bbe 0x4b4107817482ff 0xeac16f817e8757 0x5fe29b826700a2))) (q (q (w 0xf942648ccf02d5 0x3bc3dc817f0ed6 0x218c2e38c791356 0xe9400c88171ad2) (w 0x21ac016838d10e2 0x66433882d0f1a 0xb65fa81870831 0x281c32e84b91679)) (q (w 0xfac33d827682ff 0x5d60ba801284ef 0x5942e983ad1601 0x236c009438d85de) (w 0xeae2918004874b 0x121d7c0d710b9 0x147400243b98a42 0xefe2998012877b)))) (q (q (q (w 0xe0a1e3c2751669 0xe6409443838732 0x96c0a582a2879b 0xf5e12f82251b6a) (w 0xb8c02a80231739 0x196c1c584590eae 0x89415a824b04b6 0x1d5a1c5c2e90bc6)) (q (w 0x1ea1eec2250bb2 0x1ee0338055009a 0xf8e25c86931795 0xcf4026823f14c9) (w 0x1543498c7b01aa 0x934011807c867b 0x9dc33d80c5185e 0xf8c1ab80dd067a))) (q (q (w 0x1543c58071088e 0x1e3432d8757000a 0xf7412f82e7053a 0x1d6c174838b0f32) (w 0x3a411284bb01e2 0x74a062c2ed0efe 0x11e43ab4277809a 0x9fc2128bf885cf)) (q (w 0x1e6415a824b0cca 0x28c173878b0006 0x1e3417485e3044a 0x316062878f0eae) (w 0x1d6411282590bb1 0x75433d865884ff 0x89412d824b00f6 0x69a03dc2e90bc6))))) (q (q (q (q (w 0x1ec0d3c2e30546 0x14429834d07c6 0x92c43d86490112 0x178c112827f04b6) (w 0x15405182e90f7a 0x98203dc8630eb2 0xba403d825f07ae 0x1ee2f1876d0eb2)) (q (w 0x97c1eb82610371 0x1362044c2e90bc6 0x986006828507e2 0x16a4130857d034d) (w 0x2c25a8a4117f2 0x28c10841a78146 0x28bc13b82188423 0x844151806b03c2))) (q (q (w 0x1ae00585a90c9a 0xa8c09a829d0b99 0x2c0358b7505c6 0x2f40d382ed0146) (w 0x1da2005c0e9096a 0x1dac3bb8775077a 0xccc019804d0ede 0x35411f83650c76)) (q (w 0x2c006828500b6 0x224112824b04b2 0x178c0dc80bd0146 0x3ac077807b096a) (w 0xba417680e9018a 0xe8c11281b90bb2 0x1ddc00187688017 0xaec3c6400d8ed6)))) (q (q (q (w 0xfa40e980cc8067 0x13ec39b405b80aa 0x1762035c225056e 0x1ac0018753044a) (w 0x1ee243817080d7 0x3bc3b6406b80d6 0x3c43c740898eb6 0x17643ac40c581d6)) (q (w 0x1ac01980ef044a 0x96a035c00b05da 0xb7c1518023173a 0x1164124814500aa) (w 0x1d5c15a85df01e3 0x8943bf87990cb6 0x177c05180f0826b 0x1ef443d8759056a))) (q (q (w 0x314044813501de 0x22603580e9044a 0x6e403383f71691 0x176442340c5839e) (w 0xb94062825b0bbe 0x28c02d40c5844a 0x31407082a30372 0x16e044806b01d2)) (q (w 0xf7407585d9001d 0x1e62007c22500b6 0x92c00582ed0066 0x141c4354033801e) (w 0x173401481b880b7 0xae417782c90d3a 0x95c073402981d2 0x2261d1876e80d7)))))))) (q (q (q (q (q (q (q (w 0x30c03e804d070d 0x12cc034808100d6 0x17a41c0406b87ee 0x16416480cf01c6) (w 0x1ac1b6836309b2 0x38407483f7017e 0xa4007824b0cea 0x164a035c2ed0016)) (q (w 0x12bc0068363014e 0x135c21e800c8103 0x19d4074836d0102 0x1ac00582ed0052) (w 0x3c125803301d6 0xbc46c1898a801b 0xf6426c87b108be 0x1594044408181d2))) (q (q (w 0x3425980811872 0x1dd43bd87790a46 0xa433a806b0eee 0x4c125800b05da) (w 0xcc075800f04be 0xa61d18872801b 0x21ea035c8790aca 0x33642fb40818c92)) (q (w 0xc6416182f10892 0x21f42a78a9f14a6 0x35f430983990102 0x7ec43a883100d6) (w 0x2c43f8879152e 0x3bc006824b10f6 0x3c12f80130066 0x1ac656802880d7)))) (q (q (q (w 0x97c009887903f6 0x3443d800b10fe 0xcc077800f0496 0x3624982ac8017) (w 0x1772007c02511e1 0x29c15b4029804a 0x1ae30683028067 0x2aa040c5e307a9)) (q (w 0x23e401240898332 0x2fe21e874a8157 0xba061c51f15f5 0xd34036402f81c2) (w 0x31629d8d7880db 0x1c52067c5cf02f9 0x14f44b040e38a3e 0x3c629d89c881cf))) (q (q (w 0x16da043c0f7010d 0x3e41ae413580aa 0x5f60708454828b 0x64a0ccc1c50381) (w 0x15b41fc419380fe 0x2f625b80bc834f 0xaba0e0c5fb1225 0xd1416241c581fa)) (q (w 0x5e04b8016839f 0x4a04bc6150229 0x83c0094115841a 0x81e103801283a7) (w 0x4a106c2130025 0x14d4009420f8a52 0x84e13380128423 0x4a10cc26f0025))))) (q (q (q (q (w 0x9a4009423f84c6 0x82610480128493 0x4a028c0510025 0x97c009404b8096) (w 0x52e0a5801284af 0x4a0a6c14d0025 0x4b4009414f829e 0x4ce0998012825b)) (q (w 0x4a027c04f0025 0x5cc009416d82da 0x4e0b7801282e7 0x4f20a9c15502a5) (w 0x554138413d82aa 0xa543878cd482ab 0x13b40db813c82df 0x52c36c413d89e6))) (q (q (w 0x97e2ea84f4836f 0x562130c5f11409 0x5ec29741599776 0x23c34489b5166e) (w 0x2eec16887471026 0x8e2131c2910482 0x99e04a80b1002a 0x64a134c34d0499)) (q (w 0x1a220c9c2eb0af2 0x125a137c32f0e32 0x15ec48c427180ce 0x17ec23584a3097a) (w 0x9fe03f879084ef 0xa1609983390e45 0xab60a7823f14dd 0x1e2a157cce904bd)))) (q (q (q (w 0x248a15ac79b00e2 0x10bc11b42b7808e 0xaee146821f1ae6 0x2c2162c6b30d8e) (w 0x4cc4ab4037806e 0x2de216fc20f09c6 0xefc2f942e58932 0x16fc09e42e78426)) (q (w 0xc0e098860a85df 0x2cea197c401010d 0xeec21b4333851a 0xfd41be433d8872) (w 0xd161bb854d1ae6 0xa0a1a6c20f0a25 0x2cfc32142838bc6 0xd5e215854f1ae6))) (q (q (w 0xd760a7820f0dd5 0x5b612d81d102d9 0x1e003808f0ff5 0x172c2ef844105cd) (w 0xb9e0218d6683a3 0x14c419a82ef0459 0x1284296422d8b96 0xe060d9881485df)) (q (w 0x1452154c1090551 0xcfe2ae8139067e 0x54619d815106c5 0xcee3cf84b306c5) (w 0x12d41c3c43d0ded 0x15c0e981bc8717 0x4b427741bd825a 0x20521eac5cf0ab6)))))) (q (q (q (q (q (w 0x68c42c43d78c66 0xf8e1968d7687bb 0xfa609286b50e81 0x8140b6814b0545) (w 0x816225844c82db 0x274c1c4852b082d 0x5b2151c4690132 0x274444416d8262)) (q (w 0x198430385d6813b 0xfa417a43eb88e6 0x61c159830e85eb 0xfa616b86630c0e) (w 0xc3408a820705c5 0x92424a82dd01f2 0x8fc07243ef81c2 0x11ac30d869081cb))) (q (q (w 0x23418043f588c6 0x6a41bc43f98672 0x26c11d893908da 0x26414889d71a66) (w 0x17fc17a8d728353 0x31469942f5967e 0x25417a43fb8666 0x1b54101879507f6)) (q (w 0x43c17c81c3058a 0x80e14880ef0342 0x144318c8b0f19 0x21ac1928024858b) (w 0xc9444442f590f2 0xbd428e887300d6 0x1e3a162c2c50a36 0xbd6324887d0352)))) (q (q (q (w 0x1e340d4889308e5 0x2a0c4c741a98006 0xb160d482c48837 0x11cc151c2a30f09) (w 0xf5c1ce88190a36 0xb162f382c50ea2 0x29920dec55b0379 0x12e422d44218672)) (q (w 0x2f436683631ba2 0x70c59f80f7043e 0x266c08782bf03ee 0x215441488570c7e) (w 0x10963b4885b0bc6 0x12e40348b7508a1 0x2f41438363037a 0x1da446580f7084a))) (q (q (w 0x3842e7885b196a 0x214417485e30c0e 0x1b342c38dd0837b 0x357c10f82910406) (w 0x26840e181a1167e 0x6f442f899d01de 0x215c31f88530f16 0x205442888551052)) (q (w 0xd9426c41bd858a 0x123425a81bb01f6 0xd7c59f41bb8cc2 0x15d21afc333046e) (w 0x214041805900d2 0x323c488408381fe 0x8244d3819d1326 0x3fc05e808303a6))))) (q (q (q (q (w 0x2ec43b483f700a2 0x12d42f1829101c2 0x216c0dd885f05d2 0x6f416288150f16) (w 0x3fe10882848107 0xb1442a845d0105 0x6ac23087c28107 0x370c1188bb10ace)) (q (w 0x8440b641bb915e 0x5b62f18257044a 0x6f623489e11a51 0x5b2142c51d10d5) (w 0x218a041c08301c2 0x31a20b6c873077a 0x4fc01f812d0506 0x152c281850109e2))) (q (q (w 0xffc0c1861d02ce 0xa54195859b0b3e 0x6f420b8d29051a 0x8344b5418388d2) (w 0x6f40db8172837b 0x6de11f820d00a2 0x263c18781911505 0x178c3318607030e)) (q (w 0x2640c1847305ae 0x8fc07082110f1a 0x20c024816d0e5e 0x60e002886510ce) (w 0x147443284e90181 0x20c024816d0306 0x60e00182968183 0x20c1f780830182)))) (q (q (q (w 0x23c5a781d88183 0x1e2c0c8c0ed015e 0x6dc42f876910a2 0x20a442b80e107d2) (w 0x178c06088530092 0x844041823f05ae 0x3962f180e48183 0xfbc04180e10182)) (q (w 0x10643ae40838106 0x170c1538dec8183 0x279c25b81930dc6 0xf5418b841906c6) (w 0xc945f284730c0e 0x20c10780e109c6 0xa8c412419385ea 0x83c0c98819073a))) (q (q (w 0x1d440d481938106 0xac20c9c5e70326 0x5a41c785c104aa 0x8fc0a782ad0f76) (w 0x5ca0d4c66305ae 0x6e4158804f022a 0xe3c2e084f70af2 0x8fc0a782ad02d2)) (q (w 0x20c070820f05ae 0xe220b9c19302d3 0x74c04241bd8132 0x20a02bc0f700ae) (w 0x5ce0b980858746 0xada0e9c2310ed5 0x5cc428808309f2 0x1aec15d86d083b3))))))) (q (w 0x43c18a81a103d6 0x1e2c12ac29101de 0x205442881d908e6 0x216c429882910ae) (w 0xb4c16902e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123703179010133),(2,66527433515093),(3,2150098844208105591415719946510340),(4,69827377356839),(5,4362502177),(6,139103053660244),(7,68177841807427),(9,8560081975006121230376),(11,382835107062423557),(12,16980582486),(14,172882219891470142024803344697249245970464),(16,88253540411943916274876420),(18,8322211925),(19,314474552821496176064613228569),(20,68177841971287),(21,6510305367),(22,17114833089),(23,1013431976714739872),(24,4686022496006085206095),(25,9999908916),(26,21442154627079),(27,39034340671495),(31,32039153918680209994088487),(35,139103723774005),(36,1581168),(37,79723788017704),(39,9195003944),(40,9731907624),(43,936843839980765224),(45,16979533936),(46,16979255381),(53,139103657689190),(54,8744716073670656098356),(55,1139534415010627600),(56,139102516093015),(57,1126006022332702874),(58,140202833780944),(61,15101239348),(63,2040039),(64,17181958363),(65,1148544363044741160),(66,1148534461332619304),(67,990909028627521649),(68,120409476784302),(72,9445881522746383761570),(73,139102852333713),(75,8744747570827212333178),(77,46733271146501),(78,126458937704550),(79,28412966872728175315566596),(80,18777576767993061740090821619862536208),(81,10000310324),(83,14295408692),(84,136353737015348),(85,572010484829167648),(94,9408947489558740058272),(95,1153045213960839328),(96,1139548158504059042),(97,508963389318750249),(98,4132561606655657492524),(100,16980582625),(101,120960776314993),(103,1139537712472424501),(104,139649050722388),(105,12953526324),(107,16644743288),(108,138555177050236),(109,138555109843064),(111,414377898989232148),(112,163),(113,508963388110790697),(114,1148541612990939176),(115,277332120254960645426268094510),(120,33853944744784538091667500),(121,12684992564),(127,1134988479085715496),(133,140204713033921),(134,9298199461219823001693),(135,436884902009765913),(136,4612122914324513988633),(137,35738087759892),(138,106114751766568),(139,70125667490469417653125172),(140,71334962244958914821398578),(141,1148541614803255489),(146,1315075283132653572),(147,1315079681447600132),(148,4575283464424686731308),(149,869298643609600052),(150,11611185192),(151,463922444504809551),(152,11073388584),(153,11074052136),(154,66801010715975157009154181),(155,9002857882568352759860),(157,11074052148),(158,73753035303663857673084969),(161,2515281263461055152098503842873376),(162,8191223660772775305358),(163,1324114368627277863),(164,30830043577577798159613956),(165,11745419304),(166,127005338427432),(167,15503515688),(168,9445881510652964077758),(169,126455515504681),(170,1116998273119723561),(172,2576128482901764983543865538715666),(177,8255103046),(178,139101174472756),(179,279808000370424893023302664236),(180,9408848400464755466280),(181,21103786607843360405955800022187941920),(182,8486511146750962303061),(183,38388006927186405009727496),(184,123709823819828),(185,1148534461332889640),(186,8560118009300698333224),(188,123706870472837),(189,13429792697192867651637),(190,8560302681078166626440),(191,77078245480485828571938902),(193,1013426477343907925),(194,122106193731489567057715232),(195,140204712779969),(196,1806001728584532012),(198,105181232211864157782966348),(199,77379960331896257610489909),(200,2535581006945450578922961417478161),(201,77076843284677517350707240),(203,67793163366038864226610669230240669762),(204,572014334193311791),(205,2150190453584401461496005454520324),(206,102266259734690),(208,562985691106353184),(210,572019281391788079),(211,314474553079813667132507963450),(212,9408979015304142405672),(214,9298023733417879011352),(215,1148541615004549206),(217,16980385985),(218,4612194960922965647377),(219,8560158549393791918120),(220,132),(221,168798831447851583561992498445174882639889),(222,4612172460519162552345),(224,572025876515356719),(226,66498041373286456242569352),(228,9298167925026777899056),(231,572025879065714767),(232,16711852072),(233,5313171253318732398617),(235,27112816739),(236,9408979004853949210664),(237,1416249784221415115274001181837011625347334190),(239,136901613322264),(243,563000534983155748),(248,66527500337176),(250,292766964148019217),(252,4685981958661636489263),(257,2555893128923765914324223299747865),(258,53882311630898),(259,106114751782952),(260,97318524297256),(262,106114751537192),(263,15638257704),(264,1908776),(265,16711622696),(266,15089999660526313381934),(267,572019281996030039),(268,136902151184424),(269,8523571287),(273,105561505751093),(274,1466420),(275,40878466961410816907434943013626126344),(277,8154420252859139858485),(278,9187469457732225376297),(279,279805883348121365390372806664),(280,508960090381033489),(286,851242456342405152),(287,12953526312),(288,15089733919009629536281),(289,623988277804234894565006475317),(290,846777894948446260),(291,8117553797861739757620),(292,106115287646248),(293,16711622708),(294,9002857882567748780084),(295,1148557008301678808),(296,172884213834873389722997784352325619777561),(297,9298258019017209553092),(298,20771479608897131142536906530930098201),(299,12415565864),(302,1130524467044843668),(303,1062973771169169572),(304,2576175536712479175697799565393940),(305,1393949039022154270909815492285514665435594777),(307,29140413784069),(308,7859159749997756579892),(309,2576175538829649071197918239146049),(310,8560329672983143260247),(311,122407133819733020384477188),(312,999903582626201745),(315,1416267480067650672120021707233110163949305900),(316,66498594793623066038599816),(317,70124929399977854955749424),(318,121504424288316),(319,16710942744),(320,4612194960922965811241),(321,9408681751888803446946),(322,66527500755030),(331,1013426477343907926),(334,2007092),(335,12818817048),(336,4685968447862754230310),(338,106115691200564),(339,139100905914530),(340,633902377437019262421562433588),(341,20771479608897131142536899933054959641),(343,8707854111820072910996),(346,558512880086581272),(347,1139477233024032821),(348,16980090932),(350,8214690355266556165292223898001429),(355,174830805057599),(356,1220660),(357,139647708635262),(358,4169432591650964299855),(359,106115691282594),(360,238713322386694149),(361,9408979015306290307234),(364,10323037394719604420295150453715546521963369480196),(365,314474553079809162984198832194),(367,127007888285736),(368,170161456479584663999728471862468642512942),(369,1148513574035144756),(370,1004372544281518183),(371,3837161484502868107269),(375,572013784035155975),(377,990909028022788132),(383,117107988004888),(384,8560172024452035813396),(385,101165002293288),(387,121504424476732),(389,129757941899301),(393,572019281593229374),(394,1010196855158174857030407831584),(395,139103792021709),(396,4686036006805034360880),(397,572025878663061551),(401,16980279320),(402,8559852253486671994933),(403,14499438108649850052614),(404,1148554809278431448),(406,178125984538628),(407,959379982945230961),(409,68723436593172),(413,77379554494590914934702240),(414,5839142991),(415,138002468020357),(416,140203236384913),(417,76776124715046116812914740),(418,1393950400650893811371717242802259910490996742),(420,1468229559387799623),(421,1468220762757849094),(422,9076870067985174544424),(424,15436726471),(426,9335043388883439091857),(427,2555893129225997225106095112306724),(428,15973802024),(429,917568),(430,15503769640),(431,20937876497287605657161592192580812820),(433,14631420108),(434,15101280465),(437,117112150016204),(438,15101305038),(439,6308945939),(443,309519165997544756919495245870),(444,2804215871770080878596),(445,140204444491936),(446,15053020595190753755202),(447,5313157746368476160024),(448,1139534415010627648),(449,21103989439369757278445521596268003394),(450,3837138962656239230993),(451,1153045214564884640),(452,563009333559468052),(453,1153061707440627872),(454,1148557006959288372),(456,139654957006974),(457,563000535318700052),(458,4612122914325856264217),(459,18777536198221792527885992874081648684),(464,69827377619015),(465,1892404),(466,1121531561642491944),(467,15503892644),(468,563003285842878544),(469,544997683157966889),(471,16643981396),(472,1062970472298815621),(474,572019281995980887),(476,544992185599828009),(478,544997684231725141),(479,16712015912),(480,38388006918186353922916405),(481,959356890315292805),(482,9335174032859749425336),(483,69826370838587),(484,1135044009590882452),(485,3837386676580475330592),(486,4575283467173465800748),(487,1351732),(488,137454054760658),(491,954868682239836224),(494,508963937866719277),(495,508942496182009897),(497,11954053159750694699012),(501,1148541614265696308),(506,170159960915535337416141162794479549628460),(508,8559960359671622541365),(509,309518862548492140661449261076),(512,14832804046),(515,14351972260597132320786),(516,1148548762098589886),(517,138555176984700),(519,122610379243724),(520,74357719596927398881656873),(522,134155922079877),(525,633902378470275646620194767026),(526,64077680562490220864774169),(527,123709286195224),(528,738671712481116293),(529,9372080965826292457557),(532,990910679573102740),(533,563009331411722276),(536,9261364524272049627284),(547,17114554581),(551,53332421533776),(555,9002984002601856041012),(568,26643054691),(569,16913170556),(570,1139516266961862720),(571,15101288661),(572,15101239429),(574,5841613771736172951134364904988697),(575,43525498938708951646371865),(576,139102718173317),(581,1044942877569163397),(583,563017030140936269),(586,12953559092),(597,66527634661417),(615,2535563671855448907461402672087084),(622,11695713173775615361090),(624,26106183779),(628,436896998315434009),(629,1745045),(632,129757942939812),(638,549493036447866899),(643,139096342003799),(645,68725651234869),(646,140754200232120),(647,1153045214564884673),(650,138004548583588),(651,1144038014638342265),(652,30831187460381592374026244),(658,67793163388322691775695188787527794754),(662,56631157776391),(668,14905541226988472623148),(671,1013431976714764433),(673,9408852909568586023105),(674,626472622282292606750177099964),(675,972894630654484501),(676,554003234286264358),(680,1022420481855488052),(681,134698496589876),(682,20439172605000955516624356598647980070),(683,1639378441399271468),(687,292756517445337105),(697,69825968529475),(701,4686022496006152257583),(703,131407076245678),(704,139654017433774),(706,2515281263158676100723159224303636),(710,2576175538828173128982547298197510),(713,123709353992340),(723,1134986279256858657),(725,1035951623581409382),(726,14295769140),(730,68726724984883),(734,490925348289355796),(738,314470925970241356379577516064),(745,1148557007965921332),(748,101167016222772),(757,562979093835259945),(760,572025875709927444),(762,138551418126388),(763,262472306053458114634320543810),(772,1010196854899879905402200621122),(773,101166076821556),(774,139103656943718),(776,17114325164),(779,9076874571033704071346),(780,136902151184470),(785,1153061709118423233),(787,29139474259987),(788,38387859393793699971702821),(789,9187041551992796749877),(791,4612194960923569856553),(794,140204713124013),(795,572010484829118496),(796,140754468642868),(798,382838957635182617),(801,562985691710398512),(804,139103254290528),(809,37480611406061045989883948),(811,1008859098793811989),(827,139102516609076),(830,1153027619828400290),(831,468430990793498671),(832,1769950938648330244),(833,563017031214342189),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,238718270792998917),(839,959367887646138420),(842,122106193817084351813787701),(843,3186959),(845,292766963879583761),(847,1135033558257049705),(848,382841706414252057),(849,1139533859148005463),(851,3318043),(852,3350811),(854,3318049),(857,3219749),(858,3252517),(861,3350821),(862,3186983),(864,3252519),(865,9298258019017209512132),(866,29140346839060),(867,1769972931565568044),(868,2535581007852403211568362258038825),(869,1783483730447679532),(870,163426221028544491710826356742),(871,1819512527466643500),(872,1842030525603495980),(875,84566322337542999411057872516837757148457970239315986),(876,106115557081250),(877,9298113837849777807413),(878,6632662411320140293001569326694466),(879,14794766178158820032578),(880,846779545021481100),(884,4686031507602916499503),(885,127558852591782),(887,269902968640626434002379194434),(893,3318085),(895,3187015),(897,3252551),(898,16912449621),(899,3318087),(900,13826097307),(901,14942340130748496445506),(902,27381252195),(904,1148557009912299708),(907,262472305868950137102397882384),(908,50583239294995),(909,1139532216054784096),(910,3318097),(911,3318109),(914,3318111),(916,15089733919008555704326),(918,106113677393944),(919,5704802357),(920,7858961561924452229153),(925,16912515196),(927,17046732926),(929,3285357),(932,4649056922773817229351),(935,2576128492272046993798201755557932),(936,1117016416874659904),(937,1081430),(938,172884213875458018691234231915361341915180),(940,15033466976),(953,1099005867595169925),(979,1148557009912398008),(980,16711950529),(985,15053034108739421585474),(987,98531513050719486512644174),(992,999919526551486606),(993,37480722203628425615786028),(994,6494042131851214160008),(996,9445746397716004733073),(998,139104865648760),(1001,932333093527847048),(1008,3837386660635610390535),(1027,9445872482560639369376),(1033,2150098844208105591415721020260358),(1039,32038674249289998237212676),(1045,1117012568181407864),(1047,69827377741871),(1053,468430992672546863),(1059,16644079736),(1063,4169432557562009690129),(1076,22541666254855),(1083,3837242549296160636935),(1095,508963938873499696),(1097,17114833121),(1109,1139548160517644476),(1110,46732801212441),(1113,69827377741886),(1114,6308946005),(1115,9408979023553500029150),(1116,69825297276990),(1118,136905708282040),(1121,6308945971),(1125,16980222097),(1128,1134995625105686592),(1131,4169459613796068098093),(1132,4058752127208572772435),(1138,986405427121127564),(1142,4464621033075656753200),(1145,9003024536642132049944),(1149,436871705521192977),(1153,9408979022453115945148),(1154,9150125543098461863989),(1157,42041906573270440252408935167459459104),(1164,262470492037476332793191841836),(1166,1139529467276443796),(1167,118761551708308),(1176,2515298598550982951010975776882732),(1178,69825498669118),(1180,382843355748802580),(1186,140204444664033),(1187,69827377725500),(1188,17114800353),(1190,4685981960860659482665),(1191,7121289990348647751840),(1192,9482747966750613733440),(1193,127558517170340),(1198,563000534983155732),(1202,1135044007711178816),(1203,2150190453584585897409895756611588),(1204,123616465476733269268643844),(1206,869296994543485073),(1208,8043699247229109936261),(1214,8117526762517664243845),(1217,4612194982365254754352),(1218,71333560125763488272449669),(1221,69827377856604),(1225,140204511707358),(1230,4612122903329531928601),(1232,562985691106377760),(1234,37783101264002721608179737),(1235,1148555905367113890),(1239,58337681405932864185581713),(1240,563017031214440493),(1241,508960090515308561),(1242,1787965337157812228),(1249,572010485164728400),(1250,53329065615377),(1257,414377898519330841),(1258,67623992074260),(1259,4612100396326712680473),(1262,14610298737421724516418),(1263,1153027619828285585),(1268,382843355278901268),(1269,936845489248239752),(1270,1008872844031688745),(1277,68726724976693),(1278,414379000178581529),(1279,4612122915425703338009),(1282,3910998008641085620268),(1284,1148553160883396798),(1285,9445881505703014105250),(1286,508942496047636512),(1287,8560262142083107954821),(1289,120960776315013),(1294,139654017376430),(1298,1067415241476603952),(1300,495453140528324678),(1305,572024230469492830),(1311,15503892517),(1317,16711876792),(1320,9445872500154570481824),(1321,69827377872990),(1325,1013430876934627488),(1334,1126004373065261234),(1335,1148524020201046182),(1339,1035944471051493460),(1342,1153061708783009985),(1348,79169199677481),(1349,8117414159882596286597),(1351,79168125870104),(1353,1134986279256465449),(1354,954842291477291049),(1357,572019281996005463),(1358,311992929976338370547801489474),(1359,69827377872958),(1364,3911115110478942609412),(1365,9445881522749001416894),(1369,123314603042287727034376258),(1370,8275537589216073184804686313168962),(1371,1040435979876712614),(1372,62129588469808),(1373,14161600599),(1374,571992889958408224),(1377,53332421550148),(1379,633902377326325248143867379760),(1381,37480611392548597437677612),(1387,936845490254913669),(1389,121501739794452),(1392,572019282063188035),(1396,508960090381459488),(1397,62129588469840),(1398,16912310332),(1399,14905446628856040955950),(1400,623996741465658408674394505376),(1402,8389484636),(1404,1117007068609519736),(1406,69827176046639),(1413,572024230469156911),(1417,382828510462550021),(1423,8523702366),(1429,572024229395554336),(1430,572025876515348512),(1439,4649056922773817245740),(1444,7674638256168252850309),(1445,122408425186410819356295234),(1447,17593863905287),(1453,562985690770808864),(1455,972890232742617221),(1459,200665972908036),(1464,563017030878896181),(1465,4685981960860726730799),(1466,1148555360443424943),(1467,1153045214162182304),(1468,572025879736934494),(1469,15436865735),(1473,1148555360443572417),(1475,4169450606599229276177),(1478,1044942874816946247),(1479,135805256892580),(1496,508942496047505425),(1501,22542136057863),(1506,123709823819924),(1512,52232909922324),(1515,75263934305763913476087968),(1516,68725986992195),(1518,53330676228116),(1522,1148545463832297679),(1524,69825498636355),(1525,712771),(1532,1153061708313141438),(1535,1787953244006555652),(1536,5922721114836959459402475278508036),(1537,1044952222545002582),(1538,129757943079076),(1542,508963937866604583),(1549,508960090515251217),(1550,15101239444),(1552,572025879736934462),(1558,140204712829121),(1560,3837206520499544596488),(1564,4169459613797343305769),(1566,123153825849411),(1578,9335065929974743187652),(1582,32040297616812779986280454),(1586,140204712902849),(1592,262474421489161483201370275844),(1594,88859885128367218314510342),(1603,292763115857379348),(1605,436895897461628953),(1607,16040902799),(1609,1468229559052197894),(1614,972891881875234825),(1620,508966138500735024),(1626,626473226744648405331644784657),(1630,136904298733752),(1632,4686036006804967399511),(1633,572025879535558743),(1635,4538191810746502094868),(1639,508960089911697440),(1641,120960574963860),(1642,69827377856572),(1644,2576128491667288936085707345477676),(1646,31434322051474522389135381),(1647,572025877991931983),(1652,1022438075987951764),(1658,19948751844240868136501252),(1664,262470492037476332790507159556),(1666,4612235519711716900941),(1667,495453140528029734),(1672,1062977068563013765),(1675,119687567288493311217205314),(1680,3837206520499544596516),(1684,563003285440184340),(1685,490945691066671136),(1687,572025878663061566),(1689,563009331411722260),(1690,4612172453920750608409),(1694,727940178934488086356751859717),(1705,4612122914324849532953),(1712,36574175502955781263065105),(1713,990895282853200005),(1714,2576128492272046993798198600974340),(1717,436884902143983641),(1718,864788446912544809),(1721,68723436593188),(1722,572024229798355023),(1726,69826370871355),(1732,31433842382078812805603349),(1733,1010193228122421062065371955266),(1736,468400752277233669),(1738,292763115857453076),(1744,3837386691973973352455),(1745,508963937866588197),(1746,14610330271413866733609),(1747,1126006022466920626),(1756,88253983147315782721110020),(1759,140203303690415),(1761,4169450606599229415441),(1768,495453140528324615),(1777,1148557009576755393),(1781,633883637795520633611060773009),(1801,76775866388575340004229286),(1804,9445881522749001294017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e402a83f90485 0x1441a0805706da 0x1da4082820f07ee 0x5a417682911762) (w 0x76442f808310b6 0x2052041c1730f16 0x5cc070808301ca 0x782041c08502d2)) (q (w 0x53417580670412 0x322c19140858af2 0x2cfa072c05d10c6 0xeac31788651076) (w 0xee443541058a46 0x16642ff8105110a 0x79c310811f0a82 0x18fc23984690522))) (q (q (w 0x21e2072c0e50106 0x396072810582da 0x53611c830b082d 0x1740b4c02d102d) (w 0xffc36b405d81ca 0x1c6414a854d0b3e 0x6f44e983331a52 0x11a43c680990222)) (q (w 0x148c397805d08e6 0x219404183ab10ce 0x3941ad80830756 0x152c0c7405d820a) (w 0x158c15f859107be 0x19840fd88b71556 0xa441af862e81cb 0x2646ca889308e6)))) (q (q (q (w 0x1484433863f0f1a 0x21ac0c188170b56 0x176041805d0006 0x4162718527062d) (w 0x2cfc0df83410181 0x7ec3508d951ad6 0x38431f860702d2 0x23ec3b5886700ba)) (q (w 0xeac3c6809910c6 0x149c0a640c18106 0x6f4694854b0b46 0x264060847308d2) (w 0xeac02e88630f1a 0x14244c940c18106 0x4741808515156e 0x152c15f832b043a))) (q (q (w 0x190c49c82370476 0x39423982911a66 0x1e340aa8099096a 0x3040c1881703f6) (w 0x20c2f385230756 0xd6a02ec05d0bc2 0x9443c851b064a 0x1744358003000a)) (q (w 0x3063a1855680bb 0x2b0a072cca907cd 0x6ac3e1855716ce 0x536476859107b6) (w 0xe2420b858b0d91 0x34a41ff852308d2 0x2a2c126415587b6 0x3cc09b416d8146))))) (q (q (q (q (w 0xb2412240f3853a 0x5ce0268420826f 0x1dac2b188cb02fd 0x11cc0dd814d0c0e) (w 0x218c43281fb105a 0x63e04185230756 0x2340df80f305c5 0xe541498155167e)) (q (w 0x178c070863f031e 0x283413a8ccf044a 0xbec3c68b13057e 0x219c005886303f6) (w 0x4da0c7c0830756 0x205c0698137892a 0xe8c0c741ab8756 0x63e041805d0356))) (q (q (w 0x104093826f0d71 0x16440af815b0c36 0xa4c59f81cb038e 0x2c4c1f5827503f6) (w 0x18fc50682fb0f1a 0x7ec433882d0a46 0xeac0c188170016 0x49e0c7805d0106)) (q (w 0x29441b281af09b5 0x22120c1c661049e 0x21ac00285210746 0x176041805d024e) (w 0x2152093c46b15d1 0xf842ab418f8746 0xadc0e580e30b22 0xa2442f8747167e)))) (q (q (q (w 0x43c4d08241051e 0x215c0fd8d6b01de 0x6ae3c585231052 0x7543b480fd100d) (w 0x198c24c857f1836 0x11c632810b030e 0x6ac40a82d70f16 0x20c42d885110a6)) (q (w 0x2d7a085c05d0c7e 0x1543e9836306a2 0x178c05e81b9009a 0x25b41ec8ad68377) (w 0x9c42b180890b2a 0xd8c38484b71412 0x75607c82d70bc6 0x37436c860f00e5))) (q (q (w 0x27ac03e820b12da 0x152c4c2407381f2 0x2242c780cd033a 0x9c40f185630db2) (w 0x1c240ea84b71412 0x1cc1ec83f306c6 0xd040dc804d00aa 0xaac07687690376)) (q (w 0xb5c085885f01f2 0x1e2c22281ab102a 0x38431f85e70bc6 0x216c291882910ae) (w 0x174428808310a6 0x1b94060859080e7 0x9d4565829b0396 0xb8c5ba80928113)))))) (q (q (q (q (q (w 0x3dc05e8089033e 0x35ac15f80e109f2 0xf8442b8cb50ed2 0x154c08782871216) (w 0x148c42f860700e6 0x20c0fd878b01de 0x63c02e885310b6 0x2262f1805d00e6)) (q (w 0x61c1c6840f0ba5 0x1cc044881518ca 0x3002044c05d10be 0xa4c35d82151b22) (w 0x3bc0878315015e 0x24e29181fb1ad6 0x182a060c495129d 0x4ac57840cd81a6))) (q (q (w 0x56c0f180fd0182 0x1da401980cd023a 0x34c12d813f138a 0x179c2f1822505ae) (w 0x205430a852301c2 0x1cc3c580890126 0x20a442d885110a6 0x1ce02e808310ae)) (q (w 0x22602e885f1126 0x10e2060c05d0f15 0x1a0461c87011926 0x2cfc2d182210396) (w 0xccc434835f046e 0xa0414885230c7e 0x5cc0dc40cd8c5e 0x47409080cd011a)))) (q (q (q (w 0x3346908356819b 0x268431780eb0ed2 0x148c41488570c7e 0x20c42d88510112) (w 0xc1a066c05d0182 0x22431187c90bf2 0x37aa06ec0730cd2 0x188c06e860f050e)) (q (w 0xb5c039866901c2 0x14541b084ee81bb 0xf642a5811d09b6 0x1da42ca8591109e) (w 0x16a42dc80dd0ac6 0x12d45c1810117f2 0x33440a866905ae 0x216c03985230bc6))) (q (q (w 0x336060808300ba 0x2a5408484b501b9 0x216c06681fb102a 0x33602e80730106) (w 0x6fc171803301e5 0xbec149828b167e 0x18fc0fd800b141a 0x216c044885701c2)) (q (w 0x33402e82250106 0x1da454a83848067 0x34c53782a9027e 0x89401988150cd2) (w 0x17442d852301c2 0x304066808300e6 0xa4c0058a0c8067 0x2c17d405d8502))))) (q (q (q (q (w 0x7bc5ad40738c5e 0x20c0f282628107 0x30605382688113 0x5d2066c1330785) (w 0x37602782110266 0x4263228cc70c95 0x194a085c13309e1 0x17ac062412b878e)) (q (w 0x8ec00f8aa8818b 0x36c42e401f9272 0xefc0998772827f 0x84c1d241738b92) (w 0x42e19c810a82eb 0x16520c3c2090f89 0x108c430418f83da 0x15402581c48357))) (q (q (w 0x12e07080f912fa 0x294a0ddc56d0ea9 0x9ea0e2c86114ee 0x8e19c83710046) (w 0x75614682950d95 0x67207fc04f01fd 0x384167419d81c2 0x786070867c83b3)) (q (w 0xa9a0f6c0e1134d 0x38436c41ef81c2 0x82e070896c8413 0x277a10ac0e1135d) (w 0x384505421d81c2 0x98e07082e2848b 0xd52137c0e105a5 0x384152427581c2)))) (q (q (q (w 0x9e6070827884f7 0x45a0a2c0e10289 0x384048411781c2 0x6de07081b68123) (w 0xa0a0d4c0e10351 0x76418840e181c2 0x7bc370819c83b3 0x4540ec4187830e)) (q (w 0x42a0ecc1e101f2 0x259c2aa410b8a96 0x21546a9888883df 0x75e15e81d68503) (w 0xa0e45180d70f99 0xa4e43684e9075d 0x358a14dc5fb05c1 0x4540ce88470176))) (q (q (w 0xb5411f8209061a 0x81c06e88468547 0x41c22f823f0546 0x15ac2538a528547) (w 0xa4c151887a854b 0x6e2151c7991046 0x138c709820701ba 0xa9e2f2814f041e)) (q (w 0x6040bb81e9072d 0x26d2154c51f0536 0x8dc11d82210242 0x26443482a90c36) (w 0xaa6236846513ba 0x211406d885d0062 0x17ec30a886d1122 0xab644e8887114a))))))) (q (q (q (q (q (q (w 0x122c05dc0bb0339 0x211c18683391ac6 0x149c1048e1304b2 0xb542f2810709c6) (w 0xddc10f85a484b3 0x227412c81bf0536 0xff445285fb08be 0x11c4086887b10da)) (q (w 0x2114448846513ba 0x185406d885d08da 0x229443682a509f2 0xa0c15182ad113a) (w 0x36a086c7991046 0xa4400f40db8c2a 0x11b4232801f8132 0x1e6444880db10ba))) (q (q (w 0xa0c152810d0506 0x43643688a5113a 0x217212cc8691025 0x21b43cc80db13fa) (w 0x281206dc283021a 0x43625288b3105e 0x10c20a8c2dd02a1 0x27fc09f429b8b52)) (q (w 0x143a09fc86d1146 0xa8e41180db0cd2 0x19a42a183f102a1 0xff456d882301b6) (w 0x21b4151885d0132 0x4fc43d84b50f32 0x221c02380db0f32 0xd04197413f90da)))) (q (q (q (w 0x7b419f813c82a3 0x1f041b242a38b52 0x12d45fc811b191e 0x21ec16e81070cd2) (w 0xa0c06b885d08d2 0x4fc27c882308be 0xac6c5411b81b6 0xff408d8904827f)) (q (w 0x46e43680d710ba 0x1d2141c2930f31 0x53c1a6407586ca 0x6c40f6429389c6) (w 0x323c03383b11326 0x1543e9807d1056 0xd944238179009a 0xba407580bd0eee))) (q (q (w 0x117c04c80af0bc6 0x944eb80fb096a 0x92033c87b10da 0x4cc423407d9a6a) (w 0x149c1ae835309e2 0xce46888d6c817b 0x152c05e884715f2 0x1ddc2938dbf00fa)) (q (w 0x21b404c80af01d6 0x1ddc1fb853f05da 0x26403380af01d6 0x944eb84b508be) (w 0xa0c06d887b10da 0x35c42e811b0f32 0x251c377861e80cf 0x11e40dc407d8bf6))))) (q (q (q (q (w 0xbe40fa8538817b 0x764103820881af 0x4540ce40db83c2 0x4ce536819c8237) (w 0x17e2ac855b00bd 0xe2a0bcc49304e9 0x34cc01241b18cd2 0x20541e2885e83b3)) (q (w 0x177c1df821303a2 0x7443d3885e83c3 0x185a0f6c3bf0426 0x16bc53e862307a6) (w 0x20544a885ef0b52 0x5d2109c5df00fe 0x186465e41758bbe 0x5d2141c067102e))) (q (q (w 0x99428641758886 0x110c03f881b0ce2 0x6600c886e855b 0x19c00c802503c1) (w 0x124c240822c83c3 0xaee03382b18882 0x110415d89651495 0x1aa0f0c06703c2)) (q (w 0x3215fc07f042e 0xe442ed8de31c32 0x20542e3866d057e 0x940f0885f10a6) (w 0x7861ad80670032 0x19a15fc3ed06c5 0x13ac1e442c583a2 0xaee15d82c48593)))) (q (q (q (w 0x102c116ca130459 0xb2624882c8859f 0xb1415d8067059e 0x7b410b83908577) (w 0x9442f807f00d6 0xaec42980670032 0x7b60338019004a 0x24211ec23d0e21)) (q (w 0x197c11e800d0c6a 0x7b407782170722 0x217c03f806b10a6 0x6401282bb03c2) (w 0xaec42f832300ce 0x360338019004a 0x6401281d110b5 0x227a035c067001a))) (q (q (w 0x1ac012885b0562 0x360338019001a 0x3403380c901b1 0x66231850a801b) (w 0x83402580510269 0x12e02581b880d7 0x6e2035c06b0371 0x199c122404f809e)) (q (w 0xddc0b1861c8123 0x126c15584bf0a16 0x36613280908193 0x8b209ac15304b5) (w 0xb1422086150592 0x1e120a9c067001a 0x13a443f40918122 0x1074431416390c2)))))) (q (q (q (q (q (w 0x786140887283a3 0x11a416a81b703a5 0x54c428800d077e 0x8a409a41b780ce) (w 0x177c16a8215032a 0x23ec088876b050e 0x205c04c8619036e 0x19c03f886310a2)) (q (w 0x31c2088c153001a 0x4d623584bf06de 0x84a0caccc110a9 0x9940ca88610a62) (w 0x19c274807f102a 0x6560888153001a 0x17ec2368cd91465 0xc1408a8132836f))) (q (q (w 0x3742dc85c1040e 0x1d6410c80db02e6 0xaa420940dd85aa 0x4ce1fe85fb0062) (w 0x21fc06c84991169 0x206432b80dd0266 0x21cc418887510a6 0x19c03f8111032a)) (q (w 0x24206cc153001a 0x1d6c1f284c50932 0x11a433381df043a 0x54c3c58cc10f3a) (w 0x19c13f800d0f1a 0x24606c878f0f0a 0x36604680ff0371 0x34048861517ba)))) (q (q (q (w 0x24414880ef141a 0x42c0ec40dd801a 0x42e03383bf0eb2 0x11b42fd8031003d) (w 0x2a7200fc9d708ca 0x2aa449c4031911e 0xc4097846508da 0x42c0fd851f05ce)) (q (w 0x275c2368465003e 0x21d4429865707fa 0x7440f080dd1062 0x54c30a806700fe) (w 0xc600680910522 0x3206ec1530f15 0x1e3c06e80670c56 0x2b1a018c0910062))) (q (q (w 0xd6a048c4990982 0xc443c86db0062 0xc60a9800d0c2a 0x1fc5eb84990389) (w 0x2ddc1b640dd8886 0x19c4221837b01ba 0x340338815020e 0x19a06ec03102a6)) (q (w 0xc2083c03102ea 0x264099410b8506 0x4444a288268223 0xab43d48811103a) (w 0x41c06e800d0bbe 0x376085803100ce 0x3742ef81df1179 0x218206ec03100ce))))) (q (q (q (q (w 0x1724479410b9292 0x14fc5d8876a8223 0x1d4a097c29105ca 0x17b409784d10046) (w 0x15942e485310bbe 0x41c0fd88650a3e 0x37400680310886 0xd9a097c06700fe)) (q (w 0x12bc1b1833116f6 0x1dbc099c3f70a7e 0x3ec22f855f14b6 0x21544eb80990a62) (w 0x19c221815300fe 0x3406e81070062 0x5d6172853e82e7 0x1da41fb80230371))) (q (q (w 0x147c22181b50a62 0x1dc2011c1fb0aca 0x117c2af801f02ea 0x5cc01189d70132) (w 0x340838153025e 0xc4033844301ba 0x14c4099877a803f 0x1fc07d832914b6)) (q (w 0x26422f855f0886 0x54c00f810b13ae 0x19c06e800d020e 0x26c40db401f8062) (w 0xb0416185fb0f0e 0x9fc4a382231842 0x44414882ed0f16 0x374221801f0f1a)))) (q (q (q (w 0xc40a9800d00ce 0x296c2988132803f 0x41c2af87750886 0x1fc4ae845f01f6) (w 0x216c1ad82910132 0x34018801f02a6 0x3600f879700ce 0x235a00fc1c11025)) (q (w 0x113c20340238346 0x49435884e10b4a 0x15ac25186448063 0x7a46188b0a80cf) (w 0x206c035876e80ff 0x376306888880d7 0x41e006807102d1 0x42e19985470a15))) (q (q (w 0x4464378c2d102d 0x4be1ee8da30475 0x20a2099c1b3102d 0x18bc07a41538e5e) (w 0x5ce3678b3f0d5a 0x3436286290475 0x6561c0885e82eb 0x68e31e881f0475)) (q (w 0xfe280803f0a05 0x4ac11b85a1043e 0x4ce099886e8367 0x1a0a0bac02302e9) (w 0x5d20dac29513aa 0x161c01f41758aca 0x16841af864303d6 0x1b0469e89b4836f)))))))) (q (q (q (q (q (q (q (w 0x8a4103811a838b 0x8fc16a825b061a 0x17c433f8a048237 0x8da0e8c3331842) (w 0xaf43a241d38b6a 0x5ee4fd817b073e 0x335429c839f0579 0xa441e0894702de)) (q (w 0x7660a7826c82df 0x57a04ec09d10e5 0x262fd8afd0012 0x77e29e8cc310e9) (w 0x7864fd86ef0a15 0x21f20f6c06f10dd 0x1c403742078d46 0xa542de81d2841b))) (q (q (w 0x79433f82f68427 0x2acc5028934842b 0x2d2c60d82010b2e 0x1b5436886cf0252) (w 0x1ecc11842198d8e 0x286050864b0b1e 0x28410ec56306b1 0xdcc1f08a0510ca)) (q (w 0xea050c6d10432 0xd2410284c7015a 0x2acc0318b4b028e 0x1a5c35e86ff09c2) (w 0x1ae435d83e507c2 0x23c09280310d62 0x8d411b86cd0036 0x180c033821f0c7a)))) (q (q (q (w 0x4ac10e88648037 0x165a00dc0a10036 0x272018c12901ca 0x4cc431403b86b2) (w 0xd7200dc01b00c7 0x18fc4328359143a 0x165a00dc01b037e 0xf940c7409d9566)) (q (w 0x1b9c14c82368143 0x2c2c49a870b0b3a 0x2ba072c1810626 0x6a443841338982) (w 0x205c00d886f10ca 0x26cc1f285c48037 0xd6406e414783fe 0x2ad42c741818ac6))) (q (q (w 0x35f4368812902d6 0xf84695858e8253 0x3bc00681810252 0x6062b1803a82d7) (w 0x21440c7c0bd10c5 0x7b60f6885283ff 0x7b4431871b005d 0xedc498421990de)) (q (w 0x8645e884a906e6 0x7b210cc499001a 0x86408441ed831e 0x60405780e901d6) (w 0x5ac08986d10e66 0xee0b5803a8303 0x7b210ccb4f03d9 0x1b3c344821901d6))))) (q (q (q (q (w 0x23c01d85631afa 0x5ac0c08099012a 0x1dac04282748077 0x218a042ccb50926) (w 0x64c1c8416b84de 0xbb45ee81ff081a 0x3401d818190de 0x7b616f81b88327)) (q (w 0x1744137808510c5 0x23443880330c0e 0x21944378193010b 0xe0a01dc00d0076) (w 0x16544478b0b1ad6 0x2dcc2b681a50586 0x604006419383d6 0x64c432886f010a))) (q (q (w 0x6e006801b0076 0x21aa01dc049102d 0x205200dc8670036 0x8fc15340858092) (w 0x21940d2c8170303 0x7b442841eb8c7e 0x7ae43281eb1916 0x146c21e804f02f9)) (q (w 0x1c2413841ff891a 0x3ac084876b0932 0xd3c2b188ad03ba 0x41437582931c26) (w 0x53c04c863f09c6 0x146c0ff88510bca 0x7ac031886310ca 0x426437882d0036)))) (q (q (q (w 0x138c0828be506c5 0x21c4019851b088e 0x21944378109001a 0x81a00dc82d0036) (w 0x15dc2044105817a 0x7b4239410997ca 0x1d6223807483bb 0x6c15b81dd01b9)) (q (w 0x3ac037401b801a 0x154052818683d7 0x33a0c3c0f70372 0x24e411d832b023a) (w 0x1440c388510132 0xa3c0cf81f50ed6 0x33e023863f034a 0x34019810f02d5))) (q (q (w 0x205c435828f03ee 0x11c06788710352 0x6e00680dd0036 0x8fc0708dbf0339) (w 0x772067c14f041e 0x6e00680dd0036 0x1372070c3f3057d 0x67e230829900ce)) (q (w 0x6960068523045d 0x22e411b82f1015d 0xdd425485850b46 0x1c74392803106e6) (w 0x148c0fd81930d9e 0x34089855f10ce 0x10c02081488327 0x148c0b0815b0c4e)))))) (q (q (q (q (q (w 0x47c0bb800d03e6 0x7f41f280788293 0x21a03cc04501da 0x23ec3b582b30926) (w 0x14c03c417790a2 0x21c07c876b01aa 0x234159849300a7 0x18c40b885102ee)) (q (w 0x3406e80470076 0x10543a940798036 0x67a0bbc11d0b9e 0x8ec2ce821f0736) (w 0x26411c89d313d2 0x52403c8177033f 0x20b400d80630076 0x3406e804710ce))) (q (q (w 0x1040d2886a80f3 0x614168808f0d12 0x20b443380ef17ba 0x36540c9886a8293) (w 0x218c05e88510132 0x20b400d80790292 0x1e600680dd008e 0x8ac02280870ed5)) (q (w 0xcc50680b5050e 0x526077800d10e2 0x8ac119808708fd 0x3bc5068149050e) (w 0x3429188710066 0xb40b4886b02d6 0x3402388710066 0x3406e801b00f2)))) (q (q (q (w 0x3842008278805b 0x15402688e50fa6 0x11e07e84eb0372 0x227c2398c1b0ef2) (w 0xb4412886f0942 0x81c05e847280ab 0xb4006886f00aa 0x3bc1b7815880ab)) (q (w 0x15408280798942 0x11cc44a88490036 0x156006802d10de 0x2e1c120849f0f65) (w 0x169c5498c1b0462 0xb443788490ef2 0x41600d800d0a46 0x227c0168473008e))) (q (q (w 0xe2a0a4c02d104a 0x524103866911a2 0x344378473104a 0x5260168055114e) (w 0x414506828702a1 0x5240778055114e 0x6c06e802d08e6 0x6e016889f001a)) (q (w 0x229c00d8075040d 0xb4437847300aa 0x5d40d9401b801a 0xb62b2800d0a3a) (w 0x1b7433f80370695 0x7e41f083db01ca 0x3428e8175005a 0x444438402d90ce))))) (q (q (q (q (w 0x78c12e890a80ab 0x1cc4186833707ca 0xb5407c81b90ed6 0x23424982b30096) (w 0x3401d851d005a 0x6c11f85d1105a 0xea025c055102e 0x21441c88099005a)) (q (w 0x34416804b0066 0x2a6c042402d8036 0x1c401983910942 0x3400d802d004a) (w 0x1dac0fe8d60805b 0x159424982b3010e 0x41c40b88710076 0xb4006801b00e2))) (q (q (w 0x55c0a682368077 0x7466780b50b42 0x2642b2800d0a42 0xf840a6401d8242) (w 0x148409581e903f2 0x12fc519404b8aca 0x12c11b80df0b3a 0x5d40cf8121003a)) (q (w 0x54c29088510132 0x219a00ec217001a 0x7402440298052 0xcc01483d70722) (w 0x3401685210076 0x2bbc06b401d8036 0x5e40c58186805b 0x3403881470ed6)))) (q (q (q (w 0x3bc5ee808d10d6 0xa140068071009e 0x214201dc00d00e2 0xed4283404b9916) (w 0x9425086370286 0xec0a980ef0096 0xa400d801d001a 0x3340dc403b801a)) (q (w 0x174465a876b00a2 0x3403888710c0e 0x34038886b0a3a 0x15601983908097) (w 0x6c006803b0096 0xf84094403b803a 0x159450688ed051e 0x21ac006852103f6))) (q (q (w 0xa40778abd00f2 0x3c416404b801a 0x6c006804b001f 0x1512025c03b003a) (w 0xa2459f81cb144a 0x283417d8287051e 0x1744249886b03f6 0x179c014805500e2)) (q (w 0x148407782ed0976 0x7401d804b001a 0x1c40ca401d8036 0xee32480630006) (w 0x15c40a086e90541 0xec006404b8a42 0x31d42b7834a8077 0x413385a1007e))))))) (q (q (q (q (q (q (w 0x1b1c35f86cf0e0e 0x1412000c8670226 0x1a2401ac037006a 0x46dc85a10442) (w 0x219c36786870d62 0x33d405840018226 0x16841108123006a 0xa3c07582370476)) (q (w 0x1caa000c001190e 0xeec3db84a90e06 0x192c2cc86010a02 0xd62b882c30c8e) (w 0x13c21e821102f9 0x343248851091a 0x23c5a78688807f 0x7ac01680af012a))) (q (q (w 0xec01f807100de 0xb600686490052 0xd417d807103d5 0xec01681990586) (w 0x2016c00d0c92 0xb40018099006a 0x7401d800d0c92 0x147402d40018036)) (q (w 0x600d800d0002 0xc2007c00f0019 0x15944a688ed0732 0x21aa016c52103f6) (w 0x157c324802d041a 0x365408986cf0e3a 0x3401d804b0052 0x2f140f581588063)))) (q (q (q (w 0x1234018808d011e 0x192401d800f0052 0xb44354031801a 0x36542af86cf0e3a) (w 0xc400180990d42 0x402580290c92 0x6c00e800f0076 0x31c2c94001801a)) (q (w 0x60c1b284d3035e 0x21c4481824f0cc2 0x1c42e8871b087a 0x400680550c92) (w 0x85c1ad4001803a 0x3e00d800110de 0x18dc0a183b5113d 0x2254424800f01de))) (q (q (w 0x6c000886f0942 0x21f2007c0010e0a 0x2fc19d401d817a 0x19d4014c43d070e) (w 0x217a018c0fb005b 0x1c14000800f003a 0x29407f400f8002 0xd6019801d8372)) (q (w 0x4006800f114e 0xfe03a887c8077 0x124410589710e75 0xa1c329808704e6) (w 0x3f444a88491026 0x340198447104a 0x26d468b84348097 0x8c2d1804309fe))))) (q (q (q (q (w 0x8e40b0815b07c2 0x1b1409786270476 0x2254424804b023e 0x1de443484f90d3e) (w 0x97a025c00d11f6 0x56c2a58335023a 0x30c0f4859109be 0xd6c02581410ad2)) (q (w 0x3427c80330d3e 0x7f41f280768097 0x6e202ac04501da 0x384105805b95ae) (w 0x19413980550ef2 0xc9c34486990d9e 0x23c04a88951092 0x1341e1405581f2))) (q (q (w 0x1f840dc85a7023a 0x18e27c869f1776 0x2774265839f0b2d 0x584056802b1566) (w 0xb3402a811f03e6 0x23c4da8729112a 0x18202ac849012a 0x15a40f481cd0142)) (q (w 0xd6c16680550282 0xc9c34c86ed058e 0x2094025844700c6 0x13e4019869f1092) (w 0x21bc00d803b114e 0x12e000800d001e 0x22545778a0d113d 0x79466e810e80ab)))) (q (q (q (w 0x23c34480550282 0x3bc5dd82d1015e 0x13e434f88490096 0x4006801b0076) (w 0x3c4538033007e 0x36a000c00d0002 0x179c3398817047e 0x18fc25d8615001f)) (q (w 0x262a00dc001001a 0x22cc49a81a704ee 0x4cc529403b953e 0xec502856d0af6) (w 0x3e007800c807f 0x35ca025c33304c1 0x86c50289dd17fe 0x123c5f4868300ce))) (q (q (w 0x22cc02580950bf6 0x12ec0ef831b0942 0x12841d0843a80ab 0x39c00c81da80c3) (w 0x22cc247805500c2 0x77c250831b1986 0x17ec25d801b17d2 0x2fa441640198002)) (q (w 0x641768223004e 0x7b401940198002 0x3400c886510e2 0xd6c0c8806a80ab) (w 0x13a4440883510aa 0x33c09683a680c7 0x1540f6806280cb 0xcc43040638002)))))) (q (q (q (q (q (w 0x154274806300cf 0x80a031c00d0032 0x88c41a806b84aa 0x13c009406f85da) (w 0xd8a009c20f029e 0x1ba03bc109088e 0x2cfc6b9811d0026 0x43c0d081c303c6)) (q (w 0xa44077899d0446 0x6402a806305da 0x84460240138002 0x214202ac54b0033) (w 0xd443840638132 0x34000801b0c2a 0x88c41680268037 0x47402a403585da))) (q (q (w 0x19c6b989fb00ab 0x70c01a8b3f001a 0x2674111810f0342 0xbb414880ef1aa6) (w 0x251a00dc0010036 0x26d41be81d508c6 0x123c02580950e52 0x1284013836f1166)) (q (w 0x2fa46ba81df0636 0x1be25d85fb05de 0x2da050c46b0c11 0x100c2fe845306de) (w 0xddc04e40a58936 0x1b4c10080a1014a 0x1b4436786870d4e 0x30346838236813b)))) (q (q (q (w 0xccc28e84c307ea 0x33d205ac569001a 0x168413380b10116 0x130446c8c0d0a06) (w 0x14742b48dd101da 0x440dc40b7801a 0x2e405b836f136a 0xb3436f89dd0d4a)) (q (w 0x3428e85691ba2 0xccc076809d0056 0x34057851d059a 0x15341f0858e8023) (w 0xb3404e85690022 0x3b400683330a3a 0x4009801b015e 0x3682008c001036a))) (q (q (w 0x25a405983470b3e 0x3428e83150e52 0x10ea05bc08f012a 0x2fe01584bf026a) (w 0x28a4394819718e1 0x23c04a851d1ba2 0x1892063c00d0056 0x15a404e8377052a)) (q (w 0xac05f850b018e 0x4404a80b701da 0x6c28e82cd0002 0x6c5f5800d0026) (w 0x45405d401186b6 0x6e4186814b1ac6 0xa1c2f180f90236 0x226416a823f08be))))) (q (q (q (q (w 0x441118af515da 0x4c00d806f0c2a 0x88c03540118002 0xc842d2406b85da) (w 0x87c2ff806b063e 0x43c0d081c3167e 0xa44077899d0446 0x6c037801105da)) (q (w 0xa2008c0010026 0x218c43886690202 0xcc438401380ce 0x205c009840d0037) (w 0x185405e800e80d7 0x44006806b0c7e 0x5c058400f8002 0x6fc2c08358802f))) (q (q (w 0x294c2fb804b0766 0x11940dd846d153e 0x1ac19982130c7e 0x276432882d001a) (w 0x274c20b854d06f1 0x214400b809d1316 0x1ac0008213001e 0x3e1ad800d0022)) (q (w 0xa6c1b583d106c5 0x121c21e859314b6 0x218c60e8850802f 0x27604680990022) (w 0x99c092400f801e 0x168438082390d66 0xe8401b883b0696 0x308410981d10096)))) (q (q (q (w 0x34035800d0a3a 0x63c031403786b6 0x3c0008011006e 0x4e0098816801f) (w 0xde43981811031 0x1ad409280150161 0x168c2a68cdf13ba 0x84c11b823b19aa)) (q (w 0x53c2f2811a802b 0x5405e828710aa 0xc1098333021a 0x54a00ac0f9001a) (w 0x1d4200ac015017a 0xdc00a80fb005a 0x3430a85e70c7e 0x21fc0328032802b))) (q (q (w 0xb600688731032 0xb400180bd00cd 0x561ad800d002a 0x5a01bc63f006d) (w 0x342f3803101f2 0x60440a40178c7e 0x18fc01b801710aa 0x5404c808d0c2a)) (q (w 0x5e0008011001e 0x5c0338c1d0059 0x5404c808d001a 0x560008011001e) (w 0x20ec2d082670041 0x163435a87290da2 0x34146e889dd06fa 0xed42b286830ae6))))))))) (q (q (q (q (q (q (q (w 0x73c2fd851d1842 0x7200bc35b001a 0xef4033801d8c2a 0x541ad800d002e) (w 0xba007c001001e 0x2c7c00ac45f0932 0x215c0d8889915ea 0x21d408088670006)) (q (w 0x4006800f103a 0x1ca4292400f8022 0x26404d81a2802f 0x153438f821b08de) (w 0x251c66a86950d06 0x88c14885fb0382 0x15411d402185da 0xa4460e808d1a66))) (q (q (w 0xb6006800300ce 0x13ac07b80590485 0x38403b80570802 0xba404080510682) (w 0x19ec3b6820f0066 0x84016887310fe 0x2ec417686150bce 0x9aa010c291001a)) (q (w 0x147417682230ae6 0x23460e402d801a 0x84c0db8236806f 0x88c1488d330226) (w 0x364006851d05da 0x8630a8021005a 0xa444a3845f1789 0xc42d8055811a)))) (q (q (q (w 0x63202bc021001a 0x44c10986d10e4e 0xbb4111800300ae 0x251c66a839f0382) (w 0x8443c800d0522 0x19c03a88a080af 0x21e402cc00d0006 0x44007802100ae)) (q (w 0xdc03340218002 0x15e010809c806f 0x84c43381c10345 0x2142032c2910136) (w 0xbb430a85e70062 0x84032800d0c7e 0x218c000800f00ae 0x21c2007c0210022))) (q (q (w 0x3c431801b00ea 0x3e00680110042 0x7ec17e80e90051 0xbb4148886b0cea) (w 0x3431f86150bce 0x8624380ca8023 0x3c008843d06b6 0x7ec18c40118002)) (q (w 0x7041fd84cf0a46 0x11b410988670226 0x3404c872f0726 0x205a014c8510522) (w 0x3c0088029052e 0x218a008c00d0002 0xc61ad8029806a 0x205c47d80470ed5))))) (q (q (q (q (w 0xfa01ac02910c6 0x148c199821310ce 0xea01fc00d0bf6 0x152c157403b940a) (w 0x35cc4fd845f023a 0x34146b240478a16 0x242b6804114a6 0x218c19a80470076)) (q (w 0x1a0c2918867105a 0x23c01885fb001a 0xa401a808d012a 0x54c013835a8013) (w 0x18c01f402990ce 0x219c43180270052 0x4007800902a6 0xa4400f40098022))) (q (q (w 0x15410983fa8023 0x251c5b881c1073e 0x7e2fd835b0522 0x13f434480430389) (w 0x1b443658c210e1a 0xccc291804b0d9e 0x17ec34188690022 0x341438b4027801a)) (q (w 0x15b42bd84a7008a 0x434013882f00fe 0x148c43483330022 0x9e2fd800d0d06) (w 0x8cc0f48d211615 0xecc4a3898b06ee 0x11c1b1845f021a 0x15419a8477178a)))) (q (q (q (w 0x1a0c013808d0b26 0x342fd801f0a46 0x283c09e401f8976 0xa61d384e30a4e) (w 0xd942918ae1106a 0xcd423b85d51082 0x7e00f843d001a 0x2bd458f81010029)) (q (w 0x4200ac01f0446 0x1f2008c8690426 0x3142d1821b19be 0x7041cf801102f6) (w 0x214148894716e2 0x215c0a984bb0bf6 0x5ba008c00d0006 0xa440168a0d015a))) (q (q (w 0x89a00fc00d0a46 0x138c29380f503fa 0x69c0208bbb0bca 0x2a7c35589b514ee) (w 0x43450286870d96 0x148c00188570976 0xed40eb8204805b 0x142c4fd81e10a9a)) (q (w 0xa9400184bb043e 0x34146804031801a 0xb403f856d0082 0x23c00f8031021a) (w 0x54c25d8027012a 0x1a0c291800310ae 0x5400882a50bf6 0x8cc23e4011801a)))))) (q (q (q (q (q (w 0x1aac4da8cd51776 0x148c34386cb06ee 0x3415285fb0d06 0x5600f808f012a) (w 0x1fc2b68041002d 0x2200ac10d002a 0x46000800f0022 0x184247821b01cd)) (q (w 0xc6c66184a100de 0x5200bc8790bf6 0x1a0c2918335008e 0xeac42982a50bf6) (w 0x30f40ef801f011a 0x5c0ef8027001a 0x161c43b4015987a 0x27ec015843b068a))) (q (q (w 0x12c01d836f015a 0x330c25080791a5e 0x77c00a82ab0636 0xa942fd86830a46) (w 0x440068c3d002e 0x2600780010012 0x340048099006d 0x21c41d380328023)) (q (w 0x168408e850310ca 0x8ec0b981cb038e 0x157c50683df046e 0x84c25d88670522) (w 0x5600685230666 0x4c20680330a2d 0x240008011002a 0x3c006886b0976)))) (q (q (q (w 0xe9c16c88648023 0x153423185a10442 0x257411b811d0242 0x8ec109833303a6) (w 0x34291882d10ce 0x36fc10480528027 0x168408c40158a4e 0x59c2a48503012e)) (q (w 0x33a400a886512ce 0x219c22f846b08c6 0xcd407c8523105a 0x219200ac00d10e2) (w 0x153408e83a703de 0x188431281e70bfa 0x205c4168867002a 0x11c0478095134a))) (q (q (w 0xcd42918013011a 0x16743414013801a 0x4e00980158bd6 0x12e43a981451691) (w 0x384043840100d2 0x3e4438876b088e 0xa1c40b88fb002f 0x8cc4278016803f)) (q (w 0x205c0098287003e 0x344358523134a 0x1a1c07188648027 0x13c40aa86f50a4e) (w 0x474090832b065a 0x142c20b854b0a9a 0x6ac04c81bd13a6 0x54009803310c2))))) (q (q (q (q (w 0x219c008886310d6 0x3c0008615001a 0x2402c80118012 0x19c21e80208027) (w 0x3400480110006 0xcf43d940138026 0x168c110868b1186 0x74c4ae823705ce)) (q (w 0xa44006852310d2 0x3bc044401783f6 0xbb442088790392 0x4c00780010c2a) (w 0x58a00fc88d06b6 0x5ca010c00d0066 0x2b4023815f038e 0x20c419a8017011a))) (q (q (w 0x1a6c50683df134a 0x54291829103f6 0x4400480130042 0x4007801f001a) (w 0x2340238966802f 0x66c0a08237000e 0x47409083a710e6 0x1140fe884f02be)) (q (w 0x20c400680150a46 0x38402d4007866a 0x183c1148da6804f 0x111c16e80270416) (w 0x3e4003876d005b 0x213c11980b0800f 0x3e4016876d008a 0x8443f8819000e)))) (q (q (q (w 0x1cfa003c00d0a46 0x3b43bd82cb0786 0x1c42680d10556 0x8ea018c021081a) (w 0x28409f40359b12 0x206c166852d0d16 0xd408e8121074e 0x9c0f1809106de)) (q (w 0x3a4223852305d2 0x204415580ed0eca 0x18542f3867b001a 0x12fc4614035801a) (w 0x189201bc23503ce 0x96406380bf0b0e 0xdc090801503d2 0x2d412c403b8556))) (q (q (w 0xfe155801512ba 0x21a020c96702bd 0x117c0df876f0412 0x544ae8259007e) (w 0x10201fc2ab01da 0x48400a85230076 0xee00682ab006e 0xec020c02d0edd)) (q (w 0x23404780ad008e 0xcd407680e9007e 0xaac01b811d074e 0x5c0038031006a) (w 0x240098021003e 0x2fac000800f0022 0x2941bb40358022 0x62405086a50c3a))))))) (q (q (q (q (q (q (w 0x16742d080c30da2 0x3429182cd002a 0xdf45598982806f 0x2e4202808a8077) (w 0xac01d86a90d16 0x1a3411c80b102ae 0x32201bc2cd006e 0x317401c843b093e)) (q (w 0x5840ae81e912ce 0x2540478233015a 0x1d940a8881a8073 0x5840e28da48077) (w 0x146201fc00d0a46 0x8e42d1803f0086 0x10201fc8690c4e 0xec01f811d074e))) (q (q (w 0x21a401b80ed01d2 0xe400682ab0a46 0xa1c01885230556 0x1c01a8015051a) (w 0x8400f800d002e 0x3c00880090026 0x1e0088beb0002 0x1dc40818447004d)) (q (w 0x2bac55c83e503c6 0x1c43a82231132 0x4400980210002 0x3400f85230012) (w 0x1e3cb8001801e 0xdc2004c0010f19 0xcd423b8365009e 0x34000841f087a)))) (q (q (q (w 0x3e000878f0422 0x7b401981d90f39 0x240078001041e 0x743c5400f801a) (w 0x340078791077a 0x3e00080090f2e 0x3c008c0250569 0x3e00680010012)) (q (w 0xd942ea83350051 0x107c007843d08ee 0x4e000878f001a 0x281403f8c9d0cfd) (w 0x1e1c2fd8c2104d6 0xd9400a85230f26 0x1e5c19a810b08ee 0x10f4007878d0022))) (q (q (w 0x1e443c7800d083e 0xba00bc0010026 0x2cfc25a80c304fa 0xcd408580150f26) (w 0x1e740098791087a 0x1e14148862f002e 0x443cb81ad01d2 0x1e3c20f8071001e)) (q (w 0x4e00680010f1a 0x5c3ce872d0361 0x43c7841f0026 0x16244e14013801a) (w 0x1b442b180a10822 0x1e1c152831b1986 0x35cc00a80130f26 0x148c1d5878b147e))))) (q (q (q (q (w 0x24008800f000e 0x1e1200bc00d0002 0x674179842b1b4e 0x4e41d682a30a96) (w 0x36fc36184ed027a 0x138c19a85d5074e 0x28fc00b879d0a4e 0xeac3c586150bca)) (q (w 0x4414f800f000e 0x5e00680010012 0x27c59f83470429 0x2440468d91008e) (w 0xa4433d81ad06be 0x179c17681fb0c5e 0x5430a84bb0f26 0x4c660879d053e))) (q (q (w 0x148c00b8791066a 0x241d5878b0022 0x4007800d000e 0xccc0468046802b) (w 0xeac3c583350022 0x3c00680070012 0xea41bb401d8002 0xdfc1f28b870ad2)) (q (w 0x7e3c38a8f0eb6 0x5407b802d0f09 0x33043ce83ab0f16 0x1e44166801d003e) (w 0x148c0048011002e 0x40078013000e 0x18fc1a14001801a 0x22aa003c0010976)))) (q (q (q (w 0x1cea004c0010572 0x3600082250d1e 0x304000813b0e75 0x3412b8a0d050e) (w 0x1e6c077889f044a 0x2aec1b4400d8002 0x2cc046803d123e 0x11dc21e8365015e)) (q (w 0x21f4437800b066a 0x36000879b001a 0x400685f51049 0x179c25d8342801b) (w 0x3e31f800105da 0x163a008c43d18a9 0x5fc2b18501171a 0x370c3b5861100a2))) (q (q (w 0x21ac28e800f10e2 0x9242a8400f80e2 0x218c007847502ca 0x16e42df84df0022) (w 0x254c2a5855b0ab2 0x84400c8b8f1806 0x1c4098840d066a 0x1a007c001001a)) (q (w 0x5b402f40078bce 0x35400480270b86 0x91c12e830919a6 0x19dc053863901f2) (w 0x59419a829d0926 0x1e00680070002 0x89405383cf04d1 0x3bc50682870002)))))) (q (q (q (q (q (w 0x9ec331841a8023 0x178c008847501a6 0x1c43883a3044a 0x1e34007840d10d6) (w 0x1e000800d00e2 0x218c38d800102e1 0x2a40068071000e 0x1b421440078002)) (q (w 0x29c15c891d0012 0x29c14d80010926 0x115a004c0010926 0x14c408b82530b7e) (w 0x1104004400f866a 0xf0a003c00d000e 0x21e2004c0010276 0x3c2006c00100f6))) (q (q (w 0x1ec43940118732 0xbfc18140138002 0x98a00ac00104ae 0xa2c48c8017837e) (w 0x2c02e8a0d024e 0x16b405380f30f0a 0x1c11280150f0e 0x1e7401580010f26)) (q (w 0x1e5c0f88cc1059a 0x400383a30f22 0x5605e878d0f1e 0x412b80a70605) (w 0x174093874e8033 0x205c0058c2116f2 0x2f4431882d10ca 0x16b443383a3000e)))) (q (q (q (w 0x5c59f401d8002 0x21c450680730516 0x205c00581fb00ba 0x64003886b003a) (w 0x89407985ad10ce 0x94200bc001014e 0x9a00eccc3165a 0x43c0f18a8901ee)) (q (w 0x6e409d8269050e 0x210400e88a10102 0x29c11283a3110a 0x4003800b0106) (w 0x2fa41e58b3e803b 0x1cc145831d106a 0x740fd8a0d0126 0x185425d84ab0cf6))) (q (q (w 0x2c04185ad0746 0x5400c8017000e 0x307443c401d8002 0x29c009857304d6) (w 0x1d240ad40138002 0xa1c1458269023a 0x340fd8a0d00e6 0x20c00e84ab0026)) (q (w 0x6411283a30016 0x40538007002e 0x6e40268008801b 0x2f440c89c50eca) (w 0x5400c85ad001a 0x148444240098002 0xe8c00c80090a46 0x2600080a90002))))) (q (q (q (q (w 0x1c30a829d001d 0x2422080010012 0x132c24e8010800f 0x2aa004cb2b098e) (w 0x4069400d81de 0x46000824c801f 0x892009c0010539 0x409d40158002)) (q (w 0x6600085d8802f 0x92a00ec0010745 0x4051401f8002 0x2e000800a8043) (w 0x4da013c00104ad 0x1c3c540018002 0xae033885c8053 0x216a00dc01b10d9))) (q (q (w 0x640dc402d800e 0x9e0138019802a 0x23b44a680230799 0x2c5068abd1afa) (w 0x1594013851f03f6 0x11a4004898a8047 0x42004cbd90bf6 0x2292008c0170042)) (q (w 0x9c00e888b0772 0x1e6200bc0070056 0x9c00e87910772 0x27b2010c86b0052) (w 0x2c00280830012 0x21ac0168025004e 0x14006887a800b 0x16435802d0042)))) (q (q (q (w 0x2600a80130021 0x21ac00280031139 0xcc44e4003805a 0x21ac0038003002e) (w 0x1600f80188007 0x2c4c1f140038006 0xc6437d854d06ee 0xa2c161853905b6)) (q (w 0xbec2b2802300ba 0x21b400d851f05fa 0x2144433882d10ca 0x2c00e80070f1a) (w 0x36013800303f6 0xc28f826b0045 0x215442e802b004e 0x7400388571052))) (q (w 0xa1c0044011801a 0xeac0058847141a 0x3401380030022 0x14841eb4003800a) (w 0x74003881b1046 0x124001c003004e 0xc0078000800f 0x5000e))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h75 h78 h79 h91 h100 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4041,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1203,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u85 Z1475 85),(R u78 Z2365 78),Z3319⟩,⟨(R u79 Z813 79),Z1641,(R (R Z2615 u59 59) u179 179),Z3644⟩,⟨(R u21 Z1050 21),(R u101 Z1890 101),(R Z2856 u120 120),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4075 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1245 57),Z2156,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z484 u14 14),(R Z4164 u120 120),(R Z484 u14 14),(R Z484 u14 14)⟩,Z1530,Z2388,Z3420⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),Z2656,Z3742⟩,⟨(R u21 Z1077 21),(R u101 Z1932 101),(R u57 Z2927 57),Z3982⟩⟩,⟨⟨⟨Z149,(R Z4095 u120 120),Z149,Z149⟩,Z1328,(R u100 Z2263 100),Z3227⟩,⟨(R u78 Z702 78),Z1557,Z2444,Z3501⟩,⟨Z943,(R u114 Z1758 114),(R u37 (R u21 Z2720 21) 37),Z3813⟩,⟨(R u21 Z1130 21),(R u37 Z1972 37),(R u121 Z2943 121),Z4004⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4123,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u91 Z1424 91),Z2330,Z3293⟩,⟨(R u79 (R u75 Z763 75) 79),(R u91 Z1592 91),(R Z2511 u50 50),Z3598⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1858 100),(R Z2803 u120 120),Z3900⟩,⟨Z1180,Z2025,(R u121 Z3036 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4046 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1214,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1501,Z2369,Z3325⟩,⟨Z823,Z1650,Z2627,Z3651⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2869,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2165,Z3187⟩,⟨Z505,Z1537,(R Z2404 u15 15),Z3449⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),(R u114 Z2677 114),Z3752⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z2931 121),Z3988⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4099,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1337,(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z710 78),(R (R Z1578 u15 15) u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩,⟨(R Z962 u27 27),(R Z1786 u36 36),(R u101 (R u85 Z2746 85) 101),Z3820⟩,⟨(R u21 Z1142 21),(R u101 Z1986 101),(R u121 (R u114 Z2974 114) 121),Z4008⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4128 u107 107),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1431,Z2341,Z3300⟩,⟨Z777,(R u91 (R u79 Z1598 79) 91),(R u114 Z2583 114),Z3604⟩,⟨Z1026,(R u100 Z1866 100),Z2813,Z3907⟩,⟨Z1189,(R Z2034 u36 36),Z3084,Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨⟨Z463,Z4156,Z463,Z463⟩,Z1513,(R u78 Z2373 78),Z3352⟩,⟨(R u21 (R u1 Z847 1) 21),Z1655,Z2641,Z3666⟩,⟨(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u64 64) u184 184),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1296,Z2169,Z3204⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1541,Z2416,Z3488⟩,⟨(R u114 Z924 114),(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z2687 100) 114),Z3756⟩,⟨(R u85 Z1106 85),Z1957,(R u121 Z2935 121),Z3992⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4114 u107 107),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u91 Z1369 91),(R u37 Z2290 37),Z3246⟩,⟨(R u78 Z720 78),Z1583,Z2475,Z3525⟩,⟨(R u91 Z980 91),(R (R Z1817 u67 67) u107 107),Z2769,Z3825⟩,⟨(R u85 Z1157 85),(R u101 Z1997 101),(R u121 Z2978 121),Z4012⟩⟩,⟨⟨⟨Z371,(R Z4132 u107 107),Z371,Z371⟩,(R Z1446 u76 76),(R Z2352 u14 14),Z3309⟩,⟨Z797,Z1609,(R u114 Z2590 114),Z3612⟩,⟨Z1039,(R u100 Z1870 100),Z2824,Z3912⟩,⟨Z1194,(R u100 Z2048 100),Z3101,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1233 u120 120),Z2145,Z3168⟩,⟨⟨Z475,Z4160,Z475,Z475⟩,(R Z1524 u14 14),Z2382,Z3384⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,Z2646,Z3690⟩,⟨(R u85 Z1069 85),(R u37 Z1908 37),(R u57 Z2923 57),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3208⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1545 78),(R u79 Z2428 79),Z3495⟩,⟨(R u114 Z928 114),(R u114 (R u100 Z1754 100) 114),Z2700,Z3773⟩,⟨(R u85 Z1111 85),(R u37 Z1961 37),(R u121 Z2939 121),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4119,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u91 (R u75 Z1375 75) 91),(R u101 Z2317 101),Z3261⟩,⟨(R u79 (R u75 Z756 75) 79),(R u79 Z1587 79),Z2485,Z3557⟩,⟨Z1005,(R u100 Z1852 100),(R u114 Z2796 114),Z3872⟩,⟨(R u85 Z1167 85),Z2011,(R u121 Z2982 121),Z4016⟩⟩,⟨⟨⟨(R Z379 u136 136),(R Z4137 u120 120),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u21 Z1455 21),Z2358,(R Z3315 u120 120)⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3637⟩,⟨(R u21 Z1045 21),(R u37 Z1879 37),Z2850,Z3916⟩,⟨Z1199,(R Z2061 u120 120),Z3105,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1205,(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R u85 Z1481 85),Z2366,Z3321⟩,⟨(R u78 Z817 78),Z1643,(R (R Z2616 u59 59) u179 179),Z3645⟩,⟨(R u21 Z1052 21),(R u101 Z1891 101),Z2860,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1256 u27 27),Z2159,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u78 Z502 78),Z4165,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u78 Z1532 78),Z2390,Z3441⟩,⟨Z900,(R u101 (R u65 Z1692 65) 101),Z2665,Z3746⟩,⟨(R u21 Z1078 21),(R u101 Z1933 101),(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨Z155,(R Z4096 u120 120),Z155,Z155⟩,Z1331,(R u100 Z2266 100),Z3231⟩,⟨(R u78 Z706 78),Z1562,Z2450,Z3505⟩,⟨Z946,Z1765,(R u101 (R u85 Z2736 85) 101),Z3814⟩,⟨(R u21 Z1131 21),(R u37 Z1974 37),(R u121 Z2944 121),Z4005⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u15 15),(R Z4124 u107 107),(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u91 Z1425 91),Z2332,Z3294⟩,⟨(R u79 Z765 79),(R u79 Z1595 79),(R u121 (R u114 Z2516 114) 121),Z3601⟩,⟨Z1016,(R u100 Z1861 100),Z2806,Z3901⟩,⟨Z1182,Z2026,(R u121 (R u91 Z3038 91) 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1216,(R (R Z2112 u73 73) u107 107),(R u121 Z3138 121)⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4153,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,Z1504,(R u78 Z2370 78),Z3327⟩,⟨Z830,Z1652,Z2630,Z3661⟩,⟨(R u85 Z1060 85),(R u101 Z1896 101),Z2875,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1288,Z2166,Z3198⟩,⟨(R (R Z509 u73 73) u76 76),(R u78 Z1538 78),(R Z2406 u15 15),Z3469⟩,⟨Z921,Z1712,(R u100 Z2681 100),Z3753⟩,⟨(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z2932 121),Z3989⟩⟩,⟨⟨⟨Z179,Z4100,Z179,Z179⟩,Z1338,(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z716 78),(R (R Z1579 u15 15) u27 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u91 Z967 91),(R Z1787 u36 36),Z2753,Z3821⟩,⟨(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z2975 121),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z4129 u107 107) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1433,Z2343,Z3302⟩,⟨Z794,(R u79 Z1599 79),(R u114 Z2586 114),Z3606⟩,⟨Z1036,(R u100 Z1867 100),Z2814,(R Z3908 u107 107)⟩,⟨Z1191,(R u100 Z2042 100),Z3091,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1225,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3155⟩,⟨⟨Z469,Z4157,Z469,Z469⟩,Z1515,(R u78 Z2374 78),Z3357⟩,⟨(R u21 (R u1 Z849 1) 21),Z1656,Z2642,Z3668⟩,⟨(R u85 Z1065 85),Z1905,(R (R Z2883 u64 64) u184 184),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,Z1305,Z2181,Z3205⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u78 Z1542 78),(R u79 Z2417 79),Z3489⟩,⟨(R u114 Z925 114),(R u100 Z1751 100),(R u114 Z2688 114),Z3757⟩,⟨(R u85 Z1107 85),Z1958,(R u121 Z2936 121),Z3995⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,(R u91 (R u75 Z1370 75) 91),(R Z2299 u173 173),Z3258⟩,⟨(R u78 Z721 78),(R u91 Z1584 91),Z2482,Z3545⟩,⟨(R Z985 u67 67),(R u100 Z1846 100),(R Z2775 u50 50),Z3854⟩,⟨(R u85 Z1158 85),(R u101 Z1998 101),(R u121 Z2979 121),Z4013⟩⟩,⟨⟨⟨Z373,Z4134,Z373,Z373⟩,Z1447,(R Z2353 u14 14),(R Z3311 u120 120)⟩,⟨(R (R Z799 u14 14) u15 15),Z1614,(R u114 Z2591 114),Z3613⟩,⟨Z1040,(R u37 Z1873 37),Z2829,Z3913⟩,⟨Z1195,(R u100 Z2050 100),Z3102,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1234 u120 120),Z2147,Z3178⟩,⟨⟨Z479,Z4161,Z479,Z479⟩,(R Z1525 u14 14),Z2383,Z3412⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),Z2647,Z3691⟩,⟨(R u85 Z1073 85),(R u37 Z1910 37),(R u57 Z2924 57),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R (R Z113 u11 11) u131 131),Z4092,(R (R Z113 u11 11) u131 131),(R (R Z113 u11 11) u131 131)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3209⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1546 78),Z2435,Z3496⟩,⟨(R u114 Z929 114),(R u114 Z1755 114),(R u37 (R u21 Z2710 21) 37),Z3774⟩,⟨(R u85 Z1112 85),(R u37 Z1969 37),(R u121 Z2940 121),Z3999⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z4120 u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u91 Z1389 91),(R u101 Z2320 101),Z3262⟩,⟨(R u79 (R u75 Z757 75) 79),Z1588,Z2486,Z3559⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1853 100),(R u114 Z2797 114),(R Z3895 u76 76)⟩,⟨(R u85 Z1168 85),Z2019,(R u121 Z3026 121),Z4017⟩⟩,⟨⟨⟨Z400,Z4138,Z400,Z400⟩,(R u21 Z1456 21),(R u78 Z2359 78),(R Z3316 u120 120)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2606,Z3639⟩,⟨(R u21 Z1046 21),(R u37 Z1885 37),Z2851,Z3917⟩,⟨Z1200,Z2064,(R u57 Z3106 57),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4044,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1206,(R u57 Z2080 57),Z3129⟩,⟨⟨Z405,(R Z4150 u120 120),Z405,Z405⟩,Z1496,Z2367,Z3322⟩,⟨(R u78 Z818 78),Z1647,(R (R Z2618 u59 59) u179 179),Z3647⟩,⟨(R u21 Z1053 21),(R u101 Z1892 101),Z2862,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2162,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u78 Z503 78),Z4166,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1533,Z2394,Z3446⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1698 65) 101),(R u114 Z2675 114),Z3747⟩,⟨(R u21 Z1080 21),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z3984⟩⟩,⟨⟨⟨Z158,Z4097,Z158,Z158⟩,Z1335,(R (R Z2272 u76 76) u107 107),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z707 78),(R (R Z1574 u15 15) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨(R Z957 u27 27),Z1782,(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨(R u21 Z1133 21),(R Z1983 u167 167),(R u121 Z2945 121),Z4006⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),(R Z4126 u107 107),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u91 Z1427 91),Z2335,Z3296⟩,⟨(R u79 (R u75 Z768 75) 79),(R u91 (R u79 Z1596 79) 91),(R u114 Z2579 114),Z3602⟩,⟨Z1019,(R u100 Z1864 100),Z2811,Z3903⟩,⟨Z1187,Z2031,(R u121 (R u91 Z3040 91) 121),(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1219,Z2117,(R u121 Z3143 121)⟩,⟨⟨Z459,(R Z4154 u120 120),Z459,Z459⟩,Z1507,(R u78 Z2371 78),Z3328⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,Z2636,Z3663⟩,⟨(R u85 Z1061 85),(R u101 Z1898 101),Z2878,(R (R Z3930 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4083 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1293,Z2167,Z3199⟩,⟨Z576,Z1539,Z2411,Z3473⟩,⟨(R u114 Z922 114),(R (R Z1735 u36 36) u50 50),Z2682,Z3754⟩,⟨(R u85 Z1103 85),(R u101 Z1939 101),(R u121 Z2933 121),Z3990⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4101,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1339,(R u37 Z2284 37),Z3239⟩,⟨(R u78 Z718 78),(R u91 Z1580 91),Z2464,Z3522⟩,⟨Z969,(R Z1788 u36 36),Z2767,Z3823⟩,⟨(R Z1154 u151 151),(R u101 Z1995 101),(R u121 Z2976 121),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4130 u107 107),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1435,Z2346,Z3303⟩,⟨Z795,Z1606,(R u114 Z2588 114),Z3608⟩,⟨Z1037,(R u100 Z1868 100),Z2815,Z3909⟩,⟨Z1192,(R u100 Z2044 100),Z3099,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1230 u120 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,Z1518,(R u78 Z2375 78),Z3359⟩,⟨(R u85 (R u65 Z862 65) 85),Z1657,Z2644,Z3670⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3206⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R u79 Z2418 79),Z3491⟩,⟨Z926,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z2689 100) 114),Z3765⟩,⟨(R u85 Z1108 85),(R u37 Z1959 37),(R u121 Z2937 121),Z3996⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4117,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u91 Z1372 91),(R u101 Z2304 101),Z3259⟩,⟨(R u78 Z723 78),(R u91 (R u79 Z1585 79) 91),Z2483,Z3546⟩,⟨Z989,(R u100 Z1848 100),(R Z2776 u50 50),Z3866⟩,⟨(R u85 Z1159 85),(R u101 Z2000 101),(R u121 (R u114 Z2980 114) 121),Z4014⟩⟩,⟨⟨⟨(R Z375 u136 136),Z4135,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1449 21),(R Z2354 u14 14),(R Z3312 u120 120)⟩,⟨(R (R Z801 u14 14) u15 15),Z1620,(R u114 Z2592 114),Z3632⟩,⟨Z1041,(R u37 Z1875 37),Z2830,(R Z3914 u120 120)⟩,⟨Z1196,Z2052,Z3103,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,Z2152,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z480 u14 14),(R Z4162 u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1527,Z2385,Z3417⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2652,Z3694⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R u57 Z2925 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,Z1316,(R u100 Z2260 100),Z3210⟩,⟨(R u79 (R u78 Z648 78) 79),Z1548,Z2437,Z3498⟩,⟨Z930,Z1756,(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨Z1128,(R u37 Z1970 37),(R u121 Z2941 121),Z4000⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4121,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u91 Z1421 91),Z2325,Z3263⟩,⟨(R u79 (R u75 Z761 75) 79),(R u79 Z1589 79),Z2487,Z3560⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1854 100),(R u114 Z2798 114),Z3898⟩,⟨(R u85 Z1170 85),Z2020,(R u121 Z3027 121),Z4019⟩⟩,⟨⟨⟨Z401,Z4139,Z401,Z401⟩,(R u21 Z1458 21),Z2361,Z3317⟩,⟨(R u79 Z811 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610,Z3641⟩,⟨(R u21 Z1048 21),(R u37 (R Z1888 u5 5) 37),Z2852,(R Z3920 u76 76)⟩,⟨Z1201,(R u57 Z2067 57),(R u57 Z3111 57),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4045,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1213,Z2086,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z411 1),Z4151,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1500,(R u78 Z2368 78),Z3323⟩,⟨(R u78 Z819 78),Z1649,(R (R Z2619 u59 59) u179 179),Z3649⟩,⟨(R u21 Z1057 21),(R u101 Z1894 101),Z2863,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1268 121),Z2164,Z3186⟩,⟨⟨(R u78 Z504 78),Z4167,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u78 Z1536 78),Z2399,Z3447⟩,⟨(R Z908 u50 50),(R u101 (R u65 Z1703 65) 101),(R u114 (R u100 Z2676 100) 114),Z3749⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z2930 121),Z3987⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4098,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1336,Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z709 78),(R (R Z1576 u15 15) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3517⟩,⟨(R Z958 u27 27),Z1785,(R u101 (R u85 Z2745 85) 101),Z3817⟩,⟨(R u21 Z1140 21),(R u101 Z1985 101),(R u121 Z2973 121),Z4007⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4127 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u91 Z1429 91),Z2340,Z3297⟩,⟨(R u79 Z774 79),(R u91 Z1597 91),(R u114 Z2580 114),Z3603⟩,⟨Z1022,(R u100 Z1865 100),Z2812,Z3905⟩,⟨Z1188,(R Z2033 u36 36),Z3052,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4049,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1220,Z2135,(R u121 Z3144 121)⟩,⟨⟨Z462,(R Z4155 u120 120),Z462,Z462⟩,Z1511,Z2372,Z3351⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,Z2639,Z3665⟩,⟨(R u85 Z1062 85),(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1294,Z2168,Z3200⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u78 Z1540 78),(R u79 Z2412 79),Z3475⟩,⟨Z923,(R u100 Z1749 100),(R u100 Z2683 100),Z3755⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2934 121),Z3991⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4102,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1340,(R u37 Z2287 37),Z3245⟩,⟨(R u78 Z719 78),(R u79 Z1582 79),Z2473,Z3524⟩,⟨(R u91 Z971 91),(R u100 Z1797 100),Z2768,Z3824⟩,⟨(R u85 Z1156 85),(R u101 Z1996 101),(R u121 (R u114 Z2977 114) 121),Z4011⟩⟩,⟨⟨⟨Z353,(R Z4131 u107 107),Z353,Z353⟩,Z1438,(R Z2351 u14 14),Z3306⟩,⟨Z796,Z1608,(R u114 Z2589 114),Z3610⟩,⟨Z1038,(R u100 Z1869 100),Z2823,Z3911⟩,⟨Z1193,Z2046,Z3100,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4069 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1231 u120 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3167⟩,⟨⟨Z474,Z4159,Z474,Z474⟩,(R Z1521 u14 14),Z2376,Z3382⟩,⟨(R u85 (R u65 Z868 65) 85),Z1658,Z2645,Z3689⟩,⟨(R u85 Z1068 85),(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184),(R (R Z3936 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3207⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1544,(R u79 Z2424 79),Z3493⟩,⟨(R u114 Z927 114),(R u100 Z1753 100),(R u100 Z2693 100),Z3769⟩,⟨(R u85 Z1109 85),(R u37 Z1960 37),(R u121 Z2938 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4118,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u91 (R u75 Z1373 75) 91),(R u101 Z2311 101),Z3260⟩,⟨(R u79 (R u75 Z751 75) 79),(R u91 Z1586 91),Z2484,Z3550⟩,⟨Z1001,(R u100 Z1849 100),(R Z2778 u50 50),Z3868⟩,⟨(R u85 Z1166 85),Z2009,(R u121 (R u114 Z2981 114) 121),Z4015⟩⟩,⟨⟨⟨(R Z378 u136 136),Z4136,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1452 21),Z2356,(R Z3314 u120 120)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2593 114),Z3635⟩,⟨(R u21 Z1044 21),(R u37 Z1876 37),Z2849,Z3915⟩,⟨Z1197,(R u100 Z2055 100),Z3104,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1242 57),Z2155,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z481 u14 14),(R Z4163 u120 120),(R Z481 u14 14),(R Z481 u14 14)⟩,(R u78 Z1529 78),Z2387,Z3418⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2654,Z3697⟩,⟨Z1076,(R u37 Z1913 37),(R u57 Z2926 57),Z3981⟩⟩,⟨⟨⟨Z146,Z4094,Z146,Z146⟩,Z1325,Z2261,Z3211⟩,⟨(R u78 Z654 78),Z1553,Z2439,Z3500⟩,⟨Z936,(R u114 Z1757 114),(R u37 (R u21 Z2719 21) 37),Z3811⟩,⟨Z1129,(R u37 Z1971 37),(R u121 Z2942 121),Z4003⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 Z1422 91),Z2329,Z3291⟩,⟨(R u79 (R u75 Z762 75) 79),(R u91 (R u79 Z1591 79) 91),Z2488,Z3561⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1855 100),Z2799,Z3899⟩,⟨(R u85 Z1171 85),Z2021,(R u121 (R u91 Z3029 91) 121),Z4020⟩⟩,⟨⟨⟨Z402,Z4140,Z402,Z402⟩,(R u21 Z1462 21),(R u78 Z2362 78),Z3318⟩,⟨(R u79 Z812 79),Z1635,Z2613,Z3642⟩,⟨(R u21 Z1049 21),(R u101 Z1889 101),(R Z2855 u120 120),(R Z3921 u76 76)⟩,⟨Z1202,(R u57 Z2070 57),(R u57 Z3112 57),(R Z4040 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
