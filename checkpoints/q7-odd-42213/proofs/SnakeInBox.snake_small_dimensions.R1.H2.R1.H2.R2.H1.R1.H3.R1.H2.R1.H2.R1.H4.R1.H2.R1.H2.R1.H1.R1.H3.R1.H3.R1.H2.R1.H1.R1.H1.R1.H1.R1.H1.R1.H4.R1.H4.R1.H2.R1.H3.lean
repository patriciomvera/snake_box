import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2614020 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416572945) (lf 14295916691) (lf 1843393)) (node (lf 756683911430455428) (lf 12550824091) (lf 139103053766813) (lf 3342701)) (node (lf 2147647496) (lf 1614019) (lf 15638257833) (lf 16912769148)) (node (lf 468400752277372936) (lf 876623) (lf 2056419) (lf 15034024008))) (node (node (lf 1409359877) (lf 12550840499) (lf 9002984002601856041108) (lf 3178789)) (node (lf 3422740499) (lf 33538661785629) (lf 69825364418639) (lf 109960827043856)) (node (lf 532513) (lf 13758931077) (lf 1958123) (lf 139649252048936)) (node (lf 876589) (lf 6241755205) (lf 17114783975) (lf 126458199326806))) (node (node (lf 1105927) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 3211569)) (node (lf 3557007381) (lf 139100905971885) (lf 1892579) (lf 117658213859356)) (node (lf 1351717) (lf 118210990497927) (lf 17114718439) (lf 109964048269376)) (node (lf 7315267629) (lf 5302181903) (lf 16980599003) (lf 139653412798566))) (node (node (lf 1140924423) (lf 12416622761) (lf 14967087323) (lf 3162443)) (node (lf 954862087049461892) (lf 17114325167) (lf 495453140528414758) (lf 13422362659)) (node (lf 56627600613383) (lf 114912455614661) (lf 1007715) (lf 1835075)) (node (lf 4228243495) (lf 14027432137) (lf 69826371108926) (lf 4228243495)))) (node (node (node (lf 9518817198302440767492) (lf 11879702697) (lf 8043744303020015894674) (lf 3195139)) (node (lf 918828891648401540) (lf 35738222026805) (lf 139103322218701) (lf 3342703)) (node (lf 51131384602653) (lf 1613893) (lf 2040041) (lf 105564391079976)) (node (lf 101716705222823) (lf 1794253) (lf 9224480056518695862450) (lf 136352864600136))) (node (node (lf 4630683653) (lf 1482805) (lf 52232641372183) (lf 3326245)) (node (lf 12013707411) (lf 95507501207548606221221916) (lf 123710025195735) (lf 15771762704)) (node (lf 4362346513) (lf 56630151028807) (lf 1639370194860736556) (lf 109963242962996)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 2023655) (lf 138552827412566))) (node (node (lf 2617434119) (lf 12819308711) (lf 123709622509769) (lf 3309875)) (node (lf 5704687637) (lf 1564735) (lf 1099008067021586628) (lf 138548935098396)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 16040714415) (lf 126456722931776)) (node (lf 11879686309) (lf 14966972615) (lf 16846119099) (lf 17046683755))) (node (node (lf 1140924421) (lf 16711622825) (lf 1810525) (lf 3293515)) (node (lf 188423) (lf 35738221944865) (lf 9076870068535266394310) (lf 14362001443)) (node (lf 127005338443943) (lf 119311039013001) (lf 811059) (lf 876611)) (node (lf 12819243183) (lf 123709085524113) (lf 17114833089) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 12953460905) (lf 50583239802900) (lf 3293443)) (node (lf 113261375774854) (lf 68723570860085) (lf 121510330736797) (lf 3309947)) (node (lf 6375612439) (lf 11953868503918561476612) (lf 16712016041) (lf 116559507521576)) (node (lf 101716168319113) (lf 1925327) (lf 16980549845) (lf 15034122324))) (node (node (lf 13221568645) (lf 29140413874196) (lf 51682885550102) (lf 3326247)) (node (lf 14161240211) (lf 103916399665309) (lf 140202699579599) (lf 10940022812)) (node (lf 303139) (lf 56630687948871) (lf 16980484269) (lf 126455917625396)) (node (lf 1433763) (lf 15906480269) (lf 2056315) (lf 1925344))) (node (node (lf 11208302727) (lf 16577257623) (lf 136903762026697) (lf 3350935)) (node (lf 99516339626131) (lf 69823350956079) (lf 1099008066618687652) (lf 12080021539)) (node (lf 12148088997) (lf 1646665) (lf 1958125) (lf 138551351017536)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 68727664902204) (lf 139654889193596))) (node (node (lf 4899086345) (lf 4228358203) (lf 68725718556701) (lf 3277139)) (node (lf 14429642887) (lf 35738154827808) (lf 1908841) (lf 15435874339)) (node (lf 11745419399) (lf 8560262138234951729288) (lf 2056437) (lf 16643981379)) (node (lf 16040583343) (lf 5839167571) (lf 2089153) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 121510599237781) (lf 3244303)) (node (lf 7674638256168252833928) (lf 68723839311925) (lf 1826911) (lf 92368640737296)) (node (lf 1318945) (lf 117111478853765) (lf 909419) (lf 11275165736)) (node (lf 8560118005452542083208) (lf 1679437) (lf 16443416757) (lf 136353669906516))) (node (node (lf 11074183301) (lf 103915996881045) (lf 8191327264458147414166) (lf 3260715)) (node (lf 3556941843) (lf 106115557138589) (lf 15101272273) (lf 10469531676)) (node (lf 1351843) (lf 118211393167559) (lf 69826438291535) (lf 138550545711156)) (node (lf 1053944579064430754) (lf 6376005711) (lf 8523833435) (lf 15435915366))) (node (node (lf 11208417415) (lf 1107986675349635222) (lf 1794139) (lf 3342661)) (node (lf 117108525670533) (lf 12953575611) (lf 61029808365639) (lf 548899)) (node (lf 12148056197) (lf 468418346611163204) (lf 1941681) (lf 14227767363)) (node (lf 1433647) (lf 14027448521) (lf 2089087) (lf 1433647))) (node (node (lf 110512261111943) (lf 4501284810151336230938) (lf 139103322218715) (lf 3318163)) (node (lf 2214764553) (lf 565315) (lf 66527500509225) (lf 1925283)) (node (lf 1384489) (lf 745549) (lf 2056439) (lf 17046683715)) (node (lf 35737416622121) (lf 5839151123) (lf 2072769) (lf 35737416622121))))) (node (node (node (node (lf 286727) (lf 11215841098488869093392) (lf 14698602707) (lf 1144052860462039232)) (node (lf 86321394720901) (lf 16845856923) (lf 123709890928845) (lf 3211631)) (node (lf 1269787) (lf 1630403) (lf 15638257865) (lf 17046683683)) (node (lf 468400752277356552) (lf 12175328519692063703106) (lf 2056403) (lf 126457259802696))) (node (node (lf 2483101701) (lf 12148170899) (lf 9003002017000365523092) (lf 3227941)) (node (lf 5570224147) (lf 68723570810925) (lf 6376054863) (lf 116557896908816)) (node (lf 4362346513) (lf 14295801989) (lf 1925347) (lf 105565196386356)) (node (lf 385059) (lf 7315497029) (lf 17114783959) (lf 14362173526))) (node (node (lf 1543577607) (lf 9002839869819446395028) (lf 123709622509781) (lf 3244337)) (node (lf 5704491029) (lf 139100905971869) (lf 15235326117) (lf 15033663516)) (node (lf 29140078370853) (lf 127007083520135) (lf 16040911055) (lf 116561118134336)) (node (lf 4094009381) (lf 7449862223) (lf 16980598971) (lf 16644923512))) (node (node (lf 2751537159) (lf 16711622837) (lf 16846151899) (lf 3195211)) (node (lf 1237015) (lf 1144019871287689390) (lf 468430992672604198) (lf 13423108168)) (node (lf 10846892702916925472774) (lf 119310502125765) (lf 1007699) (lf 1835203)) (node (lf 7449468967) (lf 15101206733) (lf 9408965512754617893054) (lf 7449468967)))) (node (node (node (lf 1106053) (lf 12953460911) (lf 1744981) (lf 3227907)) (node (lf 918828892453707908) (lf 35738222026781) (lf 123709890863261) (lf 3252619)) (node (lf 8117414157133615939732) (lf 46734412161093) (lf 1908937) (lf 11274838056)) (node (lf 97318121824393) (lf 1925325) (lf 2040053) (lf 138551887888456))) (node (node (lf 4630814725) (lf 33538661720085) (lf 51682885648454) (lf 3211559)) (node (lf 14161191059) (lf 95509714830349899919622172) (lf 123710025162959) (lf 138548129792016)) (node (lf 123705863938193) (lf 56630687899719) (lf 2072813) (lf 116560312827956)) (node (lf 1433773) (lf 14832738501) (lf 2023639) (lf 139652339056726))) (node (node (lf 4764917767) (lf 12416508055) (lf 136904298930391) (lf 3178813)) (node (lf 46732801187861) (lf 4362592315) (lf 1099008067021586596) (lf 139648446742556)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 131407143362735) (lf 12885778496)) (node (lf 12685025453) (lf 16040714439) (lf 9372081034554964132026) (lf 17047576702))) (node (node (lf 2751537157) (lf 106115288703145) (lf 68725718605909) (lf 3342667)) (node (lf 712727) (lf 35738289143856) (lf 9076870068535266394278) (lf 14362632278)) (node (lf 11342766215) (lf 8560262142083443769540) (lf 679987) (lf 1925187)) (node (lf 12819226791) (lf 14027399313) (lf 2089209) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 11879653521) (lf 46734747664404) (lf 3326211)) (node (lf 6493974569610265067656) (lf 68723570860061) (lf 139103053717661) (lf 3342715)) (node (lf 6375858209) (lf 117111747322053) (lf 15638012073) (lf 117659019165736)) (node (lf 6789194545579406164104) (lf 1794243) (lf 16980549813) (lf 126458065109076))) (node (node (lf 10000375941) (lf 32988905898004) (lf 119311441649815) (lf 3162411)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 15101321425) (lf 92369446043676)) (node (lf 319523) (lf 56630687883271) (lf 16980484301) (lf 12080472116)) (node (lf 1925295) (lf 8707854109071898083468) (lf 8523849851) (lf 16644833400))) (node (node (lf 13355786375) (lf 855785096216887446) (lf 1117015867454570708) (lf 3178821)) (node (lf 117108525670547) (lf 8523358271) (lf 1099008067021340836) (lf 12080930868)) (node (lf 11342749829) (lf 57729259987013) (lf 16040960209) (lf 139650862661696)) (node (lf 15906349229) (lf 1712209) (lf 68727664771132) (lf 15906349229))) (node (node (lf 4899282953) (lf 4094124083) (lf 12839352759550854397980) (lf 3178845)) (node (lf 117657878806662) (lf 12953575601) (lf 66527500755017) (lf 15436374118)) (node (lf 15503581351) (lf 8560262142083443769480) (lf 2007267) (lf 16644595832)) (node (lf 16040452239) (lf 6107603027) (lf 17114603713) (lf 16040452239)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 9003002018649834406084) (lf 3227925)) (node (lf 1204243) (lf 35738221912093) (lf 69825364451415) (lf 105562780467216)) (node (lf 270365) (lf 13490495621) (lf 876643) (lf 15771959336)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 16712130791) (lf 138552693194836))) (node (node (lf 13221666949) (lf 134702322458773) (lf 9076798002144061571222) (lf 3309867)) (node (lf 5704425491) (lf 139101174472885) (lf 8302034753247350751392) (lf 13087506460)) (node (lf 1368227) (lf 127007486189767) (lf 69826438291503) (lf 139650057355316)) (node (lf 1417261) (lf 7449747535) (lf 8523833403) (lf 15772467302))) (node (node (lf 13355901063) (lf 1107989974287171734) (lf 6376104027) (lf 3227975)) (node (lf 117110136348821) (lf 12953575599) (lf 56631493189671) (lf 1597475)) (node (lf 6641602578041397330052) (lf 468414498119122952) (lf 15906513073) (lf 14228676692)) (node (lf 3288719399) (lf 15101206735) (lf 69827176546398) (lf 3288719399))) (node (node (lf 110510650499205) (lf 12819341499) (lf 123709890977949) (lf 3228003)) (node (lf 2147663892) (lf 581699) (lf 1908967) (lf 16643981347)) (node (lf 22542605918217) (lf 876621) (lf 2023651) (lf 17047249022)) (node (lf 35737416622097) (lf 102157552558725185994768402) (lf 16980385985) (lf 35737416622097))))) (node (node (node (node (lf 548871) (lf 11215908654132681342992) (lf 14430134419) (lf 3162371)) (node (lf 95118293082253) (lf 9224227824150620029082) (lf 139103322218709) (lf 3244399)) (node (lf 120407060603027) (lf 1728707) (lf 15638257833) (lf 17046986878)) (node (lf 97318121824421) (lf 1695949) (lf 1859795) (lf 13422649416))) (node (node (lf 4630585349) (lf 1532083) (lf 9003002018649834291348) (lf 3260709)) (node (lf 10134659219) (lf 68723570810909) (lf 8523604055) (lf 15033565200)) (node (lf 2214830097) (lf 7822338331541218279556) (lf 2056427) (lf 12080144436)) (node (lf 876591) (lf 7315628109) (lf 2089207) (lf 15772336214))) (node (node (lf 2617319431) (lf 9002857884217955877012) (lf 119311441764553) (lf 3227955)) (node (lf 3556941829) (lf 139100905906333) (lf 15637979301) (lf 15771861020)) (node (lf 29139809902597) (lf 127008023109831) (lf 16040911023) (lf 117660629778496)) (node (lf 7315234853) (lf 7449731087) (lf 17114816731) (lf 16912449643))) (node (node (lf 4899020807) (lf 12953526441) (lf 14698569883) (lf 3244363)) (node (lf 188435) (lf 1581121) (lf 495453140528185382) (lf 14227767331)) (node (lf 10847144907794593103878) (lf 110514274869385) (lf 1007667) (lf 15435874371)) (node (lf 7449600047) (lf 123709085556881) (lf 2089213) (lf 7449600047)))) (node (node (node (lf 1204357) (lf 106114751766697) (lf 51132995510293) (lf 3252619)) (node (lf 9961593105863934074886) (lf 68723839311931) (lf 139103322218653) (lf 3187075)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 1908905) (lf 13087604776)) (node (lf 128104984289447) (lf 1695939) (lf 16712114389) (lf 139651399532616))) (node (node (lf 10000343173) (lf 32988906012708) (lf 51682885648406) (lf 3227943)) (node (lf 10403111059) (lf 106115557187765) (lf 140202833862871) (lf 139647641436176)) (node (lf 123708011454621) (lf 47833655336967) (lf 1941709) (lf 117659824472116)) (node (lf 1532077) (lf 15906480325) (lf 2039929) (lf 15436873830))) (node (node (lf 4765048839) (lf 12819161239) (lf 123709622493385) (lf 3244349)) (node (lf 46732801122309) (lf 69823350956091) (lf 1062977070576468132) (lf 11274616867)) (node (lf 11611218085) (lf 8486430125394151096454) (lf 140203773255855) (lf 15772155968)) (node (lf 12684992677) (lf 13893165199) (lf 2072701) (lf 138555109113976))) (node (node (lf 4899020805) (lf 1116998273120764072) (lf 68725718556749) (lf 3178833)) (node (lf 5838659591) (lf 35738289143840) (lf 9076843046387410583718) (lf 1835043)) (node (lf 15503532199) (lf 7969930299079227113608) (lf 67076786634802) (lf 1597547)) (node (lf 11745419407) (lf 15101206673) (lf 17114800353) (lf 11745419407)))) (node (node (node (lf 1335431) (lf 7084346957107568115856) (lf 50583239688212) (lf 3350935)) (node (lf 7674638256168252850316) (lf 35738221977645) (lf 139103053652125) (lf 9663963152)) (node (lf 6375858199) (lf 13758963909) (lf 1925227) (lf 15033761832)) (node (lf 8560118009301034123428) (lf 1925339) (lf 2007253) (lf 14227955796))) (node (node (lf 11074117765) (lf 103916265447589) (lf 122609976533143) (lf 3195179)) (node (lf 1220629) (lf 139100906021021) (lf 15101305049) (lf 98966515908636)) (node (lf 417827) (lf 98530627489893313900199942) (lf 16980484269) (lf 15772057652)) (node (lf 1532067) (lf 1695823) (lf 8389615707) (lf 16913268860))) (node (node (lf 10134610055) (lf 1107989974287270054) (lf 1117012018962530504) (lf 3227973)) (node (lf 117110136283283) (lf 8523341883) (lf 1892455) (lf 12885426211)) (node (lf 12148121765) (lf 40136939708425) (lf 1958065) (lf 13422362691)) (node (lf 15906218125) (lf 1513254010252525584) (lf 68726725247036) (lf 15906218125))) (node (node (lf 79791760605864921497911300) (lf 4094124059) (lf 12839492372788972978204) (lf 3277149)) (node (lf 2214780949) (lf 12953526449) (lf 66527500754985) (lf 1925155)) (node (lf 15503515783) (lf 8560262142083443753096) (lf 2007251) (lf 16912449603)) (node (lf 8781505959783715618958) (lf 5704933395) (lf 2072825) (lf 8781505959783715618958)))) (node (node (node (lf 873787397950718084) (lf 11289668610479358230546) (lf 8117540287063797563540) (lf 3277077)) (node (lf 1543675923) (lf 68723839311917) (lf 6376087639) (lf 9664225296)) (node (lf 4362346525) (lf 14295867589) (lf 1007723) (lf 136350717116456)) (node (lf 8560118009301034107016) (lf 6241787981) (lf 16712130775) (lf 139652204838996))) (node (node (lf 13221798021) (lf 6936804533563976614036) (lf 9076770979996205891734) (lf 3326251)) (node (lf 46732801122323) (lf 106115557073053) (lf 1859683) (lf 109961632350236)) (node (lf 1466531) (lf 113812943986823) (lf 13503516619794991923246) (lf 12885450816)) (node (lf 3288703013) (lf 6375989319) (lf 114248139091603012690067514) (lf 136354877866086))) (node (node (lf 13356032135) (lf 1107989973884518550) (lf 6376087635) (lf 3260743)) (node (lf 117110136283269) (lf 17114341567) (lf 61029808136231) (lf 1335363)) (node (lf 1368103) (lf 468418346611163144) (lf 1908913) (lf 14362001475)) (node (lf 4228259887) (lf 14027448465) (lf 69827176546366) (lf 4228259887))) (node (node (lf 110512261111941) (lf 16845873339) (lf 139103053766869) (lf 3178861)) (node (lf 1476558856) (lf 680003) (lf 16712016103) (lf 16644333688)) (node (lf 468400752277372964) (lf 647235) (lf 2023635) (lf 116561655005256)) (node (lf 35737416605737) (lf 14430150867) (lf 2040033) (lf 35737416605737))))) (node (node (node (node (lf 548883) (lf 106114751783081) (lf 14698569875) (lf 3187075)) (node (lf 112710479126669) (lf 1548349) (lf 123709890928797) (lf 3285391)) (node (lf 1286173) (lf 1859779) (lf 128108608430249) (lf 98967321215016)) (node (lf 92919941079177) (lf 1679555) (lf 1859763) (lf 15772221512))) (node (node (lf 2483200005) (lf 1466515) (lf 1761367) (lf 3309861)) (node (lf 10403094675) (lf 68723570745373) (lf 8523604047) (lf 9664552976)) (node (lf 4362346525) (lf 1630279) (lf 1941613) (lf 13087703092)) (node (lf 876603) (lf 14027432133) (lf 16577781975) (lf 136353804124246))) (node (node (lf 4764803079) (lf 9002857885867424645268) (lf 136903762043093) (lf 3277107)) (node (lf 5704425477) (lf 9298023808194401697964) (lf 15906414757) (lf 136349911810076)) (node (lf 10773096719422698307588) (lf 118211393151111) (lf 17114718415) (lf 15033958464)) (node (lf 7315365933) (lf 4058707078566841466894) (lf 17114816699) (lf 16913358972))) (node (node (lf 40134925950983) (lf 16711688377) (lf 9224371956933029675162) (lf 3260747)) (node (lf 5838659603) (lf 35738356260913) (lf 131407143297191) (lf 14228414548)) (node (lf 11745435815) (lf 119310502125705) (lf 811091) (lf 15436636262)) (node (lf 11879702695) (lf 15101206729) (lf 17114833121) (lf 11879702695)))) (node (node (node (lf 1335429) (lf 12953460909) (lf 50583239802948) (lf 3260675)) (node (lf 113811198713999) (lf 33539064504349) (lf 139103053717709) (lf 3219847)) (node (lf 4228128791) (lf 11953832472922519257092) (lf 15638012073) (lf 109962437656616)) (node (lf 101716705222821) (lf 1794255) (lf 2072821) (lf 117661971955796))) (node (node (lf 11074084997) (lf 32988906012692) (lf 47834259308566) (lf 3260711)) (node (lf 14161207443) (lf 106115557187741) (lf 140202699612375) (lf 10469269532)) (node (lf 1335331) (lf 56629748359175) (lf 1941677) (lf 15033860148)) (node (lf 1925293) (lf 13758931085) (lf 9187586568371679461560) (lf 1835115))) (node (node (lf 10134560903) (lf 16577454231) (lf 136904298930389) (lf 3277117)) (node (lf 83418980840616371454885892) (lf 4362592303) (lf 1099005867595432100) (lf 11275624488)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 136352327729216)) (node (lf 11611185293) (lf 16040714383) (lf 68727664902236) (lf 139654620758136))) (node (node (lf 2751602697) (lf 1531963) (lf 51132995575837) (lf 3293521)) (node (lf 14429642899) (lf 35738289045536) (lf 9076870068535266164902) (lf 1835171)) (node (lf 127004935774343) (lf 8560226109437932765320) (lf 2023669) (lf 1925315)) (node (lf 16040452263) (lf 1728595) (lf 2089185) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 1466419) (lf 119311307530389) (lf 3178761)) (node (lf 7674638256168252850312) (lf 35738221977629) (lf 9298167940976811278492) (lf 10939924496)) (node (lf 279240770828025870) (lf 14295834821) (lf 893035) (lf 126455112319016)) (node (lf 8560081976655523119240) (lf 1053962173398220994) (lf 2007221) (lf 15772319828))) (node (node (lf 13221601413) (lf 101716973625493) (lf 9076798002144061571270) (lf 3244331)) (node (lf 1946329107) (lf 106115557138605) (lf 15101304993) (lf 105563585773596)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1957999) (lf 136351522422836)) (node (lf 1925307) (lf 5436465223) (lf 8389615675) (lf 17047486590))) (node (node (lf 11208351879) (lf 1107989974287270038) (lf 1117015867454554312) (lf 3293509)) (node (lf 99516339626117) (lf 8523341871) (lf 61029942616135) (lf 12886237248)) (node (lf 11611185285) (lf 44535120453641) (lf 1941713) (lf 13423370312)) (node (lf 8707709976289488437388) (lf 123709085573321) (lf 9335178535360133824700) (lf 8707709976289488437388))) (node (node (lf 110510650499207) (lf 4228341811) (lf 123709890978005) (lf 3293533)) (node (lf 1543675913) (lf 1597507) (lf 57731273269289) (lf 1335403)) (node (lf 8486285992611741450374) (lf 647245) (lf 2007219) (lf 16913031292)) (node (lf 1450033) (lf 6107619411) (lf 2072801) (lf 1450033)))) (node (node (node (lf 1089541) (lf 1482931) (lf 9003002018649834406036) (lf 3293461)) (node (lf 3422724115) (lf 68723839311901) (lf 8523604059) (lf 13087408144)) (node (lf 270353) (lf 117111747289221) (lf 1941739) (lf 138549740404776)) (node (lf 483373) (lf 7315529805) (lf 2040055) (lf 15034138710))) (node (node (lf 7231862348606289805445) (lf 9002857885867424759972) (lf 9076798002144061472918) (lf 3178801)) (node (lf 1946329093) (lf 103915996946589) (lf 13060772241828601151522) (lf 116558702215196)) (node (lf 1859747) (lf 127008023060679) (lf 13503584176538449985582) (lf 13087801408)) (node (lf 4094042157) (lf 7449731143) (lf 17114833147) (lf 138553901154406))) (node (node (lf 1122313) (lf 12953526453) (lf 8255168603) (lf 3342663)) (node (lf 810733704834072708) (lf 17114325179) (lf 495453140528414790) (lf 1597603)) (node (lf 56628003282983) (lf 468418346611146760) (lf 1071986469257216176) (lf 14362894422)) (node (lf 7449485359) (lf 123709085556937) (lf 69827176415294) (lf 7449485359))) (node (node (lf 110512261177481) (lf 16845889723) (lf 121510733455517) (lf 3309933)) (node (lf 2147663880) (lf 811075) (lf 15638257865) (lf 16912449571)) (node (lf 468396903785332744) (lf 745551) (lf 2023603) (lf 117661166649416)) (node (lf 35737416605713) (lf 14698586323) (lf 2040001) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10aa2dec51d0b79 0x15fc12d47d38656 0x15dc123425384a6 0x87c12b423d847a) (w 0x35c0a7823c848f 0x1f562d985de84b7 0x103a3ebc3f10859 0x177a3ecc5cf0ac6)) (q (w 0xebc04447db8ac6 0xebe064822e8113 0x1f762d184b1086d 0x1336266857309a5) (w 0x3fa269c1510489 0x15ac21647df80e2 0x10942ba841c8fc3 0x10961f88410883b))) (q (q (w 0x10fa3f1c5b30ba5 0xce421cc4390afa 0xc64210443f8956 0x8ba3f3c0dd0fcb) (w 0x1a1c31747e98182 0x1fae0a881988c5f 0x10f23f6c68f0cc5 0x158c2ed47ef867e)) (q (w 0x106a3f9c42b0fe3 0x15fc12047f58626 0x83610681b88fef 0x19a23fcc3130839) (w 0x6a41c1863b0cf2 0x35411182408ff7 0xf041e287f28ffb 0xf161a0801c8783)))) (q (q (q (w 0x95a3f9c14b0479 0x185431e47ff8592 0xff420f463d8352 0x200e2d282569003) (w 0x20162498591083d 0x72403c1c90371 0x10723b9c6fd0ee6 0xc4e189849101a6)) (q (w 0x902404c5a909dd 0x59c129480b8586 0x203e16f81b8901b 0x104a1e2c3030789) (w 0x15ac209481187e2 0x18ee31d81a89027 0x2056203810508cd 0x202a40bc5ab04b1))) (q (q (w 0x66a405c21f0b26 0x1fe240cc5130422 0xc5c21047f98922 0x207623485d29037) (w 0x162240fc317099d 0xf841ba48218b92 0x209614c85d29047 0x1fb61c187ed0d05)) (q (w 0xb4c17748278a7a 0x20ae345860a9053 0xc42416c0090c6e 0xe0c33086070ca6) (w 0x20c616081b8905f 0x20c2419c4690845 0xb4c3ea42b38566 0x2441586649063))))) (q (q (q (q (w 0x149c2e8482b8706 0x14ce29984c8906b 0x6e241bc155047d 0x132a15ac2b5058a) (w 0x7b404842c582a2 0x184e30a86129073 0x162230ac2230165 0x20f62e4883b844a)) (q (w 0x1ec1ba483f8806 0x181c329830e9083 0x210e1c186610ca7 0x20c2422c2250371) (w 0x16cc2e748478932 0x212e2e085889093 0x6e2426c1410461 0xa64178484f8b8e))) (q (q (w 0x214e07180fe90a3 0x104242ac5270b9d 0x182c00448578ac6 0x162c264460b8c1a) (w 0x8c42b584108c1b 0x2086201882090b3 0x133242dc3a30b9d 0x19f4294485d830a)) (q (w 0x217e1c186610c0e 0x95a430c3d30abd 0x218e09d8173108a 0x6a2432c21f047d) (w 0x554432482d905a 0x3242b2822e90cf 0x1c1c412c8250532 0x18dc0d448698e12)))) (q (q (q (w 0x10442b185ce8c6f 0x21b6039835a90d7 0x6e2332c6650705 0xac40dc486f855a) (w 0x1d3435b82b1857e 0x21ce2b185d290e3 0x14ac2654875881e 0x21e6409823090ef)) (q (w 0x8c243dc1cd0481 0x1c434c487d8192 0x14d4265487f80e6 0x220e18484129103) (w 0x22442c5650bbd 0x1812303c6070c0a 0x213a302c0090ca6 0x4d443e46538a4a))) (q (q (w 0xc24207484f8262 0x222607580fa910f 0x133a445c2d305d9 0x314080488d8646) (w 0x20d614c8834911f 0x224611785650ba5 0x132a449c217045d 0xc8c20e4895830a)) (q (w 0x226618b8374912f 0x3ea44dc3170835 0x2d4211489d81c6 0x89c2c4489f845e) (w 0x5b438448a18802 0x22961fe843a9147 0xa0614182810b11 0xa0e2e382df0bc5)))))) (q (q (q (q (q (w 0x21ba2e3c20105e1 0x564121486f856e 0x133c1d684ca914f 0x22ae2fe87b69153) (w 0x48407f48ad8bd6 0x22c61fe8420915f 0x22ce14f812705e1 0x22d625282d30bbd)) (q (w 0x22de15284710ba5 0x16ba45cc4710849 0x6022c6c58d088e 0x5407948bb80e6) (w 0x129421848bd8032 0x159c26f48bf8656 0x30c45c48c1885e 0x230e23884109173))) (q (q (w 0x2316006800b01e5 0x10da463c4ab086d 0x10f2464c4030952 0x232e2d580ef080a) (w 0x233605285970481 0x1a86039806f0d41 0x233e15d87c710dd 0xabe15782bd0371)) (q (w 0xaf602d805d04b1 0x219405280390ee5 0x1fea468c21f0482 0x13aa469c5390a76) (w 0x12943e848d58982 0x11a420e48d78f52 0x236e1f7842e91b3 0x1f8a46ec32b0861)))) (q (q (q (w 0xb7412a48df88e2 0x110c45248e18b4a 0x238e29b84e8914b 0x239627c84f50f05) (w 0x1f52473c52709a1 0x7a440348e9894a 0x23ae02984ec900f 0x22a476c4a50fad)) (q (w 0x184c004408b8762 0x13ec2d384ec8763 0x165c45346138982 0x23be13d82e2914f) (w 0x952407c2e1101d 0x7ac12c41ef83de 0x91a478c21f048e 0x23c447748f38b52))) (q (q (w 0x21ec12148ef848e 0x23d613e858890f7 0x91a47bc29f11bd 0x16cc45a48f9901e) (w 0x87c477824091f7 0x23e62d288f891df 0x23f616e85a5048d 0x23fe1f3850306e5)) (q (w 0x1322480c485083d 0x238a481c52d062a 0x130427448e3864e 0x241e2d985dc920b) (w 0x24263c5829f0d79 0x20e201bc0370111 0x14942e5405780ae 0x153e290854e8113))))) (q (q (q (q (w 0xd321a7c303069d 0xc0c1a5434d8606 0x102618284088697 0x10fa192c3010649) (w 0x4ec0bb443f8892 0x56e09c815a82ef 0x23f22c6c59d0b19 0x4e4403459d84be)) (q (w 0x14a628b85288b97 0x5920b1c13302c5 0x4d410e41658266 0xfee17e83fa843b) (w 0xc3a188c2f90621 0xbec19a430f85f2 0xcde17d8336866b 0x14f229fc5190a7d))) (q (q (w 0x146c25f453d8a32 0x51e0988146897f 0x21c20a4c1310291 0x165440f48078dae) (w 0x20e62c78880903f 0x22fa438c5951119 0x16a4431488181d6 0xf0625083c090c7)) (q (w 0x22446c51911a5 0x182400446118c22 0x2630780088c13 0x6a2307c6330351) (w 0x18e40d446338c6a 0x18d6322821c8353 0x87231cc6470439 0x19841c1421d8c92)))) (q (q (q (w 0x191e33183828c8b 0xe0a324c6670705 0x19ac1c146618cd2 0xfee33883fa8707) (w 0x16f225fc67b097d 0x1a442de46638d26 0x183e346860e8b7b 0x1822322c68d0c89)) (q (w 0x1a3c31946098d1e 0x191e34786468c67 0x188a30dc68b0c35 0x1a2c31646238d16) (w 0x195634586548c5b 0x18d232dc68b0cb5 0x1a2c25f46358d16 0x18963438624897f))) (q (q (w 0x2232ec6870cb9 0x1a1c0d440098d0e 0x192634386488353 0x195a30fc6790c3d) (w 0x19e433746578cf2 0x19a633c86768ccf 0x1982308c6790c21 0x194431446618cf2)) (q (w 0x18c632886308c53 0x72328c76f0039 0xc1400e438d871a 0xc06180801c860b) (w 0x72335c6db0039 0xbdc00e466f8eda 0xc0e181801c85ef 0x72183c3070039))))))) (q (q (q (q (q (q (w 0xe4c00e4387870e 0x19c6386801c8727 0x7233bc7570039 0x1cfc00e46798eb6) (w 0x1a1e3bb801c8cf7 0x72345c77b0039 0x1d9c00e468d8ebe 0x1a463b1801c8d1f)) (q (w 0x72349c7270039 0x1aec00e469f8d3e 0x6e00d8396803b 0xe5a35dc6df072d) (w 0x5c1cb40118022 0xe5e37c86ba802f 0x19aa328c6f90ca1 0x1bdc337466b825e))) (q (q (w 0xbde36e82f68cdf 0x12fa183c13f060d 0x1b3c33844bf826e 0x19de37186768ce3) (w 0x19ea33cc6e70cf1 0x1c04343467b8dae 0x1a2e382868a8d0f 0x1a3a346c6eb0d19)) (q (w 0x1bbc348468f8de6 0x1a4e36986928d23 0x7234bc6970d3d 0x218c129401d8d62) (w 0x1aee47385d48d3f 0x1b6e10d82191059 0x1b7e119822f028a 0x1b8e1f3850b1131)))) (q (q (q (w 0x142c1f3831b06e9 0x1c362d484ec8def 0x203c401472782da 0xf9c28983728e7f) (w 0x1d6e14b888a8eaf 0x10c41fc832d0c15 0x1274330475f885a 0x53c12146618946)) (q (w 0x1d9e0b684ea8ec7 0x169428684c10a82 0x1dbe01c823e8edb 0x1dde1fa83f31055) (w 0x20b23bdc813045d 0x19e2401c15f02c2 0x2fc080481381a2 0x4cc098817c9057))) (q (q (w 0x2ec07280fa905b 0x22fe12f886490c7 0x1f7230ec0090c39 0x123c3fa47dd8672) (w 0x23f605b861091a7 0x4400b801b0cf5 0x4400b868a9217 0x1ec04c490d8f96)) (q (w 0x97c12b40998106 0x244616a85de921f 0x244e03180e901fd 0x1f12419c0b51065) (w 0x245628b851d0ba2 0x174a48bc64b0551 0x16643f349198b6e 0x7740ef85dc8fcf))))) (q (q (q (q (w 0xbf417c840e9237 0x247e10f8244923b 0x814490c60f0c7d 0x19b6322866c9247) (w 0x249610f825f0481 0x249e07880ef0d0d 0x24a6099813102fd 0x2462495c1bf0ba9)) (q (w 0x1874067492d851a 0x24be02584e28c3b 0x24c603580c70201 0x24ce15d82b90d91) (w 0x24d62c982bb1249 0x190a497c049125d 0xaec43246438c16 0x176a49bc25f0b26))) (q (q (w 0x177a49cc51d0a32 0x1d4a49dc2cd0b76 0x24fe2f2893d8bf2 0x25063a885f10fa1) (w 0xfac2af493f927e 0x251619f84e89287 0x108a4a3c5410a06 0xfac1b7494987fa)) (q (w 0x2536039835c9297 0x243a4a7c2cd05d9 0x27430e490f843e 0x254e01e830092a3) (w 0xbb24aac0730201 0x5fa4abc28d0596 0x7044954959804e 0xff422287ee9257)))) (q (q (q (w 0x25762d5890e92b7 0x233a4afc0dd0d0d 0x108a15dc2bb0e02 0x254a467c3fd01b6) (w 0x1d3448549538272 0x2586342853c9217 0x17724b1c2cf05dd 0x6c18149658b76)) (q (w 0xe6c1cf87d892cf 0x25a6344853c8fb3 0x216042853103ad 0x18ea0ebc28d129d) (w 0x13aa298c1f903fa 0x178a4a7c54502e6 0x35440d496b8b02 0x3c421e496d8b32))) (q (q (w 0x11024b7c5ab0682 0xfcc207497187fa 0x25d62e185d692e7 0x166415c80db1249) (w 0x140c19f837292ef 0x218c498860a92f3 0x6c48648639226 0x45407f490d8f96)) (q (w 0x83c10581b89227 0x38c19384408417 0x36c06e801c92f7 0xce41a0896692fb) (w 0x25fe06a830292cf 0x25f24c0c3fd0fcd 0x1ec1b9497d81aa 0xfac1b9498387d6)))))) (q (q (q (q (q (w 0xc41b5498580ee 0x354210403186e6 0x1dbe3b78240930f 0xd044c4c0f10871) (w 0x263620283049317 0x4324c7c5b30bb5 0xac41204991810e 0x7ec4b1499381b6)) (q (w 0x258e06188c283f7 0xc3c4cac6570cfd 0x71c01489978a52 0x248410149998822) (w 0xeec1db84de9243 0xbe41ac87549337 0x7fc178499d85f6 0x267e0b3825483ff))) (q (q (w 0x251a4d0c4af086d 0x176445649478b46 0x269614c85d09347 0x94a4d3c52b0bad) (w 0xf241a749a981c6 0x26b624c842a9357 0x13324d7c4690fc5 0x14447549b18a4e)) (q (w 0x26ce2ca842091d7 0x26d638784f30e2d 0x133a4dbc50b06e9 0x108a4dcc56f0af6) (w 0x55426549bb87fe 0x130426549bd8a5e 0x13f4260860c937f 0x7be0f881ee9383)))) (q (q (q (w 0x10f24e1c0dd114d 0x34433849c587fa 0x272618b841c938f 0xf1a4e5c0c90821) (w 0x188c33243c18782 0x273602a80f2878f 0x229a4e7c3fd0835 0xadc41b49d181ae)) (q (w 0x226e226889a906f 0x20024e4c44d1391 0xb642e548018886 0x23b607588ec8b97) (w 0x219a2e5c5cb10c9 0x3c44e24867857e 0x271e06b89c693a7 0x24ae14e892b05e1))) (q (q (w 0x275622d845d0821 0x104a4ebc6010ec1 0x276617c82fd0192 0x162c4edc4c10b11) (w 0x277e2d9856c93bb 0x278620d803b083d 0x107a4f1c0c101f5 0xc6420e49e58b2a)) (q (w 0xcec27449e781b2 0xbf417d842e93d3 0x6c00882f693d7 0x27be27c835a93db) (w 0x56a4f8c2f905f6 0xff44f249f383a2 0x1fbe2d387ee93eb 0x27de0a8826b0479))))) (q (q (q (q (w 0x1dba4f8c07313e1 0x124c2eb49f98b2e 0x164448049fb8b22 0x27fe10082ee93fb) (w 0xbba500c53709bd 0x16c21d4a038242 0xc942674a05886e 0x206e2ca881a940f)) (q (w 0xff4222859111a5 0x28261ec837491a7 0x27da505c4871391 0x4841764a0d8572) (w 0x2846200841e941f 0x27b63b5801713d9 0x133a509c4011035 0xbec1ad4a158982))) (q (q (w 0xc5c1b54a1785f2 0xbfc17e89de9433 0x169c19f84ee9437 0x27762cd89dc89df) (w 0x1d5250ec2990459 0x142c3858a1f93e2 0x1b644904a218a1a 0x142c50c46d98ed2)) (q (w 0x10da490c33907b2 0xc5c4e74a19869a 0x288e164825c939f 0x1322512c4030875) (w 0x27cc2644a278b0a 0x27ce2ba8585099e 0x972514c3e706e9 0x5b412c4a2b8b56)))) (q (q (q (w 0x1d6e08e875a945b 0x90a517c4690bad 0x592518c21f0b2e 0x73c0ad4a338c5a) (w 0x101c08280b2946b 0x41627984de8167 0x1d7451bc0eb085d 0x228251cc2fd05f6)) (q (w 0x254c0dc89ed0b92 0x132c264814d063a 0x22862ca876b0dba 0x14b40dc883d13d9) (w 0xd242a288a10a5e 0x165430984eb068a 0x16ac3b586dd0982 0x1c2c0b6850507fa))) (q (q (w 0x14ac30146dd93e2 0x1764510855f107b 0x58c31886890a7e 0x84c29b81e307a6) (w 0x1a7426f84e3133a 0x1d942798a1700e2 0x1d544f8870b0dba 0xdf417d8443088a)) (q (w 0xb942d682ff000a 0x544518469d9472 0x11243b046dd84c2 0x1b7438589f10eaa) (w 0xbe420980b51472 0x1d644ec872505fa 0xb0c122469d8d3a 0x1a744eb873c9143)))))))) (q (q (q (q (q (q (q (w 0x267626089468d3b 0x10e421d83491319 0x88411f498d8b4e 0x81c106422182a2) (w 0x8361f8842e840f 0xdd41e58053069d 0x168427449d786d6 0x256e2d3895a93db)) (q (w 0x56a41dc5a91075 0x78c0b14a21807a 0x1c9a51cc4df09c6 0xad44ba4a3b8982) (w 0xf7c00b49758372 0x46c4f14a3d87ae 0x1b6e36d822e93c7 0x26824e7c595139d))) (q (q (w 0x174a4d0c5a30806 0x3ac2164a3f8546 0x28ea521c3f11483 0x120c3fa4a3b8a02) (w 0x4c409a8a1c8feb 0xfbc2b64a458da2 0x29263ed842c948f 0x1b32525c4a505a6)) (q (w 0x19aa526c4f50dba 0x1ba407880ef114e 0x2943354a4f843e 0x2d444e4a518482) (w 0x295609080fa94a7 0x24a252bc32b09c5 0x17f4376492980e6 0x296e2ff86d494b3)))) (q (q (q (w 0x133252ec2db133d 0xa7c1764a5f8612 0x4dc0998a5694c3 0x26be4d7842294af) (w 0x1b84494850d0d99 0x1d8a531c4f10a16 0x3ea3b1c59901ba 0x11144c0411d823a)) (q (w 0x29463b78a509303 0x1bfa529c11914a5 0x1b5411f859311ee 0xb7c16c827b0e06) (w 0x40216fc261043e 0x1b540ce812700be 0x165c11f886f0396 0x1abc0a882df0372))) (q (q (w 0x4bc06a80d10dca 0x23c405a8a630dea 0x23de130821f048e 0xb7c0dc81cb13f1) (w 0xb437286af033a 0x19ac3b1814f01ae 0x23c4123816b11ee 0x87c37a812f04b2)) (q (w 0x66216fc26114c6 0x1c0a47bc14f005a 0x172c40786d51496 0x66c11d82390296) (w 0x3c402786e90332 0x4bc12688f70cd6 0x38c1308a630dea 0x21bc4fc4239814a))))) (q (q (q (q (w 0x35c357811d0daa 0x95402c81670cd6 0xb7c07180a50472 0x98410f86f5025e) (w 0x13c3f54239816a 0x29412888f70cd6 0x8ee11c826114c6 0x8fc43782db1019)) (q (w 0x87c37a812f02a2 0x8ec11c856f04c2 0x7dc02f819c849b 0x1abc09382f10202) (w 0x298c37a812f0562 0xa1c12686d5016a 0x87c11c856f047e 0x7a40ca423984c2))) (q (q (w 0x298c11c816704a6 0x292a11cc23b04c2 0x54411c423b81d6 0x1bfc1f889de8473) (w 0x4d42cc85930dca 0x2b4079423f826e 0x8e436e424d82d6 0x11a418b84228473)) (q (w 0x1b3449487e30dc2 0x1bfc35788df0dca 0x8e416fc9350572 0xa1c2d287030afa) (w 0x293410f856f0482 0x296437d85a90de2 0x1fae11d86d48b97 0x1ba42d287030b96)))) (q (q (q (w 0x131c1b745cb8b56 0xc9c34a83eb0abe 0x138c100805f0dc2 0x4cc416817f1252) (w 0x237e36681370262 0x298c46f82df0da9 0x1bec52682870472 0x129452442df94b2)) (q (w 0x23de16482e10e06 0x29262f184990859 0x292e2e58a4f11e1 0x1b5246ac17311a9) (w 0x7dc53181ef11be 0x8e436685cb105a 0xb7a46fc21f0486 0x17c438185b3148e))) (q (q (w 0x90c46f89350dfe 0x87c0f781350482 0x1b3409b882d03ee 0x292216fc5cb0472) (w 0x8fc372870307e2 0x7ac16f85710b32 0x23c4071821f03de 0x95216fca4b0b96)) (q (w 0xb7c37848df91ee 0x38c10f88df02e6 0xb7e52585cb11e2 0xb7c27a88d50de1) (w 0x1bec10f85cb03de 0x8e43668a6314b2 0x16a40f788d485bf 0x1b822e5ca63043e)))))) (q (q (q (q (q (w 0x1a5246fc6951286 0x3ec0928a530126 0xcc06b802d0d5e 0x7b40f381710cd6) (w 0xb7c05280e3016a 0x295436a403391e2 0x38c019825505b6 0xb7c05a821f11e2)) (q (w 0x14dc4e681f48067 0x29441684e103ee 0xb7c09b8133049e 0x1b342e586f109ea) (w 0x1bec01985ab0472 0xb6c3f5409394b2 0x1694381809304a6 0x24e01985ab0dd2))) (q (q (w 0xc24193894b0d29 0x17c03781e78dc2 0x5fc494841309c6 0x4dc098813307e2) (w 0x35433541ed89ea 0x5c40f686e501ba 0xcc2d586e90126 0xb7c05a85cb0de2)) (q (w 0x1b345318a590df6 0x227412e40338472 0x8ec38185a505c2 0x1abc335812702e2) (w 0x87c06e80db01aa 0xcc05a825f0daa 0x80402f81e68127 0x5fc494841309c6)))) (q (q (q (w 0x24c37283f1105a 0x4dc098813309ea 0x1b5411c86cd14c6 0x1bec01980b504be) (w 0x151446a409394b2 0x7b637881e78b52 0x184a049ca630126 0x13e437082df867e)) (q (w 0x79e53181e68b97 0x14fc19a865b0d09 0x24a427184e1077e 0x4dc00181330bb2) (w 0x296437d84f50346 0x20f2001c2390d9a 0xfac2af83730892 0x1b8419385370d2a))) (q (q (w 0x13840fb820100be 0x20b40bf892909c6 0x1b5409b81310266 0x298c00186fb09ea) (w 0x8e43668a5904be 0x24c0f386f10dd2 0xc37840938066 0x180a0d1c1e70007)) (q (w 0x1a541f583730892 0x138c100805f064e 0x24a4370882d02fe 0x1b5409b81310266) (w 0x7dc10088de866b 0x298c295882d1252 0x97c36a82390d9a 0x1bec52681a3066a))))) (q (q (q (q (w 0x1ba40f386f10126 0x8e4366803304be 0x138429b8a5914c6 0x1bc452681370266) (w 0x296437d809303ce 0x15b42d987028347 0x1b9422983f10bde 0xdcc29583170dfe)) (q (w 0x1a541f5855f06de 0x80402f83270a6e 0x5fc27184e103ee 0x4c409a8133105a) (w 0x1b840f3c427026e 0x1b345318a4d1252 0x1b540d180930472 0x296437d803304be))) (q (q (w 0x6a019ca6303da 0x254c18a84051096 0x24e29584cb0992 0x126421b84490dd9) (w 0x16cc2b685db07de 0x14dc2a180930dfe 0x251c0ba84e90e06 0x1bd409a85cb067e)) (q (w 0x1bc426085a9026e 0x68e27c86e109ea 0x7b6264846910a9 0x1b9437683171136) (w 0x16cc2b683ef07e2 0x4dc09a85410e06 0x172400d43358982 0x554296866b0372)))) (q (q (q (w 0xc5c40f84c902b2 0x16c42b683f10dca 0x4dc37a812f026a 0x13ac0ba85970066) (w 0x298c26084e90676 0x1bc427c86e10b52 0x1b3452c86fb09ea 0x17bc376433b8472)) (q (w 0x15b42e5c5b30e06 0xcd419d858907de 0x13042d48137026a 0x13e437084f50de2) (w 0x1b342cb81a30dd2 0x296437d8a630472 0x28bc207433b843e 0x6e437285c307e2))) (q (q (w 0x13240aa8309062e 0x1bfc159852b0996 0x4bc0d186e90676 0x165c019821f0dea) (w 0x13d437884c114c6 0x8e436684f90dc2 0x29420d1ca590df6 0x87c47080590b2e)) (q (w 0xcc37a886f04be 0x46c357433b825e 0x2d437280fb1326 0x8fc2b6892507e2) (w 0x87c09b81350b66 0x1bd4437825f01c6 0x1bb211fc12f0066 0x1c0c11f86ff0bf6))))))) (q (q (q (q (q (q (w 0x1fc4216423f8676 0x150411d87028677 0x79c37883eb0abe 0x7dc531823f0daa) (w 0x1a5449486e1105a 0x4c4099817f00de 0x296411c86cd0346 0x1b9422688988fe3)) (q (w 0x277c37f483d87e2 0x1bb441e85f71097 0xfac2af85410e06 0x4d436a81e70de2) (w 0x20b40fb8a63026e 0x1a5449486e100be 0x4c4099817f00de 0x296411c86cd0346))) (q (q (w 0x20f42fd884a90ab 0x1bb409b813507d2 0x2154425c59d0e06 0x1b8402f8a630fe2) (w 0x5fc03786951252 0x1b340d181310266 0x8fc42547f18472 0x24a4370805f14c6)) (q (w 0x4cc0bf806f0d2a 0x8e436681a30262 0x16cc29586fe847f 0x162432986029097) (w 0x194e09783ef107a 0x16cc24c82830e05 0xc9c329856d0856 0x6e437f833509d2)))) (q (q (q (w 0x165c297852b0982 0x79c37883eb0b52 0x4d43f8823f0daa 0x87c09b86f5025e) (w 0x1b8402f803314c6 0x5fc03786951252 0x68c098813314b2 0xa0f3c2390d9a)) (q (w 0x1b844258703133a 0x1ba411c86cd1252 0x2942001c1a303ce 0x6e416c890f01e2) (w 0x87c45f81d1047f 0x1bd4437825f0b56 0x259a141c12f0066 0x1bdc1b984bb0952))) (q (q (w 0x1abc37684490256 0x173c2e88469053e 0xfac295852d0dfe 0xc2cb82830daa) (w 0x298c37a812f0a4e 0x1a5449486e100be 0x4c4099817f00de 0x1ba411c86cd0346)) (q (w 0x24c301400383ce 0x150c309844902ea 0xcfc2608979128e 0x138437840938b56) (w 0xfac2af85370126 0x7dc09b86f50266 0x22fc0aa823e8127 0x165c049825f10de))))) (q (q (q (q (w 0x296410f86f5025e 0x16ac0d1803314c6 0x1a540f386e90006 0x17c494806f0dc2) (w 0x4c4099882d02fe 0xe0d182390d9a 0x19aa019c06f0201 0x24e00880170036)) (q (w 0x206a097c1551071 0x2512099c3fd088a 0xe8c1ac41a38982 0x8e61d6832483cf) (w 0x88211fc40112d9 0x8861358597055a 0xd2a092c1250201 0x295a141c4eb0796))) (q (q (w 0xc522433589e6 0x1bb2329ca5b0c07 0x19ae1f7881b089a 0x1bd4248847f0125) (w 0x4dc335856c8127 0x4c409a8231016a 0x1b9437080030da2 0xc5c2ca84228d2b)) (q (w 0x150c475834a8deb 0x28ec10884eb0336 0x1bc436684c102da 0xd4427884f309f2) (w 0x66c17982528fe3 0xd6c1a5805f00b6 0x13ac19383090796 0x16542608a3b0846)))) (q (q (q (w 0x1bec3f8816d06a2 0x28ec1e584ea85e7 0x140417980930982 0x295c36686f102da) (w 0x109c34a87f11252 0x1b5409b856d07de 0x30435780b50c06 0x1b9432986fb0462)) (q (w 0xc3688131026a 0x1bd418b81ec8127 0x1bc419a86e114c6 0x24c2b7857b0b52) (w 0x194c37d8231016a 0x15b41f786e50262 0x4d409b80030da2 0x1bd426081ec8127))) (q (q (w 0x1b843788595062e 0xbce27884f909ea 0xbcc494866b0dc1 0x99c37d8231016a) (w 0xc368856d07de 0x4c43728135026e 0x1b5404982650d9a 0x672049c5cb0c06)) (q (w 0x9a42d7413782a6 0x213c36842678b3e 0x24e04982f38006 0x269a19ac469110d) (w 0x167e20784690b1e 0x8c22d7c50b06dd 0xc3688131026a 0x24c2fd86fe8263)))))) (q (q (q (q (q (w 0x172e2d488d4826b 0x4d637681350fd5 0x1bfc09a85e50e05 0x144413340938126) (w 0x16442218900826b 0x121c4fa426787fa 0x1b9422186ec8a23 0x1ba400186d1109e)) (q (w 0x180437646538126 0x180c40286fe8cd7 0x30437286af07fa 0x24c37480b505e6) (w 0x1b4433586d50ca6 0x262001c1310006 0x12fa049c12b07d2 0x11144e7409985fe))) (q (q (w 0xbce22686e28263 0x219a25fc599119d 0x165444d46038b2e 0x19ae2d589d28ca7) (w 0x7ea34ac4451241 0x4a44ff41238246 0x1abe23687d883f7 0x1b3600180bf11f9)) (q (w 0x5fa368c8e51369 0x181236ac16100c6 0x39c21746058006 0x190a370c32b07f2) (w 0x190e00182030db2 0x58a26fc32b09bd 0x39c21646d9808a 0x1b96195842e8dc7)))) (q (q (q (w 0x107a374c0dd12fd 0xd8e374842306c6 0x1bb61c1846b081d 0x1bc6236885b081d) (w 0x110237dc1bd0291 0xfea37fc5a3095a 0x87c26943fb88ba 0x134e14e85d288bb)) (q (w 0x23220ffc12903fd 0x176a381c5a7067e 0xcea3ecc5b90936 0x10b23f5c0eb094a) (w 0xcda24ec0eb093a 0x8641d747f18cbe 0x20b607588ae875f 0x1b7a41cc0031119))) (q (q (w 0xc40146df8006 0x181e00186069007 0x1822004c0030011 0xc3bb46098006) (w 0xec600183b08eef 0x1842305c0030c15 0xc31d46118006 0x18f6001863c8c77)) (q (w 0x183a31bc0030c6d 0xc319460f8006 0x6a600181a88c67 0x1fea3afc0030ebd) (w 0xc29847fb8006 0x20f600189228a63 0x1872425c00310c5 0xc4a8461d8006))))) (q (q (q (q (w 0xe00186da909f 0x68a36dc2d3141d 0x184431d41a389fe 0x5b428084ea90ab) (w 0x7dc43048638982 0x7440e4855e90c3 0x18dc31681628393 0x4400b869090cf)) (q (w 0xe0a443c7b10036 0x3bc21d488d8762 0x239a21dc4050b56 0x65244cc5870aee) (w 0x1afa44dc19b005e 0x11ca44ec0c90182 0x1332322c6450ce6 0x484444467382ae))) (q (q (w 0x22be074860a9113 0x13b2432c26110c9 0x5be2d3816f0692 0x2112467c1df0a79) (w 0x2116129873f02ce 0x32e23880cb1121 0x223246ac80f0bc5 0x16a4516488d8616)) (q (w 0x1d8e130876291bf 0x239e2cc80dd0845 0x218a475c4a51481 0x16a43b348638b52) (w 0x14043b3c5230a42 0x23de27d84ea91e3 0x196e332865b066d 0x1dba04cc0990cc9)))) (q (q (q (w 0x4022bfc56f0afe 0x127c41c48fd823e 0x3fa480c5dd0faa 0x18044434921823e) (w 0xe561c583950722 0x248e20980c90e69 0x3ea494c0c901f9 0x16a42744935822a)) (q (w 0x22ec38d49438a46 0x13ac0ae816d128b 0x251e29185210b52 0x1eea3f8c3b10fe1) (w 0x27ec362494b89f6 0x288426449518f8e 0xfe42b6496d8996 0x264e2fe87b092ff))) (q (q (w 0x1d342f7823b0f95 0x13e44a3499d872a 0x26743d2833f0f0e 0x264c3e1871b03ee) (w 0x251c2908942928f 0x251e28f8a5e9287 0x29e01d80a70605 0x20a24a1c9430f61)) (q (w 0x13ec4a1499d8242 0x148c28f82c49287 0x16441fe89e0858b 0x23c44a149a7890a) (w 0x250e10986a891e3 0x1d340fb812905dd 0x1d341698943072a 0xa644a84943872a))))))))) (q (q (q (q (q (q (q (q (w 0x147c2928287052e 0x250c2d287ca92a3 0xcd619a85d69287 0x63c116821704a9) (w 0x84c01b418f8282 0x11a405a86c5021a 0xb1c43a877b0196 0x163c18487970f8e)) (q (w 0x63c26584cd0b2a 0xbac17882c90232 0x148c28f81b7035e 0x8a41ca874d03ee) (w 0x11a40648414831f 0x163c26485d70612 0xa644a887c70f2e 0x147c292818f050e))) (q (q (w 0xe543a689430a46 0xb162cb82c4831f 0x22220c7c18f0e6a 0x86c40145258192) (w 0x165c39a48758432 0x254616989069287 0x1eec1ca874d09ba 0x251c1ad49b591e2)) (q (w 0x6040c18141136a 0x1eec27a81f700e6 0x132a4a3c78711e2 0x251c3e149b58b2a) (w 0x22d645a87a4928f 0x1ec42fb89470f8d 0x251e0c7871b1326 0x260c46589850601)))) (q (q (q (w 0xb8c12e498386d6 0x6dc0d980ef044e 0xd9437b49858b56 0x21041a086510892) (w 0x260c1a089850ca2 0x251c2ec86f90892 0x6cc0d7821507da 0x63e1ca818f0f62)) (q (w 0x204426580c91285 0xc24291851f0f2e 0x16cc0c788b4842b 0x1d343d885f70f8e) (w 0x14ec31b418f872a 0xb24071825c8683 0x1be60e182f086cb 0x63c3e585ef0f61))) (q (q (w 0x11ac2e7418f8aba 0x1cc416455d8b6a 0x22d603981829083 0x5da4a1c2c91351) (w 0x22520c5c0510316 0x63c291851f031a 0x13cc4a285950a47 0x23c43dd81f70f0e)) (q (w 0xbca44ac18f02ba 0x2254478818f0316 0x248a44ac7b10366 0x138c0bb8567058a) (w 0xdcc184832700ba 0x5741f3850b1452 0x1eec0d9818f0316 0x248e44a879711e2))))) (q (q (q (q (w 0x251442ec18d10b9 0x147c1c5800b064a 0x22540c7815d03ee 0x11a408649458f0e) (w 0xbc42e986c50232 0x1f1c14c85b3116e 0x1cd416383250076 0xb1442e80370b1e)) (q (w 0x5dc0c682130a46 0x6dc0d981af128a 0x63c0fb851f0716 0x248c44a879711e2) (w 0xbaa01bc3950e9a 0x194414c80ef0ffe 0x163c02e87c7069e 0x1d5c37b856f0aee))) (q (q (w 0x1e1c0c485230e6a 0x13d4279871b058a 0x7dc1c8803709e2 0x1eec0d9818f0316) (w 0xde1ca874d11e2 0x217422482150f49 0x13cc38d8787030a 0x1eec28f84f109ea)) (q (w 0xdc44a818f11e2 0x626064877a830b 0x163c18487c70532 0xb14291885d0e6a) (w 0x1d3444a87970a3e 0x62e0c7818d072a 0x1e9428582150999 0x147c03987870892)))) (q (q (q (w 0x5040c08037112a 0x63c0ae871b02fa 0xde0c2818b03ee 0x1ec401b85ef0f95) (w 0xdc4c987c2806f 0x6162d985d0806f 0x1d320c5c4390f49 0x864116418d872a)) (q (w 0x6be014884e831f 0xd74193832b0315 0x62e4c987c309e6 0x38c0c587670f75) (w 0x1aa4038812901fe 0xf4c25984b907da 0xdc28f85210abe 0x6ce23589728317))) (q (q (w 0x62e3d8850d0315 0xb44013809d10a9 0x3fc080829d009a 0x22ec177818303ae) (w 0x1aa4100812905e2 0x14541e983ed129a 0x264c3e184f90ed6 0x183c33e41b780e6)) (q (w 0x704294891b042b 0x1f8c2e882f1074a 0xb160eb85b30a2a 0xa448384dd06b5) (w 0x5fc0c1880305ce 0x1cd42cb891f0282 0xb141438299053a 0x3fc080809d016a)))))) (q (q (q (q (q (w 0x6343b5851503ae 0x1cc4c987c309f2 0x6343e581210e36 0xb1e33683d4858b) (w 0x6dc2af82c51295 0x17bc3e5818b0e36 0xdc28f85210f62 0x142c2af418b831a)) (q (w 0x62c3c387b107ce 0xde01b851f0a42 0xdc3e385f70f61 0x1943048640806f) (w 0x25920c5c20300da 0x212c31b418d859a 0xb164258664836f 0x12ea1c5c07306bd))) (q (q (w 0x169c0d1439187d2 0x16d422d85ce8347 0x39c07683b0872b 0x12ce0a2817e8873) (w 0x14562db82910ba1 0x182a123c261048d 0x16544f0451f8042 0xcb6196860a8a43)) (q (w 0x2792291c0b50db9 0xfc43784651816a 0x1aa61718a2a8cdb 0x1382362c0d9112d) (w 0x794270471b8ac2 0x76c3fd473583c2 0x1d5e285881e8e9b 0x3f23b3c58f0995)))) (q (q (q (w 0x6023b5c06301da 0x1e5e0238787809a 0x1be40a447a5866e 0x3e60c0817d01f2) (w 0x10e41d88333085d 0x9dc13982ea8df3 0x18e42b6421d843a 0x1bb20d3c51d034e)) (q (w 0x263a139c659061e 0x12842158639877e 0x192433a84748ddb 0xdbc1f384528c93) (w 0xdfc23a467586e2 0xec43cb842e88eb 0x146c0d347978872 0x11ac2da85d2834f))) (q (q (w 0x60c0ed81648f63 0x1340bf416582fe 0x1eee0768063085e 0xe0a3e1c5b70ba1) (w 0x18140d3894d0772 0x39c17c84390012 0xfa42d747c78852 0x1e143d786a707d3)) (q (w 0x1cc035806f1086 0x3f419383bd00be 0xbe41d080eb085e 0x104420989d50612) (w 0x1eea2d7ca4307e2 0x18a43cb83b10df6 0x240a487ba8d4f 0x6860d081a70c4a))))) (q (q (q (q (w 0x1d1c3a885e70ea5 0xbb413a81168f2f 0x7e4298808d0596 0x136c2de856c811b) (w 0xbbc07c821d04e2 0x1fc4313808d05e2 0x18c03786190c22 0x1e5c090882d1096)) (q (w 0xe0c236839d0716 0x27ac353842f0342 0xfc411480c70176 0xef422d84a5081a) (w 0x16bc0758a43085e 0x6fc0c1411787e2 0x17542db82a90386 0x1bec3d241a18de2))) (q (q (w 0x181c31283330f76 0x1a9c32f864b0c9e 0x103c1d181a084eb 0xfa434d41a187e2) (w 0x1e5c0d0805f00de 0xe0c185874104ea 0x10bc193874b0e8e 0xc2411489eb0d4e)) (q (w 0x6861f8849d081e 0x198a13ac50b0ce9 0x136c401856d1256 0xbbc07c821d04e2) (w 0x1bc24e808d05e2 0xdec090884b0c32 0x1a9c32c840f061e 0x18c3f886110c4e)))) (q (q (q (w 0x2ec06383f1085e 0x20b4039822913d6 0x30c08b84a50342 0xef42d780bb018e) (w 0x290c1f880eb085e 0x68625d87ae822f 0x8760bf86fb0301 0x2492154c5f10d95)) (q (w 0x165c154837b8572 0x45c06180b5094a 0x181208bca430b5e 0x210a154c02506aa) (w 0x3f41de802506aa 0x1f5c4ea83e9885e 0xfc420884130742 0x1c2c2dbc0eb0b5f))) (q (q (w 0x189608b85bd8e32 0x17c1aa82750e1d 0x102c2d68309105a 0x3ac2178327084e) (w 0x9d608b870907e2 0xe0c1d880471059 0x10bc1de87190e16 0x1c821aac45b0e12)) (q (w 0x11b438f85e70476 0x1c5413a840f06aa 0x1f5c31280bb018e 0x45c38483f101d6) (w 0x30c1bd86b284eb 0x9d42cb8625016a 0x26943a54117822e 0x193a13ac5170a3a))))))) (q (q (q (q (q (q (w 0xfa20d4c2ab0352 0xbe43b587330f8e 0x146c10d856c86ab 0x3f42d782a90a3a) (w 0x6841c142a9885e 0x4041e983b90232 0xd44039894d08aa 0x39c21484390c0a)) (q (w 0xbe43b58499084e 0x1dac20583550552 0xe8417c846913aa 0x45c1f884110826) (w 0x1cea0d0ca430b5a 0x1ce439784a50bce 0x19b41c142a98192 0xd5624d84a10b66))) (q (q (w 0x24ac313880301f1 0x18643088337011a 0x1cc031806f08da 0x255c21783831096) (w 0x128c24e8121105a 0x324353865f01d6 0x1c8c15483f10176 0x3243928a430e66)) (q (w 0x1cea046c1a1022e 0x17ec39c83550be6 0x1ccc1f880bb0d4e 0x1cbc0468a430e4a) (w 0x23608b81a10192 0x1ac498811101f9 0x236521808d018e 0x23438380c90b79)))) (q (q (q (w 0xf9c1b540f9822e 0x15b20d0c503022f 0xa343e142a989b2 0xfa6519863686ab) (w 0x6e222ac17509d9 0x96416c82db0276 0x256226cc03704ae 0x146c2b640218042)) (q (w 0x18ac0b245bd8a3a 0x50c14a82328c33 0x192e2dd89108c4b 0x177a327c1c10305) (w 0x27b232fc5bb04e2 0x198e27d85410982 0x203a33ac5a504b9 0xb7601b82dd0dae))) (q (q (w 0x1a9e236846b0cc9 0x18da0c7c291031d 0x11d2165c2cb059e 0xa2c176437786ee) (w 0x7f414d82f088eb 0x104c1d086048537 0x17a43da46f18822 0x15942e745e98f6e)) (q (w 0x17dc2fc87468df7 0xd601a8a348f2f 0x9523d2c5fb0f6d 0x23da3e1c13d0276) (w 0x16862d084c10a82 0x56a3e3c4fb0991 0x13043e345358a6a 0x6e601b81b88f8f))))) (q (q (q (q (w 0xad234fc0370d3d 0xdc15842b5806e 0x1f2e01b886e8563 0x203a157c037055d) (w 0xdc15947d7806e 0x1fc601b88f88567 0x4239fc0370e7d 0xdc00b4011806e)) (q (w 0x6e01b801a802f 0x259a105c0370415 0xdc10347ff806e 0x203e01b8a3c840f) (w 0x2352421c03712e9 0xdc4224855806e 0x1c142d086f2806f 0x71c29448458276))) (q (q (w 0xdee1bd86c290bb 0x232437c0110d25 0x784483408d82f2 0x183c48b489583c6) (w 0x7be0f78854912f 0x1a1a2f4c5e90e8d 0x5c34748b78036 0x1c8a46ac0110036)) (q (w 0x272c39d48f19396 0x3242f9872e91ef 0x90c44c85d491f3 0x27dc0a88597050e) (w 0x30c499489984d6 0x2834361491193ee 0x103c1848898922f 0x244405a80f907e2)))) (q (q (q (w 0x1f2a44cc0f9016a 0x2264212491182ce 0x6c00b886e9133 0x226447c88f690df) (w 0x14bc265489987e2 0x248e286814d11f3 0x133244cc8990849 0x24ce286814d0a5e)) (q (w 0x1c2235dc2870d75 0xfc4478808d0a46 0x19c2291c4251132 0x109244cc0110036) (w 0x15bc3fb48f1816a 0xa1412682548fef 0x169401b81b9044a 0x1cc405d86f8806f))) (q (q (w 0x24bc51c424d87e2 0x20e041803e8df3 0x10ba4a2c2990ba9 0x8b24a3c3b1008e) (w 0x98407c494b8aca 0x3ac4a3882c92b3 0x28524a3c3f10176 0x5c45b49678a02)) (q (w 0xa5431d48b78022 0x251c1c149758512 0x2d436e80f89307 0xa7c3594985884a) (w 0x26a6064872e9327 0x3dc076835d0c09 0x260c1de83b9085e 0x103c014891d0176)))))) (q (q (q (q (q (w 0x260e291842507e2 0x18dc30b812300e9 0xccc3058607105a 0x2ec1938a3b0e62) (w 0x25142ea829d146e 0x2344c1830b0746 0x103c014892d123a 0x2614291842507e2)) (q (w 0x1b94139407581f2 0x10a451d824d0e62 0x14a2091c3f1064e 0x48c21784390d02) (w 0x117c1ca84d30192 0x3e403a837f06f2 0xfc42078029123a 0x1d64c28523084a))) (q (q (w 0x1b72091c94b0ba5 0x272c39c424d91e2 0x1d61f88075130a 0x90a0ecc1d90565) (w 0x7ba139c13d0272 0x1c521bfc5bf0b4a 0x93404687210bce 0x179c4d4424d80ea)) (q (w 0x23dc03a824d084a 0xaca03ac3f1049a 0x1174139887b06fe 0x2192126c593043e) (w 0x164c161837f82a2 0x109608d80fa872b 0x245a22fc28d05d9 0x23840b580f3014a)))) (q (q (q (w 0x134e10f87470b3a 0x148e44480c7128d 0x11b4251838309a6 0x1d422d842708e2) (w 0x23438a876112b2 0x16fe05a888889a7 0x134c3da85e9049a 0x23438a89590932)) (q (w 0x1f5c0f78036849b 0x117411e85710296 0x267a01bc5a5043e 0xafc403814b8fae) (w 0x7be36b85a5043e 0x5ac12a860305b9 0xdc16ec0d10cf6 0x109c36b81ef04b6))) (q (q (w 0xac2269c5a5043e 0x87c01b82bf0296 0x22f412c40378b4a 0x2564269414b8276) (w 0x126403a847101f2 0x2d4444824d025a 0x52c24c80f9006e 0x109c10f89590b4a)) (q (w 0xe0c29186b689a7 0x5ac33d45718d72 0x1fc43eb80ad04aa 0x434085823d039e) (w 0xb7412d85a5043e 0x16940a581ef04b6 0x15c4269821f12b2 0x11b425180f90be6))))) (q (q (q (q (w 0x11a4126845b08e2 0x1fca086c42700ea 0x73e17087d70562 0x3cc15880ad0215) (w 0x91c12a816b02ce 0x87c2d2814b039e 0x15c4269810d0b7e 0x116c21384a30be6)) (q (w 0x11c407c846d12b2 0x2b603a8469049a 0x1d4444480b5006d 0x109c1ca814b0be6) (w 0x1b2201bc5a5043e 0x22243a840f38bce 0x3cc06185e70be6 0x2b407c8959006e))) (q (q (w 0x3fa01bc499049a 0x148c1c1406180c2 0x128c056c07508b6 0x1c942f9872301e7) (w 0xdc03a846d0e5e 0x3e42f3873881f3 0x16ba01bc0370e5e 0xdc06480eb13d6)) (q (w 0x3e60758424806f 0xae4086c59706fd 0x1cec03a84710d96 0x52e01b808d0e42) (w 0x1de40a580f30ea5 0x3ce01b807508da 0x3cc3bc80c90b6d 0x1e943e840f3806e)))) (q (q (q (w 0x52e01b80f30ea6 0x2d432483a10825 0xfc4083880b0946 0x1f443bc807508b6) (w 0x73e4ac803701e6 0x13940b181d90219 0x237c30487c10c56 0x38c07680e7004a)) (q (w 0x3ec08083bd0786 0x30c09380ad0826 0x25640e786cb08de 0x23439083f1043e) (w 0x52c07987d10e0a 0x1d603a80370ef2 0x52c03a85250e75 0x5c00e4037806e))) (q (q (w 0x1cba03ac0110036 0xdc52140ad8dba 0x3ce00b8898806f 0x1b2a0a5c2d90371) (w 0x161c39341cf9172 0x129401b41d991be 0x81c0ce40379486 0x7be0a882210a1e)) (q (w 0x22320a5c2db0295 0x31c1d8423d861a 0x71411642478176 0x177446782ea849b) (w 0xb662fb875084b7 0x246c17542dd8c02 0x76628281d885c3 0x70e11781c3028d)))))))) (q (q (q (q (q (q (q (w 0x1ee21bfc39d06b1 0xc9c19983959476 0x12942ed439d885e 0xdc28c851d08df) (w 0x5b427087b889a7 0x148e28d851902ba 0x146c28c84df0729 0xe5604680370e32)) (q (w 0x19740b184e1066d 0x27c44441638c5e 0xe540b181a7066f 0x1d2c071842f064e) (w 0x15b429188e104b2 0x6941c0851d07e2 0x23438c851b0a32 0x87c26987c90b4a))) (q (q (w 0x58e01b873312b2 0x148c12c80e30739 0x23438c83f102c6 0x87c26987c90b4a) (w 0x23601b873312b2 0xa643a586010f5d 0x58e28e85170ba2 0x1d2a0d2c0c90119)) (q (w 0x6943d788890bf6 0xdc04681630f8a 0x23614184ec806f 0x1b0a0b1c0c30d8d) (w 0x71c44b41a58186 0xa0e1d08648834f 0x13aa1c0c3f10dc9 0xeac19243958a8a)))) (q (q (q (w 0x177429b84ea873b 0x132c01d82388757 0x122c00d4239899e 0xc5426644d388f6) (w 0x17c41645238a5a 0xb8616882e08a4b 0x1eda2b8c02b0ef5 0x11ac3fd45b791f6)) (q (w 0x85429445e988da 0x180e30582ca842b 0x65230bc8c30d8d 0x66a317c1390276) (w 0xd9e0b6872706ce 0x8bc1188295028d 0x104c14184108c93 0x197601182328507))) (q (q (w 0x192235cc4a50f6d 0xbe411e47278ad2 0x1e9607586e4847b 0x133a3f8c0c30849) (w 0x14d62c784c90a6a 0x1fce18d8159099d 0x4fc403c58f10ed 0x220a405c4f10272)) (q (w 0x86c3784865816a 0x5c33b46f193b2 0x14ca43bc01b0022 0x150c4f44533862a) (w 0x170424085d69107 0x225e4a781b8911b 0x26fa2e1c5810b86 0x18c07f489989f6))))) (q (q (q (q (w 0x233e0a1822c917b 0xa1405884650811 0x602058c2251076 0x1124381406780ce) (w 0x119610f8762850b 0x148a381c443134d 0x165c3f945238a16 0x1fce2d4894e8ec7)) (q (w 0x1dda441c5031105 0xfdc24e477785fa 0x181617c8604893b 0x7ba42ac5a510a9) (w 0x16641b141ef84d6 0xbee17d865a86c7 0x32a1b3c50706cd 0xcf41b740cb854a))) (q (q (w 0x4a403881008cb7 0x23c647185e091bf 0xdba47bc5f50f65 0x1ac248bc0ff00be) (w 0x30c35946b18186 0x23de2fb88f6923b 0x251e38a84f50f59 0x132411a85c30669)) (q (w 0x16a42608899025e 0xfc44a3852b0b26 0x1e5c172826d09e2 0x23dc01b880b0b5a) (w 0x1c8427a87c0866b 0xcd62fb8334929f 0x163c4418533110d 0xe9c19245338982)))) (q (q (q (w 0x170c2cf436186c2 0x1324184812f0566 0x1fcc2d4852b0b1e 0x13e43c043a78982) (w 0x260e2f287b692b3 0x170438a853312b1 0x22640e6859f0af2 0x163c26084c90612)) (q (w 0xfc401b84f10a56 0xe9c4b641cd91ee 0x14ac2c784c1039a 0x23dc01b84f11016) (w 0x23dc01b894707e2 0x23c421541cd8bee 0x16a41d3c2d3094a 0x1eda299c4f107e2))) (q (q (w 0xda0e6c1cd0eda 0x13043cb81cd0a66 0x10aa0e6c5f711ee 0x12942f084d789ae) (w 0xdc1f887ad05a6 0x260c0e688f70f2e 0x4418341cd8bee 0x8c2299c0170036)) (q (w 0x3b4216459f8436 0x34c20088048bc3 0x21c401c841c8edb 0x4ec12c48058646) (w 0x17dc4c1480b827a 0x23de0a2816491e3 0x256626084ff103d 0x1d20f4c1e90371)))))) (q (q (q (q (q (w 0x260e249847d091e 0x49c08e836505d9 0x1afa449c2971126 0x18ea4c2c485091a) (w 0x8ba150c28f0542 0x34c349499f8432 0x8cc0de82f0934f 0x16c41d549bf852a)) (q (w 0xc021d5c5790b02 0xc741cb80170036 0x8ec3a345798646 0x27aa4e6c5f71397) (w 0xefc4b049cf81ee 0xefe218833b0ebe 0x273230cc6090c31 0xe6c1ad475f8bf2))) (q (q (w 0x22f607688bc92c3 0x1f6a4e6c23b0e45 0xefc19d842d03ca 0xefe09487de8677) (w 0xbc417682cd0a61 0x1d7e3af88f08fb7 0x10b23efc32711b5 0x25a246dc49b07ee)) (q (w 0x52c34f48f18c7a 0x25a62c788988d3f 0xc5c2858a271035 0x106a4e9c5910a56) (w 0x27562c8847d07fe 0x37a4efc5670855 0x124c36149e9814a 0x27d61cb830493db)))) (q (q (q (w 0x11d24fbc1f905dd 0xc644734475859a 0xb4616889f693f7 0x20aa4fbc06b0871) (w 0x1ac447482b80d6 0x27fe49c87c8911f 0x14f62ed81e50a79 0x10ac216804b05f5)) (q (w 0xc9c214891685f7 0x31405c83b08853 0x143c18b836e885b 0x2836287881e922f) (w 0x1f661fb84d70fb1 0x224a50ac0110609 0x13cc3c648938182 0x13cc3944a218f82))) (q (q (w 0x1da43074a278e62 0x3b40a386210c0e 0x8cc0ee82190436 0xbb411780fb137e) (w 0x1da614b80c105e2 0x1da432ec65d0201 0x21b23b4c2970182 0x10e432c486d8656)) (q (w 0x20ac07f83110873 0x16fc4e44a2d824e 0x28be09082f09393 0x28ce1ba805306d5) (w 0x28d61ec83e10021 0x1b8a51bc02906b5 0x4ac1c846e387f2 0x1da609387688723))))) (q (q (q (q (w 0x3ac51cc11b01fd 0x28f608d89549477 0x18fe101860f0c7d 0x29060a882610329) (w 0x290e1fe8443086d 0x29163e485ef0f5d 0x1d2a482c5431209 0x14742ee860105a6)) (q (w 0x15d421b451d8a32 0x147628e8a44948f 0x32449ac1131269 0x29262bc841a948b) (w 0x41628d85190209 0x1ed228dc51d0f5d 0xbcc3c5451d8bfa 0x14a2525c7b50f36))) (q (q (w 0xee44ef4a4d8746 0x162c09a499b9336 0x10cc15e834a826b 0x13ac27682590a86) (w 0x10ce502834c857b 0xd724efc75f0e89 0x20324bdc0ff12f6 0x1bc092480d84ca)) (q (w 0x48408f869a949f 0x294e02e825c94a3 0x177252ac339086d 0x112452a4a578e36) (w 0xc41824a558956 0xce452a898b0876 0x12ac2d5844907ae 0x21fc350870e94b3)))) (q (q (q (w 0x21fe03789208d43 0x235418087ff0341 0x112400b801b0022 0x291e2b78a4691ab) (w 0x296e07880ef0601 0x297e0fe829d05e1 0x15e4531c4830835 0x233e15188ce94cb)) (q (w 0x20062cc80db1001 0x299e1818305086d 0x171a534c4fd099d 0x126c3e945c78252) (w 0x20d426647d387ee 0x8cc11781410aca 0x4fc27648358532 0x169c19f8a6b8276))) (q (q (w 0x1d7c3964a6d8dd6 0x25a6295896894df 0x29ce3808a718272 0x4fc09d80150119) (w 0xdfe1d0837e811b 0x29b2322c3a50c89 0x11a42ea4a6d89fe 0x4fc09c89b494eb)) (q (w 0x16cc2e88527136b 0x29e61fa841094ef 0x4e43ab40bd817a 0x21cc2084757827e) (w 0x4fc09c88a894f7 0x1b4c4be82449153 0x1ac445086d294fb 0x4e409e80b50192))))))) (q (q (q (q (q (q (w 0x1ac42c986d28d63 0x12b445245938192 0xa6414f8a7c8d63 0x4e400a813d050e) (w 0x29562d58a549143 0x29f623888731185 0x2002019c1290065 0x126c2f04801890e)) (q (w 0x2e4239861107ee 0x19a406280c90182 0x120c23b839688e7 0x11602280fc8bc3) (w 0x184253fc2990db5 0x26ca540c0bb018e 0x1cc49449b38886 0x2a162cc841a9507))) (q (q (w 0x2812543ca3b0039 0x16644dd4a898952 0x9840b581929377 0x167402c88e08327) (w 0x1822470c21f04be 0xd1448246098172 0x2a2e18b89f2920b 0x1322455c8ab0f9d)) (q (w 0x2a2c40d4a8d8a5a 0x2a3e23f890c9517 0x1fd423b8a551219 0x24323fac44507fa) (w 0x12ac254857914c6 0x1eda52ac59507fa 0x1e7409885950fea 0x1fd451e878c8feb)))) (q (q (q (w 0x54406d87210d96 0x10ea531c0b50f3a 0x243406f88cb0792 0x1064247847d0926) (w 0x24341a3866a891f 0x34c248847f0d16 0x123c3e882a50d96 0x2432247c73b0832)) (q (w 0xc741a3858908c6 0x106c502866b0986 0x130e2d5859507fa 0x130c335c4430f6d) (w 0x1b2c06984c38d16 0x2a4639d8039054a 0x85c01c848f0985 0x2d439d82330462))) (q (q (w 0xa5c49e44c38282 0x1f4426180d30d96 0x8cc10b848f1522 0x1e74531873b0462) (w 0x123e01c80b50282 0x108401e870514b5 0x1e742ca848f07fa 0x130e2d588a4891f)) (q (w 0x1e7424787b714aa 0x25ea247c79d0cd6 0x11fc008466b80e6 0xd144634a558922) (w 0x16644c348c78b4e 0x71c0e082f0930f 0x2a46260870c94c7 0x2a4e06082a50465))))) (q (q (q (q (w 0x261a54ac6010f6d 0xa1c53a49878802 0x1841014a758dea 0x18cc308864101da) (w 0xbc417681dd0c76 0x18ec19b861080c3 0x1ac501827703c2 0x1f243dd818302fa)) (q (w 0x5f62b581410ef2 0x13e43c683170f8d 0xcde0bc8595129e 0x183c1468277141d) (w 0x1f443e485290cfa 0x1d4c24787ab0ebe 0x10a42174277952a 0xfac28580e70dc6))) (q (q (w 0xba43c68635062e 0x174c1c586370532 0xe941d1839f125a 0x8040fc86ad04ee) (w 0x1d7c3e887c902fa 0x2a543a9848f0f56 0x149c19b856b0aca 0x1eda13bc79d1156)) (q (w 0x60c3c6805f05e6 0xcdc13b81fd116a 0x2a543a9879d0282 0x1f8213bc5271156) (w 0x18ec30880ed0cc2 0x298c17882ed03ba 0x48c06283a50242 0xa6410d82190466)))) (q (q (q (w 0x9dc39081510e76 0x1f440a087790f92 0x1d4c24787ab0ebe 0x27c07d4277952a) (w 0xba431b863501ce 0x26ec486409f83f2 0xc5c214c8830a5a 0x16a4260878d066e)) (q (w 0x27c0be894f09f2 0x166406d845d0e42 0xa3414f873b0d96 0x26942348287053a) (w 0x159413b86fb0ba2 0x1e743af87d10f92 0x2a543a9848f0f56 0x131c214409f9156))) (q (q (w 0xcdc2d484c10f1a 0x5f6390894f09f2 0x22d43c68a0b0f6d 0x2a3a13bc7210282) (w 0x13043c688830a5a 0x13e419b817d0b52 0x11743908277129e 0xa1c14f86cb01b6)) (q (w 0x27c50e873b0b32 0x1d4c3af87d10282 0x22ac24787ab152a 0x2a543a98a2f0f3a) (w 0x9de27c88b482fb 0x121c095844d0975 0x1b8c1f587b70932 0x1cc035861d0f1a)))))) (q (q (q (q (q (w 0x1ab4416888900c6 0x28743bc87210402 0x1d7c3e88141013e 0x1eac54a87530f3a) (w 0x544083817d091e 0x50404f8a1d0e76 0x2a543a9875f0fa2 0x14c2100c48f0f56)) (q (w 0x54439080630d9a 0x1f2441689571112 0x1b2c3e881270ef2 0x287439d817d0402) (w 0x50454a8753013e 0x123c3d5875f0fa2 0x5f6198842a813f 0x171a100c39b0621))) (q (q (w 0x12a45124337853e 0x10be18488348853 0x1f3c01b881109e2 0x1304534445d8192) (w 0xcfc0d0448f8b16 0x131e23f841e8343 0x171e0df81bd0465 0x125a330c2cb05dd)) (q (w 0x4233ec385071e 0x24219cc7ff0672 0x91c46f409183e6 0x91e00580de83e7) (w 0x1f52371c537131d 0x238c21546fb8222 0x263a3ddc4a5131e 0x21ba3ffc907022a)))) (q (q (q (w 0x2412455c59514ca 0x14b43e348e38b4e 0x242486c579120b 0x1943054091879e) (w 0x54c50643cf80da 0x26ee29787c6929f 0x1cba2ebc5510bad 0x13ec4714a038bee)) (q (w 0x14f629e85de91c7 0x5be260850102dd 0x1dde0638777081d 0x153e2af85f10a9d) (w 0x16ac11380ef04b1 0x283e06986f4941b 0x245e03c833d122d 0x21ba4d3c0d9134d))) (q (q (w 0x118439784ab0906 0x130a4f2c3fd13ca 0x1b4c4d9832314b6 0x279639783fd13ca) (w 0xe241c283fd1155 0x4c12343858e5e 0x106c0538466848f 0x12a4255886e814f)) (q (w 0x3ec07184c288cf 0x119c4f280b50236 0x2812455c3850e5e 0x22ac35a89a70b56) (w 0x27941c2872f08ce 0x6fc177438587fa 0xd74100835a88cf 0x22ae2ca89488d6b))))) (q (q (q (q (w 0xe161c284430e5d 0x25262ca83231291 0x256a4d3c12b0975 0x18224f2c31914b6) (w 0xedc4cd4609818a 0x9ec0e581e89337 0x7a635080fc8397 0x71452689950401)) (q (w 0x3a430142018056 0x3fc0fe860381ca 0x1a8609082ed05e2 0x1dd2457c0e5115d) (w 0xd0c22a49958ebe 0x92c30a43438b52 0x972125c21f0482 0x16a40b985cb03e2))) (q (q (w 0x6c481834a83e3 0x130438683cb0c2b 0x101c20280130b2e 0x9ec12482409207) (w 0x220c00d4241843e 0x132c1d683250493 0x2c44798235099e 0x342cb84c10b52)) (q (w 0x2bc20284010b06 0x240c275400d880e 0x16a4055800d0482 0x1852006c5970982) (w 0x13ac12e83cb01de 0x9fc2e480130e1a 0x130410f800d0b12 0x922009c5970b52)))) (q (q (q (w 0x8e426784cb075a 0x35405288f3046e 0x172413f80130496 0x342c4828104fa) (w 0x165c10f84c10b52 0x1d0c14f86be801b 0x5cc4de81b88027 0x3400c85970982)) (q (w 0x6e411b88f88157 0x87c05281f104b2 0x2ac00680190b2e 0x912058c5a90982) (w 0x165c0aa84cb03a6 0x74c1ca81b883a7 0x6400680ab0162 0x3610f84c10b52))) (q (q (w 0x5643b18239114d 0x102447a40ab8b2e 0x14bc1c782450372 0x1d8c265834b0472) (w 0x2c62cb800b02b2 0x170c2eb839d0991 0x16c0f882b30a56 0xd0c0ba870d09d6)) (q (w 0x4bc2cb821f0b52 0xcd4346412f8982 0x984006812f0cf2 0x7c41598244846b) (w 0x5643b188c50472 0x165c10f84c1046a 0x14ac18084c8846b 0x29c411a80ab025e)))))))))) (q (q (q (w 0x342cb821f0982 0x5d405883028157 0x13ac27485cb0276 0x3410f84c10b52) (w 0xc02097c5410163 0x133c01d82390686 0x87c260815503a6 0x132201dc00d0b2e)) (q (w 0xe2419281d38aa2 0x97413f85890812 0xd0c0ba870d00b6 0x165c10f84c10b52) (w 0x11ba11ac0b1001a 0x1a3434586870b66 0x2c429b800d046a 0xec09781b90156))) (w 0x157 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(4,1805979735667294212),(6,127558852452499),(8,119860593524869),(9,7822284264151601283133),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,468396903785209861),(24,8560262142083443769477),(25,35736879530001),(26,98967322140813),(27,66527433515093),(29,8560329698275535200418),(34,21441953300487),(43,13825794191),(48,144294180267732053650733324581469654499332),(51,3837251556495415623687),(58,981897982155915292),(65,59243416400319521383055493),(66,76471494859125663271723153),(68,1144052860663316666),(69,1067447680156934276),(70,9076843046386605293731),(72,16040190086),(73,8301940153461960220805),(76,32040297801484556246286402),(79,139649050722388),(83,2787925302296982284059550938786404027631575174),(85,574474001590660518574204141700),(86,123156644921396),(88,8781695141207252566197),(89,8080475631340185878675),(94,50583239565331),(101,68725181423645),(121,981897982156013608),(124,5838708756),(130,544994385696727110),(134,12617949353),(139,8560302678878136615108),(142,35736074240020),(145,563000534983155748),(146,15944260919304),(152,120960709206217),(153,118211795820692),(154,16711876777),(155,8560118009301033877637),(163,1315075283132653572),(164,1315079681447600132),(165,106115691282594),(173,810742502202318980),(177,1116978477548609557),(178,88859885123832280323784710),(183,127008022798471),(187,1035923583082487942),(190,463922444504809551),(194,69827377856572),(196,46733808074805),(197,1480779323962796200058799742124041),(198,69826370871355),(199,68723436593188),(201,6678514081137014407303),(208,8523409190731657060548),(209,130857387614409),(210,123155771990037),(211,269902967459890680502558244892),(212,307041168638452088749129302044),(215,207994783005536658841307095046),(217,68725584339012),(219,262468980437398880948345708576),(220,102266259734690),(225,88253540411941717050294276),(228,1071984268623061157),(229,105016045478050),(230,16979255381),(231,9371648620263943888981),(233,1099009716289028292),(235,572025876515348512),(236,1040440377923149974),(243,4021858626415561875526),(244,900812294114689044),(246,73753035303677605863989370),(247,7416460411876467294344),(248,1044962119089774742),(249,123615801330887424781459462),(253,35738288988177),(255,35738154803217),(256,490938544308133925),(259,869296994543542434),(261,106115355779234),(262,47834460635158),(266,4021867631414518071340),(270,88255421988844984502124548),(272,106115422920873),(285,8523538497),(286,262470492295739760873408970758),(287,972894630990749843),(291,98966516703367),(294,490925348289396781),(297,104465954029718),(301,906210496653136089734894305340),(307,1139534415213011092),(313,1098979476296196244),(314,105561505751093),(315,544975690307805220),(321,2515281261345102890347479655743508),(322,1040455223679312073),(333,292758717542432797),(336,14905446626656480772125),(340,4501505510174121058354),(343,869298643609600157),(344,851279847053607069),(345,1139514621721690274),(346,1139514621251829917),(349,869298644079460476),(350,4990047236500344329195811218276518),(354,262470492295739762522475274272),(355,32039854998555396720312336),(357,1783483730917580844),(360,571992889958408224),(364,123707944042560),(366,15100510272),(367,127008023060646),(368,572024227247915055),(377,123709353959560),(379,80273342496835),(381,2150187986168168849249794175631432),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459208065542299652),(392,1459212463857246212),(393,7969952819276588228755),(402,954875284611965060),(406,119989097659022580941733892),(411,562985690300915729),(412,8043748802220925706402),(413,314467601055266502029913276420),(416,119688342114800850189107244),(417,1044962122311213191),(421,963883583378350214),(422,1035941177416278150),(423,1035945575865442438),(426,68726725025851),(432,954878033323925636),(433,544758000333999643855835906182),(434,1107983376008601623),(435,69823804988457783964074153),(443,1567320846287626268),(445,9003020020401812176924),(447,468425493705203782),(448,463918596079820822),(449,15053020595190753755202),(450,118211795648564),(451,923326993851793540),(453,468418346611146793),(454,932334193106534532),(456,68010268698602296885616785),(457,986377388634980484),(458,9076843046387410395302),(459,119860593524899),(467,609136625549358389136928161857),(469,9261310487120478986302),(471,46733271195701),(472,1842008532686258180),(479,40136536670225),(480,38387453479846891496267846),(482,7933005284632488460420),(483,10810269458237556883522),(487,1787969188669833225),(500,32040297616812779986280454),(509,14757823148216879308818),(526,990910679573102740),(530,1946337300),(532,9076811514592278274198),(534,1842008535035191302),(535,8559852238092166930452),(537,4990042282019735149658621567631559),(540,1463717712080592900),(541,122060287959187),(543,1013428127551529110),(554,9076843046387410583687),(558,628948498006931791020275802165),(559,562985691710447648),(562,117110136447109),(563,292768064733552672),(569,1002769818647417039808016850965),(570,571992890763640861),(583,136904701411492),(590,745559),(601,3837161480654375944197),(607,8117535783463230546077),(609,1013431976379195542),(611,73752555643291296035217556),(614,129757942939812),(617,1013431426018943123),(619,4095650118955552137298),(620,9076667380160198443158),(623,4058752127208774099017),(631,8781695141207319584934),(648,8302007728900605714580),(650,68726724976693),(653,107),(654,16913473660),(655,14647012043646870560774),(656,990910679573217413),(657,13758963876),(658,9194627137),(660,200118431744044),(664,14905446628855839596585),(665,124809201172684),(666,76473118397796776538341508),(670,13503588686185123004494),(671,1648386740299874350),(679,584377824726676274136057512110),(686,68726725238869),(696,3136216737647807332357),(700,119861063303365),(703,1112492474403037317),(710,1121523864994226360),(713,139099160354837),(718,140200686035094),(719,29139474219027),(720,17114652838),(727,3911101603527679721492),(731,1144037459043737665),(734,7181320242),(735,9999933505),(739,29140346839060),(741,130857454854319),(747,9335178535360335151292),(752,1013431426489106595),(756,2535563671855448907461402672087084),(769,32038969482774016138862596),(770,2804229396311381688324),(771,1751936540138848260),(772,1769950940997263366),(773,1787965337157812228),(774,1121526065158439108),(775,1751958533056086060),(776,1823994134176776196),(777,127008023036070),(779,74959156763273936035790868),(780,2109623158496576760461501847879684),(781,3252501),(782,207993875794555023565875363844),(783,3318037),(785,3252517),(786,292763115857453076),(788,3350821),(790,3252519),(791,1044936280432255139),(792,3350823),(793,1769972931565568044),(794,1787960941393371154),(795,1783483730447679532),(796,572025878461669447),(797,1819512527466643500),(798,1842030525603495980),(799,32038674262801896899411984),(801,1176501089039917271056484411686916),(802,269902968529932455462302138396),(803,14499618272979467206722),(804,88253983147315782721110020),(805,8523595835),(807,4021858607171692167176),(808,990910679573217301),(809,1013430876733325513),(810,3252549),(811,3318085),(813,70125372315538792245166215),(814,270245116848013317),(815,69825297096763),(816,14610298723675815641120),(817,17114652870),(818,14610298737421724516418),(819,3318097),(820,3318109),(821,4990022472863264538348701790576672),(822,563017029469773901),(823,80273342496875),(824,756685010740740136),(825,1062977068563013765),(826,1148522370530853014),(827,900800198816596040),(828,954843394345042004),(829,864771401797632064),(830,1135030266232430748),(835,1134987379439861884),(837,1143994578694602878),(838,963850593599782998),(839,1035908187637710950),(840,123155101302916),(841,810728206269186100),(842,118211795869897),(843,657604719426961424),(846,14563614787),(847,8523265057948509159574),(848,32038969482772366669971460),(851,119688268305299409180672066),(852,628938526804164957670267469974),(855,68725181653069),(856,9408947486809692741782),(858,97926828689894800309157892),(860,139653009891415),(861,73752813807623138194727004),(866,990910679572783237),(870,1823994134915096582),(872,1035937876733272169),(874,468430988847120391),(876,1324083581899038729),(877,8523358268),(878,12148088980),(879,2150098844208105591415721020260358),(880,56630687899667),(881,131400163369054),(882,463918595878494230),(884,7859209291242790887558),(886,572025877991931983),(888,210474592314386612064247398404),(890,990909030104375444),(891,1013428676904157317),(892,88859885128367218314510359),(893,572025876313808919),(895,9408852905719624155286),(897,1139534415213011077),(902,1044962122311188646),(909,554003234286264358),(915,88255237579957639766507524),(922,468430992672546863),(927,9408668237791386419350),(934,2150158270771006118241827769647143),(939,14295834787),(941,69823350874141),(943,2072663),(945,1044959371854258309),(947,1139540463667921060),(948,391848905266233373),(949,47831507435527),(950,1139529467276009619),(951,9002857885867424759941),(953,1116972980930379896),(955,262471096758649569837196681222),(957,382843355748802580),(963,3837242549296160636935),(971,2072640),(978,56630687973449),(984,68725584339004),(989,609136625549358389139478339666),(993,135252682408099),(995,134156258173124),(997,869298644079460514),(1001,572013783632502857),(1002,69827377741886),(1003,140200551743650),(1004,4685945929314257821783),(1005,122106193731489567527477280),(1006,9408812373322977894601),(1007,116011832107030),(1008,51682885394454),(1009,69827377725500),(1010,73752444949314405024301189),(1011,7969952822025367494789),(1012,32988906012701),(1013,8523726935),(1014,13540387581146570522690),(1015,8523368657784919367830),(1016,5704491030),(1017,127558852821167),(1018,1144032516342005844),(1019,1112492474403037332),(1020,7969952819276588228756),(1021,262470492037476332793191841836),(1022,9002970478057333629075),(1023,69827377872919),(1024,1013428127954018461),(1025,2150190453584585897409895756611588),(1026,8560307184677793996933),(1027,139103792021668),(1028,1071984270166769830),(1029,135252279582870),(1030,869299193432580246),(1031,1013429776953188487),(1032,47834460618772),(1033,64079746868077093224218708),(1034,9224371956933029240979),(1035,968375086901149846),(1036,7416460413525734768776),(1037,972894631594893460),(1038,121504424476732),(1039,1044959372659728548),(1040,74357940935341591244529842),(1041,8560262140434176311432),(1042,563000536660975669),(1043,274854729019115366590001463342),(1044,69823350833184),(1045,22542136090629),(1046,5839003656),(1047,262470492258846274375257702404),(1048,69827377741889),(1049,9002970490152766119957),(1050,8560172024452035813396),(1051,9002880403865561612461),(1052,314470321470415540720478142508),(1053,9224471042172615540923),(1054,32038895664264827462058000),(1055,9076897086833690337467),(1056,47833655287849),(1057,626471413061253001856599474333),(1058,10939777126),(1059,122604070346817),(1060,69827377856604),(1061,1787975785739788320),(1062,90713266470932),(1063,207993875794555024665588318212),(1064,562985691106377760),(1065,10133700616),(1066,9408965508355497230498),(1067,67626139820052),(1068,414377898519330836),(1069,563017029805252677),(1070,200118431744061),(1071,32947139699609123953328172),(1072,1071986469256175665),(1073,15973802153),(1074,108311895253074),(1075,32038674249289998237229062),(1076,58035080926042198874169384),(1077,563009333223923732),(1078,3837386685926861209641),(1079,981897982156111924),(1080,1044959372659425413),(1081,68725651431484),(1082,2150190453584401461496005454520324),(1083,981897982156275784),(1084,382843355278901268),(1085,9002839869819446468756),(1086,46732801359908),(1087,2751643665),(1088,69825901289545),(1089,1108012517094449353),(1090,69825297104947),(1091,123159933731020),(1092,5839003668),(1093,69823350931488),(1094,9335151509363181977757),(1095,29139809861637),(1096,563000534983155732),(1097,1107976772160757789),(1098,69827377356839),(1099,74357498236005666696560802),(1100,134156258173092),(1101,8560118009301034123397),(1102,116558701961237),(1103,604181237950603217833564741682),(1104,9002970464309477908541),(1105,1040437078246555688),(1106,9076811516241478590614),(1107,828761849185075333),(1108,134155989524643),(1109,990910129817288852),(1110,2039934),(1111,218257487486980),(1112,9002984003701568995476),(1113,68723839205405),(1114,468414496642506788),(1115,1135026966690889852),(1116,68725315903517),(1117,468414496642506790),(1118,47831507533831),(1119,1098984424568430756),(1120,4058752127208035762198),(1121,562996688168656916),(1123,8523409190731657134287),(1124,9076811514592278274246),(1125,118761685827731),(1126,6936804533563976507539),(1127,562979093835259945),(1128,614092010897349642291787120760),(1129,1139528917520589001),(1130,557138912068617926376649146470),(1131,1144052858179518559),(1132,972894630654935133),(1133,69825095983126),(1134,463922444504735766),(1135,40136536653841),(1136,140200686035079),(1137,15503909071),(1138,1035937873579024425),(1139,8117526774614708363397),(1140,69827377684542),(1141,8523538514),(1142,8523538517),(1143,628947897897755379608933548180),(1144,33551602663459632861003820),(1147,727940178934488086356751859717),(1149,69827377684545),(1150,1342316552),(1151,8523409190730717511816),(1152,2576175541549621358745259415650348),(1154,134155922415812),(1155,69827377872958),(1156,9298059818841827450941),(1157,981897982156210240),(1158,9003051559345247076557),(1159,1107991623957389462),(1160,7121294492298605027490),(1161,52231030439944),(1162,16912310332),(1163,7859249837935705792647),(1164,68725651243067),(1165,69827176046639),(1166,756690505009790997),(1167,1098981675319459988),(1168,1476534280),(1169,134155586609321),(1170,1098984424568430740),(1171,1135025313731870844),(1172,46732801130504),(1173,563000535318634528),(1174,68725651284027),(1175,468430992672219143),(1176,46731995906053),(1177,13154754729),(1178,6375858196),(1179,139101174407332),(1180,8523702366),(1181,69825297129531),(1182,139654956302400),(1183,8456732736),(1184,138546921832512),(1185,101166210342935),(1186,563009333223759925),(1187,1035951070872805481),(1188,990910129816895621),(1189,67623992074276),(1190,468418346611163177),(1191,1017930627264356485),(1192,69827377872961),(1193,108312969494662),(1194,40134926139412),(1195,68723839295520),(1196,127007888842916),(1197,1040449725718405270),(1198,968380035508904086),(1199,76170185763930494244798588),(1200,3837287601237500936200),(1201,68725181661213),(1202,69826370846779),(1203,1099005315826131108),(1204,16980435108),(1205,9408947493957323702462),(1206,73753182904654541010337960),(1207,972895731106521223),(1208,9076798001594171441302),(1209,50583642480708),(1210,14905446628856040955950),(1211,117110941851805),(1212,8523368657784785150088),(1213,4990022472863264538348701790502920),(1214,959366236432547868),(1215,549493036447842323),(1216,968391031363379333),(1217,1139532216055480348),(1218,1139534415614607388),(1219,972894630655205523),(1220,999917878962077831),(1221,999917878962102407),(1222,69823657410009289765077124),(1223,69827377872990),(1224,66498484090639526938181777),(1225,6198808639032118452264),(1226,8322211907),(1227,4021732521227411881988),(1228,269898736994379865885369737277),(1229,468430991934496847),(1230,8523358256),(1231,32989308690452),(1232,1148538315999994054),(1233,2089209),(1234,563017030878896181),(1235,68010268698602297355378833),(1236,123157382602773),(1237,1035950524204638342),(1238,122601385640006),(1239,604179122219675351011686326332),(1240,127556503502957),(1241,8302003224201265709204),(1242,129757943079075),(1243,972891882211803272),(1244,135805256892580),(1245,134155922342061),(1246,1099005867595309229),(1247,292763115857379348),(1248,136905037242564),(1249,959367887847833733),(1250,9076770979996407218326),(1251,6678478045741919027240),(1252,8302025742198797688897),(1253,123158188253271),(1254,864790093025173556),(1255,47833252274185),(1256,828761849185149061),(1257,1139529467276370068),(1258,1139531116745236676),(1259,591805464962424588981524570308),(1260,5704802357),(1261,9224480056519031406770),(1262,1126036811544150194),(1263,139102583783488),(1264,9003002018649834406021),(1265,3557007382),(1266,8523364153085176357026),(1267,8117540287063193264261),(1268,810733704968315012),(1269,5839020054),(1270,1139533865859850268),(1271,4464440867097980248072),(1272,66525352976425),(1273,8560239617486827618436),(1274,65894242622850078675615876),(1275,15089828501748629823497),(1276,846777897163571333),(1277,8117526774615043907717),(1278,9335065929974743187604),(1279,17046528094),(1280,1076417492459208774),(1281,16980017204),(1282,9076798002144061571207),(1283,604184865207686419244234604676),(1284,8560262141533687939208),(1285,1013427027636887700),(1286,118209849376915),(1287,8117526774615043711123),(1288,9003002018649833898131),(1289,972894630990479507),(1290,65894242622850079749456006),(1291,57179504140296),(1292,4990042282019735149658621567631494),(1293,69827377520690),(1295,109959283499049),(1296,9371981927318366920809),(1297,1107983376009314367),(1299,8486403092796035375156),(1300,8560302678878136598664),(1301,968378385436033174),(1302,1764777632416431791403032438349832),(1304,101167217803412),(1305,8560262142083443753095),(1306,119860794826885),(1307,3837251568588701106181),(1308,1946337288),(1309,5838708744),(1310,40134926114836),(1311,563017029805056045),(1312,1044934631164813478),(1313,9076811516241478590662),(1314,52232507088949),(1315,1103503968993730758),(1316,73752592545788292178264270),(1317,1134981881210241096),(1318,200118431686700),(1319,22541934690321),(1320,12886081569),(1321,9076694405056497369223),(1322,995412629462950021),(1323,4685968447862754230310),(1324,8560302678328783478946),(1325,968382232652865668),(1326,9076667380160198467753),(1327,562985690569449504),(1328,562985691710226461),(1329,59927746158624),(1331,609133602681357510002217107588),(1333,1108013067185733795),(1334,127007083225174),(1335,139102583685172),(1337,15503483004),(1338,64383048432317400448213100),(1339,8560248606540583379004),(1340,50583239294995),(1341,563000536660934676),(1342,562996686692261908),(1343,69827377504309),(1344,1824004582758588422),(1345,382846104058011670),(1346,8117540287063797563573),(1347,5756041750219114340360),(1348,74357239927539943622721671),(1349,574469468081893935421320233092),(1350,1099005867595505860),(1352,127558852591782),(1353,68723033800733),(1354,17047232638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614020,get4 s2614020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac0ac85510995 0x2ae05885970982 0x16c18187630695 0x5cc2a581f10e1a) (w 0x3410f84c10156 0xd9410640ab8162 0x29ac5398327120e 0x4ec42286eb0dce)) (q (w 0x135405885370156 0x232055c21f0b52 0x165c4de408d8eae 0x15e454680168163) (w 0x97413f858907fe 0x87c273834b00b6 0x1fcc05881b90b2e 0x16a4055808d0982))) (q (q (w 0x21c4180412f8a86 0x254c0e941f1899e 0x4bc276817503e2 0x23400685970982) (w 0x7c2097c5a90156 0x13a40ba830302b2 0x342cb84c109d6 0x5d62d480ab011a)) (q (w 0x154c1b5844d0d21 0x1d8c18b83030992 0x2340ba812f0686 0x165c26085a90156) (w 0x1544274408d801a 0x5644a983030992 0x16a4260800d03e2 0x1cc4f740ab8b2e)))) (q (q (q (w 0x26d42a884ea825f 0x16a426080ab0276 0x16a41a484548157 0xc842a1801082eb) (w 0x6e441081d30602 0x13a453581730076 0x165c10f85a909da 0x2340ba80ab001a)) (q (w 0x208444b41738982 0x56426783210022 0x87c2d4803b0606 0x5d4055800d0b2e) (w 0x2340b983450982 0x4e44548a06801b 0x5cc19f800d001e 0x130404681750156))) (q (q (w 0x912006c4fb0b2e 0xee2cb81550582 0x52c3e58155117d 0x1cfc477408d8b2e) (w 0x29ea055c21f10f6 0x15e42644173853e 0xd41d941d38b2a 0x106c23f8246806b)) (q (w 0x209a0f8c3ff0842 0x17740ef83c308b6 0x173448a82eb0bbe 0x1f8c2d989a5074a) (w 0x120c07942358532 0xc5c4dd423988ee 0x9c40d342418b2a 0x4960608124834f))))) (q (q (q (q (w 0x174412d83a50fd9 0x174c22d85b30fc6 0x241c3ea83c30b66 0xa642cc86d28493) (w 0x17bc377424b9142 0x14ac285876684b7 0x912138c13f0272 0x103436985970d76)) (q (w 0x4e409e80b50192 0x276a09ec309027e 0x168c358413f8b2a 0x9f61328a5c84f7) (w 0x178a140c7770829 0xb062d885611402 0xa7417581c10ba1 0x21241cf81e685d7))) (q (q (w 0x16643fe41e786fe 0xcd616d880c8643 0x6821a5c4031511 0xff44d941a18892) (w 0x23616d808c86cb 0x69a1bfc4f710d9 0x146447841a78a2e 0xe761cb88d48713)) (q (w 0x167a055c2730155 0x16a415e42738172 0xeb603986a0857b 0x1efa201c2f91459) (w 0x1ce2203c78b09e6 0x9940ca44098192 0xd4291440d8422 0xe9c3a840358a5a)))) (q (q (q (w 0xdc27883f10c02 0x1eec0e684c10b52 0xdc27883f10b52 0xc5448243a78982) (w 0xbee4ff82fa88ab 0x1ec42ae899912e5 0x11be1f8837908d6 0x1d4a059c2270165)) (q (w 0x1f442d6860108ba 0xe9c2f7873b039a 0x219426643a7801a 0x612273c1510dba) (w 0x43427382870a4e 0x135e26b898e89cf 0x9430244f7894a 0x40407380ed0742))) (q (q (w 0x49c08e84110826 0x1f62073c3f10186 0x1b74204449b8936 0x12840be4409816a) (w 0x39c24d84090506 0xfc42f787d105ba 0x1c7c3ba87c506a2 0xdc1d387bf09ea)) (q (w 0xa740ff40e7839a 0xe9c2f787c082fb 0x43415881ce83ff 0x1c142d6845d0e76) (w 0x8240b38a40839f 0x1d4c22e81cf0e76 0x13d42f786010e42 0xdc27885ad03fe)))))) (q (q (q (q (q (w 0x135c17d41cf81ce 0x11bc33686ed094a 0xdc0e785d90b66 0x39e073835107e2) (w 0x2662de80990ad9 0x73e38484f90e81 0x7fe3c584f90e3d 0x1c1a104c00d0e51)) (q (w 0x82610484f9001a 0x83404c80a10479 0x2044208835308d6 0xbe401b866d07e2) (w 0xfc437685b31022 0x289c06485af01da 0x13cc3dc876509ce 0x101c36884f107e2))) (q (q (w 0xdc1d38a21039a 0x1e0a04cc5ef01ce 0x2884203809909ee 0xfc407385ef074e) (w 0xe7204cc037039a 0x6844718285062a 0x116c2e940a189aa 0x52c12a40e78b6a)) (q (w 0x2643a240ed84be 0x1fa20d0c74f0e86 0xc6c267420d854a 0x12b4502428589fe) (w 0x120c43b42f98b46 0x34c50842fb88ee 0xe761e7863686a7 0x263a1d3c3bd0c71)))) (q (q (q (w 0x6e21ddc3bb0772 0x10262c382251246 0x139222ec75f0e3d 0x291a0f0c1e103ca) (w 0x3ac1c041e58866 0xffc23b86528703 0x88410381948867 0xaf2135c26b02a2)) (q (w 0x1f3215ec16d06ce 0xd9e3da851d0132 0x11be3d480a10f69 0x8942e483ff027d) (w 0x1fcc44181b9116e 0x90426087010b52 0xd9c3cd859508aa 0x7fc38f84f50f7e))) (q (q (w 0x13d43df846f09e2 0x1bd209fc71f03fe 0xaec45f41ff88fe 0xfcc1fa823c8577) (w 0x205a237c4150822 0x13c0c9449b843e 0x12fa0c9c3350d0e 0x11b416344bf8926)) (q (w 0x27dc08044d788d6 0x15dc20444e781f6 0xf3c4b0835c8813 0x14fc34186850c8e) (w 0x21bc1a688c889ef 0x152e4258660869b 0x212a165c84b0595 0xc7c20e4551823e))))) (q (q (q (q (w 0x7962ba81e4863f 0x6da2a9c5fd0e5d 0xbc40f456185a2 0x15722cfc58513e6) (w 0x157634083830a52 0x16cc42481a70ba5 0x16be2ca8898834f 0x1cba2dac4f91299)) (q (w 0x1cec4e685bd8c02 0x3c41a481d88b87 0x844506889b0d26 0x766282816d04ca) (w 0x241c2c4858f0e71 0x89c12e82c904fe 0x1a4c0dc840501de 0x9fe3698153029a))) (q (q (w 0x9fc4b489510e71 0x218c0b783950a6e 0x14140ec87230982 0x170c39685a902da) (w 0x1a9c0d3416f8e76 0x24d416b884b0186 0x263c16984a70226 0xe1439587250e66)) (q (w 0x280c39c89070e0e 0x1cec2e1872d0a6e 0xeec2ae41a782de 0x25a40a487390c52) (w 0x5040de830b061a 0x5fc0c085b506b6 0x13ac274815d064e 0x1ca4104807309f6)))) (q (q (q (w 0x1ccc26081a70346 0xe1439585a90e4a 0x1cdc39d85c30e5a 0x5be2a9816f0e0e) (w 0xb1a0d3c3ed0975 0x26b42f141d98776 0x5ba104c58307de 0x18da0b7c72f0bde)) (q (w 0x1041a6427f83f2 0x2a041f383db0972 0x293428684150abe 0x21241cc87070a4e) (w 0x17a441c86811096 0x127c31e863b0c6e 0x1f5448d85370a72 0x1ce42d9890712ae))) (q (q (w 0x7dc36d81bf0bee 0x1cec16981211052 0x1cc439287330bde 0x5be39785ab02de) (w 0x5bc39680990e5d 0x95a0b7c5530e6e 0x23ec396434d8812 0x1cac1c28a6f0e72)) (q (w 0x77c272416f82de 0xe160f082ef03b6 0x5bc39d85ef0e5d 0x10c6075843082df) (w 0x4da1a6c3350699 0x16f4391413780fa 0x129c162416f82de 0x60a162c49f0226))))))) (q (q (q (q (q (q (w 0x22a25cc0250056 0x1c4490408b83aa 0x157624389a68aa7 0x216a2c4c7cb02dd) (w 0x3540c945bd8742 0x166436e84650576 0x5443808221040e 0x2d407c41938ebe)) (q (w 0x1c042cc87cb124a 0x292a103c9770d92 0x3fc110c05f00e6 0x94c071811b0816) (w 0xaee4bb86c904be 0x90c0a0822102fd 0x5742cc840b016a 0xb6c12f821f0576))) (q (q (w 0x4fe103871f027e 0x3e2103c0d512bd 0x4fe4bb86c9027e 0x952110c5ff0f99) (w 0x4fc11042bb811a 0x87c4e18926827f 0x2344ae42218f52 0x97c09f87a90442)) (q (w 0x8430e413f8e02 0x130427d80b08443 0x17741e1885e85b7 0x1a743b844658faa) (w 0x181626089228b87 0x18562ca890d1215 0x18541ff85c91075 0x181426086d70372)))) (q (q (q (w 0x140426087f30b2a 0xdc22e4c8630796 0x340b7460593ca 0xc7e241831e8c3b) (w 0x18e63d483670f35 0xf12323c0d90fc9 0x17162e284af102a 0x265a330c2911231)) (q (w 0xcf41b543a38746 0x9ae488826a8cdb 0x10540a285bd132d 0x5ba341c5cf10b2) (w 0x86c4bf468584be 0x1a7612f849a8d27 0xc6281833f0061 0x2162350c2a50309))) (q (q (w 0x14dc3f546b18192 0x14402782528d77 0x296c181836a8da7 0xdaa36ec0f101de) (w 0xce400b801b0602 0x112452c86dd0852 0x10fc00b46eb8b56 0x16ac22480f10696)) (q (w 0xf9c28586ea8e0f 0x1c8e4bb816e8e1b 0x614392c1c50465 0x18043c047298546) (w 0x9ae135810c8e57 0x1ea431c8193027d 0x64e046890e827f 0x174c18c80dd11b1))))) (q (q (q (q (w 0xae436188b90f22 0x97c3b785b3050e 0x1e42396c597043e 0x2941bd88b9047e) (w 0x8fe2cb872d0d22 0xc84143881d0de9 0x97c34880af014a 0x87c37780ed00b2)) (q (w 0x109c11f84531386 0x3b402c85b304be 0x29f2057c21f0dde 0xa1c15c86c3034a) (w 0x1a444c0879113f2 0x164057879f01de 0x1bbc10f825f01da 0x87c12f88cc815f))) (q (q (w 0x1a4402c82ba834b 0x27e4377821f04be 0x97c05782b7034a 0x25dc3614059843e) (w 0x251c01b80f90f22 0x2d4348804f1032 0x97c3fb857f034a 0x16ac3cf82510b52)) (q (w 0x15437181f4815f 0x69623486f480ab 0x1a4405281f58fc6 0xab410584a500aa) (w 0x22e43c886ef0f96 0xa1c0b782b90d86 0xc6406e89ae80ab 0x1b0c45c879100aa)))) (q (q (q (w 0x1e7c05782870572 0x15f42d5824f04a2 0x1560b780590ade 0x27ec0fa80d50d21) (w 0xdc2e9879108d2 0x94c4a3879f02e2 0x52c19a857d0b56 0xadc3e584d90d3e)) (q (w 0x1bbc10f825f050e 0x3e436140598b66 0x2d42d5879f12ee 0x251a057c25f0fee) (w 0x1e4401b84f104d6 0x16ac2d4879f015e 0x16437781930dde 0x18042ff87b500aa))) (q (q (w 0x1eda02ac16f0e56 0x15430080598be2 0x1d7c3d040558bf2 0x3e63af879e815f) (w 0xeba0b8c5b31349 0x25d43ed41938512 0x102415e41f585a2 0x1fcc13485550c5e)) (q (w 0x222105c4c109fa 0x10144ee408988c6 0x13040ba8953044e 0x82c09a423f89fa) (w 0x82e2b289a4826b 0x111c3a385b70f3d 0x14744d185ff089e 0x5c43db424f8bea)))))) (q (q (q (q (q (w 0x8b20b8c16f0e8e 0x9460b782990416 0x1d0c3a988ed0e89 0x5040b8844b04a2) (w 0x344e0848f0a4e 0x17d428e89a30bfe 0x26a43bd4171849e 0x17f43a387910532)) (q (w 0x5bc12781710612 0x17d428e85ff001a 0x296c044898c82e3 0x1834265803d047e) (w 0x13f42c581ad0a5e 0x221a044c4c11346 0x6e429682251042 0x166c471808912da))) (q (q (w 0x130427e87f3001a 0x5c42fe86ef0bea 0x23ec3cf400d8b16 0x17f43a387b7001a) (w 0x17fc4d185f50a3a 0x3409a8862801b 0x22614e863c801b 0xd0a09ac20b045d)) (q (w 0x11ec00841718b0a 0x1d7c3bf41ad8916 0xd14404420b8f16 0x35c40942258a86) (w 0x1b743f7423f8d7e 0x9460b48394849f 0x94e11180d50489 0x1de03d80770d15)))) (q (q (q (w 0x285212fc3ff098d 0x9a61ef83d7101e 0x1c7a135c01113e9 0xaee38482ad9326) (w 0x9aa15ec3e5134d 0x9342e8426b802e 0x1004134424d8546 0xc5c219865306ea)) (q (w 0x341c0871684d3 0x1644053841e8643 0x5ba053c5c108fa 0x8e452442b98572) (w 0xd0e19188b0866b 0x1c821bdc0d91291 0x31407e43818be2 0x1b3431d43d780da))) (q (q (w 0xf962f7871487bf 0x13ba223c52f0a9d 0x180438a44538a06 0x11f647186d088c7) (w 0x5ba247c80102dd 0x21cc4b140db81b6 0x13be14c8890898f 0x382111c22302dd)) (q (w 0x38624381ad09a6 0x1c82269c5951219 0x1acc3ad84fd8bde 0x155630087088a87) (w 0x3044df45438a86 0x6f44a5457f824e 0xa5453182f1134a 0x22dc14f890a837b))))) (q (q (q (q (w 0x8dc0cd407580ea 0xafc0b74237832e 0x90e121816e857f 0x5ba131c26302dd) (w 0x9140b742b7856e 0x37e11480de848b 0x5ba2cbc59702dd 0x3440b740d781ae)) (q (w 0x35606a816e81a3 0x5ba06ec0dd02dd 0x53c0b745998b32 0x986130816e829f) (w 0x5ba10fc21f02dd 0x5540b7415182a2 0x5660ac816e82ab 0x56a136c22904d9))) (q (q (w 0xb0c0b7415b8452 0x166e11488688587 0x5ba158c2b102dd 0xacc0b7459d8b3a) (w 0x16de468816e8567 0x5ba2e0c8a702dd 0x24dc0b7462f921e 0x1a7e48f816e8ca7)) (q (w 0x5ba366c92502dd 0x25f40b746e38fce 0x1cb64e3816e8e57 0x27ca397c9d102dd) (w 0x28c40b747318452 0xd8e1b1816e8e67 0x5ba374c6e902dd 0x8a44d4473791ce)))) (q (q (q (w 0x7be0f7816e8e73 0x25b2086c10d02dd 0x8a429a473b8452 0x1cfe3b1816e8a6b) (w 0x5ba3b1c22913d1 0x261c0b74767950a 0x1dde470816e8edf 0xd2046c08d02dd)) (q (w 0x2ac0b740358452 0x2c6058816e8157 0x7c201dc03b02dd 0x8a412341f18452) (w 0x1dee4e1816e848f 0x5ba076c0ed02dd 0x12fc0b7449b8936 0x167e114859e897f))) (q (q (w 0x5ba09fc13f02dd 0x81c0b7425384a6 0x8fe11f816e840f 0x5ba3d8c2291515) (w 0x1a740b742db85b6 0x1ee641b816e8d3b 0x5ba070c22901c1 0x8c43c416f846e)) (q (w 0x13041424025804a 0x259c26084ff0a6a 0xeec1d3835c8453 0x3342b88232846f) (w 0xa1608786fa819b 0x21e04383150765 0x4921d9c10f0fa9 0xa1c12244ff80e2)))))))) (q (q (q (q (q (q (q (w 0xff42ca8a488a6b 0x168c4b845718886 0x2945028a668df7 0x168c1fe870313fa) (w 0x1c0e221827b095a 0x1f72044c28d0111 0x24023ddc3fd088a 0x4438647cb8b66)) (q (w 0x11dc24186950bc2 0x10a400841318262 0xc6c01785231372 0xd9a2f0c4490dee) (w 0x172452141cd839a 0x12a430a43678b4e 0x17261fe8443118e 0x185624184771215))) (q (q (w 0x46425d83d30b69 0xd9c384807301fe 0x290c07183270c2a 0x231c3a085c9114a) (w 0x169c1fe84430262 0xb721b3c00d0e9e 0x102412e82c9120e 0x218c12884350a6e)) (q (w 0x169c36b84c10c26 0x228c28284ad0ea6 0x2840e7425182f2 0x19ea006c00d0e9e) (w 0xc4465824f02e2 0x1b5c19f85030892 0x14dc4c782d88063 0x3a430c417189d2)))) (q (q (q (w 0x14b42668a830282 0xd6c184830d0c3a 0x19ec04d8171064e 0x169c26a873d02ea) (w 0xc43a080730ea6 0x12a4485800d07c6 0x1d0c24c84ad0956 0x26e128870906ce)) (q (w 0x50407480e50c31 0x187429684cd1506 0xc9c00f835b0612 0x135439e81710136) (w 0x13043a080730b4e 0x12a448583e30062 0x944384800d0932 0x1d0c25584ad0ea6))) (q (q (w 0x193a006c4fb06ce 0x142c264401f8286 0x14a2018c3150a5a 0x174c4d2809b874a) (w 0x18c0c141718532 0x143c0a884cc8307 0x142c51a8374839f 0x67c04d8514849f)) (q (w 0x67e2f887448137 0x55c26881d5007d 0x55e2b285d0807f 0x74a0eac3a9092d) (w 0x94624b85330a56 0x61e0c8818704b1 0xfac36181250d49 0xdc41b5805f07ce))))) (q (q (q (q (w 0xd32092c50b062e 0x9940a581370ec6 0xc5c499850b0eae 0x275412842598422) (w 0x1a54285831711a6 0xd3624280f885b3 0x25641d4c1411525 0x1ed4361867d069e)) (q (w 0x4021a6c34d024a 0x1fc30083e394a2 0xbc0e880b502b6 0x15f44dc84c91036) (w 0x142c18b85950af6 0xc0a204c2f300be 0x2564441802f0036 0x56a21ac7570982))) (q (q (w 0xf8a0c3c1c9030e 0x25203fc05f00fe 0x1fc0408559096e 0x2d40c384cd0116) (w 0xc0c50980a50152 0x142c1f389d70eae 0xd3c1e68601062e 0x10cc2418409086a)) (q (w 0x1fe092834d05e6 0x1f4016859f1035 0xbcc03f802d862e 0x148a03fc50b069a) (w 0x10ec23084970752 0x142c3ab802d0606 0x49436182d90f6a 0x1332045c07f0262)))) (q (q (q (w 0x10ec1c980390aae 0x22c1ba81d508c2 0x1fc099813105b2 0x1fe28583170eae) (w 0x1e401882f3092d 0x206c4e987b10b0a 0x1fc005824703e2 0x2e28583170b2a)) (q (w 0x1614200880501bd 0x1654005841b083a 0x5a005c50b062e 0xc1401880791412) (w 0xd4c2c283ff0e62 0x16543ab841b0d8a 0x1fe005850b062e 0x1cc418283d9122d))) (q (q (w 0xc5c3ab840104d6 0xf64336408b8a16 0x34c3484095802e 0x254243808b1036) (w 0x2c03f849108fe 0x93a054c3170a16 0x1fc23f80a9005a 0x2e28583170016)) (q (w 0x9ac04a873f0719 0x1fe440d825f0b0a 0x142c2ca875701b6 0xb618b800b0ede) (w 0xdac3b383e704a1 0xc0c1c3838d060a 0x2c3b7850b0eae 0x28ca03fc02d062e)))))) (q (q (q (q (q (w 0x1b8a04ac09507c2 0x1fa054c73f0b0a 0x2c0548317012a 0x293c38a407f8a16) (w 0x10cc01686c30d4a 0x28cc1f5881b016a 0x1d5c28580a90726 0xffc18b800b0ede)) (q (w 0x156c0b7402d80fe 0x14c02e802d039e 0x1d5c05483931466 0x1fc1ff881b0ede) (w 0xb618b850b0016 0x404029c11f0d49 0x10cc016837100be 0xfac1ff881b016a))) (q (q (w 0x2a403f83931466 0x142c005876f0eae 0x36c0ff400b862e 0x48c05a81a4805b) (w 0xc5c14c883500ff 0x1fe03f82328153 0x49620083ff04d5 0x206409b816b0d21)) (q (w 0x142c41a87470422 0x1bd423f86c2826f 0x1d1a0c3c0b50182 0x61c41a813704ca) (w 0x221c1b4850b062e 0xf6409280f90f6a 0x2c226844507c2 0x156c130819c834b)))) (q (q (q (w 0xc5c0d28151039e 0x69600583690a16 0x75619b80550e8d 0x754016c02d0d85) (w 0xfac352888706a2 0x1c5422280f90f6a 0x11341f083d9024a 0x61c47e41d58016)) (q (w 0x221c38a806f03aa 0xf6409283eb0d4a 0x1be005844d07c2 0x6720eac47f141d) (w 0x844549814104ca 0xc5c0c388350e8e 0x7c6005844d0a16 0x354129852714e9))) (q (q (w 0x16540f88151039e 0x111407c87b5062e 0x6940ea86c306d2 0xf64092888700de) (w 0x1be005844d07c2 0x1a4403c8265026d 0x11fc0ea86f501b2 0x142c0c388350e8e)) (q (w 0xc5c22280f90f6a 0x1742092c00b089a 0x2a4c2b281411362 0x49436182a5041a) (w 0x3e43da850b062e 0x496005844d088a 0x1d1c0b781f71165 0x1e41b781ef00ba))))) (q (q (q (q (w 0x1bd439b80d50d22 0x113428583170eae 0x14d42ea405d8016 0x165402e84690832) (w 0x111407c87b500de 0x73c293800b089a 0x54440f8587062e 0x494016850b024a)) (q (w 0x2b2016c00b089a 0x176005844d01b6 0xe34056c0790cb5 0x19f437a873701aa) (w 0x544291888700ba 0x1bc28583170eae 0x2c226844501f2 0x9643a3405d805a))) (q (q (w 0x11143cf86c30ed2 0x4960bc800b089a 0x49406c80d30719 0x142c03780ad0eae) (w 0x17c43a34125862e 0x21243db8945026f 0x149c09286f508d2 0x26e429184cd110e)) (q (w 0x3e43da850b062e 0x113402e802d088a 0x2a409b41258016 0x111407c87b50a16) (w 0x504005844d00ba 0x1aec2af416f824a 0x1bd423488490a4e 0x1d1c361821101a6)))) (q (q (q (w 0x1e7c3db80a91526 0x17422280f90f6a 0xe340a0800b089a 0xc5c285806f015a) (w 0x5bc09281530eae 0x1fe14c807e8153 0x1d1c108827d0a9d 0x14b42bd858700fe)) (q (w 0x2a4443803108aa 0xb402e81250282 0x1ed4037850b0b2a 0x2c226844501f2) (w 0x253c0458150805b 0x16141ff881f0062 0xb62858595005a 0xf2c42a86b90855))) (q (q (w 0xfc1b783270792 0x1cc42cf803104d6 0x161420083ff082e 0x16543ab858307de) (w 0x1e7c037850b062e 0x2c226802d088a 0x11a442480588063 0xe60ad80390dea)) (q (w 0x1fc3a385270a5e 0x1ed4018802d0282 0x2c226844501f2 0x57417a8254807f) (w 0xc9c1e584e30abe 0x19cc017814b06de 0x12f42c3857b0eae 0x165428583170992))))))) (q (q (q (q (q (q (w 0x151c3f587b680bb 0x1740ad81c90a6e 0xfc3e387ad128e 0x1bc28583170b2a) (w 0xb40a0807f0e8e 0x1e7c07c87b50062 0xfe005844d088a 0xd42488a930d85)) (q (w 0x3e43da806f062e 0x2c226802d088a 0x6ac1078446806b 0x11fc37a80d902b6) (w 0x1bc2858a930d86 0xc4016807f0e8e 0x221c22280f90f6a 0x2c2268141006a))) (q (q (w 0x149c01c4035807e 0x1d1c01a87c70482 0xc5c2ca814100fe 0xb422280f90f6a) (w 0xd6018800b089a 0x1d1c2b588eb00b1 0x1ed43cf807f0462 0xc40c3844501f2)) (q (w 0x4da01cc00b089a 0x138201fc79f1112 0x1a4c401860b0682 0xfc3db85b30a2a) (w 0x1dac01c8143028a 0xc43d78761030e 0x149c40f84bd128e 0x1e7c2858317099a)))) (q (q (q (w 0x1c5401a89590f5a 0x111407c87b5005a 0x97201cc00b089a 0xcf41b78051009e) (w 0x52c06c80d30d22 0x1b0c23487470dea 0x16cc3508849134a 0x26e4018806f0eae)) (q (w 0x14bc293881f0b0e 0x1ed42858317099a 0xe4443844501f2 0xd4291800b089a) (w 0xdbc29287468063 0x1f5c2f183c90be2 0x221c01887b70a8e 0x13342c0852f0072))) (q (q (w 0xd44dc8523103e 0x1bc28583170eae 0x2c22684450f3e 0x1114292879e8063) (w 0x294a01ac00b089a 0x16040f6403980b6 0xb0410485e306c6 0xe41a789ab0a8e)) (q (w 0x1d1c01a836f064e 0x87c3eb87ad128e 0x1d5c1a8861d00aa 0x1bc28583170b2a) (w 0x111407c87b50f3e 0xc4005844d005a 0x14bc0aa84cc805b 0xd42d2802c806b))))) (q (q (q (q (w 0xb618b850b0062 0x1e7c1a880551395 0xb43db8031088a 0x25aa016c00b089a) (w 0x17c43e740318af6 0xb422687b2806b 0x4d2005c00b08a2 0x22f4216402d8532)) (q (w 0x21d4118403f89ce 0x134c079404f82f6 0x166368847d00a3 0x278420f80a514cd) (w 0x8e4214834b0952 0x11f402c85a70b2a 0xff409886cf0da2 0x4640d340598886))) (q (q (w 0x76202dc0fb03d2 0xc241ad835900e2 0x79c02d80b5083a 0x1c8405383270e3e) (w 0x17bc1a584a91192 0x1c2c367871908b2 0x169c098870f00b2 0xff422188c70472)) (q (w 0x107418f8a5a80b3 0x4c4367805b016a 0x14202ec0e30886 0x110c1fe88c700b2) (w 0x3642a1405181c6 0x3bc338831f01ba 0x110c25580f301e2 0x180408e870880b3)))) (q (q (q (w 0x7a41f6855d0d66 0xe72037c4430262 0x22cc49580ff03ba 0x11a4093892d14c2) (w 0x1664300841f0e12 0x1c2c38c80b70182 0x27f438f81310e1e 0x1fe22183fd016a)) (q (w 0x1acc2ae85530d31 0x38c03783db00fe 0x1be22181310e1e 0x1bc11c805d01e5) (w 0x15bc0f2405980b2 0x12a402d80b5083e 0x14402c838f08ee 0x4c422183fd01c6))) (q (q (w 0x155202cc4c300a3 0x27f438f87d505a6 0x9ec390844307fa 0x16e02c849900a2) (w 0x36406980390ce1 0x1c7c3ea85430592 0x15dc2cc8591138a 0x9ec39084430ade)) (q (w 0x16c02c849900a2 0x16425584a9066a 0x1c2201cc44307fa 0x117430084fd11f6) (w 0xe601c871300a3 0x264202cc1550489 0xe438a405b8922 0x1762fe87148073)))))) (q (q (q (q (q (w 0x267a01cc0390e3a 0x20c438f406f8512 0x22e2fb871480ff 0x1fe38a855500fe) (w 0x19c439681590d3d 0x29622487070876 0x1fe38a807f09f9 0x622053c0c911bd)) (q (w 0x2a614c80c9085e 0x6e2056c5410e41 0x169c26085cb107e 0x1b3c297852d01e6) (w 0x169c26084e9068a 0x18740e4873a81a7 0x1324265803d06c2 0x1304274803901a6))) (q (q (w 0x2a42aa403d8b4e 0x165c2c7871f0e2a 0xf601c8711007a 0x291448340ad815a) (w 0xe4388807f015a 0x21e201ec03d0a6e 0x132426583090282 0x17dc38f40ad8192)) (q (w 0x187438a803d01a7 0x241c069403d89f6 0xf438b853b05ae 0x119c17640d38e2a) (w 0xd7c197851e81b3 0x103c35781e707ea 0x21245268529082a 0x1b641ae412589e6)))) (q (q (q (w 0x20e41de83b909ca 0x494236845b0bd2 0x18cc31b86810c56 0x13cc146829d0112) (w 0x8541e1818c824b 0xb4c175413590be 0x39c3f1846d026a 0x18043848125030a)) (q (w 0x22c38f85b30e2a 0x1c6402e871d01a6 0x1fc01c87110e16 0xe0a02ec03d0e2e) (w 0x1c6a045c49f094e 0x1c22069c91b03b6 0x292092c71f12a2 0xa641c185970732))) (q (q (w 0x1c6414380890576 0x222c38f87090e16 0x12ec08c81250a76 0x1c5422485f707ce) (w 0x1fc24c849f094e 0x118c384803d0e2e 0x1c8201ec05d0e1e 0x1c5201ec03d07ca)) (q (w 0x1c4401e87130132 0x17b438a405d8072 0x1c8202ec05d0e3a 0xf4389805d094a) (w 0x5cc359403d80fe 0xf423480390e22 0x1c5c368873480bb 0x149c38c87c7042a))))) (q (q (q (q (w 0xfcc184830b08ca 0xa4c46184150ace 0xe042d985d3054e 0x1c64435805d0e12) (w 0x165c01e84690e16 0x1c7438786b30196 0x247401c87110bfa 0x11ba02ec0390e22)) (q (w 0x49c07d81010086 0xe43888719123a 0x3cc1da85fb0e12 0x17438f848908f2) (w 0x1acc01e84690e1e 0x1cb4020846e80bb 0xe43888719016a 0x1fe25a803c8083))) (q (q (w 0x1c842d8854d10a9 0xac415f87e30ba6 0x19c40ac869f050e 0x166c2cb86cf0876) (w 0xe4388803d08d2 0xd1c4c4408985ca 0x10403f8089014b 0x1c7404c87130956)) (q (w 0x122c23d80f3076a 0x174246871f0b36 0xb94387803d08d2 0x29203fc0390e22) (w 0x1c4a044c4ab0896 0x11ec07980890642 0xe4388803d0916 0xe419087108113)))) (q (q (q (w 0x296387807f0e26 0x98c21d872f0ce1 0x294255844b043e 0xb942cd807f0112) (w 0x1c3c23480390e22 0x11ec079848d0e3e 0x1fe01e805d0916 0x11a42cb80410d99)) (q (w 0xc2c1e34041807a 0x1054015814707e6 0x10406486b10822 0x71c143870b0e32) (w 0x11a442485b30ba6 0xe43888381007a 0x3cc1da807f0e12 0x1234245847b0e3e))) (q (q (w 0x1c54387803d00ba 0x14602887148083 0xaec0d6848b0dd5 0x118c1f387e314b2) (w 0xf423486cf0a16 0x14438987150082 0x38c3f8405d8b9a 0x11e435980f3087e)) (q (w 0x17438f848d0912 0x1c4c01e80390e22 0x176020871500a2 0x21aa03fc50b0081) (w 0x13340d68527123a 0xc6c0ac807f14b2 0x1c7c4c5843b0ce2 0x17439084ad0bca))))))))) (q (q (q (q (q (q (q (q (w 0x11a401c87110d9e 0x1443898449007a 0x131a02ec7150082 0xe438886b3055a) (w 0x10fc079407f8b9a 0x1c7c071848908f2 0x118c384807f023a 0xf423486b3123a)) (q (w 0x14438980390e22 0x166a020c0410e2a 0x1c44246871f08c6 0x1c5401e84690072) (w 0x91201cc04100ba 0x13e4033403d816a 0x14e425083c08083 0x43401c40518776))) (q (q (w 0x19e0a8803880bb 0xda03fc19d0071 0x66401c408989ea 0x3ce2a28452814b) (w 0xa086c3c30711 0x10c176857f03ba 0xa5c08080fb05e2 0x30c53e411d8182)) (q (w 0x4d630e87ac824b 0x6c43e1825b05c5 0x255405f83ac82a3 0x12a42558396817f) (w 0x149c2cb84ca82a7 0x1f2a0b7c849104a 0x75c34b82d302fa 0x12ec00e81190722)))) (q (q (q (w 0x5bc234847108da 0x17bc34586010dae 0xc54285868702a6 0xf9c347867904e2) (w 0xc1c53681310892 0x109c180895305ee 0x5ce300867a82df 0x26d429381850496)) (q (w 0x5ee0b78301064a 0x19e42cb80a902e5 0x1a2c0bd831d1152 0xc1c40386870602) (w 0x290a0bdc5ef12a6 0x54c09783270b56 0x143401c8309063a 0x17f43b9830102f6))) (q (q (w 0xe0a0a9c16f0cee 0xa040d984d703e6 0x104c1f982c682fb 0x5f4380859311be) (w 0x135c2a886a682fb 0x5f433d85fb0d0e 0xd6c1db832f0502 0x19e419283990716)) (q (w 0xe4347807302a6 0x5ec278850d09f6 0xc0418482f70cde 0x4ba0a9c16f0cee) (w 0x1dcc01c868f0656 0xc24284850d09f6 0xcac54886f282df 0x17fc3b9812f064e))))) (q (q (q (q (w 0xc0409d83090072 0x10340a9868d02de 0x5bc180813b12a6 0x1d5c0a9868d0cee) (w 0x5bc53b417b8602 0x1b5c3af86870496 0x5be18087570cee 0x1a320bec5fd0df9)) (q (w 0x5be0bd815302de 0xc040b785ef0e09 0x19e404c817c82df 0xc040a9868d02de) (w 0xa1c01e41538d22 0x5be2d58a22807b 0x1a420bdc5130071 0x8fa0bec6870bee))) (q (q (w 0x122c15e41878e56 0x6762cb87b88333 0x852076c21f01d9 0x163c11441a58a2e) (w 0x5460da8150834f 0x9a20d6c51710bd 0x77c06941b38eae 0x72628585e081a7)) (q (w 0x1420e7c5b305c1 0x31c01240518662 0x7561088038804b 0xe20ecc50d0071) (w 0x141c01c41e58a02 0x7b6132803883d3 0xe20f7c2130071 0x53c01c407980f2)))) (q (q (q (w 0x7c61308038829f 0xe20b3c1670071 0x5b401c416982d2 0x5360a6803882db) (w 0xe203ec07d0071 0x5ac01c41918322 0x6560ca803882d7 0xe20cdc19b0071)) (q (w 0x5e40bb4039832e 0x56e0bc815a82ef 0x9b2040c1790101 0x146427b417982f2) (w 0x7ce0b98690832f 0x1cc07180ff0242 0xc1418185ab087a 0x4840b941ff8cee))) (q (q (w 0x115c03980ff0413 0x18ba106c67701c6 0x20c43454211811a 0xc0c0be86910dfe) (w 0xecc3454213860a 0x2a0c06486ff0202 0x19ec108845700e6 0x83422084990426)) (q (w 0x19dc0be83050606 0x764284867903fe 0x28e20ffc5ab0a16 0x84400e820d81c6) (w 0x7fc03985ab0e46 0x84e0ec850b0cee 0x255405a8365110d 0x54c109867b0242)))))) (q (q (q (q (q (w 0x7641c68393070e 0x84e285867703fe 0x106a10ac88f0759 0xd9422180df01c2) (w 0x7c0c240e18b2a 0x38444342298546 0xe1c18281530426 0x3860ff838d0726)) (q (w 0x133a08bc449022d 0x1a3a0ffc59700ce 0x19e423687cb0c3a 0x1d4146829d091e) (w 0x1a2c1698849030a 0xbdc17286910bde 0xe4c1c3817d0b9a 0x165c2648527071a))) (q (q (w 0x1d6070830702a6 0x5fc0ae85ab01d9 0x165c26781410162 0x1cc0708153060e) (w 0x56a03ac0750cf6 0x183426780b183a2 0xca43a641d18b16 0x5fc358846d08d6)) (q (w 0x19e44a6818f116a 0x13340e983d30282 0x6ec107852f0a9e 0xe4c17b866f0356) (w 0x54c03984d5071a 0x1ffa0c7c17d060e 0x11b423589291072 0x61433c85150546)))) (q (q (q (w 0x1a2c2ca85271092 0x56c2f884cf099a 0x5f417b8073031e 0xc1c0a980e100ea) (w 0x133c05884c882b7 0x56c054867a8163 0x2c42ca867902fa 0xc1c0a980e100ea)) (q (w 0x263c08a8a8282b7 0x13a43458537120e 0x19e40ad868f0cc6 0x1d4058856f0b2a) (w 0xc0c0be8153060e 0x5b4276407581c2 0x7ca08ac5a70163 0x2a40f9415b85a6))) (q (q (w 0x16ac5218679031f 0x54c07081ff0606 0x1a4424c817d060e 0x1d40be815b0faa) (w 0x66e0ea819a82b7 0x1a2a08ac3070229 0x1a3c279815b0bde 0x4560708303022a)) (q (w 0x1a4408a84f900e9 0x19dc08b888680eb 0xe1c181815300ea 0x1d6070838d0726) (w 0xe341c985fd110d 0x1d603a8773070e 0x3863b985fd0d21 0x45609188330465))))) (q (q (q (q (w 0x48e27c800b0ced 0x17442348565113d 0x50426885270baa 0x7fa08ac595022a) (w 0x16a4058415b83b2 0x6ae28481d08163 0x16ac172817902a1 0x54c03a81ab03e6)) (q (w 0x7640c74075860e 0x45203ac17d00ea 0x19e41fe830702a6 0x5cc0be829900ea) (w 0x11a427740758d22 0x37c00e841d0182 0x180433d815302fa 0x121c2df841c803b))) (q (q (w 0x54c300867b003a 0x1a3200ec0750d1a 0x37e0b980751112 0x54633f85b302e1) (w 0x9dc2ca81d90991 0x11cc0a881c50382 0x1f8c0c28527074a 0x19ec14c85ef0d16)) (q (w 0x54c17b80df0c02 0x113433b817d060e 0x1a3400e844f0ee6 0x1a4200ec69100ea) (w 0x1d434680df8132 0x76070801d0cf2 0x6c40da85ef0d51 0x7410f83030276)))) (q (q (q (w 0x142c08b40758c02 0x54c07f80e300ea 0xb4c317867a80eb 0x1a2c2d985df0592) (w 0x5f400e8499095a 0xf417641178b56 0x7c4164867b12aa 0x4ec4058a2b0d3a)) (q (w 0x11042ba83050272 0x7410f85ab022e 0x4ba01ec0750cee 0x19e440581f1027a) (w 0xf445283270606 0x40407f80e3022e 0x5f42d580750cee 0x18fa01ec0e1003a))) (q (q (w 0x1cc0ad40759236 0xf400e830702a6 0xf9c22489b6822f 0x17c0a981170cee) (w 0xf63488209007a 0xf434680df01c1 0x25540d780fe81bf 0x1cc0908403117a)) (q (w 0x19ec3918a86822f 0xdfc1ae839b022e 0xbdc30e868f0656 0x48c005867700e6) (w 0x740ad80df0cf2 0xf43468153060e 0x8c11840df81c2 0xe2011c0c501fa))))))) (q (q (q (q (q (q (w 0xf201cc16d03ca 0xbe0178191141a 0x1bc201ec1ed0335 0xe8418740e18ad6) (w 0xb7c31c41178826 0x4e625382828247 0x47209dc5990489 0x47606082970cba)) (q (w 0x1dd43e2813d824e 0x2a0453c861082a3 0x5c6300874082a7 0x1d220b9c2d30469) (w 0x12c07e417d86ce 0x2c3c84047808e 0x63e52a89e68097 0x63c4d0847f0b89))) (q (q (w 0x4cc3c841918f76 0x1812099c0b50192 0x1e020cdc1e9067e 0x142c41141ab8016) (w 0x7ac0bb41af862a 0x89c0778a0d04ae 0x6c61cd82c682ef 0x1d1a0dac0670e65)) (q (w 0xa444cf417382e6 0x4d627a81348383 0x6520e8c3a50349 0xf3a0e9c2550396) (w 0x13cc0d541eb8dc2 0x76403f41f38f5a 0x16240b380ec83ff 0x124445540ed856e)))) (q (q (q (w 0x2c20342098af2 0x7940b48394841f 0x84e2fd874282d3 0x8e60ec80670999) (w 0x168c25682f91431 0x15e42968238847f 0x5c00880de8473 0x1dec49340118036)) (q (w 0x53429785ae802f 0x5360a782428037 0x7c40b580f10935 0x9162f287b48483) (w 0x1d1c12281d90151 0x59c15886c2848f 0x2d414381d314fa 0x7640da806700ba))) (q (q (w 0x92e10f81f10dde 0x13cc01b879f0b46 0x17943da87910f02 0x91e3c887ad048e) (w 0x91a127c1510d91 0x78c43342478bde 0xe14251819684a3 0x484218849d1182)) (q (w 0x1b8419584f301d6 0x91e2f8824684a7 0x62411981c50745 0x91414c802d019a) (w 0x91c1a887470e72 0x69401641898bde 0x6243c8402d8382 0xc6c04141898bde))))) (q (q (q (q (w 0x7162f787908107 0x168c0c4824b0489 0x92e2f780370f3e 0x1740e981670561) (w 0x7c410f817b00ce 0x17c03f42558b4a 0x2d4178810103ee 0x19c02e81b5050e)) (q (w 0x624090825983e2 0x17bc3a3824b09e2 0x91c37382548497 0x96212ac24b0312) (w 0x95435f812702f6 0x92c3a18189048e 0xd2404841898be2 0x15e02b84eb09da))) (q (q (w 0x1682048c16d05bd 0x5b4091424782da 0x62612381888247 0x152a020c1610081) (w 0x198431b424b8242 0x9564ec80bd0c16 0x162125c29d0495 0x21202cc597057e)) (q (w 0x20a042c2c302aa 0x104a03dc15900f6 0x92c1784083861e 0x62409087af0ec2) (w 0x6920aac137048a 0x5662e985d108da 0x173a0aac5ef02a9 0x6da0e3c5d3038e)))) (q (q (q (w 0x7e40fe876112ae 0x91409081550312 0x7142f781370a36 0xd5c42986fa82ab) (w 0x1c40c54189864e 0x18444ba80028317 0x40407480e500da 0x28da001c9bf01f6)) (q (w 0x4044bd884f0312 0xff42d1840b01fe 0x5406f41b782aa 0xce2007c019001e) (w 0x63c0c883c50626 0x5600787bb088a 0x3fa00cc00b02a9 0x31405c86030316))) (q (q (w 0xbb40ee8003037a 0x62e090829910a2 0x1d843da818f8e8e 0x146c2f287810be2) (w 0x1d1c08e86c28323 0xfac02985f10ec2 0x5418c807d06ea 0x281421b843b003a)) (q (w 0x168c0c8817b088a 0x5628d815507fa 0x2ac121814f124d 0x7c410f8599040e) (w 0x1ba4220401d8482 0x3c2cc83fd0156 0x37c06e814c80a7 0x7c4120805301de)))))) (q (q (q (q (q (w 0x542f88599043e 0x562f785a302aa 0x852029c5950685 0x1d843d780ab8242) (w 0x542f887470532 0x5540d585e50f6a 0x14c41008354823b 0x4bc45d817f0c3e)) (q (w 0x6240008049019e 0x19ac07f81b7013a 0x1c8c3a3812112aa 0xff420585a30d86) (w 0x1cc09a87610f5e 0x4740aa85e50f6a 0xa7c05f4135802a 0x1d843d78121017f))) (q (q (w 0x4d400a85e50f6a 0x1d1c106859c829b 0x4740398135029a 0x4760aa81ab002a) (w 0x14a09ac00f0e05 0x30435b414d8dd2 0x17cc24385990242 0x2d41e984bb0842)) (q (w 0x3fc07e85b50232 0xff409780730612 0x9ec0718443002a 0x5542d18a43064e) (w 0xbec2904015823a 0x4c422183fd118e 0xc8c0188114829f 0x8fc1e582ed0592)))) (q (q (q (w 0x290c14c8121029e 0x9ec07780df0b46 0x1e2c22183fd05f2 0x4740988135002a) (w 0x17cc3a0814d02aa 0x290c07780df002a 0x4c413d844305f2 0x5541fe85a3023a)) (q (w 0x15e44554015801e 0x5425687b48063 0x1d840c741158bca 0x146c08a8015095a) (w 0x8e400841158be2 0x55400a84b1095e 0xae402d4115822a 0x824361405b81b6))) (q (q (w 0x5544aa80b50182 0x45425884af0022 0x4da08ec015095a 0x54256811d0242) (w 0x2d41048010823b 0x4d405f86c2826b 0x38c2ce8747048a 0x12c40aa895501fe)) (q (w 0x1cc3b087af095e 0x47400a84ad022a 0x1b0c02d86a4826b 0x48408d811f0e8e) (w 0x55408e81350232 0x12c42578011095a 0x12b40aa81ab002a 0x51c1394015802a))))) (q (q (q (q (w 0x46632f83ae80b7 0xf40ba802f0329 0xbe26081ed03aa 0xf610b816f1109) (w 0x8bc11881430555 0x4d624a8010823b 0x1f3a0a6c8cf0349 0x14ac056414f8bca)) (q (w 0x22b2056c4c109f6 0x17f43c8416f94fe 0x17d40b7851c8313 0x17dc53f87cc82df) (w 0x1f3a0c7c16f0f66 0x5bc3d9818f0bde 0x63e2fb87b282df 0x1d1a0c8c5f70f99))) (q (q (w 0xc420dbc16f0bfe 0x6dc3d941c58056 0x12a42558570836f 0x806300874e83bb) (w 0x6dc2fe81b702de 0x6de41e818082df 0x32442b80c90d05 0x10fc21480108413)) (q (w 0x3c0dc420d8892 0x85600782b48373 0xaba11cc00f0b11 0x3c3eb423f801e) (w 0x96600782b28497 0x52a12dc00f1085 0x3c52c414b801e 0x97e0078a5a84bb)))) (q (q (q (w 0x72a046c00f0119 0x3c4f241cb801e 0x99600786dc84c3 0x842134c00f0dd5) (w 0x3c0cd4211801e 0x3b600780ec8337 0x602007c00f03a5 0x420e9c15f01a6)) (q (w 0x4625581dd0906 0x13aa135c5fd0e8d 0x9b6260816d03ca 0x16cc3f186450ba1) (w 0x21e296808684e3 0x37a059c0b301bd 0x69203cc07d00f2 0x73c36f407d859a))) (q (q (w 0x2c2fe8780834b 0x9ee0f184e284e7 0xd72026c04d0d69 0x5fa13ec32f00ca) (w 0x8ac32b8611009a 0x13e433085d30c76 0x1360b78351143e 0x1d12057c0af0f7d)) (q (w 0x27643ac422b8bf6 0xfa425988ae8503 0x1e6a141c0e90c6e 0xcbc35a42138426) (w 0x1ea214bc6110527 0x99c3ce422b8456 0x1442133c0b50192 0x121c0ee42a58886)))))))) (q (q (q (q (q (q (w 0x23dc30541dd914a 0xcb41ad42ab8c5a 0x285a156c82f0cca 0x10e435a42af939e) (w 0xace0ab822e8563 0x21e207bc0f70561 0x3f20a2c30d028a 0x11cc33f42b1850a)) (q (w 0x26e28a809b074a 0xa158c2b10201 0x78448342b581a6 0x79c39488390ff6) (w 0xcac27980510fa6 0xab20f0c16f0382 0x78433280c503d6 0x13cc02887d303ce))) (q (q (w 0x1460b786e10656 0x4e62b185b90271 0x1e820f0c5f70f51 0x1eaa08ac7c1022a) (w 0x25a43e8419f833e 0x7ae0b78015013e 0xab60b781550f6d 0xbe0b681e5005d)) (q (w 0x38c01c803d1099 0x5b408080fb00be 0xf601787468073 0xa1c1d585d704d9) (w 0x4f436d82d31306 0x5b411285ab007a 0x1d842c887ad03ca 0x4e403a42b78f6a)))) (q (q (q (w 0x4844ce89bf0072 0x64c352807583de 0x3243a388df0eb6 0xa043d68791005e) (w 0x1efa09cc79f056e 0xfb42ae42b78bee 0x237c01c86ab0932 0x121c0fb86510886)) (q (w 0x17dc127899d0242 0xbc22183fd02fa 0x1d43554039856e 0x54406480a70326) (w 0xa042fb879b0ea2 0x4e415b802f0072 0x7aa01cc13903c2 0x17943d540758816))) (q (q (w 0xab403a87a9014f 0x1e8203ac16f022a 0x1f4208ac7c1002a 0xe403a85ef0bee) (w 0x163c05640398a36 0x1f4400a87a880eb 0x16a435d826c815b 0x4e601c8427015e)) (q (w 0x2bc09c82470fa1 0xe601c84270ebe 0x184a09cc2b70f59 0x5fc097815d064e) (w 0x25a43e381410612 0x1cc27c858f0a56 0x4e40b7803902a3 0x1ed40f0c5f701f2))))) (q (q (q (q (w 0x48442981dc83d7 0x1ea403982dd049e 0x464442811c83bb 0x22bc08781110c9a) (w 0x5141a88a1f0236 0x2a0c03980c90202 0x404090816f0f36 0x1cc0ee879b0192)) (q (w 0x1efc0f587a90b4e 0x452087c03903c2 0xe408780ad02a2 0x43c05680a702de) (w 0xf5c19d410f82de 0x287c07588d70233 0x5bc21385d906a2 0x47608780390ebe))) (q (q (w 0x1d7c08e88411281 0x5ca01cc039021e 0x1d843d6879f005e 0x22540c0410f8072) (w 0x2ca08ec5b31236 0xc4455894904be 0x130427d846902ea 0x2d42d9804d11c6)) (q (w 0x30405c86c30f22 0x1e7c15880c9018a 0x8a428d811d0f5a 0xe408784f900e6) (w 0x18043a2403182de 0x25c26080568167 0x1a6c1f681ef0256 0x8942d5805f00e2)))) (q (q (q (w 0x40202bc1e51146 0x1adc02b8929050a 0x5f43a180c90196 0xe405986010e92) (w 0x15e01c8a7f0062 0x8d43f183a500f9 0x5f2038c299134a 0x8143c3407d8c02)) (q (w 0x1904155887f0d6a 0x18cc31b82830cb2 0x5bc50f84f90c7a 0x9e204bc07306a2) (w 0x25c148821905aa 0x1fcc11f810b0206 0x13423484c109f6 0x2d408e82290b66))) (q (q (w 0x1e4c3a180b9018a 0x1cc27c82b10192 0x22743a1812d02de 0x2cc15880c900fa) (w 0x15c03980310072 0x8a408e80710a36 0x15c27c8a1f00e6 0x5bc01c85b306a2)) (q (w 0x3ac25281188063 0x1982026c8eb05fa 0xc202bc5150c8a 0x543a24031809a) (w 0x5454a404d8ea6 0xc4038c04d033e 0x543db407d82de 0x91c3d540978f3e)))))) (q (q (q (q (q (w 0x6e441f85788197 0x6c2ca84cf0207 0x238c0f2879d013e 0x2a42d384c102d2) (w 0x4540f280cb002a 0x9d4055401b82de 0xb9414c801b143e 0xe40b7835100fa)) (q (w 0x2a543a9401b8062 0x1f42f7813680fb 0xb3c32140318062 0xbb417881bd0172) (w 0xf5c1df806512ae 0x3ac41681211112 0x6c01c80310532 0xe442080308073))) (q (q (w 0x1e5c3da401b8036 0x188c02d403185ba 0x70431d86370c22 0xac403680650e52) (w 0x14ec16b89068073 0xf5201cc03900b7 0x9f42a981e70776 0x199c30888af065e)) (q (w 0x16c279863b0c6e 0x129c02b407d82de 0x15e148864b01ce 0x95c1bd825f1155) (w 0x28fc0a5821708d2 0x15c03e81bb049a 0x30405c87910d86 0xe405a80c9018a)))) (q (q (q (w 0x1e7c3b085ab03da 0xc42d9801b0a36 0x1d2c01c40578c02 0xa943a340398e7a) (w 0x32406087430d6e 0x15c3a28039016a 0x5ba018c0310036 0x2672018c03100e2)) (q (w 0x5bc2798121056a 0xe600d80310a36 0x15e3b085f70ee9 0xf3c14940398072) (w 0x1f631b86570c22 0x18ea054c657052d 0xbba03ec4f300fa 0x13cc03e80d305ae))) (q (q (w 0x48436d828902de 0x2e406280c90a36 0x2ac14a86da8157 0x15c00d80310072) (w 0x138201cc03114fe 0x76c0ef86270e4e 0x180c07282ef0c22 0x404032806d0006)) (q (w 0xe0b784f301f6 0xa02bc2450f6d 0x4844df40038242 0xe018801b0006) (w 0x2ae3d180150f91 0xe0b780390006 0x32e3ae80150ef1 0x3960b7801504cd))))) (q (q (q (q (w 0x15c07285e70f55 0xc0c5816f015a 0xc401c80ab0196 0x1d7c3da400382de) (w 0xe630087508063 0x1ad202bc0310ebe 0x189c303865700ca 0x12412840658c42)) (q (w 0x15ac26f84e30dca 0x13cc0a382310ad2 0x1260b7832b020a 0x15a426f825109c5) (w 0xac11982310546 0x13cc000806d06b6 0x5bc0e0832b020a 0xa8c39282b28057))) (q (q (w 0xac032804900db 0x13cc01b832b0382 0x15a015c16f0dc2 0x22040b7802b04a6) (w 0xf0c13d81968057 0x1b94460856707ee 0x1b8419584f311ba 0x31407b804982de)) (q (w 0xdc19588810056 0x14fa015c16f09e6 0x18c443386890e52 0x138c37c81c103c6) (w 0x26544f582af09be 0xac1be800505fe 0x13cc001832b020a 0x22d2001c16f0036)))) (q (q (q (w 0x197a002c1430b8e 0x28f4015c1a90222 0xcbc36f80fd12aa 0x146c03981d3000a) (w 0x5bc2798351143e 0x24ba02bc9550242 0x19636f822f0ad2 0x10425c81530389)) (q (w 0x42441e865704ee 0x255427f828f0542 0x1cc07e800500ca 0xe6c2798351143e) (w 0xac0b7812f0b6a 0x146c0e9806512aa 0x287c03980fd000a 0x5bc02b84f306a2))) (w 0x57 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4899381288),(2,3837251559244463153172),(4,1805979735667294212),(5,1745097),(6,8523409194579947683904),(7,609136623999642763803825045544),(8,1013432526336352469),(9,7822284264151601283133),(10,17114521721),(11,623986767421777680465673551924),(12,17114407033),(13,6845702197),(14,623996136670797282220578340904),(15,4021858611570007154696),(16,468396903785209861),(17,29140413759493),(18,46732801024005),(21,314474250479252720473688317972),(22,37781736060819481486000148),(23,127008022994984),(24,15033401431),(25,35736879530001),(26,136352394887288),(27,66527433515093),(28,138553565610048),(29,1139508573870653492),(30,1040454673653825576),(31,15089828501749435277344),(32,4464575976734726627335),(34,21441953300487),(35,4764893191),(36,38084963738993307356143638),(37,15034032212),(38,864760405808562240),(39,17614360195763416514307347751828004868),(40,2576175536713918129836234960814133),(41,972895731307413637),(42,106110992842804),(43,314474250479252724321979015188),(44,801735851965055028),(45,69827377815599),(46,12616892456),(48,144294180267732053650733324581469654499332),(50,144297005627674727811969163186732632563732),(51,11073388584),(54,68723033874452),(55,35738087759892),(56,69277353427008),(58,139103723757621),(59,9371851293243634425982),(60,110510717607976),(61,7416298264146329247796),(62,164714279949974551619642722412056671305732),(63,8560118009300698333224),(64,648593671881523241),(65,97926127704614449493213188),(66,9334845229949743407156),(67,8117504253868127789201),(68,544992185599828009),(69,15053115179580162408514),(70,12953575476),(72,127008023060520),(73,8301940153461960220805),(74,8560271153680745005191),(75,123153759019094),(76,123703179010133),(77,314474552341835794151488528405),(79,139649050722388),(80,127008694264009),(82,8560118003803140194344),(83,139102583242838),(84,8214633412140037117675958131818500),(85,69277353599062),(86,1134976383652405334),(87,126458199507046),(88,1044962122311188520),(89,123709420126272),(94,50583239565331),(95,309517049049086764471791386653),(101,69277353427011),(102,46733271146501),(104,86321663205428),(105,572014334193311791),(106,117107988783156),(107,86321663090740),(108,35738289020960),(109,117108525670452),(110,117107988668468),(111,9798992004),(112,25692330236676303277309956),(118,1107991623889223720),(121,1040449724912885926),(123,2109586025736745132088580188053508),(124,16980377814),(129,4990076945549724057423401616523436),(130,544994385696727110),(134,4095636603756207259692),(138,1035897191648772182),(139,97926422866033726263033860),(145,9298199461225259040808),(146,68725181480989),(151,544975691784421417),(152,123709488275657),(153,1008924527520292885),(154,1139532216391024797),(156,15436054630),(157,7859159749997756579892),(158,477417848747499549),(159,1135024766794563636),(163,1315075283132653572),(164,1315079681447600132),(166,309517955854095904492445089833),(167,139104864944248),(168,9335092951016576458793),(169,14942277077604128309252),(170,17114497145),(171,68726724984883),(172,37783433251350104408178732),(173,124257967702056),(177,1116978477548609557),(178,88859885123832280323784710),(179,11745419304),(180,1108012517094187048),(181,11208286248),(182,15503515688),(183,983093),(184,123708480487488),(187,74357424376948685458685993),(188,1116998273119723561),(189,15638011944),(193,468400752277356551),(194,69827377856572),(195,671110017394835484),(196,16711843924),(198,69826370871355),(199,16980574328),(200,136354542354552),(201,46733606740021),(202,8560118009300832780328),(204,8302034751047588880529),(205,69823436044575708728590376),(206,869295895099056180),(208,9150598488138068787264),(209,130857387614409),(210,172884213733369724469429574436891945762822),(211,9335092943325028974645),(213,15034130504),(214,4021795574921199894572),(215,118761014763656),(216,32039854998555396250550288),(217,70125999563392341004329096),(218,101165002293288),(219,17614380473222771239911257080391139336),(220,12483674284),(222,562985691106353184),(224,68723436593172),(225,88253540411941717050294276),(227,68727664771117),(228,8302003220352370655365),(229,12819341489),(230,8322211925),(231,572025876515356719),(232,490943490566766636),(233,4685941425711475925000),(234,12953460776),(235,572025876515348512),(236,1908776),(242,15638257704),(244,128108608430120),(246,12953526312),(248,12415565864),(249,1035951073892704361),(250,122106193731489567057715232),(253,35738288988177),(255,828759099466383400),(256,136354542321728),(259,9298118361792853803060),(260,37782326446712278569287721),(261,117661166960712),(262,9076811512392449597590),(263,9298194958170220077161),(264,135252883456052),(265,1013426472713093184),(266,139100905914525),(270,88255421988844984502124548),(271,1466420),(272,17281667831034415822194456043303616518),(273,12013690932),(274,1044962121573064870),(277,1013427572224737344),(283,4686036001855554265096),(284,106115557081140),(285,8523538497),(286,262470492295739760873408970758),(288,118206560108584),(289,9002839868169239298100),(292,314474552821518694062750154812),(293,17114325164),(294,563017027187785773),(295,1134992876326363189),(298,2535563671553217339956758638018564),(300,139100905914420),(301,76473561164703735578198173),(302,1044958823038181577),(304,1040449725718405317),(305,16711622708),(306,70125667499476617243320452),(308,70125999540869944216985732),(309,16711680064),(312,2576175536713438500976220625666076),(313,16711852104),(314,105561505751093),(315,544975690307805220),(319,119687567144357779625836585),(320,14227628085),(333,292758717542432797),(340,4501505510174121058354),(342,123159530422325),(344,69827377135624),(348,106115556941876),(353,139100905775156),(354,314468810017970599256520122409),(355,32039854998555396720312336),(357,262468980437430415491586138144),(360,571992889958408224),(365,15503564852),(366,15100510272),(373,563017027993190445),(391,1459208065542299652),(443,1567320846287626268),(447,463918595274473513),(449,15053020595190753755202),(453,468418346611146793),(465,490931946432856068),(467,69827377619015),(469,9261310487120478986302),(470,32039227741695748285472772),(472,1842008532686258180),(495,262463237744553761984366157830),(509,14757823148216879308818),(530,1946337300),(532,9076811514592278274198),(534,1842008535035191302),(536,6308945990),(541,122060287959187),(553,1071983719337238694),(559,562985691710447648),(569,1002769818647417039808016850965),(570,571992890763640861),(583,1013428127953821748),(604,468412297619251205),(607,9335020892328060756020),(620,9076667380160198443158),(631,563000535318700052),(653,107),(654,16913473660),(670,13503588686185123004494),(688,2576128488644199574254043720392736),(700,119861063303365),(710,1121523864994226360),(715,2007092),(730,544979540276461609),(731,614092010897349625797971738676),(734,68727664648261),(736,828760197904244788),(737,16644776003),(739,29140346839060),(747,9335178535360335151292),(756,2535563671855448907461402672087084),(769,32038969482774016138862596),(771,1751936540138848260),(772,1769950940997263366),(773,1787965337157812228),(775,1751958533056086060),(776,1823994134176776196),(779,74959156763273936035790868),(781,3252501),(782,1892404),(785,3252517),(786,292763115857453076),(788,3350821),(790,3252519),(791,1107991623957135412),(793,1769972931565568044),(794,1787960941393371154),(795,1783483730447679532),(796,138552828133500),(797,1819512527466643500),(798,1842030525603495980),(803,73752444949314405024374917),(804,88253983147315782721110020),(805,8523595835),(809,139101174267956),(810,3252549),(811,3318085),(818,14610298737421724516418),(819,3318097),(820,3318109),(826,1148522370530853014),(834,12953526324),(856,50583239565348),(858,97926828689894800309157892),(873,104465953792135),(874,468430988847120391),(877,8523358268),(886,572025877991931983),(913,117110941655092),(919,828760198508224564),(941,69823350874141),(943,2072663),(949,47831507435527),(950,1139529467276009619),(953,1116972980930379896),(955,140200685658164),(957,959367887646138420),(971,2072640),(978,56630687973449),(997,314474552710721136029979852844),(1001,572013783632502857),(1002,69827377741886),(1007,116011832107030),(1008,51682885394454),(1009,69827377725500),(1016,5704491030),(1018,1144032516342005844),(1023,69827377872919),(1025,2150190453584585897409895756611588),(1037,972894631594893460),(1044,69823350833184),(1045,22542136090629),(1052,314470321470415540720478142508),(1056,47833655287849),(1059,122604070346817),(1060,69827377856604),(1061,1787975785739788320),(1070,200118431744061),(1072,1071986469256175665),(1077,563009333223923732),(1084,382843355278901268),(1086,46732801359908),(1087,2751643665),(1091,123159933731020),(1092,5839003668),(1093,69823350931488),(1094,9335151509363181977757),(1097,1107976772160757789),(1106,9076811516241478590614),(1110,2039934),(1113,68723839205405),(1114,468414496642506788),(1118,47831507533831),(1125,118761685827731),(1133,69825095983126),(1135,40136536653841),(1137,15503909071),(1138,1035937873579024425),(1140,69827377684542),(1141,8523538514),(1149,69827377684545),(1151,8523409190730717511816),(1155,69827377872958),(1156,9298059818841827450941),(1161,52231030439944),(1175,468430992672219143),(1176,46731995906053),(1180,8523702366),(1181,69825297129531),(1182,139654956302400),(1183,8456732736),(1185,101166210342935),(1194,40134926139412),(1195,68723839295520),(1197,1040449725718405270),(1202,69826370846779),(1207,972895731106521223),(1210,14905446628856040955950),(1212,8523368657784785150088),(1218,1139534415614607388),(1221,999917878962102407),(1223,69827377872990),(1226,8322211907),(1229,468430991934496847),(1230,8523358256),(1234,563017030878896181),(1252,8302025742198797688897),(1260,5704802357),(1263,139102583783488),(1265,3557007382),(1269,5839020054),(1270,1139533865859850268),(1272,66525352976425),(1285,1013427027636887700),(1293,69827377520690),(1295,109959283499049),(1300,8560302678878136598664),(1309,5838708744),(1323,4685968447862754230310),(1327,562985690569449504),(1343,69827377504309),(1344,1824004582758588422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ad41ea83770179 0x19a402084b90c16 0xba431b86570cce 0x4f446f806f12ea) (w 0x16d4097839b0056 0x74c032895500ae 0x1cc07e80050a36 0x5bc2798351143e)) (q (w 0x5bc03880730562 0xc00d89550242 0xae40181b6800b 0x136c2ed83fb0ad9) (w 0x1904102818109ba 0x32419786090012 0x146c01585bb0432 0x1cc06280b903a6))) (q (q (w 0x5bc2798351143e 0x25941fd82a88057 0xcbc00482d50c96 0x22a004c5bb0432) (w 0xe6c074864b085a 0x1f400485b5025e 0x2e406280c901fe 0x287c28d807303a6)) (q (w 0x260b784f306a2 0x287c27980a90c75 0x324039835102de 0x4ba020c0b9018a) (w 0x127c25385b50362 0x2408f864b0056 0xd4450f851b0082 0x5bc279807303a6)))) (q (q (q (w 0x176c08989128013 0x159435a84dd0bba 0x6fc216822d0cb2 0x50c45a86d502fe) (w 0x287c06280c90012 0x5bc279807306a2 0xae14486da8013 0x1040a181fd1169)) (q (w 0x74c28d80090056 0x26039816f09e6 0x602015c16f00e2 0x13cc020880303f2) (w 0x1cc1a8816f143e 0xeb2020c0b9018a 0x287c01580410512 0x2405580c506a2))) (q (q (w 0x55c116402b82de 0x22d40fe81bf127e 0x240158143003e 0x5bc00d84f3000a) (w 0xb72002c00300e6 0xb1c01f80310252 0xdc3e9838300a2 0xd4450f837f0736)) (q (w 0x41427985b51336 0x122004c16f0656 0x5bc50f800901d6 0x6c001800506a2) (w 0x3bc11384d88007 0x2443cf40058b56 0x8ac3cf40098f02 0x7e10987908037))))) (q (q (q (q (w 0x10dc1b9840500f1 0x169c22483e7001a 0x1d22006c33f03d2 0x1d02015c7bf0bf2) (w 0x28401e402f805e 0xc00d802b005e 0xae2fb87808037 0x120409a40318f16)) (q (w 0xeac2b9803d8bae 0x5b4058822508a6 0xb4c14385f70d86 0xfe19f81e50db6) (w 0xfc3da81310245 0x1e7a018c13d0062 0xc43d4803f8bee 0xc600d80030272))) (q (q (w 0x15cc36582150079 0x89407984530b02 0xcfc0b680b11126 0x79400a85a70f1a) (w 0x2b4053816f022a 0xc0b7801b0062 0x66c3ac401b8a36 0xcfc46589d900f2)) (q (w 0x1d942e187550eba 0x1d0a018c16f0b5a 0xc400d403d8bf2 0x2c31c401b8006) (w 0x1d7c10584270063 0x6e001801b084e 0x106a020c0030055 0x9844f1804993da)))) (q (q (q (w 0x4c4222859101c6 0x7a028c3fd12b6 0x12200fc05100ea 0x16443b0813d04c2) (w 0x146c1fe8131088a 0x15e2fb87908093 0x15c032c1210ac1 0x124140851b00de)) (q (w 0x15e06480568117 0x10400f80490116 0x24f200fc01b0272 0x69a045c16f002a) (w 0x542058261013e 0x1dc47f409182de 0x1ab43db84491196 0x2443ce80c90066))) (q (q (w 0x4543c6833f0116 0x5400d8003003e 0xf200fc42702de 0x15a019c05100ea) (w 0x10401986250092 0x7e00f801b0272 0x1ed2019c1310f69 0x7c01ec7510c02)) (q (w 0x64c31280648083 0x1e6c06480410093 0x1dd43e280ad0066 0xc213801f0f16) (w 0x12200dc01b02de 0x1d7c01f401f8192 0x29a020c01b0067 0xc410540518ebe)))))) (q (q (q (q (q (w 0x6e020801b0006 0x32407081c310f9 0x54c05181168063 0x188431386070cae) (w 0x295a018c0c90062 0x13d429d815f05ae 0x1a4101899c8083 0x18cc32081210202)) (q (w 0x138a02bc51b00de 0x1844023892f008a 0x15c32485690436 0x146c31d860f0c42) (w 0x171c4ce404580de 0x11e3cb8045808a 0x17dc02bc1330f01 0x11e001801b008e))) (q (q (w 0x11c034c0d31339 0x6ca023c01b0f2e 0x1db403c844d02f6 0x1e3c3608985089a) (w 0x1e5c07c877f0eb6 0x112037c7970476 0x11c03780c900d2 0x116001801b0f2e)) (q (w 0x13542fb81f30f21 0x11600d816f008a 0x40401280430061 0xc609080c901f6) (w 0x10e0018797008a 0x1d843ae81310eb1 0x1164ca875513b2 0x1b0c323817701bd)))) (q (q (q (w 0x16441fe85ab12de 0x1e043c8813d088a 0x11428d85f709aa 0x11428d801f0f2e) (w 0x10c0bc80330f2e 0x1143cb82e50b5a 0x6e001816f0036 0x14400a87f50f19)) (q (w 0x17dc3db401f82de 0x6c00f840b02aa 0xf200dc16f0006 0x1e2c09887a90476) (w 0x6c001879b0f6a 0x1dd4018803c803f 0xc402480388063 0xc3da801f0192))) (q (q (w 0x7e00d87c50eea 0xc63da85f30ea1 0xc412784871391 0x2b43e881550f6a) (w 0xc00d878b003e 0x543c6401b82de 0x54360401f8efe 0x5543ce40318d96)) (q (w 0x8e3f080228067 0xbe3bf802f0f05 0xca01cc0b30f3d 0x18043a1403d8016) (w 0x1e02022c00b0087 0x264022404782e2 0x2600487ac808b 0x18043a4800d0e89))))) (q (q (q (q (w 0x26001802f0012 0xc3a006c04b0f01 0x504358887908da 0x32402f802500fe) (w 0x70431e86590562 0x7b400680c900da 0x1d1c02d817b03aa 0x4c43a1400d8f02)) (q (w 0x21e2017c6010e8a 0x945148309028e 0xac4064817b00be 0x11240e086370c46) (w 0x324036803900b6 0x240068171005e 0x5bc038801b0006 0xccc29e40098a36))) (q (q (w 0x18ec1d386890c22 0x10c4011824d0c7a 0xfe416a82d71272 0x23a4252856b05fa) (w 0x3607585b311d6 0x1eda011c045008d 0x5bc02380230032 0x6c0018009001a)) (q (w 0x6f44f580608013 0xa64090895701d6 0x2e406282e504ea 0x3600d80091112) (w 0x7c0188a0b0065 0x2453f801a8033 0x5bc00180190047 0x30406480b5001a)))) (q (q (q (w 0x6402b879e8033 0xbb200cc00d0006 0x3ec03680cd0c06 0x5543ce81210532) (w 0x32c00f80258016 0x3400c80230156 0x6c0b780030012 0x2c53f81708013)) (q (w 0xb2006c0030036 0x13bc236806d039e 0xba00cc2990192 0x2843a4402394fe) (w 0x14e4272402d89ea 0x13c12a85e9074e 0x18c4bc874900b6 0xb4158805f00d6))) (q (q (w 0x70403689d90892 0x18041f3816f0192 0x29fc05980230a36 0x11a011c01b0012) (w 0x34011877d0032 0x1eb2006c01b0006 0x6629b88390346 0x6448382c5131d)) (q (w 0x704104846b08da 0x1e7c3c880c900da 0xc005851b0502 0x1e0400d800d0012) (w 0x692006c003001a 0x663b5806d0532 0x15ac46d86ed04e1 0x26c0fa814d01ea))))))) (q (q (q (q (q (q (w 0x4f41d2801908e6 0xa643f189a5039e 0x1e5414085b30086 0x66005816f0132) (w 0xc00c823b008d 0x2600680090036 0x1e0447583f10095 0x26001800d0012)) (q (w 0x5bc06580ab0049 0x34300804c801b 0xf2006c16f003e 0x7c00d800d0192) (w 0x25c0b780030012 0xf2006c00902de 0x1e3200cc16f0132 0xc00c801b8bde))) (q (q (w 0x6aa006c009001a 0x2400682ad0006 0x2621480108007 0x238c0b4810302b5) (w 0x165c2d384c105b6 0x1e2c10784f90006 0x255405b807c801b 0x74069828b1056)) (q (w 0x267444580d90f7e 0x3430e85ab05a6 0x4c4364878b024e 0x102c3d480ad091e) (w 0x1ed417287c50eea 0x5ac4a1400d8006 0x2d410382ed01f6 0x7c402e81b5050e)))) (q (q (q (w 0x3da008c0030242 0x255419580ff0052 0xdb200cc07306fe 0x2d402f881b0fbe) (w 0xf9c07580fb01fe 0x643c58317089a 0x484057820f0022 0x1ed400684270c3a)) (q (w 0x3600187750816 0x87c1088685002d 0x343a887a90b56 0x109c09f40118006) (w 0xc00687510022 0x1dec06a80de801b 0x87c0f88241036a 0x250c07d40118006))) (q (q (w 0x2d4090816705da 0x6d44ef828704b2 0x4432981f100ba 0x46001800d00ce) (w 0x5e006800b0055 0x13141c5886104ed 0xc242bc85490282 0x12fc446825b0276)) (q (w 0x13e42cb84930586 0x66001803b0a56 0x20ac14d847500f9 0x2d404e80190d86) (w 0x102c090895501fe 0x1edc1a88a1f00e6 0x17dc0a887ad002a 0x1043cb8003043e))))) (q (q (q (q (w 0x17dc0a887b70f5a 0x5400880170a36 0x343af803f001a 0x4606e8052801b) (w 0x36006818f0f99 0x17d400640158a3a 0x354121400d802a 0xc00840158446)) (q (w 0x5600180148023 0x1af43c0848f0efd 0x2445240178006 0x16f41c540098886) (w 0x21240e381ad073e 0x88200cc4f90b66 0x36c505401d8006 0x72c36940238006))) (q (q (w 0x5ac0f88195014a 0x37c012c1d90006 0x7c43bd8597002a 0xc033805d043e) (w 0x41c00580168057 0x59426e87fe802f 0xa40138021025e 0x186c31680cf0002)) (q (w 0x75c07f8637013a 0x4844aa8a5f05a2 0x600180730a36 0x43a2848f0e8d) (w 0x1c8c083800d0816 0x8600180170056 0x57400e4027812e 0x1eac125867501d2)))) (q (q (q (w 0x38c04e8027091e 0x134090895501fe 0x1c8c083840b0042 0x27c406d821f00b2) (w 0xc015801700e6 0x484484888a802f 0x17340058047003e 0x4018401d801a)) (q (w 0x287c28d8121017e 0x3c406f401f86a2 0x82013c77b0043 0x110c004801101de) (w 0x9c26c40098b56 0x1d1c342819d000a 0xc10f85ab0012 0x5c00e801f0072))) (q (q (w 0x46015800d0816 0x5e3f181d10309 0x2c3c0823b0035 0x8c3a3401b8022) (w 0xc391801b0e82 0x22244ab83de8037 0x1af43c288b303f2 0x297c45e800b0eaa)) (q (w 0x360158121001a 0xc00580550e81 0x36008801b001a 0xc2421183ef0f49) (w 0x1d243a3837f090e 0x18742cb872301b6 0x180435b401b8006 0x6c0398a3b0d86)))))) (q (q (q (q (q (w 0xac008800d1082 0x3400588e4801b 0x36001861d0056 0x543bd80250ee5) (w 0x165c03381f100ba 0x46001800d043e 0x1e9c00680090f65 0x21040084009801a)) (q (w 0x3400587890012 0x1c8c51d86c6802b 0x1cc00480150e9e 0x3400587890022) (w 0x21043a340098006 0x17f4139858d0f3e 0x2413185090bfe 0x174a004c0030056))) (q (q (w 0x1ea005c5cf10ba 0xc342400d8006 0x5600185968023 0x52200dc003043d) (w 0xc11c401d8006 0x860018258803f 0x1702011c0030b6d 0xc31a40258006)) (q (w 0xa6001862e804f 0x1cba015c0030ca5 0xc10e402d8006 0xe60018776805f) (w 0x187201dc0030119 0xc02a403d8006 0x10e00181868083 0x672022c00301a1)))) (q (q (q (w 0xc15c40478006 0x12e00180d68093 0x842027c00300cd 0xc0f840518006) (w 0x156001805c80a7 0x90202bc0030369 0xc07640598006 0xe001808480b7)) (q (w 0x241c146829d0219 0x19202ec2490faa 0xb4c09082eb12ae 0x11b400c40618b66) (w 0x584017401986f2 0x2a031c6290762 0x2e340838308d6 0x18e06380bb00c5))) (q (q (w 0x1eca019c0330f31 0x5543d54067812e 0x1343a740698f4e 0x840b3800e809b) (w 0x17c0ff400f83b2 0x13c17881f70202 0x15c05a8055050e 0x37a010c12100a6)) (q (w 0x15c00d802d008a 0x59c0ca404580a6 0x76400fc1d5003e 0x14c02780090e86) (w 0x1d4202bc02100aa 0x13c00d805b001e 0x3e010805500a6 0x16ac31c802b0e89))))) (q (q (q (q (w 0x13c00481cd001e 0x1ada007c0570042 0x16402d8045024a 0x8402a82870b56) (w 0x7a007c00f00ae 0x7643a3801f80a6 0xae0108055009e 0x7642fe801f0341)) (q (w 0x8402a804f0012 0x1e42007c02b001e 0x1e6c2fb801f8012 0x3435140218012) (w 0xb4c0fd804301be 0x1df4224898b0876 0x5c009829f0002 0xb9400f884714be))) (q (q (w 0x1e4c27a81d705a2 0x4840108033007a 0x6240048799001e 0xc2c09740018012) (w 0xf4428583270f02 0x221c1ee808f0abe 0x1992009c00f0732 0x6e400987ad0a72)) (q (w 0x126424f888d0006 0x63449d86c30a6e 0x194295826f0516 0x1ed43b086a51096) (w 0x7ec14381f703fa 0x54169888b133a 0x484000803d0a36 0x109c03387b3001e)))) (q (q (q (w 0x4e0a787cc8007 0x1b240cc809304d1 0x1aac49d828b0932 0x3640fd81f700ca) (w 0x48416988291116 0x400787750a36 0x5e1f3850b0892 0x127c26e823d025d)) (q (w 0x63449d802f0a72 0x36430880650c4e 0x13d428d82d301d2 0x2ec03980ff1262) (w 0x4007812112aa 0x1dd43df80170f16 0x64400185f7007a 0x17dc05640178006))) (q (q (w 0x4c00b8003084e 0x11b40414003802e 0x18440a9895507ea 0x172009c00f1502) (w 0x4c36a818305ce 0x188c00e86550c76 0x564498851b0c6e 0xb440eb8a5f0b66)) (q (w 0x4e00781210002 0x4c00380271435 0x75c52f82d10c6e 0x1e28d800f0242) (w 0x1c27a87651095 0xf452f82d10c6e 0x3c090800103ae 0x9fc17740078a36)))))))) (q (q (q (q (q (w 0x297c165884b12ae 0x48400780070196 0x400184270a36 0x48422f87ca800f) (w 0x1c01e87bd0ee2 0xc236800f03fa 0x212c00740138002 0x1f8c14680178c6e)) (q (w 0x4840fc81fd0026 0xc3b880010a36 0x4841778007001e 0x1c3d9400385a6) (w 0x1c00187cf0bde 0xc2fa851c8007 0x40908016800f 0x3c28d81fd03f2))) (q (q (w 0x1d8409087b703ae 0x600180070bd6 0x17ac000899d0f6d 0x600185fd0006) (w 0xf43e080890f9d 0xe0048033001e 0x2431c823b007d 0x146c03040078002)) (q (w 0x8ec3c74013801e 0x5c3ae8012802f 0x1c47d80090002 0x5542f787b2800f) (w 0x2400380690006 0x1c45640018002 0x2d421240018002 0x37c01680250d7e)))) (q (q (q (w 0x16ac01480e301e2 0xec0088047000a 0x6c00487430f1e 0x2d401240078002) (w 0x38c07880fd01be 0x14020805100e6 0x3c00d8011008e 0x1e7c2d587470027)) (q (w 0x20200bc7b30002 0xc540d78087012a 0xf9c10684290916 0x16ac007850b0892) (w 0x2c03182b0803b 0x13d403982370032 0x72005c5b3001e 0x66285825d0392))) (q (q (w 0x21fc025800d0d35 0x400c80e304ca 0xf9c224850b001e 0x105415383a2801b) (w 0x46c415847110d6 0x3435b80c3024a 0x17dc3a8800b02e2 0xf4009873d0e92)) (q (w 0x2cc00785ab0002 0x802005c51b0002 0x1c00b800b0002 0x13e40208748800f) (w 0xf400f803709ea 0x1c3d98001001e 0x2c30081a08017 0x40048007084e))))) (q (q (w 0xd43f88030800f 0x38c07880df005a 0x44023800500a2 0x6c034804d0b56) (w 0x2400380330002 0x1240b18616800b 0x14400880390046 0xfc40aa85a50e9e)) (w 0xcc0028003039a 0x40048015000e 0x17fc000826b0007 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h48 h58 h59 h64 h76 h91 h114 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614020 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1199,(R u121 Z2100 121),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R Z188 u76 76),(R u85 Z1490 85),Z2365,Z3817⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u114 Z2677 114),Z4014⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1880 37),(R u121 Z2939 121),(R Z4105 u48 48)⟩⟩,⟨⟨(R u1 Z37 1),(R u121 Z1268 121),Z2167,Z3488⟩,⟨(R u1 Z420 1),Z1517,Z2399,Z3906⟩,⟨(R u15 (R u12 Z783 12) 15),(R u114 Z1757 114),(R u101 (R u85 Z2742 85) 101),Z4033⟩,⟨(R u21 Z1048 21),(R u37 Z1910 37),(R u121 Z3036 121),Z4126⟩⟩,⟨⟨Z88,Z1337,Z2222,Z3546⟩,⟨(R u12 Z471 12),Z1544,(R u121 (R u114 Z2516 114) 121),Z3951⟩,⟨Z883,Z1800,(R u120 Z2837 120),Z4067⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),(R u121 Z3137 121),Z4153⟩⟩,⟨⟨(R u12 Z146 12),(R u91 Z1422 91),(R u101 Z2304 101),Z3661⟩,⟨(R Z509 u76 76),(R u91 Z1597 91),(R (R Z2616 u59 59) u179 179),Z3993⟩,⟨Z946,Z1845,(R u57 Z2923 57),(R Z4085 u48 48)⟩,⟨(R u21 Z1140 21),(R u120 Z2049 120),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1215 120),Z2112,Z3319⟩,⟨(R Z296 u69 69),Z1501,Z2369,Z3825⟩,⟨Z687,Z1712,(R u120 (R u114 Z2684 114) 120),Z4019⟩,⟨Z1020,(R u101 Z1891 101),(R u121 Z2945 121),Z4111⟩⟩,⟨⟨(R u1 Z44 1),Z1288,Z2188,Z3496⟩,⟨(R u65 Z440 65),Z1521,Z2409,Z3913⟩,⟨(R u12 Z794 12),Z1771,(R (R Z2776 u50 50) u56 56),Z4038⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u121 (R u91 Z3040 91) 121),Z4131⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1372 91),Z2254,Z3560⟩,⟨(R u12 Z475 12),Z1553,(R u114 Z2588 114),Z3959⟩,⟨(R Z908 u50 50),Z1811,(R u120 Z2842 120),Z4072⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z3150 121),Z4160⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1429 91),Z2329,Z3668⟩,⟨(R u15 (R u12 Z517 12) 15),Z1620,Z2641,Z3997⟩,⟨Z969,Z1862,(R u57 Z2927 57),Z4091⟩,⟨(R u85 Z1157 85),Z2055,(R u128 Z3294 128),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1226 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3325⟩,⟨(R (R Z352 u69 69) u79 79),Z1507,Z2373,Z3871⟩,⟨(R u15 Z731 15),(R Z1737 u50 50),(R u120 Z2691 120),Z4023⟩,⟨Z1029,(R u101 Z1896 101),(R u121 Z2978 121),(R Z4115 u48 48)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3506⟩,⟨(R u65 Z450 65),Z1532,Z2425,Z3942⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R u120 Z2794 120),Z4043⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),Z3105,(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1387 91),Z2263,Z3613⟩,⟨Z491,Z1562,(R u114 Z2592 114),Z3983⟩,⟨(R u114 Z924 114),Z1818,(R u128 (R u120 Z2887 120) 128),Z4077⟩,⟨(R u85 Z1109 85),Z2009,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4167⟩⟩,⟨⟨(R u12 Z159 12),(R u21 Z1449 21),Z2348,Z3703⟩,⟨(R u91 Z558 91),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2647,Z4003⟩,⟨(R u91 Z979 91),Z1868,(R u121 Z2931 121),Z4097⟩,⟨(R u85 Z1170 85),(R u57 Z2067 57),(R u128 (R u120 Z3299 120) 128),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),Z2156,Z3385⟩,⟨Z405,Z1513,Z2382,Z3900⟩,⟨Z777,Z1753,(R u37 (R u21 Z2716 21) 37),Z4028⟩,⟨Z1039,Z1905,(R u121 Z2982 121),Z4121⟩⟩,⟨⟨(R u65 Z69 65),Z1331,Z2218,Z3522⟩,⟨(R u12 Z462 12),Z1538,(R u128 Z2478 128),Z3947⟩,⟨(R u85 (R u65 Z862 65) 85),Z1796,Z2823,Z4048⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u57 Z3117 57),Z4148⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1391 91),Z2276,Z3641⟩,⟨Z503,(R u91 Z1580 91),Z2606,Z3989⟩,⟨(R u114 Z929 114),(R (R Z1839 u44 44) u164 164),(R u128 (R u120 Z2900 120) 128),Z4081⟩,⟨Z1129,(R u120 Z2043 120),Z3211,Z1129⟩⟩,⟨⟨Z177,(R Z1470 u157 157),Z2358,Z3756⟩,⟨(R u12 Z576 12),(R u37 (R u1 Z1666 1) 37),Z2667,Z4008⟩,⟨Z989,(R u37 Z1875 37),(R u121 Z2935 121),Z4101⟩,⟨Z1187,(R u57 Z2080 57),(R u128 (R u120 Z3305 120) 128),Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1205 u56 56),(R u121 Z2102 121),(R u128 Z3313 128)⟩,⟨Z284,(R u85 Z1493 85),Z2366,Z3820⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R u120 Z2679 120),Z4015⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z4107⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1271 121),Z2168,Z3491⟩,⟨(R u1 Z421 1),Z1518,(R u15 Z2400 15),Z3907⟩,⟨(R u15 Z785 15),(R u114 Z1758 114),(R u101 (R u85 Z2745 85) 101),Z4035⟩,⟨(R u21 Z1049 21),(R u37 Z1911 37),(R u121 Z3037 121),Z4127⟩⟩,⟨⟨(R u1 Z90 1),Z1338,Z2250,Z3547⟩,⟨(R u12 Z472 12),Z1545,(R u114 Z2577 114),(R Z3952 u48 48)⟩,⟨Z894,Z1801,(R u120 Z2838 120),Z4068⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R u121 Z3138 121),Z4157⟩⟩,⟨⟨(R u12 Z149 12),(R u91 Z1424 91),(R u101 Z2316 101),Z3663⟩,⟨Z512,(R Z1603 u79 79),(R (R Z2618 u59 59) u179 179),Z3994⟩,⟨(R Z957 u27 27),Z1846,(R u57 Z2924 57),(R Z4086 u48 48)⟩,⟨(R u21 Z1142 21),(R u120 Z2051 120),Z3263,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1217 120),Z2117,Z3321⟩,⟨(R Z298 u69 69),Z1503,Z2370,Z3854⟩,⟨Z720,Z1723,(R u120 (R u114 Z2685 114) 120),Z4020⟩,⟨Z1021,(R u101 Z1892 101),(R u121 (R u114 Z2974 114) 121),Z4112⟩⟩,⟨⟨(R u1 Z45 1),Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u65 Z441 65),Z1524,Z2413,Z3916⟩,⟨Z818,Z1773,(R u120 (R u114 Z2790 114) 120),Z4039⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),(R u121 (R u91 Z3041 91) 121),Z4132⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1375 91),Z2255,Z3598⟩,⟨Z478,(R u15 Z1556 15),(R u114 Z2589 114),Z3960⟩,⟨Z920,Z1813,Z2851,Z4073⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),Z3155,Z4161⟩⟩,⟨⟨(R u12 Z155 12),Z1431,Z2335,Z3670⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2642,Z3998⟩,⟨(R u91 Z970 91),Z1865,(R u57 Z2928 57),Z4092⟩,⟨(R u85 Z1166 85),(R u120 Z2056 120),(R u128 (R u120 Z3295 120) 128),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1227 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327⟩,⟨Z400,Z1510,Z2374,Z3872⟩,⟨(R u15 Z734 15),Z1749,(R u120 Z2692 120),Z4024⟩,⟨Z1036,(R u101 Z1898 101),(R u121 Z2979 121),Z4117⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2205,Z3517⟩,⟨Z455,Z1533,(R u128 Z2469 128),Z3943⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,(R u114 Z2796 114),Z4044⟩,⟨(R u85 Z1068 85),Z1957,(R u57 Z3106 57),(R Z4138 u48 48)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1388 91),(R Z2272 u76 76),Z3632⟩,⟨Z492,(R u15 Z1563 15),(R u114 Z2593 114),Z3984⟩,⟨(R u114 Z925 114),Z1821,(R u120 Z2888 120),Z4078⟩,⟨(R u85 Z1111 85),Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z161 12),(R u21 Z1452 21),(R Z2351 u48 48),Z3742⟩,⟨(R (R Z560 u76 76) u79 79),(R u128 Z1641 128),Z2655,Z4004⟩,⟨(R u91 Z980 91),Z1869,(R u121 Z2932 121),Z4098⟩,⟨(R u85 Z1171 85),(R u57 Z2070 57),(R u128 Z3300 128),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),Z2164,Z3415⟩,⟨Z406,Z1514,Z2394,Z3903⟩,⟨(R u15 (R u12 Z778 12) 15),(R u114 Z1754 114),(R u37 (R u21 Z2719 21) 37),Z4029⟩,⟨Z1040,(R u37 Z1906 37),(R u121 Z3027 121),Z4122⟩⟩,⟨⟨(R u65 Z70 65),Z1334,Z2219,Z3524⟩,⟨(R u12 Z463 12),Z1539,Z2483,Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),Z1797,Z2824,Z4049⟩,⟨Z1076,(R u37 Z1961 37),(R u57 Z3118 57),Z4149⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1392 91),(R u37 Z2278 37),Z3645⟩,⟨Z504,(R u91 Z1584 91),Z2610,Z3990⟩,⟨Z930,(R (R Z1842 u44 44) u164 164),(R u120 Z2901 120),Z4082⟩,⟨(R u21 Z1130 21),(R u120 Z2045 120),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩⟩,⟨⟨Z180,(R u85 Z1475 85),Z2359,Z3769⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R u120 (R u114 Z2674 114) 120),Z4011⟩,⟨Z992,(R u37 Z1876 37),(R u121 Z2936 121),Z4102⟩,⟨Z1190,Z2086,(R u128 Z3306 128),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1206 u56 56),(R u121 Z2106 121),Z3317⟩,⟨Z287,Z1496,Z2367,Z3821⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120),Z4016⟩,⟨Z1016,(R u101 Z1889 101),(R u121 Z2942 121),Z4108⟩⟩,⟨⟨(R u1 Z39 1),(R u121 (R u91 Z1274 91) 121),Z2169,Z3493⟩,⟨(R u65 Z434 65),Z1519,(R u15 Z2401 15),(R Z3909 u48 48)⟩,⟨(R u12 Z788 12),Z1760,(R u101 (R u85 Z2746 85) 101),Z4036⟩,⟨(R u21 Z1052 21),(R u37 Z1913 37),(R u121 (R u91 Z3038 91) 121),Z4128⟩⟩,⟨⟨(R u1 Z91 1),Z1339,Z2251,Z3557⟩,⟨(R u12 Z473 12),Z1546,(R u114 Z2583 114),Z3956⟩,⟨Z897,Z1808,(R u120 Z2839 120),Z4069⟩,⟨(R u21 Z1083 21),(R u37 Z1974 37),(R u121 Z3143 121),Z4158⟩⟩,⟨⟨(R u12 Z150 12),(R u91 Z1425 91),(R u101 Z2320 101),Z3665⟩,⟨(R u15 (R u12 Z513 12) 15),Z1606,(R (R Z2619 u59 59) u179 179),Z3995⟩,⟨(R Z962 u27 27),Z1848,(R u57 Z2925 57),Z4089⟩,⟨(R u21 Z1144 21),Z2052,(R u128 (R u120 Z3292 120) 128),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1219,Z2135,Z3322⟩,⟨(R Z323 u5 5),Z1504,Z2371,Z3866⟩,⟨Z723,Z1727,(R u120 (R u114 Z2686 114) 120),Z4021⟩,⟨Z1022,(R u101 Z1894 101),(R u121 Z2975 121),Z4113⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u65 Z443 65),Z1527,Z2414,Z3917⟩,⟨Z819,Z1774,(R u120 (R u114 Z2791 114) 120),Z4040⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),Z3052,(R Z4134 u48 48)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1384 91),Z2260,Z3601⟩,⟨Z479,Z1557,(R u114 Z2590 114),Z3981⟩,⟨(R u114 Z922 114),Z1814,Z2852,Z4074⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),Z3158,Z4165⟩⟩,⟨⟨(R u12 Z156 12),(R Z1446 u76 76),Z2346,Z3689⟩,⟨(R u12 Z521 12),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2644,(R Z3999 u48 48)⟩,⟨(R u91 Z971 91),Z1866,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩,⟨(R u85 Z1167 85),(R u120 Z2057 120),(R u128 Z3296 128),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1229,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328⟩,⟨Z403,Z1511,Z2375,Z3898⟩,⟨(R u15 Z743 15),(R u114 Z1750 114),Z2700,(R Z4025 u48 48)⟩,⟨Z1037,(R u101 Z1901 101),(R u121 (R u114 Z2980 114) 121),Z4118⟩⟩,⟨⟨(R u65 Z67 65),Z1325,Z2214,Z3519⟩,⟨Z459,Z1536,(R u128 Z2473 128),Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),Z1787,(R u114 Z2797 114),Z4045⟩,⟨(R u85 Z1069 85),Z1958,(R u57 Z3111 57),(R Z4139 u48 48)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1389 91),(R Z2273 u76 76),Z3635⟩,⟨Z495,(R u15 Z1569 15),Z2594,Z3987⟩,⟨(R u114 Z927 114),Z1822,(R u128 (R u120 Z2894 120) 128),Z4079⟩,⟨(R u85 Z1112 85),(R (R Z2035 u48 48) u56 56),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨Z164,(R u21 Z1455 21),(R Z2353 u48 48),Z3746⟩,⟨(R u12 Z566 12),(R u128 Z1650 128),Z2656,Z4006⟩,⟨(R u91 Z982 91),Z1870,(R u121 Z2933 121),Z4099⟩,⟨Z1180,(R u57 Z2074 57),(R u128 (R u120 Z3301 120) 128),Z1180⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1256 u27 27),Z2165,Z3417⟩,⟨(R u1 Z408 1),Z1515,(R u15 Z2395 15),Z3904⟩,⟨(R u15 Z780 15),(R u114 Z1755 114),(R u37 (R u21 Z2720 21) 37),Z4031⟩,⟨Z1041,(R u37 Z1907 37),(R u121 Z3028 121),Z4123⟩⟩,⟨⟨(R u65 Z71 65),Z1335,Z2220,Z3525⟩,⟨Z469,Z1540,Z2488,Z3949⟩,⟨(R u85 (R u65 Z873 65) 85),Z1798,(R Z2829 u56 56),Z4065⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),Z3129,Z4151⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1393 91),(R u37 Z2287 37),Z3647⟩,⟨Z505,(R u91 Z1586 91),Z2613,Z3991⟩,⟨Z936,(R (R Z1843 u44 44) u164 164),(R u128 (R u120 Z2903 120) 128),Z4083⟩,⟨(R u21 Z1131 21),(R u120 Z2047 120),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1131 21)⟩⟩,⟨⟨Z183,(R u85 Z1482 85),Z2361,Z3810⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u114 Z2675 114),Z4012⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1878 37),(R u121 Z2937 121),Z4103⟩,⟨Z1193,(R u121 Z2093 121),(R u128 (R u120 Z3307 120) 128),Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1213,(R u121 Z2109 121),Z3318⟩,⟨Z288,Z1500,Z2368,Z3823⟩,⟨Z671,(R u101 (R u65 Z1704 65) 101),Z2683,Z4017⟩,⟨Z1018,(R u101 Z1890 101),(R u121 Z2943 121),Z4109⟩⟩,⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1277 91) 121),Z2170,Z3495⟩,⟨(R u65 Z437 65),Z1520,(R u15 Z2402 15),Z3912⟩,⟨(R u12 Z789 12),Z1765,Z2753,Z4037⟩,⟨(R u21 Z1057 21),(R u101 Z1932 101),(R u121 Z3039 121),Z4130⟩⟩,⟨⟨(R u1 Z92 1),Z1340,Z2252,Z3559⟩,⟨(R u12 Z474 12),Z1548,(R u114 Z2586 114),Z3958⟩,⟨(R Z906 u50 50),Z1809,(R u120 Z2840 120),(R Z4070 u48 48)⟩,⟨(R u21 Z1085 21),(R Z1983 u167 167),(R u121 Z3144 121),Z4159⟩⟩,⟨⟨Z151,(R u91 Z1427 91),Z2325,Z3666⟩,⟨(R u12 Z516 12),Z1608,Z2639,Z3996⟩,⟨(R u91 Z967 91),Z1853,(R u57 Z2926 57),Z4090⟩,⟨(R u85 Z1156 85),(R u120 Z2054 120),(R u128 Z3293 128),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1223 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3323⟩,⟨Z336,Z1506,Z2372,Z3868⟩,⟨(R u15 Z730 15),(R Z1735 u50 50),(R u114 Z2689 114),Z4022⟩,⟨Z1026,(R u101 Z1895 101),(R u121 (R u114 Z2977 114) 121),Z4114⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3503⟩,⟨(R u65 Z447 65),Z1529,Z2420,Z3941⟩,⟨Z830,Z1775,(R u120 (R u114 Z2792 114) 120),(R Z4041 u48 48)⟩,⟨(R u85 Z1064 85),(R u101 Z1938 101),Z3102,(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1386 91),Z2261,Z3602⟩,⟨Z484,(R u15 Z1561 15),(R u114 Z2591 114),Z3982⟩,⟨Z923,Z1817,Z2858,Z4076⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4166⟩⟩,⟨⟨(R u12 Z158 12),Z1447,Z2347,Z3694⟩,⟨(R u91 Z554 91),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2645,(R Z4000 u48 48)⟩,⟨Z972,Z1867,(R u121 Z2930 121),Z4094⟩,⟨(R u85 Z1168 85),Z2064,(R u128 (R u120 Z3298 120) 128),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2147,Z3351⟩,⟨Z404,Z1512,Z2379,Z3899⟩,⟨(R (R u15 Z745 15) u143 143),(R u114 Z1752 114),(R u37 (R u21 Z2710 21) 37),Z4027⟩,⟨Z1038,(R u101 (R Z1904 u69 69) 101),(R u121 (R u114 Z2981 114) 121),Z4119⟩⟩,⟨⟨(R u65 Z68 65),Z1328,Z2217,Z3521⟩,⟨(R u12 Z460 12),Z1537,(R u128 Z2477 128),Z3946⟩,⟨(R u21 (R u1 Z849 1) 21),Z1788,Z2806,Z4047⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),(R u57 Z3112 57),(R Z4140 u48 48)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1390 91),(R Z2275 u76 76),Z3639⟩,⟨Z502,(R u15 Z1573 15),Z2600,Z3988⟩,⟨(R u114 Z928 114),Z1825,(R u128 (R u120 Z2899 120) 128),Z4080⟩,⟨Z1128,Z2042,Z3209,Z1128⟩⟩,⟨⟨Z174,(R u21 Z1458 21),Z2356,Z3747⟩,⟨(R u12 Z567 12),Z1659,Z2657,Z4007⟩,⟨Z985,(R u37 Z1873 37),(R u121 Z2934 121),Z4100⟩,⟨Z1182,(R u57 Z2076 57),(R u128 (R u120 Z3304 120) 128),Z1182⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1265 91) 121),Z2166,Z3418⟩,⟨(R u1 Z414 1),Z1516,(R u15 Z2398 15),Z3905⟩,⟨(R u15 (R u12 Z782 12) 15),Z1756,(R u101 (R u85 Z2736 85) 101),Z4032⟩,⟨(R u21 Z1046 21),(R u37 Z1908 37),(R u121 (R u91 Z3029 91) 121),(R Z4124 u48 48)⟩⟩,⟨⟨Z87,Z1336,Z2221,Z3545⟩,⟨(R u12 Z470 12),Z1543,(R Z2511 u50 50),Z3950⟩,⟨(R u85 (R u65 Z875 65) 85),Z1799,(R Z2830 u56 56),Z4066⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z3132 121),Z4152⟩⟩,⟨⟨Z141,(R u91 Z1421 91),(R u37 Z2290 37),Z3651⟩,⟨(R Z506 u76 76),(R u91 Z1592 91),(R (R Z2615 u59 59) u179 179),Z3992⟩,⟨Z943,(R (R Z1844 u44 44) u164 164),(R u120 Z2908 120),Z4084⟩,⟨(R u21 Z1133 21),Z2048,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1133 21)⟩⟩,⟨⟨Z186,(R u85 Z1488 85),Z2362,Z3816⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R u114 Z2676 114),Z4013⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1879 37),(R u121 Z2938 121),Z4104⟩,⟨Z1196,(R u121 Z2096 121),(R u128 (R u120 Z3308 120) 128),Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
