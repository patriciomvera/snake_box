import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2543380 : Store4 := (node (node (node (node (node (lf 286725) (lf 1053944579064430754) (lf 188022327394326) (lf 3539273)) (node (lf 86321394720901) (lf 1396149973036613654) (lf 1892579) (lf 10200834072)) (node (lf 87421443301511) (lf 516145) (lf 8855513644349823500462) (lf 15435874339)) (node (lf 1335331) (lf 1053962173398220994) (lf 141304359002361) (lf 16913031292))) (node (node (lf 2483200005) (lf 11879702695) (lf 16846119067) (lf 3359079)) (node (lf 936828446616682632) (lf 136901614280873) (lf 130857387704518) (lf 86871887822876)) (node (lf 84122774184073) (lf 1679557) (lf 2056419) (lf 109962437656616)) (node (lf 11342749829) (lf 14966989007) (lf 3187075) (lf 139652339056726))) (node (node (lf 13355786375) (lf 3288670225) (lf 53332690034775) (lf 3449251)) (node (lf 7748434236364146507923) (lf 8389107771) (lf 909419) (lf 139648446742556)) (node (lf 981886983818403986) (lf 127008023109831) (lf 17181909176) (lf 12080472116)) (node (lf 127004935774343) (lf 62128917192721) (lf 3473689) (lf 16913358972))) (node (node (lf 92918464454791) (lf 6863008549520194945170) (lf 123710025097375) (lf 9663963152)) (node (lf 10537312389) (lf 8523341883) (lf 1957999) (lf 11274616867)) (node (lf 2080579601) (lf 114362699792580) (lf 69826438225983) (lf 139650191573046)) (node (lf 101716168319113) (lf 8855446076609906966728) (lf 3522869) (lf 101716168319113)))) (node (node (node (lf 1204357) (lf 11879686309) (lf 122060220809366) (lf 3359055)) (node (lf 112710479126669) (lf 855785096552530086) (lf 15839543460) (lf 100065759117336)) (node (lf 118207768879239) (lf 581699) (lf 13577312605488510992464) (lf 16107044899)) (node (lf 1368227) (lf 15906513101) (lf 141304358969569) (lf 123158724870216))) (node (node (lf 13221568645) (lf 12819226791) (lf 1794205) (lf 3539303)) (node (lf 936845489248239752) (lf 1116994424628740264) (lf 1071983720075411622) (lf 98966515908636)) (node (lf 828746454143238280) (lf 1630279) (lf 1859763) (lf 15771959336)) (node (lf 12148056197) (lf 16040714439) (lf 3293443) (lf 131956428636256))) (node (node (lf 13355901063) (lf 132503030849681) (lf 69825498701855) (lf 3187075)) (node (lf 99516071190675) (lf 4094009373) (lf 2056427) (lf 98966650126366)) (node (lf 12684861595) (lf 7896134315035445444742) (lf 17114816731) (lf 138550545711156)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 3408169) (lf 138554572243056))) (node (node (lf 110512261111943) (lf 103916265447589) (lf 140202699612319) (lf 9664225296)) (node (lf 1237015) (lf 8523341871) (lf 110620845065368920025317422) (lf 12214255651)) (node (lf 6509813777) (lf 114362699792520) (lf 1720444884026638398) (lf 14362894422)) (node (lf 828759099802157192) (lf 1728659) (lf 3506487) (lf 828759099802157192)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 1794139) (lf 3490135)) (node (lf 96217938927759) (lf 855784546461073558) (lf 1892455) (lf 117657945423896)) (node (lf 118209782145171) (lf 1859779) (lf 141303419363565) (lf 16912449571)) (node (lf 29140078370853) (lf 1679501) (lf 141304224686305) (lf 138551887888456))) (node (node (lf 11074183301) (lf 16040583343) (lf 1843357) (lf 3375473)) (node (lf 10403094675) (lf 16845873339) (lf 66527500755017) (lf 109961632350236)) (node (lf 101165338640520) (lf 56630687948871) (lf 991285) (lf 139649252048936)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 3482023) (lf 15772467302))) (node (node (lf 40134925950983) (lf 132503030800529) (lf 105784551419033653416149022) (lf 3383707)) (node (lf 12147925139) (lf 139100906021045) (lf 16980517101) (lf 109961766567966)) (node (lf 87421577519247) (lf 1646665) (lf 2072701) (lf 109963377180726)) (node (lf 1384489) (lf 132505178579145) (lf 3522857) (lf 139654889193596))) (node (node (lf 92919001325701) (lf 846777897163571348) (lf 140202699514015) (lf 123154966773776)) (node (lf 47832446984211) (lf 140200551866551) (lf 132507192058063) (lf 1335363)) (node (lf 6509797401) (lf 745539) (lf 141304358887647) (lf 15436636262)) (node (lf 1433773) (lf 1728709) (lf 3440961) (lf 1433773)))) (node (node (node (lf 873787397950718084) (lf 15906349229) (lf 1794203) (lf 3318163)) (node (lf 113811198828687) (lf 101717107875993) (lf 1612345848116068390) (lf 131951596797976)) (node (lf 118209782145159) (lf 13758963909) (lf 1153054011731837136) (lf 98967321215016)) (node (lf 99517413531813) (lf 5302181903) (lf 1157564759124345056) (lf 15772336214))) (node (node (lf 4764917767) (lf 3288719401) (lf 2072733) (lf 3539313)) (node (lf 12013723795) (lf 16845856923) (lf 66528037642281) (lf 15771861020)) (node (lf 120407194837147) (lf 113812943986823) (lf 2097401) (lf 109963242962996)) (node (lf 100617059377319) (lf 62127843418185) (lf 3326217) (lf 139653412798566))) (node (node (lf 40134926016521) (lf 12550840499) (lf 123710025162959) (lf 3539327)) (node (lf 99516071190661) (lf 851282596235411612) (lf 16980484301) (lf 131951999451166)) (node (lf 999903581552459918) (lf 12101532526851584983048) (lf 17249050813) (lf 15772074038)) (node (lf 10920940892388331929608) (lf 132506252353737) (lf 3326251) (lf 10920940892388331929608))) (node (node (lf 110511187435657) (lf 1499191) (lf 6510338129) (lf 138548129792016)) (node (lf 84023517438318590189256710) (lf 140200551833759) (lf 140203773452495) (lf 14362001443)) (node (lf 204817) (lf 1794253) (lf 1153061709118554302) (lf 16107724912)) (node (lf 1433763) (lf 1761367) (lf 3375433) (lf 1433763))))) (node (node (node (node (lf 286727) (lf 1417261) (lf 1540282755446259734) (lf 3162443)) (node (lf 95117487743109) (lf 101717107957927) (lf 15235326117) (lf 10939990040)) (node (lf 100615985504407) (lf 175926021685296) (lf 9372026984762365821102) (lf 15436374118)) (node (lf 303139) (lf 7315497029) (lf 141304359002353) (lf 17046683715))) (node (node (lf 9463472261) (lf 12819243183) (lf 1843419) (lf 3424615)) (node (lf 7674638247921714299016) (lf 136901614280857) (lf 130857387704486) (lf 10469269532)) (node (lf 101715094462613) (lf 13758931077) (lf 2056403) (lf 117659019165736)) (node (lf 99517413499013) (lf 16040730831) (lf 3195139) (lf 126458870415456))) (node (node (lf 11208351879) (lf 7583703081) (lf 53332690001999) (lf 3473785)) (node (lf 1220629) (lf 4094074925) (lf 1941739) (lf 10603487262)) (node (lf 981886983952621714) (lf 118211393151111) (lf 17114833147) (lf 15772057652)) (node (lf 127005875364007) (lf 123709085573321) (lf 3227941) (lf 17046683755))) (node (node (lf 110510650499207) (lf 1482805) (lf 140202833862815) (lf 10939924496)) (node (lf 12147990677) (lf 4228309039) (lf 69826572574823) (lf 11275624488)) (node (lf 253977) (lf 936859236700815496) (lf 210015244632158) (lf 13422362691)) (node (lf 6789194545579406164104) (lf 8855446076609906966672) (lf 3359031) (lf 6789194545579406164104)))) (node (node (node (lf 1335429) (lf 12685025453) (lf 118211594469526) (lf 3359063)) (node (lf 112711552868493) (lf 855785096552530070) (lf 15168209060) (lf 10201096216)) (node (lf 118209782161559) (lf 1614019) (lf 13577312605488510992432) (lf 16107462768)) (node (lf 1466531) (lf 1679557) (lf 141304358904033) (lf 126457259802696))) (node (node (lf 10000375941) (lf 11745419407) (lf 16980336797) (lf 3309933)) (node (lf 1204243) (lf 1116994424628641944) (lf 66528037642343) (lf 100066027552796)) (node (lf 84122707067016) (lf 47834058006599) (lf 1728691) (lf 131952670539816)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 3318163) (lf 136354475212896))) (node (node (lf 13356032135) (lf 97318390276241) (lf 69825364451415) (lf 3219847)) (node (lf 10268876947) (lf 8389107757) (lf 1941613) (lf 100066161770526)) (node (lf 10537312397) (lf 8486430125394151096454) (lf 17114816699) (lf 139650057355316)) (node (lf 8486322024707362447522) (lf 123709085573265) (lf 3424553) (lf 139654083887216))) (node (node (lf 84122371432581) (lf 101716973625493) (lf 140202699579599) (lf 13087408144)) (node (lf 30238650343447) (lf 8523341855) (lf 110621361578709332567638062) (lf 12215148598)) (node (lf 794655) (lf 114362699776136) (lf 1720444884026638398) (lf 15033172035)) (node (lf 385069) (lf 14698602707) (lf 3522871) (lf 385069)))) (node (node (node (lf 1597575) (lf 11611185293) (lf 190221820583962) (lf 3539287)) (node (lf 113810124972175) (lf 101717107974313) (lf 61029808136231) (lf 123155503644696)) (node (lf 100615985488007) (lf 1613893) (lf 141303419363537) (lf 16912769148)) (node (lf 24741763391493) (lf 15906480269) (lf 141303956250849) (lf 139651399532616))) (node (node (lf 13221798021) (lf 16040452239) (lf 15101173917) (lf 3441009)) (node (lf 12013707411) (lf 12819325083) (lf 66527500754985) (lf 117658213859356)) (node (lf 101165338624136) (lf 56630687883271) (lf 1024053) (lf 100067638165556)) (node (lf 56628540153895) (lf 1712209) (lf 3514795) (lf 131956831289446))) (node (node (lf 40134925950981) (lf 1080961229026328744) (lf 123710025195735) (lf 3441023)) (node (lf 86321931657349) (lf 103915996946589) (lf 16175177933) (lf 117658348077086)) (node (lf 855771350710796430) (lf 44535120453641) (lf 17249050875) (lf 117659958689846)) (node (lf 10920688686960707141640) (lf 132506252353741) (lf 3195179) (lf 10920688686960707141640))) (node (node (lf 110511187370117) (lf 828761849185206420) (lf 9371954918371161194702) (lf 126453501706256)) (node (lf 47832447049751) (lf 140200551866527) (lf 132507192058031) (lf 1597603)) (node (lf 237585) (lf 12175328519692063703106) (lf 141304358887615) (lf 876611)) (node (lf 1417379) (lf 14161584277) (lf 3522881) (lf 1417379)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 16846151899) (lf 3375457)) (node (lf 927837191354310790) (lf 136901614297257) (lf 13208364209916567142438) (lf 136349643374616)) (node (lf 7896026202252887867526) (lf 1646789) (lf 1085498367919390896) (lf 100066832859176)) (node (lf 11611218085) (lf 7449862223) (lf 1157564758855909600) (lf 131955757547606))) (node (node (lf 9597689991) (lf 62125695688745) (lf 16980222109) (lf 3252619)) (node (lf 14161207443) (lf 9224227824150620029082) (lf 62129453998121) (lf 131951865233436)) (node (lf 102815008776339) (lf 127008023060679) (lf 17181909176) (lf 117659824472116)) (node (lf 127005338443943) (lf 62128917192777) (lf 3178773) (lf 16108052592))) (node (node (lf 40134926082057) (lf 12148170899) (lf 140202833862871) (lf 83572547584016)) (node (lf 10268876933) (lf 1135011022429847708) (lf 16980484269) (lf 136350046027806)) (node (lf 999903581552427150) (lf 12101532530700077023240) (lf 16980484285) (lf 131953610063926)) (node (lf 10920940892388331913224) (lf 123709085524113) (lf 3375413) (lf 10920940892388331913224))) (node (node (lf 110512261177481) (lf 170428463505446) (lf 193520556818512) (lf 139647641436176)) (node (lf 87421443301523) (lf 140200551768223) (lf 140203773452463) (lf 14362632278)) (node (lf 6509764625) (lf 1695939) (lf 1153061709118423230) (lf 16643981379)) (node (lf 1532079) (lf 52232641372183) (lf 3424585) (lf 1532079))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 1540282755446259734) (lf 3195211)) (node (lf 112709673787525) (lf 101717107859607) (lf 15906414757) (lf 92369177608216)) (node (lf 118208171548823) (lf 1597507) (lf 9372022478413690945710) (lf 1925155)) (node (lf 319523) (lf 14027432133) (lf 141304359002337) (lf 17047249022))) (node (node (lf 10000343173) (lf 11879702671) (lf 15101288605) (lf 3457383)) (node (lf 936845489248256140) (lf 136901614182553) (lf 127008761233574) (lf 10940022812)) (node (lf 101715094462601) (lf 13758931077) (lf 2056371) (lf 123156577386536)) (node (lf 12148121765) (lf 14027448463) (lf 3227907) (lf 15033262176))) (node (node (lf 13355835527) (lf 62125695639569) (lf 69825498701911) (lf 3506553)) (node (lf 10182728842672787832836) (lf 4094074909) (lf 1958123) (lf 10940039198)) (node (lf 1286173) (lf 127007486173319) (lf 16980599003) (lf 131953475846196)) (node (lf 127005338427527) (lf 132505178595529) (lf 3326247) (lf 17047576702))) (node (node (lf 92919001325703) (lf 1387141674136010772) (lf 140202699612375) (lf 98965710602256)) (node (lf 12147925125) (lf 4228309023) (lf 69826572574799) (lf 12080021539)) (node (lf 6509813785) (lf 936859236700815496) (lf 210015244632126) (lf 13423370312)) (node (lf 828759099802173604) (lf 1761491) (lf 3424567) (lf 828759099802173604)))) (node (node (node (lf 1597573) (lf 11879686285) (lf 122060220711062) (lf 3424599)) (node (lf 918828892453707908) (lf 828762948696850582) (lf 129757540286628) (lf 13087473688)) (node (lf 100615985488019) (lf 1630403) (lf 13577312605488242360368) (lf 16643981347)) (node (lf 1859747) (lf 15906480325) (lf 141304224751857) (lf 131954818023496))) (node (node (lf 11074117765) (lf 16040452263) (lf 1843405) (lf 3211631)) (node (lf 1543675923) (lf 12819341499) (lf 62129454243913) (lf 10469531676)) (node (lf 101165338640532) (lf 56630687899719) (lf 137454121795762) (lf 136350717116456)) (node (lf 1368103) (lf 16040845519) (lf 3350935) (lf 138553498501216))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 69825364418639) (lf 3416479)) (node (lf 99516339626131) (lf 8389107741) (lf 68727060930637) (lf 10603749406)) (node (lf 12684861581) (lf 8486466154191170060422) (lf 16846119099) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 132505178595473) (lf 3457321) (lf 138555109113976))) (node (node (lf 92918464454789) (lf 103915996881045) (lf 122609976598687) (lf 109960827043856)) (node (lf 47830836387863) (lf 69823216672799) (lf 110621361574202983892762670) (lf 548899)) (node (lf 1946361873) (lf 647235) (lf 141304358985967) (lf 15033983072)) (node (lf 385059) (lf 14430134419) (lf 3350935) (lf 385059)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 1827035) (lf 3440987)) (node (lf 96217938911367) (lf 101717107974297) (lf 1612349146718330950) (lf 126454038577176)) (node (lf 118208171532423) (lf 1459208065340948484) (lf 141303419347153) (lf 17046683683)) (node (lf 29139809902597) (lf 1695823) (lf 1157564759124410608) (lf 123159664394326))) (node (node (lf 7231862348606289805445) (lf 8781505959783715618958) (lf 2072781) (lf 3457393)) (node (lf 14161191059) (lf 16845889723) (lf 57731273269289) (lf 123155772080156)) (node (lf 87421711769747) (lf 118211393167559) (lf 2039929) (lf 12080144436)) (node (lf 56628540203047) (lf 62127843434569) (lf 3547567) (lf 136354877866086))) (node (node (lf 22541666230281) (lf 1080961229026328720) (lf 140202833862875) (lf 3473791)) (node (lf 99516339658901) (lf 139100905971885) (lf 16175177901) (lf 123155906297886)) (node (lf 999886538786652302) (lf 12101532530700077023300) (lf 141304224768189) (lf 123157516910646)) (node (lf 10920940892388331929636) (lf 123709085556881) (lf 3244331) (lf 10920940892388331929636))) (node (node (lf 110512261111941) (lf 846776247694688404) (lf 9371954918371161129118) (lf 131951059927056)) (node (lf 47832446984199) (lf 105015642808479) (lf 140203907735759) (lf 13422362659)) (node (lf 6509797393) (lf 1695949) (lf 140204578824383) (lf 1925187)) (node (lf 1532077) (lf 1613973) (lf 3547567) (lf 1532077)))) (node (node (node (lf 1409359877) (lf 1433647) (lf 14967070875) (lf 3490145)) (node (lf 114908697059465) (lf 136901614297241) (lf 127008828350631) (lf 138548666662936)) (node (lf 1253401) (lf 13490495621) (lf 1153054011731607728) (lf 11274838056)) (node (lf 99517145063557) (lf 100949364644900102929432590) (lf 1157563659344281824) (lf 136353804124246))) (node (node (lf 10134560903) (lf 7583703087) (lf 1135030266031079580) (lf 3375481)) (node (lf 12013756563) (lf 1548349) (lf 66527500509225) (lf 136349911810076)) (node (lf 120407194820755) (lf 118210990497927) (lf 17181909176) (lf 123157382692916)) (node (lf 100616656707719) (lf 53331750363153) (lf 3211543) (lf 16644923512))) (node (node (lf 79791760533807327459983364) (lf 12550856883) (lf 123710025162911) (lf 85771570872336)) (node (lf 12147957909) (lf 1564735) (lf 15906480301) (lf 138549069316126)) (node (lf 253981) (lf 12101532530700077006856) (lf 1153060609606910140) (lf 136351656640566)) (node (lf 101716705222823) (lf 132505178546321) (lf 3391797) (lf 101716705222823))) (node (node (lf 110512261243017) (lf 170428463505430) (lf 17248821457) (lf 85772107743256)) (node (lf 100615582834835) (lf 1144019321196298414) (lf 131407143362735) (lf 15033172003)) (node (lf 794649) (lf 1794255) (lf 1153061708313116862) (lf 16644595832)) (node (lf 1925295) (lf 188022797295686) (lf 3457353) (lf 1925295))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 122060220809414) (lf 3293515)) (node (lf 95118293082253) (lf 105015642742935) (lf 15839543492) (lf 98966247473176)) (node (lf 100615582834823) (lf 565315) (lf 1974385) (lf 1925283)) (node (lf 1351843) (lf 1712333) (lf 141304358969585) (lf 117661166649416))) (node (node (lf 11074084997) (lf 16040468655) (lf 2072795) (lf 3506535)) (node (lf 936845489248256136) (lf 833265998702641304) (lf 130857387475110) (lf 92369446043676)) (node (lf 101715094446217) (lf 1613957) (lf 1859795) (lf 126455112319016)) (node (lf 11611185285) (lf 14966972615) (lf 3252619) (lf 15772418144))) (node (node (lf 11208417415) (lf 132503030849705) (lf 53332690001951) (lf 3539321)) (node (lf 86321931657363) (lf 8389107765) (lf 1925347) (lf 92369580261406)) (node (lf 4093878299) (lf 127008023044231) (lf 16980598971) (lf 136351522422836)) (node (lf 127005875298439) (lf 114912858284177) (lf 3375401) (lf 136355548954736))) (node (node (lf 110511187370119) (lf 101716973740197) (lf 122610245099679) (lf 100065222246416)) (node (lf 6641530511650192507012) (lf 8523341879) (lf 69826572574767) (lf 12080930868)) (node (lf 253969) (lf 110514207752328) (lf 210015244501054) (lf 14362001475)) (node (lf 828755251310133384) (lf 1794259) (lf 3473719) (lf 828755251310133384)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 999917328870719638) (lf 3473751)) (node (lf 87420906365063) (lf 855785096552431766) (lf 15839297700) (lf 109961363914776)) (node (lf 118208171532435) (lf 1728707) (lf 13577312604388730732592) (lf 16644333688)) (node (lf 1351717) (lf 1941709) (lf 141304224751841) (lf 136352864600136))) (node (node (lf 13221601413) (lf 12819226767) (lf 2072801) (lf 3342703)) (node (lf 10134659219) (lf 12685107355) (lf 62129454243881) (lf 13087506460)) (node (lf 828746454143238280) (lf 47833655336967) (lf 1024121) (lf 138549740404776)) (node (lf 30239724216359) (lf 16040714383) (lf 3449251) (lf 139653010145376))) (node (node (lf 1122313) (lf 132503030833297) (lf 69825364418591) (lf 3359103)) (node (lf 10537312403) (lf 103916399665309) (lf 13429788191944845393964) (lf 13087522846)) (node (lf 846763051944411276) (lf 8486466157489704943750) (lf 9372081034554964132026) (lf 13087719478)) (node (lf 8486322024707295297670) (lf 123709085556937) (lf 3506473) (lf 139654620758136))) (node (node (lf 110510650499205) (lf 846777897163571364) (lf 140202699579551) (lf 117657408552976)) (node (lf 47832447000599) (lf 105015911309471) (lf 140203907735783) (lf 1597475)) (node (lf 237593) (lf 745551) (lf 141304358985919) (lf 15435874371)) (node (lf 10994736881380318609442) (lf 14698569875) (lf 3375425) (lf 10994736881380318609442)))) (node (node (node (lf 1597587) (lf 12684992653) (lf 2056411) (lf 3211615)) (node (lf 113810124955783) (lf 136901614297269) (lf 1612349146718330918) (lf 15771828248)) (node (lf 118209782210711) (lf 13758963909) (lf 141303419347121) (lf 17046986878)) (node (lf 10773096719422698307588) (lf 6376005711) (lf 1157564759124410592) (lf 126458199326806))) (node (node (lf 2617434119) (lf 1450033) (lf 1679517) (lf 3482023)) (node (lf 10403111059) (lf 12550824091) (lf 66528037642313) (lf 126454307012636)) (node (lf 102815008792731) (lf 127007486189767) (lf 25233924200) (lf 13087703092)) (node (lf 88859811120685952352403462) (lf 53331750395977) (lf 3178761) (lf 138553901154406))) (node (node (lf 40133852274697) (lf 12282405043) (lf 123710025195679) (lf 3506559)) (node (lf 10537345173) (lf 139100905971869) (lf 139104396091565) (lf 126454441230366)) (node (lf 999903581552459926) (lf 12101424440460528091144) (lf 17249050861) (lf 126456051843126)) (node (lf 10920940888539839889416) (lf 132505178579089) (lf 3309867) (lf 10920940888539839889416))) (node (node (lf 92919001391241) (lf 846777897163456660) (lf 1843297) (lf 136349106503696)) (node (lf 84022336846697872777953286) (lf 140200551833775) (lf 140203907735727) (lf 13423108168)) (node (lf 794653) (lf 1679555) (lf 1153061709118554334) (lf 16107044931)) (node (lf 1925293) (lf 14094467220) (lf 3178821) (lf 1925293)))) (node (node (node (lf 2483101701) (lf 7449600047) (lf 14698569883) (lf 3514795)) (node (lf 792713258540826760) (lf 101716973658265) (lf 131407143297191) (lf 139648178307096)) (node (lf 1261021641035644936) (lf 13490495621) (lf 1153054011597390000) (lf 13087604776)) (node (lf 12148088997) (lf 14027448519) (lf 3162371) (lf 138552827412566))) (node (node (lf 11208302727) (lf 3288703017) (lf 1826911) (lf 3424633)) (node (lf 14161240211) (lf 4094124061) (lf 893035) (lf 138548935098396)) (node (lf 981871590655615122) (lf 127007083520135) (lf 2039992) (lf 126455917625396)) (node (lf 127005875314855) (lf 62127843385361) (lf 3293463) (lf 16912449643))) (node (node (lf 84122371432583) (lf 12282388627) (lf 140202833862863) (lf 86871082516496)) (node (lf 99516339626117) (lf 4228341815) (lf 9298240007368015970476) (lf 139648580960286)) (node (lf 6509813789) (lf 114912455614601) (lf 2089087) (lf 138550679928886)) (node (lf 101716168335497) (lf 132506252353681) (lf 3473717) (lf 101716168335497))) (node (node (lf 6198790635083801870468) (lf 170427993604118) (lf 140752589668560) (lf 86871619387416)) (node (lf 118207768879251) (lf 1144019321196232862) (lf 140203773255855) (lf 15033720928)) (node (lf 794641) (lf 1794243) (lf 1148555359906676926) (lf 16912449603)) (node (lf 1532067) (lf 188022797295638) (lf 3490121) (lf 1532067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x623e9c32d07f9 0xa2a3eac05f00d6 0xbb42b347d784ae 0x19c03980188fb3) (w 0x1f7623584068fb7 0x17e43efc6510c15 0x16c431284988fc3 0x6cc20185b18c1e)) (q (w 0x178a3f1c32d096a 0x11243ec45e38ca2 0x1f9e29484a28fcb 0x9d23f4c4e30ac9) (w 0x1fae29583f3033e 0x159a3f6c5230aed 0x1fbe30685af0ca6 0x1fc623084570701))) (q (q (w 0x10223f9c0f304f9 0x194432747f5820a 0x3ec08080188fef 0x39418e83f68ff3) (w 0x1ff6150853e8ff7 0x1ffe18d819f091d 0x186a400c64b0c09 0x1cb230dc64f0ca2)) (q (w 0x14e2401c29f0546 0xbe414548058b02 0x20262688486900f 0x187c30e480b8636) (w 0x203619d840a8c3b 0x200c38c82a50e8d 0x203e2a1855c9007 0x159a408c33d0819)))) (q (q (q (w 0x19442f7481385ce 0x3de2de80f6902b 0x1aa22dec5e30bdd 0x1944318481781ba) (w 0x16ae2d585be9033 0x1d2a2dfc0dd025d 0x1864303481b81ba 0x20760f783730bae)) (q (w 0x207e068825b04e1 0xff2410c0d10031 0xcf400c43998732 0x7bc2d685d89047) (w 0x176623787f48b5b 0xe023fac0d7102d 0xda240bc429086e 0x8021c2c367070a))) (q (q (w 0x19342ee48258412 0x1c3c3be80188bbb 0x1df619e840a8c9b 0xa3a413c2d704e1) (w 0x95c41348298372 0x20ae1788200904f 0x14ea40ac8150c9d 0xc34411482d8b02)) (q (w 0x61c0c481e69047 0x18fe320863e905f 0x117420648318be2 0x188632886209067) (w 0x7ba41ac52b0519 0x118c23f45d78bae 0x193e40c864e906f 0xe2c1c048198aca))))) (q (q (q (q (w 0x3fc00c4839882a 0x1b3c00c483b8212 0x42407f86c58d8a 0x1fe436946cf820a) (w 0x1b3e36786fb0ed2 0x9d23fcc0e51041 0xe1c16d836b004e 0xe0400c8317086a)) (q (w 0x208629583e707d2 0xe0412d84170a59 0xfdc18e83170032 0xdaa410c7f91042) (w 0x1f6c18b883d870e 0x1f6e1f383e90702 0x1f6c41fc31b07ed 0x32c00c47db861a))) (q (q (w 0xc343ed884181b6 0x29c092815a8fb7 0x5fc0b5866f0da6 0x211619383f69087) (w 0x205c19184170879 0xf94204484787ee 0x210441c83f69093 0x1f5609a87d49073)) (q (w 0x21061f288390811 0xf9409188471075 0x1a1c14b86888247 0xa7415187329077) (w 0x14cc34e483b9076 0x9842a9852c908f 0x212e1f2884101fe 0x21360e481fb03fa)))) (q (q (q (w 0x62427c2e704f5 0x1222428c0d3018e 0x5dc33e48538996 0x137a42bc81710ab) (w 0x10742394859871a 0x11ce0ad8153074e 0x1f6a42dc337102d 0x1f6e0258189066e)) (q (w 0x14b242ec31b0915 0x205c410485f8a9a 0xa5c0e481f103f6 0x208629f81890542) (w 0x1a5c186833710ad 0x21860b5867e90af 0x19f43438439108d 0x63c0ea486382ee))) (q (q (w 0x205e186881690cb 0x17a42d9861107f9 0x219e173844504f6 0x90c0ea818f0911) (w 0x9ac1fb48698976 0x143c1aa88530626 0x16bc2d986330bfe 0x148c43485cb0b9e)) (q (w 0xdd41d384df0afe 0x90c1dd86970652 0x21522d7c6990976 0x161c2d785b3902e) (w 0x1a3c34b81ad0b02 0x8a40f886850a72 0x14fc15082970392 0x16ca2d7c04b0312)))))) (q (q (q (q (q (w 0x190430645b38d2e 0xff440bc6530c1b 0x1a441a085b290a7 0x20ec2d7869f10ce) (w 0xca429f886304c6 0x215c24e849f035a 0x16ce32085fa8b5f 0x17922fdc5430aed)) (q (w 0x9ec2f2c6530c82 0x137a431c56710af 0x21a6243848b042a 0x172a435c2d50401) (w 0xb4443545cb8c82 0x14b42b7828a90d7 0xc9c434486d84be 0x21c612b827290df))) (q (q (w 0x121a439c44507f9 0xacc17e487589b2 0x30243bc15b02aa 0x145c42c487984b6) (w 0x12240f4848b041e 0x80242cc2a1033e 0x9cc13882ef0422 0x6243dc2570fae)) (q (w 0x974296487d819a 0x184630f861090ff 0x97410048818bd2 0x220e173886284bb) (w 0x218a442c5450a59 0x1462443c44905da 0x722444c51d041e 0x8020eec22103ba)))) (q (q (q (w 0x220413f488b8a96 0x223630f85fe9103 0x223e0ec835b0b9e 0x224612184bb0776) (w 0x16962d385a50009 0x217a2d3c13702ad 0x16b4317485f87d6 0x224e12b826e8b5b)) (q (w 0x17aa2e8c5b50ba1 0x6ec10045eb8b6a 0xeec25d835a912b 0x16d62da85e086b7) (w 0x21c22f0c1a51125 0xc4c2454897852e 0xeec1aa4899831e 0x17562ea81ee9137))) (q (q (w 0x227613d82dd0afd 0x80244fc05b06b1 0x18d2450c2d3059e 0x161c3e446358c6e) (w 0x16343e548a38b02 0x9c2451c8a30fa2 0x18dc2fe48a58422 0x229e05e82608bfb)) (q (w 0xf061dd83c10cd9 0x1f5a454c2971125 0x136c24448ab852e 0x16842cf8004915b) (w 0x9c4018887c8b3f 0x95c14b88a11152 0x21f631b85cc8b43 0x21b2440c8810801))))) (q (q (q (q (w 0xc400c80b5015e 0x95c14b88a904e2 0x222e264888a90db 0x16860c481c30b41) (w 0xa02457c1390701 0x150c2bc48b185ca 0x7760c481dc9167 0x16b245ac2dd0501)) (q (w 0x159c10f84e905c2 0x5f42d7421f8ac6 0xc3419b88208b5b 0x14fa2d7c49d0096) (w 0xc9c2454821852e 0x3bc3058400916f 0x22e617c857e8c17 0x29245dc5330ebd))) (q (q (w 0x3a413f48bd810e 0xc6c1b548bf8812 0xfa412f852c9183 0x231609a80c09187) (w 0x212a463c2f30afd 0x1d2c433873b0682 0x1d0c0e4858103f6 0x20ec15182a50e92)) (q (w 0x6b429f8539053a 0x12c18683290312 0x212e2d6811d093a 0x27c053808907c1) (w 0x232e03580a09193 0x14fa466c0591121 0x23462d688cf853a 0x14fc29c82a51099)))) (q (q (q (w 0x12c18681890682 0x212c13185ad093a 0x219c391484b91a2 0x219c3ad484d8e36) (w 0xa9429f48d38f36 0x199a46bc5ad11ab 0x22440278059014e 0x14fa333c8670ea2)) (q (w 0xca446986671086 0x199e1d5839f074e 0x8a4333858d0a39 0x235c0e4884d0442) (w 0x127c1948189035a 0xd241cf88d10b5a 0x199e025830d1096 0x13c02c80a70cf5))) (q (q (w 0x72439882211122 0x1604451879311ae 0x23441948189035a 0xc341a483ab073e) (w 0x212c33385390096 0x7240fe87da8ccf 0x624333853f054a 0x199e46885ad0096)) (q (w 0x4140a987d50255 0x5ac0bf86dd0cf2 0x12c186818910a2 0x6b419488670f3e) (w 0x8ac11481770d7e 0x62429f82a50392 0x19e20a9c75f0096 0x224402780591192))))))) (q (q (q (q (q (q (w 0x7740e4872f0456 0xd043c8853f054a 0xca40c481ad0676 0x161c45184770096) (w 0x199c2d681530fa2 0x1f0442d47d591a2 0x29c33c4843861a 0x2244466839f009e)) (q (w 0x8ac42187910692 0xa940ee81c90e5e 0xca40c481ad0a7e 0x54c451804b061a) (w 0x199c3ea88d10b5a 0xdd41be843c82a7 0x210e0bb86be8fab 0x54e29c866702a6))) (q (q (w 0x2102333c2e504f5 0x54a420c30d0682 0xadc296484b8a66 0x200430b484d8572) (w 0x8ac04f480186e6 0x724178857e90a3 0xbc60c481fb0a96 0x15fa42dc54b118d)) (q (w 0x8a442088390246 0xa7415281c903fa 0xc340c4853f07ca 0x154423b849f0096) (w 0x48e1a085ad02a6 0x1b220a9c2a30a7d 0x20ec3a58105110e 0x1d0c29f81231082)))) (q (q (q (w 0x12c0c481ad02a6 0x48e42585ad023a 0x2244332804f014d 0xd2439c839f119a) (w 0xc3419481ad0fb6 0x161c3a287430096 0x72411588670e96 0xa9440181dd0e76)) (q (w 0x6b414e883b0546 0x12c19485350312 0x48c42585ad023a 0x84610882da8247) (w 0x6fc44b886d05e2 0x12c18681890b42 0x14fa0dfc49f093a 0x193c28541238246))) (q (q (w 0x48c29c42f18ac6 0x1276299873c8247 0x1cf42d0c5330f59 0x193e14b853a8b5b) (w 0x56c0ab83ab115d 0x1f423edc30d0fe2 0x1ebc2c787f18a66 0x210629c81231073)) (q (w 0x212e245838d0911 0x21b60b784310d81 0x21043a581530d3e 0x16b2420c1230f5e) (w 0x1624091858102a6 0x12722d6c5391082 0x1e9c08f80c3037e 0x17041d385810f5a))))) (q (q (q (q (w 0x182c3aa85cd0c6e 0x16c0ec85c70ca2 0x161c3d484bb0486 0xd043ca83370f12) (w 0x6b419485ad0d26 0x14e442085890246 0x1b5417c815a823f 0x1d5408f80e901da)) (q (w 0x7642e386510c16 0x1e543c4805b0976 0xe9c1d58341066e 0x1ea41218329035a) (w 0x16242d686930b0e 0x47e09185391082 0x16820dfc5af0691 0x21042d7c5890b02))) (q (q (w 0x6fa2e0c1230a72 0x47c3d3804b061a 0x21042c485c10e7a 0xfda08fc1230a72) (w 0xc4c3fc81bf87ca 0x173c30f85ff06b2 0x1e2402d84bb03b2 0xc34194811f0676)) (q (w 0x1ea42d686930486 0x12c0c481ad0b0e 0x21042c485c10e7a 0x127208fc1230a72) (w 0x1c942c087ad0ffa 0x14e44208589023e 0xbac2b3411f8246 0x8ac04d449d889e)))) (q (q (q (w 0x16b602d81d88137 0x24405345c18976 0x173e27185628b9b 0x14ea2ffc6410ca5) (w 0x1204252460b8b26 0x210622c84068c3f 0x502443c3e50815 0x12c14648af87ce)) (q (w 0xea428148c78092 0x1fe618687f89193 0x1432466c4810945 0x10640a048d18c62) (w 0x235e01f813091a7 0x364099802704e5 0x1f6622787d891b3 0x188c32086530ad5))) (q (q (w 0x190606e82728ad7 0x12522ffc5ff0c45 0x18dc312456b8ad6 0x18961e4847e8c47) (w 0x73231bc45d08fd 0xa2c0c48221020e 0xca425448db8512 0x4c4012812c91bb)) (q (w 0x238601483f691bf 0x9cc13882ad0421 0x238e06e82708423 0x8d2472c0d504ed) (w 0x4dc15d42358122 0x235e02388d68577 0x239e25e84b30f15 0x2092474c4d10ab9)))))) (q (q (q (q (q (w 0x10425248258446 0x23b621f815a91d7 0x9ba477c0dd07ed 0x14a413948f18a52) (w 0x23d61f288ee91e7 0xd7247bc45b0819 0x71c14648f980b2 0x23f61ed80a691f7)) (q (w 0x23fe3ad80f30db1 0xbfa480c09102b5 0xbdc41542ad855a 0x20ae0d4827285ef) (w 0x95c3eb82290519 0xab63eb82ad1207 0x142a452c8a504e5 0x13842bf490589c6))) (q (q (w 0x17d42f9490785ba 0x17d617b87d68be7 0xffa484c32d0931 0x242e227849d102e) (w 0x9c4481887b0559 0x24c1d842ad84ae 0xfc021809e90f7 0x243e0238288921b)) (q (w 0x24462698319090d 0x4b2489c4810941 0x13dc44549158206 0x21a248bc57d0af6) (w 0x12e43c64919885a 0x40c403491b897a 0xbcc2bd480784ae 0x26a48ec88b0402)))) (q (q (q (w 0x6240e5409b8086 0x9860c582608397 0x1412264c4c90a9d 0xc341a74505898a) (w 0x14062628500869f 0xd221a5c30d0695 0x6240e44349861a 0x73e0c481ce8393)) (q (w 0xd320e6c1890399 0x1314281434d861a 0x137e26184de8a07 0x229a0d5c1870355) (w 0xa5440342b7856e 0x201e0c388248a9f 0x133a412c4c51191 0x6140db44cf897e))) (q (q (w 0xc561838314836f 0x13b2275c4c109d5 0x130427444ed8982 0x65e0c1819689d3) (w 0x22c2453c29b0a7d 0x11341cc48b181e6 0x16a62d480048733 0x7ba002c5a30009)) (q (w 0x180c1b941ef8ba6 0x174e30283728b47 0xe721b9c60706e5 0x1854209439d8c12) (w 0xe76328839c8827 0x122d1c6490b45 0x192c0f740058c96 0x174e32585d283df))))) (q (q (q (q (w 0x16a22e1c63b0b85 0x18641b945a98c32 0x17162f685c486e7 0x622dcc5ed0b71) (w 0xc3c00c437b86f6 0xc2e1858018861f 0x622f6c6ef0031 0xc3400c4305860a)) (q (w 0xc461888018861b 0x621bbc3770031 0x1c7c00c437f86fe 0x18163b280188c07) (w 0x62303c7810031 0x1de400c46098f0a 0x18663b480188c2b 0x6231dc74f0031))) (q (q (w 0x1a3400c46498ee2 0x19463b680188c97 0x62346c7370031 0x1abc00c466b8cd6) (w 0x5e00b83808033 0xe02357c6f30701 0x4c1c0400d801a 0xe0638386ae8027)) (q (w 0x17b215bc18b056d 0x1bc418245ed8302 0xc460c68310860b 0x1812301c6e30c05) (w 0x1c4c30346058dee 0x182638b86088c0f 0x186230ac70b0c29 0x1bac31d46198df6)))) (q (q (q (w 0x192638186488c77 0x1942325c6830c95 0x1b9c34646518dfe 0x198e331866a8d1b) (w 0x1afa00cc6a50031 0x2302335c2c5058e 0x5c32646af87b2 0x1b8e3de800d0026)) (q (w 0x9f2377c2e50fe5 0x1f64378c6590bd6 0xa2a379c0f305da 0xcb439f46f785ee) (w 0x138c39f47078e72 0x674139471f8e8a 0x41c07e868c8e6f 0x88c117809e8e9f))) (q (q (w 0x1d961dd835c845f 0x102a3b4c5430af5 0x96415d476d8a46 0x12fc260850a8577) (w 0x6140c181d48ee3 0xfb408780c08ef3 0x306066813504b6 0x133e1b9862b099d)) (q (w 0x1da2315c87d0c85 0x1194371478188de 0x230619d84068f0b 0xd8a464c1b30931) (w 0xcd43ee491f8672 0x6c60d8827e9243 0x1f1400680130c11 0xf940c288be9247)))))))) (q (q (q (q (q (q (q (w 0x204608a8810917f 0x1df2492c7f70acd 0x11b4206477d822a 0x8d617a8234924f) (w 0x1da2494c5830bf5 0xe424c492b85f2 0x11bc36e4037806e 0x13bc28e492d8fa2)) (q (w 0x24c602d81d6925f 0x159a499c4c10ac5 0x190c29b42e185c2 0xcc185493590fa) (w 0x24e61de835c926f 0x76a406c3e51019 0x191249dc5370c56 0x61c49b493d911a))) (q (q (w 0x20c64188536926f 0x24fe194843f0819 0x10f24a0c0eb04fd 0x2924a1c3f70716) (w 0x19e24a2c093079a 0xa424a3c65d0872 0x5c1864949835a 0x8e411f85d69297)) (q (w 0x13cc0e184a28473 0x340098618929b 0x20fa3ccc799002e 0xf94207494f81a2) (w 0x178c13e49518652 0x23061f288c092a7 0x158a4aac335080d 0xcec1b4495789c2)))) (q (q (q (w 0x24c1e680a092b3 0x25762a3855c92b7 0x80443584d70ab9 0x2586189835892bf) (w 0x9f24b1c013126d 0x17ac314496585ce 0x245e17d89168c53 0x248a4b3c5eb04f5)) (q (w 0x1b42491c7c5002e 0x14e24b4c79308de 0x11bc366496b8b0e 0x1604407496d8f06) (w 0x25c61d4857e92df 0x9ba1f0c39f07c1 0x9ca4b9c18b030e 0x149c25249758a4a))) (q (q (w 0xd1c2054977881e 0x38c072801892f3 0xcd419e894a92f7 0x25f612480a49297) (w 0x1fea4a9c9530bdd 0x3444bd497f87ca 0x128411681c892f7 0xf741b44981894a)) (q (w 0x261606883f69307 0x17ec4c3c2310a01 0xe3c4b749898ed2 0x262e20b84c892df) (w 0x9c24c6c3ed061d 0x9d24c7c0e31142 0x163429c43f587ea 0x264e1d185029323))))) (q (q (q (q (w 0x9f202bc0571271 0x9ea075c0eb05ca 0x1d8a0dac2e3036a 0x24e6184830706aa) (w 0x265605380230149 0x128a4cbc465080d 0x157c08fc4a1023e 0x15bc15a84c89333)) (q (w 0x29c011808c9337 0x138c1784023814a 0x26762c7853c85e3 0x2324cfc5890a79) (w 0x83401583910296 0xd3a015c0a1014e 0x404301414b874e 0x14ac477439181f6))) (q (q (w 0x23aa4d0c8d90052 0x10e435348eb807e 0x269603581329347 0x269e08588350815) (w 0xd2a4d4c067061d 0x102c20489ab874e 0x4c24d7c3ed135b 0x15a24d8c05f0202)) (q (w 0xf409949b389c6 0x23cc24549b5825a 0x26e604380a8936f 0x26ee26a81a50911) (w 0x128a4dec4b70e55 0x1222091c4a10246 0x1ac09449bf8902 0x120424349c181a6)))) (q (q (q (w 0x244110809e9387 0x271e0e3861e938b 0x243e12b890f1155 0x7324e4c5ff092d) (w 0x6b414749cb808e 0x273e2408122939b 0x139419583990739 0x17fc2b2432b8fbe)) (q (w 0xe7616985e08733 0x221a2f0c0df1055 0x61413d45ff8232 0x274e077840093a3) (w 0x14b24eac5e30c79 0x96c49b49d78902 0xc124ecc27704e2 0xb9c3f749db8162))) (q (q (w 0x13844e747ef888a 0x13de27b857c93bb 0x277e2be823302b5 0x226a4edc0db13b5) (w 0x27861838309096e 0x9d24f1c31b0ec5 0xcdc25049e58352 0x1ab24f4c4f913cf)) (q (w 0x9da4f5c1770872 0x15da4f6c29f033e 0x14bc3bf49ef89de 0x1b324f9c9eb13e3) (w 0xf942ec49f582d6 0x27e6035812a93ef 0x10024f9c9f30ed5 0x24f41ac49fb8612)))))) (q (q (q (q (q (w 0x27fe217877e93fb 0x280600b800d0609 0x27fa154c2a90265 0x27ce4f989ff8a5e) (w 0xc1c18484bd06b1 0x281610a81aa9407 0x14da503c3091191 0x12f4501893d927a)) (q (w 0x11c42be4a0380b6 0x3841824a0989ea 0xe6424a40b18162 0x120442e4a0b89c6) (w 0x123a507c19f141b 0x27ac3b54a118636 0xe9c20549eb885e 0x10bc3b54a138812))) (q (q (w 0x285e1518270942b 0x101430985eb0fe5 0x28662c087688fe7 0x1daa50dc38b07ed) (w 0x1cd250ec6ad02e2 0xabc50b8a1f8a66 0x250c29580bf0282 0x1dfc50e868b13b6)) (q (w 0x1ac0bf866893b7 0x4cc1518a1e8cd3 0x2c44f5877f0cd2 0x19a64f9877b060a) (w 0x19a450ec17d0d15 0x27cc3bd89eb13b6 0x1f72334c76b0832 0x5943454a218682)))) (q (q (q (w 0x5242998735142e 0x19a405e81350d9a 0x1dec20c89db0162 0x1dac4f5877f13e6) (w 0x2f625a8a068163 0x15ea334c2a50e39 0x1cd215cc2b90566 0x1dfc4edc53302a6)) (q (w 0x288e2c48538942f 0x1fce17280f30fe5 0x285a505c3091415 0x28964f9877b13d6) (w 0x289e31186551025 0x22da514c5930a71 0x1b3409a83050352 0xc0c16681630d5a))) (q (q (w 0x46a182c2e70be6 0x185c0ad845107f2 0x1ab40f786cd026a 0xb3416582c102c6) (w 0x1dcc376836d0606 0x11dc4f5877f06e2 0x46e512868b0162 0x3bc3b1833b0ecd)) (q (w 0x178c2e582810b82 0x8a408d85ef0be2 0x128c0d681c90456 0x204c2b284e109ce) (w 0x12044c083050cb2 0x1dbc150871d0486 0xb9c2998a0b0e6a 0x1a2c51487770a7e))))) (q (q (q (q (w 0x27ac3bf80b1144a 0x46e3a689f30ef6 0x11743b380ef0809 0x194c30681630d9a) (w 0x7be21f83091026 0x289434580b10236 0xc6c48c411b8e9a 0x12ec3b787630902)) (q (w 0x28a438e8777095e 0x27ac08d87750542 0x14fc4f9877b0162 0x1dfc50f89f30ef6) (w 0x14cc3bf411b93d6 0x46c51187828583 0x2c64f9877b0162 0x102208dc3e5080d))) (q (q (w 0x1032165c4070092 0x4c182c1150686 0xf94165436d827e 0x10162578a0a86e3) (w 0x1df451380bd0ec5 0x1a2c0b186cd12da 0x2f621f83e513b6 0x185e29987fd0e69)) (q (w 0x2f61b880bd0e3a 0x1e0c27182e70ad5 0x15ae2c685810eee 0xd9a376c3090a72) (w 0x1d8c19e831b00d2 0x16343bb82a7095a 0x10fc37685390a7e 0x1c723b9c74d023a)))) (q (q (q (w 0xa843bec777095e 0x246629c853f0b1a 0x1bb22b5c3090ad5 0x10fc3a687731232) (w 0x15ac152877c8ddb 0x1a2c29c853f0b1a 0x10fc05e877f0dda 0x2f6058874d06e2)) (q (w 0x12840e283ad0a05 0xfac009456b894a 0xe14205840d0742 0xe1601f804706d2) (w 0x129c2b883ad08e9 0xb2c08a8047083a 0x149c1a385390816 0x1e0c0f7868a8ddb))) (q (q (w 0x102c16585890212 0xd1c29386ed0a72 0x1034514856a83df 0xd1c252804711ee) (w 0x1dce26884888ddb 0x7bc2528047110d 0x1d3405e876f068e 0x13740d540bd8162)) (q (w 0xc84243848b03df 0xadc296841f0026 0x5f434582a502a6 0x12044e784f90ada) (w 0x2c400387750a7e 0xade29c8a230ed6 0x107e18487ef10e5 0x12840e2899306d1))))))) (q (q (q (q (q (q (w 0xcfc240861f11d6 0xd643f089d28efb 0x1c7434584bb00b6 0xc1c18482a10546) (w 0x1df43b1853f0fc3 0x1dfc3bb85330e6a 0x107c3b5858f0b26 0x1d3415b85390f06)) (q (w 0xade05e87670162 0x1df62bb89870af5 0x23de20287fd0e39 0x1ddc29982e70e6a) (w 0x163c2c987830efe 0xb9c20249198b12 0x1dac48c8538880b 0x246615b876f0e9a))) (q (q (w 0x204a4b6c30913a5 0x161c3c18987888a 0x161c3c18873102e 0x11142e749eb8612) (w 0x160430b877e93e7 0x21cc40b89f29417 0x27ac3bb8a0b0f06 0x160450b48178612)) (q (w 0x25b4439868b0f06 0x12bc50386270c22 0x205c38e89eb0eee 0xadc3b789190a72) (w 0x1d3418480bd0ece 0x278425b893c817b 0x1ddc2c189f0856f 0x1e0a40bc763056e)))) (q (q (q (w 0x9c240bc817083e 0x374477852b0ab2 0x14c439a831b143a 0x123a48cc52f0efe) (w 0xaac0cf893d8aae 0x14c439a852f0efe 0x121a155c77b0636 0x23bc29389e18aae)) (q (w 0x1dfc39a831b0556 0x205c48c852f0a62 0xaae3a680bd0ef6 0x4a40bc31b037d) (w 0xd0c207491988da 0x151c210814093d7 0x4c1a189269417 0x37450d8419027e))) (q (q (w 0xf9421c85310e6a 0x1d9c084800f0eea 0x249e23b877b0b2e 0x103420e8919027d) (w 0x10e4007833d086a 0x10e44f849198212 0x27dc204841d027e 0x249c084800f07ca)) (q (w 0x2c41558767143a 0x234a155c0bd0ef6 0x24644f842af855e 0xabc2ae48d38eea) (w 0x1dfc21c8a0b09a2 0x1d8c15b87770a5e 0x1dec058800f11a6 0x4a15bc2ab017a))))) (q (q (q (q (w 0x107423888d3886a 0x107c3c182b91233 0x1dfc00787750282 0x1dfc21c84190a5e) (w 0xadc3b389f50a5e 0x1d3405e877b0162 0x18f429b42b78556 0x249e4f8877a8573)) (q (w 0x10ec00949f5817a 0x1dd42078343144f 0x50c08a8a0b0a46 0x28ae210800f0a8e) (w 0x50c515846d144d 0x1dd42a384211416 0x11b44694421801e 0x1dd420e8439027e))) (q (q (w 0xe3c1b6413f801e 0x3c3ba855d0832 0x108409f800f055e 0x10e405882ab13ea) (w 0x24643b4413f93ea 0x1bbc13e86cd05ba 0x107c30987830bd6 0x4fc3b380ef12da)) (q (w 0xaac15b868b13ea 0x2c63a680b10eea 0x285209fc33f06cd 0x16f437740b18162) (w 0x2f405889268557 0x2f60098a008163 0x2f2157c4d112b9 0x86c26f40bd8eea)))) (q (q (q (w 0xdb61f4883e856f 0xc0a20ec4810915 0xe8c2be441f85ce 0xcdc1b044218742) (w 0x234e1f288408c27 0xb0248cc2a30a79 0x14e43bd42c18b1e 0x23dc3bb492793fe)) (q (w 0x21a43f089e291ef 0x1ddc29f87750902 0x1cd417388f70ede 0x164c2c487830582) (w 0x249c2c7874d085a 0x2f23f0c9ff0ef6 0x1bb44c083410846 0xa8424087e10ece))) (q (q (w 0xb9c47b876f0a7e 0x164c16087830e6a 0x1d3421689270b12 0xb2a05ec9ff0ef6) (w 0x223449c42c187d6 0x1bb625684950c4e 0x14323f0c4af140d 0x27743b748f78486)) (q (w 0x184432b89f30ac6 0x1dac222830907fa 0x90c38e4927817a 0x270c1c7886892bb) (w 0x120428387750636 0x14e449387830b02 0x1a2c25d866893c7 0x1d8c1dd817d1272)))))) (q (q (q (q (q (w 0x14fc30785fd13c6 0xc241fe80bd0ed6 0x1c7431187e08cd3 0xc241fe86170c1e) (w 0x1e0c2c0877f0e9a 0x19a43b78539124e 0x25b450b868a8cd3 0x12bc50386270c22)) (q (w 0x1dfc3a686170e3a 0x249c3c185390b02 0x185c4f1876e8c2f 0xc0c16e81568c2f) (w 0x12ec49c86010be6 0xa9439a871d058e 0x25743b1853f02a6 0x1a2c074853f054a))) (q (q (w 0x1dfc058896d13f6 0x19a422386cd087e 0x2f43b587630776 0x249c3c185810c2e) (w 0x287a058c74d0a72 0x1dbc38e848110b2 0xd5c25684bb009e 0x2c430785fd06aa)) (q (w 0x1dfc30b87630776 0xc2449387830b02 0x2f43b583070eea 0x5f43b540b18a72) (w 0x276c3454307817a 0xe144c04357860e 0xe16240833b0c3e 0x1dd4183868b11aa)))) (q (q (q (w 0x2872058c0b10ece 0x2f43b585fd91aa 0x2c43b784050e3a 0x1dfc29c85810f06) (w 0x1bb2058c74d06ae 0xc263b1830909c6 0x1d34202c2e70ac9 0x24e42fc87f713ba)) (q (w 0x1d8c1dd83090ede 0x1e0c05880bd0ed6 0x14e41ab877f0b02 0xd5e074827c8613) (w 0xc2425d85fd0e39 0x2f43b580b10ec6 0x1ddc2c68a168163 0x219a058c5390162))) (q (q (w 0x22405443098366 0xa9c29f408987ae 0x2c4183868a87af 0xc1e18d89c28163) (w 0xcd41e2831b06c1 0x2f40bb876a8bf3 0x1dec4f884390d5a 0xd2c20340b18162)) (q (w 0x17f61f58408817b 0x121a300c10b1091 0x2814243460f8a4e 0x189e29386178916) (w 0x269a1b6c0cb06d9 0x9ca334c03f0082 0x6aa356c19f0192 0xbe414846cd8426))))) (q (q (q (q (w 0xa4c0cf88708ddb 0x2894501868a8e3b 0xaee17982ba8e9b 0x924100888b1142) (w 0xd1c4c64763849e 0x9ba3b3c40d0812 0x6aa137c19f04b2 0x8840f3476f8066)) (q (w 0x9b6435826d03d2 0x197a3bac3c710f5 0x21823bbc17f02d6 0x12dc29b477b82fa) (w 0x4c00b864a8eff 0x5023c1c697001a 0xf3c00942b38566 0x12dc3d947e18786))) (q (q (w 0x3bc13e48598962 0x10e435d48678bc6 0x21ee1f5899690e3 0x552493c1010255) (w 0x6c40cb49398566 0x17542d485c301ea 0xebc28041978bae 0x11141ff41b18466)) (q (w 0x1c140c082ac8b87 0x25b629986e492bb 0x1be24aec29d12ba 0x218c21f84451092) (w 0x6144ae86e905ce 0x13c095495d8abe 0x213c2f3887d03a6 0xa7437086e90486)))) (q (q (q (w 0x14fc0c18185054a 0x163438480c3131b 0x2576061895d0e22 0x1c4429f82a312d9) (w 0x25764ae87150b02 0x1624384898d0e29 0x30c4ae86fd0b26 0x26362f7830292bb)) (q (w 0x17ac4cbc6590fd1 0x276e092853e934f 0x14cc37282a30265 0x1c542c089e38e22) (w 0x9fc2f486110b86 0x163c4f145e9830a 0x1ba437c85e90dfa 0x276c0748103020a))) (q (q (w 0x163c0b586fc8bd3 0x1c42308c5330e22 0x184436149db8a66 0x54c37245e98bd2) (w 0x17a6061895d0bd2 0x17b2308c7f70939 0x95c08380fd11b2 0x24260c2890891b3)) (q (w 0x24c60c181851261 0x1c3239bc0e50e6d 0x1cdc2f6495d8a5e 0xa340de80d113c7) (w 0x79a4f8c29304ae 0x1c524f9c19d004a 0x1b0c0cc82f71216 0xf408986f903ce))))))))) (q (q (q (q (q (q (q (q (w 0xa1c4f985ed0232 0x3a414987050302 0x11c4f14287815e 0x27c405782870512) (w 0x1c42143c29304ae 0x3b448549e38a5e 0xa1e143871c81db 0x1c7614982570e6d)) (q (w 0x198239bc1c31199 0x24d449848cd9306 0x24d618d83649263 0x13c19488cd0e11) (w 0x75c24c82430482 0x18f42e886210ef2 0x23360c181850c8e 0x1204297880b0e21))) (q (q (w 0x1bd425987011017 0x12e438484bd1307 0x208438682870dc2 0x27ce1ef80a693e3) (w 0x17440eb804f0b7d 0x208438685370c8e 0x1b844f88183030a 0xa5446c8295050e)) (q (w 0x23662c889e28b7f 0x1fdc37e84450ac5 0x13bc38a84e10c7a 0x15433083dd0a36) (w 0x8dc0c1818503ae 0x17443bc82430e12 0x14dc46687010c8e 0x27c434089310dea)))) (q (q (q (w 0xa1c37085bf0e1a 0xf7428f88d91042 0x1de411b82430e12 0x15433089310dea) (w 0x17440eb85bf0d02 0x60c0c285370c8e 0x1c3414386e113e2 0x1344388451f9042)) (q (w 0x90c38488cd8a5e 0x17443bc851f11b3 0x208438685370c8e 0x147e14386e113e2) (w 0x191c2e888d90ef1 0x27c4410870d0a6e 0x1c0246cc2870dc2 0x146c2708959092e))) (q (q (w 0x614121870907ba 0x27c414386e1046e 0x198428f86f911b2 0x1a0449880550dea) (w 0x1de40eb804f0b7e 0x191c31e85d10c42 0x1c340c181850a6e 0x27c414386e11042)) (q (w 0x147e1218778850f 0x13444df45bf8972 0x1c04498c19f11b3 0x188c24b49598962) (w 0x14ac13946238bce 0x23c403e826c93c7 0x256424486f511e6 0x67c382818109a2))))) (q (q (q (q (w 0x12dc4ac87088303 0x213c2f182b884db 0x256650787008573 0x1b824f8c4ab0dea) (w 0x12f4370495992b2 0x694456426d84da 0xa1c17386e893eb 0x1b0c16e878093f7)) (q (w 0x25060c2894113a2 0x1bf421c81710d45 0x260a4ffc681085e 0x1c244c1c53704da) (w 0x178c43e863d0b7e 0x12e43844a018bce 0x22ca4c1c5371306 0x16e402e4a0389de))) (q (q (w 0x1de427582410c5e 0x125c24c833103ae 0x1c04198c4b31212 0x18842df87091406) (w 0x260c323863d0ba2 0x1c5436187810df2 0x274442782dd05ca 0x47414f86e11402)) (q (w 0xc000818513fe 0x14e438681ed0306 0xcc2275c2870dd2 0x60c0018001030a) (w 0x188432385d103da 0x5fc33040018c7a 0x233428c400387ba 0x242427086f50006)))) (q (q (q (w 0x18f43108185092e 0x1a0400086e10302 0x1b0c3c086f901de 0x13ac21786fd05ca) (w 0x9fc16e87150a0e 0x14e438686470bd6 0x60c282870dd2 0x233437087ff0de9)) (q (w 0xe29b898304da 0x629c870d0002 0x400189d513a1 0xa1c37485390e1a) (w 0x9b440586f48003 0x27442f1863d0a6e 0x43808a0305ba 0x1ba429c870d0e2a))) (q (q (w 0x6144274001850e 0x178c31e80028303 0xa1c37480010302 0x1bd2000c5390e1a) (w 0x12e40c0c4ab12b2 0x4384853704da 0x1c220f6c5390e1a 0x191c2e880010b7e)) (q (w 0x7b629c870d03da 0xcc616b81770d45 0x27b2275c42f0dfa 0x7b437084eb01ba) (w 0x3bc4a086f889d7 0x614427827f0e2a 0x14dc13689f08b73 0x1b842dc85e30c7a)))))) (q (q (q (q (q (w 0x1ba4275868103da 0x1c340008709050e 0x147c37040018a72 0x1c342c682a10e12) (w 0x178c43e863d0a6e 0x27220f6c0010bce 0x614136c7e909c6 0x19644ee856489d7)) (q (w 0xa1c37489d10bd6 0x13ac380842f0dfa 0x1ba438a859b05ce 0x141c000842f050e) (w 0x1be4237815a8a3f 0x1a042f680ef011e 0x9dc06e80e501a2 0x1b8433086c3033e))) (q (q (w 0x5fc16e82e501d2 0x17444e8827f0b7e 0x1c3429b86470bd6 0x1ba40c2851f0b02) (w 0x421786fd050e 0xcc621786fd0662 0x3bc37c846f117d 0x16fc370829f0d02)) (q (w 0x14dc36186470ba2 0x1c542c0870d05ca 0x7b44e8827f13f6 0xa1c37481850662) (w 0xae438a41ed8002 0x1c242c685830e1a 0xa1c374818503da 0xc2cd41ed8002)))) (q (q (q (w 0xe000842f0e1a 0xae60be81530d01 0x213c2f1863d0006 0x1ba421786fd030a) (w 0x602001c715050e 0x1c2438684b9096e 0x7b400185830b02 0x21f42e040018002)) (q (w 0x213c1c285e70dea 0x162438487150486 0x1c140c285391452 0xa8437082870dd2) (w 0x13aa001c2a30d02 0x1c5438482e7095e 0xa1c37485890b26 0x14e40c0c2a10dc2))) (q (q (w 0x1592001c0030e02 0x61442782e70bca 0x1bf20f6c2870dd2 0x1a04001833182fa) (w 0x173a001c53f0546 0x24447e44eb887e 0x12c33081c903ba 0x128402780550dea)) (q (w 0x13840e985c10946 0x1f640f682430d86 0x1c0438a87090902 0x60c0c085890b26) (w 0x179c43e82a10dc2 0x3bc13f85eb0cb2 0xc37c82a30d02 0x61414386e90a7e))))) (q (q (q (q (w 0xae437e40038a72 0x18ac0eb40038006 0x6061f4894e80ab 0x25720e9c3bb08f5) (w 0x600087110006 0xea41a4400392da 0x1c320f6c4a303af 0xe2424342878a62)) (q (w 0x147e27789988573 0x1c442dcc58f0a71 0x10e435145bf8006 0xca443945c1858a) (w 0xcc62df83308bcf 0x3bc2f6c7ef0b85 0x6160c288828c57 0x1a040c288cf0dd1))) (q (q (w 0x160438a84450662 0x1bf400187110a72 0x437282870b7e 0x1b942c689da830b) (w 0xd9a2dfc5390002 0x155c4e146618652 0x170438846a38636 0x1b940c1800304ca)) (q (w 0xe1438040038002 0x1de425d84af0dea 0x90c00185df10fa 0xa9414e85e90dc2) (w 0xcc434085390a7e 0x1c240c286f90e0a 0xf7c23f40038b7e 0x1b9400182868307)))) (q (q (q (w 0x289434540018002 0x6161c982b68007 0x1ab2143c297121d 0x3c4d742b7853e) (w 0xe1625f84ce8663 0xada195c44d0655 0xed419542b784b6 0xe4e00b89628657)) (q (w 0x1252226c5850bf5 0x3fc3044495865a 0x3c413f44bf8212 0x16fe06c89a4899f) (w 0x170607f80c90259 0x112622484470f41 0x112436984450dbd 0x17a629787ac8893))) (q (q (w 0x1a82340c52f0f3d 0x19720bac65f02ea 0x57e0ba815f02d2 0x142428682050709) (w 0xb9c4a9830282d3 0xf4020840c82eb 0xbb40798280840b 0xf541e5800c85db)) (q (w 0x1ab62c2892a8d17 0x167a10fc001043d 0x4002459f8002 0x169600085a4800b) (w 0x175a2d4c0010b51 0x42ea45d78002 0x1b0e000881c8bab 0x65a11cc0010471))))))) (q (q (q (q (q (q (w 0xebc05140018002 0x65e26b82130a36 0x82610a82090a35 0x1432109c59f0b6d) (w 0x4c32844d78776 0x16de3d38017001a 0x14da370c4270f05 0x1ba631986e58c7e)) (q (w 0x1bd61f681110811 0x5860b0816d0d41 0x240a0b6c1891129 0x2fc45746f9852a) (w 0x1d9c1a5840c817f 0x1600280f68dfb 0x129207bc2931125 0x9720e0c1c1068e))) (q (q (w 0xa6c147828b0372 0x36414a882a84bb 0x7542e5865281b3 0x138c25781b30aca) (w 0x1c160d688dc8e03 0x1f02384c0410691 0x12c250470d8a5e 0x131c26287118946)) (q (w 0x4c405781328e2b 0x1e060d9827a8ef3 0x1f661b883e50179 0x7623ffc9510935) (w 0x272c145480b8366 0x10e435c428b8512 0x12243b784868d73 0x131c26181f70edf)))) (q (q (q (w 0x204193803483ef 0x2256193848c903b 0x1fbe22287ef0805 0xc3234bc17d0d2d) (w 0x34e09580d3018e 0x1022457c9670c8d 0x1e41b44835906a 0x23360d9884e917f)) (q (w 0x170a46ec6470bd6 0x84c02e45c381d2 0xccc07a840080bb 0xcce14e853c8427) (w 0x14da200c05b03b5 0x130c24448fd91ba 0x1c540e444c3898e 0x90c4c647158946))) (q (q (w 0x131438a49098bc6 0x1d0a0fec4c703fa 0xa8c0fb44c58a66 0x15a20fbc53f054a) (w 0x111407782e70de2 0x7de0fb8696898f 0x14e42c786978f4e 0x1fbc24988628e2b)) (q (w 0x3bc17384c7088a 0x14e42c486968927 0x1ec41218700898f 0x1d640fe872905ce) (w 0x1f1429f82970542 0x1e9c2c987bb098e 0x130c0c7853903ee 0x7de38a87c1098a))))) (q (q (q (q (w 0xeec0fec44508f5 0xfdc06b843c8987 0x131e46b81cc898b 0x3bc34bc6f11025) (w 0xcb442985ce8e03 0x1ca64d387808e2b 0x1d0e3f488150605 0x1e9a3acc0450695)) (q (w 0x7dc3de870d085e 0x1ec612183028f4f 0x21223ddc2930fad 0x18f23e0c11708ba) (w 0x1241a447c5924a 0x1f163e28536902b 0x126e14781ad0935 0x1ae2429c7f70b9d))) (q (q (w 0x1ef438687a702ee 0x16ec06241f783ee 0x1140aa40c58b3e 0x16ee4a481d48b3f) (w 0xe5e1cd83970a19 0x1a821cdc4630d59 0x1ab635586c10dda 0xd8235cc54f0da9)) (q (w 0x19c30346ed87b2 0x35414a88268e1b 0x1ae635c87548f4f 0x12923dec2950519) (w 0x840ed4827838e 0xa543af401d803a 0x95c3de40218d3a 0x644161826490c7)))) (q (q (q (w 0x136047804c8587 0x123a46bc4ef1225 0x10c0e6490f89a2 0x1b3601686cc8087) (w 0x24960c581890511 0x1204495c4ef0945 0xcbc02883589283 0xcbe35c869280a3)) (q (w 0x6aa13ec0f104f9 0x7dc10046b989b6 0x21be0fb886e8403 0x21a2450c1f71141) (w 0x7dc3ed486983ee 0x201e0fb88068fb7 0x21aa17bc1f705ed 0x7dc48e486b83ee))) (q (q (w 0xab60fb82ac923b 0x1bda2fac1f70be9 0x7dc00646f783ee 0x4e0fb8012801b) (w 0x257a00bc1f7002d 0x7dc4c7494983ee 0x252e0fb894a929f 0x1f823b1c1f70ec5)) (q (w 0x7dc34547e183ee 0xe4e0fb83928d17 0x5b212ec1f704b9 0x2b4002416d83ee) (w 0x8ec28741f78006 0x181a11dc50909da 0xcbc3d7450981f6 0x34346432f8e7a)))))) (q (q (q (q (q (w 0x254e089828e92a3 0x1aac350854f0d81 0x95c14a827092b3 0x90c287495d8eaa) (w 0xb8e17185d692bf 0x258e00680170c75 0x26da4b3c0170c0d 0x4c4a8496d833e)) (q (w 0x3a40964951802e 0x3400b86029307 0x13de17d84f6931b 0x56a4c7c2fb0401) (w 0x25e08080971272 0x24e6006801312cd 0x9ca4b3c1790cb9 0x56a4d2c18b030e))) (q (q (w 0xbec4ef49a78362 0x26de17d857c935f 0x1ef24e4c19f0839 0xbbc10047bd837a) (w 0x4c00c49cb85ea 0x192a4e8c00d002e 0x275633e80cd01be 0x16da3dec2570f79)) (q (w 0x26324edc46908e2 0x4c4b1498d8026 0x254e0de895292c7 0x19424eec2dd02b5) (w 0x272a4efc10d0226 0x3de43580f70332 0x169e4e585a70401 0x142a24dc2dd0935)))) (q (q (q (w 0x81c28744e789ce 0x44c086864c840f 0x7b60f684a493db 0xd24f8c8250945) (w 0x27fe24789fb830a 0x19320cdc19b1159 0x56a500c0fb0202 0x1b8a501c22b0452)) (q (w 0xaea502c3cb07aa 0x274a15dc2011116 0x118437145b18b62 0x281e23486e293a7) (w 0x802472c2d711c9 0x21ac13788f1115a 0x9be0f381e90442 0x137a456c0fb0c75))) (q (q (w 0x9da478c489071a 0x128a505c0d51142 0x20bc1374a0f89c2 0x664100426f833e) (w 0x20be138827704b2 0x5a50ac0fb0d19 0x167a50bc4250866 0x13fc2bf459f8092)) (q (w 0x245e48b891c943b 0x1dcc03880650621 0x24760cf82b704de 0x287e2698319091d) (w 0x117e22a845f0dc5 0x1f2a503c471140d 0x1852512c7a9133e 0x8f42734a2781f6))))) (q (q (q (q (w 0x139e0808508847b 0xd9c1b5839f069d 0x28ae27084a68a13 0x6c60ad81b10afd) (w 0x1822456c1011159 0x125a516c10101f6 0x8840e743998732 0x1c520e7c1e903ce)) (q (w 0xf2437141e7888a 0x125e17a829083d3 0x12a2515c3291455 0xb7c1714a2f8692) (w 0x13ec17d88b285c7 0xeb41d788769463 0x11cc30f4a3389fa 0x140c11682310466))) (q (q (w 0x15e41d68768946b 0x28cc51a45798a86 0x75e0eb89808ed3 0x122a51ac0950401) (w 0x122a35cc4870d72 0x129251bc31f0352 0x246c3904a39808e 0x1cc425c87ca8e43)) (q (w 0x28f627d84a29477 0x1c9e39384b90f65 0x1812311c62304fd 0x28fe00b800d0026) (w 0x5b6100816d1479 0x173243ac31910e9 0x13c44f345cd8492 0x7544e589cc93cf)))) (q (q (q (w 0x28f60b786b4939b 0x28aa520c0070355 0xbcc4c74a2b835a 0xc261968308931f) (w 0x94a459c5011165 0x89605480a1044a 0x26ca521c29d1229 0x22ca2f2c7810bca)) (q (w 0x70c24b48b38af2 0xcac27288d0892f 0x13ec39b432b876a 0x40c4d388b8876b) (w 0x8cc51744e585f2 0x36204ac099012a 0x40c45640d984ae 0x23462558904915b))) (q (q (w 0x172405c4b31015 0xc002405d8006 0xaee45082ba800b 0x20ba48ec29f1239) (w 0x3c04b482f92e6 0x269e27c8a32812f 0xab204ac22b0129 0x93c0cb49b3934a)) (q (w 0x87e499821e832f 0x65a04bc37d012d 0xbcc4a44197879a 0x12ec25a87b285e7) (w 0x6b43b484a29293 0x157c4b2884f01d2 0x149414847698902 0x115e22b89d2945f)))))))) (q (q (q (q (q (q (q (w 0x169a40ac3a91029 0x12622d3c9cb1202 0x752314c27b0c52 0x4e40ab4901895e) (w 0x5dc0be867c8273 0x28ce0d9889093a7 0x1c3c15d8a07136d 0x11c417d8a1c940f)) (q (w 0x120427c8998943b 0x88e111857c948b 0x1e8a417c86b105d 0x1caa523c7250966) (w 0x1ea2395c4ab0966 0x1c82524c7250972 0x15a2390c91b137a 0x111443988af1456))) (q (q (w 0xb9c31e87f70fbe 0x246e19f830c915f 0x138414882dd0ad1 0x3a425284a70a52) (w 0x1fdc43983ff0652 0x12253c4450fbe 0x22bc43983ff0072 0x1631e87df088a)) (q (w 0x6240c6892b0e2d 0x21ce0808a148a53 0x12ae3c684ab0f15 0x1ac2462c3e91189) (w 0x278429c492b8872 0xca44b049bd8636 0x278621c86b492c3 0x5f42dc8a1582de)))) (q (q (q (w 0x292e21787aa9457 0x2632515ca2b02fa 0x1cf24c6c427086a 0x10e433e4a4d82fa) (w 0x1a4c528c177149f 0x28ae515869b0b72 0x1a924abc9570469 0x14c43544a538872)) (q (w 0x62c0c4828c94ab 0x2966298874a94af 0x28ac21c817114a9 0x2954298868694ab) (w 0x160c3d74a559456 0x14c451545918b22 0x296e217873c9457 0x56a52aca551456))) (q (q (w 0x297e2308a5d8126 0x1d52530c5310e79 0x10d44e84a6382fa 0x5f435a4a65884e) (w 0x10d44a84a678872 0x12040d088b694d3 0xafc16485d694d7 0x104e22584128baf)) (q (w 0x187a533c16f14cd 0x6b4329860d0bce 0x261c32c85eb109e 0x10bc29887aa8bcf) (w 0x4c00b830a8c1b 0x194e19383210702 0x2536c4390d51 0x5c453640018322))))) (q (q (q (q (w 0x9e4058800094df 0x2c621c86c08003 0x282534c42714d1 0x312017c02f0052) (w 0x7dc1ff40c58006 0x29c61f389d683ef 0x282306c60d14b5 0x14c43264a5b811e)) (q (w 0x29d616289e094e7 0x17bc36a85e30ed1 0xb9c0ba830301e6 0xfe453a88cf0eaa) (w 0x1ea446a87250486 0x16e439e87af1322 0x20fa0baca550c1a 0x1836268831b0c1e))) (q (q (w 0x1232307c0cb0c29 0xf9c29643f587ea 0x3cc077867e8ed3 0x22060d9888081e7) (w 0x11544f74a77865a 0x13de23884f694f3 0x16da53dc3cd0ce1 0x16c253ec427086a)) (q (w 0xcb42d84a7f8366 0xd142544a818366 0x12aa0e2c4fd038a 0xe0418744ab90b2) (w 0x1e34257878a90b3 0x12d45404a839292 0x2a1e1248022950b 0x5c434a4a8983e2)))) (q (q (q (w 0x24c0114a8b8d6e 0x282427b82f2951b 0x740fb42f38a86 0x29410b8022803b) (w 0x5c188848683ef 0x13443298013001a 0xf3412481f689ef 0x1a844a3886b0132)) (q (w 0x5fc3548a5314ca 0x10e42a8816b02ee 0x2a2410041f7886a 0xfd41e68093034a) (w 0x294c53286a1128e 0x5ac0bb817f0d52 0x23a415785210a4a 0x10e421a853103ee))) (q (q (w 0x1b520fbc4d10aa2 0x1bfc1798a0982ba 0x10e453e86b514c2 0x92410042f383ee) (w 0x14641e2878894a7 0xf345444a8f897a 0x1b5404c81730ce2 0x1ad4530886b02ba)) (q (w 0x1bfc21c843514fa 0x13c45474a9183ee 0x2a1a547c725148e 0x2640b98671079a) (w 0x18f43fb849d0daa 0xfd40d285370402 0x1ad454785310e7a 0x149421c843514fa)))))) (q (q (q (q (q (w 0x2a4447482af0a42 0x7dc37f82f30f5e 0x5dc4d141f789a2 0xac2e1812a855f) (w 0x19f404983b300f2 0x130c23d86a10d62 0xbce21c894714ca 0x1b9a2e1c07906c5)) (q (w 0x13fc4db48e992e6 0x5dc438497390d6 0x188e0d98622936f 0x29b2543c1f7136d) (w 0x81a536c1770a62 0x169402e85d50776 0x84c0ea84cf003e 0xb7c35b81b31016))) (q (q (w 0x8044ac821d1462 0x1b0433e86a50d42 0x29b421c82d505a2 0xc0bf817702d6) (w 0x1f7c2e885eb02fa 0x191c2f983030c7a 0x190c31a8771057a 0x7e25c82430a6e)) (q (w 0x40c24b88530d6d 0x1a84355886b04ae 0x18f453684390d4a 0x17cc00f841f088a) (w 0x90c25c85370c8e 0xaf40b581771346 0x5f40bb8a4f150e 0x94c1138222803f)))) (q (q (q (w 0x8760bb86a6840f 0x81c4af83b30045 0x203c23884cb09b6 0x251c36086a10126) (w 0x154421c843514ca 0xabc0b5817702fe 0x7dc29b86430c6a 0x263200fca87003e)) (q (w 0x1c84393848113d2 0x7c25c8a3b0e56 0xbca00fca8703ee 0x5ac0bf817d02ee) (w 0x18f432287df0c3a 0x111415784b90a6e 0x7e2a88a87003e 0x1b54238897314c1))) (q (q (w 0x10e453e86b502ba 0x8e00f86ff0f5e 0x1be2103c01f14c1 0x5bc36a86930206) (w 0x107c181875505d6 0x1bfc103886b1062 0x90c01182bd1492 0x7c39281f70f52)) (q (w 0x2822011c01f13c2 0x142c27085fb08e2 0x14dc12186430c6a 0x7dc3d48a490e4a) (w 0x1ad453e880f0996 0x7c01187af0872 0x88e2718622840f 0x3bc13f87050805))))) (q (q (q (q (w 0x158443342d58902 0x132c28584e105aa 0x18f43ef86470bd6 0x1e8c29b86430c6a) (w 0xab2111c0ef0446 0xab606e82950206 0x1e2418d83370b85 0x19c420986c30772)) (q (w 0xb2415f8173028e 0x191c31f85f30606 0xecc1ca87a50ed6 0x257c46887a30a6e) (w 0x1a4c3748243047a 0x132c12182e70446 0x88e06e895c828f 0x88c11ec16f0d25))) (q (q (w 0x3ec0ad4147828e 0xdec338822f0132 0x5cc02786d5087e 0x76c24e8813038a) (w 0x23742e887f70f46 0x14dc37f86470c7a 0x17442dd4099847a 0x1b5432389cb13be)) (q (w 0x88c34980ed0a6e 0x80404680990eaa 0xfd40c781a50352 0x157429085250a8e) (w 0x1cf421a8a7d028e 0x292437f81450a62 0x1ea412182070046 0x278400f872503ee)))) (q (q (q (w 0x17c094401f803e 0x26649987c28047 0xc520a3c0911511 0xeec1ad835500a6) (w 0x13b40f58384838b 0x18b40e2832d0476 0x13042d185d30bee 0x22343a683bb02d2)) (q (w 0x14dc32186350c8a 0x1c84351872682d3 0x132c0c7848e838b 0x23e428781db0626) (w 0x7120f5c24500b2 0x63c4df41c58e56 0x11142c180b083ef 0x129c0e38018840f))) (q (q (w 0x1435583270156 0x1adc24088af090e 0x16196863d0d82 0xd4c35b81f703b5) (w 0xb8411c83fd065a 0x1f7c32385d10d82 0x14dc31e87f70132 0xc040c981da8157)) (q (w 0x142b3821f00a6 0x1fdc32385d10d82 0xdbc0bb816b02fa 0x18f43ef87d307fa) (w 0x1e9c38340058a6e 0x7540c789bf0eae 0xb0c31785c5036e 0xba4180801d09d2))))))) (q (q (q (q (q (q (w 0x159c2b18813043e 0x191c2da85d1000a 0x13440b5817d0fee 0xffc01c87d306de) (w 0x14dc31e87df07fa 0x141b980aa800b 0x11ec3608395076e 0x191430e843914ca)) (q (w 0xabc0be800302ee 0x7c2c1809909a2 0x14dc31e87f708ee 0x760358604800b) (w 0x160bb80051255 0x10d403381970025 0x35c18881ab0cba 0x109c24380dd01b6))) (q (q (w 0xc6c1b6890f0c1a 0x5fc0bb84d1000a 0x94a002c17710e2 0x29c050820d143a) (w 0x1ac404983c700f2 0x10e453289470d42 0x141c2cd854303a6 0x7c29a8551000a)) (q (w 0x14dc322861d08ee 0x160bf817702d6 0x293a01cc17d14a1 0x160bb817d000a) (w 0x12a42bf81ad1169 0xfec19686b70902 0x22e41aa86ab0652 0x257c0b484e10706)))) (q (q (q (w 0x1a9c35086bb11ee 0x191444686470bd6 0x10fc29b86430c6a 0x10e42208443088a) (w 0x81c2cd85430aa2 0x5ac0bb800508f2 0x26623b801f0a6a 0x202c0d984cf00b9)) (q (w 0x1aac00d86b70426 0x22e404b837b066e 0xdb42708a650eea 0x1ac432e824311ee) (w 0x1a9c35286a10d76 0x1f7c32385d10bd6 0x14dc32186350c7a 0x166c04c84390a86))) (q (q (w 0x11dc00f8535040e 0x5fc0bb816b02fa 0x293c0028479087e 0x1ac2002c17d02ee) (w 0x12f40bb86b7060e 0x1344002821d0966 0x11dc00f81c50872 0x5f43424005800a)) (q (w 0x17606d860e8037 0x1aa403b829f04dd 0x1f41b540998cba 0x10e404c40ab8636) (w 0x14298817702fe 0x109c00940058072 0xc6c48d83668133 0x5a6535807d06da))))) (q (q (q (q (w 0x5a20c9c4b70f25 0x14b20b4ca0d030e 0x5b416882590fd6 0x10d4009416d8a86) (w 0x109c1b3839f069e 0x2ae18d807d0156 0x1e4a0c9c1930f95 0x21720cbc7b90962)) (q (w 0x29520dbc187031a 0x5a65068169033e 0x291c3aa88fd0b21 0x143d1801f0e4a) (w 0x74e196889e838b 0x29820e2c42f0389 0x1bfc15641f7800a 0x81e002801f0b06))) (q (q (w 0x81c109ca670d25 0x14dc31e86110daa 0x7dc002801f0b22 0x8762d485d6840f) (w 0x7140028a47040d 0xcb446441c5885e 0x1e9c0ae86b4840f 0x1a4c1038755065e)) (q (w 0x14dc31e8621000a 0x63c49e420784c6 0x16c0e981db0626 0x174444681f7040e) (w 0x14dc2af86470c8a 0x1ea43c482430b36 0x143d1801f0e4a 0x74e29a81c50e42)))) (q (q (q (w 0x74a103c4e30929 0x10bc39241d3885e 0xac154421f800a 0x24c03c83c709ca) (w 0x5cc36a867108e2 0x2272015c53502ba 0x178c1b183a10746 0x19442e380670672)) (q (w 0xfd40c781a903aa 0x23bc0d9852b0a4e 0x90c2cd802b0446 0x155c2ac85530d6a) (w 0xc6c1b6843914fa 0x1cac0e985350d26 0x7143d4801f043e 0xae0028a15000a))) (q (q (w 0x7161b5804106c1 0xaa0e9c81b0d3d 0x10bc3d1402b885e 0xae002802b043f) (w 0x20ba117c0e50c95 0x277c328882901a2 0x1bfc149871d12a6 0xf141e8800c8473)) (q (w 0x8e417a80f68477 0xc9c32840f78dfe 0x1e2405586928473 0x29f211ec4b1085e) (w 0x81c3d74245943a 0x18840ae86d5048a 0x1ad429285370c7a 0x1ea421c8273105e)))))) (q (q (q (q (q (w 0x67c06e829f0f12 0x1a4c39e80ab123a 0xac11e85310dfe 0xae21783f9000a) (w 0x1d52055c0051429 0xdaa07bc6d501ee 0x10bc055420783c2 0xae002821f0056)) (q (w 0x872055c2e710cd 0xc3a0d7c1af00a6 0x14b44618903020e 0x95c14a855510d6) (w 0x12043aa822301b2 0x6bc0ed421d8dfe 0x6be25e841f03aa 0x8dc1208a7b0a35))) (q (q (w 0x9f41898051035e 0x26fc1738487031e 0x1dac240859109e2 0x17442f585f30f4a) (w 0x14dc322888d0c8e 0x96c11c4051897a 0x6941fa848d012e 0x276c50e885b0402)) (q (w 0x166c27c86ef0daa 0x15642a986b500a2 0x10e421a8a7d0aae 0xac2408535043a) (w 0x17ac0fb801f0dfe 0x1c9425e85370c8e 0x1410980050f12 0x9bc032865080a3)))) (q (q (q (w 0x3da0d7c29f056e 0x5b43d780ed0156 0x6bc34985370c7a 0x24c44e487a9096e) (w 0x144535819b03ee 0x120400286ff0f12 0x6a444a40058056 0x16217800480a3)) (q (w 0x121c2178557003d 0xac0b484810636 0xb9c2f24005800a 0xae0f38698803f) (w 0x4ca055c0ef0fdd 0x1ac51340ed809e 0x26c402e8133025a 0x127c1d4850080bb))) (q (q (w 0x148c517840f045a 0x14ea07bc57b0afa 0x5a63f3828f0ae6 0x20d416e843f0ad1) (w 0xe7c08d416d851e 0x6be27889128337 0xdd41e885050411 0x5ac36e41f783e2)) (q (w 0x1b72109c5330413 0x87e35f821d82ba 0xa040e480e91405 0x128425181ad0096) (w 0x159421f84e10902 0x17bc2f187f71026 0x90c3a183030e7e 0x164c3a5874505ce))))) (q (q (q (q (w 0x1b240bb873d0b12 0x1c6441d82cd02ba 0xa9408e86a90e92 0x23b2111c2a3053a) (w 0x20942b482310466 0x6b430f84a309c2 0x1f444b2884f01d2 0x1b743db84810b12)) (q (w 0x1fdc28385330f5a 0xc0c2f785e30f02 0x8e6111866b0486 0x14cc11ec15d0d7d) (w 0x1f2211cc2230472 0x8e429987ad0b26 0x14cc39742398446 0x88c1528239048b))) (q (q (w 0x88c51185a08473 0x88c11c82e70fe2 0x8e6111829d1176 0x87a137c4bb09ad) (w 0x72210fc2230a66 0x9f625184a10096 0x14b2154c5851311 0x197a157c18b031a)) (q (w 0x255215fc17902c6 0x4c1a542c988b2 0xd0425042d1873e 0x44418542d589f2) (w 0x1e439c42e18232 0x3ec33142e98cca 0xbce03c80730cbe 0x1b4433680fb0039)))) (q (q (w 0x4cc09689b505e6 0x235c0258940803b 0xc1e2958a1a85e7 0xc56186830f080d) (w 0x181c32489310c05 0x1a3425884bd0c2a 0x14c429b877f0a5e 0xe042368156865f)) (q (w 0x27dc21382fd0282 0x7fc0fc81f305b6 0x506082838b0616 0xb5c1a9c52f0c0d) (w 0x18640b586c50282 0x283 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,548888),(2,16979533911),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,92369178075176),(14,6789090951236795219984),(15,4685981958111276490793),(16,9297992278594801811480),(17,6789090952341408063623),(21,594257162724064806676216750104),(23,936857034120347781),(27,1612345848115683335),(28,16979787873),(33,1035923583082487951),(38,59847953106111429574983815),(40,129757540163717),(42,13909313428480787251208),(43,99135754568056224505602065),(46,8855265905133464199280),(68,8892253978219175354504),(74,69823804974946434722029711),(75,8191286701271551254663),(76,139102047010951),(77,113260906135695),(85,4685909891719534927897),(88,139654956302364),(94,69521425950599287018160262),(95,116010960257179),(96,968373436358566035),(98,1033125766064871882756),(105,60150036978056947540492422),(108,100617461899397),(117,170427993546777),(118,101165338624009),(121,711652309847171095),(123,633902377990552206066352316566),(141,14899929286),(143,1121527164602957950),(145,1121527164602957921),(156,8191340761509711290518),(159,1040442027995627655),(160,268173911836946656252261520999960768421974),(163,72845455396146612872118417),(165,1035950524204638342),(169,16711590041),(175,86871888756833),(176,86871887781905),(180,631424684191039475867255619734),(182,945851176566060885467527635054),(186,9372085527155850346583),(192,13490364563),(193,1153054010859307153),(194,138554573168781),(201,9372026963314640625769),(203,9371981927318366920809),(205,122060220801231),(213,810742502202318980),(215,132506654990534),(216,631424986754742959875395149974),(218,170431214968879),(219,1646755),(223,14430011540),(224,1040455773166313607),(226,114362699776135),(228,819750800968704134),(229,1035927981531660455),(230,1035923583082487942),(231,69520023849408354581545094),(233,1143996227424518168),(235,591805162583386717836973244550),(238,833265998501306502),(243,4685981958111478079561),(244,74962293160180313788874872),(245,7464738912274266009534486196592657),(246,8523413693230765883526),(247,8744680027829260558468),(251,76775681912113108325081253),(254,1585336894333050960),(256,102266259734690),(258,122060220211335),(259,7674750865952830988453),(260,138549069316193),(264,76169374120719644240347284),(265,138549069094965),(270,138549069316125),(271,77682782190751096734187673),(273,77682782190751096599945268),(274,72543223797123918272233608),(279,6678405983749633261592),(282,71937838568131166416920721),(284,77682782190751096599945312),(285,1085487370991116421),(286,138548935098399),(290,138549739823144),(302,75262642858011976906588310),(304,837769598330101906),(310,4685981958661636341798),(311,111225344864155832655675433),(318,8781690634856698331304),(323,1121500773102297223),(325,69520245219352135872135336),(340,77078356133924276428062926),(341,176477455179807),(342,9371770247692936274073),(343,16778936483),(345,981889732597473426),(347,99517144965267),(348,124258841370820),(349,77075699505508196780597405),(351,10604380185),(352,122060489285767),(353,1387137825308483604),(356,1013428127752904905),(357,122060220809351),(360,8486484173537817460935),(362,1148544913740849359),(368,7932987261437885997188),(369,1819512527802261548),(372,6641516992599805034512),(374,11437553330685045162015),(376,38387564223371075929227312),(377,140203907670151),(379,1148522920622260386),(386,999917328669073543),(387,13758783636),(388,38387195238940657974698025),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(394,8191322731717166416004),(405,38387564205347329960124464),(407,13872609142651317329993),(408,1035946125218201747),(409,140754199961753),(420,963883583378350214),(421,1035941177416278150),(422,1035945575462789254),(423,1035945575865442438),(425,1134987379439861881),(427,170434436251703),(438,13490135187),(440,14899929223),(443,923326993851793540),(445,932334193106534532),(447,986377388634980484),(450,37480722203628425615786028),(456,6198822165229935296552),(457,981897982156251301),(459,13577312602189103489072),(460,4685968447862754230310),(461,1148557008301383839),(462,828762948898234525),(474,140203236188335),(480,900799097895395409),(491,1121496374854353048),(496,8855446076609772716231),(512,89464347903039054343864345),(514,210015244632119),(526,15503753380),(528,1153061706366836926),(548,1144031963700273247),(550,1148557009174143198),(555,9150598493085333971064),(559,9408956494009484279928),(569,628941247698974383220349649038),(585,4685936918815998140441),(589,7261558255355645797758816974585919),(597,1080990367828877417),(607,9371914347487110922366),(609,12987079847173117632585),(610,76170591758966841065111705),(611,8486331031906617188505),(612,1144052860663316666),(615,1396163716931960851),(619,111225344864159682557190192),(623,1135039063399170220),(627,9297875169613139968124),(629,1720497661725778023),(635,1139543211507302604),(641,1144046262788145326),(642,1144045712428351662),(644,8486466154740724072582),(655,1148554810352263394),(660,132506654630014),(679,1148518522441425049),(693,76775645023140106882039943),(700,1153061709319626942),(719,999908529354784903),(720,138553498271797),(723,549700692145365843257385468049),(724,1823994134176776196),(725,3318039),(726,89464347903039054343880729),(727,1157565308677652533),(728,31435871731111196889497625),(729,3449161),(731,1008926177124515936),(732,16980582625),(734,2629943),(735,828761847507329157),(736,968375087102369939),(741,3449129),(742,8892267488468435869832),(743,1720444884228038750),(744,3547433),(748,1148536116573626521),(750,3416373),(752,828761849185149061),(753,3383607),(755,1040401339421220919),(756,138553498476640),(757,3547447),(758,572010484828921878),(762,77075810226509984157679766),(764,132505581248713),(765,1153061709319880926),(766,122060489285782),(767,118210789040263),(768,122060220588185),(769,756685010740740136),(770,900800198816596040),(771,1134987379439861884),(772,1143994578694602878),(773,136905372737720),(774,139104395796628),(777,1040445877025054916),(778,1080944183911415920),(779,1017921280006226052),(780,963850593599782998),(781,3137889),(782,3514721),(783,15503769766),(784,3383655),(785,4058752127205888040982),(786,1153054010859307215),(787,950367285595668612),(788,3837386676580274069542),(789,572010484828921881),(794,3481969),(795,1153045214095081631),(797,819735405523927094),(800,828761849185206425),(804,1035908187637710950),(805,684627416702812184),(806,1116972980930379896),(807,140754199961781),(808,1008886589873487968),(809,14631420101),(816,110514073043015),(817,657604719426961424),(819,170427993604127),(820,7932928714642126086279),(832,138552827387990),(837,1013429776952729733),(838,810728206269186100),(843,572008833883758614),(854,440756830163169145189180882972),(855,132506252288136),(860,9335070422577039343748),(866,711649014467035166),(870,98967322140813),(871,689133764974657566),(880,1139523969113849880),(881,1117012568181407864),(882,28253823080),(886,1085491218744918212),(888,210560637919254),(889,69824827285535),(890,122060220588179),(891,77075810226508334890238102),(892,824258249356419222),(894,549710364806472495737670254724),(896,4685896380920115945497),(899,8486403092793753395252),(900,963883583378350217),(902,76169742915970285777748092),(904,130857387704455),(906,4685981958111276752969),(910,100617462030469),(911,8855473082259450224692),(916,4685981958109129007145),(923,130857387352239),(929,4685981958109129048112),(935,6752319063033396625460),(940,1035941177416278159),(945,631422264494694302494345109649),(946,99136086640987943144554504),(947,8523395679379461947524),(948,137454121869490),(950,138003139313814),(951,1062973768954380456),(953,139104396001444),(955,10604380257),(956,101165338615944),(957,10604445793),(958,77380661420845722727334094),(959,206716307120201),(960,1396172513494884393),(961,981897982155882520),(962,77078171589914098054824056),(972,981902380337037398),(984,1441214007326769193),(989,855784546662424726),(990,6752323575429251383431),(992,123709488029855),(994,572023680109625406),(1002,138553499181212),(1003,855785096552554646),(1004,1035949974515990728),(1005,68009604521225754697244822),(1006,1148536116574019782),(1008,1013429776953188487),(1009,31133308234815862091358230),(1010,1720444883153903647),(1012,1720444884228038718),(1014,1153061708313116883),(1016,139654889193525),(1017,423386198426705951),(1018,84122639171612),(1019,3383679),(1020,896315842521899142),(1021,115462211281029),(1022,16711590057),(1023,886432171444096440866301599782),(1024,12950091770787864870978),(1025,833250051756556328),(1026,17114833145),(1027,105015844151461),(1028,139104396001476),(1030,127008023060630),(1032,999917328266420359),(1033,210015244501047),(1034,1076477972109123735),(1035,14430052500),(1036,202868419051582),(1037,1143998427991883828),(1038,6051239202691822452869),(1039,103366442524819),(1040,16711606453),(1041,7933005284632488460420),(1042,1144046262788087982),(1043,1040455772025577607),(1045,828761849185075333),(1046,140204713124024),(1049,1013428126947205270),(1051,1153061707440586911),(1052,9482770505089715798069),(1053,1121498015665127448),(1054,112713432334472),(1055,14094508180),(1056,1013428127752904902),(1057,138548935098465),(1058,14094073989),(1059,138548666081304),(1060,14899929238),(1061,15168282788),(1062,124258908332187),(1063,170432825581606),(1064,6494042135699504857224),(1066,85772108308504),(1067,210560637919270),(1068,65894242622850078675615876),(1069,1148548761762881695),(1070,15168250020),(1071,1017933926738911410),(1072,86871619936280),(1073,824258248752439446),(1074,10921215642752396894246),(1076,1135039062660972740),(1077,1139514621721690274),(1078,139653077254169),(1079,1135039062660972677),(1081,6641544022998964535348),(1082,139103389196489),(1083,76774980719648479999344782),(1084,7748447747163028619411),(1085,140202431144134),(1086,3481897),(1087,1126024165750956215),(1088,3800421130838347161622),(1089,69825297047590),(1090,1139534965237235890),(1091,14430027926),(1092,1153054011731607725),(1093,1148555905367113890),(1094,3514697),(1095,257515709381291302889053274120),(1096,34155733401264832295256072),(1097,846777897297813668),(1099,1121496924677243028),(1100,15167168549),(1101,99136086640987943144570948),(1104,851279847053607069),(1105,1157562001888608368),(1106,828761849185280148),(1107,16711606441),(1108,1121499673590669476),(1109,1121500773102297238),(1110,716156463525953590),(1112,1396163716931960863),(1113,77380661434356521609183406),(1115,15167946885),(1117,138550679355445),(1118,7674638263315883761806),(1119,936859236700463249),(1120,127008492937417),(1121,137454121574547),(1122,6567757048903082606739),(1123,896317493198864519),(1124,13208337187766832390185),(1125,7674534665130284777605),(1126,1396185710385881129),(1127,16711606425),(1129,123709488226502),(1130,16711491737),(1131,140203907670214),(1132,139104396042404),(1133,569509848836932697064733999257),(1135,101165338640517),(1136,115458654150789),(1137,846777897163571353),(1138,9334881263145278742681),(1139,1035937873579024425),(1140,103366442377268),(1141,127008760733831),(1143,115461875736729),(1144,9298240001318218727588),(1145,1022418282630906004),(1146,118210654806169),(1147,13577312605488242360361),(1149,8523224525002509566087),(1150,4686017987458655248425),(1151,8855256897381701705751),(1152,89464680079540369936924708),(1153,828762948898250902),(1154,111225861386506744800010288),(1155,1148555358832025663),(1156,1400681610680434729),(1157,69824827088918),(1158,792725353370058887),(1160,132506319429833),(1161,15973802182),(1162,828762947421675668),(1163,77380661380303426583543967),(1164,140754199945369),(1167,7674777890300112208007),(1168,1148536116574019785),(1169,1144034165945630846),(1170,104465954168995),(1171,716156463324659847),(1172,1148557009375576286),(1174,9298163434072474353694),(1175,9445881516150924902576),(1178,114362699792520),(1179,108312969494662),(1180,1135026966690889852),(1181,4464580466589988847624),(1183,118207567093831),(1184,140203907670182),(1185,9298167939327006572692),(1186,8892262985418564313228),(1188,1080990361453142057),(1189,65894390187793823386845316),(1190,1085494518957400239),(1191,6789217068525882196125),(1192,981897982156111924),(1195,7748333607848509722282904150597726),(1196,54709649410832983379918876),(1197,8892262976071775912072),(1200,12101960436988187844616),(1201,981897982156128310),(1202,170432825581590),(1203,85771570872345),(1204,8228216240753963761694),(1205,17114800369),(1206,882806694182461588),(1207,1148557009912176828),(1208,9408965499558397796542),(1210,1130504673687797908),(1211,8523395679381877997718),(1212,1040449725516660871),(1213,99515802632220),(1214,8892267488467496321164),(1215,118210990350469),(1216,8523413684433464918150),(1217,101165338624023),(1218,115461875736723),(1219,1720444883154165815),(1221,139654890217658),(1223,1148522919883980959),(1224,16980582641),(1225,1144046262788169902),(1226,936845489248256133),(1227,1945624865596563518),(1228,1148554810150936802),(1229,1157563659545428159),(1230,139104932864184),(1231,140204444491960),(1232,828761847507263621),(1233,139099495530524),(1234,101167217795220),(1235,8818584112558756847766),(1236,63778253305456582278062212),(1237,1035950523265114246),(1238,8486470663288422318214),(1239,9445881505701805940886),(1240,828749752879423623),(1241,9371774752393350267028),(1242,101165338624135),(1243,139104327958625),(1244,7674638263315883761800),(1245,132506319233197),(1246,139104932872393),(1247,15839584420),(1248,6789108968389319204997),(1249,15839584452),(1250,6457112614357020278920),(1251,127006882062471),(1252,127006747828393),(1253,860288145685758111),(1254,402924898390401051614844615763555439157284),(1255,136905171460193),(1256,981897982155915292),(1257,10470228065),(1258,6678405983748827086872),(1259,137454457340082),(1260,7268863942938726662278),(1262,999886538518151231),(1263,8264965591174996852832),(1265,950360688592978068),(1266,846776247694557317),(1267,1085494518957596873),(1269,8191322758109539254407),(1270,9150409306713055330424),(1271,9445881521099398504670),(1272,76775645023140105271230630),(1273,8892344050210917433480),(1274,139103388999853),(1275,140202162249881),(1276,689133216293068933),(1277,623994324093648022934819766405),(1278,13909313446075121041416),(1279,76171181955672715442585733),(1280,9150301217023463555192),(1282,9150598490336890331256),(1283,42540468493656437207782447438632296568),(1284,123155906297885),(1285,55617266207344130883035289),(1286,15503794340),(1287,127008760971375),(1288,15839338660),(1289,118211594543254),(1291,123708883837075),(1292,1148557009912316094),(1293,14094540948),(1294,1148555357825917087),(1295,132504910110884),(1296,1148544913002610895),(1297,17114800353),(1298,9187559513781452013664),(1300,16712081633),(1301,16979787829),(1302,9371662145907978174590),(1305,279805582297348170387500113928),(1306,6862963503626974257287),(1307,124258304303237),(1308,1040455772025315463),(1309,9372026945722454581353),(1310,123155772080153),(1311,981897982156275784),(1312,810742502202318983),(1313,1121496923200757908),(1314,140204444541135),(1315,8486511172590022500448),(1317,139104864895072),(1318,123157382332441),(1319,139098421690392),(1320,139098422255640),(1321,8892168410377017901201),(1322,16980017304),(1323,101167352012950),(1324,139650057355385),(1325,7674561686727914750087),(1326,8191286718314182787217),(1327,8301967182756440096913),(1329,123157516566553),(1332,139102046814260),(1335,1139509668281221145),(1336,137454457413810),(1337,1116972980930379829),(1338,1139533857469997109),(1339,3800421132487614603286),(1340,77380661420846272550281435),(1343,31435871731111196889522201),(1344,31435871731112846156963865),(1345,1080990367828746281),(1346,3800421132487614603289),(1349,1035913686403563617),(1350,515045625780947561594412564625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543380,get4 s2543380 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543380 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0a0f5c3bf03d5 0x63425242d78486 0x1bec19d835b8312 0xdce002873a86df) (w 0x1c4a1c0c5330d19 0xe5640283838a66 0x7940e7807704a9 0x6240c3801103e6)) (q (w 0xa8c32041cf83f2 0xbfa0f2c1870316 0xa744928a57115a 0x4400580150c76) (w 0xe0a12ac1ff03f2 0x6340c3848909a2 0x4438781e50d1a 0x73a17fc0150016))) (q (q (w 0x95413c8491054a 0x73e17f870f0abe 0xb9c0e787290c05 0x2c008855f04aa) (w 0x1c3c17f870b002a 0x9561638302839f 0x1a340e783950c11 0x2c00a870f03ca)) (q (w 0x160445941cf8022 0x73e0e786828707 0x1c4c30f880513e1 0xbfc0e787030a66) (w 0x62438781e50d1a 0x5434181f9031a 0x7b20e7c0110016 0x7960c681890022)))) (q (q (q (w 0x7b6002852f0e25 0x12220fcc80108a1 0x73a17fc18d030e 0x26ac20541ed83da) (w 0xe561f2810b0c02 0x1bfc217843105b5 0x23bc13a82950282 0x14c437380dd0c82)) (q (w 0x61c0c581f307ca 0x2c00a861903fe 0x1a0c0e781ed0022 0xdf420d87d88283) (w 0x61c42541cf8992 0x7b624484df031a 0xb6a1dbc17d0281 0xefe474827301c6))) (q (q (w 0x6340c381f303d9 0x7b6297864c831b 0x61c0c581f3077d 0x6320c5c6e703fe) (w 0xedc37f842f0a0e 0x7ce08b85a6831b 0xc521dbc1051065 0x17ac4b243bf831a)) (q (w 0x42c31d88130cb2 0x58c3c1840b01d2 0x116c22e86090d8a 0xc341bf83bf087e) (w 0x634187837706f6 0xc3c186840a877f 0x5ac3c186cf031a 0xdfc1df85b702fa))))) (q (q (q (q (w 0xfe40c6837706f6 0x12841168502877f 0x1ae430343c7894a 0xc2c188853307eb) (w 0xfee0c681d104c6 0xd841b3807b07c5 0x28fc186830b0a0e 0x6341bb837b06fe)) (q (w 0x181a03dc3fb0c06 0x1ec21783fb8a66 0x1934002835280f7 0xc44283886887fb) (w 0x15440c683770616 0x192c0b885b687ff 0xfdc477842f12f6 0xc3c18583ff0c0e))) (q (q (w 0x6341bb837b06fe 0x180a03dc07b0d1a 0x12b425d86491392 0x100e03d818d0616) (w 0x266c26481fb0515 0x95c327899f0a5a 0x1244540863b052e 0x2602209c6030622)) (q (w 0x10bc20986491042 0x1ff4201830d0622 0xc2c18788ef0c96 0xdec1df879900f6) (w 0x1ee0c6837f06ee 0x192c03d817d0b6d 0xdec187830b11de 0x1ee0c6837f06ee)))) (q (q (q (w 0x235452a43818702 0xffe1ff860700f6 0x1ec1ff838107e9 0xff40c6830b0622) (w 0xdec1bb83bf0f32 0x25a03dc18d06fe 0x1164165409788c2 0xfd622982ca8703)) (q (w 0x21a21fec5490ed1 0x14bc34e42b98572 0xfda201c00507ff 0x41c3de441381b6) (w 0x1940388618883f 0x110e0a9874a8883 0x14e2228c341035d 0x5f434f445d9146))) (q (q (w 0x12363e7844308f3 0x1a7c246886d0f5d 0x1fc2221c7cf0886 0x5f43d7448d885e) (w 0x189a246c69f091a 0xe9404f44958636 0x134c24340a98152 0x125e29988a2874b)) (q (w 0x1e4c24ac495107d 0xdc19680f8893b 0xde13280ad0932 0x1272056c2431201) (w 0x98c13280370186 0x2c201bc7310366 0xb8c2d58037058a 0x188413d827f0cce)))))) (q (q (q (q (q (w 0x17242e385dd0bc6 0x166412184af03aa 0x6cc08e87c30f96 0x141c24b40378e62) (w 0xde23b80370163 0x1c24061c4670bf9 0x23ac4d389810ca6 0x140a07cc31b0902)) (q (w 0x273c14e89a70162 0x1ee40b586df145a 0x7c41018539006e 0x1d84131818f0356) (w 0x3201bc53f053a 0x10e421b859912b6 0x5dc0bf86c10cf6 0x36c1fb83e708ee))) (q (q (w 0x57436040b18a72 0x1b7c29987d10872 0x9c019802d0162 0x10bc3d7402d806e) (w 0x952016c7f1005a 0xb424640378486 0xb63e788d50f9e 0x1822058c17d1071)) (q (w 0xfda0eac10f022a 0x9561f280330062 0xb434f80b10a71 0x248a016c7cf0886) (w 0xf9421684230592 0x12040e087308163 0x9963c98197097a 0x9fe297842f0fa1)))) (q (q (q (w 0x99439881a10c11 0x2962132c793097a 0x1e4c25e8731033e 0x248c2fc8a3a8887) (w 0x1d2c2138435033e 0x110c29785310fa2 0x74a221c02d0a6e 0x74e40b802d0a62)) (q (w 0x38c246c1710d81 0x2c43d785310e96 0x2c640b802d03a6 0x2964071816f0d81) (w 0xb420e9c02d0d3e 0x125e23f8423085a 0xb40e985311035 0x126613f802c83a7))) (q (q (w 0xfdc01984bf0255 0xe4a24ec1d307ca 0x146c20683ad082a 0x8dc3e583b30652) (w 0x76c3b2835d06b2 0x191c32285d1111a 0x286c0c787310886 0xcc25f84850626)) (q (w 0x74c3c983e507ee 0x13c24c87af0162 0x7840964237893a 0xfdc01984bf046e) (w 0x8de24e81d307ca 0x102c20a83a70ca5 0x8dc0cb83598ece 0x1c5c1fb8033097e))))) (q (q (q (q (w 0x74c05883e5005a 0xd661f28358846f 0x14b420b84510ca5 0x64c13283590172) (w 0xcc1f28717032e 0xeb420341938906 0x59436f41978942 0xf941fb803303aa)) (q (w 0x75611b869f03a6 0x1eba132c52f0fa1 0x756016827f03aa 0x14621aec4390919) (w 0xeb420644838b2e 0x24fc23d43ad8752 0x814051447b86aa 0x92411986fd011a))) (q (q (w 0x1414214841503e2 0x1f2c24183ad0726 0xd7423d83b30776 0x223430e80570cf6) (w 0x14d423b84430c8a 0x286c11b869f0f26 0x2c40c984850626 0xcc0ea8359005a)) (q (w 0x1c5c0e983e507ee 0x2c413f87ae8163 0x28e44c040b1805a 0x10dc214800c8327) (w 0x7561a0884083a7 0x2de05780b7029d 0x26120a1c4190285 0x18c1b2420587d2)))) (q (q (q (w 0x1002119c3dd067e 0x141324237897a 0xb601680b10f42 0x194a058c4530bf9) (w 0xc74209424988ce 0x20fc293848a84cb 0xa74096427f8636 0x47e240811e86bb)) (q (w 0x1eb21b2c07306d5 0x1d7a1c9c82d133e 0x162c4974443919e 0x120e07f840a88f7) (w 0x5fc0be82e90d0d 0x252c19a800c890b 0x10d42038427091b 0xe1c4a8440787ca))) (q (q (w 0x1d2224cc4150742 0x10c4111449d885e 0x88e29c858f0a7e 0x1164253c42d12a1) (w 0x42407f868c8953 0x64c024868c895b 0x205225bc52707d2 0x120425b8193107e)) (q (w 0x1cf43a784ad139e 0x211425bc8d50446 0xd24191883c8983 0x64c09183a912a2) (w 0x130429383e507ce 0x1cf429f88cf024a 0x12dc00388d50446 0x12de0bb86a88647))))))) (q (q (q (q (q (q (w 0x1d9c08a810f0629 0x136e00380e68983 0x139625b84390e91 0x1276272849d0e79) (w 0x272c18a81a70911 0x1f6c4a885270686 0x2c40d3c409081a 0x58c36481170866)) (q (w 0x132c37a816f0d52 0x1b9c00f82f10e66 0x1cfc25782230d0e 0x69a178c7190486) (w 0x1bd408b84330822 0x1ccc26584cd03f2 0x18d4466850b072e 0x1d0439a86e70caa))) (q (q (w 0x1c7c1fc849d08ee 0x90c39f84af0a0e 0x69e36482f10e32 0x45c20684330fb5) (w 0x7e616e82e70e66 0x1fa432c85eb034d 0x69e364873f03f2 0x1a1c0d3816f0d51)) (q (w 0x88c34381630446 0x7e62978748834f 0x1c02124c46d0491 0x12c0ee42f1888a) (w 0x1fd2025c4a10946 0x106c29641dd828a 0x2ce05780b30812 0x105c1ac80b90a59)))) (q (q (q (w 0x12041f280b307ee 0x2e626989c28167 0x29a40fc43158ca6 0x75421184a68687) (w 0x24059435987ca 0x65e1a081968013 0xe5e43d82c10695 0x10f21a1ca130685)) (q (w 0x21cc0aa813d026a 0x106e0b5873c8823 0x1ac02f84110d19 0x2761c38499013a) (w 0x1992208c5270989 0x1b22253c73d02fe 0x1544253809d0836 0xf94209409d893a))) (q (q (w 0x106e2568413864e 0xe7c1b98499081a 0x1aa439e81710d0e 0xdce5348439085e) (w 0x129e46b82f30691 0x1f72265c42912a1 0xdcc0fc44cd8fda 0x1d1c23e853886e7)) (q (w 0x14e43a344e586e6 0x139439e44e986e6 0xe8c1cf84cc89cb 0x13b608285fc899b) (w 0x14060bb84290d51 0x1392282c4d51385 0x233c3a3450b82fa 0x142c343873306e6))))) (q (q (q (q (w 0x143e4c781588a17 0x139425b83870995 0x261c30d81fc896f 0x13941d985870e96) (w 0x142c27483730e8e 0x21bc193841083fb 0x35c04e812b10e6 0x5f40b586870d92)) (q (w 0x12dc1be87d503fa 0x11dc24e8551070e 0x14044a8409d89ca 0x27439d83870336) (w 0x1f6204ec4e50932 0x1fa20cdc37d08a6 0x154424e41fd8fee 0xc6c246836086e7))) (q (q (w 0x116c15443b3886a 0x104603989a88553 0x126627a846b1251 0x24d225bc05f14b5) (w 0x7e2265c0690672 0x10bc0fc437386e6 0x13a606d88e089cb 0x12b40908029037d)) (q (w 0x6fc20a86528053 0x284c020868d0196 0xf9442484e90816 0xc9c0df40298052) (w 0x106c1f283428243 0x12b63fa812a8687 0x1c62274c96b0e95 0x166429c450191aa)))) (q (q (q (w 0x1cf40bb84ac8a17 0x106c1a187470446 0xd642cc40298052 0x12742af85510a72) (w 0xb9c37884048687 0x69c07488a70e66 0x14e42cc87451092 0x1c7c2af849d0aa2)) (q (w 0x114c25441a78686 0x15442af8599034e 0xc320d3c539093a 0x46c1b88849015e) (w 0x69c2c98a4c8687 0x69e01486870a72 0x1a1c2978a6f0e91 0x1cf40d387470052))) (q (q (w 0x69e0d3874709ca 0x1df21acc00f09b5 0x288c52644058a92 0x1d2c01486870e8e) (w 0xb9c1364029834e 0x9b61188502834f 0x106e39782a50d39 0x25c2254c4bd0a6d)) (q (w 0x209a256c349074e 0x279c49c44db867e 0x6941c784df082e 0xc6c50688c3090e) (w 0x120426d8a370c0e 0x9c41428878882f 0x8c414844e584ae 0xd222a3c1c30e6e)))))) (q (q (q (q (q (w 0x209408880171222 0x129425182910752 0x222c15a854d001e 0x120412b83e90a5a) (w 0x154e0fa81fb002a 0xac42a980d109c9 0x12041f4852d109a 0x34413a44e584ae)) (q (w 0x69424482190aa7 0x95c24081c30402 0x9b20e1c4e5002a 0x9ac2ba848909aa) (w 0xa44146852d0402 0x95c05780b50a8e 0x12941d484e5002a 0x2be24081c30946))) (q (q (w 0x694244821904e9 0x21d42a28016816b 0x2ec1a4852d1316 0x8041da85470222) (w 0x128c1d480af016a 0x5427281c3094a 0x2be12b8481001e 0x61c0c688d90e15)) (q (w 0x70e0db81e4830f 0xf9c32983a50025 0x12414882b50a5a 0x80412b849f0692) (w 0x70c240894d1376 0x7b430341e589e2 0xc2a10cc1c70352 0x862136c48b116e)))) (q (q (q (w 0x9b426885110c9e 0x2bc0f284a5038e 0x24dc24381c30902 0x79425281c704da) (w 0x7960e180af0902 0x71c18681a904d9 0x2bc24084a30942 0x1ec30a42198386)) (q (w 0xe9613681a9056b 0x69405a83f30915 0x20942ba82f70a5a 0x129402485470522) (w 0x95c24083a5038e 0x2d610c81c3015e 0x144420b864f03d9 0x28dc18d848709a2))) (q (q (w 0x86405a81e509b6 0x11d205ac0af0902 0xdec46b81170dda 0x203446083a506fe) (w 0x28dc19d831b06de 0xfe4057848109b6 0x15419741c3816a 0x16c327864d097a)) (q (w 0x12843258511035a 0x181447a84870c3e 0x6a449b8603061a 0x9b41d2818f033e) (w 0x70c24080b5015e 0x12f44fe84a880ab 0x25044c540af80b6 0x7fc0c6870b030e))))) (q (q (q (q (w 0xf9429680550312 0x1562408257016a 0x1540c3c347104d 0x1c2a02ac481016a) (w 0xfac44240b5831a 0x636297872e8313 0x140a0e1c4030d21 0x1a820f2c4c906fa)) (q (w 0xff4009421982c6 0x1bdc4d9426d89f2 0x1f32197c257114a 0xfce3a3836f8a66) (w 0xff633881670da9 0x231a20bc653090d 0x1240e3829d02d2 0xfcc29881f882d3))) (q (q (w 0xad40b48055086a 0xd620b4c2b50026 0x270a0fcc307086e 0x7e414882f709ba) (w 0x71c05a80550ca6 0x5a415a80490026 0xfdc214835882d3 0x7bc20e41f987ce)) (q (w 0x7be2408653082e 0x8ba148c5890c9d 0x153c156422f81a2 0xc1e18d8504855b) (w 0x8a1b2c3650355 0x10c400c40238202 0x5f437f816f07e7 0x5400580110282)))) (q (q (q (w 0x108c21686e2802b 0x127e29480b488eb 0x8ba252c46709d9 0xfac1fa422f81ba) (w 0x120e1f6848287eb 0x2072266c46b0999 0x269419744e581c2 0x1e4425887b6865f)) (q (w 0x1cbc25c87c88963 0x2e618c80b88973 0x13b62c5854914f1 0x128a282c01505ed) (w 0x14a6290888b0442 0xad22a3c3c90761 0x12f43974555801a 0x162c41b455d8f22))) (q (q (w 0x13f44c983608ac3 0x1eda27ec123066e 0x42432845638a66 0x2a143c4457581fe) (w 0x107413f87950f46 0x6a419380e5037e 0x21a41a281ae84ff 0xe3c1f3830f0026)) (q (w 0x6be24083f7040a 0x18da2c1c45b0595 0xf7c4be4591870e 0x7d40fd82528b37) (w 0x168e266847e84a7 0x5bc2d2c4310d7d 0x16ae47589268b4f 0x12bc2dac1b3034d)))))))) (q (q (q (q (q (q (q (w 0x14fc21882388b77 0x1afa11cc4770a72 0x169c34e45c382de 0x241211cc2390b4f) (w 0x12423945c5895e 0xea404a82310692 0xd244c04095904a 0x1ce039870c8463)) (q (w 0x11ce2a484690af5 0x17263db81e70f21 0x8222e9c9a109cd 0x4b409989a109ce) (w 0x1ac02f86068413 0x181c0c081aa8bab 0x8cc1838a0d00de 0x1edc25c855d0636))) (q (q (w 0xc6c1b5872f0966 0x1be25c855d07ba 0x181c1f38031107d 0xd9c1e2833f1272) (w 0x28341b6807306d6 0x1eb2039c0b90636 0x1bc33c83d902f6 0x12cc3db80730d3a)) (q (w 0x60625c855d0e5e 0x19e2119c54d14e1 0x1cc34e806f02f6 0x157439784b30f6e) (w 0x184c49c406f8972 0x60403787ad0846 0x157425c831b0172 0x1be39784b30f6e)))) (q (q (q (w 0x1ce08480ff0c0d 0x4ec0a382fd14bd 0xfa443c842d1272 0xf7c2ea85610846) (w 0x169209dc12b052a 0x69413a417b82e6 0x1654181898f057a 0x118452f847f05ba)) (q (w 0x21e409e86530796 0x17541f4825b040a 0x1b942f8817b0cf2 0x1cbc38987c90486) (w 0x1f34095829f00de 0x4ea0c0c0dd0546 0x19e209dc0dd0862 0x1f4209dc13b02f6))) (q (q (w 0x19e41ef856112ca 0x14dc32385eb02f6 0x474010813b01d2 0xa8c3e6829f00de) (w 0x174444681ea8043 0x14dc31986470c8a 0x4ee3e487cd0dca 0x149c0d489fb00a1)) (q (w 0x139c06e831d0ff6 0x5ee0108181024a 0x20c1fb80bf0a1d 0x232c017859504a6) (w 0x1184049847f014e 0x10c421189390d16 0x1e4409d8679085a 0x604273812502f6))))) (q (q (q (q (w 0x1bc39787130042 0xa8c3e680dd053e 0x1eb421886bf043a 0xbe0d986288043) (w 0x1be3d684310479 0x37409985d30259 0x1bc36e40218042 0x37410440218042)) (q (w 0x5ac010406f8042 0x4ee19384e68107 0x4ec1fb852b13c9 0x20c36e84e701ba) (w 0x534042843c8277 0xc9c1fb803507ce 0x4ec134817f0cf2 0x11dc06e812509ce))) (q (q (w 0x20c36e806f0042 0x4f409a8942806b 0x19e2037c3e910f2 0x1bc2ea808582fe) (w 0x20c36e80350256 0x86010847701ba 0x1aa201ac2570519 0x88c343816f0862)) (q (w 0x20e0d9839880df 0x63c30f89610839 0x172c0ec8401035a 0x294a02dc05b0b66) (w 0x25ac3a2413b849e 0xcf403c80d2827b 0xa629a802881a7 0x13c04ec09d06d5)))) (q (q (q (w 0x189c013885c829b 0x1bc526417b8a4e 0x53618d814c8303 0x1a1a04ec31b0139) (w 0x4ca0f5c1810a02 0x1cf402781770fea 0x8260c0868700de 0x3a41918a770e7d)) (q (w 0x20ec0bb87f50256 0x53439c81eb0412 0x1cec037873d009e 0x5360c086870052) (w 0x1cf439f87071465 0x534014873b00de 0x20ec29a86871006 0x1d920f5c3510302))) (q (q (w 0x17442d981db1132 0x138413786390c66 0x12ec0f58481139e 0x90c0a6806f0e7a) (w 0x60434385351006 0x8541c4836483b7 0x7ae20e89c310d2 0x12742a884810636)) (q (w 0x6043438507054a 0x232424286608413 0x6cc0ec85c70c42 0x12bc0a682431076) (w 0x76c39c82090e7e 0x1a1c401806f0e7a 0x1ce418d85350302 0x5fc174414d83b6)))))) (q (q (q (q (q (w 0x604343806f0e7a 0x4f204ec739013a 0xc8c095413d829a 0x1d2c18487f50e7e) (w 0x1cec037873d027a 0x14d434388030052 0x4ae04e81811076 0xfa41fb80f9139d)) (q (w 0x1994035805f0d1a 0x1bcc0bf873f0d92 0x1cec037873d0612 0x14d440182a50052) (w 0x49c092883b053a 0x4ac27481810d0e 0x14fc0a68745013a 0xa6037873d02ee))) (q (q (w 0x138447b805b0c65 0x12ec12183bb139e 0x804445887e80b7 0xa41b9874680df) (w 0x2761be84048053 0xa207cc3ab0eb1 0xb9c04141278a66 0xfd41c080128107)) (q (w 0x4f624089ba8257 0xd1c2b58193081d 0x120405a83e5074a 0x60614a832e829b) (w 0x25e20ecc46b0f09 0x246401441db8212 0x87607d82b48413 0x185a111c4650139)))) (q (q (q (w 0xc6c41f885d0062 0x94e277811e847b 0xd82134c5330471 0x27640df42e98672) (w 0xc1e38e802885fb 0xc7608c81110569 0x24e2191c33511a5 0xf414743358a5e)) (q (w 0x14bc3c8428f807e 0xd46010869c8673 0xa21b2c0050f29 0x23c420e43739176) (w 0xa8409343818902 0x29543af83998a7e 0xeae29f82a1054a 0x270a1fac1ab0701))) (q (q (w 0xc6c51b826b035e 0x6be29f8481141a 0x1d540b784310d55 0x98c41d805b0803) (w 0x1d441d5871b0a7e 0xdcc375875b035e 0x10142c98a62880b 0x14fc1b982631076)) (q (w 0x64c4bc43738a72 0x8140f74347868e 0x18ec05989630ca6 0xf941a381970dd6) (w 0x22da0cbc4810756 0x65e240819704aa 0x1aac4c080d70b55 0x1a244de8177012a))))) (q (q (q (q (w 0x5ac36584810246 0x1d540cb858d0756 0xdcc40285390b1e 0x13f42138962812b) (w 0x1634240831b10ea 0xdcc2c78755100a 0x16c04a41978a72 0x1d6c3aa81970ea2)) (q (w 0x1c6c1b9858d0b1e 0x1dba02dc5390756 0x147204ac50303e2 0x10a420b404b8096) (w 0x1444278816f0d7e 0x1a7424081230a72 0x65e02a8127119e 0x21bc193838f1385))) (q (q (w 0x230c15a83738902 0x48c2b683ab8902 0x11dc29c85990902 0x16cc1aa4405832e) (w 0x9bc0fc86330626 0xca40b483bb0976 0x1c26d89c70d1e 0x1a141218405001e)) (q (w 0x1664522817d0d32 0x15445388cf0a72 0x120409184e108ee 0x233c34e4123832e) (w 0x15241f789d682d3 0x6ac05d825c832f 0x107426e82f700de 0x65c00b83191386)))) (q (q (q (w 0x1542408a45076a 0x137c3b7406f84be 0x15452a81228177 0x275a091c05b119e) (w 0x61c49b825f07da 0x2cc49b41878902 0x4e623481388167 0x107410a82550355)) (q (w 0x2ea0cbc0551386 0xc9c18e425583e2 0x2c42cc425d832e 0xc9400640b18312) (w 0xa0c05886528313 0x9740cb85390a7e 0x12841a089990946 0x15b441240b18902))) (q (q (w 0x1dbc0c381f10eda 0x14e402a84810912 0x97e0b186d4830f 0x9be34985b70186) (w 0x2ec1e381f11049 0xe34137858f1446 0x2c429c83ad030e 0x1204467819704ba)) (q (w 0x2c602d812300aa 0x20940f289c70755 0x2ec0c3c1f103ea 0x14e402a84810b1e) (w 0x79652a8598832f 0x1dba0cbc38d032d 0x7942c78197030e 0x15446785390902))))))) (q (q (q (q (q (q (w 0x1ad409c86d4830f 0x1a4c329816f02c6 0x61c52285890ae6 0x9520c3c539119e) (w 0x1bc0f288250b1e 0xd2418c831f061a 0xa1430f83a90092 0x2d402a8481030e)) (q (w 0x1be29f8539119e 0x270c10a83730355 0xeaa0c3c41d00aa 0xdf405d81f50992) (w 0x154240834906ea 0x26640e381870636 0x61c03784a30942 0x15424088cf14aa))) (q (q (w 0x2ee11c87ac80df 0x16c09180b100dd 0x2c629980ba80df 0xa403781879322) (w 0x229c091805b00aa 0x14cc3cf405b80b6 0x3f4035807a80df 0x35c1ae8133136a)) (q (w 0x48e0a1814e80f7 0x1ba0a1c8cf0d21 0x144c4c941978b1a 0x2604116803f06d2) (w 0x120402d82790c3e 0x7960bc867a838f 0x1a7a116c25b0aa5 0x28c151867b02f2)))) (q (q (q (w 0x260400788eb04c2 0x79212ac05b04f2 0x23540ef869f0146 0x187c1d789d704aa) (w 0x264c41285031316 0x137c0f881f5041e 0x14fc2448557030a 0xfc40168481023e)) (q (w 0x11e2051c5390716 0x228c29980290546 0x28a429c853f0f5e 0x1072051c0a30a0e) (w 0xa2051c0a3005a 0x874096411f8ffa 0x79623784c083bf 0xe4107c5330835))) (q (q (w 0x7441508029054a 0x14e42c780b0843b 0x87412ec69304ab 0x14fc15282a10052) (w 0x3a40d68976843b 0xad2137c965109e 0x21941c042838212 0x9f425181f1035a)) (q (w 0x1fdc2e5856509c2 0x120413c85ef0be2 0x10c433e431d80b6 0xc7418182cd064b) (w 0x6bc173868f0976 0x14fc51182a70146 0x1a6412185b90d3a 0x50402d82791452))))) (q (q (q (q (w 0xc76349821d0d0a 0xd2602d82e70145 0x16bc1aac1530051 0xc741a483698a72) (w 0xda61b4831c8693 0xc741c0c153024d 0x54c53a8028871b 0x16dc26c89c28757)) (q (w 0xd042fe87670312 0x62602d826f06ae 0x9be0d68a0f0ad1 0x213a0bac15302e9) (w 0x1e540c4843f04de 0x178c051848102ea 0x90c18185ef0fee 0x1c941d589910f52))) (q (q (w 0xda41c680bb00b6 0xd2418e8141043a 0xa0c3b3417584aa 0xc740ba83548313) (w 0x95617e802882eb 0xc6c240815303d5 0x9be0fa826083d7 0x8c40a984dd1481)) (q (w 0x29144e1841d10d2 0xa0e02d82790902 0xdcc0c480ff0ecd 0x98c1eb41898ae2) (w 0xbf610e805b04f2 0x122426e84290f05 0x13e427d82bb034a 0x19fc3fb89870146)))) (q (q (q (w 0x5dc0b586310cfa 0x50434784bb09ae 0x1a14121869100b6 0x273c2708481043a) (w 0x6bc17e802902ea 0x15440a082fd0052 0xc0e18a878285fb 0x120428f85e70145)) (q (w 0x16c34882fd0d32 0x9b217ec38102ea 0x16641fa826d84de 0x12240a985390a22) (w 0x11dc10e805b04f2 0x3c0ba89cf0902 0x9e40eb899884df 0x16fc0ef431580b6))) (q (q (w 0x37401441df9362 0x16fc4da83be81bb 0x49c15185c101aa 0x19fc36c86a10eee) (w 0x3560ba817705fa 0x9e40a6837303c9 0x15440a0821d00b6 0x5d44e980c105fa)) (q (w 0x16620a6c12705fa 0xa8c48c88df03ca 0x11dc093814d020a 0xbf42a8814102ea) (w 0x3560ba816b01aa 0x80412c885f0605 0x114401489bb09e6 0xe042998481139e)))))) (q (q (q (q (q (w 0x35417e81750282 0x14e4402818881ab 0x5040ba896b139e 0xc84007826c824f) (w 0xdcc141831507ea 0x9e40a9880503d6 0x273c240821d00b6 0x49c2af825302ea)) (q (w 0x9641198782824f 0x27d4435820112de 0x291441684fb054e 0x49c34e8481139e) (w 0x5d410e805b04f2 0x1a72093c0d50282 0x5360ba80d50072 0xb9c25d881909ad))) (q (q (w 0x49c05181750486 0x269a0c4c4e100b6 0x1b440f2c4810326 0x87413c816b0312) (w 0x6261d4817500b6 0xea402d827903c9 0x5ac36341e5843a 0x5d410e818903ca)) (q (w 0x5ac4d386d88313 0xea40c484810326 0x16c10e827909e2 0x6260ba89cf02ea) (w 0xf942ab838f0989 0x5d423b8653082e 0x2520f2c5390902 0x7940a640959322)))) (q (q (q (w 0x54c0f741e58312 0x79411880070026 0x53410e805b04f2 0x2520c4c4810312) (w 0x24e204ac48102a6 0x2e42cc41e5937a 0x71c1d481e510ea 0x87424089cf0a72)) (q (w 0x62406a817508ee 0xf9c11e40b9824e 0x2e40a6821d02a6 0x9844eb41898902) (w 0x151428183e703f6 0xdf402d82791322 0x5fc25b867883cb 0x144c36686f30dba))) (q (q (w 0x7943cf859904de 0x35423b853902a6 0xde40a681270146 0x1c0078175139e) (w 0xdf424081890462 0x16c13c821d0172 0x49c2ab80948147 0x5d44e780b906fa)) (q (w 0x2560a68539043a 0x12244e180330165 0xd1c04a85990a22 0x273c05183eb0a72) (w 0x9e409380b90902 0x5d423b821d00b6 0xbec0ac40338282 0x21c15d40958122))))) (q (q (q (q (w 0x244a051c095029e 0xb343d840b3838e 0x2d42dc81ae8173 0xd9a06ac0291452) (w 0x2162093c33f11d6 0x5f4019414d801a 0x53421b8a3d029f 0xfc40938981066e)) (q (w 0x9e429383e707d2 0x49e3fe803300b6 0x194430c80ab093d 0xca41fb82050ff2) (w 0x16c19d833f0636 0x2ae09387fb0066 0xd9c1c3806307c5 0x16040d7406386c2))) (q (q (w 0x14e43fe80b30a72 0xa406a80ab06b6 0x275c0fd898a8157 0xad40eb825b04fa) (w 0x2ce240805b04f2 0xcc0468225057d 0xafa06ac48111d6 0x694244821b0142)) (q (w 0xebc0c989a701aa 0x2cc38888eb068a 0x21a41f8865303aa 0x162423e848106e6) (w 0x1ff4019805b04f2 0x10c421684231452 0x83404640b3885e 0x1552046c0a70142)))) (q (q (q (w 0x2cc29c40a78026 0x53c0198a3d0167 0x804133823281ab 0x144417f89bf082e) (w 0x49e09e848109e6 0x35601480ab01a9 0x96c1f4898b13ad 0x1c4413e865103f6)) (q (w 0x1c9413f85b709e2 0x1204019805b04f2 0x273c278812680b7 0x14e42c3853f00b6) (w 0x194a02dc0b30ffa 0x14e44348599148a 0x10a421b805b0902 0xa405980d50872))) (q (q (w 0x1094053405b8156 0x29a055c433142e 0x38c01440a7802e 0x356009814c8167) (w 0x38e4b78415014d 0x49e215843b014d 0x5362138435014d 0x98c019811d14a9)) (q (w 0x14cc02d403380b6 0x5661e780a680b7 0xcc02d814f0175 0x16e0be80ba8067) (w 0x10220a7c2a10051 0x259a087c3ed021e 0x81c50f417582de 0x2b20c4c3d10632))))))))) (q (q (q (q (q (q (q (q (w 0xac426440ad8366 0xcc24b811a8327 0x71e2cf834e835f 0x27601984550139) (w 0x11ac3ee83a90bf5 0x75e2388a5c83ab 0x6320f2c4390e5d 0x194c4e1418d885e)) (q (w 0x11bc48b41eb89a2 0xa40a9801a83df 0x22ac014401b848a 0xdf4232839682a7) (w 0x83612d8028840f 0x4cc09689a10721 0xa210dc0291006 0x68c014421d85a6))) (q (q (w 0x6660cc80288347 0xa2112c2a30051 0x1f5c014423184e6 0x8f613880288467) (w 0xa2122c2970051 0x9dc014425384ea 0x39e13180e684b7 0xa206fc0df0051)) (q (w 0x32401440cd819a 0x34606880288193 0xa2072c0e50051 0xa7c014426184d6) (w 0x6760ce802884cf 0xa2135c2930051 0x95c014426d852a 0x9be13182d884af)))) (q (q (q (w 0xa212cc2590051 0x67c0144271859e 0x6960d28028833f 0xa9a0d4c1a90051) (w 0x98c0d5427384c6 0x9d644980288357 0xa213bc8a90051 0x225c014427d9142)) (q (w 0xa0e327802884ff 0xa2149c54f0051 0x23d4014429591de 0xa7e4528028852f) (w 0xa2108c2110051 0x240c01442a18bea 0xa9e41580288547 0xa2158c8f30051))) (q (q (w 0x1fec01440c18182 0xb4e4a78028859f 0xa216cc97b0051 0xe740144287850e) (w 0xbf62f0802885f7 0x189a17fc6410051 0x25fc014430384c6 0xade15b8028862b)) (q (w 0xa218cc7630051 0x1fe4014431d8b7e 0xcfe37c8028866f 0xa206cc0d90051) (w 0x218c01443458f76 0xd264d98028868f 0xa21abc9d50051 0xaec014435b92da))))) (q (q (q (q (w 0xda64ac80288577 0xa21b9ca0b0051 0x281c014438191ca 0xe3e51b8028871b) (w 0x185a028c0510051 0x238c014439184c6 0xe7620f8028872f 0xa2102c2050051)) (q (w 0x15401443ab903e 0xa46148802880ab 0xa2197c32f0051 0xe9401442ad855a) (w 0x7e613181f8874b 0xd62117c22f0051 0xd4014435984c6 0x860108028806b))) (q (q (w 0x5ea1d7c9750051 0x278c014417b84c6 0xefe4108028876b 0xa21a8c3510051) (w 0x8b401441818302 0xf1e4d08028845b 0xa2131c2630929 0x77c014413d827a)) (q (w 0xa6051802883bf 0x28e2148437014d 0x8e21e7c42f0f29 0x96429643d7885e) (w 0xf0c0ac43e38a96 0x964138825282b3 0xe94293883e84e3 0xd841b58041066e)))) (q (q (q (w 0x188446443a5840a 0xa404a827c8787 0x25601e88868053 0xdba1f5c3e51241) (w 0xb2405343ed8a62 0xb26216842307ca 0x28a4191833508e9 0x10bc211842d0592)) (q (w 0xc8e22d85a28593 0xdaa0cbc1970a71 0x23543ce423b8476 0xfbe2c68208866b) (w 0x50e3ce811d0285 0x1e721f8c4e311ed 0x1e743d085810a72 0x69c4c8879a87eb))) (q (q (w 0x50c3a981b307ea 0x1c8c3ce80330f2e 0x1e6a0a1c06f066a 0x1e5c0a184af032e) (w 0xcd4391879d0066 0x50c1aa879c8287 0x65e0bb86b28287 0x23120d3c52f0285)) (q (w 0x18643678335841a 0x13921fac6d301ba 0x8c1fa81a900d6 0x5fc0b5866f0da6) (w 0x1acc06e84310f2a 0x16449d43f582ba 0x1e1c33784bd0482 0x14ac30c883f0046)))))) (q (q (q (q (q (w 0x8f41d5818f0352 0xeae0a180dd04b6 0x6a436780dd0259 0x105e367812c880b) (w 0x105c028855b0d01 0x50c1d584050562 0xd6a1d5c6d301ba 0x1b3c097435b864e)) (q (w 0x1c8c15b844106b6 0xade1fa80dd0756 0xdaa1adc0d7107d 0xc6c1b681b70822) (w 0xfd61c3843c8757 0xd9c1c4839f01a9 0xf9c293831b090e 0xeac1b681b70822))) (q (q (w 0x1f8448f80a68713 0x19c18d8423085a 0xe24132836d056a 0xe2429882948757) (w 0x14e41b744058636 0x104410f836e8823 0x1674208441782aa 0x105420c84170a7e)) (q (w 0x124022814d014e 0xad41d58295073e 0xc6c1ad826506da 0xd9c1c48387080a) (w 0x9941b682b500ce 0x19c1b5831b0712 0x99418d836d056a 0x19c18640458712)))) (q (q (q (w 0xe42024c36b06c2 0xc34188836700fa 0xc6c14a836d036e 0x87a03ec38904ca) (w 0xd6c29c853f038e 0x109c20c8415027e 0x1241e283870026 0xe240db836d04ca)) (q (w 0x1140338367067a 0x4c213836f0636 0xf141c3829500fa 0xdb41c482650092) (w 0x14c402281b70636 0x11618d8389052a 0x1042024c4f70879 0x14fc1b740678a2a))) (q (q (w 0x14c40338a1103c2 0x109c41f802500fe 0xf741e2804907ce 0xd9c1b0838707b2) (w 0x12203ec0450636 0x4fe2fc8435084e 0x20fa10fc42f06c9 0xc6c03a802502f6)) (q (w 0xdac033848e80eb 0x205c18d80250062 0x9640b81b70686 0x14fc0fb81890355) (w 0x9c1b78a1f12d6 0x10f41fa8a1f06d6 0xcec09f8025082a 0x14c403e831b0592))))) (q (q (q (q (w 0x11451583ec804b 0x13442c685188063 0xd7c1d48a290faa 0xc40198509069e) (w 0x9618d807d004a 0x1a448886af0879 0x20fc30682630a4e 0x94003835903f2)) (q (w 0x132a012c0450636 0x354181830f078a 0xc618d81b707d2 0x19e00983c505d1) (w 0x1fc0f0854114e5 0x217424383dd0a2a 0xc34188836706c2 0x6dc018883f019e))) (q (q (w 0x10dc2148067008a 0x8ea018c31b004a 0x94214803100ea 0xe3c1bd40258636) (w 0x10a429380d500ce 0x6dc0598437107e 0xc618d8025040a 0xdec1b083d90091)) (q (w 0x8140db830d06ee 0x126018831b004a 0x19e03383d10389 0x1d61c78527059d) (w 0x1d418d80670091 0x71c15f4049804a 0x5c43d5406787fe 0x19c03ec6bd0d36)))) (q (q (q (w 0x108c1be8031008a 0x7141ee8419084e 0x1d41bf82cb0902 0x9420a8205036e) (w 0x19e02483e70636 0x14fc28a8261091d 0x71403380cf8a72 0x8140db807506fe)) (q (w 0x9402483e7107e 0x57c33840678636 0xffc06ac15502c2 0x4fc06a869a827f) (w 0x19c1b3803d0076 0x108c0188045019e 0x106420a883f084e 0xdfc0e283dd07ce))) (q (q (w 0x8140db80750092 0x19e201dc31b004a 0x1f4297835102f2 0x121c13085150a82) (w 0x7141ee803b10ba 0xf9c213837f107e 0xc403a80490846 0xc6c0db8025040a)) (q (w 0xd942f44025808a 0x13540d2848e8063 0x126288857e8077 0xad2033c42f06dd) (w 0x9440b831501a2 0x1f60d1825280eb 0x2512067c1a504a5 0x792068c3190102))))))) (q (q (q (q (q (q (w 0x5dc39240d58a5e 0x354353818d027f 0x57e0ea814c81ab 0x1a14218816f0d4d) (w 0x14cc06e821a82c3 0x1cb41eb816101aa 0x574353416181aa 0x5860b086c70862)) (q (w 0x1c9400d89a3027e 0x6e06a872d02c2 0x66a06ac1a504ed 0x114c371413f8066) (w 0x5ee0e0801a82c3 0x6c03680610c99 0x1b6012868e80c3 0x1e0c509832705c1))) (q (q (w 0x1a0c0df8a1b084e 0x100c348822f07ca 0x286c50986e08313 0x1a440c4811907ca) (w 0x274c34941898806 0x6260c480b3085e 0x1e6a0c6c52f0d35 0x66e01987970b76)) (q (w 0x14d40a1817d0d21 0x10ec13741a3879e 0x7c40fd80e3014e 0xe0c2bc8a1908e6) (w 0x221a071c5810066 0x67c00d41a58082 0x706295823c833f 0x716064820d0461)))) (q (q (q (w 0x71e07f81090c99 0x4bc02081c10815 0x26e415d40418212 0xad20e0c5cd0632) (w 0x7864da8133004e 0x6a0f2c52f0d79 0x6cc447406580ca 0xcc07f833083e3)) (q (w 0x7de0f3875681ff 0x2620fcc0450ea1 0x119c2db4099886a 0x1d4408821b88da) (w 0x8be1b28531086a 0x249414481b904f9 0x27a0dcc26b04ae 0x8ac362808100d6))) (q (q (w 0x236c144810701fa 0x9f428282a10372 0x9b41498257043a 0x197c1368257072e) (w 0x157c13c83690526 0x9c4e2409f8282 0xa7c32582bb0102 0xa241ab810d04fe)) (q (w 0x95c122828702a6 0x10dc3c141b985f2 0x8ae17c813903ae 0x8d611a84ff03a5) (w 0x28211dc47103a5 0x5242108253004e 0x5440e980d10b3a 0x204002823b0052))))) (q (q (q (q (w 0x43434883570c96 0x1a6c11581170226 0x196c4e982f90372 0x5ac0bf809f0ef6) (w 0x50412b847702ee 0xd44148818c804f 0xa601386930736 0xc9204fc3cb0155)) (q (w 0x1a4c014867f02ba 0x2dc0914029804e 0x2ae0fa821d010e 0x9b412b819905fd) (w 0x94404d89f2816f 0x1dc15a865106f6 0xa8414480fd060e 0x50412b80b705ee))) (q (q (w 0xe741368293004e 0x59c36240778052 0x3240c0409b8cc6 0xa4c183809b01fa) (w 0x1de0148077073a 0x26e19f84c7068d 0xc7436240b784da 0x197c05b810701fa)) (q (w 0x9b4149817302ba 0x1b12064c0770052 0x2dc08380fd01b2 0x41c1f940b78526) (w 0x4cc06cc3c701fa 0xa4064826d0fea 0xa24428828a8247 0x2ac03582f711b6)))) (q (q (q (w 0x19c432881dd0102 0x41c07e81230d6a 0x9b4149814104ae 0x1dc06480b702ce) (w 0x1dc04d80270052 0x10a013c02904da 0xbe40ad83450122 0x5d435086ad08c6)) (q (w 0x58c2af825704f2 0xa6218802702de 0x4e40eb84370b6d 0x1ad433886d505f2) (w 0x58c0be81790052 0xbf2014c02702de 0x10e4ef8257050a 0xc64113859d0af9))) (q (q (w 0x95c1448245046a 0x9f403e407785f2 0xd9411d80770576 0x10c14482450f56) (w 0x37c17c86ff04ae 0x19c436a811713be 0xa421880438d6a 0x5e40be816302de)) (q (w 0xa440f24077804e 0x1dc350839b0d7e 0x58c0b780290086 0x9e013817902fa) (w 0x9a014c52f06a1 0x57433f402780aa 0x86433e404382de 0x58c34940438086)))))) (q (q (q (q (q (w 0x1a8203bc77b0daa 0x1a4a03ec17702d6 0x197a04dc9d3147a 0x1a84362817300d6) (w 0x64035865c8157 0x3f4055815d02ce 0x37409689b50266 0x37448a401984da)) (q (w 0x60200cc26d0032 0x9b406c801903ba 0x7740998019028a 0x1b1200cc26d0032) (w 0xff2055c65102d6 0x3f4055831d0eee 0x641368103020e 0x2ae13683488033))) (q (q (w 0x6606e80190301 0x2de32d817d0ce1 0x3260bc817f0d25 0x45c52b82a305a5) (w 0x64218807704ae 0x70c0be803081b3 0x366218801901b2 0x194413b88071219)) (q (w 0x37c066827d010e 0xa3415189cb05de 0x1bfc3d581530692 0xbec4e540cd84ae) (w 0x5f40a0869b02a6 0x1dc06c8027019a 0x33600c80c9016e 0x37e1ab82a70c95)))) (q (q (q (w 0x277a07ec14504ae 0x43407e817d05fa 0x95c03b80cd0226 0x166c04f40cd8032) (w 0x2460488081132a 0x2444f6860b0569 0xa2408681130442 0xb4a048c25705ea)) (q (w 0x182c387409f84ae 0x246048809f016a 0x14fc36d81630d35 0x6406c80cd0122) (w 0x44c08680de8123 0x95c32d81670cfe 0x27e04881450032 0x44c08682fd0cc5))) (q (q (w 0x24404f8179057e 0x2cc1a4409184ae 0x1a6a048c091004e 0x9d204fc6bd02de) (w 0x274404580a5100e 0x3c159815508c2 0xbbc00889cb0226 0xfc146400f811e)) (q (w 0x95c0078379011a 0x3e0478113000e 0x1ac43bf81fd0c79 0xfe1ef83db0d76) (w 0x3c10582170149 0x1b0435b808f007e 0xb7404d816f02ea 0x23ec01380111396))))) (q (q (q (q (w 0x244021811304ae 0x1f040e1400f8032 0x10c04d800f007f 0xb5a007c0190122) (w 0x19f434a8699059a 0xaf406a408b8d3e 0x1b0435b86bb05ae 0x164c11c808b02de)) (q (w 0x6f429e899d0036 0x272c007809f051a 0x4404d802705ba 0x10c089825711f6) (w 0x44c11980190122 0x3e00c80910086 0x8ca008c0050d65 0x14bc35f8011022e))) (q (q (w 0x5bc00c80910086 0x4416c82108117 0x95c0b7808b0f82 0x64048809b0086) (w 0x26c021803f001e 0x27a007c0190122 0x64048800f0a7e 0x914297809e801f)) (q (w 0x42045c019001e 0x5bc04586bf0f82 0x3c122809f0136 0x26c04f803f0032) (w 0x4600782450032 0x6400782450319 0xfc0c48350807f 0x3c12280190d36)))) (q (q (q (w 0x22e2188010807f 0x1ea427180550f45 0x1e2411787ac811b 0x2772047c77f0a5e) (w 0x49c2b2821b0126 0x1eac1b281170876 0x2dc008808d0bd2 0x18f43fb801902f2)) (q (w 0x9c3d787a9011e 0x5f404582450f56 0x255a046c00f007e 0x94c138827d0276) (w 0x8dc2d6818f035a 0x191c31e85d10fee 0x2cc01287890952 0x1bfc135801b04ae))) (q (q (w 0x2dc00882450f56 0x9c3d7801902f2 0xfc0be800f0116 0xc043e2408f811a) (w 0x1eac01387af011e 0x5f400782450116 0x10ec2db4027807e 0x7cc043824f128a)) (q (w 0x9143d583650856 0x9c21f85e90dfe 0x640bc80b70022 0x3c122808b0f56) (w 0x46046803f02fa 0x1eac0088055148d 0x9ac01f817d0116 0x10a007c00f048a)))))))) (q (q (q (q (q (q (q (w 0x6400780770862 0x4608f801a801f 0x66232846b014d 0x181c15a8a2903d9) (w 0x24dc18882b50ee6 0x24dc3b98352804f 0x6a01fc2b50622 0xcc32484b50732)) (q (w 0x6dc302803f0e1e 0x24dc3b986070616 0xfea01fc2b50622 0xad418889370ee6) (w 0xabc2c381ce80ab 0xcc0ff83e50a72 0x124c12286ea8117 0x161c02a86090316))) (q (q (w 0x19240a080270ca2 0x6dc04586190066 0xc2c18889370ee6 0x6cc00d4027856a) (w 0xa0c0a7863b0b62 0xcb40a0803f0316 0x24dc3b9808b0c32 0xcc32482b50622)) (q (w 0x9c18581b70c0a 0x1dcc389402780aa 0xc2c013864d0a5e 0x9e18882b5126e) (w 0x9c18888090569 0x10e4073403f8c0e 0xf640ac405587ee 0x2362c4809c8117)))) (q (q (q (w 0x2da047c46d0609 0xcc19840918192 0x29609283c6813b 0x1ea05bc0330ef9) (w 0xb240d7407b853a 0x3360db83b28193 0x34206ac4b30105 0x654000400b8016)) (q (w 0x346152801a8003 0x92c00d40d98a82 0x39e126801a81bf 0x6a07ec29b0035) (w 0x91c00d410d84a2 0x1c6038801a8227 0x6a034c0690035 0xa6400d411f833a))) (q (q (w 0x49e135801a8247 0x6a09cc1bb0035 0x6f400d413b8342 0x546133801a8293) (w 0x6a0a7c14f0035 0x7440e5401b83c6 0x5660e881c882a7 0x6aa0bac1d10399)) (q (w 0x74403f417983a2 0x6060e8827280ff 0x122a0c4c52f007d 0x14cc01f418f833e) (w 0x9c188818f032b 0x6fc130853e8333 0x122c10a819902f2 0xc440c4864d090e))))) (q (q (q (q (w 0x8540bc4199804e 0x14fa0bcc4870916 0x182c262419d81a2 0xfc299819e8343) (w 0x56611481588357 0xad426280d10c15 0xc3c01f8551004e 0x19340a0837f06ee)) (q (w 0x892068c11d0312 0x1934188802702f2 0xad40d080d10312 0xc3c01f8551004e) (w 0x19340a0837f06ee 0x1282068c11d0312 0xad4277849f061a 0x60a0a0c6090622))) (q (q (w 0xdac1b0807f0296 0x9c30583d9029e 0x164c019819501a2 0x18ac3044027856a) (w 0x34432582b512d6 0x2a140a7854080ff 0x19442c980270c0a 0x34432582b500fe)) (q (w 0xfe40198649032a 0x18ec0ca8282804f 0x5d40d5407f804e 0x64c14481fb04ee) (w 0xdfc296899b0992 0x1fc2c3818b061e 0x9c31d8257048a 0xfc2a88311056a)))) (q (q (q (w 0x9e0ca864d0066 0x9e01381990c31 0x44c100403f8312 0x11640b0407f81ce) (w 0x134c190848e81cf 0x4c4083803e8227 0xa3c01f41078ef2 0x31c01f4107820e)) (q (w 0x42c098812d0cd2 0x3ec01f414b91be 0x16f401b41018202 0x15da01bc2e50cce) (w 0x11bc08280b7075a 0x3860708342816f 0x205dc4390175 0x2424458400185be))) (q (q (w 0x2b20a7c1b305ca 0x9ec26781b50002 0x176c2ef85e310fa 0x24243c040018366) (w 0x57436a80e305ba 0xcc3d182c50f52 0x38e1f2815e815b 0x57e35a89f71411)) (q (w 0x4ee240813b116d 0xd2a04ac33d0129 0x5861ba8a1b06b2 0x5b421f81ad0ffd) (w 0x138c31087f70b9e 0x5d6193829682db 0x26b20bcc58d01b1 0xf40d2418987ca)))))) (q (q (q (q (q (w 0x8340cf8230807b 0x28d4013418b82a2 0x55c0ad8135026e 0x4d62998392804f) (w 0x1eb405d80ad0d69 0x6744b583550a66 0xa7409a83be815b 0x242a056c0ad0eaa)) (q (w 0xab405586d501d2 0x2b43d786ff01ba 0x4b40748a768177 0x89405d875501ba) (w 0x1e8c0228789033a 0xb9c01740bb8066 0xcc3d1832d096a 0x64411f89cc826b))) (q (q (w 0x14cc05d41378406 0x14341dc838482af 0x56e27184b50b8a 0x138c310849b03f9) (w 0x18c409b815a8323 0x1b5408181910b8e 0x1c54195844f0896 0xccc2c687a90486)) (q (w 0x1d5414e81570f5a 0x2b43d780bb026a 0x1143c484b5065a 0x1dac01987a3033a) (w 0xf3402540bb8dfe 0xfe4018404b8902 0x1472018c0bb0f56 0x12c2081c4f5099a)))) (q (q (q (w 0x5c01f4135804a 0x123a006c00d0026 0x160c05e4017833e 0x222429440bd88b6) (w 0x3209bc4ef08f6 0x11840064157885a 0x1c40ca415b8846 0x47c118407180ca)) (q (w 0x52408c8034823f 0xc43ca4035824e 0xbe408b80f68233 0x22400640f788de) (w 0x7bc4c780488293 0x63c00b803b0a42 0x54415b401788de 0x1b740b2869c8077))) (q (q (w 0x59608c86928093 0x4dc16a83d30019 0x162c22d89ef0a42 0x3ec038413789da) (w 0xca41e1418f8266 0x64e0748191881a 0x6562c283230551 0x6663d882dd0361)) (q (w 0x17ac14089070c45 0x6860d985370c8e 0x33a0d2c3e30401 0x64c0d040cf843a) (w 0x149406741938966 0x237c08340cf8aee 0x25041798158820f 0x2c035814882b3))))) (q (q (q (q (w 0x156402082548017 0x14c40a8804181ba 0xa2035c5350b3a 0xa5c1c580a703aa) (w 0x81c08e83e50a62 0x64203406b80d6 0x1aa0a4c0b5086a 0x4544f5406b808a)) (q (w 0x68621c809a822b 0x6ae03585350b3a 0xe20d6c17d0d1d 0x37c45e41af80d6) (w 0x15dc04983a3131e 0x37e05a877d0af6 0x5f403581af07fd 0x37c2a185e8835f))) (q (q (w 0x1b54237809b0122 0x6bc3aa869301d6 0x1ac29b86470bd6 0xd8a035c1ab0956) (w 0xfd441182b500d2 0x2d418a82050146 0x88c29880a7062e 0xfac0a480698b3a)) (q (w 0x4c2035c53500d6 0xe54091810b007a 0x1ac0d580f700ee 0xfac29a8068807b) (w 0x3201ec03d0292 0x10d424c8069884e 0xf4298802900d7 0x8b406082da8123)))) (q (q (q (w 0x216c28d803f09aa 0x3427a8115079a 0x15c33c810d040e 0x5c19381130626) (w 0x223407586dd033e 0x14dc32386450bd6 0xf9409a875f0f22 0x24401e806b0a62)) (q (w 0x1ac2f440178a5e 0xa200bc03d002e 0x46c1d4844d0a62 0x15e1f2803d017a) (w 0x1134218852f0b85 0xf405e811b0752 0x1d201ec05707ca 0xf9401e82cb0a62))) (q (q (w 0xf94510814c807b 0x8340bd814080af 0x122c329854913ae 0x4ec0cf848105aa) (w 0xf942af803d0a62 0xf40128016807b 0x4e40d24017802a 0x544a08481027a)) (q (w 0xf41f280170a62 0xcbc19b840e802f 0x47a048c01507ca 0x244088803f01ca) (w 0x14c412b8127006a 0x1fc0814017802e 0x2f427a85770a96 0x542c582c907ca))))))) (q (q (q (w 0xd400a8136806b 0x1eca00bc03d002e 0xc4c44d875b0326 0x12f408d82970652) (w 0x12a4322888d0c7a 0xd442a181a1002e 0xd4201ac17d0a62 0xd40be853100ae)) (q (w 0x1ac0be8350806b 0x1f201ac531006a 0x1e440d689f70872 0xd6298800f006a) (w 0xf9401a82cb00e9 0x57a01ac52f0a62 0x17a401a81a10872 0x2bc0144035806a))) (q (w 0x10bc19481bf0626 0x46c2c18531066e 0x5400b803507ca 0xd421782c90672) (w 0xa606d80d0802f 0x11ac23284350019 0x35802e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,765081100343942785382335553577),(1,548888),(2,16979533911),(4,1040451924875559059),(5,42374030966153729232641629577207128116),(6,14631420108),(7,1499188),(8,16710533160),(9,119860593524871),(10,163),(11,140202632470649),(12,1148549861341847756),(13,6789194543930004275240),(14,6789090951236795219984),(15,4685981958111276490793),(16,138548733771828),(17,6789117975588439728263),(18,1974473),(19,4503165401215386983288350341890168),(20,84122639941766),(21,594257162724064806676216750104),(22,17047003262),(23,3837386676580274069545),(24,123155570753623),(25,2040039),(26,140204712845433),(27,37783101074844939383521311),(28,16979787873),(29,963854438668599336),(31,9798992004),(32,9482765982802283536436),(33,10604478616),(34,1646745),(36,1134993977717522529),(37,633898146676437106567666909329),(38,59847953106111429574983815),(40,129757539770420),(42,76472306605925352959148085),(45,138555176222745),(46,8855265905133464199280),(48,9150242665829321605160),(49,72543814246074809807569031),(50,84121834545192),(51,136354542321717),(52,16980230348),(54,132501352284184),(55,138552827101237),(56,689131016530862120),(57,9298127371192272715900),(58,118210989965364),(59,15033680024),(61,9187302793761097130097),(65,4685968447862754172969),(66,138548129792097),(68,8892253978219175354504),(69,123709689569481),(70,1148554810285105371),(71,118211392823431),(74,118210989990023),(75,8301967165713808564359),(76,16980230279),(77,15033663640),(78,1121514518138241171),(79,136349912072312),(81,16107815069),(82,689133765310586932),(84,932341889620869256),(85,9371770232298968088628),(86,1148554809210773600),(88,138555175993397),(89,10537312308),(91,633902378359608698476055224473),(92,11806479219254102401053),(93,1121519462786007127),(95,116010960257179),(96,968361341596360756),(97,120410952949910),(98,1033125766064871882756),(100,1153058408905818327),(102,1139530566922272969),(103,633902377916765206679555047476),(105,532374972757682964120619630737),(106,4686017990757190131753),(108,140754199715880),(110,10268876852),(112,999917325649158293),(113,1153061709319897303),(114,10000310324),(115,9150598493086072537208),(118,101165338624009),(121,711652309847171095),(124,126457260597391),(126,136901614297128),(127,1121514518138265747),(128,87421443301508),(131,7010591510956648611986),(135,122060220391571),(140,123159664861280),(141,14899929286),(144,14429618309),(149,1013428127752880263),(158,132506654711860),(159,1121520016971981000),(161,117658012811350),(163,72845455396146612872118417),(165,7932928714642394652822),(166,16980508878),(167,34155954825238614974472223),(168,101715093651496),(169,1035927981531652137),(171,15101280462),(172,9408924972108479905833),(173,123710025072799),(176,569515894240870594043536670773),(178,123159664394264),(180,1135044007576961048),(182,8377167536142372484822111815008359),(186,118207768731700),(188,1139547611096883240),(192,833265996822650921),(193,1153054010859307153),(194,138554573168781),(195,136905371680821),(196,1035946125218201734),(197,689132116713570344),(198,136349643415576),(199,55616454456022147722027048),(200,1022605575765488267806602879017),(202,9408979020254428274903),(203,117658213949526),(204,435603803872363559079768593246190442086441),(205,75264487672006191727697961),(206,16711360552),(207,11073388584),(208,16980377752),(209,139104932773974),(211,117658012852310),(212,11074052148),(224,5172611198900231592598311581843508),(226,828752501658509364),(227,9150553418602596302968),(235,9408771827179013193873),(236,9408956492909435781240),(237,1040449725516685447),(239,72542338294853338922098740),(240,8855265908431999107218),(243,4685981958111478079561),(244,74962293160180313788874872),(245,1139543212379816142),(248,2109625638609076444636702149255176),(251,569507428882049346893318266934),(252,100065826373686),(258,13154541620),(259,1148544363515273416),(260,140754199715892),(262,12013690932),(263,9298280511165211934744),(265,138549069094965),(271,139102583201888),(274,136901614051380),(280,828760198978109492),(292,122609976516767),(300,12550823988),(301,846777896022474804),(302,1121479876541849624),(303,123155906297881),(308,138555177050165),(330,115461875507252),(331,118210654576692),(341,176477455179807),(344,1022418281489924148),(348,1135039062661013700),(352,122060489285767),(353,1387137825308483604),(356,15101255881),(359,115462210887732),(360,8486484173537817460935),(369,1819512527802261548),(374,11437553330685045162015),(376,4685909891718998056985),(377,140203907670151),(388,38387195238940657974698025),(396,631422264347052794260856381492),(409,140754199961753),(410,5866771763054439981108),(422,1035945575462789254),(426,16711360564),(430,1121496922798080148),(439,138555109081141),(440,14899929223),(441,55617007907890002828402740),(445,932334193106534532),(448,9334881253798960111668),(454,42540468493656437207741907895025860660),(466,8855374014617151094836),(471,1130504672546816052),(474,950360687451996212),(475,1013428126947205273),(479,16711606324),(480,900799097895395409),(491,16711950460),(496,8855446076609772716231),(503,1139547611096883252),(504,111225861386504545709457449),(512,100062001020953),(521,14429659269),(525,9298280511169976664088),(545,1135044005563695158),(548,1144031963700273247),(552,132506655056079),(555,9150598493085333971064),(558,136897654390896),(559,9408956494009484279928),(572,139648178307169),(577,118210788794515),(582,8043748802220925706402),(594,120410952949913),(595,9408924972110023606472),(598,77078245336349749439611014),(607,9371914347487110922366),(609,12987079847173117632585),(626,738676660283441285),(629,1720497661725778023),(645,1144052860529279200),(675,72846562295392469364818062),(688,1148550411231821983),(689,138553900974133),(698,8265109703064537825376),(712,1153045214095057055),(720,138553498271797),(723,138553565839484),(724,1823994134176776196),(730,4685981958661636284457),(732,16980582625),(733,572019281995685929),(740,623991300413729154540505931863),(748,1148536116573626521),(757,3547447),(758,572010484828921878),(767,118210789040263),(770,900800198816596040),(782,3514721),(786,1153054010859307215),(795,1153045214095081631),(805,684627416702812184),(806,1116972980930379896),(809,14631420101),(843,572008833883758614),(881,1117012568181407864),(889,69824827285535),(953,139104396001444),(957,10604445793),(984,1441214007326769193),(1002,138553499181212),(1009,31133308234815862091358230),(1010,1720444883153903647),(1012,1720444884228038718),(1016,139654889193525),(1017,423386198426705951),(1019,3383679),(1026,17114833145),(1046,140204713124024),(1051,1153061707440586911),(1053,1121498015665127448),(1055,14094508180),(1057,138548935098465),(1059,138548666081304),(1060,14899929238),(1066,85772108308504),(1067,210560637919270),(1069,1148548761762881695),(1072,86871619936280),(1083,76774980719648479999344782),(1088,3800421130838347161622),(1089,69825297047590),(1091,14430027926),(1096,34155733401264832295256072),(1115,15167946885),(1117,138550679355445),(1119,936859236700463249),(1125,7674534665130284777605),(1127,16711606425),(1131,140203907670214),(1135,101165338640517),(1139,1035937873579024425),(1150,4686017987458655248425),(1151,8855256897381701705751),(1174,9298163434072474353694),(1185,9298167939327006572692),(1188,1080990361453142057),(1202,170432825581590),(1204,8228216240753963761694),(1205,17114800369),(1217,101165338624023),(1219,1720444883154165815),(1223,1148522919883980959),(1224,16980582641),(1227,1945624865596563518),(1231,140204444491960),(1235,8818584112558756847766),(1239,9445881505701805940886),(1240,828749752879423623),(1243,139104327958625),(1248,6789108968389319204997),(1257,10470228065),(1259,137454457340082),(1275,140202162249881),(1276,689133216293068933),(1279,76171181955672715442585733),(1280,9150301217023463555192),(1282,9150598490336890331256),(1289,118211594543254),(1293,14094540948),(1294,1148555357825917087),(1297,17114800353),(1298,9187559513781452013664),(1300,16712081633),(1301,16979787829),(1310,123155772080153),(1313,1121496923200757908),(1317,139104864895072),(1319,139098421690392),(1320,139098422255640),(1325,7674561686727914750087),(1327,8301967182756440096913),(1339,3800421132487614603286),(1343,31435871731111196889522201),(1345,1080990367828746281),(1346,3800421132487614603289),(1349,1035913686403563617),(1350,515045625780947561594412564625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543380 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd43d680210091 0x14c400b846f08b6 0x37450d40178a5e 0xf34006403587ca) (w 0x12608b867e807b 0x12202bc3bb07e1 0x263c01340498216 0x9e00a8081010e)) (q (w 0x52a035c41b0a7d 0x54a03ec10b053a 0x141c22e407f8442 0x5341d385fe8103) (w 0x1da043c53d0302 0x1d5203bc58f0492 0x3203ec5bb00fa 0xda048c3cb07aa))) (q (q (w 0x71c50940378366 0x10dc214800c814f 0x2d600a837a815f 0xc6205ec0150919) (w 0x541b940d1802a 0x2600a800881b7 0xe92069c01501a5 0x540e040df802a)) (q (w 0x5600a80e081d7 0x3861f28a130299 0x1af207bc16d0c61 0x19c3d5810382ee) (w 0x138c07b850c80cf 0xdbc21c806681ef 0x4b4063807080cf 0x270432640718262)))) (q (q (q (w 0xcc2b140238046 0x5f401c8846818f 0x43640280668073 0xdc400a81210c95) (w 0x26c3bd846f021e 0x23c05a401588ee 0x26e2c080e2811f 0x582071c0e901c1)) (q (w 0x1ac2088c00d086e 0x38c4b2411382ee 0x1ebc17389970bd6 0x3f42dc87550f46) (w 0x16e43d480330a7e 0x38e01c80670136 0x2c208ac0b100cd 0x38e033803901c6))) (q (q (w 0x15208bc11704bd 0x624003808700ee 0x1d5408b8849013a 0x1e8c3d487af0b76) (w 0x1e21783e50066 0x2c202ac45902ad 0x38c0338039000e 0x1e033803904ba)) (q (w 0xe4003809b0229 0x674033400780ce 0x4245094039800e 0x5dc35b4077816a) (w 0x2760198439010f 0x24b205ac0330ac6 0x41442480e10a66 0x2d42dd816b0dbe))))) (q (q (q (q (w 0x1fdc2758848816b 0x15c3658631020a 0xcc3b0875702d6 0x284c0a6859880af) (w 0x2d402b810b0666 0x15e0198a8307ca 0x17bc3d882dd020d 0xb14085829d02da)) (q (w 0x1f42dd86b50eaa 0x3fc02b87a30f5e 0xb4202bc0331506 0x1f61db86370b22) (w 0x19c05ac42f04d1 0xe405a805681c3 0x1f2202bc067000e 0x3843d48533136e))) (q (q (w 0xdc3d6405780ae 0x27dc10940e18daa 0x26c4fb80c701c2 0x26c46788ba818f) (w 0x116c064409b818e 0x26e04d80c78b12 0x1ea40b589f70db1 0x1c02b80c70136)) (q (w 0x181202bc03900ce 0xf0436889b111be 0x2d43c4409b82d6 0x42c14e80f70136) (w 0x3fc3c985bb0ea2 0x90c019878b1506 0xb1c3c8409b8f1a 0x17bc05b81990b02)))) (q (q (q (w 0x4142ec81910a46 0x2a0c0b586d112d2 0x157c3c680330f16 0x1e4205ac8cf0ea2) (w 0x1f43688195006e 0x1d4405a87890b12 0x1e3404d8207119e 0x1c01c80570f16)) (q (w 0x46a003c0670066 0x53406680bd0742 0x142c0038435084e 0xde00382c900ce) (w 0x1684402817d108d 0x192a01cc8051446 0xe401b4057821e 0x1e003804500ce))) (q (q (w 0xde4c8817d0161 0xdc29f8991041d 0x30c50981108073 0x5ac33f8049110e) (w 0xcc1f2853f0302 0xe401b8a290d26 0x1c0128067000e 0xe62998842806f)) (q (w 0x4c50d80d70132 0xcc1f281891426 0xba009c4a5020a 0x1b5a024c40b0652) (w 0x5ac365407d82d6 0x4c4c882128137 0x284c04c80b08027 0x41401983e50312)))))) (q (q (q (q (q (w 0x15d402440998026 0x12d417587550826 0x1e243d186d5119e 0xcc1f28a290f5e) (w 0x25ac0098099033a 0x34c18f80728027 0x1e41ee88bf06d6 0x5fc0bb86790d7e)) (q (w 0x61c00989910a66 0x1e0338007006e 0x2a32009c0cb0051 0x108c0f44029879a) (w 0x7c201bc561085a 0x60a024c4b5065a 0x1ce2c5842d08be 0x1adc36081e70d61))) (q (q (w 0x17243e440798d76 0x1bc03380330a66 0x2a2a037c7f1000e 0x68c03c81710056) (w 0xae0338033000e 0x1e401581710d1d 0x19c01980070346 0x28f40b2402b88f2)) (q (w 0xae003802b0133 0x19c01580b100de 0x50c0bb80788057 0xc40338033000e) (w 0x434003802b0286 0x2c201cc0390057 0xae01c80670056 0x1a2201cc0451455)))) (q (q (q (w 0xe43db406f83f2 0x1aa01cc0670066 0x11434e406b900a 0x2d6022869480f3) (w 0x19f205bc0450d31 0xac0bb817d008a 0x19c1eb80070132 0x24441b402b8a66)) (q (w 0x2660a186908123 0xaa05ec1a30f3d 0x10e43e440c38872 0x19c061805a818f) (w 0x1c60c7807080b7 0x1a7406c806b0b31 0x1ae033805b0186 0x16a416182e3005d))) (q (q (w 0x3c40008053018a 0xc12180f50092 0x61dd832d095e 0x22043af807b0109) (w 0xe01987b7065a 0x3a4000835d0ebd 0xcc3db81450006 0x634e80d70f7e)) (q (w 0x4001c0790f21 0x1ac02d81650186 0x1c03380bd0056 0x19c1eb802b018e) (w 0x288c3d040018a66 0xbe07e853a8057 0x32029c0250f25 0x10b4211815b0c4a))))) (q (q (q (q (w 0x19c4c8800080b7 0x5f4035c0670162 0x94514878880f3 0x16e2c9805a80f7) (w 0x216019896b0f71 0x293a038c0d700e1 0x211c03c806701b2 0x1e403380d902ee)) (q (w 0x106c03888428163 0x19c2c680790d3a 0x1c605885330002 0xbe06c802f0d11) (w 0x1b5c46786f30ead 0x2c601986950f72 0x36401780f30bd9 0x19c00380790132))) (q (q (w 0x1b74379875e805f 0x21844678533017b 0x1e404c802f0b1a 0xbe0338001000e) (w 0x1b7c46787f30ec1 0x2c4196802f0d3e 0x264038844900ce 0x2942017c00700f2)) (q (w 0x1c603c884700f2 0xcc2b1809d00cd 0x10e43af409d80ce 0x2c40bb86aa8163) (w 0x1c03c80990612 0x26c40098a428163 0xccc14e858d0cf2 0x5fc03380010162)))) (q (q (q (w 0x1c4017809d0a66 0x19c019807c8027 0x1f603c886080e3 0x42c683330135) (w 0x5a405e409b80ce 0x1c03c809900ce 0xc2403e809b0a66 0x264017801300e2)) (q (w 0x2009c00700f2 0x4c29980670102 0x4c4b580008027 0x1114029401380ce) (w 0x5e4001402f8002 0x19c000807900da 0x262001c0130a66 0x1e0038079005e))) (q (q (w 0x403c89910d39 0xe43c5402f80ce 0x14a01cc0670066 0xc0d980131106) (w 0x4c00380390002 0x1634199806e8007 0x40098003005e 0xc221807900ce)) (q (w 0x25ac2998067005e 0x603580670002 0x7aa001c12b007d 0x10d4034400788a2) (w 0x1b0400b86b28027 0x62988000805f 0x67c0a882b10ee5 0x23f435b40398002))))))) (q (q (q (q (q (q (w 0x10e40bb88e70d56 0x284a029c0010042 0x4c1f28053097e 0x19e00080170042) (w 0xe2034c14710ed 0x11406e800700ce 0x4010842702ea 0x3740c580768073)) (q (w 0x19e000817507ca 0x1d543d788fd0f45 0x114003803911ce 0x19c00b8427085e) (w 0x1e00080210026 0x76c1a08483007d 0x14c0bb802e8073 0x4010843907f2))) (q (q (w 0x1e8c27180d4805f 0xbc3aa87af0f52 0x19c2178045000e 0x5d401080130072) (w 0x1e000801707ca 0x5c003810b0155 0xfba003c00101ba 0x89402040178002)) (q (w 0x1c05380010412 0x841f281750026 0x10e40cb40078002 0x1c010821f000a) (w 0xe0408140058002 0x292c0008151033e 0x10e40814013833a 0x1e2a00bc017005f)))) (q (q (q (w 0x19ca020c78d003e 0x1bcc36b817f03be 0x422280410612 0x14e00083be8083) (w 0x14c0fc81f70eb5 0xbc01982250082 0x4c02280dd002e 0x14450040138002)) (q (w 0xb42ac825a802f 0xbc1128209105a 0x40a180dd0026 0x4c21781188027) (w 0x40108007000a 0x140be869c800b 0x1eb400285a6800f 0x10bc0d04007800e))) (q (q (w 0x42002c005000e 0x2541b340078002 0x418d8075067a 0x4e07281208023) (w 0x3401f84150581 0x5440338175038a 0x401d86908043 0x40cf8020805b)) (q (w 0x634010c001006a 0x19da016c005005a 0x3a40bf812900c2 0x1114173852f0d2e) (w 0x5440e2800102a2 0x40cf800501ba 0xbe0168005031a 0x19400d8047025d))))) (q (q (q (q (w 0xb6c193820b007e 0x10c40e2829504b2 0x54412d83b50462 0x67c002855101ba) (w 0x5940c6801b8002 0xb41fc8005005e 0xf9450980ae805b 0x5d40e381770d7a)) (q (w 0xbe002852f0002 0x69a01dc52f0009 0x194a017c005005e 0x76c01f80090072) (w 0x40ba829707ca 0x19dc03486da8013 0x3e43e3817302ba 0x12d42da86bd05a2))) (q (q (w 0x1ed42188423081a 0x1e3c3d580e7038e 0xd40ba80090a5e 0x14022855f04f2) (w 0xb400281a70002 0x419a4009805e 0x2bc4d3804a805f 0x406e802f0046)) (q (w 0x40d484e48047 0x165c13c80228073 0x142a8855f08ee 0x8c26187c68047) (w 0xc240bb87b50d7a 0x1b6c33b80e90c3a 0x5fc34b86570f1e 0x111417389870a5e)))) (q (q (q (w 0x8e00280450de6 0x24c020c1730ced 0x115c04b834d0a8e 0x10c435e815d0db6) (w 0xfe43da808309c2 0x5a023c423001a 0xa40a388770a2e 0x11fc0b986770126)) (q (w 0x1af40ae86db08ae 0x5e240813d0862 0xec2af8279008e 0x108c00683c9008a) (w 0x40118031085a 0x12d400b87b48053 0x157c13c83c90052 0xc42168423001a))) (q (q (w 0x11401d878f0046 0x281402040178002 0x57436d845708fe 0x5c2ca84310d7a) (w 0x142af85510076 0x8c018842d0846 0x140c6802d0012 0x36c50e80ae8013)) (q (w 0x5e00080dd075e 0x1f3c0b586db0206 0x6c0a881190076 0x4004819f0042) (w 0x3ac044803c8037 0x404017803f00be 0x10a406e80d10016 0xc9c4ff400b8002)))))) (q (q (q (q (q (w 0x2fc10689d68043 0x75c0aa803f0ade 0x216c04980dd13f2 0x1022011c00109f2) (w 0xd40ba81d9038e 0xa6000809907ca 0xb61fc816b0231 0x10c43e380b90d79)) (q (w 0xaac0b3867700e6 0x1401687cf05ca 0x1641208048805b 0x2c0814031877a) (w 0x2e3e780310cee 0xf600081a9116d 0x2804326802f1285 0x12b41be8523007a))) (q (q (w 0x235c1798159094e 0x154400587b50902 0x1e3c06e8279000a 0x46401686db0f9e) (w 0x2e000804507f2 0x10dc01ec3e10099 0x26bc013815314b6 0x10423880a28083)) (q (w 0xe4500802f007e 0xc40248677009e 0x167406e82790922 0xeec0bb86bd0aa2) (w 0xfe408c80450f1e 0x43e38243000a 0x13e4067838c8083 0x1ed4057837508e2)))) (q (q (q (w 0x16740bb86bd0082 0x142a881190016 0x1b6c1fc87cf01ba 0x82005c001005a) (w 0x297c50081250352 0x24c41b83b10ae6 0x5cc33b8a0503be 0x142a88491069a)) (q (w 0x1af401b8457008a 0x10b43718431012e 0x86000842301ba 0x280402881851195) (w 0x281404988370046 0x1ed424081730cee 0x10c435e80970042 0x10b401b84570dc6))) (q (q (w 0xb436d800b0846 0xec3e7802907f2 0x2400285510036 0x26002818d0002) (w 0x22005c0010025 0x4e01d87ab02fa 0x10c4004811d013d 0x1d72004c03b0026)) (q (w 0x401d8009001e 0x4e1aa868e8013 0x15a00dc0010012 0x1f9421f867f06e2) (w 0xb9c0d988570ace 0x14fc1aa883b0d2a 0x6a010c0010066 0x1664104401b8022))))) (q (q (q (q (w 0xdc2011c0010d3e 0x3fc01a803f0032 0x8434940198002 0x1c0058a2906aa) (w 0x1a62010c0010012 0xa634486950b6a 0x3fc01a80030b31 0x844a480290412)) (q (w 0xcc00285510abe 0x1c00883e50016 0xe000801b0012 0x6e4b583550d3d) (w 0x5434940218002 0x142a880230032 0xc01080110016 0x43c02140038012))) (q (q (w 0xdc401f80ff002b 0xc09f843100aa 0x14d404c800b0022 0x23c05740038012) (w 0x1ad436a80010182 0x2c0be816f02c6 0xdc400a803e8033 0x6409f843100aa)) (q (w 0x240058011023a 0x1e00380088017 0x240be8a290f29 0x5f401587948023) (w 0x1d4c00380110336 0xe00480030016 0xbb434782250039 0x2e00081b30612)))) (q (q (q (w 0x1a5411289830d2d 0xb9c01980b30016 0x19642f5844502fe 0x44a005c001130e) (w 0xcc00580870612 0x2c51481648017 0x1ec004401187f2 0x1bcc02d86d6802b)) (q (w 0xcc00a8a850f46 0x1c012801105e2 0x4617380030012 0x2da00ac16f0d61) (w 0x24222800b003e 0x37c211808a8033 0x19d200ec0010636 0x57436c805d02e6))) (q (q (w 0x16d411284310d76 0x59400e8a830052 0xfe400480330032 0x400880070006) (w 0x4cc05281008033 0x1adc0ae86d7025a 0x37405d82250862 0x6405a86950016)) (q (w 0x1c00180090066 0x743d4400b8002 0x17ac32c87e90f1a 0x3bc54281b30502) (w 0x10c435b401985e2 0x6400fc7a302de 0xb9c17880090066 0x1c00180110016)))))))) (q (q (q (q (w 0x400d80088017 0x20fc05989d28023 0xc6c06f82b90a4e 0x40028551008a) (w 0x4e00080128033 0x23fc36c84470fc5 0x6e000867503be 0x89400d80ed1121)) (q (w 0x4018832d0366 0x28403f803c8043 0x14d401980270152 0xe401f809308e2) (w 0x3cc448802f009e 0x3434c869f0cb6 0x2cc21b84290042 0xc419684770366))) (q (q (w 0x640098a7701d2 0x24003800b0022 0x2242006c0010006 0x894097801b009e) (w 0xc419681b301ba 0x3a400688550002 0xc00c801314ee 0x2c00880070012)) (q (w 0x19ec0ef86de801b 0x1b041668173029e 0x8944cf8431144a 0x4004800501ba) (w 0x196c048867e8027 0x19f41668173029e 0x1a7c2c4808d0862 0x340b280130d32)))) (q (q (q (w 0xc1fc8009000a 0x360058011000e 0x5c09680fb03c1 0x5ac36b81770d6e) (w 0x374112899f015a 0x4400686950f72 0x400580090066 0x2a140be807a801b)) (q (w 0x240018007001a 0x2e0058009010a 0x18a008c17d0019 0x2cc01f87d50652) (w 0x12bc41f82cf14fe 0x81415c87a90a4e 0x154418d80df003a 0x52002c001000a))) (q (q (w 0x4400287890862 0xc0068a850016 0x4400f4003800e 0x240198003001a) (w 0x241aa86888007 0x5f4002c0030002 0x3c00180050802 0x2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h96 h106 h108 h110 h114 h116 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543380 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u85 (R Z1075 u69 69) 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3660⟩,⟨Z284,(R (R Z1366 u28 28) u59 59),(R u121 (R u114 Z2516 114) 121),Z3920⟩,⟨Z543,(R u32 (R u16 Z1614 16) 32),Z2855,Z4003⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z3291,Z4100⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R u101 Z2322 101),Z3784⟩,⟨(R Z401 u80 80),Z1435,(R (R Z2641 u116 116) u123 123),Z3940⟩,⟨Z593,(R u114 (R u106 Z1755 106) 114),(R u121 Z2939 121),Z4022⟩,⟨(R u114 Z925 114),(R u101 Z1986 101),Z3318,Z4132⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1199 32),Z2383,Z3861⟩,⟨Z455,(R u32 Z1504 32),(R u37 (R u21 Z2716 21) 37),Z3960⟩,⟨(R Z669 u69 69),Z1808,(R (R (R Z3104 u108 108) u116 116) u122 122),Z4044⟩,⟨Z972,Z2031,Z3436,Z4159⟩⟩,⟨⟨Z173,Z1282,Z2417,Z3898⟩,⟨(R u106 Z503 106),(R u32 Z1557 32),Z2806,Z3981⟩,⟨(R u16 Z782 16),(R (R Z1865 u108 108) u116 116),Z3231,Z4064⟩,⟨Z1029,Z2058,Z3570,Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R (R Z2219 u108 108) u123 123),Z3680⟩,⟨Z288,(R Z1389 u123 123),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3924⟩,⟨Z547,(R u37 (R u1 Z1672 1) 37),(R Z2880 u64 64),Z4009⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z3296,Z4105⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),(R u110 (R u106 Z2362 106) 110),Z3792⟩,⟨(R Z405 u80 80),(R Z1442 u96 96),(R Z2646 u123 123),Z3944⟩,⟨(R Z612 u80 80),Z1765,(R u121 Z2943 121),Z4029⟩,⟨(R u114 Z929 114),(R u101 Z1996 101),Z3325,Z4137⟩⟩,⟨⟨(R u65 Z129 65),Z1218,Z2392,Z3866⟩,⟨Z488,(R u32 Z1514 32),(R u101 (R u85 Z2746 85) 101),Z3964⟩,⟨(R u110 Z707 110),Z1813,(R u121 Z3143 121),Z4048⟩,⟨Z983,Z2045,Z3509,Z4163⟩⟩,⟨⟨Z177,Z1325,Z2424,Z3904⟩,⟨Z512,(R u32 Z1562 32),Z2829,Z3985⟩,⟨(R u16 Z786 16),(R (R Z1869 u108 108) u116 116),(R (R Z3236 u59 59) u64 64),Z4084⟩,⟨(R Z1041 u116 116),(R u121 (R u106 Z2100 106) 121),Z3578,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1107 85),Z2276,Z3722⟩,⟨Z334,(R Z1393 u123 123),Z2594,Z3930⟩,⟨Z554,(R u101 (R u65 Z1704 65) 101),Z2887,Z4013⟩,⟨Z894,(R u110 (R u101 Z1940 101) 110),Z3304,Z4112⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1170 85),(R u110 (R u106 Z2368 106) 110),Z3826⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),Z2655,Z3949⟩,⟨(R (R Z616 u80 80) u108 108),Z1782,(R u58 (R u57 Z2950 57) 58),Z4033⟩,⟨Z944,Z2009,Z3335,Z4149⟩⟩,⟨⟨Z151,Z1227,Z2404,Z3881⟩,⟨(R u106 Z495 106),Z1533,(R u114 Z2790 114),Z3969⟩,⟨Z761,Z1818,Z3158,Z4053⟩,⟨Z989,Z2049,Z3515,Z4167⟩⟩,⟨⟨Z181,(R Z1337 u122 122),Z2428,Z3909⟩,⟨Z528,Z1592,Z2838,Z3991⟩,⟨(R u16 Z790 16),(R u37 Z1882 37),Z3245,Z4090⟩,⟨(R u85 Z1060 85),(R u110 (R u106 Z2148 106) 110),Z3616,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1111 85),(R u110 (R u101 Z2311 101) 110),Z3756⟩,⟨Z346,Z1428,(R (R Z2618 u49 49) u59 59),Z3936⟩,⟨Z558,(R u114 Z1750 114),(R Z2906 u116 116),Z4017⟩,⟨Z920,(R u37 Z1971 37),(R Z3314 u96 96),Z4128⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1187 32),(R u110 (R u106 Z2374 106) 110),Z3832⟩,⟨(R u65 Z446 65),(R u85 Z1493 85),Z2665,Z3956⟩,⟨Z648,Z1798,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4038⟩,⟨Z967,Z2023,Z3359,Z4153⟩⟩,⟨⟨Z160,(R u121 Z1268 121),Z2413,Z3886⟩,⟨Z499,(R Z1547 u96 96),(R u114 Z2796 114),Z3977⟩,⟨(R Z774 u80 80),(R Z1842 u44 44),(R u110 Z3200 110),Z4060⟩,⟨(R Z1014 u28 28),Z2054,Z3525,(R Z1014 u28 28)⟩⟩,⟨⟨Z185,Z1341,(R u16 Z2444 16),Z3916⟩,⟨Z534,Z1598,Z2849,Z3997⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1891 101),(R Z3259 u123 123),Z4096⟩,⟨(R u85 Z1065 85),Z2170,Z3652,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1076,(R (R Z2195 u44 44) u59 59),Z3661⟩,⟨Z285,Z1369,(R u114 Z2577 114),Z3921⟩,⟨Z544,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2856,Z4004⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z3292,Z4101⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1157 85),(R u110 (R u106 Z2356 106) 110),Z3787⟩,⟨Z402,Z1436,(R (R Z2642 u116 116) u123 123),Z3941⟩,⟨Z594,(R u106 Z1756 106),(R u121 Z2940 121),Z4024⟩,⟨Z926,(R u101 Z1987 101),Z3319,Z4134⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1200 32),Z2387,Z3862⟩,⟨Z459,(R u32 Z1511 32),(R u101 (R u85 Z2736 85) 101),Z3961⟩,⟨(R Z670 u69 69),Z1809,(R u121 Z3132 121),Z4045⟩,⟨Z980,Z2042,Z3491,Z4160⟩⟩,⟨⟨Z174,Z1288,Z2418,Z3899⟩,⟨(R u106 Z504 106),(R u32 Z1558 32),Z2811,Z3982⟩,⟨(R u32 (R u16 Z783 16) 32),(R Z1866 u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4079⟩,⟨Z1036,Z2061,Z3572,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1104 85),(R (R Z2220 u108 108) u123 123),Z3716⟩,⟨Z289,(R Z1390 u123 123),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3926⟩,⟨Z548,(R u101 (R u65 Z1692 65) 101),(R Z2881 u64 64),Z4010⟩,⟨(R u85 (R u65 Z873 65) 85),(R u110 (R u101 Z1936 101) 110),Z3298,Z4107⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1167 85),(R u110 Z2365 110),Z3816⟩,⟨Z406,(R Z1445 u96 96),Z2652,Z3945⟩,⟨(R (R Z613 u80 80) u108 108),Z1770,(R u121 Z2944 121),Z4030⟩,⟨Z930,(R u101 Z1997 101),Z3326,Z4138⟩⟩,⟨⟨(R u65 Z130 65),Z1220,Z2394,Z3868⟩,⟨(R u106 Z489 106),(R u32 Z1515 32),Z2753,Z3965⟩,⟨(R u110 Z715 110),Z1814,(R u121 Z3144 121),Z4049⟩,⟨Z984,Z2046,Z3510,Z4164⟩⟩,⟨⟨Z178,Z1328,Z2425,Z3905⟩,⟨Z518,(R u32 Z1563 32),Z2830,Z3986⟩,⟨(R u32 (R u16 Z787 16) 32),(R (R Z1870 u108 108) u116 116),(R (R Z3237 u59 59) u61 61),Z4085⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3579,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1108 85),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3724⟩,⟨Z335,Z1422,Z2613,Z3931⟩,⟨Z555,Z1712,Z2893,Z4014⟩,⟨Z895,(R u101 Z1941 101),Z3307,Z4113⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1171 85),(R u110 Z2370 110),Z3828⟩,⟨(R u65 Z440 65),(R u85 Z1487 85),Z2656,Z3951⟩,⟨(R (R Z617 u80 80) u108 108),Z1785,(R u58 (R u57 Z2953 57) 58),Z4034⟩,⟨Z945,Z2011,Z3337,Z4150⟩⟩,⟨⟨Z157,(R Z1230 u96 96),Z2409,Z3883⟩,⟨Z496,Z1543,(R u114 Z2791 114),Z3971⟩,⟨(R Z771 u80 80),Z1825,(R u110 Z3187 110),Z4055⟩,⟨(R Z1010 u28 28),Z2051,Z3519,(R Z1010 u28 28)⟩⟩,⟨⟨Z182,(R Z1338 u122 122),Z2429,Z3911⟩,⟨Z531,Z1595,Z2839,Z3992⟩,⟨(R u32 (R u16 Z791 16) 32),(R u37 (R Z1888 u5 5) 37),Z3246,Z4091⟩,⟨(R u85 Z1061 85),(R u106 Z2152 106),Z3619,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),(R u101 Z2316 101),Z3758⟩,⟨(R Z352 u69 69),Z1429,(R Z2619 u59 59),Z3937⟩,⟨Z562,(R u114 (R u106 Z1752 106) 114),(R Z2908 u116 116),Z4018⟩,⟨(R u114 Z922 114),(R u37 Z1972 37),(R Z3315 u96 96),Z4129⟩⟩,⟨⟨(R u65 Z115 65),Z1189,(R u110 Z2375 110),Z3854⟩,⟨(R u65 Z447 65),Z1496,Z2666,Z3957⟩,⟨Z656,Z1799,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4040⟩,⟨Z969,Z2028,Z3412,Z4155⟩⟩,⟨⟨Z161,(R u121 Z1271 121),Z2414,Z3895⟩,⟨(R u106 Z500 106),(R Z1550 u96 96),(R u114 Z2797 114),Z3978⟩,⟨(R Z775 u80 80),(R Z1843 u44 44),(R u110 Z3204 110),Z4061⟩,⟨(R Z1015 u28 28),Z2055,Z3563,(R Z1015 u28 28)⟩⟩,⟨⟨Z186,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3917⟩,⟨Z539,Z1599,Z2850,Z3998⟩,⟨(R u16 Z795 16),(R u101 Z1894 101),(R Z3260 u123 123),Z4097⟩,⟨(R u85 Z1066 85),Z2188,Z3654,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),(R (R Z2196 u41 41) u59 59),Z3663⟩,⟨Z286,Z1375,(R u114 Z2586 114),Z3922⟩,⟨Z545,Z1659,Z2858,Z4006⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z3293,Z4102⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1158 85),(R u110 Z2359 110),Z3789⟩,⟨(R Z403 u80 80),Z1440,(R (R Z2644 u116 116) u123 123),Z3942⟩,⟨Z599,(R u114 Z1757 114),(R u121 Z2941 121),Z4025⟩,⟨(R u114 Z927 114),(R u101 Z1988 101),Z3321,Z4135⟩⟩,⟨⟨(R u65 Z127 65),Z1201,Z2388,Z3863⟩,⟨(R Z481 u42 42),(R u32 Z1512 32),(R u101 (R u85 Z2742 85) 101),Z3962⟩,⟨Z671,Z1810,(R u121 Z3137 121),Z4046⟩,⟨Z981,Z2043,Z3506,Z4161⟩⟩,⟨⟨Z175,(R (R Z1309 u25 25) u28 28),Z2420,Z3901⟩,⟨(R u106 Z505 106),(R u32 Z1559 32),Z2814,Z3983⟩,⟨(R u16 Z784 16),(R Z1867 u116 116),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4080⟩,⟨(R Z1037 u116 116),(R u121 (R u106 Z2093 106) 121),Z3575,(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1105 85),(R (R Z2221 u108 108) u123 123),Z3719⟩,⟨(R Z298 u69 69),(R Z1391 u123 123),(R (R u114 Z2592 114) u122 122),Z3927⟩,⟨Z550,(R u101 (R u65 Z1698 65) 101),(R Z2884 u64 64),Z4011⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z3301,Z4110⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1168 85),(R u110 (R u106 Z2366 106) 110),Z3820⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2653,Z3947⟩,⟨(R (R Z614 u80 80) u108 108),Z1773,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4031⟩,⟨Z936,(R u101 Z1998 101),Z3328,Z4139⟩⟩,⟨⟨Z139,Z1221,Z2399,Z3875⟩,⟨Z491,(R u32 Z1516 32),Z2767,Z3967⟩,⟨(R u110 Z717 110),Z1815,(R u121 Z3150 121),Z4051⟩,⟨Z985,Z2047,Z3512,Z4165⟩⟩,⟨⟨Z179,Z1331,Z2426,Z3906⟩,⟨Z519,Z1572,Z2832,Z3989⟩,⟨(R u16 Z788 16),(R u37 Z1878 37),Z3239,Z4086⟩,⟨(R u21 Z1049 21),(R u121 Z2106 121),Z3613,(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),(R u110 (R u101 Z2304 101) 110),Z3737⟩,⟨Z343,Z1423,(R (R Z2615 u49 49) u59 59),Z3933⟩,⟨Z556,(R (R Z1737 u42 42) u50 50),Z2899,Z4015⟩,⟨Z897,Z1958,(R Z3312 u96 96),Z4124⟩⟩,⟨⟨Z87,Z1180,(R u110 (R u106 Z2372 106) 110),Z3829⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2657,Z3952⟩,⟨Z645,Z1796,Z3052,Z4036⟩,⟨Z954,Z2017,Z3339,Z4151⟩⟩,⟨⟨Z158,(R Z1232 u96 96),Z2411,Z3884⟩,⟨Z497,Z1544,(R u114 Z2792 114),Z3972⟩,⟨(R Z772 u80 80),(R Z1839 u44 44),Z3188,Z4056⟩,⟨(R Z1011 u28 28),Z2052,Z3521,(R Z1011 u28 28)⟩⟩,⟨⟨Z183,(R Z1339 u122 122),Z2432,Z3914⟩,⟨Z532,Z1596,Z2840,Z3993⟩,⟨(R u16 Z792 16),(R u101 Z1889 101),Z3252,Z4092⟩,⟨(R u85 Z1062 85),(R u110 (R u106 Z2161 106) 110),Z3620,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1129,(R u101 Z2317 101),Z3762⟩,⟨Z386,Z1430,Z2636,Z3938⟩,⟨Z565,(R u106 Z1753 106),(R Z2910 u116 116),Z4020⟩,⟨Z923,Z1983,(R Z3316 u96 96),Z4130⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1191 32),(R u110 Z2379 110),Z3858⟩,⟨(R u65 Z449 65),Z1500,Z2667,Z3958⟩,⟨Z657,Z1800,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4041⟩,⟨Z970,Z2029,Z3424,Z4157⟩⟩,⟨⟨Z163,(R u121 Z1274 121),Z2415,Z3896⟩,⟨(R u106 Z501 106),Z1553,(R u114 Z2798 114),Z3979⟩,⟨(R u32 (R u16 Z780 16) 32),(R Z1844 u44 44),(R Z3206 u122 122),Z4062⟩,⟨Z1020,Z2056,Z3564,Z1020⟩⟩,⟨⟨Z187,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u110 Z2475 110),Z3918⟩,⟨Z541,(R Z1601 u96 96),Z2851,Z3999⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1895 101),(R Z3262 u123 123),Z4098⟩,⟨(R u85 Z1068 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3656,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),(R (R Z2217 u108 108) u123 123),Z3668⟩,⟨Z287,Z1384,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3923⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),Z2859,Z4008⟩,⟨(R u85 (R u65 Z862 65) 85),(R u110 (R u101 Z1933 101) 110),Z3295,Z4104⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),(R u110 (R u106 Z2361 106) 110),Z3791⟩,⟨(R Z404 u80 80),(R Z1441 u96 96),(R (R Z2645 u116 116) u123 123),Z3943⟩,⟨Z605,(R u114 (R u106 Z1758 106) 114),(R u121 Z2942 121),Z4027⟩,⟨(R u114 Z928 114),(R u101 Z1995 101),Z3322,Z4136⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2389,Z3864⟩,⟨Z486,(R u32 Z1513 32),(R u101 (R u85 Z2745 85) 101),Z3963⟩,⟨(R u16 Z674 16),Z1811,(R u121 Z3138 121),Z4047⟩,⟨Z982,Z2044,Z3508,Z4162⟩⟩,⟨⟨Z176,Z1316,Z2421,Z3902⟩,⟨Z506,(R u32 Z1560 32),Z2815,Z3984⟩,⟨(R u32 (R u16 Z785 16) 32),(R (R Z1868 u108 108) u116 116),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4083⟩,⟨(R Z1039 u116 116),(R u121 (R u106 Z2096 106) 121),Z3577,(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),(R Z2222 u123 123),Z3721⟩,⟨Z331,(R Z1392 u123 123),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3928⟩,⟨Z551,(R u101 (R u65 Z1703 65) 101),(R Z2885 u64 64),Z4012⟩,⟨Z883,(R u110 (R u101 Z1939 101) 110),Z3302,Z4111⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1169 85),(R u110 (R u106 Z2367 106) 110),Z3825⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2654,Z3948⟩,⟨(R Z615 u108 108),Z1774,(R u58 (R u57 Z2947 57) 58),Z4032⟩,⟨Z941,(R u101 Z2000 101),Z3333,Z4140⟩⟩,⟨⟨Z141,Z1224,Z2401,Z3880⟩,⟨(R u106 Z492 106),Z1532,(R Z2778 u50 50),Z3968⟩,⟨(R Z718 u80 80),Z1817,Z3155,Z4052⟩,⟨Z988,Z2048,Z3514,Z4166⟩⟩,⟨⟨Z180,(R Z1336 u122 122),Z2427,Z3908⟩,⟨Z522,Z1591,Z2837,Z3990⟩,⟨(R u32 (R u16 Z789 16) 32),(R u37 Z1879 37),Z3241,Z4089⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),Z3614,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1110 85),(R u110 (R u101 Z2310 101) 110),Z3752⟩,⟨Z344,Z1424,(R (R Z2616 u49 49) u59 59),Z3935⟩,⟨Z557,(R u106 Z1749 106),Z2900,Z4016⟩,⟨(R Z906 u50 50),(R u37 Z1960 37),(R Z3313 u96 96),Z4126⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u110 (R u106 Z2373 106) 110),Z3830⟩,⟨(R u65 Z443 65),(R u85 Z1490 85),Z2664,Z3954⟩,⟨Z647,Z1797,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4037⟩,⟨Z962,Z2022,Z3351,Z4152⟩⟩,⟨⟨Z159,(R u121 Z1265 121),Z2412,Z3885⟩,⟨(R u106 Z498 106),Z1545,Z2794,Z3974⟩,⟨(R Z773 u80 80),(R Z1840 u44 44),(R u110 Z3198 110),Z4058⟩,⟨(R Z1013 u28 28),Z2053,Z3524,(R Z1013 u28 28)⟩⟩,⟨⟨Z184,(R Z1340 u122 122),Z2435,Z3915⟩,⟨Z533,Z1597,Z2841,Z3994⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1890 101),(R Z3258 u123 123),Z4095⟩,⟨(R u85 Z1064 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3632,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1144 21),(R u101 Z2320 101),Z3763⟩,⟨(R Z400 u80 80),Z1434,Z2639,Z3939⟩,⟨(R (R Z589 u28 28) u44 44),(R u114 Z1754 114),(R Z2911 u116 116),Z4021⟩,⟨(R u114 Z924 114),(R u101 Z1985 101),Z3317,Z4131⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1193 32),Z2382,Z3860⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),(R u37 (R u21 Z2710 21) 37),Z3959⟩,⟨(R Z666 u69 69),Z1801,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4043⟩,⟨Z971,Z2030,Z3428,Z4158⟩⟩,⟨⟨Z172,(R u121 Z1277 121),Z2416,Z3897⟩,⟨Z502,(R u32 Z1554 32),Z2803,Z3980⟩,⟨(R u16 Z781 16),Z1851,Z3211,Z4063⟩,⟨Z1023,Z2057,Z3568,Z1023⟩⟩,⟨⟨Z188,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2486 u80 80) u108 108),Z3919⟩,⟨Z542,(R Z1603 u96 96),Z2852,Z4000⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1898 101),(R Z3263 u123 123),Z4099⟩,⟨(R u85 Z1069 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3658,(R u85 Z1069 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
