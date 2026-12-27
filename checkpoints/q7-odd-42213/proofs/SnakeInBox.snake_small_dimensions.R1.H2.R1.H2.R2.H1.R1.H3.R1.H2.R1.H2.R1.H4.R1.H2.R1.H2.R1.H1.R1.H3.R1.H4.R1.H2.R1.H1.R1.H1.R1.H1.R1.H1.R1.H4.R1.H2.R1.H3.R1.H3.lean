import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2693661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940039198) (lf 57349) (lf 57349)) (lf 123705863954577) (lf 13960265924) (lf 1007723)) (node (node (lf 10268778629) (lf 14362894422) (lf 10268778629) (lf 10268778629)) (lf 1925293) (lf 53331750412305) (lf 2023635)) (node (lf 83418980840616371454885892) (lf 3959857203) (lf 14967070931) (lf 3326211)) (node (lf 120409073901723) (lf 139100905971885) (lf 1008928926708908190) (lf 3309923))) (node (node (node (lf 1409359877) (lf 12080021539) (lf 1409359877) (lf 1409359877)) (lf 1466531) (lf 1794255) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 126458065109076) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 15101206673) (lf 16577773782)) (node (lf 7822230218758660702340) (lf 103915996881045) (lf 68725718556749) (lf 3211553)) (node (lf 121506572230805) (lf 1548449) (lf 1153045214564843680) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 1335403) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 14027432077) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449600047) (lf 1744981) (lf 68727664771132)) (node (lf 84023517438318590189256710) (lf 8254890043) (lf 139103322218653) (lf 3211569)) (node (lf 52231030431767) (lf 55531042086981) (lf 1099008066820260004) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 131952670539816) (lf 11208417415) (lf 11208417415)) (lf 1035923583015338118) (lf 6375989263) (lf 1085498367919390896)) (node (lf 15944596496403) (lf 97318524493969) (lf 51682885550102) (lf 8188182622)) (node (lf 13745371906056) (lf 68723570810909) (lf 6510338079) (lf 3293515)) (node (lf 53328528793625) (lf 56630687883271) (lf 1108012517094375590) (lf 86871887822876)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087522846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805813393) (lf 13960265864) (lf 1941613)) (node (node (lf 11342651529) (lf 15302418532) (lf 11342651529) (lf 11342651529)) (lf 1532067) (lf 12396716465226540220432) (lf 2056371)) (node (lf 117108525670547) (lf 12550840499) (lf 9224371956933029675162) (lf 3244301)) (node (lf 981886983952621714) (lf 516155) (lf 53332690051105) (lf 3178861))) (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 96217938911367) (lf 138552693194836) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 1728595) (lf 8389615675)) (node (lf 47830433718291) (lf 4161159206) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 121508719730837) (lf 2105505) (lf 106993846205060452603936802) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 16912449571) (lf 2617319431) (lf 2617319431)) (lf 3154452519) (lf 15906611405) (lf 1080995317913600174)) (node (node (lf 1204243) (lf 15772450916) (lf 1204243) (lf 1204243)) (lf 11879702671) (lf 50583239688212) (lf 141304224653501)) (node (lf 118208171548823) (lf 12685107379) (lf 139103053652125) (lf 3309885)) (node (lf 122606218076311) (lf 14295867589) (lf 1099008066820014244) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 14966989007) (lf 1007699)) (node (lf 46732801122323) (lf 132503030849681) (lf 1108007568553951382) (lf 141304224686305)) (node (lf 10805780629) (lf 12685107381) (lf 6376054815) (lf 3162451)) (node (lf 53328528777233) (lf 13893165191) (lf 6913040425) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 125354929586206) (lf 1597573) (lf 1597573)) (lf 15100813457) (lf 745551) (lf 68726792429645)) (node (node (lf 95118293082253) (lf 1597547) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 132506252353743) (lf 9224480056518695862450)) (node (lf 117108257235077) (lf 1482805) (lf 53332555816989) (lf 3211543)) (node (lf 51129505521685) (lf 4228243487) (lf 53332622835744) (lf 3211631))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 88255274378863047984037892) (lf 7315529805) (lf 1957999)) (node (node (lf 1187857) (lf 14362173526) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 6107619411) (lf 16980598971)) (node (lf 1677910023) (lf 1482921) (lf 139103053766869) (lf 3309863)) (node (lf 8117414157133615939724) (lf 581699) (lf 59930162520133) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 13087604776) (lf 4765048839) (lf 4765048839)) (lf 6912598055) (lf 1695823) (lf 62129856946257)) (node (node (lf 3025491222364862709779) (lf 15772467302) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452263) (lf 1098999269653364884) (lf 9445872513900345000124)) (node (lf 711652314142883974) (lf 16845856923) (lf 9298154428528259072156) (lf 3293509)) (node (lf 8191075032088930599054) (lf 14295801989) (lf 6912794663) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 11342749833) (lf 16040714439) (lf 67076786634802)) (node (lf 29138736029701) (lf 16174686381) (lf 1794139) (lf 141304157569248)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 123710025195679) (lf 3178845)) (node (lf 88521357631641) (lf 127008023109831) (lf 925797) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 417827) (lf 1679555) (lf 132507057823949)) (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 16174948557) (lf 16443547861)) (node (lf 117110136348821) (lf 29140413874196) (lf 53332555767837) (lf 3277083)) (node (lf 88521223397525) (lf 1564849) (lf 1153045214564942032) (lf 3252619))) (node (node (node (lf 11074117765) (lf 15302156388) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 7315496973) (lf 7449927759)) (node (node (lf 2951695242168969052172) (lf 125359358771296) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4228243495) (lf 14698586323) (lf 68727731888189)) (node (lf 5838659603) (lf 12080971928) (lf 139103322218709) (lf 3260715)) (node (lf 34636831121435) (lf 1630403) (lf 6778560549) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 125355600674856) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 6375989319) (lf 132507192107185)) (node (node (lf 10403111059) (lf 16108052592) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 1761367) (lf 8255299679)) (node (lf 1253401) (lf 68723570860085) (lf 6510338139) (lf 3162443)) (node (lf 1318945) (lf 125908377182341) (lf 495452590436827174) (lf 10201423896))) (node (node (node (lf 9731907719) (lf 138550545711156) (lf 9731907719) (lf 9731907719)) (lf 10994736881380318609442) (lf 16040714383) (lf 2007251)) (node (lf 46731190509573) (lf 16174686353) (lf 4501428942933745877018) (lf 3227907)) (node (lf 120407194837147) (lf 12684992669) (lf 122610245099679) (lf 3293535)) (node (lf 88521357598865) (lf 8486466157489704943750) (lf 1925227) (lf 10469859356))))) (node (node (node (node (node (lf 155653) (lf 92369580261406) (lf 155653) (lf 155653)) (lf 15100813471) (lf 114362498449544) (lf 1941739)) (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (lf 1433763) (lf 62128917192781) (lf 2023603)) (node (lf 86321931657363) (lf 3557187603) (lf 14967070875) (lf 3350935)) (node (lf 837756402579759250) (lf 139100905971869) (lf 1008928926440472734) (lf 3342691))) (node (node (node (lf 2483101701) (lf 12080930868) (lf 2483101701) (lf 2483101701)) (lf 1859747) (lf 1925327) (lf 139104127590605)) (node (node (lf 96217938927759) (lf 14227955796) (lf 96217938927759) (lf 96217938927759)) (lf 12684992677) (lf 16174948497) (lf 2056315)) (node (lf 1237015) (lf 9002857884217955877012) (lf 68725718556701) (lf 3293473)) (node (lf 103914386186381) (lf 2105533) (lf 1153045214430625952) (lf 86871082516496))) (node (node (node (lf 7231862348606289805445) (lf 1925283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526037914533249156) (lf 14832738501) (lf 132507191861423)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4058562945784431820814) (lf 50583239802948) (lf 563017030879117372)) (node (lf 87421443301523) (lf 4228341787) (lf 139103053717709) (lf 3178813)) (node (lf 3468267126628559306774) (lf 46734412128261) (lf 1062975421309026468) (lf 10200834072))) (node (node (node (lf 13355901063) (lf 138549740404776) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 7449731087) (lf 9445818464107209818288)) (node (lf 29138736029715) (lf 132503030849705) (lf 423386199232135190) (lf 8188182590)) (node (lf 17593863946248) (lf 68723570745373) (lf 6376087639) (lf 3342667)) (node (lf 53328528793617) (lf 12027736546106338197510) (lf 1108016365720617126) (lf 10469269532)))) (node (node (node (node (lf 1106053) (lf 116558836432926) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 13960249480) (lf 68727060930661)) (node (node (lf 6198790635083801870468) (lf 15435874371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925307) (lf 15101206735) (lf 1859795)) (node (lf 117110136283283) (lf 12148170899) (lf 1810525) (lf 3293455)) (node (lf 1286173) (lf 4228341791) (lf 53332555735073) (lf 3244397))) (node (node (node (lf 4630683653) (lf 14227767331) (lf 4630683653) (lf 4630683653)) (lf 55528894308389) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 113810124955783) (lf 123159664394326) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 5839167571) (lf 1007707)) (node (lf 17044108140551) (lf 4161159190) (lf 123709890978005) (lf 3162407)) (node (lf 6936696433977169445004) (lf 1153025970829394080) (lf 15504023779) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (lf 2751782919) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 121510330671253) (lf 139104127525053)) (node (lf 118207768879239) (lf 12685107355) (lf 9298167940976811344076) (lf 3350935)) (node (lf 122606218076303) (lf 15369609413) (lf 1892455) (lf 10201096216))) (node (node (node (lf 13745036271623) (lf 117659824472116) (lf 13745036271623) (lf 13745036271623)) (lf 216195324652584968) (lf 16040730831) (lf 1007667)) (node (lf 15944596496389) (lf 11879686313) (lf 1108003719927611542) (lf 17249050865)) (node (lf 720660063086346376) (lf 12685107357) (lf 6375989279) (lf 3227987)) (node (lf 53328528744465) (lf 15503909063) (lf 925799) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 876635) (lf 68726792429613)) (node (node (lf 112710479126669) (lf 16107044931) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 123709085573265) (lf 16980549861)) (node (lf 117110136316053) (lf 33538661720085) (lf 68725718605909) (lf 3277079)) (node (lf 51131384602653) (lf 12819325087) (lf 53332488618016) (lf 3244399))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 6241755205) (lf 7584211047)) (node (node (lf 44531361882121) (lf 15772336214) (lf 44531361882121) (lf 44531361882121)) (lf 3288719399) (lf 5839151123) (lf 16846119099)) (node (lf 47830433718279) (lf 1482905) (lf 121510733455517) (lf 3162411)) (node (lf 8117414155484147122316) (lf 680003) (lf 59930162520101) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 116559507521576) (lf 9597689991) (lf 9597689991)) (lf 6912532487) (lf 5436465223) (lf 62129856946225)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 1098995421161226388) (lf 9445872513899808129212)) (node (lf 963857191877664914) (lf 9224227824150620029082) (lf 9298167940976408625308) (lf 3211591)) (node (lf 8191210140627843104918) (lf 15369543813) (lf 61029808365607) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 12080472116) (lf 22541666230281) (lf 22541666230281)) (lf 11879653513) (lf 13893165199) (lf 2023669)) (node (lf 46730922074117) (lf 11879653521) (lf 6376104027) (lf 3162371)) (node (lf 10404369013426501156891) (lf 12685058221) (lf 123710025162959) (lf 3277149)) (node (lf 88521357631633) (lf 118211393151111) (lf 827433) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (lf 811043) (lf 1794253) (lf 132507057823917)) (node (node (lf 918828891648401540) (lf 117661971955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 132506252353741) (lf 16443547829)) (node (lf 117110136283269) (lf 270245118056103956) (lf 68725987057741) (lf 3293467)) (node (lf 103914654638235) (lf 2105535) (lf 1013431976714698912) (lf 3187075))) (node (node (node (lf 13221601413) (lf 15435874339) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 14027432133) (lf 7449927727)) (node (node (lf 114908697059469) (lf 126458870415456) (lf 114908697059469) (lf 114908697059469)) (lf 3154436111) (lf 14295916691) (lf 68726792364093)) (node (lf 2080563207) (lf 1531963) (lf 123709890928797) (lf 3309867)) (node (lf 52229017165847) (lf 1728707) (lf 59930162274341) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 126455112319016) (lf 10134610055) (lf 10134610055)) (lf 127004935774343) (lf 7449731143) (lf 132507057660081)) (node (node (lf 14161240211) (lf 16912449643) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 51682885648454) (lf 8255299647)) (node (lf 18143619768341) (lf 68723570860061) (lf 6510338135) (lf 3195211)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 1108016365720846534) (lf 15771828248))) (node (node (node (lf 10268778631) (lf 14227767363) (lf 10268778631) (lf 10268778631)) (lf 1433773) (lf 8781650092566125265038) (lf 2007219)) (node (lf 46732801187861) (lf 8855234388183685070992) (lf 14967087323) (lf 3252619)) (node (lf 120407060603027) (lf 16980091053) (lf 122609976598687) (lf 3318163)) (node (lf 10805829785) (lf 14027382981) (lf 893035) (lf 131951865233436))))) (node (node (node (node (node (lf 548869) (lf 98966650126366) (lf 548869) (lf 548869)) (lf 10805813401) (lf 114362498449544) (lf 1958123)) (node (node (lf 10268844169) (lf 15033983072) (lf 10268844169) (lf 10268844169)) (lf 1532079) (lf 53331750395921) (lf 2056419)) (node (lf 117108257235091) (lf 483379) (lf 14698569883) (lf 3178761)) (node (lf 981871590655615122) (lf 139100905906333) (lf 1004422578034032798) (lf 3211625))) (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 1794243) (lf 139104127590573)) (node (node (lf 113810124972175) (lf 15772319828) (lf 113810124972175) (lf 113810124972175)) (lf 11611185293) (lf 132506252353681) (lf 1024123)) (node (lf 17044108140563) (lf 4228276263) (lf 68725718491165) (lf 3178789)) (node (lf 103914386137229) (lf 12685025441) (lf 1859683) (lf 10939924496))) (node (node (node (lf 1105927) (lf 16107044899) (lf 1105927) (lf 1105927)) (lf 8412526040113556504708) (lf 15906480325) (lf 131407143362735)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 50583239802900) (lf 68726725247036)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 121510330736797) (lf 3244349)) (node (lf 88521357615255) (lf 55531042021381) (lf 1099004218327990436) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (lf 22542605918217) (lf 4058707078566841466894) (lf 1153054011731607728)) (node (lf 46730922074131) (lf 11879702673) (lf 1108007568553951430) (lf 8188051518)) (node (lf 17593863929864) (lf 11658617006051033448476) (lf 6376087583) (lf 3178833)) (node (lf 18143888220177) (lf 14430101703) (lf 9076870067985174806694) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 117658348077086) (lf 1204357) (lf 1204357)) (lf 15100813469) (lf 630851) (lf 68727060930637)) (node (node (lf 9887797121270329483268) (lf 15436636262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430754) (lf 16174948559) (lf 1859763)) (node (lf 86321931657349) (lf 12550824083) (lf 53332555817045) (lf 3178773)) (node (lf 33537319477275) (lf 516143) (lf 53332622934096) (lf 3309933))) (node (node (node (lf 4630814725) (lf 14228414548) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 113811198828687) (lf 125358687682646) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 6107603027) (lf 1007675)) (node (lf 2080579607) (lf 3355754518) (lf 139103322218715) (lf 3211559)) (node (lf 8117288054694580748428) (lf 1597507) (lf 8634112179769926238370) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 98967321215016) (lf 2617434119) (lf 2617434119)) (lf 6912548903) (lf 15906480269) (lf 1974385)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 1098999269653364932) (lf 9445872513900345131228)) (node (lf 118208171532435) (lf 16845873339) (lf 9298167940976811344028) (lf 3178821)) (node (lf 122606218043535) (lf 13758931077) (lf 7449927751) (lf 13087473688))) (node (node (node (lf 22541666164743) (lf 123157382692916) (lf 22541666164743) (lf 22541666164743)) (lf 11879653541) (lf 14027448463) (lf 811091)) (node (lf 29139004497941) (lf 132503030833321) (lf 1108007568553853078) (lf 17249050849)) (node (lf 1269787) (lf 16980091067) (lf 105784551419033653416149022) (lf 3277139)) (node (lf 10625473221738958618640) (lf 14430036103) (lf 7584145449) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 10604077086) (lf 1335431) (lf 1335431)) (lf 303139) (lf 12175328519692063703106) (lf 110016382146554406048989228)) (node (node (lf 95118293049477) (lf 16107724912) (lf 95118293049477) (lf 95118293049477)) (lf 4094009381) (lf 132505178595473) (lf 16980549845)) (node (lf 99516339626117) (lf 32988906012708) (lf 53332555767885) (lf 3326231)) (node (lf 2213753419977885646860) (lf 12819226783) (lf 123710025212113) (lf 3285391))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 7315497029) (lf 7584211023)) (node (node (lf 2951623176328392572936) (lf 131955757547606) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228259887) (lf 102157552558725185994768402) (lf 2072701)) (node (lf 5838675991) (lf 12148088985) (lf 139103053766813) (lf 3195179)) (node (lf 8117414157133615890572) (lf 811075) (lf 7315693637) (lf 125353990062096))) (node (node (node (lf 10134560903) (lf 117659019165736) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 6376005711) (lf 508967238280806448)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (lf 963853893275631750) (lf 1548349) (lf 1826911) (lf 3227975)) (node (lf 8191210140627843104910) (lf 125908377247941) (lf 56631493189671) (lf 125354526933016))) (node (node (node (lf 9740061023700435124228) (lf 15772057652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 792726454291169416) (lf 16040845519) (lf 2056437)) (node (lf 46732801155093) (lf 16174686377) (lf 6241869907) (lf 3187075)) (node (lf 87421711769747) (lf 12685058205) (lf 123710025162911) (lf 3211615)) (node (lf 10805829789) (lf 127007486173319) (lf 925737) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 11274616867) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351843) (lf 1925325) (lf 139104396091597)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 132505178579089) (lf 16443416757)) (node (lf 6641530511650192507012) (lf 32988905898004) (lf 53332555702301) (lf 3326235)) (node (lf 86322065875085) (lf 17248542897) (lf 1153045214564941984) (lf 3219847))) (node (node (node (lf 11074183301) (lf 15436374118) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 114908697059465) (lf 15033262176) (lf 114908697059465) (lf 114908697059465)) (lf 7449468967) (lf 14698602707) (lf 68727664902236)) (node (lf 5838725143) (lf 4228358203) (lf 139103322218701) (lf 3326251)) (node (lf 52231030448159) (lf 1859779) (lf 486444291670442020) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 11275165736) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 5302181903) (lf 1153054011731837136)) (node (node (lf 7748434236364146507923) (lf 16913358972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11216124826914795126824) (lf 51682885648406) (lf 8255168575)) (node (lf 144128933447761928) (lf 33538661785629) (lf 53332690001951) (lf 3244363)) (node (lf 53328528793629) (lf 1630279) (lf 1108016365720846502) (lf 131951596797976))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 1417379) (lf 1712209) (lf 2056439)) (node (lf 46732801122309) (lf 1466419) (lf 14832853203) (lf 3260675)) (node (lf 102815008776339) (lf 16980091037) (lf 1008928926708973774) (lf 3162467)) (node (lf 123705863954585) (lf 14027382921) (lf 909419) (lf 138548935098396))))) (node (node (node (node (node (lf 155655) (lf 10603749406) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 13289160840) (lf 1925347)) (node (node (lf 11342585993) (lf 15301640259) (lf 11342585993) (lf 11342585993)) (lf 1925295) (lf 62128917192721) (lf 2056403)) (node (lf 99516339626131) (lf 417811) (lf 16846119067) (lf 3326217)) (node (lf 981886983818403986) (lf 1564735) (lf 1843297) (lf 3228009))) (node (node (node (lf 2483134469) (lf 1335363) (lf 2483134469) (lf 2483134469)) (lf 29140078370853) (lf 1925339) (lf 130307497500845)) (node (node (lf 113811198713999) (lf 131955623329876) (lf 113811198713999) (lf 113811198713999)) (lf 15906218149) (lf 8855446076609906966672) (lf 8389615707)) (node (lf 1677910035) (lf 4228276247) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 121506572181645) (lf 2105521) (lf 6913040483) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 16107462768) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 13758931085) (lf 1080995317913796814)) (node (node (lf 7674638256168252833928) (lf 15301697636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 46734747664404) (lf 141304224653533)) (node (lf 87421443301511) (lf 12819341499) (lf 139103053717661) (lf 3277117)) (node (lf 122606352326811) (lf 11953940561512599404548) (lf 9003074083391570215076) (lf 92369177608216))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2751782949) (lf 14027448519) (lf 1153054011597390000)) (node (lf 29139004465171) (lf 16174686383) (lf 999917328870719638) (lf 7382745150)) (node (lf 88520954912905) (lf 11658900734477227884572) (lf 6376054863) (lf 3211601)) (node (lf 53328528777241) (lf 15503843527) (lf 843877) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 123155906297886) (lf 1335429) (lf 1335429)) (lf 15100813465) (lf 745549) (lf 68727060930605)) (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 14027448465) (lf 1728691)) (node (lf 117108525703317) (lf 837768498751226002) (lf 68725987057755) (lf 3277077)) (node (lf 33537319477269) (lf 516127) (lf 53332622934048) (lf 3342701))) (node (node (node (lf 9463472261) (lf 14362001443) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 5704933395) (lf 16980599003)) (node (lf 47830836387863) (lf 4161060886) (lf 123709890977949) (lf 3227943)) (node (lf 8117414157133615939732) (lf 565315) (lf 1876069) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 11274838056) (lf 4764917767) (lf 4764917767)) (lf 3154436103) (lf 8707854109071898083468) (lf 7584211053)) (node (node (lf 5570207763) (lf 15435915366) (lf 5570207763) (lf 5570207763)) (lf 11745419407) (lf 990909030104334484) (lf 9445872513900345131196)) (node (lf 118208171532423) (lf 12819325083) (lf 9298167940976811278492) (lf 3227973)) (node (lf 7010483411371519295630) (lf 15369674949) (lf 7449927719) (lf 116558433779736))) (node (node (node (lf 13745036271621) (lf 125356405981236) (lf 13745036271621) (lf 13745036271621)) (lf 97318121808009) (lf 14966972615) (lf 679987)) (node (lf 46731190542357) (lf 11879686289) (lf 9076798001593970114710) (lf 17248952545)) (node (lf 10404224882845128286226) (lf 139100906021045) (lf 123710025195735) (lf 3293523)) (node (lf 10625756950164884652048) (lf 15503777927) (lf 843817) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 15771877406) (lf 1597575) (lf 1597575)) (lf 319523) (lf 1695949) (lf 139104396091621)) (node (node (lf 112710479093893) (lf 16912449603) (lf 112710479093893) (lf 112710479093893)) (lf 7315234853) (lf 15101206733) (lf 16980549813)) (node (lf 117108525670533) (lf 32988906012692) (lf 68725987057749) (lf 3244315)) (node (lf 3394345040695296950284) (lf 105015844126878) (lf 123710025212065) (lf 3342703))) (node (node (node (lf 10000375941) (lf 15301640227) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 7315628109) (lf 7584210991)) (node (node (lf 2951695233922430500872) (lf 138552827412566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7449485359) (lf 14430150867) (lf 68727732019293)) (node (lf 2080563219) (lf 1384601) (lf 123709890928845) (lf 3244331)) (node (lf 1302559) (lf 1614019) (lf 7315693605) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 7449747535) (lf 141303419363565)) (node (node (lf 12013707411) (lf 16107044971) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 1098999269653250196) (lf 9445872510601273245884)) (node (lf 963857191877664902) (lf 33539064504349) (lf 53332690034775) (lf 3342663)) (node (lf 8191210140627843072142) (lf 117111747289221) (lf 61029808136231) (lf 126454038577176))) (node (node (node (lf 84122371432583) (lf 131953475846196) (lf 84122371432583) (lf 84122371432583)) (lf 483375) (lf 14966972559) (lf 2007267)) (node (lf 29139004465157) (lf 132503030800529) (lf 6376087635) (lf 3195139)) (node (lf 102815008792731) (lf 16980091061) (lf 123710025097375) (lf 3244383)) (node (lf 123705863954589) (lf 127008023044231) (lf 1621357445350457384) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (lf 1368227) (lf 1695939) (lf 139104396091565)) (node (node (lf 9961593105864873598982) (lf 125358553464916) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686285) (lf 16175079633) (lf 16577781975)) (node (lf 7822122132367603810436) (lf 12148056213) (lf 68725987057693) (lf 3178785)) (node (lf 103914386186389) (lf 1548465) (lf 9445746397716005126304) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 1925155) (lf 13221666949) (lf 13221666949)) (lf 6641602578041397330052) (lf 15906513101) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 15772418144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243471) (lf 14430134419) (lf 68727664902204)) (node (lf 5838659591) (lf 4094124083) (lf 123709890863261) (lf 3178801)) (node (lf 52228882882575) (lf 1613893) (lf 1099008066820260036) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 15771959336) (lf 13355835527) (lf 13355835527)) (lf 783718705347707014) (lf 7449862223) (lf 1153054011731837104)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 47834259308566) (lf 7449862207)) (node (lf 17593863946260) (lf 68723570810925) (lf 6510338127) (lf 3260747)) (node (lf 18144022437905) (lf 56630687948871) (lf 1071983720075411622) (lf 138548666662936))) (node (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 1532077) (lf 62128917192783) (lf 2023651)) (node (lf 83418980732527781374738436) (lf 434227) (lf 14832853147) (lf 3293443)) (node (lf 120407194820755) (lf 103915996946589) (lf 1008928926708973726) (lf 3195235)) (node (lf 10805829777) (lf 14027366537) (lf 876643) (lf 10603487262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe3c470c6a50dc9 0x239625584dc91c7 0x239e35e86690985 0x1b4a474c6690dc9) (w 0x1382369c6d70cea 0x3d418b46d78aba 0x3d40af48eb85fe 0x23be2b088e291db)) (q (w 0x170e2e186770b91 0x9e41c682490651 0x1bec39287370462 0x2437986f90dea) (w 0xb5e16b80ae8b93 0x60a478c13502bd 0x6220ccc19901aa 0x23ce0d681b50696))) (q (q (w 0x133a47ac66f09b9 0x1342267c4d70cf2 0x1a5436684d78d0e 0x23e617f832a91ef) (w 0x12ac26248fb827a 0x23fe138832291fb 0x24060ba81070355 0x1372481c13d09bd)) (q (w 0x2416255813d0ad2 0x139e273868109d9 0x134a276c57307ca 0x242608d890787a2) (w 0x1b5a485c0ed062d 0x185c43746d7825e 0x227a486c87710f2 0x243e45388a90c2e)))) (q (q (q (w 0x206a488c67d0d99 0xa32489c8c30406 0x1d6a48ac393072a 0x7ec40749178f3a) (w 0x127c2cc4919841e 0x247625584da9237 0x178248fc6170b7d 0xfac275492187d6)) (q (w 0x249635286e09247 0x19a4370492788c6 0x1f1a495c4db1253 0x1332496c3330662) (w 0x2324146492f8792 0x8ce10e8233046e 0x22e2498c3ed09cd 0x127c20449338bce))) (q (q (w 0x24de10287e0926b 0xa3249cc1f1039d 0xcdc3f342eb85d6 0x24f619b88029277) (w 0xca249fc2ff0631 0x133a15dc2bf0576 0x7c40e849418792 0x251624f85a29287)) (q (w 0x21324a3c6170da5 0x1d824a4c333066e 0x9e420a873b0ef6 0x1174231892a9297) (w 0x1a5c1bb86d088bb 0x142c1aa86d088c7 0x1cf20cac197032a 0x13aa0cbc2790e06))))) (q (q (q (q (w 0x12dc268473d8cf2 0xe0c34b86d09257 0x253e1ee84da929b 0x5aa4a8c6b10519) (w 0x18cc373495383e2 0x151c34a84d092ab 0x101c21d840892af 0x1c56381871492b3)) (q (w 0x256e2a4861d0da5 0x1f524aec3ed09d5 0x1f7a4afc7dd0be2 0x83c43649618a2e) (w 0x2596107889c92c7 0x259e10381f1101d 0x24c24b4c4ab098d 0x15d4273496b8ade))) (q (q (w 0x25be35586e492db 0x14224b8c66b0dc9 0x185c32f49738d5e 0x25de33784c692eb) (w 0x253239dc73b04f1 0x11c432549798a82 0x25f62f587dc92f7 0x11bc27d84430851)) (q (w 0x19924bfc5a10b46 0x199a4c0c49f05ea 0x13724c1c61f05da 0x202400e498591d2) (w 0x147c36048099002 0x26262a28940930f 0x1b024c5c08502d5 0x1a4205498d8d4a)))) (q (q (q (w 0x1a9435f498f88fa 0x15f6281857c9323 0x264e0eb81cf08de 0x1a424cac3cf0b89) (w 0x156c26d49978d66 0x266e33783169333 0x18f420a89170f21 0x267e3cc86f8933b)) (q (w 0x18b24d0c0090e6e 0x268e2df85c5054e 0x26961b783810519 0x1054004899f0eb9) (w 0x269e17f8314933f 0x14224d4c7990eb9 0x16fa4d5c1790a6a 0x1ac434849ad8c46))) (q (q (w 0xbfc19449af861a 0xdc41c2828c9363 0xe16381870086e3 0x552380c3bf0b7d) (w 0x3340b7415581b2 0x1c0e35286bc819b 0x14644d9c0fb0989 0x26de1aa83aa936b)) (q (w 0x18bc33282a10cb9 0x121c2c849b98cba 0x26f632f88769377 0x164a4dfc0ef0fd1) (w 0x1be400449c188fa 0x19bc26246f98df6 0xb141d546fb8632 0x170c46542cd859a)))))) (q (q (q (q (q (w 0x199421f862e9387 0x5dc0e949c58cbe 0x27261aa86c0938f 0x265a4e5c07302c5) (w 0x48c0af4997897a 0x273e21a86bc939b 0xa324e8c0df0991 0x3d449f49d384b2)) (q (w 0x26864d0827893ab 0x1af239bc73704f1 0x10524ebc4c50cd2 0xda4146475d8eba) (w 0x2766344832286d3 0x26ba4edc1790a11 0x3d418c49af897e 0x277e09688ec93bb))) (q (q (w 0x17024dfc0f5137d 0x4b419749e18c4a 0x1bd4379800893c7 0x1bd61c789e28de7) (w 0x26624f2c5190989 0x14642c749e78956 0x27ae0f3858e93d3 0x58a4f6c3bf0985)) (q (w 0x37c0af49ef8262 0xcb24f9c12313e3 0x19bc19649f585fe 0xf642e249f789be) (w 0x27ee1c7881893f3 0x6ba4fec0f102c9 0x24406149ff82ea 0x280e33586c09403)))) (q (q (q (w 0xf642674a05862e 0x28262ad8854940f 0x5560ea815503ad 0x1342361c6a50d85) (w 0x5e40d74a0b8a8e 0x283e091832c941b 0xd84508c0fb062d 0x285606a81d09427)) (q (w 0x1afa50bc4b709d1 0x1dd250cc60f06be 0x2ba48bc415122e 0x19a426d4a1b859e) (w 0xda61b98368943b 0x17021b9c5750b35 0x134a50fc5c5088a 0x148c3604a21896e))) (q (q (w 0x10fc32f4a2386c2 0x148c47e4a258cca 0x171a514c0ef144f 0x28c0624a2b8d1a) (w 0x28be31986e0945b 0x1392518c5230989 0x15bc2724a338ae6 0xde41464a35897a)) (q (w 0x11c43244a3786d6 0x18e431d894a9473 0x28f62b488e29477 0x14f451fc4970b45) (w 0x290e2ba85a09483 0x291624885730b41 0x1afa523c53f0b45 0x15a440d4a498c16))))) (q (q (q (q (w 0x5dc1a94a4b916e 0x293e31885da949b 0x6ba528c08b0811 0x185c3674a5382ee) (w 0x295e376897894ab 0x75a52cc0590bc1 0x44c2694a5b8152 0x297e21f85a294bb)) (q (w 0x22530c49f0cc9 0x1a7c2f04385870a 0x232a532c5ab14c7 0x312533c5f50be6) (w 0xfbc2044a698142 0x29b601c81b494d7 0x54a537c0a508f5 0x13420a9c1570026))) (q (q (w 0xf2c2df41578a72 0x15542ce4a718c32 0xdec1b6828c94e7 0x293e1ee8a4e94eb) (w 0x176a53bc0fb1461 0xfbc49a4a798b56 0x29f61ee840294f7 0xf1c20a89a90e9d)) (q (w 0x26a609e881a8e9f 0x1b3453fc6850b8d 0x1fec51888de9503 0x2a162b488e09507) (w 0x2a1e01c82a50481 0x286a16bc47905ad 0x8745434a1b80ba 0x886110830e950f)))) (q (q (q (w 0x191a187c6050c95 0xee41fc46478c0a 0x16b61de85ac87f3 0x97a1edc3b707b5) (w 0x87c130425f843e 0x1926302864884c3 0x18b2315c6030c55 0x180c317462d8c06)) (q (w 0x90610e82408c5f 0x90a11fc21d047d 0x8741224243843a 0x192e302897a848b) (w 0x18524bdc6051471 0x85c12a46158bf6 0x12d61d984b484ab 0xf8a1e3c3af078d))) (q (q (w 0x17f431e43e38762 0x16a62ff85a88c7b 0x2652118c2150461 0x1a4c4f049958d32) (w 0x27e634c89f893c3 0x2a0251cc69d14b9 0xedc4bf4a5d8d26 0x11762b3845c92ff)) (q (w 0x172251dc5fd1475 0x1bfc00445c9842a 0x1bde37b80088dff 0x9e2004c6fd0011) (w 0x1cd413c46fd8e66 0x9e639c82788e67 0x105239ac7590829 0x1d7c20a47398eb6))))))) (q (q (q (q (q (q (w 0x1d6e3b084148eb3 0x12d220ac7630829 0x1dac25a475f8ede 0x1d8e3b684b48ec3) (w 0x16a225ac7690969 0x1dfc2d447698f06 0x1db63c085a88ed7 0x1caa2d4c77d0b51)) (q (w 0x1e6c37e472b8f36 0x1cd63cd87348dfb 0x16a225ac79b0969 0x1e7437b45a98f36) (w 0x1cce3ce87328def 0x1daa39cc79d0e71 0x1e64393476b8f3a 0x1cbe3cc872e8e4f))) (q (q (w 0x1e1a3aac7990ea9 0x1e643b0476f8f32 0x263ca80088ec3 0x1d6213cc79504f1) (w 0x1dec38547598f2a 0x1c6e3bd871a8e17 0x1d42391c77b0e45 0x1dec3bc47518ef6)) (q (w 0x1bfe3bd86fe8ef3 0x1d7a3adc77b0eb5 0x1d2c38e475f8ef6 0x1c1e3a587068e3b) (w 0x7220fc41f0039 0xedc00e43bb8776 0x1d2e412801c876f 0x723bdc8910039)))) (q (q (q (w 0xee400e43ad875a 0xef61de801c8773 0x7220cc4190039 0x214400e4425884a) (w 0x1dfe444801c8efb 0x723c0c87d0039 0x225400e47839132 0x1e56440801c8f0f)) (q (w 0x723ccc88d0039 0x221400e479b8f9a 0x1f36433801c8f3b 0x723d6c7ad0039) (w 0x6c214401d8fda 0x1fb641484288037 0x10a2008c0110851 0x210c3f64017802e))) (q (q (w 0x16b611185ac8853 0x1dea3a5c2130e95 0x209c1d6477b9082 0xef611183bc875b) (w 0x1db23b4c21b0ed1 0x86c2d4476d8436 0x1dae10d876a8b53 0x1dfa3bec81f0ef9)) (q (w 0x20b43c0477f9072 0x1e0e42587828f03 0x1e523c3c8470f0d 0x20f43cc47959062) (w 0x1e6e3e2879a8f33 0x1f323cec8350f39 0x1e943d647cd9046 0x763f2801c8f4b))))) (q (q (q (q (w 0xeea3d6c07b14f5 0x134426784bb07a2 0x26823f6c6950a72 0xc5c11483030602) (w 0xf3c2054825863a 0x102a421c49f1053 0x1972428c49f07a6 0x1b42433c6190936)) (q (w 0x1a1c43ec62b0556 0x1a5426884cf088a 0x23ea440c53911ee 0x4443be4885871e) (w 0x18cc4384889820a 0x17c4437488d90ee 0x17c446f489190ee 0x17c44534895919a))) (q (q (w 0x17c44694899913e 0x21f436648f78bce 0x23ee54381b490fb 0x267e25784ad133d) (w 0x25424d0c55509dd 0x254636986d10542 0x2a0617782e50519 0x25ba544c1270df1)) (q (w 0x120c20a496f8ab2 0x1a2436a4a8b88fe 0x24404983230c56 0x2a3634b81b5150e) (w 0x592547c68709d5 0x12f44d54a9181d6 0x3724d5c6af0af2 0x2a5625f8a93829a)))) (q (q (q (w 0x2a5e08381750616 0x2a6640881ff0f69 0x132254dc15b0655 0x4c41c24a9d886a) (w 0x5940b180f301ca 0x49c072815e953f 0x1c403683849543 0x1b5254fcaa1153e)) (q (w 0xc1c19549d993b2 0x131a551c1271543 0x14342614aa581be 0x2aa62ac858e954f) (w 0x4940af4aab8a1a 0x19bc195412581ca 0x2abe096815e955b 0x1c3a558c6b10da1))) (q (q (w 0x1444554470f8012 0x2ace09681629553 0x1b9a55ac11909a1 0xeb255bc38f0ac2) (w 0x24ba55cc10b0236 0x19ac1944abb8a86 0x2afe125832c957b 0x1fe047807f018d)) (q (w 0x1b92534c07914d1 0x4ac0b14ac18716 0x4c4544412b80da 0x2b0e096832a9513) (w 0x164a562c14f1261 0x1afc46d4ac78a2e 0x2922564c5fb0c02 0x1d0c1b24a498d4a)))))) (q (q (q (q (q (w 0x2b3606f84d09597 0x2572567c6010d79 0x15ec273495d829e 0x2b4e35486c095a3) (w 0x1a744844ad586b6 0x182e30587029213 0xade15a82b70dc5 0x2b5e1d983af0985)) (q (w 0x5a56cc0911229 0x2af415b4adb87e6 0x1d9215bc2b50566 0x13923b2c4890e6a) (w 0xcba55ec69f07d6 0x2b3a159c2b50566 0xa4436242b58bf6 0x4063878100959f))) (q (q (w 0x1c3e03880f302c9 0x2b761bb83750ff9 0x1222531c3eb14c5 0x14a256fc411081e) (w 0x1be43b980e501c2 0x224a070c75d0eb2 0x2452570c8970dd6 0x1a243684ae38c3e)) (q (w 0x1a5c1bb86898646 0x18042fe86e095cb 0x2ba635686e495cf 0x176a344c6970d11) (w 0x128c2024aeb87d6 0x164422b86e095db 0x12dc55a4aef8abe 0x16cc3384ab58d3a)))) (q (q (q (w 0x1041db45b38d6e 0xfb4085877e8d6f 0x12dc275890909a2 0x12dc566815e95e3) (w 0x27be03689ee95e7 0x4400d80170efd 0xa4e1498ace95eb 0xcb2567c4b71245)) (q (w 0x7d40c44af784ca 0x9040d981b5001a 0x187c35886af150e 0x1bac369894d15ca) (w 0x1eec1048a8c8367 0x37c0d74a8d8366 0x1ade10e86b695f3 0x2bee091855509cd))) (q (q (w 0x1b8a57ec55f0dc9 0x48c5784aff8d5a 0xee2578c69d15e6 0x10c44734af38036) (w 0x1e3430a4b01885a 0x1e5c31e4b038eb6 0x1fc534877e960b 0x15542c74b078946)) (q (w 0xa32584c4b709ca 0x187c3bf85e104ba 0x45408386850d62 0x1bac0d9894d0da6) (w 0x14644668add0fea 0x6ce46488390a2e 0x37c0778a8d0fe9 0x10b446684c906ee))))) (q (q (q (q (w 0x2a7c20a8b01090a 0x2aac2c7859308aa 0x98c578889f0366 0x1a7c4438837118e) (w 0x2b8c33341b387d6 0x1bac17c8a8d8756 0x23343da8a9906ee 0x2a7c20a8b01090a)) (q (w 0x11542b0847d1022 0x227c555858f0b26 0x17d40d9850b1612 0x231c464883914ce) (w 0xfac34f8887106e 0x6ce2f985ef118a 0x1ed454b82f9160d 0x7840f587f51022))) (q (q (w 0x17cc0d981d903ce 0x5c3ca41b394ce 0x2a66459801b0022 0x6cc54fc5f31159) (w 0x2b7625684c28367 0x2b8e17c81ff0755 0xbe425181ff1519 0x12dc55e4a8d8dd6)) (q (w 0x2bc631886e0957b 0x1b3a583c3eb0811 0x19042f14b098d62 0x49438786f89617) (w 0x5c35b41258256 0x2c3634285da8257 0x2c3e2af85590eb5 0x2c462af85590eb9)))) (q (q (q (w 0x1a22553c4ad154d 0x3bc5574b138706 0xbc4173828c962b 0xf941f68af2962f) (w 0xc8c54381aa95e7 0x6c00b8786950f 0x12dc4844b1991b2 0xf942bd84e49637)) (q (w 0x25641ed8406963b 0x176c168825e963f 0x25642534b218bc2 0x181c2d64b238812) (w 0x102401a84008b5b 0x2c9e1ed8400964b 0x100a594c10b09a5 0x12fc1dd4b2b80aa))) (q (q (w 0xba405180c2965b 0x2cc6096880c965f 0x28c2599c46b0c91 0x2b5c43d4a3181de) (w 0xf1c3a8878c966b 0xa6401587518c2a 0xf044734b37898a 0x94c19648e78c22)) (q (w 0x1cec39b86ff1512 0x31401780c29673 0xf1407984c89677 0x154c20d854c967b) (w 0x9061e782408a9b 0x30c062802f0139 0x154e24585a0805f 0xb4c0574b3f8aee)))))))) (q (q (q (q (q (q (q (w 0x2725a0c1d303a2 0xa7c01b844b034e 0xfe201bc0c1018a 0x51c3be41a788de) (w 0x1ba4366429f8286 0x2d0e29c84ce8897 0x1df25a2c6170d99 0x15c52c4b4782ea)) (q (w 0x2d2630c866694b3 0x21825a5c1450ef9 0x26325a6c8590be2 0x2d4628f8b4f86c2) (w 0x9025a9c07b0775 0x1d341e3424187a2 0x156c42b43c78de6 0x2d561be87e68e9b))) (q (q (w 0x2d5e30d823b0b81 0x133a5acc5ab0b81 0x42c3be42418482 0x18d43704b5b8236) (w 0x117622e846496bb 0x1332232c3eb0801 0xf3c2664b5f896e 0x2d8e24f866696c3)) (q (w 0x2d9628785570b1d 0x13b25b3c6a50dc5 0x14dc00b848b1656 0x2cae1f6852b0996) (w 0x13125b4c49f0b41 0xca25b5c4f309ee 0x137a5b6c2170432 0xecc1d88b6f826a)))) (q (q (q (w 0x2dce2f8888696e3 0xebc1d980f5098d 0x185c2de888696eb 0x1a2436982250c12) (w 0x1a261da83af0dd6 0x201c03981df1565 0x2c5c17c81770f56 0x2982559c88f104e)) (q (w 0x209c152828d05aa 0x2dde44986ef111e 0xc8c34d85f3110d 0x2da25bcc32b05fa) (w 0x2de409688070aea 0xeac1c3834f16ee 0x6bc198884f1566 0x220c377820d036a))) (q (q (w 0xdd434488970a2e 0x142c06f80ef0fd6 0x2dc443f8b35098e 0xebc1d984c11126) (w 0x225a1a7cb7510ca 0x2ace37686898d4a 0xbfc18b4b778b3a 0x2dee352867096f3)) (q (w 0x2df6266803f09a1 0x2dfe07781e702bd 0x201a5c0c51715ad 0x57a5c1c7eb02f2) (w 0x2e1e0f38b8581da 0x2e0a5c4c2ff16f5 0x13225c1c1e103ce 0xeb25c5c0ef0a32))))) (q (q (q (q (w 0x148c56b4b8d81aa 0xbfc5668316971f 0x2e360888b8c9723 0x1fac4da8b9110f5) (w 0x2e461d9835506fa 0x26ea5c9cb8d09a1 0x23c2b087ab03c6 0x5ec0da8807075a)) (q (w 0x1fac06f820502f2 0x2e4c43d89b5098e 0xecc5c886d115c2 0x13fc2828507075e) (w 0xccc4324b91912e 0x131a5c8cb91172b 0x213a5cbc3af0766 0x18242de83370456))) (q (q (w 0x221c1da83af0da6 0x2e662b085908b7b 0x78c2de8ae1090e 0x201c1d6808f0f56) (w 0x5e40bd837d036a 0x37c07d87eb040a 0x1a5c43d8865172e 0x225c5c886950d26)) (q (w 0xecc5bd45bd89fe 0x2e4617f8b7b876a 0x219434e8b8110f5 0x2e4c43d4b9b9722) (w 0x13fc2de8b9b1702 0x2ddc33845bd8a0a 0xbfc5bbc3b50766 0x13fc2de8883041e)))) (q (q (q (w 0x140c2ce45bd8a06 0x2e3c3f54b9389fe 0x16f62de8b94971f 0x1a6c3168a2b0645) (w 0x2dcc04a80390076 0x83452b83ad036a 0x3bc3f5817b06ea 0xd3c32684c701be)) (q (w 0x141c20d83af0766 0x2dc443f409589fe 0x2ae434e84d09457 0x13fc282809510f6) (w 0x295e48d8892812b 0x133406a803f0239 0xfe27f850509a2 0x201c3f5812d1709))) (q (q (w 0x2ddc0ec8203041a 0xf442674b9b85fe 0x2e6c4324b9d822e 0x1f2c27f8503012a) (w 0x19cc26840958b7a 0xeb40a8811709d2 0x140c282817902f6 0x2dec44b417b89fe)) (q (w 0xfa5cdc69516f7 0x21ec43f8b9b02f6 0xc4417f8b7516e2 0xc8a01fc5bd0f96) (w 0x1fac35b851f1392 0x201a0bdc17902fe 0x19c417e817b11de 0x135435283b50766)))))) (q (q (q (q (q (w 0x2e0443d8ab90d3a 0x213a0bdc4ff0a0a 0x272619885bd8bea 0xddc34b86d115c2) (w 0xfc432817b112e 0x25444184ff0a0e 0x256250859a807f 0x240a0bdc5f11125)) (q (w 0x176a481c3b30762 0xec44cc4b9b87ce 0x25c4794b9f8766 0x81c0fe818491e7) (w 0x15cc245859a9743 0x2bae34f8aea9747 0x17ac4454ba58b56 0xecc1d884de974f))) (q (q (w 0x6c00883ac9753 0x21ec2858ad69757 0x2eb61e784d295af 0xdd40c340db81b6) (w 0x17cc4274baf8696 0x8140fd81849763 0x2ecc040816a9767 0x16ac5904bb5875a)) (q (w 0x221c5dbc69f07d6 0x213c2f785f31116 0x8fa5ddc3371773 0x36c5da4bbd854e) (w 0x137c44381230d32 0x2e341d983b10be6 0xfc56b8bbb10fe 0x1b4a06dc337109e)))) (q (q (q (w 0xcdc4274ad786fa 0xf3c4438bbb8be6 0x2cd25c6cb8d099e 0x220c3f58bbf8a32) (w 0x2f0643d820f040a 0x2f0e0a4838f100d 0xcac5e184df10fd 0x2f0e1d983b10246)) (q (w 0x201c07d81750fd5 0xecc48184c7176a 0x1a7c4914bb5875e 0x2f161be86d09247) (w 0x2ed45dccbb910fd 0xcdc43282ff1786 0x36c5c6887b0666 0x2e3443d8aa5007e))) (q (q (w 0x36e06d83af0766 0x133c21d84691755 0x223c10785a30b3a 0xcc45b88bb8971b) (w 0x5ea5dac0db0f96 0x7240a8417b8dde 0x222c55e892301b2 0x2ee625b80db0bce)) (q (w 0x2f0e34a85470da9 0x2dd443f8bb910f5 0x219406d87cb16e2 0x2c9a5dcc887176a) (w 0x127c30e8b27964a 0x3542684bc796c6 0x1a64368834b030e 0x21fc5ba887b096e))))) (q (q (q (q (w 0x1a8c3384bc996e2 0x8c25e5c3b50766 0x26c438482650e4e 0xd7405986dd011a) (w 0xc5c0ca858f0b26 0x79c49f867102ca 0x2f2428585391106 0x10341da80050766)) (q (w 0x1fac07685af02da 0x2dd443d86991796 0x248c5d3400585fe 0x220c0f3815f0246) (w 0x3b400286ed15c2 0x21ec35a84b70fd6 0x165b8887f16ea 0x134406a81170759))) (q (q (w 0x12dc34c80050a8e 0x2dc443f8b7510f6 0x219417f8bb916f6 0x36c3e5803f176a) (w 0xfe2d58994800b 0x1682046c69502ad 0x7e44c540b38926 0x65617f8ac281b7)) (q (w 0x138a0fcc2ff0ce1 0x10361d983b1026a 0x201c249c38f0329 0x1554206887f0aea) (w 0x138e106859e881b 0x1c26272806309d1 0x262e2ba88e3100d 0x53c1f9c3f309cd)))) (q (q (q (w 0x150429e8185002e 0x11d43244ac38026 0x2dee2f085db04ba 0x17025d3c469002d) (w 0x1842754bb58c2e 0x2f260fb859c9773 0x140c234849b002d 0x16fa5e6c59d0b46)) (q (w 0x1a645d64bcf879e 0x2b142b08806975b 0x1344285858f0aaa 0x15ec00b4bd1896e) (w 0x2aee34a8aba97a7 0x7ac4dd4bd5896e 0xdf40da80930f56 0x2dfc28580df0fd6))) (q (q (w 0x2f5443d8b35098e 0x140c0e3857b002e 0xebc1d9888f0aaa 0x1bc41c78807158a) (w 0x10020e3c5870c9a 0x5c24c8b7f8792 0x201c56285030af6 0x224c1a7887b071e)) (q (w 0x71e44783ed038e 0x23bc2aa8ac5100d 0x15840e14bd791c2 0x19ac19541c383c2) (w 0x2f6e123832e97b3 0x1a7c277868b0bca 0x155431886331116 0x53c1f686e50dc6))))))) (q (q (q (q (q (q (w 0x2b840e1880717b2 0x140b681c717ae 0x5b63e58b9f10fe 0x1a945eb83270ce1) (w 0x15ec00b8bd5112e 0xecc4478ac50a06 0x24c3d541c3876a 0x15ec2c88017090e)) (q (w 0xa320e3c88f0aaa 0x223c413891514b6 0xab415289d894b7 0x1a5c0da81c714b6) (w 0xdf40fa817702f2 0x1fac43280df02b6 0x2dd4263850b112e 0x2cd45c0834f1716))) (q (q (w 0xebc1d981c310f6 0x5b4091812d100e 0x1f2c0028b9f10fe 0x1ac4283818682db) (w 0x1a540878a0a838f 0x2a940b549d9896e 0x2ecc505c3af0766 0xfb403d84e70a06)) (q (w 0x61252dc14b0026 0x2f54273850317a6 0x21ec4ec801307da 0x296e0a5888f14b6) (w 0x2ece1da83b303f1 0x225c5e9c6a5172a 0x2f5e43f8a5b94b6 0x5b25eec361062d)))) (q (q (q (w 0x5b60028b9f17ae 0x222a5ebc48d0815 0x296c0024bdf8bce 0x2f865cf887e94b7) (w 0x2f8e28284ff09a1 0x6ca52dca5b17c1 0x2d7c43f4be196e2 0x2f962c7850b16e2)) (q (w 0x1e405f8ad90755 0x1eac05081771502 0x7ac4038baf0fd6 0x7640f08b8303ce) (w 0x2fe009888f104e 0x213c5f083cf17ca 0x68408e4ad98662 0xf3c2668bad0343))) (q (q (w 0x2e0e25b85f3110e 0x68626681a109a5 0x102435c847d0b19 0xc5c0cf86d1112e) (w 0xbfc06f811d0996 0x12dc0d08bb30d46 0x1f2c4328b7110fe 0x2ebe2bd8ac4833f)) (q (w 0x2f4400b81e1100e 0x6841e4819f17c6 0x12dc44783ed00fa 0x2dc443f8b83109e) (w 0x4c00587cb15b2 0x6860f0858e833f 0x219456ccb91112d 0x201a5c1c69d0d2a))))) (q (q (q (q (w 0x1b742b0832b0386 0x2f420e1c2ff1766 0x139a05fc119017e 0x79c1f68bd113e6) (w 0x70c43280bf0fd6 0x21fa05fc5551706 0x2e0c0cf80bf0ab6 0x272443240bf8f96)) (q (w 0x67e43d834f16ea 0x67a0e1cb7510c9 0x21ea05fc7cb017e 0x67e34a86970386) (w 0x120e1cb9110c9 0x2fe0b68a5b017e 0x2ea20b6c3ef080d 0x140c10181d70246))) (q (q (w 0x61c0c183950152 0x1bb4368834b14ea 0x223c41385390d2a 0x4c0e380bf1106) (w 0x1a4c5a24187800a 0x83c376859c9393 0x2e5c07d8b9493e7 0x21ec3f58b710f96)) (q (w 0x29cc26d4187830e 0x150437683b30762 0x2fc4418187040e 0x16742228ba6830f) (w 0x1f2a52dc6cd0b46 0xecc1d8818716de 0x13bc21f8ada830f 0x6242ba814f0b3e)))) (q (q (q (w 0x19f434386b10a0e 0x2dd443d45078026 0x25e436888650d2a 0x8341be86d30a0e) (w 0x1bb43e5888f0a82 0x140c2ba81848a0f 0x29ce101859c92f3 0x67c3684adb8dda)) (q (w 0x1bb456d81830696 0x2b6e0098979038e 0x25e456d84ff1585 0x1f2c009888f0a0e) (w 0x2b0e3118b728a0f 0x2fc44185070009 0x2f32283c18710fe 0x297c3694adb8dd2))) (q (q (w 0x13ac02c8a0a94bf 0x2b0c36a86730cf2 0x21ec56d88930296 0x15044ec834b06a2) (w 0x25e45d08189002e 0x223c28185750ae6 0x141c0a589310026 0x220c002818710fe)) (q (w 0x37c5d64187817e 0xd462ba8ac48313 0x201a283c2ff17b9 0x21fc0af814f03b6) (w 0x24c60918b7101de 0x5ec3398b61110d 0x25e427f8b930e12 0x4c0a98185096e)))))) (q (q (q (q (q (w 0x1f2c3f5893110f6 0x225c05f888317a6 0x28aa505c005030e 0x1f2c50581c9158a) (w 0x140c3889717a6 0x17c40bd8a568393 0x1c243398b61110e 0x61425b897909fe)) (q (w 0x21ec0e4820302a6 0x2f4c3e580131262 0x2fc4418187112e 0x28aa0bdc7eb000a) (w 0x25e456241c992d6 0x7240c28b7110fe 0x2f4c3e5801302f6 0x2fc4418187112e))) (q (q (w 0xd44515417b800a 0x139c2aa88e2830b 0x201c5b8887f07da 0x7265e987cb030a) (w 0x1034498c4970b35 0x2ad45d18865002e 0x1036106888f0a76 0x5c24b83cb0805)) (q (w 0x2dcc261850b1746 0xebc1d9888f069e 0x1036106840d10f6 0xe3c4b5c63316cd) (w 0x1bbc34f88931116 0x14142818b930e12 0x1f2c4038153081a 0x154031820d17a6)))) (q (q (q (w 0x61c44b817b0392 0x61400280bf1106 0x61c44b8bd30f96 0x1600280bf1106) (w 0x2fe285853b1669 0x54e1068375035d 0x37c07788650fd6 0x2cd42638b750a16)) (q (w 0x5ee43d83af0766 0x133a0c2c2f50ccd 0x7260898187879e 0x1641dd440d90f6) (w 0x265401984010976 0x127c42183cf16c2 0x1cc0b24503904e 0x1eac282c0ef00e7))) (q (q (w 0x7640fb82010fd6 0x3bc10687ea8403 0x201c4bcc12d02be 0x764281887b0402) (w 0x140e0ec89788403 0x140c40381f7171d 0x140c4ca887a8a07 0x8dc2e08617112e)) (q (w 0x83c3e58201109e 0x1bbc2d142018d36 0x8044bcc49f0a07 0x282e10785a28403) (w 0x5ea515c6ef093e 0x295e260817b800a 0x28ae5158ac38f96 0x1a2c5158b6110f5))))) (q (q (q (q (w 0x201a100c69b0402 0x2dbc48187cb03fa 0x127c28183b30762 0x21fc5838bde8a07) (w 0x1342281c49f0a06 0x1a7455c89038976 0x5ee3e583ad02f6 0x140c01a808900fa)) (q (w 0x221c5d88201110e 0x20c0bd40358402 0x2ec4205808900fa 0x804443849f006a) (w 0x17cc198884e806b 0x58c034884282f7 0x8060ec8a5710f6 0x802281c6b1162d))) (q (q (w 0x80c3e58807025a 0x8060bd8887041e 0x1f2c5b8898b10fd 0x155435888970666) (w 0x295447188969317 0x262c1a98393100e 0x1554377869b000a 0x2c5c18482e706d2)) (q (w 0x2eaa4c5c827111e 0x112423a8a2b802e 0x13ec44786670cca 0x1bbc01a85951316) (w 0xd610086ef16d2 0x221a100c6171611 0x28aa01ac03502f6 0x52c1f9417b911e)))) (q (q (q (w 0x1656040885087e7 0x16f2428c2ad0c59 0xd44498335866a 0x262e25d8bac8b7b) (w 0x2b0a515c5ab0b89 0x2cac2664a578b7a 0x2dbc43f4ac3896e 0x223c1d88ab91586)) (q (w 0x1a2c4d14ac38766 0x133c5d68b430a6e 0x295c43d83cf1586 0x223c34d85bd0f96) (w 0x15dc2cd45bd806a 0x25ce2b7897294af 0xd444985bd16e5 0x16f63498a54806b))) (q (q (w 0x21ec1d783b31549 0x6bc1be8ad894ab 0xd452a8865000a 0x3ec26340bf817e) (w 0x2fa52ac3af0766 0x21ec52a87eb041a 0x1f2a05fc03510ca 0x1a940ca889713b2)) (q (w 0x21fc2ba8807071e 0x2ddc2aa8bb309b6 0x14ec17f83b30762 0x83405f803510ca) (w 0x83c52d8b8c93b3 0x133c0ab87cb0972 0xd5418b80df01da 0x1a9444b86950da2))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc35182ff111e 0x27643f580bf1566 0x55e01a88651766 0x2ecc0ab85390d11) (w 0xd601a8865017e 0x1b3205fc0890811 0x10fc26681578d0e 0x178a344c6950876)) (q (w 0x16124ecc69f07d6 0x1a945114a5b83fa 0x2ace25f8922954b 0x2b0e24e8093018d) (w 0x145c44b8383128d 0x19341a74adb8a16 0x80458b8666869f 0x222c2f388870c2e))) (q (q (w 0x163c23e8555157a 0x151c3f581e70b26 0x1a5444788270a16 0xd3c43d8b7110fe) (w 0x1992445c0351106 0xa34584c643091a 0x187c30e817b162e 0x1b4436986af0d62)) (q (w 0x1a5444788271116 0x197a445c34f10f6 0x2d163338b2b88d6 0x1fac5bbc2ff1215) (w 0xd541bb837d10ca 0x193444b8ae11116 0xdd40fa81ae9117 0x142c28f80df0fd6)))) (q (q (q (w 0x201c002858f02be 0xc9c5d9886511de 0xecc352867111c2 0xc9e01a8883076a) (w 0xdd408c8545035d 0xc9c0ec81e70fd6 0x15542bd857902f6 0x201c5b8887f000a)) (q (w 0x1a945d9886511de 0x1972193c0351106 0x2c6c1d64b838c12 0xbf45628ab91526) (w 0x2ecc338880710ca 0x12dc35288ef064e 0xecc4458b7110fe 0xd44418005076a))) (q (q (w 0x16fa193c34f10f6 0x263c2c9434f8b56 0x2ebc0bd488b82ca 0x45c2a28533075a) (w 0x79c40387eb0212 0x37c285888b03c2 0xf3c25b8bad099a 0x2dc443d887f0d32)) (q (w 0x263e01a88831702 0xf3c25b85470999 0x21fc4c78897033e 0x142c57c4a9396e2) (w 0x2a4c43d8b35098e 0x7640f387eb06fa 0x225c00283af0766 0x2a4e01a8883131e))))) (q (q (q (q (w 0x213c3d5812d1395 0x7d41988209100e 0x37c3f58383035e 0x131c5c5850b10ca) (w 0xecc43d8b3516ea 0x263c44b8005075e 0x82654980351106 0x133406f850b1115)) (q (w 0x8241e784b709a6 0x67c5b8887f1526 0xd4441898f112e 0x67e193889316e6) (w 0x41420f807b080d 0x221c1e78bad0222 0x1f2c41383e50be2 0x1002104c4b7033e))) (q (q (w 0xc9e1f2848d079e 0x224a1c1c6430cbd 0x14c40bd8209064e 0x2245d847ab8a86) (w 0x1f2c1f2848d0812 0x1eac4438893033e 0x150c298817b0412 0x8265cf888282f7)) (q (w 0x5ec43f87ab806a 0x1ec234840282f7 0x2b62403c14b09ce 0xccc3e5417b82f6) (w 0x5ee0bd8865033e 0x21ea413c55d0b1d 0xecc285817b0986 0x1034443417b875e)))) (q (q (q (w 0xcc442785f31702 0x67c3e580351106 0x225c0e1889702f6 0x67c5dd87ca8387) (w 0x263e5078922881b 0xd444184c1177d 0x44e089892a941f 0x2b6a206c40d110d)) (q (w 0x2cd450787eb15c2 0xd4441811310f6 0x1ad40bd819f0f96 0x103434987ab10fe) (w 0x1b3201ac8930386 0x219417f8bcb15c2 0x1a4c35a817b006a 0x70c20688930c2e))) (q (q (w 0x44e1e78b5e806b 0x37c5e0837d035d 0xecc52a87eb098e 0x44c43d8005075e) (w 0x70c349819f0f96 0x5ec3d5887f081a 0x1419a8864800b 0x1601a819f0f96)) (q (w 0x16fa01ac4bd09d1 0x2ef42df417b8d16 0x67e33c868b0b8a 0x262a0e1c49f0815) (w 0x8e42e24335820a 0x1a4c48f440d8b56 0x1f2e37489468f57 0x127c3f5c0890815)))))) (q (q (q (q (q (w 0x14e434a84cc941f 0x2a4e20d858094ab 0xf6a55cc2a5047d 0x2b662008b25088a) (w 0x1e0256dc8f50659 0x229400b80110036 0x13a41fb8b2c95c3 0x192257cc69f09ce)) (q (w 0xb7c1754b2d8596 0x2cd625584de85d7 0x102c238805907f1 0x13cc20a4b5f8802) (w 0x1a7c5674437886e 0xe241c6894a89e7 0x106020823e959f 0x1b4a537c48f14dd))) (q (q (w 0xe125b8c37d0dd6 0x1e6a5b9c0e901fa 0x1f6c00880170036 0x28560698a1496eb) (w 0x25ce29684bd12e5 0x2e062458497002d 0xa325c6c1351309 0x151c4534b8f868e)) (q (w 0x2e4607680f50ff6 0x2c6646c80111631 0x10da5c2c1db1709 0xc5c35f8029070a) (w 0x2c6221bc3150d82 0x44a5c9c5450a66 0x51c4a941138d32 0x261e1b0898692a7)))) (q (q (q (w 0xbaa5cac4530ec9 0x1a140fa83ab149a 0x14dc4974b978d1a 0x4fc55f82309743) (w 0x1cec39b86ff0e4e 0xc5414b86c4974f 0x14426f46c586be 0xf8a5d4c13f065a)) (q (w 0x7ac2c84bab88a6 0x127c3304bb18ab6 0x2ef62f988369777 0x29925dfc5ef1039) (w 0x24a426e4a6587d6 0x2f2e34f8b209783 0x17cc41d8bb7106d 0x2d625dbc81d0bde))) (q (q (w 0xcc440e4bcd8c2e 0x2f425e9c5f317a3 0x185c5e8c8450bea 0x21141738b6297bb) (w 0x8dc146881d0bea 0x1a1435885c10476 0x20fc1098bdd0d9e 0x2f7e1bb86ed0d2e)) (q (w 0x2f4e5ef8bd3106d 0x27825efc1350659 0x1a1c4ae4be18476 0x2f7441d86cf0d3e) (w 0x20740d98bb70bde 0x1f0c34b83770662 0x2ede5e98833105e 0x15841c78bd90dc9))))) (q (q (q (q (w 0x2edc3ff8bdd825a 0x20ce5e988330f86 0x26525dbc4b71759 0x2f7c4194bd38d16) (w 0xccc10c82170f86 0x2f8e2fa881c9067 0x20ce41986eb17a1 0x86c10c84ab0ce1)) (q (w 0x1a942ad8a2e97a3 0x86410b8bde97cb 0x1a942ad86e097cf 0x23f628b88fc97d3) (w 0x2c2a5f5c475002d 0x26843704b0b84b2 0x18435286710952 0x17842ed8b210c62))) (q (q (w 0x20cc424821b0432 0x20ce19883eb0d3e 0x207441985ab1779 0x1a945e848338662) (w 0x4d419987c29343 0x20bc10c8217065a 0x7940b248339066 0x20ec1988bbe977b)) (q (w 0xd843f148339066 0x86406f810f0636 0xc6e4198821042a 0x17cc3f1c3371039) (w 0x20ac18d8bad106e 0x86410d86710952 0xc6e0ad84e08437 0x1f0a5e8c63117d1)))) (q (q (q (w 0x86410b821b17be 0x209e0f088268437 0x2f7e12d83ef0bc1 0x16fa10dc6a50435) (w 0x268410d4bed887e 0x268628589ec8437 0x20cc4108215127d 0x1134156862a97df)) (q (w 0x21142de883697e3 0x16325f9c5f50be6 0x1a1c26a4bf58ab6 0x2fcc281884497ef) (w 0xcdc1d5881d0bea 0x20fc109831506aa 0xe1c4198821042a 0x4f43ff81fb16da))) (q (q (w 0x212410c8217065a 0xcdc5f142138436 0x86c42486eb108a 0xb8451642158f86) (w 0xb86044816a8437 0x84e3e182150425 0x14a210ac4690b45 0x2f9c1094503885e)) (q (w 0x114c33489988427 0x20420347ff95de 0x514559484587a6 0x256425e8bea9093) (w 0x52c52c892309ce 0x176c42288490e96 0x20fc34f85ab07d6 0xc3a3a5c213105e))))))) (q (q (q (q (q (q (w 0x20fe32f866708d6 0x1f8c2f9874b106d 0x20ec19b8bbe8e97 0x12dc483474b8e96) (w 0x187424d86668fc7 0x297e29e8a5e908b 0x2fba4adc37d12b5 0x2086419882101ea)) (q (w 0x13cc41b85e71075 0x20bc41584b7175a 0xcdc3e188210426 0x86410b832d0246) (w 0x62210bcbef01be 0x20844158bef096e 0x17cc3a588370f86 0x84c4178217103a))) (q (q (w 0x84e1da876c8313 0x16a210bc3b50ed1 0xed43b54219876a 0x16a62268850876b) (w 0x2d823a5c6eb12b5 0x10f434447698d32 0x80634982008d13 0x2e5a3b5c52111cd)) (q (w 0x1ba45e3476d8446 0x15fc21085828f87 0x177c33f85e28aff 0x177e2908b008b07) (w 0x23122f1c6070ed9 0x24fa3b6c5ef0be6 0x6c095481d8456 0x46426b894c8257)))) (q (q (q (w 0x6d2410c6950a8e 0x20be369882b97e2 0xc62419c2170ce1 0x6241e34837845e) (w 0x111622286d2878f 0x20ee259812909bd 0xca2428c49f0b3d 0x582473c33d067e)) (q (w 0x232457a494d826a 0x187c1c086d292b7 0x2ace09484dc8703 0x127c29d820d0b45) (w 0x144c2614af58dde 0x6241c283c7082a 0x4e4183832c9603 0x14844e784c296c3))) (q (q (w 0x15a41c7898496db 0x7a43f04b97827a 0x78c3d047a38f46 0x16723d1c7a303ba) (w 0x14fc2cf4215842a 0x13dc2c64bbf8936 0x19a45ae4bc789ea 0x13de27b876296bb)) (q (w 0x6bc16982a9171d 0xb4e0e98943035a 0xcac194804d0281 0x15402c84e68283) (w 0x15d40a68af88ec7 0x28d24a1c019001a 0x1b825c7c69f07d6 0x2f025f1c6ab0ac6))))) (q (q (q (q (w 0x1b8a5f3c12f0ad2 0x1d5c1f14beb97b2 0x2fc628584c497df 0x6242b185671295) (w 0x1644217858e97e7 0x28ee0c48a3a97f3 0x1bca412c1891049 0x62400446f38312)) (q (w 0x1bde0c486f68013 0xe124cfc189133d 0x62437c43858312 0x1bfe0c486fe8df3) (w 0x65a39dc1890e75 0x62439b41978312 0x1bf60c486fc8e6f 0x9e2399c1890e65))) (q (q (w 0x6244a542798312 0x4960c481249297 0x402070c18901c1 0x62454441018312) (w 0x2ce60c48b389513 0x10da567c189159d 0x6245b944378312 0x6260c48ba696e7)) (q (w 0x1cc637f873104a9 0x140c3b9c7590ee5 0x22b401f88ae8a07 0x2fee37f873a974f) (w 0x2ff6153829b0cc1 0x1c1603a86f30e09 0x1ca611886ff0e51 0x1e725ffc5670dcd)))) (q (q (q (w 0x22fc00d8011002e 0x300e1c284149803 0x944602c38d1361 0x127c30b8666980f) (w 0x111622184449813 0x302e0ef81e50fc1 0x303607a80ed0fdd 0x160c4e9c21f13a5)) (q (w 0xc5c0148728981f 0xa841d54729862a 0xaf44d842a18556 0x144c567894b16ce) (w 0x30461af83590a42 0x1a7c12d83f70bc1 0xf4408884ce87ef 0x133c01884029827))) (q (q (w 0x1a341a94c1587a2 0x4d41954c178d0a 0x4bc26e4c1985fe 0xbd442f4c1b8ad2) (w 0x30762f885f311b2 0x180c302849f0cb9 0x180c34c8bce983f 0x30864648bcf8c0e)) (q (w 0x176a611c3dd0b05 0x181c30285dd00ca 0x1d743aa83e2984b 0xbd42f588d8984f) (w 0x217a614c5ef10be 0x9344d84c2b8bde 0x278e12689e2985b 0x252a617c0f502c1)))))) (q (q (q (q (q (w 0x17c44ad460f8c1e 0x107459a88a5179e 0x30c609a84270846 0x97c17980af02a9) (w 0x2be1cc8423050e 0x2bc02e806103ad 0x2e5c2aa88170406 0xf742c1824715b6)) (q (w 0x2bac45981351862 0xe6461488d10c0e 0x2dd460f88d90c0a 0x2be20e8423084e) (w 0x2b6c27082471845 0x2bc600855b026a 0x2dd43038aeb1166 0x234420e8423084e))) (q (q (w 0x2b6a057c6051852 0x22cc2ad8155826a 0x160c2ed82470d3e 0x138220ec6070c0a) (w 0xe145f74423826a 0x2be1d380ae884f 0xe9e196866f16dd 0x176c12383dd026a)) (q (w 0x181c57588b30bba 0xcdc05748178c0a 0x170402085be97df 0x181c3018281183f) (w 0x1774612825e8503 0x307446482810ce6 0x2344188828705ea 0xa0630286071852)))) (q (q (q (w 0x23642fa8bef10bd 0x12cc33842818502 0x307609c84dc97df 0x21d2057c333015d) (w 0x300a057c0af0502 0x14ec2cf428188aa 0x232411985c0984b 0x181c301828b050e)) (q (w 0xa1e4b883288467 0xa2e09a8aad16dd 0x130a04ec09d0181 0x1a6c11940c18a16) (w 0x25c62f382339192 0x1d5a614c0850811 0x1c9c39b4c31870a 0x1a9c28986bc9867))) (q (q (w 0x30de0a484e6986b 0x1e5a5dcc0651771 0x89418e4c39832e 0x30f611583149877) (w 0x30fe07880e31671 0x197a620ca890e6d 0x236405786030c0a 0x22cc5d887b89887)) (q (w 0x2ec623e83eb0946 0x1072211c55b0845 0x181405786611762 0x25c4468441d8c06) (w 0x49c0af4971883a 0x169c3388761019e 0x2c444528bcf1192 0x143c28b851b0ab6))))) (q (q (q (q (w 0x1ee40f585930b22 0x1a9444785f90946 0x1814057866108fa 0x25c443a82ff0c06) (w 0x2344615841d11a2 0x237437788bf083a 0x1722067c8d90dd6 0xc5220ec131024e)) (q (w 0x18e437045a78602 0x33c62145f98abe 0x144c56e40cf8fb6 0x1e2637e87888f73) (w 0x1be2447c6951255 0x33a495c7370496 0xe124b8c85f0bea 0x28ba5d8c1290266))) (q (q (w 0x2bac4684a2f8d4a 0x181c30285eb1857 0x31161df89689887 0xcaa4f5c51f13d5) (w 0x1241d34c479512 0x5ca1d3c1350096 0x1ccc39641738686 0x19cc380434384aa)) (q (w 0x229407a881712d2 0x21d46218bcf1166 0x17c446888c90466 0x1f6c30386030bd6) (w 0x2db2067c0cf12e2 0x26c0da42338956 0x1bb42a08ad68e03 0x205e08b8a068fb7)))) (q (q (q (w 0x2362252c4a50cc5 0x180c30285f51776 0x33a43ac8bf015e 0x21d643a885f066e) (w 0x1be245fc50b035d 0x2438948c9827e 0xe3437e40098282 0x100a389c3670e86)) (q (w 0x17c0e848d188fa 0x281e12389b092e3 0x2fd25ddc0fd0df1 0x11f437588dd0a2e) (w 0x17d446c86610cbe 0x21d405786030c0a 0x180e19b885e815f 0x2be06788b3015e))) (q (q (w 0x181c30285ef1855 0x2be05780cf0c06 0x2bc45285f31841 0x582057c0cf0c06) (w 0x2eaa067c06d0266 0x150458946039862 0x116c49246058dd2 0x217e2b384db0c0f)) (q (w 0x136a303c4590c0d 0x1a9c36048759756 0x5cc06848a58a26 0x2a8c18381e503be) (w 0x1c74383838500ea 0x10cc1e283a7082a 0x131c478894d16d6 0x12ac5b78459098a)))))))) (q (q (q (q (q (q (q (w 0x20ba03ac13511ca 0x834376854110a2 0x1b5435186e081a3 0x174e2e9867082e7) (w 0x203a383c5670e71 0xf1a38ec1f5041a 0x943a7482f804a 0x2dac26f816108b2)) (q (w 0x1314263843311ca 0x9e43a348b38956 0xdf406848d986ce 0x1284008809a81a3) (w 0xab431186af0916 0x1a4c368859f036a 0x1bb42a087db06fa 0x10023edc0af041a))) (q (q (w 0x125c58c48dd893e 0x2eae37589469627 0x19c25e7c45b184d 0x236a610c6010bfe) (w 0x1cda615c5fb0e06 0x1ab45604c31857a 0x1aae35584149583 0x310e37386e508b6)) (q (w 0x1722624c38915d1 0x312e11582ff044e 0x1b92626c0a100cd 0x84a627c6ad067a) (w 0x144c3ae42138eb6 0x15043fa475b8a42 0xd642d34c519172 0x131c21983c68b4f)))) (q (q (q (w 0xafc04f4c53898a 0xafe0fe87e0813f 0x171c55cc0391571 0x89c1ae831c98ab) (w 0x93436e883298af 0x16fa36ec32d0656 0x4e455048338d0a 0x3166312823e9543)) (q (w 0xd3a126c24d07c5 0x21bc438890d0d26 0xa36057828c98b7 0x24524bfc0af12fd) (w 0x2bc4e24915815e 0xdc60578370938b 0xda24d1c0af1345 0x2bc51b4369815e))) (q (q (w 0x26e605789b8946f 0x269253ac0af14e9 0x2bc00849a5815e 0x254605789508023) (w 0x5a540c0af1501 0x2bc00d4017815e 0x2a360578a8c8037 0x2bca58bc0af162d)) (q (w 0x2bc1754af3815e 0x2e060578b8085d7 0x4aa169c0af05a5 0x2bc607412b815e) (w 0x2be05789d2981f 0x164a4e9c3050ce1 0x1aa44e94c5d885a 0x1f4c10187c093a7))))) (q (q (q (q (w 0x443e64c5f9232 0x2b2e37e8aca98c3 0x1e62631c01b0f05 0x3196008801b002e) (w 0x1992633c1f50ff5 0xbfc5d44c698c62 0x1f82636cb7318d7 0x31be38e87f30406)) (q (w 0x318600d801718c1 0x37c43680d1137d 0x4400d877c98e3 0x24de0fd893698e7) (w 0x31d63e080f51009 0xc52636c4ab18d9 0x65c10b4c778cd6 0x4400b8c6298f3))) (q (q (w 0x1f4c07a886c98c7 0x31de63b86c098f7 0x21da63ec0891269 0x1f2263fc7dd01ea) (w 0x32064df87bf01f6 0x2c62247c48f0189 0xafc3f94c83814a 0x443be42bf92ce)) (q (w 0x1ac0b14967802e 0xb8c176828c990b 0x22ca644c275190f 0xa3203ac075026a) (w 0x1a44684c8b82ee 0x2932468c1650b22 0x2a40334c8d8cf6 0x5c00e406784ae)))) (q (q (q (w 0xb4a054c0110036 0x1a9c27c42d382ea 0x323e044840689f3 0x2904639c01718e5) (w 0xdc4529828c9923 0x324e15c825494a7 0x105264acb611542 0x2aac5fc8bb108a6)) (q (w 0x156c0ad80f30b22 0x25c0084bb18762 0xa3460787cd0c8a 0x6bc0bb817902ea) (w 0x2982607c823036a 0x31c25afc2f516be 0x21b406f8c810fb6 0x50c1694c718f92))) (q (q (w 0x394079838485a7 0x326631b86e2992f 0x3182169c01905a5 0x167a64dc5710aee) (w 0x20ca64ec6e90922 0x327e4e486170d26 0x32863ef87dd0faa 0x8c2651c48d061d)) (q (w 0xe346214ca5852a 0xa541c286f90e6e 0x342621cc4f005a 0x10cc62140d18fb6) (w 0xbfc2638319062e 0x11345ba47db800a 0x329e58b83aa9887 0x10a4bdc97b0bb9)))))) (q (q (q (q (q (w 0x2ec426d4ca98b52 0x2b2a5d8c4ab11ca 0x8d44f04cab8532 0x32b632085dc93c3) (w 0x272264ec5771939 0x18941464caf8dd2 0x1dfc0a188109963 0x168c52d85989967)) (q (w 0x1b3420b841b087e 0x2cb42ed4a5b90fa 0x32d631885dc965b 0x109a165c2cb0b05) (w 0xf6c2024cb780a2 0x32ee0ba81d49973 0x6a307c60d0c1d 0x1fa265ec52f0a7e))) (q (q (w 0x18c4b84cbf86fa 0x330615e86e292e3 0x131a661c0490e09 0x2f22662c161004a) (w 0x127c4bf4bc98a82 0x25fe5078c7d041e 0x331e30c83cb0b85 0x3326296853d18c1)) (q (w 0x170a665c6310b05 0xf4c654823907a6 0x1a2c4d14ca98472 0x19cc33f85c4999b) (w 0xcb422c8cb6999f 0x32de25584df11ca 0x252a668c2470659 0x1852669c5210a26)))) (q (q (q (w 0x21d42c647898f12 0x335624d85a290eb 0x239266bc53f16e9 0x5e40d64cd9826a) (w 0xf841ef8c0299b7 0x33761298bfa9807 0x131a665c3dd1995 0x337e18c8c53005a)) (q (w 0x8c2670c0a50189 0xa543894c339866 0x338e1aa81b48e27 0x1b32672c2df12a1) (w 0x1a4c31183cb1066 0x26de1c389b69067 0xcf4673c29511b1 0x8745da884699d3))) (q (q (w 0x312e1148c4a99d7 0x1ca4e5c1eb1395 0x9940b0407383d6 0x4d417f832d13aa) (w 0x76c0af4ced81ea 0x2092678c12f19df 0x18fc2c1482598ae 0x15c65c4c5787ce)) (q (w 0x33ce526828c9973 0x200a10dc0870435 0x18fc3324cf58406 0x33e631f865c99ef) (w 0x33ee1d58a4d162d 0x16fc01c86c70369 0x4fc26e40398b8a 0xf4c086803899fb))))) (q (q (q (q (w 0x31642e240398d26 0x12ac4da4c598b7e 0x31663498c5899ff 0x34061e9823d0b89) (w 0x4aa681c0610bc1 0x16f432f86af0c7e 0xf2c020837b05e2 0x16ac30b85c10b7e)) (q (w 0x17d43ea87dd0d26 0x197a020c7c70be6 0x2454373861f0c62 0xdf40fa83ab070e) (w 0x12ac2ad89b50f7e 0x29d41d542f18f8a 0x29844c18641122a 0xbc43e98c5f093e))) (q (q (w 0xbd43e289050f82 0x109c2288b2285e3 0xeac07e827305e6 0x4e41be81f519be) (w 0x266447287bf07ba 0x142c3855b19fe 0x245417f84ab1752 0x16ac4f089050f82)) (q (w 0x1f5418887d70082 0x9ce3e287dd0be2 0xb7c51589a112a1 0x9b634983ab04da) (w 0xd541be8c81062d 0x24541398c5f04da 0x12ac17f89050f82 0x1f542d589e10f8a)))) (q (q (q (w 0x10417887dd0be2 0x1d5a020c7d70622 0x12ac262887516e6 0x19cc33b85da84db) (w 0x7641d586d10cb2 0x1b842c883870d46 0x309c22d845317fe 0x142c28a850d0da6)) (q (w 0x23941ee804f04da 0x9ce255855b1332 0x17cc3f3854110ad 0x142c4d982f198a2) (w 0x196625582e712a2 0x268648a861f16c5 0x215a4d9c8111172 0x26cc2f9893d1342))) (q (q (w 0x2cfc4ad49a18756 0x22e40c089450a7a 0x2cfc4b349b39022 0x5f40c089450a7a) (w 0x26cc2f9893d10ae 0x1964358867b06a6 0x24144d08399162e 0xf2c5a2812a8cb3)) (q (w 0x17042df86af162e 0x185c2de82010257 0x196632c86930b56 0x14f42968b3f0851) (w 0x196441a8801128a 0x14139890518be 0x19044ba42738082 0x1f942f98a750fea))))))) (q (q (q (q (q (q (w 0x22e232cc37d0fce 0x259e42b88018be6 0x199432f849f0c2e 0x25143658b6292eb) (w 0x25d43208a75106a 0xe841cf8659136a 0x2ed2139c4ab04e6 0x17cc41c89a18d26)) (q (w 0x26ce10e8223103e 0xeac33986771659 0xe1c35181d90da2 0x114c5ff86e10b22) (w 0x1434613845108b6 0x13c136850b0a2a 0x156c4cc88e507ba 0x299c5a64a2b8956))) (q (q (w 0x1abc29686d09647 0x290459f8b19165b 0x2d1646089051032 0x290459f8b2d18e5) (w 0x17d442b8905127a 0x2cb65918693168a 0x28ac596890518bd 0x28ae1398041000a)) (q (w 0x2cb63f385f50ff5 0x25a41df8c3b0b89 0xd541be8b2d01f6 0x2c8c34985ab1456) (w 0x9ce020833704e6 0x16f410086850255 0x22ea095c6170d26 0x2c5c3fb8b63136a)))) (q (q (q (w 0x185c095836d06fa 0x216c3b685f511a6 0x9cc19b8a2b907a 0x22e2020c0410956) (w 0x1f52139c8c10be2 0x1f1c0958b458be6 0x17cc4374b4d9366 0x21325dac3331292)) (q (w 0x2ed25ffc86f0be6 0x1044d98b4d0256 0x1f1c2fa87dc969b 0x21dc2fa884c976b) (w 0x2ed4628c3331877 0x197a5a6c041169a 0x185c682cb170c82 0x208c5ff8c3b14ea))) (q (q (w 0x1045a6836d06ee 0x24b419b87c8969b 0x2d365a682630082 0x234a683c3370f89) (w 0x20f43b685f50256 0x1f5c19988709a13 0x2c62020c041169a 0x114406f83cb141a)) (q (w 0xe46138cdf18b2 0x142c28a850d0272 0x206413688e50ff6 0x31ac2ad89b51332) (w 0x12ac46082ff120a 0x31ca5a6c3110b5e 0xf2c22881af02f2 0x337c62c8c2701be))))) (q (q (q (q (w 0xe428585150a1a 0x1f9c49e826d0272 0xbfc4828c6b11ca 0x215c2ad89b51332) (w 0x12ac1d48b4d0bea 0x1bac59185af0dda 0x13c30140398622 0x23942c680cb01f2)) (q (w 0x156c25584c51332 0xe462846038a32 0xe63758b230b56 0x24f642d85f511a5) (w 0xdec1bb86c9183d 0x1a4c49e85ab0072 0x1bac0028b23176a 0x5e462140398082))) (q (q (w 0x116c0d781b502e6 0x1f6c61380df08a2 0x4e428585150a1a 0x1f044cc88e504da) (w 0x12ac1d4890518d6 0x1efc2ad895f0d26 0x1bb43e986eb19fe 0x10320b9c0050082)) (q (w 0x5cc3e4426d87a6 0x1dfa0b9c0390662 0xcdc0b943a98be2 0xe602083a30072) (w 0x17d4463812b11ad 0x2172020c8410be6 0x1f640208173866e 0x17d40b940418072)))) (q (q (q (w 0x1f6402086eb11ae 0x190453040418072 0x235c45e8b1702e7 0x210442e85f5136a) (w 0x185c3758d04881b 0x17cc2fa88c711ae 0xdb453a833710ba 0x233c3ec88410082)) (q (w 0x4ac3ea40398072 0x2162020c7c50fba 0x1b2640f88610256 0x1b223edc12b1021) (w 0x1f72420c041066e 0x21043758861066e 0xe42f785eb0bce 0x284449d87be9083))) (q (q (w 0x21041be835505fe 0x1f2249dc0390bde 0xddc49d8a119292 0xe601c85ef1082) (w 0x98c420c3110671 0xb2e16682ca9277 0xf0c2868bcf0dc1 0x314c262866b1332)) (q (w 0x12ac002896919be 0x230409588b8969b 0x24761d8891c979f 0x17d413189b3108d) (w 0x21dc0958bfe9367 0x310e4d985f504c6 0x1fd4572820d11f5 0x31462f9826305e2)))))) (q (q (q (q (q (w 0x344628812b1659 0x17d42f98263179e 0x3d4621855b1366 0x31462aa80df01de) (w 0x2fc61018bf110a1 0x31442aa84ab0fb6 0x33642ad8bcf0ad2 0x31462f985f51366)) (q (w 0x17d45e78bc90ff5 0x320a5e4c9b30be6 0x254417d853d0a5a 0x2ccc04e42c98592) (w 0xb2c2c1853d05f6 0xfbc02a806108c6 0x75c06c8787038e 0x2f240c582c903aa))) (q (q (w 0x80c68089150756 0x232c40c85ab17c2 0x17bc1318d0918a2 0x33b462186970aaa) (w 0x33642ad8bcf0ad2 0x2762f985f51366 0x19620e3c915194d 0xdb43fd87f7162e)) (q (w 0x19044ba42c986fa 0x4cc41242cb962e 0x12ac4728a2b081a 0x17bc48e82b104c6) (w 0x21c4165887685f7 0x98c30182fb081b 0x24744d985ef0bea 0x307c365859c85f7)))) (q (q (q (w 0x230434985ab0406 0x28ac16588cb1032 0x29d41b6837b0956 0xdf41bb89bf19e2) (w 0x15542ad840d0592 0x29d44df82c905f6 0xd541b6837d06ee 0x17d42f789b3013a)) (q (w 0x245204ec2630be6 0xb261d5849f1306 0x2182165cce50755 0x23ec30242fb8662) (w 0x3bc3f382f1041a 0x23aa178c85701be 0x31c2206c9d5194a 0x25a2301c15901ea))) (q (q (w 0x3322302c93f0b72 0x80c53088510c7e 0x1814438880510da 0x15a40ac833905ea) (w 0x33642aa855b0c06 0x2fc440146598bce 0x15a42aa84ab10ae 0x80c16446cb8ab6)) (q (w 0x1b245e787db05ea 0x156c17886ca8593 0xb242d786590662 0x33642ad8569013a) (w 0xf0c392840c8593 0xe2456786fd12d2 0x275460c8295071a 0x31fc43b860511d6))))) (q (q (q (q (w 0x235c43088930662 0x159c04e81590592 0x21ca164ccd90ac6 0xbc630085ff03f2) (w 0x196600283c380ea 0x27430186c98956 0x1b2e66c855b0aaa 0x37c07780d10fcd)) (q (w 0xcc442e88571166 0x17c43658135000a 0x156c2aa809d0592 0x31142e240d199b2) (w 0x180c30288390d26 0x8742ad85551046 0x34440f83310446 0x34601c8cd9013a))) (q (q (w 0xddc1be89bf0d91 0x27601c80d1013a 0x239406781291699 0x235c4608c7f0ab6) (w 0x17cc2fa85ef1876 0x31ea067c15904c6 0x5643648cd90ab6 0x1bb43758039019e)) (q (w 0x156c66c40cf813a 0xb262fa88c101a3 0x215a301c3311645 0x181666c855b0662) (w 0x1b2646585eb1189 0xe406782c90c09 0xe604e86ed0dd6 0x27632f864114e9)))) (q (q (q (w 0x26b2067c201162d 0x123467b42018796 0x1816246865c8593 0x33e2365c5350da1) (w 0x187c14647db891a 0xba61748a2c904b 0x332a459c63f1735 0x1a1460f48fb848e)) (q (w 0x25d62408590923b 0x1b324d6c6b11961 0x1b324dfc6230a92 0x312c18a491d923a) (w 0x16745208c9a9457 0x21f2516cb3f1992 0x26b43694b33887e 0x1b324d6c3710da2))) (q (q (w 0x89c18a4b339666 0x5ac01e85c4969b 0x21125cdc08107a6 0x88c67548458dd2) (w 0x2f3e34d8d009793 0x26fa5f8c6e91811 0xecc4cf49bf8d26 0xf1e1d783c6933f)) (q (w 0x109a604c6b518b5 0xec441744278762 0x310e0418ca8905f 0x1d3a4d6c6931359) (w 0xec461343af875e 0x183e2fd860e8e9f 0x1f0a1d8c3b11805 0x1c64a47c397e2)))))))))) (q (q (q (q (q (w 0x2c064cf8b00800f 0x2f22601c005196d 0x12c4174bc98d26 0xb4e08182d2905f) (w 0x1322613c1fd167d 0x1ac44124c458326 0xdc4412c6d10da6 0x314e59f8c9098a3)) (q (w 0x316e357852d14b5 0x1b52629c1fd18a5 0x122c0084c718d0a 0x6041a94c7b892e) (w 0xd4e0bc81d28303 0x97a641c2290631 0x324662b82c9058a 0x1f9a64ac00b0022))) (q (q (w 0x86a64dc7c701de 0x17cc3bf421b8946 0x17cc4084ca58efa 0x179c42d4ca79006) (w 0x22ea654c76d10b2 0x1f5a658c8570bde 0x33963e38cb78bde 0x21825a2cb450f8d)) (q (w 0x2302675c5eb0bde 0x200a678c8570bea 0x207a67bc8190bea 0x23ec37349b39366) (w 0x1b9e2ad8999050e 0x33e642e85f511ad 0x33fe29685710b39 0x33fc62985f51631)))) (q (q (q (w 0x24f42d58201184e 0x7f4591869319d6 0x295e2458a5698a7 0x307a680c42d078d) (w 0xa8e2d58b590546 0x2cd260fc3ef0771 0x21c2682c12307ba 0x22ea684c86f0bce)) (q (w 0x173426d49339266 0x1f542f387d69a17 0x2694558828c9a1b 0x179c41e4ab18d2e) (w 0x441de4d0f9072 0x1b22688c0170036 0x19dc36846c991ee 0x341420346778d0a))) (q (q (w 0x211c2f888389a27 0x21dc2f588709a2b 0x346604487dc9a2f 0x2e5268dc45b0e9d) (w 0x2e565fc85911552 0x57a094c12902bd 0x1abc43e4d1d8266 0x316401e8b429a3f)) (q (w 0x34862d583cf132a 0x348e298854318e5 0x349608484bb12ad 0x29b256bc54715ad) (w 0xf3c4ca8c59007a 0x133a693c5ab0a8e 0x34a61ec89f9007a 0x25461d582e512a1))))) (w 0xecc25883851515 0x164423f84271332 0x23fc55b15ce 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1324114371378741267),(4,1744450652739424340211057626759172),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,515044718053547161499015979150),(26,1108007568822427798),(27,66800826099900788803485832),(28,16979255381),(31,127008962683044),(32,77380587354597864560689176),(51,59848285192545700758487175),(57,436871705521192977),(58,32039744336098753486462996),(63,7674638256169058181253),(70,1139534415078768788),(74,1013431976714305681),(78,633901773564598946089993109666),(79,9961593115210722435078),(84,981897982155915292),(87,1040433780048076967),(89,9445746397715132317841),(95,114362498228377),(96,121501739794500),(102,10404224882845128286229),(103,77380587593330981109899426),(104,53332153114649),(109,716156463458975889),(112,168797668150216573936684183442075429158916),(128,207993875794555023565875363844),(137,125908847091925),(146,119989023840504593755922457),(148,391830761445163027),(149,9445872508951535780002),(160,84023517582448072386084882),(169,8302025724603659403412),(170,51682885287961),(171,9445872510601273245907),(182,127006747459719),(185,9445818460258180661423),(189,1099008066820137156),(192,75565944255605904046964895),(194,1153054011597389993),(195,125908847075476),(196,144296340689158281091032394228289358675972),(202,34088417484825),(203,1842030525603495980),(204,837758051981418645),(207,8449559153044570308740),(208,436900847075713049),(211,1035950524204638342),(217,8412530502476195242009),(225,132506252247176),(227,633898144831560017970482905247),(228,1031445275242569881),(252,67076786634805),(256,1139544861513105613),(260,15033098307),(265,262474119626695511910847709250),(266,1153045214430617760),(267,224307217989731),(268,213861857525859),(269,8892118866382264983697),(272,102266662445202),(280,10773348923201055662084),(281,563017029469773901),(287,810742502202318980),(288,8117526753722108256404),(289,1026919682362613892),(290,1026919682631049348),(294,12027628455864977121286),(298,10847144907794660253702),(303,95668787273862),(304,126455515504774),(310,1099005318040723589),(313,131956697989216),(316,1806001728584532012),(320,2150170653798360943369593620054020),(323,6308741158),(325,47833453936665),(326,102266259734690),(329,68725651152941),(335,6198822165229935296552),(336,1153051809486839968),(337,73753182900152591254454440),(345,3288719382),(346,8389484636),(347,401455),(349,3355828239),(351,725163659088871452),(356,1153054011261837488),(357,5192923329947298450621701781995680),(358,1153024870445277344),(361,67103500276667713489936531),(363,131401304367238),(368,761196308224721044),(372,72845455265533977341075592),(373,102266461036706),(376,12080472146),(381,131953542955048),(391,131407076245678),(397,3468379737510098706453),(403,1085493418707820751),(410,125908376821907),(417,262474118076930293647676858374),(423,1099008066954502340),(424,123709487833223),(425,67103463518288104782012566),(436,103915996954786),(440,1139514621251829917),(441,8302025743298779676831),(448,9445872508950931742893),(449,9445818463005751771311),(450,1842008532686258180),(467,47830433603591),(468,1026900988382969969),(470,80273342496835),(471,32040223973969267557703684),(472,262474421489161483201370275844),(474,216060880781411),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,445684711415629341134871011348),(483,3689691126247949647876),(493,1026937276964839556),(497,1468229558850871302),(505,999917328669024391),(507,1040455773166313607),(508,1035945575865442438),(518,88255274563517779733061636),(522,15053020595190753755202),(524,923326993851793540),(526,17614299348536116937945032780763291652),(527,932334193106534532),(529,53332152991769),(530,986377388634980484),(531,3763487110841554223108),(532,119860593524899),(539,170161456337575601869779096912309474443270),(546,1153060606586691772),(549,76473782561672966145056988),(558,4058707082415199346758),(561,1153060609606779061),(562,127008023118020),(575,279805280065956296231785381892),(583,7637744768020833747080),(585,3557023769),(594,77380144857966263972266129),(602,14351972260597132320786),(615,120960574849172),(619,1130537661654278292),(625,9445746397716005126301),(627,122060220711062),(630,123709488226454),(633,127008023158934),(635,14757823148216879308818),(636,4612109407376003186714),(641,20605184100368234344513846969725632540),(642,3136131157709478371345),(643,68723033743380),(678,1135030266232471708),(681,1153045214564835488),(702,1008928926440472731),(703,123160269340830),(705,130857387475110),(714,1085493419378417797),(723,68723436593188),(724,138554573168781),(726,15436906723),(729,37782953708079925550268453),(734,9445872513900143747260),(737,129757741613220),(740,17614299348536116937945032780293390340),(745,4501505510174120886311),(751,68725181653069),(753,77379628132933025953734813),(764,67077122302031),(769,16107995317),(770,1153054011731837135),(771,8389255239),(773,68727060865116),(775,309519165997544756919495245870),(778,13429734148748914294828),(789,1080994217999302828),(790,1135039063399170220),(791,1135037413527748780),(798,13503521126143398363182),(803,131957436235982),(804,131957436039342),(805,131407076188334),(812,54404871998978189311549460),(827,1153060608063275196),(836,1153060607123661005),(853,15053097165180512075842),(859,108312969494662),(865,68726725247036),(866,563000534513369133),(868,16108011748),(869,77380587633871626173907101),(873,1153060608667254972),(875,436896997308620825),(878,123314123377393965663068182),(883,1040384846075674686),(889,1751936540138848260),(890,2550390809),(891,1769950938648330244),(892,1787965337157812228),(893,414377898519330836),(894,1751958533056086060),(895,1823994134176776196),(896,4462635249165255850931743397904516),(897,8389492828),(898,19948751844240868136501252),(899,118780872914772391302365250),(900,1108007568553951367),(901,3318031),(903,382828510462550021),(905,37480611401557446362439708),(906,3350807),(909,3318043),(910,88521222914078),(913,3318049),(915,3252517),(916,2028404386586195586886435954900998),(917,3186983),(919,3252519),(920,252559716987521837668862312452),(921,1769972931565568044),(922,14352044320389790793794),(923,1783483730447679532),(924,14499618272979467206722),(925,1819512527466643500),(926,1108020212937572502),(933,139104395829405),(934,1008898681883779112),(935,32040297760945562395926534),(936,33853944789819434383802372),(938,3252551),(940,14794766178158820032578),(941,119688268305299409180672066),(942,14610298737421724516418),(943,14942268070955837972498),(944,14647120165776485146642),(945,122060220211335),(946,277330608654923736974124138512),(948,125908847075538),(949,68726255427661),(950,15436906537),(951,3252585),(953,12876304794493026664514),(956,3318111),(957,80273342496875),(958,756685010740740136),(959,1026900988382969956),(960,954843394345042004),(961,1134987379439861884),(963,1080944183911415920),(964,277331515939669825596911108140),(970,963850593599782998),(972,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(977,711654512695975969),(978,657604719426961424),(981,1139543212245663940),(982,1085494518890045575),(988,68725584339012),(993,9335137992516516233392),(997,9335137994716412084412),(998,810728206269186100),(1005,1153054011597578447),(1009,1098996520873787525),(1013,114362364010649),(1014,9335065928322052685958),(1023,436896998047211552),(1024,125359358738473),(1027,7933032305682778628231),(1028,711649014467035166),(1035,1031445275242373253),(1038,55528894308372),(1040,1153060607123431581),(1042,633901773675301922483006193826),(1043,436899747228540953),(1044,125908377272456),(1045,594282856124500891624589729940),(1047,3689691127350883926025),(1049,1153060608197492941),(1051,454892702778163205),(1053,47833453633555),(1055,9445818463007295275182),(1056,11275534389),(1057,1085493419378909320),(1058,1139543211977056432),(1060,127008022667411),(1064,9445818456959444811936),(1071,68725315878991),(1075,9445818464106740195533),(1082,807167736801559851526183862278),(1086,633901773896676373164203933900),(1088,77380587588826834210037908),(1090,5838905375),(1092,7859069664260307075112),(1093,7231560576637681737748),(1094,1080990366486618164),(1095,1139531666433941652),(1096,131956697628724),(1098,138554573095036),(1100,131956697890900),(1106,68725584339004),(1113,1108018014988288207),(1119,6936696433977169444957),(1124,14647106643978392584196),(1128,59849059631501881341321236),(1132,37480611392548597035008028),(1134,132506252263620),(1136,8389378110),(1137,8389378079),(1138,51682885672982),(1139,4094124070),(1140,6308913214),(1141,46733271146521),(1142,382835107532316694),(1143,8389402655),(1144,47830903496724),(1145,4462669916623847844076646281920645),(1146,51682885394454),(1147,16108011621),(1148,4161183766),(1149,127001042673703),(1150,563003285574426644),(1151,73751411787513494880026761),(1152,56826191963905616159858828),(1153,1098999269652856979),(1154,5839167519),(1155,1098995421160833157),(1156,117112082702469),(1157,270245118056046617),(1158,8744567407048492089396),(1159,8744711522236567945300),(1160,9445872512251077689564),(1161,1134995625105686558),(1162,105014904504479),(1163,12950091770787864870978),(1164,88520954478622),(1165,1153054010859307228),(1166,5192923329947888922090038879420584),(1167,9335151512112632447172),(1168,1108012517094514854),(1169,127008023134358),(1170,8389509214),(1171,68725785616399),(1172,7382745171),(1173,2150098843603384418182525842767876),(1174,12147032088),(1175,1098999269653364941),(1176,1013431976714674336),(1177,126459139850336),(1178,132506252263560),(1179,88520953937948),(1180,57429843203460139597349006),(1181,10200981545),(1182,131956831748198),(1183,3557064724),(1184,120960574922900),(1185,1040455223410417811),(1186,1153054010859290784),(1187,9445872508951536042172),(1188,10268082216),(1189,262470492037476332793191841836),(1190,47830433693704),(1191,109407715909714),(1192,5192923329947298450621701312217233),(1193,5866771764703707332743),(1194,62129319952446),(1195,1139527817807241364),(1196,13758939272),(1197,1026940575633997924),(1198,1108003719927292039),(1199,131956697399320),(1200,9297843613625530097688),(1201,810736453881167924),(1202,954851641957023828),(1203,125359359328352),(1204,47834460618772),(1205,68727060881470),(1206,1013428126947205270),(1207,6510305342),(1208,8191250673024489439367),(1209,1139534415481462938),(1210,436900846203306001),(1211,46733808001044),(1212,132506252443808),(1213,74357793383910846921818278),(1214,131951596724248),(1215,1153054010858872985),(1216,1153054011731746985),(1217,9445872508950126370985),(1218,51682885484566),(1219,563017030140600349),(1220,117111746961556),(1221,125908376780947),(1222,8389361724),(1223,1040449725515841574),(1224,8389492796),(1225,554661822473859659052858130574),(1226,125909249728676),(1227,74357940935341591244529842),(1228,53332153090118),(1229,45633759518740),(1230,2271904730338006202848682145497134),(1231,32039670540121858879045636),(1232,1139543212245663908),(1233,76171329727819428086251716),(1234,1139514621721690274),(1235,4026966052),(1236,1134993975838171159),(1237,1139531116677685405),(1238,77380587539282836839481501),(1239,76473634987712128721838227),(1240,4161183782),(1241,16979919011),(1242,436895898602479645),(1243,1153018272368025661),(1244,77380550699847784177729740),(1245,508960090515308561),(1246,77380034168463832845778996),(1247,9445872513899338244253),(1248,114905475416096),(1249,8855500112655790506084),(1250,77380550699847784177467564),(1251,67102393593621030745907350),(1252,9445872513900143747292),(1253,436871705521209361),(1254,83015275585556),(1255,563017029805252677),(1256,81919790981188),(1257,68726054076475),(1258,46732801245209),(1259,563009333223923732),(1260,130857387614374),(1261,75566055071195379098968221),(1262,382835108740366361),(1263,382835107532365849),(1264,1139536614974136489),(1265,463904849231339545),(1266,436895898602283028),(1267,53332153114694),(1268,436900846605959197),(1269,563003286043729945),(1270,108308070047826),(1271,22542136057863),(1272,81915763957782),(1273,1139534415682830489),(1274,3557081110),(1275,47833453740054),(1276,1031448573777313925),(1277,131951999451199),(1278,238708374114467845),(1279,66497856775239681491239059),(1280,62870636653085369849487502),(1281,68725651243059),(1282,563000534983155732),(1283,11207688245),(1284,963862685744357416),(1285,1153045214430625945),(1286,66499000599473590939918484),(1287,1085491218409136281),(1288,98959536488472),(1289,562996686222671901),(1290,8191075032088595030158),(1291,1108007568553975958),(1292,563017031214342189),(1293,113260906021007),(1294,67626274054214),(1295,1099004218328064164),(1296,1098996520874180756),(1297,563017029335293981),(1298,1153054011731583152),(1299,562997787881611284),(1300,562997787881611289),(1301,2150098844208290090384954042236934),(1302,77380587521246447157895220),(1303,68727060881502),(1304,562996688168656921),(1305,9076811512392852299974),(1306,1108009218089869510),(1307,103915527094429),(1308,959382182505652377),(1309,33551491928950896100589612),(1310,8389320735),(1311,1153045214430601376),(1312,1153060607928934560),(1313,9445746393866908729503),(1314,9445818456958974943392),(1315,9445746390018416705693),(1316,68727060865084),(1317,1135024764445753439),(1318,75564874335441879278280861),(1319,1108012517093662791),(1320,62871448287302216013889668),(1321,5131994375935777747448446611333268),(1322,1139534415078768836),(1323,1013430876330262687),(1324,1108012517093875847),(1325,42540427933790804778689814218214654105),(1326,77380587570812985120686244),(1327,9445872500153832145056),(1328,1153054011731746992),(1329,127008761372838),(1330,127008962699430),(1331,16107995177),(1332,7674638256169192398983),(1333,127007552766087),(1334,66497856797758229383905413),(1335,8781650092015765151889),(1336,1099010815599329485),(1337,1153045214564941983),(1338,139100905914530),(1339,562996688168853533),(1340,1108016365720871110),(1341,1085494518889906311),(1342,114362363740231),(1343,9261364533069014925476),(1344,102266460979345),(1345,76171181775500138817142804),(1346,68725315715103),(1347,40546078726349731936860903593536077972),(1348,1787965337627713540),(1349,123314603042287727034376258),(1350,9335137972172195356817),(1351,1130538760830238870),(1352,144131132672245765),(1353,1008928925903593630),(1354,7932901679850289528979),(1355,968373436358566035),(1356,981902380337037398),(1357,279250666902462485),(1358,490942942623146004),(1359,125358687567913),(1360,5838979091),(1361,4160954387),(1362,68725181423645),(1363,53332421550148),(1364,53332421115933),(1365,53332421550112),(1366,5570543638),(1367,17594266624020),(1368,77380587498728999716487330),(1369,423386199231766547),(1370,990910129817165981),(1371,7382769695),(1372,98967322140813),(1373,139102516822221),(1374,127008492937429),(1375,27490542338055),(1376,6308716575),(1377,72845344589573134576918664),(1378,122060220391559),(1379,563003285440167968),(1380,16912310332),(1381,32038784983802034472189980),(1382,1098999269653364757),(1383,32039854985043497655459884),(1384,968387732626989206),(1385,68725651243067),(1386,68725651234845),(1387,1153060608667197597),(1388,1067478470241157318),(1389,51682885287958),(1390,50583642480708),(1391,1513271053555212304),(1392,981901280825409620),(1393,9445818437715709124753),(1394,9445872497403442266260),(1395,876638),(1396,6308741179),(1397,130857387704535),(1398,1085476375001964680),(1399,67076719501344),(1400,16040018014),(1401,8043748802220791185540),(1402,132506252386461),(1403,225202523840102409),(1404,8523395679379461947524),(1405,118210788319255),(1406,67076719501374),(1407,7382483003),(1408,20771337617170997999964174930765987844),(1409,2271899778577775274351287710793772),(1410,15053047628335000698926),(1411,127008023117960),(1412,1153054009650970799),(1413,9076883578782177681577),(1414,1130538762374013126),(1415,14942340134597927993410),(1416,14610298741271156064322),(1417,8855450585157538005104),(1418,382823562593148953),(1419,132503634845858),(1420,1080983771162443888),(1421,118211795656837),(1422,1108003719927685279),(1423,1026937276561686660),(1424,9076838540037124849798),(1425,16107995304),(1426,13960265861),(1427,1026937277233332422),(1428,9002970490152766840979),(1429,9445818463005886242992),(1430,131952670900252),(1431,72845455265533977341075596),(1432,963857187447447575),(1433,633901773896676373164203933905),(1434,47834460635158),(1435,2271899776764091374508365482336317),(1436,17614360195764927892965315670062546948),(1437,7674638256168252850309),(1438,454914145603756037),(1439,1153045213557817503),(1440,549707643026093256057979797638),(1441,1139534415078654100),(1442,125355601100824),(1443,50780751195580227617062952),(1444,9445818459157528420528),(1445,64985961599428849659052072),(1446,270245118056177705),(1447,68725651185693),(1448,68725986730013),(1449,7785255666367503343748),(1450,1139514620848177180),(1451,9003096601389706944685),(1452,1099008066954502308),(1453,7859128219301800099880),(1454,62128715882575),(1455,633898146381262183640384176297),(1456,5838782483),(1457,1153054011597529264),(1458,563003285842878496),(1459,8389509182),(1460,1153054010859307168),(1461,52232909922324),(1462,563017029335531597),(1463,47834259308569),(1464,1139543212715376797),(1465,15089819494550180372486),(1466,981897982155882520),(1467,32988905840665),(1468,4026966036),(1469,74357793383910848532627591),(1470,1098999269653364869),(1471,117111948681414),(1472,123709689569415),(1473,1153054011731607661),(1474,238707824627228694),(1475,436878302859436054),(1476,68726054076469),(1477,436895897662758937),(1478,51682885484569),(1479,127008694296791),(1480,76473413523137769741950997),(1481,8855432568010047725680),(1482,2271892348217235021432845215440912),(1483,712735),(1484,53331682918431),(1485,73752924623179625616556165),(1486,120960574529669),(1487,6510272579),(1488,1099002018432434381),(1489,1013430876867518624),(1490,130857387729111),(1491,7896165820435117408342),(1492,47834259144711),(1493,1139543212245614780),(1494,125908377288852),(1495,118211392823431),(1496,32040113311524172215820309),(1497,8187830325),(1498,131952670867480),(1499,125908511531156),(1500,1108003719927357575),(1501,119989023840511190087385094),(1502,130618134431408136),(1503,77380144799411770892746909),(1504,60479448473622),(1505,9335178530960543547549),(1506,9445872513900345000093),(1507,53332421533776),(1508,139103590178928),(1509,8523413693780387496070),(1510,9335151512112766689444),(1511,125909249466501),(1512,131400028921943),(1513,125908377297060),(1514,139102651064525),(1515,132505044287624),(1516,8254898198),(1517,11207688214),(1518,6509813785),(1519,1108012517094137991),(1520,1139536614974202029),(1521,7382720599),(1522,563012082741289047),(1523,60478978252825),(1524,68726859505751),(1525,7382482966),(1526,9003042556543770403012),(1527,549493036447842323),(1528,1139543212245655728),(1529,262472003526792244406432153644),(1530,53332488675408),(1531,9261364524271848161428),(1532,53332622811168),(1533,262463237744553761983627837444),(1534,1085498366040055973),(1535,125356406538292),(1536,1008926177124515936),(1537,30830818516475327010717700),(1538,3557154854),(1539,6912647215),(1540,76471790025011701868167220),(1541,711654505246302225),(1542,954848886466486293),(1543,21102883240471624360655108401191656073327761473588),(1544,309517049787042102961597030453),(1545,120960574496901),(1546,990909029970133125),(1547,1022421581635739802),(1548,47832916992025),(1549,47834258989081),(1550,51682885648403),(1551,1040440926202380420),(1552,7181320242),(1553,130857387212871),(1554,77379554490085665703985309),(1555,1153045213557809305),(1556,114362498097297),(1557,16912310364),(1558,56629010014249),(1559,382835107062530056),(1560,14610321264214611951655),(1561,262473513614020486333089488900),(1562,68726725238869),(1563,999917328065093785),(1564,1652879341253935148),(1565,131953476304948),(1566,454896551270432809),(1567,17614360195764928003663795611616092181),(1568,262463237744553761984097738756),(1569,9298240002965606924421),(1570,3136252770842604445716),(1571,14647012066189006544900),(1572,770107),(1573,262463237744585285533027155974),(1574,59847953106111429574983815),(1575,6308732987),(1576,633901773675301922482066571421),(1577,77380587588825181116948633),(1578,604186074244249544311061151885),(1579,132506654990502),(1580,76473007717332334281031812),(1581,5192923329948036491541780325122201),(1582,436899746557763616),(1583,88517128732696),(1584,981897982156111924),(1585,1135026966690889852),(1586,1035947774888738918),(1587,1080952431926181916),(1588,1153054009718079599),(1589,47834259169287),(1590,15089828512195668254741),(1591,88517128732700),(1592,9335151509363719110844),(1593,981897982156013608),(1594,6641539518845151330325),(1595,563000534983155748),(1596,32040297805993102333558828),(1597,123709689569413),(1598,1085491218543354009),(1599,8855247886883912065045),(1600,810733705034899477),(1601,238718270792957957),(1602,144128933447737351),(1603,1085469776657326242),(1604,72844643581776435227148424),(1605,6420241645857945133211),(1606,75566903486297736943493277),(1607,108864805871769),(1608,9445818460256972636294),(1609,10847144917140509089798),(1610,77380144826431169566670981),(1611,15089819494548301324294),(1612,67077793103919),(1613,6198808653876867432469),(1614,76473450434699699634307231),(1615,9445872508951536042180),(1616,633891798266001797567702925336),(1617,1085498917272559790),(1618,1026913083816198276),(1619,125355601149982),(1620,15436906664),(1621,32947139568993738032529436),(1622,9076883578784056729766),(1623,9335178533710396661980),(1624,126458870956128),(1625,68914417101837637952241694),(1626,1108012517094113391),(1627,126454038077464),(1628,564564738657337358550276563076),(1629,67102393472023290916790414),(1630,1013431426018943123),(1631,1139514621653581852),(1632,67074370428967),(1633,19948751938817560292696068),(1634,3136315801445440061445),(1635,132506520756388),(1636,9335065932723052249140),(1637,127004733988935),(1638,76171329727819427079618756),(1639,135805055565988),(1640,11207589910),(1641,2535563671855448907461402672087084),(1642,9445818456959310471328),(1643,68010231796101449700802584),(1644,51682885672985),(1645,66499000473372251483439244),(1646,2150190453584585906418744278794244),(1647,2028451434957260068077355105665030),(1648,62871780364728738858016904),(1649,8117288054694178029629),(1650,126455112728600),(1651,37480611392548597034950684),(1652,37480611401557445557133340),(1653,16107503719),(1654,391859900382519321),(1655,139627533044989972),(1656,131956429095008),(1657,5071072874953927396989990335668381),(1658,1013402285939949598),(1659,131952670916638),(1660,16107503723),(1661,42540367064262750699290301648612876445),(1662,51682885648391),(1663,9445872500154771439775),(1664,3689713644246086500356),(1665,9076838540037124710535),(1666,109411541114965),(1667,11342733336),(1668,126459139489844),(1669,499956189795901522),(1670,126459139260440),(1671,15436906659),(1672,124809201172684),(1673,882788549220032597),(1674,16107995299),(1675,131956831846452),(1676,1080956828496298008),(1677,33551602663466231138934790),(1678,391830761445163015),(1679,633901773675297423283573186764),(1680,76473081517835373134643368),(1681,9335047913926496157736),(1682,139102516387987),(1683,5132021627240884795634275759423645),(1684,1031448574247477381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693661,get4 s2693661 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693661 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf462882e70755 0x1ffe3ff859098a3 0x2a2a695c5f5114d 0x34b62c688750962) (w 0x6d2697c5f3113d 0x75a698c08f022e 0x14f45704d33814a 0x11a40624d358a5a)) (q (w 0x134269bc0a503ae 0xb1c1464d39823a 0x34f63188bc09a77 0x151c29885430151) (w 0x16ac11c89f88153 0x14e42a087ee9a7f 0x350e2b888509a83 0x1cea6a2c5f11021))) (q (q (w 0xc5a6a3c35706ba 0x308c1454d498602 0x2f6c09a8beb0c62 0x12cc398428b826a) (w 0x12cc610873297b7 0xcf412a87310e5a 0xae401183a7052a 0x3064196894d16f2)) (q (w 0x4d400282ff127e 0x28b63768a2c9847 0x2b6c47dc8fb1781 0x21b42ad8d4b8846) (w 0x2e5c0ec8805145a 0x4726a6c13502be 0x133c34384bb178a 0xf3c37685390ed2)))) (q (q (q (w 0x24fc57b8c229a9f 0x25346a6813505fe 0x4244ff4af78b96 0x13741c68bda93ff) (w 0x4d40028b8d15b6 0x156c09a8d4a97b7 0xb6464581d49a97 0x1cc2645c46b08d2)) (q (w 0x13415e87d5106e 0xcac55086e30c4a 0xb2c1c389151362 0x1b4c19c86a304c6) (w 0x1f0462f83550da2 0x1f14002888516f2 0xe43e7869505fe 0x29045ba42cb8f92))) (q (q (w 0x1bb429c82ca9a9b 0xe43e785cb0b0e 0x18a45ba42cb95ee 0x176c2ee83e7015e) (w 0x1ac435786e10c62 0x1b4c33b867d0d46 0x21c6704d518da2 0x7a423e879f05e6)) (q (w 0x16343df8b7503b2 0x151c29885430b1e 0x1f3c34a8d510a16 0x35463e9855b0072) (w 0x1b9e2ad88e90dcd 0xcb46a9c05109c1 0x1cbc0034d55827e 0xe3439d87370dfe))))) (q (q (q (q (w 0x20dc6aa881d0dce 0x156c627803f0faa 0x24fc1128b79052a 0x142e582cb0fa6) (w 0xbfc01c87cf0fb2 0x1da2003caf70f92 0x6c1db42cb8d0e 0xf641ea8429002e)) (q (w 0x116c258876487ab 0x13844e584dd1782 0x35042ce43d98ab6 0xf443ce4af78dda) (w 0x151c34a84d513fe 0x1fcc44e880f06fa 0x13840ec855515ee 0x14425481630846))) (q (q (w 0x1cc40228c6b0092 0x2214002803904c6 0xe3417f8135065a 0x89c0c44af79832) (w 0x2bdc19c41898456 0x38c07880ed01be 0x356600385cb1aaf 0x4d456d8d5317b5)) (q (w 0x20141018a2c97b7 0x352c4364a2d972e 0x2542516cd59145a 0xbfc0c44951872a) (w 0xe9c3824189800a 0x19f458643a7800a 0x2c3625884dc8e0b 0x61c4af4d538ac6)))) (q (q (q (w 0x1f4c29c800701be 0x356601c8a2d0f9e 0x29ec340868b14b1 0x37c6ac87ed09a2) (w 0x14e434a87c5000e 0xe451687cf0fa6 0x1bcc38680fe94f7 0x12cc60e40ff800a)) (q (w 0x294c09180668e1b 0x9d431882a51782 0xbac12d807d0b06 0xdf40d78177036a) (w 0x1e6c5da83ef03ea 0xdf44ff80ff003e 0x37c3df854703ea 0xe43e787c5000e))) (q (q (w 0x6446964067945a 0x1bdc1c2847f0ea6 0x3554386806701ee 0x1f6400285cb05fe) (w 0x1f2453d87dd0ab6 0x1f02003ca2d000e 0x28b43e48007110a 0x160c1fe8c88800f)) (q (w 0x2bc32082250cca 0xdec1b68a75062a 0x1f1417a8d5106aa 0x22143e083390dd6) (w 0x29ec2c3800705fe 0x26c2003ca2d0f92 0x2022033c38d0492 0x2214376833718a6)))))) (q (q (q (q (q (w 0xa9619b80068323 0x1a2400b8d2118b5 0xa9437685a3042a 0x1a5426c81690322) (w 0x1c08881050a72 0x220410a83d48323 0x12e45a185390dda 0x1c0c8820f011a)) (q (w 0x12e43b48c5a811b 0x168c10a868918c2 0x1a5426c89630dda 0x23604680070a72) (w 0x64621d846b002d 0x1c3436e82b9032d 0x12cc09c8b611542 0xa5417f881d1896))) (q (q (w 0x2afa175c93f16f2 0xbfc175813f827e 0x23419b8cf085d7 0x14e44a2408d800e) (w 0x83c23fc6e90877 0x1d4e003808d0dbb 0x71a53dc1971609 0x1b4436986b10c3e)) (q (w 0x39c07b86fe838f 0xd5c6a382eb157f 0xd540e385470fe6 0x203c41a88bd0d2a) (w 0x19c17f813f110a 0x8945e688b8960b 0x215c5828315187a 0x22143758919066e)))) (q (q (q (w 0x1a54003800505fe 0x11fa3a9c08d0ea6 0x2343a9886d12c6 0x5e4570408d800e) (w 0x246655f8d468ea7 0xcdc4b1cd2b10a5 0x6ba55fc039000e 0x1fbc64e874b0ea6)) (q (w 0x228c06f89191a82 0x1a4c5ac475386aa 0x894487889f160b 0x1ad449f881d1687) (w 0x2d0c18a481d8c9a 0x202c40e8753187a 0xbfc0338885027e 0xcdc4298abf0c9a))) (q (q (w 0x227400380050d6a 0x259401c808d10d2 0x23601c808d000e 0x2eb23a9c2ff1879) (w 0x1a5430b83cf02f6 0x207607b883682f7 0x1a5429884b90999 0x2afe0828786910b)) (q (w 0x207a5a1c5e7118d 0x37c5bc4bcd9a0e 0x2e1261ec355183b 0x185c1514b85825e) (w 0x151c0fa81c698a7 0x12a45664c898d2a 0x2b3647a84dd062e 0x34dc0e7857d03ad))))) (q (q (q (q (w 0x4d44e5457d8146 0x4f409a87c0993b 0xeec08e84d49a43 0x10a400d8011002e) (w 0x34ae34a862307aa 0x16f2696c38f1831 0x79c4784d378d0a 0x1f9c3e380ed11e3)) (q (w 0x1a542a38bc49a83 0x327c35783d4978b 0x1abc4e44c9f9392 0x35462988b749a8f) (w 0x32c26acc6870999 0x29d44124c5398a6 0xb6412c8932904b 0x2e144078915015a))) (q (q (w 0x1fcc30e8c010c86 0x1a1c25c8bc50d9a 0x209413d82f509a2 0x1f4c4368695106a) (w 0x86c3d940ad866e 0x203c0af81d903ca 0x20d441281351a5a 0x32b44994d2d90da)) (q (w 0x19dc33e879d04ae 0xdf45e281170212 0x2b406f8d2d0fe6 0x20d441283370fa6) (w 0x24ca056c3310d2a 0x150c60042578592 0x34b664f8cad8a62 0x278464383830519)))) (q (q (q (w 0x1a1630b86850d62 0xe0e17a838314e9 0x88400980d70fd9 0x1a5435784b90d22) (w 0x12e469c40d78d42 0x1a54422842915ea 0x3c00c82f50a72 0x5a426842218dba)) (q (w 0x5a60fe85850972 0x1332348c685193d 0x1a242148017076e 0x316c3438111020a) (w 0x83c52d88810b46 0x852344c5390d2a 0xfd42f246a1841e 0x161212ec64504ba))) (q (q (w 0x16621fac5990406 0x34c08e46dd8916 0x14e435086889103 0x34ac0ab8a548d13) (w 0x55e29c869507aa 0x5c52dc4290775 0x349440b8687137e 0x14e41ea815714aa)) (q (w 0x12442bb85a082af 0xe061c08ab0937f 0x322252ac3890e75 0x79c3eb4c5b86fa) (w 0x14742c94c878fee 0x5ac25d8b528a3b 0x37c0918c8989a2 0x71c1aa8b79159a))))))) (q (q (q (q (q (q (w 0x71e0fd86951826 0x1e9c17c808519c1 0x348c2c7848d03d2 0x35040fd81c70a16) (w 0x2e5c4018c5b0fce 0xe12566c55b103e 0x347420a876500de 0x2aa407681650252)) (q (w 0x4a62ad859117f2 0x1cc2554cacd1099 0x1441c680eb0bae 0x2e340af8adb1782) (w 0x1f1c09a842303ce 0x20843f3870d0666 0x3ae427855b1552 0xf62554cc131911))) (q (q (w 0xf662ad8ae7026a 0x133c0a38143076d 0x3aa566cc131552 0x71c3ea40eb8be6) (w 0x19345cb83d91022 0x16445fc88871072 0xf662ad858f0a16 0x150c06280a512b5)) (q (w 0xbe425180850a62 0x7a43ea87b5038e 0x204462d87f503ce 0x7642ad8839172e) (w 0x26120e3c85907b2 0x108a1ecc38f027a 0x4d42ad89cb172a 0x221c46383330faa)))) (q (q (q (w 0x20843fa864d10b2 0x79c19987d4930b 0x21bc41087f5130a 0x3ae4b380eb038e) (w 0x251c1bd83771239 0x208630b8695038f 0x1e9c17c84950ccd 0x142c691858f03d2)) (q (w 0x2b5c3f3855b1042 0x28aa410c0eb0c2e 0xbfc09f870d0712 0x4fc5748c4a923b) (w 0xbfc386891d062a 0x156c1aa891d95ce 0x7a43d24985973e 0x6400780150fca))) (q (q (w 0x18c433182f9019e 0x26142de86a30dc2 0x28ae2a3855b0c2e 0xaa606182a9005d) (w 0x28aa0e3c617038d 0x156c2c7858d08fa 0xa8c4384a2b8a16 0x28ac095861706ee)) (q (w 0x20842f789b3038e 0x1352410c0eb0d2a 0xf3c34a8a5d0642 0x28ae2f788708643) (w 0x208434a831118a5 0xc844364ae981d6 0x185c4e4868715d2 0x1812190c82101d6))))) (q (q (q (q (w 0x32b462989a50c86 0x3ac30b86950642 0x32c2190c821106a 0xc844a38cad0fb6) (w 0x3ae07586171042 0x1e9c54080a7005d 0x16340ec81e908fa 0xdec53a8a090b1e)) (q (w 0x207c69187e706da 0x150c2a3850b09b2 0x1efc0f4879e805f 0x12a44a78402814f) (w 0x2c8a190cabb010a 0xddc65f460581d6 0x208638680fe8fb7 0x2e143e380850815))) (q (q (w 0x188c11f8a5c906b 0x28c0ff82a91676 0xf3c17288351006 0x16444dd847d0f4e) (w 0xdec40f8a750ab6 0x2134017837d0fce 0x37c56642a986ee 0x7743e3880316f2)) (q (w 0xbc15481d903ce 0xdf41bb87e7109a 0xd5434a881f10c2 0xbc4c28c3a805f) (w 0xbe075860506ee 0x142c154cd590da1 0x156c1e786950b1e 0x26ec01083a6906b)))) (q (q (q (w 0x156c0b188f10e1a 0x20d21d3c861026a 0x2cb241ac605005e 0xbac49e818f1a4e) (w 0xc4448e8c4f19d6 0x235c44981d90ab6 0xccc43b494790c2 0x25444d64947928e)) (q (w 0x1fec3dd894f8a8e 0x7840f381eb1032 0x1a5442389470fba 0x1a54154494783b2) (w 0x2eb425489988553 0x294201803707ba 0x11f424387a7010a 0xaa42858d230b1a))) (q (q (w 0x156c1ec8803079e 0x1e9a01bc5f503b2 0x7ac40187e7129e 0x207c3e381e103ce) (w 0x5a1ecc1d90d2a 0x17d41ec448784ba 0x18140758947006e 0x31ca017c835005e)) (q (w 0x22143be840307d2 0xcd460980850642 0x1644285847d079e 0xbc67840378b1e) (w 0x1bac591402f81d6 0x1472075c587005e 0x29a43be43218906 0x14a21ecc1f300fe)))))) (q (q (q (q (q (w 0x20ac5e144838ee6 0x1c4548451d8a8e 0x7246098c588a53 0xe9c3e341c9879e) (w 0x16ac2df86c70392 0xf3c34a8ceb127a 0x3ac2c3802f0dd6 0x181609a84dc874f)) (q (w 0x140c01b84b10f8e 0x26ec2c785910f4e 0x3ac01c86b50ffe 0x1364504885d109e) (w 0x161c01786eb10c2 0x13645048bf9074e 0x1b84160863c806f 0x140e33488e9074f))) (q (q (w 0x136c26e804f0e9d 0x1dce08784ce8c7b 0x16ac2df86c70391 0x72634a893d079e) (w 0x24f40e48d4b1769 0xbc01b85ef0dd6 0x218201bc0eb0b0e 0x121c1dd482b8dd6)) (q (w 0x135452986810972 0x33dc36389ff0232 0xddc5f08bcf165a 0x79c0f085bf0402) (w 0xf3c5da85ab000e 0x1bac67581c9127a 0x7642c3802f0d2a 0xbe07580371366)))) (q (q (q (w 0x16442c785111515 0x3ae0888abe806f 0x6120e4c02901fd 0xf3c3f541858dd6) (w 0x56468c8828890f 0x1b1e09c88c88a23 0x2a3241ac68b0401 0x316c053821b14ea)) (q (w 0x86e3e281d90dd6 0x175c21380f11845 0x98c5e0805108b6 0x4d4270870d005e) (w 0x251e1e784049193 0x253e03e80830f0d 0x35424a8c337005d 0x6141c18ca10932))) (q (q (w 0x34340208617079e 0x172c35a86eb12a2 0xbc68385e70bd6 0x144423e85908083) (w 0x17ac2e587dd0d92 0x1062ad802f0082 0xbc19b80070fad 0x307c20340418082)) (q (w 0x34fc0448335079e 0x4d44648ada8a23 0x327c2988c609193 0x4ac0c283830932) (w 0x1ad44118d09121a 0x243637585e70bd6 0x120c332863117c5 0x163c5fc812908fa))))) (q (q (q (q (w 0x156c3ff8ae70b22 0x1ad417a86eb121a 0x564516802f0072 0x156c46441298bd6) (w 0x140948d170907 0x4a60208159145a 0x3c407680e315ed 0x4a44388c2301be)) (q (w 0x564516802f04c6 0x87428840418082 0xcc40174129807e 0x98c49640418082) (w 0x23264be87d68a23 0x243656d85d109c1 0x342419b84831a19 0x128c3d14483805e))) (q (q (w 0x86c375818515ae 0xbc2418617066e 0x2b5c25187a08437 0x79c0f586eb030a) (w 0xbc24186170436 0x106020802f0662 0x144402082a5005d 0x1060208d4b005e)) (q (w 0xfe400b88351575 0x121c442840708ce 0x86e1e786950112 0xa963fb85eb0ff5) (w 0x308a241c55b1219 0x232409a84831aae 0x1b241988d170436 0x104017826309b2)))) (q (q (q (w 0x25446a5895e8a23 0x1a020c5110082 0x104094c3310252 0x2322017c02f0a22) (w 0x2f8a020c6c90436 0x1342288c4b11a16 0xeea41ac4bb0216 0x88c4ca49518022)) (q (w 0x2c242c24985843a 0x118c17382030d5e 0x26960178cb09333 0x269429c82cb0895) (w 0xb2e34a8ca90c2e 0x1002225c6ed0d11 0x33aa344c40b00b2 0xb2e165893d0596))) (q (q (w 0x16124d2c02f1265 0x884412828501ae 0x14e42d6869509b2 0xcc423a82030596) (w 0xbd448d894514c2 0x269429c86eb0596 0x126400840d78d92 0x12cc5594221891a)) (q (w 0x25610580948b5b 0x2f2429c8691195d 0x1f4a105c6e90c9a 0x106020820b0436) (w 0x10210dcbd30ed1 0x35c165802f09b2 0x6145958d2c8083 0x230430b86eb05ea)))))))) (q (q (q (q (q (q (q (w 0x86a348c02f0bd6 0x102a4d2cd4f0472 0x8e44a787871702 0x1da410d88850976) (w 0x14e410585eb079e 0x82e16580d70d22 0x1a5406b83311349 0x82c45d85390596)) (q (w 0x1060208159005e 0x35e341868d1641 0x82e017808d0081 0xbd405682571959) (w 0xbc13989670dd6 0x31f42378168815b 0x1a54374847f1236 0x1a045ef41698a72))) (q (q (w 0xc7c13a421b8d16 0x59c1dc893484af 0x25143d687ed020a 0x304c4d98b230dd2) (w 0x13640b441058a72 0x1040568007020a 0x10426c80070896 0x26641c04105815a)) (q (w 0x2c8c37489451236 0x136419885391366 0x3fa056c0ad020a 0xbc67840cb8196) (w 0xf3c2df86170252 0x2b402085ab0d2a 0x2e041f78400805f 0x1da4442810b0776)))) (q (q (q (w 0x8f401785390482 0x16fc09486250416 0x16ac01f83cf043a 0xbe34a8041015a) (w 0x29e2020c4b712ad 0x1bbc27140ad8c7e 0x41633c84e481ff 0x1312094cb25076d)) (q (w 0x147c2c741679336 0x12641878bfc82d3 0x24aa105c27b082e 0x14ac2cd42418492) (w 0x2a2419642498ae2 0xbfc07180f10482 0xe0633a8c8c8597 0x17742ed806504bd))) (q (q (w 0x19f43418a4c8897 0x19cc33f89a289c7 0xd2c0cd81828d23 0x10a0cdc1c501b2) (w 0x9fc15682a70332 0x18ac1fd83fd0772 0x19cc34984e50e12 0x7140cd86d10da6)) (q (w 0x1da4599404381b2 0x12e429686af093e 0x14b453941998d2a 0x10c14481828337) (w 0x17c4456404381b2 0x14b44f941838d26 0x22d40c186d0838b 0x14b42ce83a10d5e))))) (q (q (q (q (w 0xc7468b41838072 0x2ccc2e28355044a 0x19cc33f83fb0da2 0x118c27484e71902) (w 0x166424f859d0086 0x12f44b98b8f041a 0x1abc20d81c50306 0x166424f819b0b3a)) (q (w 0xe8436840438a5a 0x1674357852d0307 0x1a4c44c419b8a5a 0x10c24f81990336) (w 0x22d2021c52d0b32 0x15bc02141998bea 0x66e1bd86d28087 0xe443541c58c3e))) (q (q (w 0x17bc429427f90d2 0xe43c042899142 0x2a7c42a42ad805e 0xdee1f284e48697) (w 0xdea3f6c5730db9 0xe94369437b8ae6 0x154e2b985529257 0x2c641db8af311b9)) (q (w 0x253e00b801b0022 0x232c30e892b1089 0x253c29e8a411066 0x20ce37685f50be6) (w 0x24ae54c803915c1 0x2ca4b3c68b09c9 0x19cc48840b38ae6 0x41633981049223)))) (q (q (q (w 0x2904214883318e5 0x83c37680430aa6 0x10a41db8af3191e 0x290400880170036) (w 0x1bb410785530086 0x25ce2f587989067 0x248c272857502a1 0x127c58c49998d3e)) (q (w 0x1bb402185eb0802 0x107c41989990f32 0x1bb40218af3076e 0x26963b184089337) (w 0x26b65c080170ae6 0x1bb40218af31336 0x13b410181509337 0x26ce00a84290aa6))) (q (q (w 0x2bcc4cd89ad0775 0x1bb402188331366 0xfb402a89589337 0x26ce33e8a8e935b) (w 0x26cc488873d0d99 0x2f543118ad88d9b 0x125c376853d0d9a 0x1f32366c9ad07da)) (q (w 0x202410e8ae50926 0x47c36684190f36 0x2f545208203041a 0x20cc376899b0a7a) (w 0x10c00d8011023f 0x2c0a846cd8dda 0x1602488c11f0e7b 0x266e27384eb0a02)))))) (q (q (q (q (q (w 0x136a4d6c36116ed 0x57a4d9c9251996 0x2b2010c1630042 0x1332056c69f07ce) (w 0x2d324ddc3d50a6e 0x944cf49c986be 0x59426484c5008e 0x1a3c272499f82be)) (q (w 0xeec2724a5d8d06 0x15ec0e94a738772 0x2a2e1e58b2294f3 0x2272547c5551249) (w 0x1782548c039005e 0xfac54fc21f0446 0x4a2559c8310d3e 0x1a7c42484011772))) (q (q (w 0xbc13f412987d6 0x14bc214427f90d6 0x2afe30b8b049577 0x15b255dc53f1575) (w 0x185c2e34917922e 0x171e111821d0d26 0x22498c53f1261 0x2617f80e901fa)) (q (w 0x1312566c0e91775 0x74256bc0e9095e 0x11ce2738b4108e6 0x28fa572c5ef1799) (w 0x87450f4a3f8a6e 0x9f42e0862d0446 0x2bfa316c223043a 0x15143b94a1f8712)))) (q (q (q (w 0x2bde28b89d695d3 0x3452521c2031485 0x14ac2ce462d8c5a 0x26661f58998960b) (w 0x20f2595c6090e05 0x88c10f85eb14c6 0x2ad629d8ab49667 0x20f4339897b153d)) (q (w 0x87c32685eb0c5a 0x3c15682830446 0x308a111c0150032 0x338c35f462d81ea) (w 0x1e522d4c6090b52 0x3c00a82231666 0x5244b642238032 0x25ee34f897292db))) (q (q (w 0x192254fc9a312b5 0x2cce2f085db05a2 0x107c1dc83bd0c9a 0x25ce4b9897b0446) (w 0x2a7a4bdc69d0999 0x256a54fc64d0be2 0x2a7e2f88a9f0d36 0xedc1d486990999)) (q (w 0xea259dc2230776 0x21c25343a98d32 0xedc3268401080e 0x88c20c841f0772) (w 0x472253c5f50efa 0x134c253853b191e 0xc441dd83b9076e 0xea459d85f50efa))))) (q (q (q (q (w 0x18b43cd43a98446 0xedc2f584070112 0x10944b98a990772 0x1df41118419083e) (w 0xea61d487810bea 0xedc1de82ad153d 0x107c21289731532 0xea43e682230832)) (q (w 0xea62b98708855b 0x268a253c56f0e11 0x2a7e200897397da 0x1afa59dc0330809) (w 0x2d060cb860f06c6 0x2cfa088c11109a5 0xf3c0cf4b4d8406 0x15e401a4b77975a))) (q (q (w 0x234457d815e970b 0x1392468c3ed03ce 0x2bee34f85db08ea 0x425cacd031641) (w 0x28ca5cfc5450a66 0x2ca2519c69f07e2 0x14dc66a4b298d3a 0x34c06c81aa9773)) (q (w 0x3b41b0831c81b3 0x2ca625d8b289777 0x3c45e1c3590481 0x24fc4d389c901c6) (w 0xb4a5e6c2ff065a 0x7742c742d383e2 0x2f7e1f588dc97a7 0x1342088c3d10221)))) (q (q (q (w 0xb146264be18a66 0x15f605089930afa 0x20d25f6c53b0b35 0x17bc46a48358d3a) (w 0x307e3528b6c97fb 0x313628b85df0b25 0x153a629c14509d5 0x42644c4170842)) (q (w 0x2ba579caf307ca 0x278449087cd135e 0x16ac13683f70d3e 0x224461d8d170d26) (w 0x193455e8d16815f 0x11a421e8c6084db 0x14ac630492189f6 0x106c29f88f2935f))) (q (q (w 0x23ce086816a8a7f 0x31824f0c63519a5 0x28963328a25092a 0x3184049849d165d) (w 0x127651281f30c86 0x2be40a7814d14e5 0x29ce005811c944b 0x1af24f1c38f13c5)) (q (w 0x149e5a0860f0a4e 0x2cbe32e82e7061d 0x2b2a5a0c3050481 0x199a646c389071a) (w 0x19044e24b2f965e 0x7524e2ca3706f2 0x12740518c8f82f2 0xbe40ff8ae3146e))))))) (q (q (q (q (q (q (w 0x7ac3d4449d9046 0x79c3f4849d15c7 0x327e3188924893b 0x293e4928a4f09b5) (w 0x7065b381c11249 0x33a650c4991691 0x372067c2e714ea 0xf246304cad861a)) (q (w 0x12dc5198bdf171e 0xc9c5d089ae997f 0x32fc68486990226 0x26ec63049af896e) (w 0x18641a749bb8d32 0xfac4908400997f 0x142c2c94ccb957a 0x14cc3f481e90226))) (q (q (w 0x128c24c87a918c2 0x3356089832708fa 0x1f243d481eb02c9 0x102c2438069010e) (w 0xf3c5db80df19aa 0x21c468b85ef109a 0x121e1e781131996 0x1f243d481eb02c5)) (q (w 0x2c1c0348089010e 0x332e25b89230246 0x15e440281e30b21 0x126423487a918c2) (w 0x1554665847d0946 0x22446848bff157a 0x15bc4dd4487890e 0x345c448826d1466)))) (q (q (q (w 0x121c43689af10ee 0xf426a426d896e 0x186c381823f0a16 0xd3c2e288790c12) (w 0x172c34c85af1812 0x345a243c64d0b56 0xffc26749af893e 0x302661b880487ff)) (q (w 0x30de0f581e30f92 0x332e13f848d015d 0x128c3d481e90b25 0x9fc285847d015e) (w 0x10f463085350fd2 0x33266658cc910da 0x332e436850b1381 0x1824318864f1379))) (q (q (w 0xe1c1cd870316ce 0x9d43378cd0937b 0x48406f803d098a 0x48c51b80d90356) (w 0x74c05d80bd0146 0x208c17989bd03aa 0x7ac3d481e1100a 0x13fc66581d90f92)) (q (w 0x24842a6843d0a96 0x332443c850b10d2 0x128c61d40bb90da 0x332c0f587a90176) (w 0x345a05dc7c910da 0x2b1449184730946 0x21ac402814903e2 0x142c23e8bf511de))))) (q (q (q (q (w 0x13fc43688791242 0x10f42a584fd0176 0x1f2205dccc90a9a 0x17d44a487e91452) (w 0x127c63088770a5e 0x21e421e886b0916 0x2f605d88691992 0x4862458b8f18c1)) (q (w 0x10f405d89af017a 0x14ac2458c608177 0x2fd205ec0bb087a 0x2f4436850b08fa) (w 0x2ee05d826d10d6 0xf3c34c85ab1345 0x16d438140bd9122 0x158460444738986))) (q (q (w 0x5e43f444fd8aaa 0x158428c8509100a 0x24862c885930aaa 0x78c61b85791009) (w 0x1bac53a812a935f 0x1abc4d78920937b 0x128c11087a9097a 0x2c7c436847d0176)) (q (w 0x2bc63e80890812 0xfac5ff826d10d2 0x24824d7cd0904fe 0x123463084bd0d5e) (w 0x2bc23e80bb0932 0x248613f826d10d2 0x195e36a86570da1 0x195c04184430809)))) (q (q (q (w 0x22cc57587cd18c2 0x1a2c25f84bd0436 0x2ffc05786870cf2 0x9fc68483eb0d3e) (w 0x320424e89cc8caf 0x15e44d5891509de 0x18c46308ab7100a 0x195c4c186650c3a)) (q (w 0x2c2c4118a75030a 0x1f2437582c90d3e 0x1f0c4368869135e 0x9b40578bff05ea) (w 0x616684827f07d6 0x6142518ae31241 0x1f0c43689af0f92 0x2ffc13680af05ea))) (q (q (w 0x616684827f07d6 0x2c2405d8d4718c1 0x33c4de8ca10cce 0x61430b88230dd6) (w 0x33a057c27f015e 0xac1d740cf8dd6 0x18c45d2888c830b 0xf3c5798400893b)) (q (w 0xb442f0465797aa 0x192434f83eb0b56 0x1ec20146478c8e 0x22360408b528c93) (w 0x113a490c4171525 0x33ca1e6c3cd012e 0x187c33a867b122a 0xdc43758b71104a)))))) (q (q (q (q (q (w 0xe9e1d386e486e3 0x260e03e83e9128d 0xf3c25d810909a9 0x1bbc25249af8d32) (w 0x14dc63044a585f2 0x5f60be8a94937b 0x2ee20d0c5610341 0x14cc4ed4a938dde)) (q (w 0x29ce0098a7293b7 0x2a52571c53319b5 0x14ac4de4b1f82fe 0x34086853e937b) (w 0x156c3ff453f840e 0xd1c14e8d3a8fff 0x3c4011893e853b 0x3154227434793fa))) (q (q (w 0x1f4407687f093fb 0x30e25b8c86b16a7 0x23841d38c4f0582 0x2ee6352856317c6) (w 0x302652b857118c5 0x1e1a5abc69b16ad 0x88c4234787855a 0x41c08a8786908f)) (q (w 0x1f3c01c87d0986f 0x214c01c88549873 0xf561ea85be98ab 0x21ac45b8a130fe1) (w 0x1a641ea4c619136 0x328655c844e87ab 0x134c266853314e5 0x144c27c4cc98972)))) (q (q (q (w 0x122c20044f9895a 0x14ac29b8c729997 0xedc46e878699a3 0x101a66ac3b90f3a) (w 0x102a66dc3b9076e 0xcf46554ce18932 0x19a435e86c11957 0x2e340aa84dd0572)) (q (w 0x1244fb4b8d826a 0x1f2c69749f78096 0xe4198885306ee 0xf9c65c4ce3805e) (w 0x32440958c9518ae 0x34d429684911923 0x20b41988ce30a7a 0x56400386e906ee))) (q (q (w 0x2ca64ac02f0072 0x3b45de40b38422 0x66e314819a977b 0xcb2111c2231791) (w 0x1f32314c32b1926 0xb044924bc9897e 0xb3c12f4c9391c2 0x1762c1847b00ba)) (q (w 0x211a167c17703a9 0x33ac49e45c78b8e 0x32e629c8d34927b 0x8020bec30d02f9) (w 0x1bbc4bf42018d26 0x129e25e84a692ff 0x276a25ec4bf18a5 0x1bac09549db8972))))) (q (q (q (q (w 0x1a1611186848257 0x316a412c6eb1049 0xfc457d4c538dd6 0x289634f8a2495f7) (w 0x32aa090c4970241 0x17f453d4c5b8bf6 0x71e37581c694f7 0x4a24a7c429129d)) (q (w 0x1bac1c14129843e 0x31463758c508707 0x22645c46d1915 0x4244a04009800a) (w 0x23542f388cc9957 0x50c4828cf699c7 0x218c2fa88de8287 0x166c2aa84da99e3))) (q (q (w 0x32f4682816b07fa 0xf9c1f787870206 0x2cb449e820f07ba 0xe467884ab14ee) (w 0x33da1fec3371876 0x1a0406e8175147a 0x40c0a180d71642 0x24f459185ab0026)) (q (w 0x33c42558a77165a 0x37c4a940d78072 0xefc51e896919ee 0x35c3c3807b080e) (w 0x12ac53b8b2d07fa 0xcdc61d803919e2 0xf4c689816a81af 0x2cb406b8081021a)))) (q (q (q (w 0x2c8c61d8cf114ee 0x83c2558039066e 0x17ac46a40d78666 0x5844178b348287) (w 0x25a425584c50866 0x2cd422c8ace87fb 0x1c3461a835f0866 0x2de426281391542)) (q (w 0xefc2e18cdf0c12 0x24fc4b48ba9044a 0x257c3e485af05fe 0x12ac01c87d90fbe) (w 0x20bc25583c2905f 0x98c19880df000a 0x1d43ef43c381ae 0xeba417c0050072))) (q (q (w 0xff4472800308b2 0xcc432c43fd966a 0x170a32cc4ab04c6 0x2de411286b90b52) (w 0x1efc3e4820d127e 0x20bc513865912be 0x131c26283bf0a16 0xf0c13180d70072)) (q (w 0x16a6255833105e2 0x1f2463682171711 0x31fc2f585f10956 0x142c1aa8c0e8cb3) (w 0x183c261828f1322 0x158c1c683af159e 0xcbc0b181bd18ea 0x8cc02280510096))))))))) (q (q (q (q (q (q (q (q (w 0xf743358305084e 0x2dbc68b8c0308b2 0x3cc072813519b2 0x834255865901ea) (w 0x31fc2f885eb1902 0x1f7c07a88788cb3 0xbc42d486590d73 0x35c2558039000a)) (q (w 0x308a1e1c3c30662 0xbfc196893f04ce 0x54a2d4c13501ea 0x158c0ba83af0182) (w 0x58c11981bd19ee 0x12c33582ad065e 0x109c601804500a2 0x116406f80f301ca))) (q (q (w 0x218459a8cd900ea 0x16a461d81350956 0x33ac59185af000a 0x33c45148b2d19f2) (w 0x142c14940c18072 0x33dc0ba8bf302a6 0x9ac3c381bd0566 0x2c04022806d13de)) (q (w 0x2cd466c823308b2 0x39407980c1026a 0xc8c11283050cd6 0x2cb41ba869b05fa) (w 0x16a461d80df1452 0x33c459185af000a 0xc9467c8ceb0072 0x24f42d58bcf0516)))) (q (q (q (w 0x2ed459185a91876 0x300c1e18ceb01ae 0x33ac09a80f301ca 0x1b61e180d7176a) (w 0x1314219851307f9 0x4d4255806d098e 0x33c406b8bb50b5e 0xf0c5918cf90072)) (q (w 0x3060a188de80db 0x264206bc0fb16f1 0x1d6c4d4414386aa 0x130c26d81fd0ace) (w 0x37c09182f105c2 0xf741df8969166a 0x12ac01c8c7d141e 0x2e243e4415380da))) (q (q (w 0x12ac01c81530fbe 0x1e141da876f000a 0x1b432682630bee 0x54e19885cb0b5e) (w 0x336411985630e0d 0xe443c88730d4a 0x17dc3c2862d000a 0x16bc036864d04c6)) (q (w 0x54e0a983310b96 0x331a0dec61b16c5 0x206a149c6191942 0xace2c389131a86) (w 0xc16377820f16d1 0x130c26282b50309 0x1bbc637859e830b 0x18241a743258b0e))))) (q (q (q (q (w 0x18f43398c35075f 0x217c2d585cb149e 0x148c19243b58956 0x158c2b481850a16) (w 0x27b21e1c4ab0aaa 0xf0c31e83b50a26 0x1a9411982f110be 0x16bc036849f0956)) (q (w 0x30242cd42f18b96 0xafc261850b076b 0x161c4b486b901f6 0x21e4036849f0956) (w 0xefc1e580391036 0xa4c1da43fd920a 0x1ff43c183e7197a 0x16543d682bf11ba))) (q (q (w 0x127c2c386b901f6 0xed22d4c81b10f2 0xa4c67687df03fa 0xff42d484c50a16) (w 0x218c43c89051036 0x127c255803905e2 0x172149c15300da 0x127c31f857707ce)) (q (w 0xbc61e58cbe80bb 0x14bc3fe80ef0989 0xed625580390a16 0x1b41da80390565) (w 0x318c37780390fbe 0xccc482881b00ba 0x1a6c17881530072 0x18f202ec06d0526)))) (q (q (q (w 0xafc2cd415395ce 0xace1e181528527 0xaca149c5870525 0x8cc2e5806d093e) (w 0xace255885f0d4a 0x229461a82991771 0x17442f82b30826 0x16bc036864d0956)) (q (w 0x2cdc56e405d8b96 0x103c28988a5186a 0xb1422542b38956 0x2512162c6610bba) (w 0x1bbc107830509f6 0x7f429189a8876b 0x37c0b584c3057e 0x2e5c59a806312d2))) (q (q (w 0x283c1ee83f9077e 0x13642c3808918fa 0xafe03684ab0072 0xff6119885f0309) (w 0x1f7c3df86a50a46 0xa4a209c4ab0072 0x142c29187e10ae2 0x28f4119885f030a)) (q (w 0x1b424f84ab0d4a 0x2ff4431444b89e2 0xe420982bf0896 0x13c4210805d0b5e) (w 0x200c2f788128827 0x81c2cd8571172e 0x1084036849f057e 0x15c4192444b8a5e)))))) (q (q (q (q (q (w 0x112c3ef8a3d0f82 0xe4209818b0a5e 0x104e02e806d093e 0x1d4225c3310d71) (w 0x236c46a85ef10c6 0x16a60ac805d0072 0x336411985670785 0x127c20985a90d4a)) (q (w 0x104e00285af00da 0xa4a2d4c66b16d9 0x15a428582938a46 0x18b668589248bbb) (w 0x20ba288c5630a21 0x12ac26383bf141e 0x17bc43188db00da 0x196601c805d11aa))) (q (q (w 0xe42f7844b10c5 0x81c68282e08897 0x1b406f844b18fa 0x196401c85ef10c6) (w 0x81e01c805d11aa 0x236c3ef80ef105d 0x105c2a8444b8072 0x112c15f81fd14ae)) (q (w 0x81c3fe8b971036 0x17bc43184130982 0x81e01c805d11aa 0x39419685a90761) (w 0x2cd403a85d101e6 0x1d609a84ab0566 0x1d2072c55501fd 0x1d6002885b10ba)))) (q (q (q (w 0xbd41e18c9f14c1 0x1d415fc49f0dde 0x1b432685af00ba 0x81c42f86a50466) (w 0xafc3e340758956 0x1a94119885f00ea 0x81c2d7806d0956 0x1a9411983c280eb)) (q (w 0x81c2d7806d093e 0x4d459a8cd908b2 0x17403a85ef0fae 0xafe255862c80eb) (w 0x127c2ee4551840e 0x155403a820700da 0x114460f81848b53 0x23740e1807b07f2))) (q (q (w 0x15442d484c3077e 0x193425584d90566 0x81c02e85af00da 0x8cc0c2407580ea) (w 0x16a435283fc8aa3 0x19342d782b30956 0x18f21fec20700da 0x130c632852108a2)) (q (w 0xf7446e83bf0796 0x12ac15983fd09b6 0x104c2d7806d0c9a 0x17403a88cf040e) (w 0x28a45f38c6e80bb 0x18bc5b383870542 0xe46718587082e 0x127c333897f1a1a))))) (q (q (q (q (w 0x32a417a8a610c62 0x1d603686ef00ba 0x3fc103c55519b1 0x338c24f8a290fee) (w 0x1b44bf8d0d0072 0x199c224805d1952 0x1bbc02e8ca905ea 0xc3a1fec06d093e)) (q (w 0x1d41fe862f04f6 0x298424f86670072 0x1bbc02e8ca905ea 0xcc4684407580da) (w 0x32a401c8ce3154a 0x26dc195430f80ba 0x21bc09a82ff11d6 0xc3c3fa820d0662))) (q (q (w 0xbd468680750bce 0x32a403686ef12fe 0x16d456e407580ba 0xace2898c350566) (w 0x7f4525813d0525 0x155406f850b02d6 0x136c4b484c30246 0x283c1ee83bf166a)) (q (w 0xe426c808918fa 0x4f6036849f0956 0x12ac42f80e50c79 0x1f6403a85cb093e) (w 0x1dac036864d0566 0xe43ef805d0faa 0x148c285813d0f7e 0x4f43ef87d508e6)))) (q (q (q (w 0x4f602e84ab0072 0x142c0c2c4730309 0x15a465381fd0b36 0x217c11981530aaa) (w 0x193425582b30d4a 0x172c02e806d093e 0x17cc43141fd80ea 0x2d140fe8293919a)) (q (w 0x4f602e8039027a 0x3fc1d589150b09 0x188420d820d138a 0x112a07fc6670892) (w 0x98c09e81591452 0xa841c3828a83fb 0xc9454787fc861f 0xc3c317844901fe))) (q (q (w 0x199c02e803909b2 0x31bc03a82c9093e 0x29843188be703fa 0x4f403686ef05ea) (w 0x2aec07240ff8b0e 0x87c42587e51366 0xbd416481fd01fe 0x1d424f84ab0072)) (q (w 0x11ca072c06d0dde 0x15a41e183250a16 0x217c11981530aaa 0xa4c1598a290d4a) (w 0x1934255803901ca 0x172c02e806d093e 0x1e1a02ec13d00ea 0x84c33840758022))))))) (q (q (q (q (q (q (w 0x158c1d340e59842 0x3fe3558797082a 0xbfc6368c11062d 0x269a0a9c4ab10be) (w 0x7f61af8991052e 0x1dc420a86a50a4d 0x145c36042138e6a 0x2e3c1e5894e861f)) (q (w 0xc963268bdf015a 0x290c2ba8c7b1449 0xe444f43c3971e 0x325a209c8ad07fb) (w 0x112e0b281630262 0x26604c8621089d 0xcaa227c3611215 0x16f219fc33f067a))) (q (q (w 0x1a4c375861714fe 0x28dc04881b088e7 0x240a293c395122a 0xfec16245a98212) (w 0x16ac34f85db046e 0xb1634d834f16b2 0x1c603880f302c1 0x16d601c802f1141)) (q (w 0x115622b84551249 0x840af870d0201 0x15740f0816313ee 0x214a080c5170a3e) (w 0xd4a2e8c863005e 0x15c458241f183e2 0x177604088f286a7 0x18862008443164d)))) (q (q (q (w 0x1422316c53b1739 0x1da232cc1790a5e 0x1ef2335c4b90a56 0x175c5e046ab83d6) (w 0x74427d854a8d73 0x344461454b8362 0xcdc678470780ba 0x218a39ac7070fbe)) (q (w 0x1f7c46a85ef066e 0x5dc45f475b8e0e 0xeac3ab8b1710ea 0x1ff41aa80df18da) (w 0x21e44da891d05d6 0x13c19b88630666 0xe240fd89e711ca 0x2e5c373881b070e))) (q (q (w 0x12ac425889711b6 0x230c2ad87070fbe 0x1cd43ad85cb00ba 0x5e46638c628e6b) (w 0x142c0da81af1572 0x109c3ab845110ea 0x37c07e8b7306aa 0x236c43c82eb123a)) (q (w 0xa4c37884ab112e 0x17bc46a86e70712 0x1cd45cb881b03f6 0x13c38687070fbe) (w 0x156c43188e513ce 0x1f7c199805d1186 0x3e468042938e0e 0x14644f284c317ea))))) (q (q (q (q (w 0x1c3402782930ffa 0x218c2f989e711ca 0x174461855b0956 0x3e638387df066e) (w 0xfac2d58b9509e5 0x1c540a042938d3e 0x12b42578415159e 0x156c64942eb8cde)) (q (w 0x1c56136827e8e0f 0x133a092c1df0249 0x7dc52343d787ae 0xf4c041840a83ef) (w 0x67c01989948e6b 0x12ac26147578d16 0x185461a475b8a2e 0x1b023b8c78f082a))) (q (q (w 0x1e16352870318b6 0x25123f2c69916b1 0x21e2417c6ef0406 0x142c595484b815e) (w 0x2296339892e90eb 0x1af245fc0210761 0x237628d858d0862 0x1b5c09785ad117d)) (q (w 0x29a245fc55d03c2 0x1382479c2f90946 0x271c58b4903825e 0x198e33183991217) (w 0x198c330839d1215 0x2d9c37286310aaa 0x2ec2a6818b191a 0xa6430488731046)))) (q (q (q (w 0x145c35286c10d7a 0x23bc40287c90292 0xe76436886910f2 0x155456282d30f99) (w 0x62c2ee8c8d0dca 0x28aa169c14910e6 0x1b9427ec4fd07d6 0x1154244454d8d4a)) (q (w 0x23744f4858d03d2 0xe34399876709fa 0xb4c3f48ad50a9a 0x1b0435e829910e6) (w 0x201443485170d4a 0x63c26442d391de 0x1f241ce82d2831f 0xb4e43c886d0c9a))) (q (q (w 0x19bc2648c8d1535 0x31345b6843503ce 0xa64352851710e6 0x18c45878924873b) (w 0x21c430a8ba50f1a 0xe742f785f317fe 0x1af414c886510e6 0x145c42686a50d82)) (q (w 0x7ec169439d90d2 0x23bc402839d0f92 0x213432680af10f2 0xacc31e42d390da) (w 0x17bc352885f16da 0x9fc07c84ab0ab6 0x21b443982d310d6 0x9fe3268869109a)))))) (q (q (q (q (q (w 0xb4e33784af0281 0x293a13fc27f1875 0x121c2ad86810952 0x21c41e785ab10d6) (w 0x17bc61d8bff04da 0x213413f871510f2 0x352c3e4427f90da 0x9b4435827f066e)) (q (w 0x4d4486439d90da 0xe7443883370f92 0x9b4435855b04fe 0x3364508426d90da) (w 0x98c13688690ab6 0x13e21cec86d04fe 0xe343c2894b031a 0x2494470858d08ae))) (q (q (w 0x21cc2c788dd1892 0x145c381829910ca 0x63a243c6a5061e 0x1e145678c4d086a) (w 0xa644328873071a 0x1a9418785170e06 0x63e243855f0ab2 0x164c3d481eb1421)) (q (w 0xbd4330847d0946 0x9fe13f826310da 0x1934305849d10dd 0x21da243c0af10f2) (w 0x1c0c304848704fe 0x21ac0c78b670c62 0x9b44348517073a 0x63e43680af10f2)))) (q (q (q (w 0x2baa136c2eb0ba5 0x9fe34f83eb12ce 0x63c5cb882f1009 0x15d4471880485d7) (w 0x2bc43c82eb10d6 0x2d22175c555031e 0xbac48d439d8936 0x26f2175c18f0dde)) (q (w 0x2e5c4348805169a 0xbac0c786ef00ba 0x18c45c18702890f 0x290c402838f16ce) (w 0x2bc43c848710d6 0x2ec285818f0dde 0x125c5bf40af85d6 0x212c35a80bd031e))) (q (q (w 0x2f241bd40bb815e 0xfdc0908b330e6a 0x21a402e886b0d3e 0x30ec44885ab0176) (w 0x2bc68b80af031e 0x26ec25d87cc8177 0x1744348d3f0cd6 0xfac1f383ef10d6)) (q (w 0x2bc0c78c3b1122 0x2be0578d170176 0x2ee3fd80ef0fb9 0x1b841ae8457159d) (w 0x12b42168b7911d2 0x3ec4da84c90cd2 0x2a6205ec5190b1a 0x2fc2090ca4119fe))))) (q (q (q (q (w 0x1abc657418f819e 0xe741c18a990a5a 0x20c41b68b170c2e 0x179c0b988ae85d7) (w 0x2c5c53a82eb115a 0xd2a0b9c83106da 0x5ce4188173031e 0x2f12175c831031d)) (q (w 0xd2a1b6c69517ee 0x124c40642eb85d6 0x20c4369861f122a 0xbd419b87d10756) (w 0x22ba1c1c2eb02e6 0xe762f386650c7e 0xe7445686850b79 0x14b429e892b0922))) (q (q (w 0xbac0b982f50706 0xcc41a542eb8876 0xe7624f8b5e8707 0xfde296853d1531) (w 0x273a21dc377015d 0x2dc45bc44578866 0x20c41b48a37015e 0x13121b4c35502b2)) (q (w 0x148c07786c10cd2 0x129c1d48016890f 0x12262d58b568753 0x127626c8bb70365) (w 0xff2253c5191151 0x51c65943fd805e 0x15f43bf4147836e 0x24e40bb8175051a)))) (q (q (q (w 0x2440a381f31072 0x12e41a480dc89fb 0x2844ad828d0efe 0x20e40e780a50146) (w 0x276c1a6828c8693 0x2940e680a312b6 0x73604980911072 0x2a0416c824702a9)) (q (w 0x2f4441c8a3706d6 0x1f542aa83fd119a 0xd240e681d5028e 0x7cc048808f034a) (w 0x256a1a6c0930346 0x1dfa1b5c5710aee 0xd34456814f029a 0x7340ea836b1172))) (q (q (w 0x24c04881f30692 0x53e0d181a5011e 0x68e2bd857912b5 0x24441c8915029d) (w 0x6962998a0c829f 0x97c2f685e51189 0xbe417988cb10b2 0x21c5438338839b)) (q (w 0x1dfc18681cd018a 0x21620e6cc17050a 0xbcc46288cb0bda 0x18406285e505f2) (w 0x73c0a381cd00aa 0x5dc1c084e3182e 0x5543ea41cd83e6 0x1dfc0ba81cf028e)))))))) (q (q (q (q (q (q (w 0x31416c824700ae 0x22b40e6828d1502 0x68c23a846908de 0x256c052808f0aaa) (w 0x24c0f9814f034a 0x15e41c8091122a 0x1540308c8b0189 0x2a040ba81cd8efe)) (q (w 0x15c16781d503ae 0x6944ad80a5122a 0x24c04881f31072 0xce202bc14f011e) (w 0x154048824504ea 0x73c08c810f00c2 0x23c084877f0142 0xa1602b819d03e6))) (q (q (w 0x21642f68b7b1189 0xbcc2718c171196 0x18c1428a8105f2 0x7cc41c81d5039e) (w 0x1dfc050819d029e 0x245404780570212 0x22b202bc0911072 0x227c04981a3040e)) (q (w 0x1dc3bf405780ae 0x7cc0e784fd02ea 0x51c04981a306d6 0x18e04780570faa) (w 0x1dfc28081031959 0x2840e5895b051a 0x24441c80a50146 0x15c3ea81470126)))) (q (q (q (w 0x24540314057811e 0x15e048883900ae 0x5d454081cd12b5 0x75416781d702f2) (w 0x15c047809303e6 0x15e41c8091122a 0x1dfc359830d1499 0x2844ad828d146e)) (q (w 0x245402b80a50146 0x23c04980911072 0x18e41c891480af 0x89415786090d79) (w 0x233417786a513aa 0x15c28585350352 0x41c05781030faa 0x18c2938109113e))) (q (q (w 0x5d40f9883912b6 0x21c1214063814a 0x10f422480c7055e 0xe4c2938a371502) (w 0x15c0f98839122a 0x5d4083806300ef 0x28dc0d540638146 0x7cc41c80a300c6)) (q (w 0x256a031c17500ae 0x13ec061843d08d2 0x20e40d581ad053a 0x152c01c88ac811f) (w 0x74402b836b0346 0x1da048c89f03e6 0x24421e80c3058e 0x15c0e8808f0352))))) (q (q (q (q (w 0x424083852703e6 0x20e403181d1011e 0x18e0ba805703e6 0x18c06c8395146d) (w 0x18e02b81f31072 0x6b427d843d12b5 0x73c06180d308d2 0x28dc05182e503aa)) (q (w 0x5d402b81f31072 0x11542c6407780c6 0x1bc44eb864d1606 0x28141af84c5095a) (w 0x155444388c70756 0x233445c895b0856 0x23a45ae8ace811f 0x221c46384ad0123))) (q (q (w 0x232c2628a0506be 0x1524466808f05f2 0x256c44f8cbd0856 0x37c0848555014a) (w 0x73c28584fb015e 0x6c448081ab03a6 0x5d4031807701b2 0xf5a02bc05703e6)) (q (w 0xc1c5a040638a6e 0x22dc07c88a880ef 0x28e2eb8422811f 0x16742d1856f1625) (w 0x145c26240c38aa6 0x45c0848786818f 0x51e08b890681b3 0x53e33d867519f5)))) (q (q (q (w 0x197c33382d51945 0x186c41f419d8732 0x6a61cc8915072a 0x23f20d5c39f1389) (w 0x6b62558cfd159a 0x1e2c35e82330c29 0x1a942ad89c9035a 0x6b628b82ff000a)) (q (w 0x20620d8ca3b14f5 0x1fb458c41cb93be 0x1bb4021853917aa 0x15143488b1c839b) (w 0x12dc08983cf1726 0x249423080b6840f 0x304451d81ef08aa 0x132425685210a2e))) (q (q (w 0xd1c011802719be 0xb740018001005a 0x1c9c3918741081a 0xd6439b873b0e66) (w 0x7f407a89d511d6 0xbfc2278493180e 0x19ac52b8b188487 0x2b3c460842b0a76)) (q (w 0x1444486855b0ace 0x81c45a81351832 0x1b2447b8243114e 0x234c0fe889311ae) (w 0x124c40c8c670ff6 0x81e46f82ff089e 0x2a52121c5710cb1 0x4240ba8a170d06)))))) (q (q (q (q (w 0x2c745cf4285829a 0x1e1c0a38b9d0ce6 0x51e25b8ac5050a 0x22d2103c263040d) (w 0x2e44453888f005e 0x24fc4ea828581be 0x23ac1428316853b 0x10740af428585fe)) (q (w 0xbfc1ab81e7068e 0xb0a157c313052a 0xaec31d8251056e 0x173c50f4251871a) (w 0xabc1288ce711ce 0x224c46b829d050a 0x2c62157c6b505fe 0xade021855314be))) (q (q (w 0xadc0ec82030395 0x72e37681cd114e 0xaee0178039114d 0x72c453835511d5) (w 0x230415d88b5039a 0x234c10388f7055e 0x16ec4e141cb927a 0x89430484c9077e)) (q (w 0x237c28b893f13ae 0xabe1ac8ad2840f 0x22d2161c22b1799 0x5641888a2d039a) (w 0xd4c51e8818839b 0x30c24b8b19116a 0x83429d85a3042a 0x73446f844f0ff6)))) (q (q (q (w 0x124c40c41cd85fe 0x229c02e88b50786 0x13820e6c847039a 0xe240cb80ff0c0e) (w 0x238421581fd071a 0x15c445a8b19026a 0x124c40c85750aee 0x224c46b86ed11be)) (q (w 0x114460840ff8aaa 0x83449884c5129e 0x3d450988eb0ff6 0x139455e84a9114e) (w 0x235c34f83eb171e 0xeda163c2ff1126 0x75426685a900b6 0x90c0bc867503a6))) (q (q (w 0x24c452b8b190972 0xe1c3fd853b0c5a 0x2064101832b089e 0x4d402e8b97114e) (w 0x3fc46f82c7116a 0xbfc42381cd0dda 0xae4673405b8b96 0xcac19f89b501ff)) (q (w 0x139409184a9065a 0x3fa0e6c2ff09ce 0x3fe196832b067e 0x1d145888c4906cd) (w 0x10cc01680ff1512 0xbfc4da84c7098a 0xeac2950626 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,1139537711398584407),(4,212951378718387190567132110854),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,17593863946245),(23,16980287575),(26,1108007568822427798),(27,1010193228122421062063626649629),(28,16979255381),(31,127008962683044),(32,1139528917520195732),(33,1153060607929049303),(43,68914638489795267929342052),(45,8855477610597082112025),(46,15100207189),(49,1013427027905249413),(51,3557154857),(54,131956495540309),(56,382828509992763397),(57,436871705521192977),(58,8855419053362740609158),(59,32038969419713175794016260),(63,7674638256169058181253),(70,1139537711398125655),(71,138552828133500),(72,279806488881108985259024203820),(74,1013431976714281105),(76,72845898136035275568423069),(78,633901773564598946089993109666),(79,9961593115210722435078),(81,4095641108457292357657),(83,5756068777312087449624),(84,1139532216055480348),(86,1085494519158989007),(87,1474612),(89,1153045214095073425),(93,8855139800492855173141),(94,32040113311523071429353501),(95,114362498228377),(96,138554573111420),(97,77380107905922524633104496),(99,563003285440184340),(101,25388475337674377253666820),(102,10404224882845128286229),(103,1139543212245262498),(104,53332153114649),(107,46733271146525),(108,1080981019094589574),(109,716156463458975889),(112,168797668150216573936684183442075429158916),(114,2474706541639984282934696663859250),(117,8855396506223854534768),(124,138546787311701),(127,37480611392544198384386070),(128,2535541388934815503541855404105750),(130,134705074331846),(136,1098995421160874117),(137,125908847091925),(143,1139534415212462212),(144,633901772974204042793643663446),(146,119989023840504593688764433),(148,8523364151436378431641),(149,1139543212245352610),(158,123700897292312),(159,47832111587335),(160,84023517582448072386084882),(161,12684599404),(163,8855437072709656502429),(167,5192903521998868706160415431975069),(169,1012672734978432648255424184373),(170,51682885287961),(171,5192923325414011220622115417260184),(179,414377898989232148),(180,563003286043754525),(182,127006747459719),(185,77380587593328783831572566),(189,1139543212245557396),(190,968376734893375635),(192,75565944255605904046964895),(193,9445872513900345000097),(194,37782326469237425478156364),(195,125908847075476),(196,2150150837085292667578302660231172),(199,1139543212245655714),(200,1076480171736342663),(202,34088417484825),(203,1842030525603495980),(204,131955757334569),(205,1153060607593390253),(206,1153054011597570239),(207,8449559153044570308740),(208,53332488216601),(209,8412719718539650654308),(210,66196547783641049131622548),(211,1035950524204638342),(212,77380144821933616380788895),(213,633901471333121522785295024285),(214,309518863434079990081898586153),(216,2271904725501417417617634327117868),(217,8412530502476195242009),(222,9445818459158669033645),(224,68726858965015),(225,132506252247176),(226,1153060609002799277),(227,9335151512112632397992),(228,25388807397082652290990086),(229,1080990361922740249),(230,334874739488294805984711400789329813348389),(234,20605184110270243427667831245808902169),(248,67103463518287554891948182),(251,9445746390018416697501),(252,67076786634805),(254,8389042221),(256,139103590695117),(259,76171181577333508875395092),(260,15033098307),(261,1085493967792218277),(265,170159960956082823346942273597896275738670),(266,1153045214430617760),(267,224307217989731),(268,213861857525859),(269,127007754363015),(272,132505782591621),(273,16980418723),(280,10773348923201055662084),(281,563017029469773901),(287,810742502202318980),(288,262463237744544753136515039236),(289,9224385467181551575197),(290,1026919682631049348),(292,8302021238599640678559),(294,12027628455864977121286),(296,6912622639),(298,10847144907794660253702),(299,6678514081137148731528),(302,9076838540037728886919),(303,95668787273862),(304,126455515504774),(310,91301378623926209169889613248431030531246237575004184),(313,131956697989216),(316,1806001728584532012),(319,130857387671767),(320,2150170653798360943369593620054020),(322,9335133426784280158233),(323,6308741158),(324,126458065649748),(325,126999431987225),(326,102266259734690),(329,1040457422434115752),(334,9335133426783810256921),(335,6198822165229935296552),(336,1153051809486839968),(337,73753182900152591254454440),(338,131956831649820),(340,9445872497405590012092),(342,80273342496881),(343,68725651234869),(345,563011532180086869),(346,8389484636),(347,633901773527655909550512668784),(349,139104327958615),(351,563006584579088469),(353,309517050082104426002456453142),(354,72846562344937014544752821),(356,1153054011261837488),(357,8052379075887457743594241323638805),(358,1153024870445277344),(359,67102393593621030745907342),(361,84023517686049007904997400),(363,131401304367238),(368,761196308224721044),(372,72845455265533977341075592),(373,633901773564549397146296303669),(376,1099010815733571789),(381,131953542955048),(386,132506252460185),(391,563017030140862524),(397,3468379737510098706453),(400,508960089374457885),(402,1085494519159070935),(403,1085493418707820751),(410,125908376821907),(417,262474118076930293647676858374),(419,29139205824517),(421,125358688239702),(423,1099008066954502340),(424,123709487833223),(425,9445746396066267529375),(436,963874235783757849),(438,77380587498746593378803860),(440,76473450412156409710108829),(441,8302025743298779676831),(445,1108009217821393103),(449,125358688346198),(450,1842008532686258180),(462,77380144821931418901315753),(467,13503566162689428013134),(468,9076811512392852275335),(470,80273342496835),(471,1099005318040944749),(472,262474421489161483201370275844),(474,132506252435609),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(483,3689691126247949647876),(486,8707854109071897763973),(490,8707894651365021622478),(492,515036255277603405470345863208),(493,1026937276964839556),(497,1468229558850871302),(505,999917328669024391),(506,633893310309017318452102807713),(507,9335065932723589333078),(508,1035945575865442438),(510,139103522553943),(511,990909030036832393),(518,88255274563517779733061636),(521,1139536064413335652),(522,15053020595190753755202),(524,923326993851793540),(527,932334193106534532),(529,53332152991769),(530,986377388634980484),(531,3763487110841554223108),(532,119860593524899),(539,170161456337575601869779096912309474443270),(541,16980090932),(546,1153060606586691772),(549,15089819494548771119112),(551,562979093835128857),(554,8389271631),(555,68727664648261),(558,4058707082415199346758),(561,1153060609606779061),(562,127008023118020),(569,9335137994714465665188),(575,1139543211977121952),(577,56631359102998),(579,562996686692261913),(580,1085494519158710445),(583,7637744768020833747080),(585,3557023769),(590,64987621932494621333856281),(594,1085498367919530129),(595,9298113844446847803421),(602,14351972260597132320786),(606,1108003719121936531),(615,120960574849172),(619,1130537661654278292),(627,122060220711062),(630,123709488226454),(633,127008023158934),(635,14757823148216879308818),(636,563001636575420442),(641,13503521121195059208270),(642,3136131157709478371345),(643,68723033743380),(654,5132068672287477158941551637012628),(660,184665178854596613),(671,8301958157964865118341),(680,2535603288052584532427574646292558),(681,1153045214095073440),(703,123160269340830),(705,130857387475110),(714,1085493419378417797),(723,68723436593188),(724,1098999269652930707),(726,51682885181459),(729,37782953708079925550268453),(730,139103656788055),(737,129757741613220),(739,139103590449315),(740,17614299348536116937945032780293390340),(744,756672912958324776),(750,720662262310944901),(751,68725181653069),(753,77379628132933025953734813),(764,67077122302031),(769,16107995317),(770,51682885648409),(771,8389255239),(773,68727060865116),(775,309519165997544756919495245870),(778,13429734148748914294828),(784,1026942225304125638),(788,10847144909993683369990),(789,1080994217999302828),(790,123709353599109),(791,1135037413527748780),(803,1080995317578129614),(804,936857587298803847),(805,131407076188334),(811,76473007681313984837451938),(821,125909182669013),(827,1153060608063275196),(836,13960249479),(848,1153045214430617753),(853,9297807599672186118169),(859,108312969494662),(860,3800452665382661316630),(865,68726725247036),(866,563000534513369133),(867,1787976885251268612),(868,16108011748),(869,77380587633871626173907101),(870,1139534415212953804),(873,1153060608667254972),(875,436896997308620825),(878,1153045214564942031),(883,127000103280702),(889,1751936540138848260),(890,2550390809),(891,1769950938648330244),(892,1787965337157812228),(893,414377898519330836),(894,1751958533056086060),(895,1823994134176776196),(896,4462635249165255850931743397904516),(897,8389492828),(898,138004683088070),(899,68725987008559),(900,1108007568553951367),(901,3318031),(902,6308945939),(903,382828510462550021),(905,37480611401557446362439708),(909,3318043),(910,88521222914078),(913,3318049),(915,3252517),(916,2028404386586195586886435954900998),(917,3186983),(919,3252519),(920,252559716987521837668862312452),(921,1769972931565568044),(923,1783483730447679532),(924,14499618272979467206722),(925,1819512527466643500),(926,711652314142883973),(933,139104395829405),(934,1008898681883779112),(935,32040297760945562395926534),(936,33853944789819434383802372),(937,55529364168745),(938,3252551),(939,69218862436280206116585609),(940,14794766178158820032578),(941,563003285574426692),(942,14610298737421724516418),(943,14942268070955837972498),(944,14647120165776485146642),(945,122060220211335),(946,277330608654923736974124138512),(948,125908847075538),(949,68726255427661),(950,15436906537),(951,3252585),(952,67793163363561775000773786327532978220),(953,990909029164490905),(956,3318111),(957,80273342496875),(958,756685010740740136),(959,1026900988382969956),(960,954843394345042004),(961,1134987379439861884),(962,4612100384231212302364),(963,131951194325124),(964,277331515939669825596911108140),(970,963850593599782998),(972,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(977,711654512695975969),(978,657604719426961424),(981,1139543212245663940),(982,1085494518890045575),(988,68725584339012),(993,9335137992516516233392),(997,9335137994716412084412),(1005,139100904914972),(1009,1098996520873787525),(1010,1062976521022120100),(1013,114362364010649),(1023,53332153065504),(1024,125359358738473),(1027,7933032305682778628231),(1028,711649014467035166),(1035,1031445275242373253),(1038,454892702778236933),(1040,232759024621407228233905127428),(1042,9335151512112028041378),(1043,436899747228540953),(1044,125908377272456),(1045,1157564203730337832),(1047,132506252443807),(1049,139103322169497),(1050,120960574726291),(1051,454892702778163205),(1053,47833453633555),(1055,9445818463007295275182),(1056,11275534389),(1057,1085493419378909320),(1058,1139543211977056432),(1059,1966243),(1060,127008022667411),(1064,9445818456959444811936),(1071,68725315878991),(1075,9445818464106740195533),(1082,15906611325),(1086,633901773896676373164203933900),(1088,6641530511650326749316),(1090,139102919499972),(1092,7859069664260307075112),(1093,7231560576637681737748),(1094,950348592085876873),(1095,1139531666433941652),(1098,138554573095036),(1100,131956697890900),(1106,1112510068535476429),(1113,1108018014988288207),(1119,262474421747429417079835713561),(1124,131956831617048),(1128,64986994536002490240016404),(1132,37480611392548597035008028),(1134,563017030140936269),(1136,8389378110),(1137,8389378079),(1138,51682885672982),(1139,4094124070),(1140,6308913214),(1141,46733271146521),(1142,382835107532316694),(1143,8389402655),(1144,436896994557108244),(1145,1085455481798008967),(1146,51682885394454),(1148,4161183766),(1149,8522819148252306530326),(1150,563003285574426644),(1151,73751411787513494880026761),(1153,423386198426509337),(1154,5839167519),(1155,1098995421160833157),(1156,117112082702469),(1159,8744711522236567945300),(1160,76472860093819256103428242),(1161,1134995625105686558),(1162,105014904504479),(1163,2150173131189928875084353894891550),(1164,262463237855265752723526688774),(1165,1153054010859307228),(1167,9335151512112632447172),(1168,123160269267102),(1169,127008023134358),(1170,8389509214),(1171,68725785616399),(1172,7382745171),(1173,9335034403677772824780),(1174,12147032088),(1176,1013431975707672733),(1177,126459139850336),(1178,132506252263560),(1179,88520953937948),(1181,10200981545),(1182,16108011688),(1183,3557064724),(1184,120960574922900),(1185,1040455223410417811),(1186,1153054010859290784),(1187,1031441426616467592),(1188,10268082216),(1189,262470492037476332793191841836),(1190,47830433693704),(1191,8302016736099391078512),(1192,65894242622850079749456006),(1194,62129319952446),(1195,1139527817807241364),(1196,13758939272),(1197,1026940575633997924),(1198,1108003719927292039),(1199,131956697399320),(1200,9297843613625530097688),(1201,131955623788628),(1202,954851641957023828),(1203,1108010317802823878),(1205,68727060881470),(1206,1013428126947205273),(1207,6510305342),(1208,8191250673024489439367),(1209,76171329727819428086292676),(1210,436900846203306001),(1211,46733808001044),(1212,132506252443808),(1213,990909030104334517),(1214,131951596724248),(1215,132506252026009),(1216,1153054011731746985),(1217,8449568166842706763911),(1218,15369674915),(1219,563017030140600349),(1220,117111746961556),(1221,125908376780947),(1222,8389361724),(1223,1040449725515841574),(1224,8389492796),(1225,554661822473859659052858130574),(1226,125909249728676),(1227,74357940935341591244529842),(1228,69823768085967382944825478),(1229,74357203016031898994720918),(1230,2271904730338006202848682145497134),(1231,262471096758649569834780794900),(1232,1139543212245663908),(1233,76171329727819428086251716),(1234,999917328736501895),(1235,4026966052),(1237,1139531116677685405),(1238,68723033743385),(1239,1031445275242373267),(1240,4161183782),(1242,436895898602479645),(1244,77380550699847784177729740),(1247,9445818456958437687455),(1248,114905475416096),(1252,562979093835259945),(1253,436871705521209361),(1254,83015275585556),(1256,81919790981188),(1257,68726054076475),(1258,46732801245209),(1259,563009333223923732),(1260,130857387614374),(1262,382835108740366361),(1264,20771479621279251839931340023090495532),(1265,56627600547865),(1266,436895898602283028),(1267,53332153114694),(1268,436900846605959197),(1269,563003286043729945),(1271,22542136057863),(1272,81915763957782),(1273,1139534415682830489),(1274,3557081110),(1276,1031448573777313925),(1277,131951999451199),(1278,40546241087151246336802813209816236200),(1279,66498779238544706425299091),(1280,62870636653085369849487502),(1281,68725651243059),(1282,563000534983155732),(1283,11207688245),(1284,963862685744357416),(1285,1153045214430625945),(1286,66499000599473590939918484),(1290,8191075032088595030158),(1291,1108007568553975958),(1292,563017031214342189),(1293,113260906021007),(1294,67626274054214),(1295,901179),(1296,1098996520874180756),(1297,563017029335293981),(1298,8523395679379462021252),(1300,562997787881611289),(1302,9335092931777203462169),(1303,68727060881502),(1304,562996688168656921),(1305,1040455223410835663),(1306,1108009218089869510),(1307,103915527094429),(1308,959382182505652377),(1310,8389320735),(1311,1153045213960839328),(1312,1153060607928934560),(1313,1153045214095081631),(1314,9445818456958974943392),(1316,68727060865084),(1320,62871448287302216013889668),(1321,5131994375935777747448446611333268),(1322,1819512527802187820),(1323,1013430876330262687),(1324,1108012517093875847),(1325,65894242622850078675615876),(1326,122060220711091),(1328,1153054011731746992),(1329,127008761372838),(1330,127008962699430),(1331,16107995177),(1333,127007552766087),(1334,66497856797758229383905413),(1335,8781650092015765151889),(1336,1099010815599329485),(1337,810733705035423879),(1340,64987400612104734697013398),(1341,33854018585804027250196524),(1342,114362363740231),(1344,102266460979345),(1345,76171181775500138817142804),(1346,68725315715103),(1348,1787965337627713540),(1349,131955154264232),(1350,9335137972172195356817),(1352,139103254085719),(1353,1085491219550281888),(1354,7932901679850289528979),(1355,968373436358566035),(1356,981902380337037398),(1357,279250666902462485),(1358,490942942623146004),(1359,76171329727819428086202564),(1360,5838979091),(1361,4160954387),(1362,68725181423645),(1363,53332421550148),(1364,604181237950387025266483576980),(1365,53332421550112),(1366,5570543638),(1367,17594266624020),(1368,77380587498728999716487330),(1369,15503482966),(1370,1013428127954018461),(1371,7382769695),(1374,127008492937429),(1375,1139543212379906212),(1376,6308716575),(1377,72845344589573134576918664),(1378,122060220391559),(1379,563003285440167968),(1380,16912310332),(1381,32038784983802034472189980),(1382,14647097636781151133702),(1383,32039854985043497655459884),(1384,968387732626989206),(1387,50583239565331),(1388,1067478470241157318),(1389,51682885287958),(1390,50583642480708),(1391,1513271053555212304),(1392,981901280825409620),(1393,66196547657539709675143308),(1394,10939588632),(1395,876638),(1396,959379433726386329),(1397,130857387704535),(1398,1085476375001964680),(1399,67076719501344),(1400,16040018014),(1401,981902929958592674),(1402,132506252386461),(1403,563009333559468052),(1404,8523395679379461947524),(1405,1040455773166649551),(1406,67076719501374),(1407,7382483003),(1409,2271899778577775274351287710793772),(1411,127008023117960),(1412,1153054009650970799),(1413,9076883578782177681577),(1414,51683154124822),(1415,14942340134597927993410),(1416,14610298741271156064322),(1418,382823562593148953),(1419,132503634845858),(1420,1080983771162443888),(1421,118211795656837),(1423,8080642276071874658451),(1425,16107995304),(1426,13960265861),(1428,117111143178387),(1429,15905824860),(1431,9445818463007295537358),(1432,963857187447447575),(1433,9076879075184429613254),(1434,47834460635158),(1436,17614360195764927892965315670062546948),(1437,936857587298902149),(1438,454914145603756037),(1439,1153045213557817503),(1441,15301697639),(1443,50780751195580227617062952),(1445,64985961599428849659052072),(1447,68725651185693),(1448,68725986730013),(1449,7895909108658213396501),(1450,1139514620848177180),(1451,1085493419445756077),(1453,7859128219301800099880),(1454,62128715882575),(1456,5838782483),(1457,1153054011597529264),(1458,563003285842878496),(1459,8389509182),(1460,1153054010859307168),(1461,52232909922324),(1462,563017029335531597),(1463,47834259308569),(1466,981897982155882520),(1467,8449568151446926557316),(1468,4026966036),(1470,1098999269653364869),(1472,123709689569415),(1474,1108005919286091926),(1475,436878302859436054),(1477,436895897662758937),(1478,309517049823967121253270257689),(1479,127008694296791),(1482,9076838540037124849815),(1483,712735),(1484,53331682918431),(1485,73752924623179625616556165),(1486,120960574529669),(1487,995412629462950021),(1488,1099002018432434381),(1489,1013430876867518624),(1490,130857387729111),(1491,7896165820435117408342),(1492,47834259144711),(1493,1139543212245614780),(1494,125908377288852),(1495,118211392823431),(1496,32040113311524172215820309),(1497,8187830325),(1499,125908511531156),(1501,562979092895604761),(1502,238706724847099912),(1503,77380144799411770892746909),(1504,60479448473622),(1505,20771337532983820851159295846537904132),(1506,1153060609606721693),(1507,53332421533776),(1509,8523413693780387496070),(1511,125909249466501),(1513,436900847075713053),(1514,139102651064525),(1515,132505044287624),(1516,8254898198),(1517,3763559177233161723908),(1518,6509813785),(1519,1085494518890553540),(1520,9002997513400737833108),(1521,7382720599),(1522,563012082741289047),(1524,68726859505751),(1525,7382482966),(1526,8302034749398522790045),(1527,549493036447842323),(1528,1139543212245655728),(1529,262472003526792244406432153644),(1530,53332488675408),(1531,9261364524271848161428),(1532,53332622811168),(1533,262463237744553761983627837444),(1534,138553901154345),(1536,1008926177124515936),(1538,3557154854),(1539,6912647215),(1541,711654505246302225),(1542,954848886466486293),(1544,309517049787042102961597030453),(1545,120960574496901),(1546,990909029970133125),(1548,47832916992025),(1549,47834258989081),(1550,9999712309),(1552,7181320242),(1553,3763527633344072458260),(1554,77379554490085665703985309),(1555,1153045213557809305),(1556,114362498097297),(1557,16912310364),(1558,56629010014249),(1559,382835107062530056),(1560,14610321264214611951655),(1561,262473513614020486333089488900),(1563,1080963426908545158),(1564,1139528367697231896),(1566,12684795957),(1567,17614360195764928003663795611616092181),(1568,262463237744553761984097738756),(1569,9298240002965606924421),(1570,3136252770842604445716),(1571,14647012066189006544900),(1572,770107),(1573,262463237744585285533027155974),(1574,563003285440143392),(1575,6308732987),(1576,626471413245720451389116907677),(1577,9335137985916090704029),(1578,1139528367697362984),(1579,132506654990502),(1580,76473007717332334281031812),(1582,436899746557763616),(1583,88517128732696),(1584,76170222797047273213313074),(1586,1035947774888738918),(1588,1153054009718079599),(1589,47834259169287),(1592,9335151509363719110844),(1593,981897982156013608),(1595,563000534983155748),(1596,32040297805993102333558828),(1597,123709689569413),(1600,810733705034899477),(1601,238718270792957957),(1602,144128933447737351),(1603,8486204919017993150497),(1604,1135030266232430748),(1606,3910993503941543952412),(1607,67103463518288104782012558),(1608,2854839791214922901286568952740097879308566690),(1610,9335137995815922622489),(1611,15089819494548301324294),(1612,67077793103919),(1613,6198808653876867432469),(1614,436896995362414609),(1618,1026913083816198276),(1620,15436906664),(1621,990909029768470675),(1624,126458870956128),(1626,1108012517094113391),(1627,126454038077464),(1628,1139534415615606868),(1629,67102393472023290916790414),(1632,67074370428967),(1633,19948751938817560292696068),(1634,3136315801445440061445),(1635,132506520756388),(1636,73752555629771149290963079),(1637,123708951281860),(1638,76171329727819427079618756),(1639,135805055565988),(1640,8302030245798761267240),(1641,2535563671855448907461402672087084),(1642,729663412976517216),(1643,68010231796101449700802584),(1645,729663413110751364),(1646,2150190453584585906418744278794244),(1647,2028451434957260068077355105665030),(1648,132504910069896),(1649,138553902006396),(1650,126455112728600),(1651,37480611392548597034950684),(1652,37480611401557445557133340),(1653,16107503719),(1655,139627533044989972),(1658,1013402285939949598),(1664,3689713644246086500356),(1667,11342733336),(1670,126459139260440),(1671,15436906659),(1672,124809201172684),(1677,33551602663466231138934790),(1679,633901773675297423283573186764),(1680,86871619854359),(1681,9335047913926496157736),(1682,139102516387987),(1684,1031448574247477381),(1687,125358553333801),(1688,66498779238544706290983045),(1689,67103020796430335752716433),(1691,9445872508951536099516),(1694,131397948465174),(1698,125354929692702),(1700,32989308690452),(1701,127000103280665),(1702,633901772974222057192153088024),(1705,6107619350),(1706,51682885386247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693661 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1e0af81e701fd 0x312405e871311d1 0x75425484ef0aaa 0xb1c09184f3114e) (w 0x22d4189869f07d6 0x1ad4516829d050a 0xbfc188889311ae 0x3d410341d582b2)) (q (w 0x4d445a84f3114e 0x298c45a42078246 0xc4419c85e31a96 0x237c5a887fb02b2) (w 0xcb41238bdd1032 0x754103832b070e 0x2fcc6aa428585fe 0x146c37f85b30ebe))) (q (q (w 0x3c416582310a1e 0x269c360899101c6 0xa141aa88eb16f2 0xe2439d87370e4e) (w 0x81c196832b0572 0x237c37886a503fa 0x72c02d88c103aa 0x16e17f889311ae)) (q (w 0x269c18b80291041 0x156c360851f1aaa 0x72e352830f05fe 0x756469833719d5) (w 0x2062103c14909e6 0x72c45a820711de 0x1f74352830f114e 0xcdc59141cb91be)))) (q (q (q (w 0x16ec21a8750840f 0x130c3628c770d86 0xc3c502866901fa 0x72a142c2ff0a2e) (w 0x33345d641cb80b6 0xcdc5918699079e 0xd843fd810f1312 0x16c3ee88df0396)) (q (w 0x1cdc566893e853b 0xcb415c824b04ce 0x22d2125c2ff11f2 0x1ec3c38849035a) (w 0x92c09185dd02d6 0xd843fd8205127a 0x17cc131805b0fba 0xd641af829d114e))) (q (q (w 0x235c44988df0396 0x6b419b8860835b 0xf1a0d6c05b0fba 0x10d401685bb008a) (w 0x275c2648787095e 0x40c086893f018e 0x1d42081c51701be 0x275c264802d0b76)) (q (w 0x93c602410d927e 0x229c08181ac8497 0x72c1b087fb053a 0x40e02d87dd11be) (w 0x21241f586490f0d 0x1a4c63889fc835b 0x6b446985e91196 0x110404b833710c2))))) (q (q (q (q (w 0x15240da8447089a 0x3ec3fd820506fa 0x9b204bc31101be 0x313c50f85f90ac2) (w 0x944673834111ce 0x224c46b81ad852a 0x62c21582bb0d6a 0x248c3458b328397)) (q (w 0x72c469869f07d6 0x235c0c580ff0246 0x105c15d88b50d6a 0x15545e988188397) (w 0xfac49181cd0292 0x12a428c88d70d3e 0xae466e41cd936a 0x93e17f88f9065a))) (q (q (w 0x235c27385550179 0x17e44a5426d9126 0x734469829d84a2 0xd5c4da8669095a) (w 0x2de414a81cb0ff6 0x235c2158097127e 0x22d435a82ff1126 0x232a04bc7dd0576)) (q (w 0x15541e08035199e 0x9b457980bd053a 0xb4469824f0246 0xa541ab81cd077e) (w 0x19a425784ad044a 0x26d449f8b790992 0x235c42380fb0a32 0x22d435a82ff1126)))) (q (q (q (w 0x333c27440358576 0xefc1e085551196 0x13142648c4f0952 0x6b4128851519ce) (w 0xc4c11288b51126 0x235c17f80ff0246 0x21840338ce6835b 0x1e1c2aa821b189e)) (q (w 0x234c424892315f2 0x3fc09185dd035a 0x22d417f88d7108e 0x1e1a0d6c7fb0fba) (w 0x72e2ee816b00f6 0x48c0a489fb11f1 0x5d453c8b18839b 0xe1c1c788191356))) (q (q (w 0x218442488d3185a 0x2de20e5c2e10396 0x72c06f893f035a 0xaec45a86b5039a) (w 0x8143ee80350ff6 0x1f7404b80350ff6 0x3ac3f18786806b 0x1b2204bc14b028a)) (q (w 0x6b604b84f3176e 0x2c620e5c3cf0d91 0x72c442840308d2 0x3ac03d83ed09ce) (w 0x2f5404b84f3035a 0x22d401a88a70d2a 0x16c08187dd0576 0x229c55287fa806b)))))) (q (q (q (q (q (w 0x24f2081c52b0a5e 0x72e1f581ad866e 0x133c07583ef0d91 0x40c335824907f6) (w 0x7361f381d48207 0x133c075807b0815 0x2c6424b85370792 0x28f440c8103039a)) (q (w 0x237c03688a7041e 0x23040e588b50576 0x25e082809680db 0x237a081c66b040d) (w 0x2e3c0d641cb947a 0x40c453813d116a 0x122c59241038fba 0x5143c3853f0022))) (q (q (w 0x10020e6c96d0296 0x2c6424b80bf1516 0x288c3fd81cd09da 0x22d441988df0d4a) (w 0x1f740368103027a 0x14e40e541cd9182 0x309c10a88b51032 0xd8436041cb8aa6)) (q (w 0x295c285853b0ff6 0x13b20eac8df041e 0x28f445a8573012e 0x237c35281d51032) (w 0x25e10781cb0dda 0x100c267807b01d5 0x2c6424b85370792 0x40c0e688a7012e)))) (q (q (q (w 0x1f7401a88c100da 0x14dc4a0403580b6 0x1b619980ae80b7 0xc8c5b7803314f9) (w 0x122c35286c106aa 0x12e42678b190a16 0xf44031868f0952 0xaec46f811b1212)) (q (w 0x18e02e88a70d3a 0x1e1c085898b0c05 0x2bc02e88a700c6 0x18e01a806d0fba) (w 0x14ac58c8a330d91 0x42c41a898b1742 0x2ab204bc4bf0d3a 0x53440c84c3071e))) (q (q (w 0x3ae58c84ed0246 0x2a540918cef1031 0x13fc3fd80bb01ba 0x1f7425f80eb0a5e) (w 0xcc449e40eb8a16 0x2c6208dcb8f0207 0xefc08d8af31996 0x229c185884701d6)) (q (w 0x2db420a40eb812e 0x15ac0af866f192e 0x238c0ef832b04a6 0x1a94096838f0dea) (w 0x46c58f88188237 0x234c2cd84a10f76 0x13c45c7856f11be 0x2e8c0618b190dda))))) (q (q (q (q (w 0xc2c44988d701d6 0x30e3ee8097114e 0x155449880bb1505 0x1a9419586e50cde) (w 0x237c3ee812d071e 0x1fec0ed8b1481d7 0xddc37682b68237 0x30c61b811a8397)) (q (w 0x25c45381cb01d6 0x1e3c30a40c38fba 0x94459c8197167a 0x132426284570cde) (w 0x275c243829906b6 0x1fec05d85230d4a 0x20644a18a9711a6 0x32404b88a70186))) (q (q (w 0x237c3ee889311ae 0x94459c40978396 0x12a4257899911a6 0xa641ad84c50cde) (w 0x224c46b89d7090e 0x2ec3ee8787003e 0x229c46f87fb0a46 0xc8c35b8b3a8187)) (q (w 0x2c640828a5d0916 0x3263c3884715e6 0x24c4064852f1419 0x15d40618375186e) (w 0x25c3c38b1b0396 0x234c2f782fa8187 0x3ac2768011171e 0x229c061881902a2)))) (q (q (q (w 0x72c04b87871636 0x1b40578063116a 0x33141c24063806a 0x15945b68415192e) (w 0xcac471866f0ad6 0x229c1c786a51546 0x237c44988d7156a 0x25e3ee812d0396)) (q (w 0x2ba061c11b0fb9 0x1a7c1d440c98206 0x1a7425b80c91742 0x206404b80c3114e) (w 0x11403680af06a2 0x1544a388ca812f 0xe1c56781d70c22 0x18c41b186e317c6))) (q (q (w 0x11ec36087030ff6 0x15dc055850b0a76 0x2e0422883e914ae 0x229c44988d71632) (w 0x2e5c40c86a500ba 0x1fea055c2bb11be 0x4643dd815f03ca 0x92426884a101be)) (q (w 0x4d45d080ab0a56 0x206402e88a70d3a 0x14dc2cd40c3972e 0x13745c080ab0aaa) (w 0x229c06184a90972 0x25c45a813500ba 0x1b43ee80af00c6 0x2e5c45a4063806a))))))) (q (q (q (q (q (q (w 0x25e1018819096e 0x1b22055c3e90801 0x2edc2688597157a 0x25c5cb88b50d3a) (w 0x322061c2031032 0x42c3c383a90d3e 0x2e845cb88b50186 0x2bc34e80971212)) (q (w 0x57a04bc2031032 0x4b404b88a70176 0x76410682031032 0xd403687dd00c6) (w 0x25e01a806c80c7 0x1a6c05dc5ab153d 0xf741988b23127a 0x4d42618b35077e))) (q (q (w 0x145c25580970fba 0x18c4608035015e 0x25e45a82bb11be 0x2c8c49e83cf0175) (w 0x28403c848e8177 0x24c3c38a811632 0x6d469889ff02ee 0x1fec1ba81a5035e)) (q (w 0x7fc423850b0a3e 0x235c2ad8b8c80f3 0x2bc03c87dd116a 0x1e42ad89ea80f3) (w 0x25c45380350f76 0x22d415d88df0fba 0xbea03cc0631182 0xd40578079193a)))) (q (q (q (w 0x18c46088b50fba 0x46447887fa80f3 0x404413409381be 0x4d404980791032) (w 0xd405788930fba 0x230445a82bb11be 0xccc04b88a700c6 0x1fea03cc035015e)) (q (w 0xddc1ba88df090e 0x12bc680409386aa 0x2e2c4f785290b26 0x79c28c80ef13ca) (w 0xc8c3468bce812f 0x24f2050c69b047a 0x2b142bd8647174a 0x30dc05087868187))) (q (q (w 0x25c3fd8a970186 0x21840d985af0126 0x2bc19987dd0662 0x136403188c1006a) (w 0xfc49e409380f2 0x24c453849d063e 0x136419888610366 0xd405783330fba)) (q (w 0x1e603188c100f2 0x9421681310501 0x164c0b284af095a 0x27945c589e902be) (w 0x960f3851901de 0x20641998bdd0fb9 0x2bc03188c100f2 0xcc40574035806a))))) (q (q (q (q (w 0xd8428f8a0280c7 0x22fc2134079889e 0x16445fc84530096 0x58c2ae8b650dae) (w 0x73a010c1e10042 0x2fba025c1d308ee 0xfac59240938606 0x1f3c09e87d0812f)) (q (w 0x1fc428287b08143 0x168a061c89b10aa 0x1bea064c5a109f6 0x1743f740eb81ea) (w 0x17457041018fe2 0x12b458141039532 0x8ac26284c908ae 0x275c36086fb0532))) (q (q (w 0xa5c18e410b8d4a 0x1f7a08dc35f1322 0x147c3f7413d8666 0xc420f41778a2e) (w 0x7362da88ae8397 0x13120e7ca911155 0xff445641d59252 0x81e07a88fc83bf)) (q (w 0x31ca10dc0391155 0x6cc057422b8792 0x5a60f481688367 0x9260648cd70b45) (w 0x9b631f83f10b05 0xa0601c88fd01f1 0x2c3214bc2ab0c5d 0x644204429d8aae)))) (q (q (q (w 0x220c8c4070b06 0xbfc1958329009a 0x86e10d889c8013 0x141958077065d) (w 0x90609b824080ef 0xaae002835f1785 0x52456842b7862a 0x3a407e82aa8573)) (q (w 0xb1e25c8be08557 0x80216aca5914d5 0x31ec59242018b56 0xb8609a8b3085b3) (w 0x125c2458b8112a1 0xbbe0088a5a85cb 0x18602a80610321 0x1d600d801700e9))) (q (q (w 0x6464b38b9509cd 0xbba17dc6af1255 0x157c2c642ef802e 0x142406a83b68607) (w 0x1d206ac4cd16fa 0xadc196430b892e 0x38c0af42b785fe 0xc761b086be861b)) (q (w 0x2de4197c2cb0e6d 0xcfe17f80051392 0x102c1a0c4bb05c9 0xd261e7866b0ed2) (w 0x31ca1a6c375015d 0x33d41a98a93137e 0x25c41fc435b9006 0xdae20d8d1e86c7)))))) (q (q (q (q (q (w 0x142c28c8b550da5 0xdae298836a86eb 0x1be439486110eb9 0x1a9c07380f71752) (w 0x1b045bc86c30cd2 0x39e17f83610d8a 0x39c36084531439 0xccc3e340e786c2)) (q (w 0x39c4f580f7815e 0x147c42e884f0b1a 0xe06087898881cf 0x31cc3be81750095) (w 0x5ac4c485dd00f6 0x4bc0104385821e 0x19ac63940218b5a 0xe4e59184970916))) (q (q (w 0xd6a1ccc67517ed 0x215402e8853172e 0x2f7c597435b8dde 0x168c63984490886) (w 0xd6c377849f0192 0x15bc1158bde873f 0x33443b4891b1952 0x2c54429422b896e)) (q (w 0x127c52188030456 0x1f1c0ec835b0dde 0xe7c10687e7041e 0x10243b1808a8457) (w 0x15cc1f2820f164a 0xd6c1158a450166 0x200a115c6ef093e 0x1d8c0458bdd03fe)))) (q (q (q (w 0xd6e3e38b250812 0x2e2c28c8c5d133d 0xd6a1cfc7e71936 0xf941158857091a) (w 0x1f1c42e839e86b7 0x1e9c1be8a8c873f 0x207c626848510c6 0x112a1d4c22b10ae)) (q (w 0x10543b28c9700d6 0x213c2c983a9133e 0x215c555864d10ba 0x324465443a98456) (w 0x145c431837d0256 0x105c40f839f0752 0x214c24684510842 0xf0e11588570f8e))) (q (q (w 0x5f650a817d0519 0x2941ec8b091402 0x7ac3f387a705f2 0x8ac42b881f03ce) (w 0x2af465443c7891a 0x200a1f3c32707af 0x8ac42b83c317ba 0xf1c40143c38f8e)) (q (w 0x8ac42b83c303c2 0xf0e1f3835b0f8e 0xf64500864302f9 0x1e9c17c80a514de) (w 0x207c0f381eb0fce 0xf94246822b10ae 0x5f41d4839e82fb 0x218c28b81a11006))))) (q (q (q (q (w 0xf9c42983c30dd6 0x215c3e3845106b6 0x2ec4140417d8456 0x26742e684228343) (w 0x2fa42c78bf90a1e 0x32ec1ec42818e0e 0x7ac3d382f9014a 0xa0440187e703b2)) (q (w 0x23841c3802113d6 0x215450481a10ba2 0x217442787c702fa 0x114411588570c9a) (w 0xf745924021891a 0x5f6091829f09c2 0x2943f381e90f4d 0x10840be81d7070a))) (q (q (w 0x17344ce435b83b2 0x1f9a1d4c4e1053a 0x2e5c42a43c38a3e 0xe141e1858e878f) (w 0xf1c40181fb06b6 0x23741c383a90246 0x1a945f4870711c2 0x217442788530ba2)) (q (w 0x123422884210c9a 0x215c42a8a090042 0xacc0c2435b8456 0x61628b86a50466) (w 0xf0e01c84ab10c6 0x215c326885506b6 0x2d2a1adc4510456 0xf941f984e7164a)))) (q (q (q (w 0x86246802106b6 0x142c28b81c710c5 0x19cc19388530b1e 0x1df442484bd1952) (w 0x2c9420481e300f6 0x8ac42b8c290f4e 0x200c2378555091a 0x1f1a0e3c0210af6)) (q (w 0x15ec40181c717ba 0x71e010822b10ae 0x12c17c817507b1 0x7640f581230f4e) (w 0xa041d483870fce 0x1c1c46e88e113d6 0x6842e886a517d2 0x1144326885d109e))) (q (q (w 0x842bf8555091a 0x8ac42b81c710aa 0x1e9c0b487e68097 0x5f41c38085070a) (w 0x214c2e888e10812 0x12c3e383c303f6 0x11bc0e388550afe 0x215c32680210aaa)) (q (w 0x123422884210456 0x223c61e80ae8043 0x1a5442a84630da2 0x218c2e886a31056) (w 0x214c32688e10dca 0xf9415c404b871e 0x215c2b0804a810b 0x23bc431404b8456)))))))) (q (q (q (q (q (q (q (w 0x215c010804b1a46 0x2672025c8530456 0x1a9415987070466 0x218c0e086070b9a) (w 0x215462a88e513ce 0x13042b0885d109e 0x115427c894a82d3 0x237414c83910372)) (q (w 0x2384360858f0b1a 0x2b0428b86a50e06 0x276442d417d8ac2 0xa1c12386310b9e) (w 0x12c0b4838f156e 0x8ac42b864d0ac2 0x5a64d58c728097 0x14641ba87e70c3a))) (q (q (w 0x3da0d0c64d1056 0x163c262815b0012 0x23a44318bd90342 0x200c01088e10dca) (w 0x136411588570096 0x5a63a5816882b7 0x2f40dcc92d015d 0x163c0b487e703ce)) (q (w 0x2f642e884f0342 0x13e4063818d0199 0x1cec4a5871b095a 0x23742c78c4f0532) (w 0x218c28b8703061e 0x213c0ad86db017a 0x12c401802110ba 0x18ec31c822b10ae)))) (q (q (q (w 0x944d880f6817b 0x8ac42b885d109e 0x26c44738aca818f 0x145c381830f0532) (w 0x31c3f3816910c6 0x2f436f86d90b9e 0x200c010885d0c76 0x2f611588570096)) (q (w 0xd944708b0f0e91 0x48c49140cd991a 0x33417f898e81ef 0x1a2c42e884f11ce) (w 0x91c34f83eb0bb6 0x1a94187818b13b2 0x145c38186130ed6 0x5a4431822b10ae))) (q (q (w 0x2164010804b1006 0x18c405e885b174a 0x11f409487c6819b 0x1b7c2c7858d03ce) (w 0x3343f38519018e 0x176c4ec868b048e 0x2f442d83eb0d3e 0x2f611588570c62)) (q (w 0x248c25489b51291 0xf0442c40c78292 0xa541aa8473159e 0x17e437183bf044a) (w 0x12b426486fb062e 0x3ec431866f0cd2 0x216c4a48b51136a 0x200c42e884f018e))))) (q (q (q (q (w 0x215c28c80bd0096 0x157c1cf40c78456 0x1f1c64d81e703aa 0x215c3f38519018e) (w 0xd92063c0bd0456 0x1d642dd874701d6 0x33614c84571606 0x1322094c85d1919)) (q (w 0x74a066c0cd01ea 0x5242ee8ac5168e 0xe1c09480cd0f8e 0x157c2ac8299067a) (w 0x24941878b670aaa 0x218c28b86a50e06 0x31c0c581f502d2 0x193442e884f017a))) (q (q (w 0x215c02588030042 0x181c0c240bd8456 0x31544f384ab10c6 0x193426080bd10aa) (w 0x252a05ec22b10ae 0x282438388dd189e 0xa6442e884f10aa 0x31e35286bd0d82)) (q (w 0xf5a066cacf11c1 0x2c0c2d780cd0aaa 0xa64326885d109e 0x285a094c0bd10a6) (w 0x2d6c33f803d1102 0x16fc2e185331112 0x1a641e78113176e 0x31cc2aa8859158a)))) (q (q (q (w 0x4a421588dd0c22 0x12c4018021018e 0x182436080bd10a6 0x1a9411588570d7a) (w 0x1f1c57487e6818f 0x1d9c56f81eb03d2 0x313c16083c90e66 0x31cc492858f0b1a)) (q (w 0x2174278855912de 0x2f442980210c9a 0x215c35e86c10532 0xc0a094c6a50456) (w 0x215c09480c708aa 0xbe41ec40c78456 0x1dcc3e381eb0f4e 0x8ac42b84990792))) (q (q (w 0x2f4429804b1006 0x7ac47987a68253 0x43c08b87c70efa 0x27fc0948c73034a) (w 0x214c010822b10ae 0x12c40181f5017a 0x18241d1865e822f 0xd5451b86bf05ce)) (q (w 0x2bbc4928631022e 0x142c352881f0abe 0x215c063851f0fce 0x3743be41178456) (w 0x19e433d807b02f2 0xf24554816b18e6 0x304c3b9810f053e 0x19ec06e415b903e)))))) (q (q (q (q (q (w 0x26a06ec1090b52 0x7d40d28ae306f2 0x1bc54441698836 0x5a406f816502be) (w 0x1df447987a703d6 0x1d7425c817901ba 0x146c427850f022e 0x7d40ad87c710ba)) (q (w 0x8ac42b851f0fce 0x2f442980c70a16 0x1be010804b1006 0x100c02f83ed1325) (w 0x37c48a816500d2 0x262404c81290efa 0x31cc24c83c91956 0x56c3e3881f00de))) (q (q (w 0x215c28f87e703ea 0x214c063850b0456 0x840258803017a 0x262409489f080bf) (w 0x7d40ad87c71956 0x8ac42b851f0fce 0x2f442980c70a16 0x1be010804b1006)) (q (w 0x2bc2c4811b0199 0x143c06f811902be 0x16dc4d340cd8a36 0x1a741aa80af0d7e) (w 0x2eb416381a510b2 0x1bc63984b9019a 0x2174427805f0246 0x56c3e381170d4a)))) (q (q (q (w 0x215c28f87e703ea 0x214c063850b0456 0x840258803017a 0x142c28f87e7173a) (w 0x214c1158857018e 0x2b1406a405f817a 0x223c63986af0af2 0x1a5442a84b717aa)) (q (w 0x207c43185d11a46 0x200c05e805f10a6 0x2c8a010c0210096 0x8463984b9175a) (w 0x1d3a025c10f1312 0xa7427088f51aaa 0x23741c383850246 0x21545048a2f11c2))) (q (q (w 0x11444778803010a 0x2174102804b0842 0x12e352802110c2 0x52427985eb10b5) (w 0x39a02fc02110c2 0x1f9c02f88551412 0x23bc401404b8096 0x23443f3404b8096)) (q (w 0xce406f811916b6 0x182c42c83cf176e 0x12c3e3802110c2 0x142c0898b2280bf) (w 0x346a02fc02100be 0x28bc46e829d00a2 0x4d40aa842317d2 0x218442e88551412))))) (q (q (q (q (w 0x1f1c02f86a50042 0xd042cd404b8096 0x2ea028c66b0ed2 0x2c8c49e869907de) (w 0x8fa02fc6b50042 0x189c29b877d106a 0x102c2df89a30066 0x1a641e7803f0b56)) (q (w 0x17c591893d0726 0x8435a804b10ae 0x17e1f288068097 0x215459182931279) (w 0x84260804b0ba2 0x1a7c1f581908097 0x24f45d2864708ea 0xb62010c0211646))) (q (q (w 0x464057406f971e 0x236c01788a28177 0x236198808c818f 0xa8a066c6eb0389) (w 0x77c487812b0d26 0x193435a82890be6 0xe4429882d09b2 0x30e464a828881ab)) (q (w 0x136406a80390666 0x19bc2ad84dc81bb 0xbe41d583870656 0x37410d8c9d0f5e) (w 0xddc1998c39026a 0x214c26c86eb01aa 0x120c10d40d58072 0x179c45381df031e)))) (q (q (q (w 0x20b426c88a10bd6 0x258a06ec1350072 0x352c0e7808d192a 0x23606e803909b2) (w 0x35601c896501a9 0x2ba06ec14b09e5 0xc8c05740e786fe 0x466188811c822f)) (q (w 0x2ba08ac115015d 0xc7c0574107820e 0x4a634b80ae823b 0x2ba0adc69b015d) (w 0xc24057416b91fe 0x6361b780ae830b 0x2ba0c8c237015d 0x8f405741a18476))) (q (q (w 0x716188823e8383 0x2ba0e3c3110489 0x2a5c05741d59472 0x81648480ae83d3) (w 0x67a10dc463015d 0x2c6c057419f8622 0x8de1888c808457 0x2ba11dc31118b1)) (q (w 0x2ac4057423d979e 0x55e1888156847f 0x2202003c311000d 0x20d405742458622) (w 0xa4e4bd80ae8503 0x2ba14fcb29015d 0xc4463042a396ae 0xb061888cc88573))))))) (q (q (q (q (q (q (w 0x2ba173c31114e5 0xc443ab42c5858a 0x4f609e80ae8607 0x2ba184c31116ed) (w 0x122405743118706 0x2be12b80ae863f 0x95e1e28977106d 0xc8e263866f13b9)) (q (w 0x3bc170c2e102bd 0x1b420edc80d03b6 0x215217dc21505f6 0x63c45a85f5017e) (w 0x168423786211062 0x2fe37683f70916 0x2cfc05f81db0141 0x4041fb86ed1136))) (q (q (w 0x79406140bf8a82 0x48440640c38f62 0x1bb405f82150926 0xbec1be810083cb) (w 0x22b466f869301f6 0x23a409b813b0be2 0x1554406838f0656 0x1f444f98a410242)) (q (w 0x21fc17588b503ca 0x226c05f821505fe 0x1f2c18841218dda 0x1794457413b8876) (w 0x167c23784750bda 0x24ac11f848b059a 0x215441886230c4a 0x10ec33b86d300c6)))) (q (q (q (w 0x1bb410d86af0cfa 0x155465a86e083cb 0x8fc24b82cd0b3e 0x10ec33b86d30c56) (w 0x1bb410d86a30cfa 0x15dc245859e847f 0x66c15083971256 0x17b4457823f04f6)) (q (w 0x1ac409d88b503ca 0x86c42a86d30d5e 0x20c409080630876 0x40205fc0bf0dda) (w 0x8341018c3903b6 0x2fe44d80bf041e 0x83c3e8820303b5 0x48610681011136))) (q (q (w 0x2dac456876b1295 0x23840de82bd08be 0xe1c48a89b10dc6 0x22c437782f50756) (w 0x1a9444d887f1062 0x25ac09883428277 0x1a9447c89b11932 0x1ac2f586288337)) (q (w 0x1ae0af816103de 0x5d413a807d0f29 0x75c0e982db1436 0x115431a85550caa) (w 0x304435d809108a2 0x132405884ad0a42 0xd1c01681ef098e 0x1ac0918a89003e))))) (q (q (q (q (w 0x1bf439b871f0e5e 0x22d40cd8387071a 0x161c249880d0276 0x98c090887f1162) (w 0xbfc15c80f5154a 0x23ac1af835906aa 0x275411280bf011e 0x1ae44d83370fa2)) (q (w 0x1b8c470845f122d 0x1ac031413b8d4a 0x142c090897880d7 0x66e03588550332) (w 0x1d7409283050fa1 0x1ac42a887f1162 0x12943d8845f0aaa 0x22d435286e30c62))) (q (q (w 0x15940cd87030c12 0x226c05f808f11c2 0x2e413480b4824b 0xcac19481bf0376) (w 0x177c5b684390cde 0x23840358855024a 0x1b8c31884a50f62 0x1c0c30488b50d4a)) (q (w 0x2fc047889b0336 0x1ddc0798c46816b 0x2db42b684c90cde 0x274a05cc40f08ae) (w 0x1d143b883650b62 0x1dc0988a89192e 0x2dac56e8a3101e6 0x1f4405c813b095a)))) (q (q (q (w 0x22c42c380b500da 0xa64035885510fe 0x117c0cd86c10e06 0x1a9444d86e311c2) (w 0x42a03bc0bf011e 0x117c03b89b10556 0x21fc45886e311c2 0x66c360806b10aa)) (q (w 0x226c05f808f0d4a 0x2a6424d81f680ef 0xae418285770ae2 0x1bbc40682ff1082) (w 0x62c06187d0816b 0xbe405a8c8d00da 0x1dc1c3838f0756 0x48445888b50dde))) (q (q (w 0x1c0c14c835500d6 0x23c352819b0d82 0x2a240b04077817e 0x21542fa8076816b) (w 0x8a449f406b80d6 0x3bc677407781fa 0x13c43bc856c8173 0x12441ac8a990e76)) (q (w 0x117c5df8c25086e 0x23843f882bd0aaa 0xa3c22786a516ce 0x4c41758915116e) (w 0x65447c8329101a 0x22c42c383871546 0x1bbc035887f1062 0x1f4403182ff116a)))))) (q (q (q (q (q (w 0x18e421b40bf866e 0x1cc43528b6711c2 0x22c447c83290262 0x269c01482ff10fe) (w 0xac41aa8b7901c6 0x18c0b988b706d2 0x2fc1d583370fa2 0x22d442a82f50dde)) (q (w 0x22bc3f281aa8187 0x26441c486091672 0xda415880c303fa 0x8940148b5301c6) (w 0x5cc4d38b79116e 0x22c405f83ab06aa 0x1bbc035887f1062 0x18c17f88b505ea))) (q (q (w 0x2fe42a83370fa2 0x8341018b5305c1 0x1f4403180bf03b2 0x1d205fc855066e) (w 0x3102061c5330a8a 0x3be17f832d00ce 0x320a079c3891895 0xe24077410b81e2)) (q (w 0x3be11482271362 0x48640580391019 0xee2092c48b0615 0xb9420082e70062) (w 0xf3c1a481870976 0x246a0b9c66b0ed2 0x66e2b781878dde 0x343c1e48af30a56)))) (q (q (q (w 0x210c58381c30812 0x124c3ea41ab893e 0x1bbc5218a0b1022 0x6aa0dec2810377) (w 0x6ec115877f0ec6 0x6f624f8113037a 0x6fe65487eb1a19 0x256c1e481bb0525)) (q (w 0x12dc0de85730ade 0x10620ddc113093e 0x4920decb9d0212 0x1d20e1cc15146a) (w 0x1b220edc94f0c9a 0x66e5c781130336 0x134406989a50f31 0xdec1f28c150ce6))) (q (q (w 0x13b424585731466 0x80c1b941e5896e 0x7de47c838f1026 0x15d44098493037d) (w 0x44c0fb8123142e 0x19cc1e48293092e 0x76a0dfc4b71742 0x6fc0cdc1e50336)) (q (w 0x100c02a8786837f 0x13cc1f581c301a6 0x2e8433981bf17be 0x66c24b83c900b6) (w 0x172c364419b896e 0x6ea0dfc19b0226 0x66e0cd81bf0bce 0x1fd43ea89ad1199))))) (q (q (q (q (w 0xbd45b141bb8bce 0x5ac14b81bf8dde 0x4140dd8a5d126a 0x2edc29d8af30ae6) (w 0x6c276814501a6 0x14e429b80190a56 0x6c2b983e70336 0x5ae0cd85370a56)) (q (w 0xe3c0ca806307cd 0x28cc0b588130fae 0x13b42b98145029a 0x66c29b852b0036) (w 0x34c5db86c9096e 0x12dc00d84ed1466 0x5160cd85370a56 0x5ae20187630395))) (q (q (w 0x65625b83cf175a 0x1b220b5c4cb02d5 0x2bcc2b98a33032a 0x12dc4238075024a) (w 0x5140cd85370a56 0x1e6402a81aa832b 0x20f40b584d307a2 0x65424f81450336)) (q (w 0x15cc0828a3309da 0x10220d5c4b707ca 0x127c0a2815100aa 0x5461f284ed032a) (w 0x12dc0b58907083d 0x343c0b5c3e5020a 0x127c2b9815106a2 0x12dc519819b028a)))) (q (q (q (w 0x5aa0a8c195064e 0x5440ac83f315ca 0x5140cd85730356 0x14dc0ed8195093e) (w 0x290a0a2c19b0a56 0x22820a8c49f0dde 0x352c2708bc10bae 0x226c2ad813515b6)) (q (w 0x2b6c47d84e082d7 0x1acc0c28180832b 0x2c5c420842b15c2 0x19743338acf0c7e) (w 0x1b0430483550532 0x158c2cf850b0e06 0x80c0ca85550ace 0x228c14583870dde))) (q (q (w 0x4d40ac887b105a 0x1a9424f8b971016 0xa220c0c08d1152 0x98c0c0819b84c6) (w 0x6060b5889d1136 0x1bbc0df887510a1 0x29842aa8d3c8357 0x1bbc10182f50356)) (q (w 0x202c09a816b113a 0x226c04688a9172e 0x6bc0ba878682d7 0x18a406f80451886) (w 0x2b2c39682ff1846 0x195408082910e66 0x142c217852506aa 0x183c10987031322))))))))) (q (q (q (q (q (q (q (q (w 0xe2436f85670ac6 0x22641458195071a 0x1ad4429887b1146 0x202c10181350b0e) (w 0x229c2f588a1172e 0x17d46a5889d1136 0x226c32685eb1142 0x6040b588528203)) (q (w 0x352080c101114e 0x32543e780d592fe 0x1a0b5c8a10b0e 0x17d44298063066e) (w 0x226c450816b114e 0x13b425f891082d7 0x34ba0c0c8331466 0x214c21d882d0256))) (q (q (w 0x10ec09541ab80c6 0x3e601c80f88377 0x4320e1c6471749 0x1a9428b84c908ae) (w 0x275c54e810c8397 0x7960c885c2821b 0x21020fbc2210815 0x43c5d6421382b2)) (q (w 0x261444688288437 0x10f42a74227866a 0x10fc23382ee8457 0xf3c34c85bf080e) (w 0x261444684b90d16 0x6b2113c227066a 0xcd43c3807b02da 0xf3c11386990222)))) (q (q (q (w 0x100403d83b8835b 0xd8c3d1423f8816 0x9a6658859303b2 0x13ec27f83ed066e) (w 0x1ec00b816d080e 0x10f423e850b0436 0x1234251849f0ed2 0xcd434c8111047e)) (q (w 0xf3c11381ad130a 0x153c044823a80f7 0xee421283bd080e 0x8fc21e849f00f6) (w 0x86c3b48111035a 0x261419a822703aa 0xf5203dc3cf0d32 0x4462a78d110c2e))) (q (q (w 0x1efc3d081eb0b25 0x1ef45de87de82db 0x1ecc5de87d2835b 0x29c2c941d58fe6) (w 0x1ec0d6807b00f2 0x14c40ea816d00d2 0x127c251848d0222 0x1004034847d087a)) (q (w 0x142c03d83cf080e 0x2eb406f893e82db 0xbc4112854f0972 0xbc64483f9007e) (w 0x161c0b6869909b2 0x170c112893e835b 0x37c28587030c12 0xc9c05487fd176e))))) (q (q (q (q (w 0xd8460e40a9879e 0x2f54442811083ab 0x222a10dc327079e 0x86c3ef822783ce) (w 0x2edc06f80a903aa 0x161c285807b079e 0x1fc411387d08153 0xf3c0d680a916a6)) (q (w 0x73a054c50b00f6 0x8945dd41ad8a72 0x32241fc803f03ab 0x1ec46187f30fa6) (w 0x6b605481ad02da 0x9bc23886ef0cc9 0xa9c08c81c50036 0x333c2df8bad0066))) (q (q (w 0xf3c34c867f0d02 0x14dc335849f00f6 0x1bbc1ce42279086 0x2eb4018808a8477) (w 0x8ec2d083030422 0x127c03d83cf034e 0xee20d3c6ef1086 0xfc45980330036)) (q (w 0x89c0d389850b56 0x6b4421866b0a6e 0xc0c5d6403382da 0xc61e780830062) (w 0x5b635286090639 0x1a6450b867f0b7e 0x75466341a7879e 0x9140d384fb0a9e)))) (q (q (q (w 0x86c4618bb70062 0x51403d87d30fe6 0x69a0d6c0a90066 0x170a069cbb701a6) (w 0x34c212803d02da 0x6b4205822b09f6 0x51410d88c30fe6 0x26140548033176e)) (q (w 0x210c2a74033879e 0xc24345807d14e2 0xb9c1608bad02f6 0xf3c34c80330016) (w 0x34a408c403380f6 0x1334267868b0976 0x1ec1e786990066 0x1f45eb80168067))) (q (q (w 0x12e40cf83bb14e2 0x133440b85a90d16 0xcc1e78699130a 0xeec2468982807b) (w 0x261425d82ef033e 0x123405540a9879e 0x9c404540ab802e 0x101c20089950946)) (q (w 0x2eb408483b9077a 0x2ac03d89850152 0xcc01e85450a66 0xc40fb408b879e) (w 0xcc01e85330116 0x8f420f4031879e 0xb1c34582ef0156 0x261405d8989175a)))))) (q (q (q (q (q (w 0xf3c018829f0d32 0xa4c24f81108067 0x106420f83bb0802 0xc414f89850772) (w 0x1a2201ec033079e 0x812045c0ab0932 0xf2054c23d0d16 0xc405483cf0116)) (q (w 0xcc23e8268807b 0x13fc285866b0842 0x1c242d586890946 0x261405484250cfe) (w 0xc414984fb053e 0x22e01e84b9079e 0x22c0f2865b015d 0x1094344805900ca))) (q (q (w 0x2eb414f89850152 0xf3c018803d0972 0x302c3d187b280b3 0x33940b281d903a2) (w 0x37c335803300f6 0x13ec2d584a309fe 0x12e45d686890526 0x14c02a807d00d2)) (q (w 0xf42128059080e 0xc414f89850152 0x4744ca4033879e 0xf425c8bad0066) (w 0x1aac3ef40318062 0x12ec25c82ee8067 0x14e1f78404807b 0x55421186b917b5)))) (q (q (q (w 0x3c402ac55b026a 0x1961cd819c80b3 0x1812045c55b1781 0x45a054c99d0962) (w 0x158456040ab8342 0x12c0108c54815f 0x1c0c32786e08177 0x215402e88570a2e)) (q (w 0x2ec43186a50042 0x12c42980bd10c2 0xefc11283228177 0x2f607a85bf0b82) (w 0x1702004c0f50011 0x1743a640d38d6e 0x214c01088550176 0x13447c40218096))) (q (q (w 0x2b3c169404b9362 0x12b439c8711004a 0x1324216899e809b 0x4264e881168177) (w 0x44607c84ab0aa1 0xd208ec0fd04ad 0xe403541558bea 0xdac03a416d8982)) (q (w 0x14e403d86a108fe 0x1d6376820f1482 0x251401a85eb02d5 0x1d40b6820f0dda) (w 0x3562c380d482f7 0xe3c06a89550069 0x309c2d081210aaa 0x5ac0bd8cb90916))))) (q (q (q (q (w 0x83c37680751136 0x179c209407582da 0x1d434a869302d6 0xbc61c407582da) (w 0x353203ac0750fa2 0x25f206ac0430aa6 0x13920b5c0751066 0x1b4c33e86870b2e)) (q (w 0x63c686416d8d9e 0x20cc3e285cb02d6 0xe94222416b80ea 0x1bb45ef861d16c6) (w 0xd5406b843a82f7 0x188c4af418f8da6 0x2dd429e817b031e 0x80c0b587d70302))) (q (q (w 0x10c06a820d0f7e 0x1d40a288330f9e 0xfac56c40758dda 0x3563118497028a) (w 0x35430e86230d91 0x5ae006873c81ab 0x3034204806902b9 0x47c0098a5100c6)) (q (w 0x48c0ec820d02d6 0x13b42a980b31486 0x35436683e50916 0x51403a81590dda) (w 0x4141d0816c8027 0x1bb41f285730aa6 0xe8436940b38026 0x2cc366853d1482)))) (q (q (q (w 0x1aa009c6ed0026 0x2ce0098075011a 0xf3c009802f0695 0x1bb429c843b0552) (w 0x73206ac0630166 0x11bc38281df0bce 0x11d44c0887d0026 0x1bb434a84170dba)) (q (w 0x211c0b980b30a72 0x85423a820d1302 0x1d40ac86ed0dba 0x47e06a80b30a72) (w 0x168a0abc66b02ad 0x1bb41b5812507ea 0x60a0aec6950a72 0x20bc4a285850d5e))) (q (q (w 0x47c0ab815d1236 0x4c03a81590dda 0x35405986950a72 0x35410980748027) (w 0xcdc01040138026 0x303411b87ce80eb 0x3560f08aae8167 0x47e1c68cc11361)) (q (w 0x11720abc0311a19 0x57622a86390ace 0x2baa0abc5cb02ad 0x1bca0b5cafb0c8e) (w 0x18a20b6c1270262 0x5b44fa8c2f0092 0x5ee20687250e56 0x6061c681fd14a9))))))) (q (q (q (q (q (q (w 0x5de0bb84a70ff9 0x100a0bdc2ff02f5 0x64401041838442 0x646572883c831f) (w 0x31220cecab319b5 0x1d6c07c419f8aaa 0x6b6018889c834f 0x7461b0851f0d85)) (q (w 0x67626c88490339 0x30020eac33d15fd 0x32620f2c57b0af2 0xa406541f7871a) (w 0x41c0d740cb8096 0x22466d410782ea 0x2f2c2f78c64840b 0x1064212841f077a))) (q (q (w 0x1eaa108c3b90042 0x3294349861701a6 0x10a2069c3bd0f0e 0x343a109c56f0ae6) (w 0xedc26c82159566 0x197432581048437 0x142c38186090b82 0x1e0c10986ef0b32)) (q (w 0x127c10d82230796 0x1adc1de87871566 0x41626c83b70506 0x8210dc985076d) (w 0x18bc0df82218be6 0x1e1c009821b0efe 0x6fe1e483b704fa 0x1e540df805d0f01)))) (q (q (q (w 0x8541db4105820a 0xedc6838220837f 0x352c68742218efe 0x1e741db81bf0442) (w 0x86e10d81bf820a 0x17bc41e81a71565 0x132407a815a834f 0x341c38186090b82)) (q (w 0x1e0428b81a70042 0x1e741db83bf0436 0x6fc4d08783020a 0x4163c383bd0d6e) (w 0x4142e3802f0429 0xdb20d3c82d0f06 0x3e410a41bf8a8e 0x1e0c08285c7034e))) (q (q (w 0x41408c8a20834f 0x1eac0d9421b82b2 0x4141de80630042 0x1e0c009879d0f0e) (w 0xbc3ca86950436 0x2734277421b8f06 0x160433e80df03c2 0x314c5e281bf1012)) (q (w 0x41401787950436 0x109420f83bb0772 0x1e743c386eb034e 0x32920dfc7830026) (w 0x2dd43d581a7040a 0x4141de8787037e 0x69c20c8425083e 0x16e426441bf8f06))))) (q (q (q (q (w 0x1e6c07a893f03c3 0x4143d5877f0f02 0x1e0c0df8787077a 0x814108421b8a16) (w 0x106421281bf1256 0x8163c181a7083e 0xee434f8b0b1049 0x6fc495878701a6)) (q (w 0x107c20c8783084a 0x179c3cc4211834e 0x4143d5877f0422 0x86c3c18787077a) (w 0xdc400e4211840a 0x1e7406a80251012 0x1dec63281db1616 0x1e0407a83b9075a))) (q (q (w 0x84433987870f36 0x1e0c0df892b01a6 0x109420c841f040a 0x1eac3bf85e7034e) (w 0x1e0c3c383bd020a 0x142c0f080ea81a7 0x4143d5877f01a6 0x1e6c3c080f5077a)) (q (w 0x1e0c0df8787040a 0x31e07c80c681a7 0x3e206ac49f0249 0x15d40f241259452) (w 0x4ae111812a834f 0x3e20edc1ff11e5 0x3402b41e1840e 0x15e29d8094801b)))) (q (q (q (w 0x23204ac23301f1 0x2614028408d805e 0x7962fd878880a3 0x3e2103c1450f85) (w 0x261432b42118566 0x8862fe899c8437 0x53a111c5fb1605 0x7744f4414f83ea)) (q (w 0x5761ef815c83bb 0x2420c4c2290311 0x2a9407c40918766 0x8a61768020844f) (w 0x82115c2df0041 0xbd4010423385e6 0x18e0318020846f 0x8211dc2f70041))) (q (q (w 0x21c010423f85c6 0x2260448020810f 0x8203ec07d0041 0x96c010425784b2) (w 0x8d611a802084b3 0x8211cc2390041 0x9d401040838106 0x96e131825e8043)) (q (w 0xc320e2c2630389 0x6cc031425f824e 0x1e0c0df87810072 0xe606982050f36) (w 0x1e0c01c80130f39 0x1e1c08283bd123e 0xe63c180d30252 0x1712069c0d50801)))))) (q (q (q (q (q (w 0x1e6a094c15b031e 0x3ae11280eb00ea 0x3ae0758b2b0b85 0x4a20a7c915029d) (w 0x145c1de810501d6 0xc43c040eb8072 0x3ae66a878701d6 0x1a7c2ed82d104b5)) (q (w 0x3ac2f7879914ca 0x101a075c3b9077a 0x37c0b240898112 0x48c0b1418f9442) (w 0x1e040c7867309d6 0xeec1dc8105158e 0x21c576418f8072 0x1a423e818e837f))) (q (q (w 0x1e940f584070802 0x3004044879b037e 0xee43c3810501a6 0x22620f84250832) (w 0x1dfa0c7c6990b89 0x6fe3c385f30062 0x1b1c3ca420580ea 0x3a407582b70e6e)) (q (w 0x874112806701fa 0xd6430485c30396 0xeb44c6870306be 0x1b408282ad0ef6) (w 0x8143c085170efe 0x29940c8425b8072 0x1743ca80eb043e 0x5643bf825b0f3a)))) (q (q (q (w 0x1d42f982050f02 0x136455980ea8323 0x17bc2f9877f0f32 0x84c2858186840b) (w 0x18244eb85170f3a 0xe40c8879b01ea 0x3ac10e85c30c32 0x222075c787020a)) (q (w 0x8140c3c4d9042a 0x6fc3c040eb81d6 0x22401882148427 0x814075878109b2) (w 0x2bd43c340898f0e 0x142c5a7803881d7 0x3ac08c801d099e 0x24fa00ec191020a))) (q (q (w 0x743ce81bf00b2 0x6443cd80890f2a 0x1dfc11780548073 0x1e541de8105031e) (w 0x1e6c00e879d0112 0xe40df82250322 0x1740f0879c803b 0x2243ca81910f36)) (q (w 0x61a00ec01d0f02 0xef408280398252 0x81401c4089803a 0xe600e83bd020a) (w 0x1e6c02e80d10f39 0x34601c87950322 0x127c37782030b41 0x654404879d0aaa))))) (q (q (q (q (w 0x1e1c09a8b971a96 0x6443cd80390f2a 0x2a201cc5e70f32 0x2fa421188dd08b6) (w 0x2a6352855b0e0e 0x84a01cc0390efd 0x7401c812901a2 0x1ed200ec105077a)) (q (w 0x363fa8811001a 0xc6201cc1011151 0x34607881610046 0x1b2a075c2470041) (w 0xa32082c6af06fa 0x202a08cc229047e 0x27d2094c89b0aea 0x19b409a8b6f0baa))) (q (q (w 0x61e02e803882c3 0x63e3ef802f0f9d 0x64626c80070399 0x11ac16a8b250039) (w 0x1a7c5d285ab0c8e 0x2e7c5ce41bf87d6 0xfbc12c858283c3 0x16ac11c89f8840b)) (q (w 0x8565be82448427 0x3382105c20b0389 0x54c4a4421d8796 0x2540ae84150222) (w 0x1a9445e88830422 0x230c2f785eb0bce 0x1ec44e84d9039e 0x2272088c5cb1266)))) (q (q (q (w 0x2a8421b415380f6 0x1a94624838906b2 0x31ac0fc8c7905fe 0x217c03681fd023e) (w 0x220c2d781530956 0x230c08886a5117a 0x1d2088c4d9039e 0x44608888b90be6)) (q (w 0xae016802b127d 0x24fc5bc83590311 0x5761ac8d4882a7 0x7e626f845909b9) (w 0x24cc2f580311181 0x16ac3d542119176 0x185c04e812a843f 0x34dc4d0409d819e))) (q (q (w 0x15cc31f827e8453 0x5c008801c845f 0xd4c2bb80118036 0x8412389f4802f) (w 0x167429580d48037 0x112400842398b42 0x8fe2a980c90b46 0x26e400b84750b09)) (q (w 0x32654985a10192 0x1a4c31282350b81 0x44608888aa846b 0x432052c0a50021) (w 0xdca086c2ff0d8a 0x1a34084425981aa 0x56c2e185c1077e 0x236c01287fc8213)))))))) (q (q (q (q (q (q (w 0xc8212dc0051186 0x4443e9426383ce 0x9be07a8af684d3 0xc3a138c265127d) (w 0x1cda13ac3590d52 0x1456b86f9055e 0x454536811684f7 0x56c07380aa822b)) (q (w 0x39e0c289968157 0x45e18384af0ce1 0x27220c2c29b0389 0xa6435e427d85fe) (w 0x4ac46a427f8d82 0x269c49f83550556 0x233c3b689b104ce 0x1b43ea42678bde))) (q (q (w 0x2d605a87368503 0xa92141c3cd0389 0x1b2403c81130186 0x14c400842898182) (w 0x3c00a801c8523 0x2a244fa400f8032 0xffc0de8244802b 0x10040308083087a)) (q (w 0xf241f584f3080e 0x2940624019801e 0x42030c1f31586 0x8ec5618061092a) (w 0x132401586f680c3 0x12c0a080090e22 0x2656b82ff000a 0x1a4c30b85ab0179)))) (q (q (q (w 0x2f60ea88d8814b 0x31618b8ce90631 0xa0a030c1f300c1 0x2661e58cc70132) (w 0x31420a0c21509a1 0x3c06681f5122a 0x235428b88a0837b 0x7ce4b087ce83ab)) (q (w 0x8560fa83950755 0x3341be814f0379 0x18dc4f040cd801e 0xd641af8736829f) (w 0x60a11dca89037b 0x20c1e8842107ca 0x2e14008418383c2 0xa0e007828c848b))) (q (q (w 0x28da146c00f1229 0x3c20f4293801e 0xa6e0078a8c852f 0x2be214fc00f15e5) (w 0x3c52942a1801e 0xa9e0078824854b 0x2892154c00f18a5 0x3c44642ad801e)) (q (w 0x33e00780ce855f 0x6ea0d4c00f0351 0x3c0b941bb801e 0x466007811882e7) (w 0x81a007c00f0139 0x1ba40218845053e 0x1be1f5806e8087 0x47c1ae83571865))))) (q (q (q (q (w 0xbfc07d80d70632 0x331c040820a813b 0x2ebc14b40fb843a 0x68e0d18810840f) (w 0x2ce2105c67509ad 0xc406440938126 0x3212064c6ef093e 0xba4149421d83d6)) (q (w 0xc52149c4a3034a 0xbfc09c8c490312 0xec1cc851c8273 0xc6201dc1b50426) (w 0x23320c4c3151232 0x231214bc7df00f6 0xec214fc7d700f6 0x4d421180d1053a))) (q (q (w 0xa762ad85ad05fe 0x20e041807d0039 0x352159c2cf0505 0x28c56d42b98486) (w 0x982045c55b0116 0x72051c02105d2 0x7244d34261808a 0x206a0e4c2ff062e)) (q (w 0x16461142c1972e 0x9dc12a88e680b3 0x1d0c37b83670e5a 0x1407f816d024e) (w 0xd0c00a416d852a 0x15200ac0050e6e 0x269c18b889b0052 0x1c5a02ac2ff11d6)))) (q (q (q (w 0x156447c81711512 0x1ab46248389068a 0x269c0148bdd000a 0xbfc18b80e301da) (w 0x19c45e384b48053 0x5c611887250432 0x86631a855f0dc1 0x235213bc029067d)) (q (w 0xbc3f841cd839a 0x4c46d42c78ffa 0x2d60ae80b4859b 0x22da167c0131151) (w 0x4c3ef42d18026 0x230c05288b885a7 0x38c2c5817085ab 0x2de44d3898d01e2))) (q (q (w 0x5c60fe82ff0d4a 0x1d8427b84110a05 0x1e4c58883a685bf 0x17f45f488bc85c3) (w 0xa61ac802885c7 0x230a172c2ff187d 0x1bac00742e79522 0x169c065832a85d3)) (q (w 0x219a065c2ff0712 0x150c14842eb8c62 0xbb614682b28523 0xbbe1808357062d) (w 0x65c39d8b0f006d 0x3b40f3826305de 0x194432980b6806f 0xb4616888aa84c7)))))) (q (q (q (w 0x2f2179c2cf1139 0x26bc00e42f58c62 0x2cf40b642138426 0x4ac098850b118a) (w 0x1fdc1aa80ff019a 0x228401288eb13aa 0x15e44c4801085ef 0x21c03042fb8af6)) (q (w 0x22ec0a8881280c3 0x2af45ea81a68603 0x86a0d3c145101e 0x151c2988c871382) (w 0x242089c1130a16 0x131c26485150b12 0x5ec0158347154e 0x44c450809181ea))) (q (q (w 0x19342f886c9000a 0x281a089c0131176 0x1cdc10dc021071a 0x24fc5448069044a) (w 0xbbc40e816502be 0x23143fb8c8701da 0x4c45d80310552 0x124c40982ff046e)) (w 0xbfc249881305ee 0x22ec08980350dd6 0x44e46a80050026 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,1139537709519003701),(4,27808467073957205805088792),(6,8412377381734373883920),(7,1153060609002889445),(8,14631420108),(9,2072801),(10,17614339893546772307871327050002382852),(11,77379554494589265062920351),(12,571994192540074015419296817192),(13,6493992579054998716438),(14,9798992004),(16,792724804889280552),(18,3911146639523953483801),(20,563003283695116313),(21,4630945797),(23,16980287575),(24,16175112405),(25,9297843639466133823521),(26,1966192),(27,2292174757819853593112877128196121),(28,1135024768069304345),(29,344405636849644648944180243098508821831720),(30,117112150016204),(31,127008962683044),(32,1139528917520195732),(33,1139543211977138352),(37,4161183751),(38,144295842208424501422240754706784664666141),(40,8449622217735689380000),(41,1040445876286324871),(42,64685353205752066457534489),(43,1013431976244519057),(44,3763572688032916373529),(45,123709353992340),(46,15100207189),(47,968387732492722311),(48,8892312515668482334760),(49,426024),(50,132506990723263),(51,3557154857),(53,123709421158486),(54,1253428),(55,127008694263941),(56,382828509992763397),(57,436871705521192977),(58,1253416),(59,46732801286149),(60,563003283292266521),(61,15369674905),(62,9195020328),(63,7674638256169058181253),(65,9799016488),(66,118211392823449),(67,9731907624),(68,968354193227153448),(69,463924093771784214),(70,16979255321),(71,138552828133500),(72,153825244188261732520676126714310930268185),(73,11145132064356276853437671543144479855320120893444),(74,67076048461901),(75,127008023117957),(76,4888645091397715948852425372639273),(78,302089409809584224598495567876),(79,9961593115210722435078),(80,1013427578130858008),(81,328070421235840497135277286510448067264552),(82,76473450461726237012697113),(83,5756068777312087449624),(84,309518863655463442462242521113),(85,8449410521610939695156),(86,1085494519158989007),(87,6510043167),(89,954848893110493205),(90,20771337532981402741265640758886596612),(92,382823012703084566),(93,262471096758663081733174534164),(94,37480759169164819210534940),(95,1013427571419430952),(96,138554573111420),(97,1080985420899664029),(98,307041168601522567406644592660),(99,8322375767),(100,9298244504369231470752),(101,37782031181703061866479637),(102,9445872508950931562653),(103,139104396026033),(104,238718269719232517),(105,123709689479364),(106,15101280465),(107,46733271146525),(108,1080981019094589574),(109,716156463458975889),(110,1040449725718012039),(112,168797668150216573936684183442075429158916),(114,2474706541639984282934696663859250),(115,74357940935341591244529716),(117,792723703497818151),(119,32038969428718725579972633),(121,262463237929052726270122672134),(123,127008023134231),(124,8322211925),(125,72846267165492339047571497),(127,37480611392544198384386070),(128,963886876879126553),(129,8302016735550037934284),(130,1153060609204117661),(131,66497856775239681491230772),(132,71335072812815776356147252),(133,238718270792998917),(134,4612190472168892964884),(136,123159664861280),(137,38219665973252369009458398644264042521),(138,604181237028121879175312220212),(139,67076786659347),(140,132503634845736),(141,68723033874452),(142,55531041890309),(143,8187715631),(144,1139528367697281054),(146,47834460299289),(148,8302039252440206442526),(149,139104396026044),(156,262471701295265276007469621271),(157,2535563672762327775647406762737694),(158,138546787024920),(159,47832111587335),(160,604181237950603195849507004469),(161,12684599404),(162,15101255893),(163,8855437072709656502429),(167,2535581008456939921866618655162412),(168,132506252402847),(169,309517049565537041295142453266),(170,1966121),(171,1085484618386038808),(173,16443547700),(174,68723436593172),(176,463925193283641369),(179,414377898989232148),(180,66196547653035009932132484),(181,8855477612803757105362),(182,168797668332686451383461631723205573001220),(184,170158133145896636136859678387986084667417),(185,69219305198679716030251061),(187,1135023664799686749),(189,252569994295951701054561918980),(190,4612163453319907917855),(192,1819522976048472117),(193,8892299034556414074920),(194,797227852612673577),(195,9298172440727744339993),(196,262463237560104336745761579014),(198,139100906020916),(199,684615318920396824),(200,1139494275454263349),(202,126999901954070),(203,1842030525603495980),(204,131955757334569),(205,126458064961577),(206,8523364120095464931460),(207,1826875),(208,125905692565556),(209,8412719718539650170910),(210,66196547783641049131622548),(211,9335092951022750662686),(212,9445818459708693405855),(213,1139543211103649844),(214,1085493419310841940),(216,2271904725501417417617634327117868),(217,8412152194057900466201),(220,3489988632),(221,139104396025908),(222,14610384314609596538926),(223,1080990919531618450),(224,125905155432500),(225,1080990919531618510),(226,774709854475821097),(227,1026915284114505781),(228,25389656059902232839208966),(229,37783064370525569305378836),(230,126458199507046),(231,139103255052384),(232,563009333559205917),(234,9298194957618987671645),(237,132501822644359),(238,436900846605951005),(239,139103523487844),(240,117111814070405),(242,33853944789819433645621292),(244,968361341596360756),(248,67103463518287554891948182),(249,9298113859840010592280),(251,8188207151),(252,47834259382294),(254,8389042221),(256,139103724937421),(258,130857386958888),(259,968387730009636996),(260,15033098307),(261,138003474981012),(264,126458871324768),(265,69823915682439620360978472),(266,9445579739238004678813),(267,224307217989731),(268,67077793390671),(269,6493992579054998773800),(270,436862909226819591),(271,1139543212379906244),(272,277332120254960645426268094510),(273,277331515718263861816842534956),(275,47834460495901),(276,9445872508951535780004),(277,11879702568),(279,1085494518890553551),(280,10773348923201055662084),(281,11879456808),(282,1139536614974136360),(283,16174686248),(284,1153045214564884640),(285,2535563663694314068746129669021700),(286,125909249073204),(287,9445800442560465469600),(288,2150098843603310617694332073992196),(289,9224385467181551575197),(290,9076766471448373223574),(292,633893309866241387797308178456),(293,3557154823),(294,12027628455864977121286),(295,2150190453584585937943940529537028),(296,6912622639),(298,10847144907794660253702),(299,127005338427432),(300,8302025744948516880543),(301,9298167905236374167577),(302,9076838540037728886919),(303,29139205824531),(304,9798975495),(305,34156250072199343877750792),(307,8892366518175704457257),(308,123159664394264),(310,1085494518219399334),(311,4612172460519162552345),(312,238713322856415241),(313,131956697989216),(314,563003285439995957),(315,309517049934503451815351492633),(316,1806001728584532012),(317,2535563671553217339956758638018564),(318,68723033874473),(319,68727664771117),(320,125351036878872),(321,12483674284),(322,4612190474917672091701),(323,6308741158),(324,5111761500860245616539508394074137),(325,126999431987225),(326,12819202207),(328,139103053717710),(329,4888602996598463137472946333950088),(331,1135024212408041496),(333,1139543209493651601),(334,32040334685963855008800793),(335,1035945019129495576),(336,1040453574142902404),(337,1085493419445690420),(338,626464157218722868461999202452),(339,1139544862318362798),(340,1139543211171373213),(341,309517049491786097645614063637),(342,1040453574142976132),(343,116008745582729),(345,549702807839382181699443204238),(346,8389484636),(347,309517048311104395588531273732),(348,9224385462233682141341),(349,139104327958615),(351,563006584579088469),(352,138549069316183),(353,309517050082104426002456453142),(354,72846562344937014544752692),(355,963887428715642908),(356,1153054011261837488),(357,8052379075887457743594241323638805),(358,15100510315),(359,123709286219860),(360,117656066457686),(361,123705259687960),(362,4888632710482623559220549707538457),(363,131401304367238),(364,123709689479301),(367,8113946876472705786342697473826834),(368,8032136294269481239043923753140290),(369,123153691795543),(370,2150190453584585937945041517617173),(371,123153624596567),(372,139104396042469),(373,9445818459158669271151),(374,67101803230256677629698190),(375,32439150026772),(376,1099010815733571789),(377,116556554829908),(378,72237892991919471850782748),(381,8228216247903004631188),(384,8892366589646644969502),(386,132506252460185),(391,563017030140862524),(397,3468379737510098706453),(399,1085494519158644788),(402,1085494519159070935),(407,2150098843603642681608406432948245),(417,262474118076930293647676858374),(419,29139205824517),(422,12684861492),(423,1099008066954502340),(445,1108009217821393103),(448,117111746961561),(467,13503566162689428013134),(471,1099005318040944749),(474,132506252435609),(493,1026937276964839556),(497,1468229558850871302),(522,15053020595190753755202),(541,16980090932),(554,8389271631),(562,127008023118020),(585,3557023769),(633,127008023158934),(635,14757823148216879308818),(636,563001636575420442),(643,68723033743380),(681,1153045214095073440),(714,1085493419378417797),(740,17614299348536116937945032780293390340),(771,8389255239),(775,309519165997544756919495245870),(790,123709353599109),(803,1080995317578129614),(821,125909182669013),(827,1153060608063275196),(836,13960249479),(883,127000103280702),(890,2550390809),(891,1769950938648330244),(892,1787965337157812228),(893,414377898519330836),(894,1751958533056086060),(895,1823994134176776196),(896,4462635249165255850931743397904516),(897,8389492828),(899,68725987008559),(901,3318031),(902,6308945939),(903,382828510462550021),(910,88521222914078),(913,3318049),(915,3252517),(919,3252519),(920,252559716987521837668862312452),(921,1769972931565568044),(923,1783483730447679532),(925,1819512527466643500),(933,139104395829405),(937,55529364168745),(938,3252551),(942,14610298737421724516418),(944,14647120165776485146642),(949,68726255427661),(950,15436906537),(951,3252585),(957,80273342496875),(962,4612100384231212302364),(982,1085494518890045575),(988,68725584339012),(1005,139100904914972),(1023,53332153065504),(1024,125359358738473),(1038,454892702778236933),(1047,132506252443807),(1051,454892702778163205),(1053,47833453633555),(1055,9445818463007295275182),(1060,127008022667411),(1071,68725315878991),(1095,1139531666433941652),(1098,138554573095036),(1100,131956697890900),(1106,1112510068535476429),(1124,131956831617048),(1132,37480611392548597035008028),(1134,563017030140936269),(1137,8389378079),(1141,46733271146521),(1142,382835107532316694),(1143,8389402655),(1146,51682885394454),(1148,4161183766),(1153,423386198426509337),(1154,5839167519),(1161,1134995625105686558),(1168,123160269267102),(1169,127008023134358),(1170,8389509214),(1171,68725785616399),(1179,88520953937948),(1181,10200981545),(1183,3557064724),(1185,1040455223410417811),(1190,47830433693704),(1195,1139527817807241364),(1196,13758939272),(1198,1108003719927292039),(1199,131956697399320),(1207,6510305342),(1209,76171329727819428086292676),(1210,436900846203306001),(1219,563017030140600349),(1222,8389361724),(1229,74357203016031898994720918),(1233,76171329727819428086251716),(1235,4026966052),(1237,1139531116677685405),(1238,68723033743385),(1240,4161183782),(1242,436895898602479645),(1252,562979093835259945),(1253,436871705521209361),(1258,46732801245209),(1259,563009333223923732),(1265,56627600547865),(1266,436895898602283028),(1267,53332153114694),(1271,22542136057863),(1274,3557081110),(1279,66498779238544706425299091),(1292,563017031214342189),(1293,113260906021007),(1297,563017029335293981),(1305,1040455223410835663),(1310,8389320735),(1311,1153045213960839328),(1316,68727060865084),(1323,1013430876330262687),(1329,127008761372838),(1330,127008962699430),(1331,16107995177),(1341,33854018585804027250196524),(1346,68725315715103),(1348,1787965337627713540),(1357,279250666902462485),(1362,68725181423645),(1365,53332421550112),(1371,7382769695),(1374,127008492937429),(1375,1139543212379906212),(1378,122060220391559),(1380,16912310332),(1382,14647097636781151133702),(1387,50583239565331),(1395,876638),(1397,130857387704535),(1399,67076719501344),(1400,16040018014),(1406,67076719501374),(1411,127008023117960),(1412,1153054009650970799),(1415,14942340134597927993410),(1416,14610298741271156064322),(1431,9445818463007295537358),(1433,9076879075184429613254),(1439,1153045213557817503),(1441,15301697639),(1448,68725986730013),(1449,7895909108658213396501),(1454,62128715882575),(1456,5838782483),(1459,8389509182),(1460,1153054010859307168),(1461,52232909922324),(1462,563017029335531597),(1466,981897982155882520),(1468,4026966036),(1475,436878302859436054),(1479,127008694296791),(1483,712735),(1484,53331682918431),(1485,73752924623179625616556165),(1486,120960574529669),(1490,130857387729111),(1491,7896165820435117408342),(1492,47834259144711),(1493,1139543212245614780),(1497,8187830325),(1499,125908511531156),(1514,139102651064525),(1517,3763559177233161723908),(1518,6509813785),(1522,563012082741289047),(1524,68726859505751),(1525,7382482966),(1526,8302034749398522790045),(1528,1139543212245655728),(1529,262472003526792244406432153644),(1530,53332488675408),(1533,262463237744553761983627837444),(1534,138553901154345),(1539,6912647215),(1544,309517049787042102961597030453),(1548,47832916992025),(1549,47834258989081),(1552,7181320242),(1553,3763527633344072458260),(1557,16912310364),(1558,56629010014249),(1559,382835107062530056),(1560,14610321264214611951655),(1570,3136252770842604445716),(1572,770107),(1574,563003285440143392),(1579,132506654990502),(1583,88517128732696),(1588,1153054009718079599),(1589,47834259169287),(1606,3910993503941543952412),(1607,67103463518288104782012558),(1611,15089819494548301324294),(1627,126454038077464),(1633,19948751938817560292696068),(1635,132506520756388),(1641,2535563671855448907461402672087084),(1649,138553902006396),(1651,37480611392548597034950684),(1670,126459139260440),(1680,86871619854359),(1682,139102516387987),(1689,67103020796430335752716433),(1698,125354929692702),(1705,6107619350),(1706,51682885386247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693661 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x60c69282070021 0x1722103c9ab17aa 0x24fc1a3825f0496 0x3b40f3803705de) (w 0x29940d1403785fe 0x48c24989f5048e 0x17c42798abd17aa 0x92e2f880368347)) (q (w 0x95c23c857b05d9 0x2e9432381f5046a 0x1fbc12fc5ab14ca 0x124c048880b1132) (w 0x68c12585f10c9a 0x2af445441a3800a 0x2e9432384750122 0x19342f881a3112a))) (q (q (w 0xa4444741a3800a 0x31412380df04da 0xbfc47c89f5071a 0x92e2798123170e) (w 0x1a400a82370435 0xd1c0b28131044a 0x79c1778b87127e 0xb24008416581da)) (q (w 0x8dc375874b1356 0x33210dc80b0fde 0x204426486eb0a16 0x5b408e802b0fea) (w 0x23ac4ea80ff0262 0x124c0b2821b01ea 0xd412582e905fe 0x15e400c80108497)))) (q (q (q (w 0x2bc200ccabd0af6 0x13245d286690b12 0xac1a388cd098e 0x3fc098816d023a) (w 0x59407a88eb13aa 0x124c40d80191152 0x68c01a824b05fe 0x67c46c41658226)) (q (w 0x12a40c981f709de 0x131c26481230cd2 0x5ec015834701a2 0x69c17980f511d6) (w 0xfac34f82ff0926 0xb520bdc0050be2 0x4c400a419f8026 0xbd4177819302be))) (q (q (w 0x142c08f867715d6 0x16e426384c90cd2 0x27541aa819f023a 0x69c17980f511d6) (w 0x5ec01a86eb0926 0x12a407b8c2e82f7 0xefc58384c700d2 0xbcc06980d501ea)) (q (w 0x5ec4618145171e 0x34e089816507d6 0x27d406881eb1985 0x45c09188ed185e) (w 0x2af425488a309de 0xfac2aa88bd1842 0x2b9c166869f05fe 0x34c30085ff119e))))) (q (q (q (q (w 0x1a0412e40d3800a 0x135410982a50022 0x37c2a381f5034a 0x269c18c87f106aa) (w 0xd411a8225006e 0x16ac100803f079e 0x22c400285af0062 0x203417f8695115e)) (q (w 0xac400a403797ba 0x20741488131054e 0x2d4c16482ef170e 0x1bac15482370fe2) (w 0xdc45685f1006a 0x22c417f8bdd101a 0xd201bc695115e 0x4744568091014a))) (q (q (w 0x275407f813102da 0xdc44d8055004a 0x22bc458800505fe 0x34c16880d3116e) (w 0x18b40b480d4806f 0x1554163805717da 0xb0406f80ed1226 0x308c09a8b97032a)) (q (w 0x73402c82e7011e 0xdc0c8803f89b2 0x24fc14a8b78806f 0x228402087f680ab) (w 0x15406f80f501da 0x255c3f0404191aa 0xaca02bc4b70032 0x2ccc12b847908ea)))) (q (q (q (w 0x1a7c2d58a65174a 0xa340fa889907d6 0x15c059821b1016 0x37c07a80ed0926) (w 0xdc020828f00aa 0x124c00c881a80af 0x15c02a80f51152 0x42020c0370082)) (q (w 0x8140e386450402 0x95c041801d0042 0x69401d89ff0456 0x7d4154837d054a) (w 0x151c1478493101a 0x37c07a8b531136 0x734003803700aa 0xfc45b40378082))) (q (q (w 0x34ca01bc041006e 0x15ec0eb403b8af6 0xfe5d281c308f2 0x253201bc93b006d) (w 0x10609a89f504e2 0x4c4093834717f5 0x2e1c0f382ef00aa 0x204202bc00501da)) (q (w 0x15c2f387f50552 0x2d0c17f849304a2 0xdc2f580350062 0x20fc30f828c814b) (w 0x20440fa82150756 0x1bac11b837d0256 0x23ac1aa812a81a7 0x26c207bc7ef0fea)))))) (q (q (q (q (q (w 0x31606280bd0b9e 0x15c2f380d301ed 0xbfc12884930b96 0xdc05285eb006a) (w 0xd540958b4280af 0xd402b88a311d6 0x17bc05280370bd6 0x31c4584057806e)) (q (w 0x172c0a28210814b 0xac6228346818f 0x1cdc39385e70462 0x275447580f505de) (w 0x1bdc08e88b881a7 0x1bac02187750452 0xd408c8b6b0ada 0x18cc31c833b1892))) (q (q (w 0x2f46738131024e 0xd5411280d301fe 0x23ac4ea805504a2 0x3d426c82ff0926) (w 0x22f2021c0c705e6 0xb3a021c043059a 0x73c168805d005e 0x31c0028042818f)) (q (w 0x84444e40438bde 0xdc02b8042818f 0x172c01880c08087 0x22a401b85cb19c6) (w 0x1fc00e40578086 0x15412880c480ff 0x9407a82ff11d6 0x225c46d8057006e)))) (q (q (q (w 0x28fc00b40c18086 0x94406940178472 0x236c07a82ff00aa 0x5443198034818b) (w 0x154128881b017a 0x236c17f88eb0926 0x314260808f01ea 0x30402b85ef1186)) (q (w 0x1fa01bc043006e 0x10e0ff82f903b6 0x1563fb80190fe1 0x15e46780191161) (w 0x2d4544804913e9 0x2de40de815d002a 0x15e02b881480ff 0x204c144803b0f6d))) (q (q (w 0x26c432684f3070e 0x7ac09185f7174e 0x34441b834303b2 0x1fc3b78001068e) (w 0x1435a8057037a 0x2de417f811b02ba 0x89401b86a5023e 0x9bc451403b927e)) (q (w 0xfc40540bd8bf6 0xe1c44c88a10072 0x17dc4d8864d0122 0x20dc1a1812303b2) (w 0x1dbc00080d1068e 0xec05e81bd00fe 0x1ad417f8b79023e 0x46c0ae80050d4a))))) (q (q (q (q (w 0x29240b8403b806e 0x193437883ab06aa 0x1f82048c5870d6a 0xbec0a3405580aa) (w 0x1ec411980908183 0x7640258387043a 0x4c44fa804902c6 0x2edc0608d44818b)) (q (w 0x74a062c64d018a 0x1840ba814d0af2 0x298c0c187b70112 0x21c14980608113) (w 0x2032030c0890f62 0x1694030881314c6 0x31401a82df0ce2 0x1240b181d900aa))) (q (q (w 0x1e441c389f5048e 0x1140258131043a 0x5439982790e6e 0xbfc071807900ae) (w 0x1a9408f802903fa 0xec06f80f501e2 0xb7c3384055806e 0x17840b180910b4a)) (q (w 0x1ebc12380490466 0x8743c8838713ea 0xfac0fa804b0262 0x1ccc13c87370d3e) (w 0x2284405889b002a 0x47c02a80bd0166 0x1a9417f81fd0052 0x38c07880f5006e)))) (q (q (q (w 0x1ffa01dc4930076 0x1562ad86070636 0x8201dc0590075 0x2a240af40218106) (w 0x10a02bc005068e 0x20443fa80438946 0x28a006c00d0f6a 0x8dc04381db0946)) (q (w 0x34018880b0f5e 0x7ac01a81cb0bce 0x15c2f5822503b2 0x1e41728737127e) (w 0x94447780050b96 0x16601481fd05fe 0x2e744ff8ac50ef5 0x7d428583550aaa))) (q (q (w 0x2b9c40a87f9017a 0x16445882b51592 0xec03c86b511de 0x237414e4059806e) (w 0x161c35282e30ab6 0x1e647a80d080c3 0xdc01d806100b1 0x16608f807e8077)) (q (w 0xab203fc11b0d4a 0xd1c02c408785b2 0xdc002811b0d4a 0x27c131870280b3) (w 0x13dc20884f5124a 0x19c40f789b10ec2 0x1c2c391872f04aa 0x40118027042e))))))) (q (q (q (q (q (q (w 0x1cec39b82790006 0x47c03f8837032e 0x46c35282ff127e 0xfc3fa408982ba) (w 0xfe3fb87f10fc2 0x75c0ba8a1b0041 0x70c406402183a6 0xfc01088131022)) (q (w 0x1554058838705b6 0x2d740f789b10caa 0x53c35d845108aa 0x1c8c39782550246) (w 0x34426484c71822 0x89439d87370002 0x1fc0158089106e 0xbfc5bc893f023e))) (q (q (w 0x57408d86a5000a 0xdc4d6864d03b2 0x22ba000c0590076 0x2fc455402b8602) (w 0x2dc2308926807f 0xb7c0868c1108aa 0x1cfc33881ef05ba 0x9c3cb82170e46)) (q (w 0x1bf413c80030046 0x20dc0cb873b0e6e 0x2de449f811f00fe 0x46c352800505fe) (w 0x16400089ad02ba 0x51a000c03b006e 0x204c45788a10aea 0x250c0df40038fee)))) (q (q (q (w 0x9e0a8880a8047 0x203c45580191139 0x21c40540599176 0x5145c783eb0252) (w 0xf4121801080ff 0x14ec02d8a570416 0x1fc444d880d041a 0x193402c800300fe)) (q (w 0xac03f80588007 0xec0018035007e 0x406f80f501da 0x2a24034801a8003) (w 0x8dc45c8837016a 0x57439b82ff035a 0x9a001c93f044a 0x944001401b828a))) (q (q (w 0x1408d801b05fe 0x27d404180ea8007 0x8dc0108123029a 0xeaa010c80f0fe6) (w 0x2c401082370dde 0x7640f783870aaa 0x1c8c02b813b124a 0x144c29084510c72)) (q (w 0x1cec39b822506aa 0x24fc475810d19a6 0x57408d82ff04a2 0xfc00285070006) (w 0x2001c5eb006a 0x6c06340218bd6 0x3d40108035007e 0xdc00085cb0006))))) (q (q (q (q (w 0x142c10940018076 0x11430782730e06 0x2f6c6a980150ace 0x306409a811f0712) (w 0x22ec441889d0fe6 0x308c07680f101ea 0xe3528a190c9a 0x82c3fa82b91021)) (q (w 0x76428580510b36 0x17c40b184a90e06 0x159c0248ba90c1e 0x354c4fa80150aaa) (w 0x47c1c4803917b6 0xbfc0028c19026a 0x1a9450c84d90d6a 0x3c407a80df0006))) (q (q (w 0xec0008c2301da 0x50c0d24003806e 0x315c45c80110c22 0x22ec40787f3035a) (w 0x58c0ec80c90856 0xd0c5f982470092 0xe3401c8bdb13ea 0x306409a81fd0712)) (q (w 0x37c26c86b5000a 0x308c07680f101ea 0xec01b8003006a 0x34404940038002) (w 0x58460381fd0712 0xbfc0028c19026a 0xdc00080030d4a 0x2e3c2f588ce8003)))) (q (q (q (w 0x3d44eb850b04b2 0x5140a888a3006a 0xe10185fb1162 0x155402885f1118d) (w 0xad457380350a16 0x17445180170dde 0x22f440a82030006 0x124c01d80370002)) (q (w 0x136c09983e28003 0x10442b184b11aa6 0x22b40188198802b 0x6e00081450be6) (w 0x226c405815102a9 0x9e16581bc8043 0xae05a826501dd 0x275401580031029))) (q (q (w 0x1408d8077023e 0x6c352802101ea 0xe24980370002 0x1dc033802b13a9) (w 0x1d4a00dc0f50236 0xbfc08582c30476 0x9dc01480268043 0x8400688b900e6)) (q (w 0x19c4d686a51766 0x17cc463400d83fa 0x24fa006c031001a 0x19c3528bb30056) (w 0x8617f810b03fa 0x2002006c00d02a9 0x124c00640278062 0x22f400d889c801b)))))) (q (q (q (q (q (w 0xb2c010401b800a 0x6c01480bd0e6e 0x34002806703fa 0xe01b80030002) (w 0x221c01885f51125 0xe24197400d8be6 0x3064020806703fa 0x144533401b801a)) (q (w 0x80c2858555105e 0x6c40a82b515ce 0xf842fa83a68037 0x65c30386ff0f2e) (w 0x2b9c48189c90e76 0x23d4259838b0722 0x306c542856900f2 0x1a94006801b025e))) (q (q (w 0x136402e8100801b 0xc0008037001a 0x2304013889c801b 0x1d5400a401b81ea) (w 0x15446e82e10442 0x1c1c5f4855b00c2 0xb8c020801b0d4a 0xc00682090bea)) (q (w 0x1efa000c001006e 0xe3e786a51446 0x4001400d828a 0x8342a982488007) (w 0x127c0a280030dde 0x3432001c0010fba 0x1f3c00ac0310032 0x400a401b861e)))) (q (q (q (w 0x4352801a802b 0x400187d30fba 0x1f0447787d28037 0x6c00180218002) (w 0x400a87d08037 0x6c2010c021002b 0x249427c81ed0902 0x14587858f0b1a)) (q (w 0x9e37e871f0e76 0x299450d8c8f0021 0x13c2ec4029815a 0xa43eb824f04a6) (w 0x7b42aa86df0162 0x313446e87d50cda 0x9c215876b16da 0xe1c38f871902de))) (q (q (w 0x2413d86fd04f2 0x43407e80e9023e 0x1f6400287c103ea 0x1efc1ac835f0d4a) (w 0x1ad40f987cf06c2 0x1f4c3ee801b0042 0x5f400087d10006 0xc3e980210f9e)) (q (w 0x1f743e887d9000a 0x416940038002 0x2cc28c81668037 0x1efc00a80218f9e) (w 0xc3ee801b0fa6 0x187c03240278002 0x441d582c9051a 0x1d2c1be89ab03ea))))) (q (q (q (q (w 0x1bac11b87d1004e 0x43ee80030fbe 0xb241488140804f 0x343425b869509e6) (w 0x7743e780310053 0xae00085610f7e 0x4141538b090021 0x1d2c37586950a8e)) (q (w 0x2b341168c30806f 0x2de44d380af156e 0xdc3e782870096 0xac1be812b0faa) (w 0x9c3e08561071e 0x1f6400282370dd6 0xc00d87d30fbe 0x9e00087d10fba))) (q (q (w 0x1204242804d1369 0x543e785190b26 0x6dc14d879f014e 0x6c3e987d9000a) (w 0x1efc1aa87dd06ba 0x400187df004e 0x77401487ce802b 0x4ac00a87c10ac2)) (q (w 0x1f7c3df82370dd6 0x1f74001801b0fa6 0x9c1aa80010fa2 0x142c1c38008802b) (w 0x1bac0fa80cd0756 0x6dc0138355046e 0x1f7c00a82070f9e 0x43e887dd0006)))) (q (q (q (w 0xaf42f387308053 0x23e408e8ab7026e 0x1f3c1c782870096 0x8dc09580370faa) (w 0x5401487c10ac2 0x6c3e9802706aa 0x143ee80030fbe 0x8c4af40038002)) (q (w 0x400ac64d1192 0x401087be8037 0x6600c88c88043 0xc32680010fa2) (w 0x1f4c00c80208047 0xc32687d10036 0x17c404e40198002 0x27942648669005a))) (q (q (w 0x1f3c05985190df6 0xd8416987d30046 0x1efc00187d90032 0x343e840198002) (w 0x3600082d30002 0x1f543eb85ab02d5 0xc32685f10bd6 0x15840ee87cf096e)) (q (w 0x643e0800d0fa6 0x3600087d10f7e 0x43e880150005 0x30c4528010802b) (w 0x3642bd857912ba 0x6625b80c1028e 0x1c64587816f09f1 0x9e4306873b0c1e)))))))) (q (q (q (q (q (q (q (w 0x1c0c08f821915ae 0x1a9428b827503fa 0x6e00087d9000a 0x6c3ef825f12bd) (w 0x1f4c32680190f9e 0x340c581b7002a 0x232400087d10006 0x3600080030c9a)) (q (w 0x12fc51981c312bd 0x2e3c06a8b070106 0x43e880030c9a 0x4001864d1192) (w 0x2e943188ab6802b 0x1f4c001864d12be 0x1f4400687c1002a 0xc32688c90002))) (q (q (w 0x317c06440038002 0x28400381b7001b 0x43e9800309b2 0x5451e87c0802b) (w 0x400180070fbe 0x34840fa89fe802b 0x1f3c0e4850b06aa 0x7c4f38bf5003a)) (q (w 0x29ec37f860708aa 0x6546aa8c490302 0x81417f870d03fa 0x1c1c5f486e50c62) (w 0x542ad89870f7e 0x19343ec80050d4a 0xc00387df0b96 0x55c05040078002)))) (q (q (q (w 0xc00084d90fa6 0x5600080070fae 0x1f3a00cc2bf01f1 0x1f5c2ad801902ae) (w 0xc00a8001000e 0x1a241098172800f 0x1a644d180d50a6e 0xbc2d583cf0cd6)) (q (w 0x400184d90142 0x2324000800712be 0x5600080070fa6 0x1efc109807d00a5) (w 0x25cc304844903a2 0xf3c34c85bf1346 0x1ad400a80070b56 0x4003895f0002))) (q (q (w 0x89c0be801a8033 0x1f6400280190f9e 0x5400080070fba 0x2f943eb40198006) (w 0x1c3ee80150032 0x63a003c0010006 0xc003801581f2 0x12fc1bd40018002)) (q (w 0xe34f81c3037e 0x1d4000c93b0001 0x6615e8220800f 0x6e0a480850489) (w 0x8604088490039 0x8e010806f0339 0x11d402f8ba507b5 0x374150899b1242))))) (q (q (q (q (w 0xfac34f800b0296 0xe3c13388a08017 0x40ac8813053e 0x17d401a85ef0be6) (w 0x78c5cc4027800e 0xf4c3da88b91022 0x25c203847d0946 0xfac005801d0042)) (q (w 0x17cc00080271092 0x8600385f5006a 0x2cbc011c7ad0045 0x1bbc24f8573047e) (w 0xd4010820f060a 0x8600380010bea 0x43c00880db02d1 0x6a2013c38103c2))) (q (q (w 0x740bf81d30736 0x19fc2bc8b9b158a 0x3ec00d80110ce6 0x2140fd8149000e) (w 0xd43b680010042 0x2562014c0070bea 0xfac491801b055e 0x524014869f1092)) (q (w 0x572010c0010042 0xa600081590196 0x1fc2015c07b1021 0xeac1aa837d01ae) (w 0x3c0e68c2d070e 0x40fd86eb019e 0x226c0478121000e 0x84168400f8042)))) (q (q (q (w 0x40c1758924805b 0xed41828b3f0aaa 0xde37780210002 0x84000807b03bd) (w 0x22b201dc0070be6 0x17cc010800100f6 0x1ec000403d800e 0x29ec2288026807f)) (q (w 0x2e5c01481230056 0x17bc2fa819504fa 0x2fa42ad876d0982 0xf45a887f50e0e) (w 0x40ac803b052e 0x9e00385f3007e 0xfc5338a3d0019 0x1c2f9803b052e))) (q (q (w 0x9c088803d02b2 0x902006c0010042 0x7144d888f9051e 0x1dc1c780af07a6) (w 0x226c007821f157e 0x2942fa8005116a 0x3404785ef039a 0x2362007c0070042)) (q (w 0x71409c8189051e 0x31240ca80f307a6 0x4fc10f8abf0e1a 0x3c15d855b0dce) (w 0x2942fa800500ce 0x23c00385ef039a 0x3e17f8021001a 0x165455f818517e1)))))) (q (q (q (q (q (w 0x3c088802d0576 0x84000808f039a 0x3400385ef0bea 0x1c1c09f827a801f) (w 0x75417f81fd00ee 0x17bc45088af119e 0x8400680070d6a 0xb5c2368660804f)) (q (w 0x75c05882db0022 0x15540f6826b03e2 0x23746268123008e 0xadc02287210856) (w 0xaac189860903ca 0x2b5c13d8733070e 0x2034004810d0e06 0x7f403387f1126e))) (q (q (w 0x5f428b82750d4a 0x226c552828500ee 0x56400288b1116a 0x1c2f985f50002) (w 0x262004c021001a 0x5e400886190932 0x202c3f7850b035e 0x37c56683550e06)) (q (w 0x1cdc09c81e508a2 0x65446e8a7b02a6 0xd449b870d1892 0x156c5f482ff027e) (w 0x28f40fe806716a2 0x400282e30d4a 0x161c2f785f30bea 0x24013800d000e)))) (q (q (q (w 0xdc4054009801e 0xd402e8a3d041e 0x3c004811100d6 0x1c2fa80210002) (w 0x145c13d4009801a 0x7f463581110e0e 0x12ac02e8077011e 0x227c46381df115a)) (q (w 0x1c2f980010012 0x39c000c021001a 0x6e2004c283000f 0x4031400d8002) (w 0x1404580a8801f 0x7e41264021826a 0x1be42598b611076 0x9e09a80050eaa))) (q (q (w 0xd2014c4310445 0xae00785f50062 0xb62c382e30041 0x8f400d800b0039) (w 0x16ac34f82f11092 0x1b2005c00102b6 0x1904004401b8002 0x2b45d282f116ea)) (q (w 0x40ad85ab0d3e 0x182408481a1196e 0x7cc187870306aa 0x4f4352801b0f9e) (w 0x40dd80010056 0x1b43e8401d801a 0x17d400640318002 0xc400e801b0fba))))) (q (q (q (q (w 0xa8c34680aa803b 0xefc1d740318002 0x17bc26187030fae 0x145c255815b001a) (w 0x401587cf002a 0x4200ec01d0036 0x2e9417886410012 0x7c01887008013)) (q (w 0x272c0398a8901be 0xac66380430f5e 0x7e00081f5069a 0x6d404d82f10335) (w 0x6840e0807301be 0x1d74021801f0f5e 0x3c451815b15de 0x7a40fa834d0d4a))) (q (q (w 0xac5ee880b1136 0x10c3d7401f8002 0x143c0f4801f03d6 0x202c45481770a36) (w 0x142c015889b17ba 0x10ec5d5401f8002 0x7e000850b003e 0x163c2c985590051)) (q (w 0x7a4021402995de 0x7ac0f387af0fde 0x263438182990052 0x202c32685af0d4a) (w 0xc6000802b17ba 0xde000802b0355 0xe4010801f0061 0xac45180371152)))) (q (q (q (w 0x2c444ba401f8c9a 0x272c0398a8901c2 0x10c3de402193de 0x143438780210063) (w 0x2f7440d88db0a2a 0x10c01940218a2e 0x206c0f480210067 0xac0ac8177011e)) (q (w 0x86000851717ba 0x146401087db1755 0x74002801f0a16 0xc2010c001001e) (w 0x2ec64b8415090a 0x163c2c989ef0abe 0x206c0f480331556 0x5642c3825b011e))) (q (q (w 0x8400f8c2b17ba 0x1400e802b001e 0x19bc54d40318002 0x88c21a8b6d0992) (w 0x3234014896f15fa 0x1a94187827f0e06 0x16bc61580250062 0x74002801f0c9a)) (q (w 0x40dd80010042 0x1f3a00ec00f02aa 0x7e000802b00da 0x632010c00102b5) (w 0x40d940258002 0xc600082c48053 0xc7a019c0010f09 0x41a640378002))))))) (q (q (q (q (q (w 0xee00081068073 0x45201ec0010501 0x17bc00640018002 0x23040058268801b) (w 0x3400e88bb0fa6 0xc432082828017 0xc943e84031806e 0x7c00d87d700ba)) (q (w 0x22d201fc00b001a 0xfc469805d0006 0xe00f800d0016 0x42005c5ef001d) (w 0x1ac400386d50886 0x1a7c1a78031004a 0x230c4558617015a 0x7444e802101f2))) (q (q (w 0x22003c5ab0056 0x2b401b85ab0042 0x230400588bb0d3e 0x9840134009803a) (w 0xbf4038803b0002 0x1d7400780390a16 0x1c741c6803301ca 0x2546a987f3101e)) (q (w 0x12ac482885f0516 0x244558135024a 0x2c45d80070d4a 0xc00280210b5e) (w 0x230445e802b113a 0x17f409d4001803a 0x6437a400596ce 0x1b945b3800508be)))) (q (q (q (w 0x278c40d40058d4a 0xc94009815111aa 0x8342aa8b68800f 0x1bbc05c87f711c6) (w 0x17bc4508301025a 0x7400383250056 0x1e001800f0002 0xac009818700d5)) (q (w 0xd40018001000e 0xf2000c00f0bea 0x401480038be6 0x40078801001e) (w 0x6540178bfc800f 0x6c00a855b026a 0x3a004c007001e 0xe01680010006))) (q (q (w 0x23a004c009000e 0x6c00a84d9011a 0x3a004c009000e 0xc004400b8be6) (w 0xe00785f5000e 0x4001800b1171 0x446680130007 0x1f542f78074800f)) (q (w 0x8c46240098002 0x232c00187d50012 0xa004c001115a 0x31a45f5400d828a) (w 0x17bc096838f046e 0x127c37781511022 0x2400188ad1196 0xe3c00240138002))))) (q (q (w 0xefc408842b0f72 0x119411781510022 0x221c2c3849f171e 0x4c462800d113e) (w 0x22b400480070006 0x5a002c0011196 0x227c5cb88110406 0xc377800500ba)) (w 0x600580011196 0x85f5001d 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h60 h63 h64 h92 h96 h100 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2693661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3962,(R u1 Z3 1),(R u1 Z3 1)⟩,Z812,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u100 Z182 100),Z4084,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1064 85),Z2020,(R u121 Z2937 121)⟩,⟨Z484,(R u57 Z1242 57),(R u101 Z2313 101),Z3327⟩,⟨Z660,Z1544,(R Z2432 u127 127),Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),Z2795⟩,⟨⟨Z331,Z4117,Z331,Z331⟩,(R u85 Z1106 85),(R u100 Z2055 100),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨Z509,Z1331,Z2346,Z3470⟩,⟨Z704,(R u96 (R u92 Z1644 92) 96),(R Z2486 u108 108),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u101 Z1935 101),Z2839⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,(R u21 Z1144 21),Z2117,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z534,(R u21 Z1456 21),Z2371,Z3546⟩,⟨Z743,Z1729,(R Z2589 u116 116),Z3919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u91 91),(R u37 Z1973 37),(R Z2908 u116 116)⟩,⟨Z460,Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1519,(R u63 Z2392 63),Z3668⟩,⟨Z784,Z1785,(R Z2644 u116 116),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z817 96),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2753⟩,⟨⟨(R u100 Z187 100),Z4088,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1069 85),(R Z2034 u36 36),(R u121 Z2941 121)⟩,⟨Z492,(R u121 Z1268 121),Z2325,Z3375⟩,⟨(R Z670 u69 69),(R u63 (R u27 Z1566 27) 63),Z2439,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z343,Z4122,Z343,Z343⟩,(R u85 Z1110 85),Z2064,(R u57 Z3112 57)⟩,⟨Z516,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2354,Z3495⟩,⟨Z716,(R u96 (R u92 Z1651 92) 96),Z2511,Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z941 27),(R u101 Z1939 101),(R Z2856 u127 127)⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,(R u85 Z1158 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3199⟩,⟨Z545,(R u85 Z1478 85),Z2375,Z3603⟩,⟨Z763,(R u100 Z1749 100),(R Z2593 u116 116),Z3923⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z995,(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨Z469,Z1218,(R Z2219 u108 108),Z3304⟩,⟨(R u92 Z603 92),(R u96 Z1527 96),(R u63 Z2401 63),Z3697⟩,⟨Z792,(R u100 Z1798 100),(R u52 Z2651 52),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z823 96),(R u37 Z1879 37),Z2770⟩,⟨⟨Z287,Z4093,Z287,Z287⟩,(R u21 Z1078 21),Z2045,(R u121 Z2945 121)⟩,⟨Z500,Z1288,Z2333,Z3424⟩,⟨Z684,(R u63 Z1573 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,(R u37 Z1908 37),Z2806⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,Z1129,(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨(R u27 Z520 27),(R u96 (R u92 Z1431 92) 96),Z2361,Z3505⟩,⟨Z721,(R u37 (R u1 Z1672 1) 37),Z2547,Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4021,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z954 27),Z1958,Z2862⟩,⟨⟨(R Z429 u137 137),Z4149,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1168 85),(R Z2166 u108 108),Z3207⟩,⟨(R Z559 u91 91),(R u85 Z1493 85),Z2380,Z3639⟩,⟨Z772,(R u100 Z1753 100),(R u52 Z2604 52),Z3930⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,(R u92 Z1029 92),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z473,(R u96 Z1223 96),Z2276,(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z640 u5 5),Z1536,Z2412,Z3742⟩,⟨Z804,Z1808,(R u60 (R u52 Z2658 52) 60),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2791⟩,⟨⟨Z293,Z4100,Z293,Z293⟩,(R u21 Z1085 21),(R u100 Z2049 100),(R u121 Z2980 121)⟩,⟨Z504,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2342,Z3446⟩,⟨Z698,(R u96 (R u92 Z1637 92) 96),(R Z2482 u108 108),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,Z925,(R u37 Z1915 37),(R u63 Z2823 63)⟩,⟨⟨(R Z377 u136 136),Z4133,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1140 21),(R u121 Z2096 121),Z3168⟩,⟨(R u27 Z528 27),(R (R u92 (R Z1444 u91 91) 92) u124 124),Z2367,Z3522⟩,⟨Z727,(R u101 (R u65 Z1698 65) 101),(R u52 Z2557 52),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u37 Z1969 37),Z2889⟩,⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,Z2170,(R u63 Z3225 63)⟩,⟨Z565,Z1507,(R u63 Z2385 63),Z3661⟩,⟨Z777,Z1758,(R (R Z2620 u59 59) u179 179),Z3934⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4048,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u121 Z2933 121)⟩,⟨Z477,(R u96 Z1228 96),(R Z2299 u173 173),Z3321⟩,⟨Z648,(R u96 Z1540 96),Z2421,Z3755⟩,⟨Z808,Z1817,Z2700,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z813 96),(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u100 Z183 100),Z4085,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1065 85),Z2025,(R u121 Z2938 121)⟩,⟨Z486,(R u57 Z1245 57),(R u101 Z2317 101),Z3328⟩,⟨(R Z665 u69 69),Z1545,(R Z2433 u127 127),Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),Z2796⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,(R u85 Z1107 85),(R u100 Z2056 100),Z3105⟩,⟨Z512,Z1339,Z2348,Z3473⟩,⟨Z705,(R u96 (R u92 Z1645 92) 96),(R Z2487 u108 108),Z3897⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,Z933,(R u101 Z1936 101),Z2842⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨Z539,(R u21 Z1461 21),Z2372,Z3598⟩,⟨(R Z747 u143 143),Z1730,(R Z2590 u116 116),Z3920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R u37 Z1974 37),Z2909⟩,⟨Z462,Z1215,(R (R Z2196 u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1520,(R u63 Z2394 63),Z3670⟩,⟨Z786,(R Z1788 u36 36),(R Z2645 u116 116),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,Z818,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2764⟩,⟨⟨Z188,Z4089,Z188,Z188⟩,(R u85 Z1073 85),(R u100 Z2042 100),(R u121 Z2942 121)⟩,⟨Z495,(R u121 Z1271 121),Z2329,Z3388⟩,⟨Z671,(R u63 Z1569 63),Z2450,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,Z898,Z1905,Z2802⟩,⟨⟨Z344,Z4124,Z344,Z344⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z517,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2356,Z3498⟩,⟨Z718,(R u96 Z1656 96),(R u121 Z2516 121),Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z944 27),(R u101 Z1940 101),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),Z2161,Z3204⟩,⟨Z547,(R u85 Z1481 85),Z2376,Z3613⟩,⟨Z765,(R u100 Z1750 100),Z2594,Z3926⟩⟩,⟨⟨⟨Z146,Z4040,Z146,Z146⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨Z470,(R u96 Z1219 96),(R Z2220 u108 108),(R u96 Z3305 96)⟩,⟨(R Z613 u108 108),(R u96 Z1529 96),(R u63 Z2402 63),Z3701⟩,⟨Z795,(R u100 Z1799 100),(R u60 (R u52 Z2652 52) 60),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z830,(R u37 Z1885 37),Z2771⟩,⟨⟨Z288,Z4095,Z288,Z288⟩,(R u21 Z1080 21),Z2046,(R u121 Z2977 121)⟩,⟨Z501,Z1305,Z2335,Z3427⟩,⟨Z687,(R u96 Z1582 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,(R u37 Z1910 37),(R u63 Z2811 63)⟩,⟨⟨Z366,Z4128,Z366,Z366⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨Z521,(R u96 (R u92 Z1432 92) 96),Z2362,Z3517⟩,⟨Z722,(R u37 (R u1 Z1677 1) 37),Z2548,Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4023,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z956 27),(R u37 Z1959 37),Z2863⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R Z2167 u108 108),Z3208⟩,⟨(R Z561 u91 91),Z1496,Z2381,Z3644⟩,⟨Z773,(R u100 Z1754 100),Z2607,Z3931⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,(R u92 Z1032 92),(R u101 Z1997 101),(R u121 Z2930 121)⟩,⟨Z474,(R u96 Z1225 96),(R u37 Z2278 37),Z3317⟩,⟨(R Z642 u5 5),(R u96 Z1537 96),Z2413,Z3746⟩,⟨Z805,Z1809,(R u60 (R u52 Z2662 52) 60),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2792⟩,⟨⟨(R Z296 u69 69),Z4114,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),Z2051,(R u121 Z2981 121)⟩,⟨Z505,(R (R Z1313 u58 58) u154 154),Z2343,Z3447⟩,⟨Z700,(R u96 (R u92 Z1639 92) 96),(R Z2483 u108 108),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨Z383,Z4134,Z383,Z383⟩,(R u21 Z1141 21),(R u121 Z2100 121),Z3178⟩,⟨(R u27 Z529 27),Z1447,Z2368,Z3524⟩,⟨Z731,(R u101 (R u65 Z1703 65) 101),Z2560,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,Z972,(R u37 Z1970 37),Z2901⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z3226 63)⟩,⟨Z566,Z1510,(R u63 Z2388 63),Z3663⟩,⟨Z778,Z1763,(R Z2641 u116 116),Z3935⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4081,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1060 85),Z2009,(R u121 Z2934 121)⟩,⟨Z478,Z1231,(R u101 Z2304 101),Z3322⟩,⟨Z651,(R u96 Z1541 96),Z2426,Z3756⟩,⟨(R u96 Z809 96),(R u100 Z1845 100),(R u37 (R u21 Z2710 21) 37),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3964,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z815 96),(R (R u100 Z1867 100) u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z185 100),Z4086,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1066 85),Z2026,(R u121 Z2939 121)⟩,⟨Z489,(R u57 (R u27 Z1248 27) 57),(R u101 Z2320 101),Z3351⟩,⟨(R Z666 u69 69),Z1546,(R Z2434 u127 127),Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,(R u101 Z1898 101),Z2797⟩,⟨⟨Z335,Z4119,Z335,Z335⟩,(R u85 Z1108 85),Z2057,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z513,(R u27 Z1352 27),Z2349,Z3488⟩,⟨Z714,(R u96 Z1646 96),Z2488,Z3899⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,Z934,(R u101 Z1937 101),Z2851⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z542,(R Z1470 u157 157),Z2373,Z3601⟩,⟨Z751,Z1732,(R Z2591 u116 116),Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,Z992,(R Z1983 u167 167),(R Z2910 u116 116)⟩,⟨Z463,(R u96 Z1216 96),(R Z2217 u108 108),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1521 u32 32),(R u63 Z2398 63),Z3689⟩,⟨Z788,(R u100 Z1796 100),Z2646,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z819 96),(R u37 Z1874 37),Z2767⟩,⟨⟨(R Z270 u5 5),Z4090,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2043 100),(R u121 Z2943 121)⟩,⟨Z496,(R u121 Z1280 121),Z2330,Z3412⟩,⟨Z674,(R u63 (R u27 Z1571 27) 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3996,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,(R u37 Z1906 37),Z2803⟩,⟨⟨Z346,Z4125,Z346,Z346⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u27 Z518 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2358,Z3500⟩,⟨Z719,Z1659,Z2537,Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u27 Z945 27),(R u101 Z1941 101),Z2859⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1166 85),(R Z2164 u108 108),Z3205⟩,⟨Z551,(R u85 Z1482 85),Z2378,Z3632⟩,⟨Z768,(R u100 Z1751 100),(R u52 Z2600 52),Z3927⟩⟩,⟨⟨⟨Z149,Z4041,Z149,Z149⟩,(R u92 Z1026 92),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨Z471,Z1221,(R Z2221 u108 108),(R u96 Z3306 96)⟩,⟨Z618,(R u96 Z1530 96),Z2404,Z3703⟩,⟨(R Z798 u32 32),(R u100 Z1800 100),(R u52 Z2654 52),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2776⟩,⟨⟨Z290,Z4096,Z290,Z290⟩,(R u21 Z1081 21),Z2047,(R u121 Z2978 121)⟩,⟨Z502,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,Z3430⟩,⟨(R Z692 u142 142),(R u96 Z1587 96),Z2463,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u37 Z1911 37),(R u63 Z2814 63)⟩,⟨⟨(R Z375 u136 136),Z4129,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1131 21),Z2086,Z3158⟩,⟨(R u27 Z522 27),(R u92 Z1434 92),Z2365,Z3519⟩,⟨Z723,(R u37 (R u1 Z1678 1) 37),(R u52 Z2553 52),Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,Z959,(R u37 Z1960 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),Z2168,Z3209⟩,⟨(R Z562 u91 91),Z1500,Z2382,Z3645⟩,⟨Z774,Z1755,Z2610,Z3932⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4045,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1038 u116 116),(R u101 Z1998 101),(R u121 Z2931 121)⟩,⟨Z475,(R u96 Z1226 96),(R u37 Z2281 37),Z3318⟩,⟨Z645,(R u96 Z1538 96),Z2415,Z3752⟩,⟨(R u96 Z806 96),Z1810,(R u60 (R u52 Z2665 52) 60),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3981,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),Z2793⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),Z2053,(R u121 Z2982 121)⟩,⟨Z506,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2344,Z3449⟩,⟨Z702,(R u96 Z1641 96),(R Z2484 u108 108),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,Z929,(R u101 Z1933 101),Z2829⟩,⟨⟨Z386,Z4135,Z386,Z386⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z531 27),(R u21 Z1449 21),Z2369,Z3525⟩,⟨Z734,(R u101 (R u65 Z1704 65) 101),(R (R Z2566 u58 58) u178 178),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,Z981,(R u37 Z1971 37),(R Z2906 u116 116)⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R Z1204 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 Z3227 63)⟩,⟨(R (R Z586 u28 28) u140 140),Z1517,Z2389,Z3665⟩,⟨Z781,Z1765,(R Z2642 u116 116),Z3936⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4082,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1061 85),Z2011,(R u121 Z2935 121)⟩,⟨Z479,Z1235,(R u101 Z2307 101),Z3323⟩,⟨Z656,(R u96 Z1542 96),(R Z2429 u127 127),Z3765⟩,⟨Z810,(R u100 Z1851 100),(R u37 (R u21 Z2716 21) 37),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3967,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u100 Z186 100),Z4087,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1068 85),Z2031,(R u121 Z2940 121)⟩,⟨Z491,(R u57 (R u27 Z1251 27) 57),(R u101 Z2322 101),Z3359⟩,⟨(R Z669 u69 69),Z1553,Z2435,Z3795⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3991,(R u1 Z41 1),(R u1 Z41 1)⟩,Z894,(R u101 Z1901 101),Z2798⟩,⟨⟨Z336,Z4120,Z336,Z336⟩,(R u85 Z1109 85),Z2061,(R u57 Z3111 57)⟩,⟨(R u27 Z515 27),(R u27 Z1353 27),Z2351,Z3491⟩,⟨Z715,(R u96 (R u92 Z1650 92) 96),(R u57 Z2490 57),Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4010,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R u101 Z1938 101),(R Z2853 u127 127)⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3198⟩,⟨Z543,(R u85 Z1475 85),Z2374,Z3602⟩,⟨Z754,(R Z1735 u36 36),Z2592,Z3922⟩⟩,⟨⟨⟨Z139,Z4037,Z139,Z139⟩,(R u52 Z993 52),(R u101 Z1985 101),(R Z2911 u116 116)⟩,⟨Z465,(R u96 Z1217 96),(R Z2218 u108 108),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z602,(R Z1524 u32 32),(R u63 Z2399 63),Z3690⟩,⟨Z790,(R u100 Z1797 100),(R u60 (R u52 Z2649 52) 60),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3972,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z822 96),(R u37 Z1875 37),Z2768⟩,⟨⟨Z284,Z4092,Z284,Z284⟩,Z1076,(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨Z498,(R Z1282 u91 91),Z2332,Z3417⟩,⟨Z683,(R u63 (R u27 Z1572 27) 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,Z903,(R u37 Z1907 37),Z2804⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨Z519,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2359,Z3501⟩,⟨Z720,(R u37 (R u1 Z1666 1) 37),Z2541,Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4020,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z953 27),Z1957,(R u52 Z2860 52)⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1167 85),(R Z2165 u108 108),Z3206⟩,⟨Z556,(R u85 Z1487 85),Z2379,Z3635⟩,⟨Z771,(R u100 Z1752 100),(R u52 Z2601 52),Z3929⟩⟩,⟨⟨⟨Z152,Z4042,Z152,Z152⟩,Z1027,(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨Z472,(R u96 Z1222 96),Z2222,(R u96 Z3310 96)⟩,⟨(R Z639 u5 5),Z1533,Z2409,Z3704⟩,⟨(R Z801 u32 32),(R u100 Z1801 100),(R u60 (R u52 Z2656 52) 60),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2790⟩,⟨⟨Z291,Z4099,Z291,Z291⟩,(R u21 Z1083 21),(R u100 Z2048 100),(R u121 Z2979 121)⟩,⟨Z503,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2341,Z3445⟩,⟨(R Z693 u142 142),(R (R Z1605 u91 91) u127 127),Z2465,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u37 Z1913 37),(R u63 Z2815 63)⟩,⟨⟨(R Z376 u136 136),Z4131,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1133 21),(R u121 Z2093 121),Z3166⟩,⟨(R u27 Z524 27),(R u96 (R u92 Z1437 92) 96),Z2366,Z3521⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),(R u52 Z2554 52),Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,(R u37 Z1961 37),Z2887⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R Z2169 u108 108),Z3210⟩,⟨(R Z563 u91 91),Z1506,Z2383,Z3651⟩,⟨Z775,Z1756,Z2613,Z3933⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,(R u21 Z1050 21),(R u101 Z1999 101),(R u121 Z2932 121)⟩,⟨Z476,Z1227,(R u37 Z2287 37),Z3319⟩,⟨Z647,(R u96 Z1539 96),Z2417,Z3753⟩,⟨Z807,Z1811,(R u52 (R Z2670 u36 36) 52),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z3982,Z35,Z35⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z2794⟩,⟨⟨(R Z326 u5 5),Z4116,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1105 85),(R u100 Z2054 100),(R u121 Z3039 121)⟩,⟨Z507,(R u92 Z1328 92),Z2345,Z3469⟩,⟨Z703,(R u96 (R u92 Z1643 92) 96),Z2485,Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,Z930,(R u101 Z1934 101),Z2838⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,(R u21 Z1143 21),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),(R u21 Z1452 21),Z2370,Z3545⟩,⟨Z742,Z1712,(R Z2588 u116 116),Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u91 91),(R u37 Z1972 37),(R Z2907 u116 116)⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,(R u96 Z1213 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 Z3231 63)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,(R u63 Z2390 63),Z3666⟩,⟨Z782,Z1782,(R Z2643 u116 116),Z3938⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4083,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1062 85),Z2019,(R u121 Z2936 121)⟩,⟨Z481,(R u57 (R u27 Z1239 27) 57),(R u101 Z2311 101),Z3325⟩,⟨Z657,Z1543,(R Z2431 u127 127),Z3767⟩,⟨(R u96 Z811 96),(R u100 Z1857 100),(R u37 (R u21 Z2719 21) 37),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
