import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2725234 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 16040730831) (lf 811091)) (node (lf 112709673787525) (lf 3959873587) (lf 122609976533143) (lf 141304359002337)) (node (lf 47832446984199) (lf 106115557138605) (lf 69825364418639) (lf 3293535)) (node (lf 55528894308389) (lf 125907840311429) (lf 843817) (lf 125356405981236))) (node (node (lf 11074084997) (lf 4228243495) (lf 14027448465) (lf 17114783959)) (node (lf 1543675923) (lf 103915996881045) (lf 14564368537) (lf 3252619)) (node (lf 13745439023113) (lf 69823216672815) (lf 1843297) (lf 98965710602256)) (node (lf 1026919682631049348) (lf 1035945575865442438) (lf 139104396091565) (lf 123158187999296))) (node (node (lf 11208302727) (lf 1450033) (lf 5704933395) (lf 16846119099)) (node (lf 3556941843) (lf 1107989974220161174) (lf 53332555817045) (lf 3211559)) (node (lf 12483518610) (lf 35738221944865) (lf 9445746397715736690848) (lf 126454038577176)) (node (lf 819750800968704134) (lf 181425459019852) (lf 132507192058063) (lf 131955757547606))) (node (node (lf 84122371432583) (lf 132503030849681) (lf 119311307530389) (lf 1153060608667254972)) (node (lf 99516071190661) (lf 4094124085) (lf 139103322218715) (lf 3178821)) (node (lf 6510092321) (lf 9445602264933595480224) (lf 129757741613220) (lf 98967321215016)) (node (lf 792726454291169416) (lf 15906480325) (lf 132507192107217) (lf 139654083887216)))) (node (node (node (lf 1204357) (lf 11879686309) (lf 16040845519) (lf 2056439)) (node (lf 95667176464518) (lf 12148170899) (lf 9076798002144061571222) (lf 141304358772929)) (node (lf 100615582834835) (lf 864795044787683500) (lf 123710025195735) (lf 3309933)) (node (lf 10773348927599370608644) (lf 56630687948871) (lf 1621357445350457384) (lf 139650057355316))) (node (node (lf 11074183301) (lf 7449600047) (lf 15101206733) (lf 16577650871)) (node (lf 10134659219) (lf 846776247694688404) (lf 6376104027) (lf 3350935)) (node (lf 17593863946248) (lf 106115691405495) (lf 53332622835744) (lf 126453501706256)) (node (lf 56628540203047) (lf 14027382921) (lf 139104127393965) (lf 138551351017536))) (node (node (lf 13355835527) (lf 35737416605737) (lf 14698586323) (lf 68727664771132)) (node (lf 3556974613) (lf 4228358203) (lf 8389369947) (lf 3244331)) (node (lf 6241624091) (lf 35738154827808) (lf 15436906723) (lf 1376296)) (node (lf 1035927981531652230) (lf 14631420108) (lf 132507191861423) (lf 126458870415456))) (node (node (lf 11342520455) (lf 132504104607917) (lf 121510330671253) (lf 69827176546366)) (node (lf 810731505810817156) (lf 4362575925) (lf 139103322218701) (lf 3211591)) (node (lf 53330676293649) (lf 55531042086981) (lf 56631493189671) (lf 117659019165736)) (node (lf 96768366002312) (lf 1695823) (lf 141303419347121) (lf 96768366002312)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 1712209) (lf 2056419)) (node (lf 97317584773257) (lf 1482805) (lf 123709622509781) (lf 141303419248833)) (node (lf 118209782161559) (lf 1135012671898681516) (lf 140202833862863) (lf 3285391)) (node (lf 99517145063557) (lf 15503843527) (lf 68727060930605) (lf 123157516910646))) (node (node (lf 1543577607) (lf 11879702671) (lf 16175079633) (lf 8389615675)) (node (lf 10403111059) (lf 34088551858198) (lf 14967087323) (lf 3211543)) (node (lf 119307817394327) (lf 140200686117039) (lf 141302345490593) (lf 92369177608216)) (node (lf 96218610196615) (lf 118761216065732) (lf 1957999) (lf 125358553464916))) (node (node (lf 7305658333200028598407) (lf 62126769446953) (lf 14698569875) (lf 141304224653533)) (node (lf 46732801155093) (lf 16845873339) (lf 68725987057741) (lf 3178801)) (node (lf 4093812749) (lf 141300197744817) (lf 6778560549) (lf 1736788)) (node (lf 3288670247) (lf 7315529805) (lf 1080995317645164718) (lf 126459138850916))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 990909030104334484) (lf 140203773386943)) (node (lf 954862087250813060) (lf 8389140541) (lf 1135028616763703500) (lf 3342663)) (node (lf 123708011454609) (lf 14295867589) (lf 1108016365720846502) (lf 131952670539816)) (node (lf 163831125229612) (lf 6375989319) (lf 1153054011731837104) (lf 163831125229612)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 62128917192721) (lf 1859763)) (node (lf 7674638256168252850316) (lf 29140413874196) (lf 123709622509721) (lf 3162371)) (node (lf 963853893275631750) (lf 35738356211759) (lf 1144037465621479638) (lf 3187075)) (node (lf 125906229502117) (lf 15503777927) (lf 139104396091621) (lf 138550679928886))) (node (node (lf 4764917767) (lf 16040452263) (lf 8855446076609906966672) (lf 16980599003)) (node (lf 1220629) (lf 100617327796375) (lf 16846151899) (lf 3227941)) (node (lf 972865490711134356) (lf 1144019871287689390) (lf 9445746397716005191888) (lf 116558433779736)) (node (lf 127004935774343) (lf 118761216065672) (lf 69826438291535) (lf 139652204838996))) (node (node (lf 13745036271621) (lf 97318524493969) (lf 50583239802900) (lf 1153060609606910172)) (node (lf 46732801122309) (lf 1548349) (lf 6241820749) (lf 3277119)) (node (lf 4362346521) (lf 141300197728417) (lf 129757741859012) (lf 1884262)) (node (lf 216195324652584968) (lf 14027432133) (lf 7584211053) (lf 131956831289446))) (node (node (lf 10268844169) (lf 1466419) (lf 51682885648454) (lf 9445881521099197104318)) (node (lf 30238247673863) (lf 8389107757) (lf 53332690001999) (lf 3342667)) (node (lf 123158188531856) (lf 14295801989) (lf 9076870067985174806694) (lf 105565196386356)) (node (lf 12483674284) (lf 7449731087) (lf 1153054011597390000) (lf 12483674284))))) (node (node (node (node (lf 155653) (lf 4094009381) (lf 14966972615) (lf 811059)) (node (lf 112161729937549) (lf 3691405331) (lf 135804653068439) (lf 141304359002305)) (node (lf 10256632912558071889926) (lf 139101174472885) (lf 12913153249393756520526) (lf 3318163)) (node (lf 55528894341157) (lf 125908377182341) (lf 925797) (lf 126455917625396))) (node (node (lf 13221568645) (lf 3154436111) (lf 132506252353743) (lf 17114783927)) (node (lf 5570207763) (lf 103366241173668) (lf 15101272217) (lf 3260675)) (node (lf 144128933447761928) (lf 11732417495893935570990) (lf 53332690051105) (lf 117657408552976)) (node (lf 1368103) (lf 14027382981) (lf 132507057627309) (lf 125357211287616))) (node (node (lf 13355786375) (lf 35737416622121) (lf 6107619411) (lf 2072701)) (node (lf 5704425491) (lf 1107986125593821334) (lf 68725987057755) (lf 3309863)) (node (lf 14631002258) (lf 35738289143856) (lf 9445746396616225063072) (lf 131951596797976)) (node (lf 1035927981531660455) (lf 1695949) (lf 132507192058031) (lf 138552827412566))) (node (node (lf 9731907719) (lf 106114751766697) (lf 121510330785989) (lf 2089087)) (node (lf 117108257235077) (lf 68723570860085) (lf 139103053766869) (lf 3195205)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 1892455) (lf 100066832859176)) (node (lf 96768366002340) (lf 13758931085) (lf 132507192107185) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 14966972559) (lf 2023651)) (node (lf 113259362508934) (lf 12550856883) (lf 9076770979996205891734) (lf 141304224686305)) (node (lf 118207768879251) (lf 1135012671898730676) (lf 140202833862875) (lf 3342701)) (node (lf 99517413531813) (lf 56630687883271) (lf 1941613) (lf 105565330604086))) (node (node (lf 13221666949) (lf 4058562945784431820814) (lf 16174948557) (lf 2056315)) (node (lf 10403094675) (lf 103366241058964) (lf 6241869907) (lf 3211529)) (node (lf 17593863929864) (lf 140200686117051) (lf 53332488618016) (lf 138548129792016)) (node (lf 56628540137479) (lf 14564253833) (lf 1080994217999302828) (lf 139650862661696))) (node (node (lf 11208417415) (lf 35737416605713) (lf 14295916691) (lf 68726725247036)) (node (lf 5704458261) (lf 12819341499) (lf 53332555767885) (lf 3260715)) (node (lf 4093911061) (lf 106115691421873) (lf 1876069) (lf 1474612)) (node (lf 1384489) (lf 1679437) (lf 140203773452495) (lf 131956428636256))) (node (node (lf 84122371432581) (lf 132503030833297) (lf 990910679573217476) (lf 69827176415294)) (node (lf 954846693886673028) (lf 68723839311925) (lf 139103053717709) (lf 3227975)) (node (lf 106113677861009) (lf 46734412128261) (lf 61029808136231) (lf 123156577386536)) (node (lf 96768365985928) (lf 5436465223) (lf 132507057660081) (lf 96768365985928)))) (node (node (node (lf 2483101701) (lf 15906349229) (lf 62128917192783) (lf 2056403)) (node (lf 114910844690577) (lf 33538661720085) (lf 14564384981) (lf 1157564759124213952)) (node (lf 118209782145171) (lf 1564735) (lf 140202699612375) (lf 3309935)) (node (lf 125906229469349) (lf 13893165191) (lf 68726792429645) (lf 125356540198966))) (node (node (lf 2617319431) (lf 16040468655) (lf 15101206673) (lf 8523833435)) (node (lf 12013723795) (lf 30239925518358) (lf 16846135515) (lf 3277079)) (node (lf 88520954912905) (lf 140200551866551) (lf 123709890961569) (lf 98966247473176)) (node (lf 127005338443943) (lf 972891882010476680) (lf 69826572574823) (lf 126458065109076))) (node (node (lf 1122313) (lf 62126769446929) (lf 1744981) (lf 141304224653501)) (node (lf 3556941829) (lf 12819325083) (lf 6510321741) (lf 3162431)) (node (lf 6241624085) (lf 141300197744801) (lf 59930162274341) (lf 1753174)) (node (lf 26940786647049) (lf 6241755205) (lf 1144046262788145326) (lf 131956697071716))) (node (node (lf 10268778629) (lf 132504104607889) (lf 990910679573102740) (lf 9445881521099734106334)) (node (lf 1237015) (lf 4094074925) (lf 1826911) (lf 3195211)) (node (lf 105563922038928) (lf 15369609413) (lf 1071983720075411622) (lf 138549740404776)) (node (lf 1433773) (lf 7449731143) (lf 1085498367919390896) (lf 1433773)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 12396716465226540220432) (lf 1728691)) (node (lf 7674638256168252850312) (lf 270245118056103956) (lf 14564384921) (lf 3187075)) (node (lf 963870385950048390) (lf 69823350956087) (lf 1144037465621479630) (lf 3219847)) (node (lf 125906229436549) (lf 127008023109831) (lf 132507057823949) (lf 139650191573046))) (node (node (lf 4765048839) (lf 12819226767) (lf 1728595) (lf 16980598971)) (node (lf 1677893651) (lf 105015642742935) (lf 14967070875) (lf 3309861)) (node (lf 972861642219094152) (lf 1144019321196298414) (lf 8302034753247350751392) (lf 117657945423896)) (node (lf 100617059360903) (lf 118761216049288) (lf 69826438291503) (lf 123159664394326))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 46734747664404) (lf 1153060609606910140)) (node (lf 99516071190675) (lf 35738222026805) (lf 8389369941) (lf 3309887)) (node (lf 6509830169) (lf 869299194305052832) (lf 129757741858980) (lf 1966192)) (node (lf 97318121824421) (lf 14832771277) (lf 62129856946257) (lf 138553901154406))) (node (node (lf 11342585993) (lf 3691421747) (lf 51682885648406) (lf 9445881518900173848766)) (node (lf 47830433718279) (lf 106115557187765) (lf 69825498701911) (lf 3211601)) (node (lf 1351717) (lf 15369543813) (lf 843877) (lf 116560312827956)) (node (lf 1417261) (lf 4058707078566841466894) (lf 1007715) (lf 1417261))))) (node (node (node (node (lf 141838207991812) (lf 7315234853) (lf 16040714439) (lf 679987)) (node (lf 112161729912964) (lf 12282405043) (lf 9076798002144061571270) (lf 141304358904033)) (node (lf 10256777027746147745798) (lf 139101174472877) (lf 12913288357932669026382) (lf 3342697)) (node (lf 55528894275589) (lf 1026937276964839556) (lf 827433) (lf 131953475846196))) (node (node (lf 10000375941) (lf 7449468967) (lf 123709085573265) (lf 16577781975)) (node (lf 5570224147) (lf 103366241173652) (lf 1008925627905638552) (lf 3293443)) (node (lf 17593863946260) (lf 11732696719620923932718) (lf 53332622934096) (lf 123154966773776)) (node (lf 30239724216359) (lf 14564253893) (lf 139104127590605) (lf 126456722931776))) (node (node (lf 10134610055) (lf 35737416622097) (lf 5839151123) (lf 68727664902236)) (node (lf 46732801122323) (lf 1107989974220062870) (lf 6510321755) (lf 3162411)) (node (lf 14631256219) (lf 35738289143840) (lf 1859683) (lf 138548666662936)) (node (lf 1035923583082487942) (lf 1794253) (lf 140203907735759) (lf 139652339056726))) (node (node (lf 92919001325703) (lf 132503030833321) (lf 121510330785941) (lf 69826438225983)) (node (lf 117110136316053) (lf 8389107771) (lf 123709890928845) (lf 3227973)) (node (lf 53328528744465) (lf 1153027620096835744) (lf 7449927751) (lf 105564391079976)) (node (lf 792726454291169416) (lf 15906611405) (lf 141303419363505) (lf 792726454291169416)))) (node (node (node (lf 9798992004) (lf 15906250925) (lf 16040714383) (lf 2023635)) (node (lf 113261375774854) (lf 12282388627) (lf 9076798002144061472918) (lf 141304224686273)) (node (lf 100615582834823) (lf 1135012671898730668) (lf 123710025162959) (lf 3211631)) (node (lf 95119098552453) (lf 1468229558850871302) (lf 68727060930661) (lf 116560447045686))) (node (node (lf 13221798021) (lf 11879702695) (lf 14027432081) (lf 8523849851)) (node (lf 12013707411) (lf 1499191) (lf 6376087635) (lf 3326217)) (node (lf 88520954929301) (lf 106115691372719) (lf 123710025212065) (lf 139647641436176)) (node (lf 10847144907794660253702) (lf 14564335813) (lf 1135039063399170220) (lf 117661971955796))) (node (node (lf 13355901063) (lf 62126769446957) (lf 14698602707) (lf 139105067180253)) (node (lf 29138736029701) (lf 12685107379) (lf 68725987057749) (lf 3309867)) (node (lf 6241394709) (lf 106115691421857) (lf 55531981545509) (lf 1490998)) (node (lf 26940786663461) (lf 5436448837) (lf 140203773452463) (lf 138553498501216))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 990910679573217428) (lf 69826371108926)) (node (lf 954862087250813074) (lf 4362575917) (lf 1008927827197329612) (lf 3260743)) (node (lf 123705863905425) (lf 55531042021381) (lf 131407143526599) (lf 125355600674856)) (node (lf 385069) (lf 6376005711) (lf 141303419117745) (lf 385069)))) (node (node (node (lf 4630585349) (lf 15906218125) (lf 62128917192781) (lf 2056371)) (node (lf 7674566190327676371080) (lf 32988906012708) (lf 119311441764505) (lf 1157564758318907584)) (node (lf 118209782145159) (lf 35738356244535) (lf 140202699579599) (lf 3342703)) (node (lf 125905424130181) (lf 15503909063) (lf 68726792429613) (lf 126456051843126))) (node (node (lf 4764803079) (lf 12819226791) (lf 16174948497) (lf 8523833403)) (node (lf 14161207443) (lf 34088551759894) (lf 14832853147) (lf 3326231)) (node (lf 119307817394325) (lf 140200551833775) (lf 123709890896033) (lf 100065759117336)) (node (lf 100616656707719) (lf 114362498449544) (lf 69826572574799) (lf 131955623329876))) (node (node (lf 13745036271623) (lf 91882494582086001678942224) (lf 51132995510293) (lf 141304224522429)) (node (lf 5704425477) (lf 16845889723) (lf 8389402717) (lf 3211583)) (node (lf 1318945) (lf 106115557105825) (lf 486444291670442020) (lf 1835104)) (node (lf 2751766537) (lf 7315497029) (lf 1144045712428351662) (lf 138553766936676))) (node (node (lf 11342520453) (lf 8855234388183685070992) (lf 1761367) (lf 9445881521099734106302)) (node (lf 30238247673875) (lf 68723570810925) (lf 53332690034775) (lf 3244363)) (node (lf 123156108083344) (lf 13758931077) (lf 1108012517094375590) (lf 139649252048936)) (node (lf 1532077) (lf 5302181903) (lf 9445818464107209818288) (lf 1532077)))) (node (node (node (lf 9463472261) (lf 4228259887) (lf 15101206735) (lf 1126035161941164210)) (node (lf 7674638256168252833928) (lf 32988905898004) (lf 15101272277) (lf 3195139)) (node (lf 1253401) (lf 69823350956079) (lf 1144037465621446862) (lf 83572547584016)) (node (lf 810742502202318980) (lf 118211393151111) (lf 132507057823917) (lf 116561118134336))) (node (node (lf 9597689991) (lf 16040583343) (lf 5839167571) (lf 17114816731)) (node (lf 29138736029715) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3326245)) (node (lf 972865490711134344) (lf 1581121) (lf 9445746397716005191840) (lf 123155503644696)) (node (lf 127005875364007) (lf 647245) (lf 13503521126143398363182) (lf 125358687682646))) (node (node (lf 22541666230281) (lf 106114751783057) (lf 50583239688212) (lf 1153060609606779068)) (node (lf 117108257235091) (lf 4362575931) (lf 8389369933) (lf 3326271)) (node (lf 4362346513) (lf 1153027620231151792) (lf 125909249589412) (lf 2064508)) (node (lf 92919941079177) (lf 15906513101) (lf 62129856946225) (lf 139653412798566))) (node (node (lf 11342651529) (lf 3959857203) (lf 47834259308566) (lf 9408965512754617893054)) (node (lf 47832447000599) (lf 139101174472891) (lf 69825498701903) (lf 3293521)) (node (lf 29140078370853) (lf 125908377247941) (lf 6913040425) (lf 117659824472116)) (node (lf 3288703013) (lf 14027448519) (lf 1007699) (lf 3288703013))))) (node (node (node (node (lf 1106053) (lf 7315365933) (lf 13893165199) (lf 67076786634802)) (node (lf 113809185431687) (lf 12550840499) (lf 8191327264458147414166) (lf 141304358904001)) (node (lf 10256777044238822162438) (lf 139100905971885) (lf 12913288357382577635406) (lf 3178861)) (node (lf 10773348923201055662084) (lf 1630279) (lf 925737) (lf 138550545711156))) (node (node (lf 11074117765) (lf 4228243471) (lf 132505178595473) (lf 16577781943)) (node (lf 3025491222364862709779) (lf 99517749035156) (lf 1794139) (lf 3326211)) (node (lf 13745371906056) (lf 11732696719070832541742) (lf 53332622934048) (lf 125353990062096)) (node (lf 30239321546759) (lf 13356277897) (lf 139104127590573) (lf 131954281152576))) (node (node (lf 11208351879) (lf 62126769446959) (lf 14430150867) (lf 68727664902204)) (node (lf 1677893637) (lf 9076653868811560468630) (lf 68725718605909) (lf 3195179)) (node (lf 4093911067) (lf 35738289045536) (lf 15504023779) (lf 139648178307096)) (node (lf 1035927981128999046) (lf 1794255) (lf 140203907735727) (lf 125359358771296))) (node (node (lf 10268778631) (lf 106114751766673) (lf 121510599237781) (lf 69827176546398)) (node (lf 117110136283269) (lf 35738221977645) (lf 139103322218709) (lf 3293509)) (node (lf 53330676293657) (lf 1613893) (lf 6912794663) (lf 116559507521576)) (node (lf 92919873962120) (lf 15906480269) (lf 141303419347153) (lf 92919873962120)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 8781650092566125265038) (lf 2023603)) (node (lf 1771031555610981269512) (lf 12550824083) (lf 9076798001593970114710) (lf 141304224555201)) (node (lf 118207768879239) (lf 1135011022429913260) (lf 140202833862871) (lf 3244399)) (node (lf 125905692598437) (lf 14430101703) (lf 68727060930637) (lf 117659958689846))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 132506252353741) (lf 8389615707)) (node (lf 14161191059) (lf 34088551858214) (lf 4501428942933745877018) (lf 3162391)) (node (lf 119307280507029) (lf 140200686117047) (lf 123710025179297) (lf 1245208)) (node (lf 100617059377319) (lf 14564237449) (lf 1135037413527748780) (lf 123159530176596))) (node (node (lf 13356032135) (lf 35737416572945) (lf 14430134419) (lf 139105067180221)) (node (lf 46730922074117) (lf 12685107355) (lf 6510321749) (lf 3326251)) (node (lf 6241624097) (lf 106115691323553) (lf 7315693637) (lf 1572928)) (node (lf 22542605918217) (lf 6241787981) (lf 1144046262788341966) (lf 139653010145376))) (node (node (lf 9731907717) (lf 132504104607913) (lf 972894631594852500) (lf 141304358887615)) (node (lf 954862087049461892) (lf 68723839311917) (lf 1135030266232520908) (lf 3293511)) (node (lf 123708011454617) (lf 1459221259950268420) (lf 1108016365720846534) (lf 126455112319016)) (node (lf 483373) (lf 7449747535) (lf 1153054011731837136) (lf 483373)))) (node (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 53331750395921) (lf 1859795)) (node (lf 7674638247921714299016) (lf 32988906012692) (lf 15101272279) (lf 1157563658807279808)) (node (lf 819738705199775878) (lf 69823350956091) (lf 1008928926708973774) (lf 3252619)) (node (lf 99517413499013) (lf 14430036103) (lf 13429734148748914294828) (lf 131953610063926))) (node (node (lf 2617434119) (lf 11745419407) (lf 132506252353681) (lf 17114833147)) (node (lf 7748434236364146507923) (lf 105015642841239) (lf 14967070931) (lf 3178789)) (node (lf 7969714099905612644488) (lf 864796144299327662) (lf 141302345474209) (lf 105563317338136)) (node (lf 127005875314855) (lf 118760544960648) (lf 69826572574767) (lf 138552693194836))) (node (node (lf 22541666164743) (lf 106114751783081) (lf 50583239802948) (lf 139104127525053)) (node (lf 5704687637) (lf 9224227824150620029082) (lf 68725718556749) (lf 3244351)) (node (lf 2214797329) (lf 141300197728433) (lf 130307497681061) (lf 1867876)) (node (lf 3288670217) (lf 7315628109) (lf 1974385) (lf 139653278580836))) (node (node (lf 92919001391241) (lf 8855301943827497320592) (lf 52232641372183) (lf 9445881521099733975230)) (node (lf 47830433718291) (lf 8389107765) (lf 69825498701915) (lf 3293515)) (node (lf 123158188531864) (lf 15369674949) (lf 1108016365720617126) (lf 100067638165556)) (node (lf 1532079) (lf 7449862223) (lf 1153054011731607728) (lf 1532079)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 16174948559) (lf 17114783975)) (node (lf 1204243) (lf 99517816152213) (lf 123709622493337) (lf 3227907)) (node (lf 18143619768341) (lf 69823216705591) (lf 1144036915530088654) (lf 1179664)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 139104396091597) (lf 117660629778496))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 6107603027) (lf 17114816699)) (node (lf 46730922074131) (lf 1107989974220161190) (lf 1810525) (lf 3162407)) (node (lf 972865490711117960) (lf 35738356260897) (lf 9445746397716005126304) (lf 125354526933016)) (node (lf 127005875298439) (lf 745549) (lf 140203907735783) (lf 126458199326806))) (node (node (lf 9740061023700435124228) (lf 132504104607919) (lf 121510599237843) (lf 1139548160517701820)) (node (lf 117110136283283) (lf 68723839311931) (lf 123709890978005) (lf 3350935)) (node (lf 6509830161) (lf 1153027620231151776) (lf 1062975421309026468) (lf 2080894)) (node (lf 97318121808009) (lf 14832738501) (lf 7583965233) (lf 138554572243056))) (node (node (lf 6198790635083801870468) (lf 3557187603) (lf 51682885550102) (lf 141304359002353)) (node (lf 47832446984211) (lf 139100906021045) (lf 69825364451415) (lf 3211615)) (node (lf 29139809902597) (lf 117111747289221) (lf 925799) (lf 123157382692916)) (node (lf 4094042157) (lf 14966989007) (lf 1007667) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f961c484f908f1 0x1f9e3ca857f0f2d 0xaf615e860f0589 0x492162c5130791) (w 0xa1416047e981a2 0x1fb6316866a8fd7 0x115a3f7c43d08f5 0x7e23f8c6450bfa)) (q (w 0x19aa195c32b0662 0x1a242a147f38bfa 0x1fde06882968feb 0x145424247f984f6) (w 0x69415747fb8c42 0x1b240c381f10642 0x1a7c34d86a10d6e 0x15c23fec0050d32))) (q (q (w 0x200630787ff8c32 0x25a401c0fd0249 0x21e1e48085010e 0x201630686130ce5) (w 0xac2403c0ab0281 0x181423d48098bfe 0x203613d82b09017 0x1162407c6370cb1)) (q (w 0x18842444811887a 0x205631686489027 0x121e243860d0919 0x11ba246c50d071e) (w 0x2066073881786f2 0x1e0240dc0c9052d 0x20763c287870b32 0x1ed43db85990f61)))) (q (q (q (w 0x18dc341865c903f 0x208e072846c9043 0x1dcc3b68599101d 0x1bca412c7710eea) (w 0x5bc3aa48278e36 0x1972415c13d1053 0xc0c410482d8c6e 0x128c24d87ba905f)) (q (w 0x20ae41587a09063 0x4f4415816f0e9d 0x1461cb80509057 0x18dc19785bf0ce9) (w 0x1d743af875b0c4e 0x1562419c74d0eb2 0x12843ce48358b32 0x18940db8574906f))) (q (q (w 0x1d943d2878b072a 0xe542ba48398f3e 0x20f61ca848a9077 0xa6241fc62d0ccd) (w 0x17f4333484184f6 0x14a2422c4791087 0x133c22e484789f6 0x212e1b8846a9093)) (q (w 0x1d52426c4a30f9d 0x18b4334484f8946 0x214e31b865a90a3 0x1e3242ac397090d) (w 0xc6c33548578942 0x216e340882c90b3 0x7e242ec57b0f8d 0x183c152485f8316))))) (q (q (q (q (w 0x218e358810490c3 0xaba432c26303f1 0x11ca111c2270446 0x9bc1b2486786e2) (w 0x21ae218854290d3 0x17fc13e8667064d 0x21b62cc8660864f 0xf0436687030ded)) (q (w 0x171c0fc486f83e2 0x21ce0da82c290e3 0x21d606f82890549 0xfd61fa83f91089) (w 0x321fcc26f06b9 0x171c2f84845872e 0x21e618982c090ef 0x1b3a43dc3030cb9))) (q (q (w 0x11b2367c1f10d52 0x188c160487d888e 0x220602781e690ff 0x116a441c1b50579) (w 0xcac1ae4885887a 0x2226181818b110f 0xee2445c63b03f1 0x1ad2446c3b707b2)) (q (w 0x8240fc46b58d52 0x22462cf8660911f 0x224e3a185830e7d 0x3244ac31b068d) (w 0x6bc15e4897851a 0xcce19981f89133 0x1e7a44dc4cd0e89 0x7aa44ec7bb02de)))) (q (q (q (w 0x14c432e489f84de 0x215628488549143 0x17ba451c6330cd5 0x186c16148a58b32) (w 0x18e425e48a78c1a 0x22ae27485389153 0xb0a456c5990be1 0x181422d48af8c46)) (q (w 0x1b3636681f09163 0x1752459c1b903d1 0x225c16148b5880a 0x22de0db86270732) (w 0x100c25883df0791 0x7aa45cc5410a86 0xd8a45dc2630316 0x9942fc48bd84de))) (q (q (w 0x1fcc23d48bf8b42 0x12c12b81e89183 0x2cc143811b03f2 0x42c00648c39176) (w 0x18a416148c5821e 0x434084800c918f 0x232e13781e89193 0x1922466c8c90f35)) (q (w 0xa72467c4d505ee 0x12cc30e48d18302 0x104402983ba91a7 0x235e03c813c91ab) (w 0x4ea46cc31b055d 0x157246dc0f30172 0x190430e48dd86ee 0x237e30282968c83)))))) (q (q (q (q (q (w 0x1c361e088270e19 0x17fc42c48e18b7a 0x239631b867291c7 0x1b24473c7170d3d) (w 0x8440f548e9800a 0x7e2475c5ad041a 0x1bd2476c2ff060e 0x239e1e0800511ce)) (q (w 0x1bd2477c27b0529 0x13ec23c48f18e2e 0x23d603681ea91e7 0x187247bc5a50ab1) (w 0xaba147c28f0c76 0x1aa435348f984f6 0x1aa6145861c8d4f 0x23ee22b83670ab1))) (q (q (w 0x11e247ec28b03f1 0x18b432248ff887a 0x240e18d88f89203 0x1162482c6390c39) (w 0x1e5a483c4cf01ae 0xf22484c7930b1a 0x17dc2f883fd0b46 0x17dc10685ee9217)) (q (w 0x243e2f785af121b 0x11fa488c63f03f1 0x9041a4491381fa 0x245e208852a922b) (w 0x1248cc5fd08b1 0xd7234fc6a10d3e 0x1162350c235045a 0x16ba48dc2990c0a)))) (q (q (q (w 0x24762f885f707ba 0x1922320c44d0c81 0x3cc092491f85d6 0x248e1ea86449243) (w 0x24960de88fd0581 0xa8a493c0b908b9 0xb5430e4929850a 0x6f40fc89250516)) (q (w 0x24b60d981f89257 0x7c2497c0d11081 0x17fc14b48e991d2 0x247e48f82eb1263) (w 0x1b240f8493381a2 0x11642fe86448d93 0x1bd637a83c0926b 0x192249bc2fb03f1))) (q (q (w 0x24ee22b89398bfa 0xa9249ec0530255 0x34414c493f841e 0x250e2d3855a9283) (w 0x19aa4a2c36708b5 0x1a6400249478bfe 0x133c22c46998d36 0x252626785268d37)) (q (w 0x23fa4a5c15b0a4d 0x3cc23f494d89f6 0x25462798526929f 0x4a24a9c36708ad) (w 0xa2c16b495581f2 0x256605c812492af 0xaca4adc6370ce9 0x1814159495d84f6))))) (q (q (q (q (w 0xe0c2ae495f88fa 0x258e2c6864492c3 0x19224b2c0cd0255 0x25a614b89678bfe) (w 0x1dd24b5c2790581 0x18724b6c76909f6 0x20424b7c44b051a 0x25ce06b8971899e)) (q (w 0x12224bac0b908b1 0xbd43234977888e 0x209c37f49798b22 0x25ee28388278782) (w 0x11e24bec07d027d 0x16343ab497f8bfa 0x24de18089369303 0xc2e18581f50621))) (q (q (w 0xd12188c44708dd 0x136c408498382aa 0x17dc1ee85f0930b 0x262611b808c930f) (w 0xd8c1af825d126d 0x263605480ea9317 0x196c30a82090545 0x136c22c498f841a)) (q (w 0x7cc0fa83389323 0x26562a385749327 0x265e194832d03f1 0x266600480070231) (w 0x12124cdc5cd03f1 0x1424242499d8a1a 0x113c245499f889a 0xaaa4d0c6290226)))) (q (q (q (w 0x19da4d1c3650412 0x2696314832f0a1e 0x1922371c71b0dc5 0xa8a4d3c62d09b6) (w 0x26a60fa8287033e 0x26ae026804f0585 0x21ba4d6c4050ba5 0x14e24d7c5b90b76)) (q (w 0x151c2b849b1897e 0x26d6020813c9367 0x38409f8021054d 0x26e612f8362936f) (w 0x13a44ddc4290a85 0x26fe2c68646937b 0x27062d883870af1 0x7e24e1c0f30585))) (q (q (w 0xd94194832d04d2 0x6f415f49c586be 0x272625f8814938f 0x1a3c32e84e701d5) (w 0x273619481f89397 0x273e311832f057d 0xaaa4e8c5330911 0x26924e9c01f0042)) (q (w 0x1fc1dc49a58d12 0x275e2cc865a93ab 0x15d2447c22f111d 0xa1c44749d98086) (w 0x276e1b282a50556 0xa8a4eec0e508dd 0x186415349df8c32 0x278e22389dc93c3))))))) (q (q (q (q (q (q (w 0x17da4f2c2330ce9 0xf9c04249e78862 0x1a9e353800493d3 0x121a4f5c509090d) (w 0x97c49b49ed8a1e 0x161c2c287d293df 0x27ce0df82c293e3 0xd941b1832d126d)) (q (w 0xce6165833893eb 0xa9a199c3350665 0x8e415f49f78336 0x18dc19a867513f3) (w 0x8d416149fb8c46 0x271a4fec2850fd6 0x189c3f549c78c4e 0x28061c3847893ff))) (q (q (w 0xce63f589fd0671 0xa9a501c3990771 0x143c409493f927e 0x24003811a940b) (w 0x269e17889a6940f 0xa92504c2f11029 0x1faa19cc2850672 0x23b2505c32f0c46)) (q (w 0x19d24fdc28513f6 0xddc0cf4a0d9222 0x2846153846f141f 0x11b2509c4310771) (w 0xdcc2ac4a1589ce 0xbf40fc4a178b36 0x35c4c84a19860a 0x7cc0fb830e9437)))) (q (q (q (w 0x287e30a8674943b 0x11ba510c5470add 0xe645094a238046 0x289e1788798944b) (w 0x19ec33b85c71221 0x28ae17887da9453 0xdbc1e088f10dc9 0x27d44f789c48dcb)) (q (w 0xc04134836491e3 0x1964308855e93df 0xc0c4ed835e93eb 0x19e4304867a93b7) (w 0x19ee4c887de8cf3 0x46e14282890235 0x1232023c0471311 0x12544f1448d892e))) (q (q (w 0x22ce03488b29313 0x24924c7c307131d 0x14041fa49258c4e 0x24ae313892a87eb) (w 0x12193c27b064d 0x1a7400246a58d4a 0x1635180048d3b 0x7c2351c6c503e1)) (q (w 0x1b2c0f846c58d8e 0x1b1e37983c083e3 0xf02365c6f70781 0x1c6436943c18df2) (w 0x1abe38c86ae8da7 0x1a8a35fc7190d7d 0x1c6c34e46a38e32 0x1b1638d86c48d3b))))) (q (q (q (q (w 0x1ae2363c71b0d8d 0x1c5c37546b98e2e 0x1bb638886ec8dd7 0x7c2002c7110009) (w 0x1c0c37341f18e22 0x1bbe38186ee8dcf 0x1c02379c7030df9 0x1c0c35246f78e06)) (q (w 0x1b2e38186ca8d4b 0x1af236ec6df0db9 0x1b7c35646bd8dbe 0x1b7e49282bc8d5b) (w 0x230a043c007010d 0x17141e446f9850a 0x1c0628883c88dfb 0x32381c0671449))) (q (q (w 0x11cc225871186f2 0x23a238bc4e708da 0x5fc38cc27f04fa 0xeea38dc29d052e) (w 0xeea461c43106ee 0xd22492c43106f6 0x189c2ba49e385d2 0xc22517c1b7145b)) (q (w 0x19642fc863b04ca 0xc32518c5990cc2 0xa9c2ad82870b3a 0x28ce0c989e10556) (w 0x1972380c50b0e01 0x28de2d58a358426 0x22cc0f382090341 0xc341524a398372)))) (q (q (q (w 0xc3630a863f127e 0xa9a51dc27b052d 0x21fa51ec1930512 0x38c0064a3f8666) (w 0x16fc2f84a4181ba 0x19dc11e83369487 0x32522c63711ca 0x6441534a47821a)) (q (w 0x1e02525c2851493 0x1f82526c7850b06 0x1e5a527c7d70b06 0x1f7a528c7930b06) (w 0x1ed2529c7d50b06 0x1f6252ac7b10b06 0x3252bc57b0b06 0x196252cc8a7036a))) (q (q (w 0x108c29c4a37946e 0x11ac1f08a3694b7 0x139c407863714bb 0x29860db857094bf) (w 0xd7c12e82671399 0xcb41b1426786ca 0x99c50c825d139b 0x15e42d8866884bb)) (q (w 0xac2133c6110c56 0xb641a44a6384f2 0x299e01482a294cb 0x7e44d4c9a9050e) (w 0xd941af898f045e 0x32c0954a6993b6 0xf9410885aa94d7 0x196c32e82a314db)))))) (q (q (q (q (q (w 0xa5a537c6090c1e 0x8344454a719162 0x19da445c6610cba 0xc0c5344a738c6e) (w 0xa4108819e94d3 0x197430a82a3054a 0x26a41524a758cc2 0x3d434f49a9850e)) (q (w 0x29e6189835a94ef 0xf02451c4f71145 0x12ba53dc413082a 0x1a9c53d44af8c66) (w 0x29fe309848a94fb 0x41a540c0c70255 0x1aca541c0050d66 0xf5422e4a85800a))) (q (q (w 0x2a2614182b0950f 0x5544904a8b81ea 0x2a3e2608456951b 0x1304548c4f70a4d) (w 0x2a56429875e9527 0x1d7a54bc62114e5 0x16aa54cc74d065e 0x18141584a9b87ca)) (q (w 0x2a7e0b3874e953b 0x2a42550c63b0cb9 0xbb41a44a91898a 0x2a96073800c9547) (w 0xf24553c3930765 0x2aae1f2865c9553 0x212a556c38f0ff5 0x2ec3524aaf89d6)))) (q (q (q (w 0x2ace2ff82ae9563 0x29ca55ac1a70565 0x12fc22c4ab78d06 0x29de07c8a769573) (w 0x13342954abb8566 0x26fe31689be957b 0x7c619281f10db1 0x124c2364abf8592)) (q (w 0x2b0e31886489583 0x1a9435d4ac585ca 0x87410f8668958f 0x2b2e346875a9593) (w 0x2b3610e821f0cd9 0x1bea567c68310a5 0x168419546fb8d8e 0x1bee37d841a95a3))) (q (q (w 0x2b22535c05d14d5 0x2ace10e821b1566 0x2b4e31283950909 0xa9256ac38f0791) (w 0x124c2444ad7850a 0x19fc4724ad9888e 0x2b7635386f095b7 0x28a256fc67f152d)) (q (w 0x1a1c197835d0602 0x454089800c95c3 0x87410d82b495c7 0x2b9e0ff864a95cb) (w 0x4aa561c2df1585 0x2b5a574c05b019e 0x16fc2fb4aeb8606 0x2bbe181892895db))))) (q (q (q (q (w 0x1e643c5868d0f2d 0x1bd405d869e95e3 0x2b062238ac095e7 0xc5c57ac6350cd5) (w 0x19fc34187a695ef 0x1eac34687e095f3 0x1a1c3f14afb95f2 0x2bee57d87df0f52)) (q (w 0x15ba57ec5bf0cf1 0x2c062df8aff872a 0x2a02581c2d90689 0xfbc3334a8180b6) (w 0xd12582c4fd0a52 0xb40064b07862e 0x2c2e2d0819e9613 0x2b9a4aac05712a9))) (q (q (w 0x16fc34b4ae78402 0x20f2586c6770cfa 0xaca587c4470926 0x18a43f54b11839e) (w 0x2c5612f81f89627 0x13ba58bc3130cd5 0x239258cc46f07be 0x16844294b1b8b8a)) (q (w 0x9840fc4b1d860e 0x20b633f882c84c3 0x2c7e1e683d10fe1 0x2c8636587090b2d) (w 0x1d5a38ac7150b79 0x13342934b238b0a 0x2c9e3178648964b 0x2c1a594c5bf0ae1)))) (q (q (q (w 0x9243664b0785be 0xc741a34b2b8486 0x170c0de8570965b 0x2cc633f8b1c965f) (w 0xcbc57082691451 0x19f2570c6870c46 0x24fc5084b338c22 0x284640c828901be)) (q (w 0x18a41cb81150915 0x2c741998676966b 0x115a59bc6370cfe 0x238c1584b39887e) (w 0x1a1c1958a2891c7 0x97c1958a0c9677 0x1912506c68704d2 0x16fc4c34b3d8b26))) (q (q (w 0x261e34385bf141a 0x2b4e249844715a5 0xee259fc5e30cb5 0x18ec32d4b41872a) (w 0x2d162e185769687 0x1224242804d022d 0x2d2626a8526968f 0x19b2547c43f151d)) (q (w 0x12fc2934b4b8b62 0x2d3e20b852a969b 0xcaa58ac2691629 0x18541534b1d963a) (w 0x123c30b857496a3 0x2d56266879896a7 0xeea5abc4471031 0x18bc3224b5986ea)))))))) (q (q (q (q (q (q (q (w 0x2d761ca848696b7 0x22345afc385076d 0x2a9606f8aa496c3 0x702471c31b11c5) (w 0x2d8e2ba856f0472 0x2d9603184350771 0x2d9e1dc888d0871 0x2da61dc80230761)) (q (w 0x11ba5b5c3850761 0x299c1524b6d81be 0x2dbe11e85d094cf 0xeca5b8ca9711ca) (w 0x4542434b73807e 0x113c0064b75872e 0x2de62e2890e96ef 0x2dee2cf84eb101d))) (q (q (w 0x196c5338b0b0545 0x174a5bec6090c1e 0x2b941a34b7f8802 0xdbc373870895cb) (w 0x81c00c8b818b2e 0x6a41574b8388b2 0x6ac1594b858632 0x1b243528a77170f)) (q (w 0x92c1a44b898d9a 0x2e360d782be9717 0x2c025c7c5130909 0xbac3234b018c42) (w 0x139426f83c89723 0x1a8c38385969727 0x143598102972b 0x26c00e8084800b)))) (q (q (q (w 0x5844a4409b8132 0x2e5e18d83448d67 0xe825ccc41d0a81 0x281c0774b9b8806) (w 0x2e7e033800c973b 0x2e8603980e1027d 0x1a2419583011345 0x276e34789da9347)) (q (w 0x22825d1c62312b5 0x1a2c32c48a18a5a 0x2e9e2738472974b 0x27325d4c5990cb1) (w 0x271417e8a19162a 0x27ce31389f2938b 0x283630f85bf1419 0x17e24ecc04113b1))) (q (q (w 0x4442444bab8b36 0x1db42c18770975b 0xd742f18ace975f 0x2ec64ad85c71432) (w 0x256a0ddc1bb0579 0x1a344e24bb38d06 0x27bc195835e938b 0x2ede0aa8950976b)) (q (w 0x4fa537cb7d14dd 0x283a5bec139007e 0x1b841b74a0f86f2 0x24fc0cf4bb98d32) (w 0x149a5dec2a71777 0xb6440a4bbf82aa 0x16740cc855a9783 0x2f1626688149787))))) (q (q (q (q (w 0x27e25e3c5470ab5 0x111c24549f9847a 0x283e50784729793 0x273a5d8cb1d1761) (w 0x287e0de85cd143e 0x325e5c04b0389 0xb0415f80a90096 0x2f3e2da8666979b)) (q (w 0x2f4607b80fb0d4d 0x11aa1fac3f507f5 0xddc23543fb888e 0x12745074bd3893a) (w 0x7125eac2a7141f 0x2f6615e8bd7845a 0x17e25edc4e70cc1 0x5c412e4bdd8862))) (q (q (w 0xbbc573834884bb 0x2f86218854097bf 0x12b422c4be3892e 0x3f423e44ad8952) (w 0x2f9e2a3861c97cb 0x2fa6235802b08d9 0xaac15282891611 0x2fb6064812497d7)) (q (w 0x59c0924bef82b6 0x2fce065884897e3 0x19e25fac4fb0d65 0x127c4114bf78b8e) (w 0x10c424b853897f3 0x2ff61c8856e97f7 0x19ca5ffc61f0b96 0x2bfa600c61f0b7e)))) (q (q (q (w 0x144433c4c038c4a 0xa5a603c5c5180b 0x302e06b8c0985d2 0x18942454c0d84f6) (w 0x3046108819c981f 0x20f2609c07d0275 0x64c155483d8c4a 0x305e1bb846e982b)) (q (w 0x167c5b5cb6916d5 0x30665ee8431092e 0x169c31b83050cb5 0x32417b82969837) (w 0x307e2a388dc983b 0x1502610c3770ac1 0x59c2934425884a 0x11b41ef846e9847))) (q (q (w 0x2c6658c846c984b 0x122242cc62d10b1 0x121a613c485009a 0xbac3fc439d873a) (w 0x30ae2cc855a9853 0x19da616c04b0915 0x21625b7c67316de 0x2e414b4c2f89f6)) (q (w 0x30ce13d8c089863 0x30d62238493155d 0x309a61bc399076d 0x14f261cc6090c26) (w 0xd1261dc68f02de 0xeca61ec2f102b2 0x17e261fc42906e6 0x8cc2f74c4184de)))))) (q (q (q (q (q (w 0x311602e812a9887 0x311e072837708e5 0x36c144844f016d 0x21541e44c498216) (w 0x5741a44855891a 0x2d0e2cc8b429897 0xe72626c22f0be9 0x313e286839d821e)) (q (w 0x2152628c0731249 0x19c0878397187e 0x16b610a85ac90ab 0x157261fc44b182d) (w 0x14244544c538a8e 0x315618d83429153 0x315e1ff84010cf1 0x196262ccc270019))) (q (q (w 0xf742358c5b8c26 0x1cc1d94c5d87b2 0x18941ca857698bf 0x9ec18d82b098c3) (w 0x3196175829498c7 0x17da633c44f1079 0x9ec40d4c69883e 0x31ae2a385589037)) (q (w 0x23542954c6d86ee 0xddc1d848d58256 0x1582637c38f083e 0x17242f84c7182f6) (w 0x31d61c883b898e7 0xeca63bc1610689 0x121c0338c7987fe 0x315c2fa4c7b821e)))) (q (q (q (w 0x31fe0dc81e698fb 0x115a623c4a1188d 0x125443e4c81899a 0xddc1fd487d81ca) (w 0x320e226848887f7 0x2692642c6170ab1 0x30442ac4c878c6e 0xeea608c6170aba)) (q (w 0xba41a24c898862 0x32360db81e69917 0x4f2647c0dd187d 0x324e0868c9180ce) (w 0x18dc2cc867f0cb1 0x325e19782bc992b 0x11aa64cc07d0775 0x1a044074c9b89ce))) (q (q (w 0x6dc1614c9d89ce 0x328607282a6993f 0x328e011802b0275 0x146a652c279052d) (w 0x9041a14ca7878a 0x25de31489769953 0x197a655c0e515d5 0xa141534cad897e)) (q (w 0x64c06d82a6995f 0x128c03e813c9963 0x2c6e2888b1a9967 0xd1265ac193195d) (w 0xf841c24cb785d6 0x2de265cc3b116d2 0x2de634283c30846 0x3265dc80b0565))))) (q (q (q (q (w 0x2dda65ec0db01c2 0x18942438489073e 0x32fe11985d296ef 0x33060c982870545) (w 0x7a2432c25710c9 0xafa661c1b304b6 0x10f423e4cc58c4e 0x101402183a0998f)) (q (w 0xe12664c3b10776 0x15ba665c02b08d2 0x12a41e04ccd8c3e 0x18945874ccf87ae) (w 0x1aa631386a8961f 0x334618f832110dd 0x28ba669c02d0339 0x5a438f4cd58a8e))) (q (q (w 0x33660b3872e99af 0x336e06280d90d4d 0x22a266ec4cd1275 0xf22454c4e1089a) (w 0x2e8a66fc41d0852 0x202c1584ba38666 0xb2c0fc4ce181fa 0x338e32e86590426)) (q (w 0x76013801d03c1 0x2e3a013c719052d 0x233a38cc621089a 0xbd432448cf8c5a) (w 0x1f4250813e971f 0x26561ca899499cb 0x339e4f885810fb2 0x33a60888499090d)))) (q (q (q (w 0x61a675c4e51095 0x1a9435c8101156a 0x192a676c6cd0d92 0x33be17a8295040a) (w 0x404159803b08f9 0x33ce1f5838c99e3 0x230618d84fb1181 0x292267ac32d1719)) (q (w 0x4544394a4981ce 0x2d5e2498b5690e7 0x33a267bc1611691 0x3845254cf98a1e) (w 0x33f60ac812499f7 0x261267fc22f03c5 0x2c408c4d018196 0x128440c4d03836a))) (q (q (w 0x26ce0de89b29a0b 0x115a387c6eb0e1d 0x210c23d4cad995a 0x341e2a38b009087) (w 0xa9a684c4e710f9 0x6644a14d0b8c36 0x111c2498c169a1b 0x16fc30f895a9a1f)) (q (w 0x2bfe2a38afe9a23 0x2002689c18b03c5 0x13ec3334d158466 0x13344084d178c5a) (w 0x346e30f86769a33 0x33925a2c1b31689 0x284268ec16f01ca 0xbec6604a118896))))))) (q (q (q (q (q (q (w 0x34860ab812a9a3f 0x27bc49b832b1371 0xcbc45e49b9976a 0x27be1bb8470917b) (w 0x15d25dac5c518d1 0x7aa634c1b90732 0xa2c15f4d23831a 0x254e25f89529a4b)) (q (w 0x25f2435c4a310d5 0xb641ae497d8946 0x34a62e38a189a4f 0x149a695c3ff0a85) (w 0x13ec6114d2d89f6 0x10c424e85429847 0xfac2fe88f29a5f 0x189c4d94d31960a))) (q (q (w 0x34ce20885289367 0xd22106c20d0b55 0x42c6334d3582ce 0x17e420085d498cf) (w 0x10bc2fc4d378be2 0x126c41e4d398b3e 0x5b421b85409a77 0x16b61f385ac9a7b)) (q (w 0x306a665c3df1995 0x19fc6884c1b8d06 0xfee24983fa9a23 0x319a647c4a1191d) (w 0x12744614c678936 0x1c0e25187029187 0x314262ec3db18b9 0x18a44394c518946)))) (q (q (q (w 0x31be2498c6e90e7 0xc3238bc49d0e2d 0x126c42a430d8c6e 0x339e2c38ce690ab) (w 0x28e2444c6831111 0x1a0452f4a39800e 0x2cde3118b3694bf 0x2cf24c3c61f130d)) (q (w 0x18845b84b3d879e 0x26e634389b896e3 0x287a58ec6871639 0x1a3c12e4a1f8c4e) (w 0x99e304826684bb 0x2ec2586c61f1619 0x24fc5ea4bb18d0e 0x30663458c1897ab))) (q (q (w 0x3b6076800901e1 0x3c628c83c70a39 0x14662b9860b0aed 0x28e228ec2891961) (w 0xcd450f457380d2 0x287e26b8b1e8aef 0x28e61db802b16c1 0x2c7e2c085850fa1)) (q (w 0x32c6393857b0e51 0x2bba69fc1811081 0x132c1e04d418316 0x31c5584d438982) (w 0x35160c282989563 0x1c226a3c68111c9 0xf8433047098de6 0x352e21985429a93))))) (q (q (q (q (w 0x18726a6c0fd024d 0x19826a7c6370c46 0xf226a8c5a1060e 0x14e26a9c4e109d2) (w 0x34f26aac431093a 0x11ea6abc50f0932 0x6d40f34d5981ee 0x16143ba4d5b80ca)) (q (w 0x2c00380ee9abb 0x357e1c488e681df 0x141636386ff0a09 0x2a9423883a508d9) (w 0x1884226848e874b 0x3fc14182b2891f 0x135c49184568d8f 0x42c06d81388dff))) (q (q (w 0x358607e8cba9247 0x2eee0728bbb1941 0x358e24f816f027d 0x3596524861b1a09) (w 0x1d7a6b3c23903c1 0x35ae3a98d6989f6 0x1d726b6c8150ebd 0x2c5c1ad4d6f9692)) (q (w 0x35ce6b585269ae3 0x4fa6bac1b103c1 0x7a26bbc35503be 0x12846bb8d7980fa) (w 0xe845b34d7781ca 0x21946ba81f89af7 0xbec144800d00ca 0x39415582a70602)))) (q (q (q (w 0x24746bd4d759aca 0xf1c0fc82390366 0x34225810b1632 0x359418182fb06b2) (w 0x5ac0ed818b0326 0x77409d804b027e 0x35ee25080e51aea 0xa945f589890235)) (q (w 0x77409d804b1af6 0x46e6ba84a101ca 0x19409d810f0df1 0xa9414484a1001a) (w 0x46c6bb80e51aca 0x57c38f411b9aea 0x34ae695853c8df3 0x326a5e7c5fd179d))) (q (q (w 0x58c5c54d658922 0xabc01b81049717 0x13c24341058562 0x10c2434d758096) (w 0xe544cf4d77807e 0x13fc333499f8c4a 0x202433446338c66 0x35ee378838c9013)) (q (w 0x35f627f850110dd 0x11c23fbc27d0fed 0xf3c2934d7f8c2e 0x6d40f443cf8a52) (w 0x1b0c0d64d8180ca 0x15ec3ca46c38d4a 0x307c3df4d838f26 0x151c5304d858f7a)))))) (q (q (q (q (q (w 0x84410485f294c3 0x2b1e56381869b0f 0x17ba6c4c5010cd9 0x2caa6c5c59f0856) (w 0x36361a28349062a 0x23e26c7c4b10791 0x12226c8c1a90642 0x364e22786290226)) (q (w 0x365621885990bf1 0x13b26a4c3df1a91 0x365e32d86610c72 0x32694cd291765) (w 0x840f14d9980ea 0x185432c4d9b83d2 0x35d46bb80509b3b 0x4441604d9f821e))) (q (q (w 0x25da6d0c61b0c1a 0x5c56349778222 0xc22563c295052e 0x1bd26d1c1f303ee) (w 0x16f26d2c4f909ea 0x6bc47e4da7843e 0x25a26d4c2bd147e 0x27da6d5c4db01ae)) (q (w 0xccc33e4dad81c2 0x36c610a80829b5f 0x11ca64fc627193d 0x36ce1bc80e30942) (w 0xde4239801f0765 0x184430c82d69b6b 0x9ec07e82b09b6f 0x36ee3138a609b73)))) (q (q (q (w 0x1fb26dec4cd08b1 0x186c4ee4dbf89f6 0x3945be82a517d6 0x15c4027856e9b83) (w 0x1bd4375838c9b87 0x371608882c28dd7 0x371e09e80a9027d 0x49a6e4c9af0cd1)) (q (w 0x16444374dcb81a2 0xafc5e582c08b23 0x199633282b49797 0x358a5ddcd051775) (w 0xb8c51d4d6381c6 0x373e071813e9b9b 0x150a68ecd1d0235 0x187c33a4dd182e2))) (q (q (w 0x35ee3538d7a9ba7 0x253e1638387129d 0x3756159860517c9 0x334e2ad8cd30ab1) (w 0x28ea6ebc4450c0d 0x3fc23d4dd98172 0x2ece30f8bb29bb7 0x26d26eec0dd0019)) (q (w 0x37409d49b58096 0x44409e4ddf8216 0xac055800c9bc3 0x13ec07e88e28157) (w 0x239e1f688e69bc7 0x2f926f2c947055d 0x359254ec0fd153a 0x111c5f44d65888e))))) (q (q (q (q (w 0x229c2444de789ce 0x37ae25f84569bd3 0xee26f6c285057d 0x218a6f7c49b00f2) (w 0x3cc16348638d3a 0x59c1a34df18626 0x18bc26386449be7 0x37de30782a29beb)) (q (w 0x30b26fcc0c50009 0x76c2b04c2d809e 0x37ee266893283b7 0xa726fec62d0c8d) (w 0x3445384dff82f6 0x380e05e8b889c03 0x672702ca770d91 0x13ec4894e078052))) (q (q (w 0x382607a81249227 0x1ff2705c0a50c0d 0x9f414a47fd81ea 0x13f42dc86669c1b) (w 0x384628083c09c1f 0x1a7a709c4970a75 0x1fba70ac6c9034e 0xb8c3234e1781fa)) (q (w 0xd9c4424e198c62 0xd40198dd49c37 0x1b143604dd581fa 0xc5c36646c1835a) (w 0x10f437f4e1d863a 0x387e1d385608dff 0x2d3a710c1551649 0x40434f4b4f89a2)))) (q (q (q (w 0x3896071813a9c47 0xd0c47c81cd0529 0x2a1408241cd84f6 0x304e24d8c12950b) (w 0x241a713c4110765 0x23e2605cc0b0c0a 0x36434f4e298346 0x15c07d81269c57)) (q (w 0xd241768e1c9c5b 0xd1c0a583429c5f 0x2b7656e8cf29c63 0x11f2719c68114e5) (w 0xfcc41f4e358716 0x38e628084791c6f 0xedc1da84310949 0x14c0ac812a894b))) (q (q (w 0x47423a8387094a 0x38ee6798478894b 0x191a593c4c7164d 0xa407545958b2a) (w 0x49a71ecaeb15de 0x1b541924e3f80ae 0xc0c3478a749c83 0x1ab40ab805e9c87)) (q (w 0xf4c1b68dd50782 0x116c4018d4d095a 0x10f45f283f108b2 0x1d52356c0fd0fde) (w 0x18c43234e4590b6 0x39260ac874e9c8f 0x49c1f880150dc9 0x540954e4b88fa))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc2568e4a9c9b 0x10f422c845b07a6 0x189c31187dc895b 0x38bc1a34e4f8586) (w 0xba414e4e2f9656 0x394e068874a9ca3 0x2ee272ac2290645 0xbbc2ca4e57879a)) (q (w 0x39664de83c88b2b 0x3272dc4310761 0x142c1e44e5d81b6 0x2d2e5a585189cbf) (w 0x40a723c2df1c8d 0x350c37286b50006 0x1baa081c4c107a6 0xcbc16046b587e6))) (q (q (w 0x39860df85749a87 0x18243158b170581 0x398e4cb82c0962f 0x12457c285115d) (w 0xb9c14e40058072 0x3646fc4e6582fa 0x399e2518e5a9bf3 0x19aa57ac31f15e9)) (q (w 0x333231ac6350592 0x350a734c5bf0a8e 0x16642b04d438c46 0x38361718e0c9cd7) (w 0x2ee2124c2491545 0x2a8e22c845b07a6 0x39b606c817f1081 0xabc737c5ff0c89)))) (q (q (q (w 0x1e1c64a87849ce3 0x1492739c7890f02 0x37fc4fa4e7599e6 0x39de2cc886d05b2) (w 0x28a447282cb10e1 0x39ac2ac820f0c16 0x39e631b89d70b32 0x1f3a5f0c4a317c1)) (q (w 0x1a343d04e7b9ad6 0xcbc55b4e7d8d16 0xbcc14e4e7f8c46 0x3fc05342f382fa) (w 0x3a062df8dd2814f 0x2ca2708c4ff1c21 0x19da594c61f0a8e 0x1aea741c623065e))) (q (q (w 0x1562742c36f0dce 0x133c22b4e878c22 0x2a2607f8a889d13 0xd12745c5a70339) (w 0x1d2a746c153029a 0x136c22b4e8f905e 0x3a4e480875c9d23 0x1cba74ac4db0eb9)) (q (w 0x1a444784e979052 0x3a6e18c86cc9d33 0x1f2a74ec5ff0c8d 0x33c274fc6890d0e) (w 0x3a8e66d8ea184f6 0x1d0a752c07d1911 0x32c3a24ea78196 0x3aae065872e9d53))))) (q (q (q (q (w 0x1d1a756c0cb0e79 0x6bc49b4eaf8196 0x3ace729872e9d63 0xd7c1b282630655) (w 0x63c2ce855a9d6b 0x63c2ce85609d6f 0x188c1998a289d73 0x182c2f1855a9d77)) (q (w 0x330416586770cf2 0x6c413281f91222 0x3403281e703d6 0x14740c98a3301c2) (w 0x222414388648bc7 0x222618182ab054a 0xd8a519cb1d07f1 0xc1417e832b10ca))) (q (q (w 0x28ca58ec6831d6a 0x16aa519c3030d06 0xf940998a331176 0x20bc4448acf1d6a) (w 0x221a75ec6830606 0x3af468f8c1b10ca 0x2192443c6830606 0x3af61b2835f0652)) (q (w 0xbf450c88651399 0x27ec56b49cd9d7a 0x183c1438a4493f7 0x3afe4fd82a5148b) (w 0x185414388710cf9 0x1ddc06887349d83 0xb5c68182be9d87 0x188c6d481f90516)))) (q (q (q (w 0x36a621e8ea29a07 0xa52751c2eb0c95 0x7f41a14ec58bfe 0x1b32763c295158e) (w 0x1dfa764c2db05ce 0x1922765c73d01a2 0x3b3e2a98ecd9d8a 0x3b46251807d1425)) (q (w 0x3a92769c5a50791 0x19fc73c4ea58946 0x1d0c06887849cf3 0x3b5e068873e9dab) (w 0x9c40f44ed98f02 0x3b760c98c529db7 0x2e3276fc0f3198d 0x128c09d4ee18666))) (q (q (w 0x4344414ee380fa 0x96c13281f89107 0x1ab407e84ac9dcb 0x1d8c73f87648d5b) (w 0x64c4944ee78ee6 0x95c1318d029dd3 0x149a681c32f06ba 0x102428b4eeb82c2)) (q (w 0x23b2776ca7312b6 0x362c32d85f90466 0x17d26c5c59f0856 0xbfc4768ee50b8e) (w 0x167c32c865b07b6 0x24341994eef8c6e 0x3bce52387989de3 0x1f1a77ac01b1545)))))) (q (q (q (q (q (w 0x21fa77bc7c919aa 0x3be6079874f1532 0xe46fcc0d11bf1 0x3bf61468c9e9df7) (w 0x3bfe2df82650be1 0xd1a780c285193d 0x28ba781c319048e 0x6b2782cc9f0c32)) (q (w 0xfac1e041ad8442 0x14a454983cf17a2 0x47e27d811f019e 0x1d32783c1b71989) (w 0x33244f34f099006 0x21940f54f0b84de 0x324a786c1931a3e 0x7f41a44f0f8946))) (q (q (w 0x16de2db86689e23 0x782789c0710019 0x298278ac8ed045e 0x29863138cd5135a) (w 0x369e3348da70685 0x3c5e348868b0f51 0x338a78ccac90685 0x16647434f1b968a)) (q (w 0x1b541914f1d9752 0x3c7439f46c58d8a 0x78a78fc7450e86 0x3c12790cd9b0342) (w 0x80c0c348b7916e 0x2222792c2971e47 0x15c24bac4bf12ea 0x16b40174f27935a)))) (q (q (q (w 0xaf411e89ac8b5b 0x6dc7828c9f1002 0x1fbc08f8478935b 0x398c19c411f887a) (w 0x24da782c285127e 0xa8478a4cf599ea 0x1c08680ea9e2b 0xa1467a4f298152)) (q (w 0x3cae1d083b499eb 0x3b6a796c18f1285 0x17242fa4edb80f6 0x23b432b825b1e5f) (w 0x3cce3458ba89e63 0x3b424a1c94303f1 0x147a440c07d1102 0x14e41c28403078a))) (q (q (w 0x1a2c7528ed10862 0x3cd427483849e6b 0xe6451c4f359d4a 0x3a9477783849e6f) (w 0x277c4a14f398d02 0x7ac11688ed1982 0x64c03e894383ce 0x3cee34f8da49983)) (q (w 0x14e279ec04f0391 0xf0c1e283dd0a3e 0x250a79fca370cb2 0xec6bd49438326) (w 0x31fe0348c7e9e83 0xed27a1c21903f1 0x2dfc1e18f45870a 0xe6428c8233197e))))) (q (q (q (q (w 0x3d1e03481b91166 0xeae66183ab1689 0xa94155828710bd 0x16462c7859090bf) (w 0x3cc251eca3d0019 0x281c6514f318846 0x171c12d89e6940f 0x166c1b985609947)) (q (w 0x3d2e2a38c2a9e93 0x171c0f482350cf1 0x3afc17f88ed1dca 0x3d3625884ec9d7f) (w 0x64c6fb4f4f87ca 0x222409a8eb49ea3 0xc7478c4eb58606 0x3d4e2d885189e33))) (q (q (w 0x3d560ca837b0ac1 0x16b60ca837b0b5a 0x15727abc01b14e1 0x39d447f4f598c16) (w 0x26ac00648ff9b4a 0x39d611681c89357 0x21ba7adc1eb03ce 0x116a7aec4d7098e)) (q (w 0xb6453c454d8a9a 0x3d7e1108abe94f3 0x3d8643283511a49 0x17e271dce3b0a49) (w 0x32e45ee4f638856 0x4f46e38a469ecb 0x357e1c58d5e948f 0x3d4a7b3c1ab11d1)))) (q (q (q (w 0x8f415e4f53870e 0x3da60db8dbb14c2 0xa64551801b08b5 0x220c1a88d809ed7) (w 0xa2c4cd880086a3 0x132c3724883998a 0x116c22c80031337 0xb9c0c340039ed6)) (q (w 0x266a7b6c2970532 0xc5474d499b8002 0x3ccc3088c2a9d37 0x3dc621783c89edf) (w 0x28c431c8f738846 0x3bd414e4a319e66 0x3a1c32c4ef594e2 0xa72799c5a506e6))) (q (q (w 0x265c1ae4f758026 0x340a7bbc26f0b42 0x40471a4d038c6e 0x3de6117888a9c6b) (w 0x19dc60dcc1b0655 0x19d42048a729ef7 0x14cc53a4f7d8c6e 0x31127bfc30314d2)) (q (w 0xb6414e4c4582ca 0xafc3508bca9f03 0xbce179871a9f07 0x116a7c2c5c10a31) (w 0x16841994f878aa2 0x5544014f899a22 0xb64189835f1f17 0x34413d82971b72))))))) (q (q (q (q (q (q (w 0x3e3e2e085f69f1b 0x365a7c8c5c10bdd 0x14627c9c55906e6 0x3a2c2ae4f95845a) (w 0x2b442f84e8b8ab2 0x3e5e50685bf1a22 0x3e4e2a385991f25 0x3e661bd819b0ab9)) (q (w 0x18e47cdc5c10791 0xd727cec9d70be2 0x336c3784f9f84ae 0x38ee21e84591c76) (w 0xfcc333862b0cb9 0x12fc26584c10dd6 0x23cc3f780391c76 0x17e27d0c43d09f6))) (q (q (w 0x2c541b983c9083e 0x1f1a7d1c5590c72 0x16647d2c76b0b0a 0x3e9e2fb85f10862) (w 0x1d227d4c5c31431 0x2d0c7d5c7570b0a 0x3e4c7d24fad962a 0x3eb47c9c36502de)) (q (w 0x3e96229872f1f42 0x2c542e189071f4d 0x10f47d282fd1432 0x2ebe4f88bae9f4b) (w 0x1d6c7d6c5870e91 0x15727d2cfa51f5f 0x22147d8c3671bfe 0x35e60db8d789f67)))) (q (q (q (w 0x2e727dac28b1989 0x213c415897d1b8e 0x114c75e807d0eaa 0x3e8474b829108ea) (w 0x7a2415c72f1f4a 0x3ede03e884f90ca 0xc1417e8fb9925a 0x1cbc7d2882b1f77)) (q (w 0x2d0c3088fa29057 0x1f227d1c59913ae 0x2c545ee8fa5920e 0x1f642cc8fa305fa) (w 0x3ef63b78b1f0b0e 0x1d627d2c16f1f49 0x35743eb482b9056 0x1f826aecfa31f2e))) (q (q (w 0x3f063ba8fbf8b0e 0x306c5398f7d1b1d 0x187c410885307ca 0x35745d78fc11b1f) (w 0x17c42cc87d69f87 0x28643ba85c30b0a 0x3f1617e8b151f2e 0x28645d9c5cd1765)) (q (w 0x3f145d78fc11836 0x3e5c3af4fc39f86 0x1f2c2c187c69f8b 0x5bc7e4c9731f8f) (w 0x3bb27e5ca4f163a 0x306c4108a730962 0x14843af8a738c3e 0x3af45ce4fcd88ea))))) (q (q (q (q (w 0x5bc4be8cb31b8e 0x213603e87cf109a 0x29ce58e816f14e5 0x114c7e58fcd109a) (w 0x21367e2829108ea 0x21325cec5cd0ae1 0x21da426cfc31f76 0x275c17e8a19162a)) (q (w 0x2c7c2c387d90b32 0x3e9458e48778c6e 0x21343ee88770ede 0x20ae21e872f1056) (w 0x3e8c426c5850e7d 0x16143b04cb38e62 0x34b47c94ebd8f02 0x29d40aa8b15097e))) (q (q (w 0x114c75e8a691352 0x32ce4158cb31f46 0x3e4e3c285870ec1 0x17c2659ccb31f5d) (w 0x28642cc8b150b86 0xbf41818ebd1f26 0x34b2659c82b1966 0x138443d4ebd899e)) (q (w 0x170c0fc83c90c76 0x34e44f388bf0b82 0x55475e873d0862 0xa927d2c26f10d2) (w 0x644143800d01b6 0x22cc66181eb0676 0xd747d28d7900fa 0x9bc331882b0e96)))) (q (q (q (w 0x64c7a54d799966 0x219449681e29f4b 0x151c68f81931e5a 0x3f362c187569f97) (w 0x1d2c7e58fcf8eb6 0x35e6659882b1af2 0xc0c4968fb70e65 0x32cc6bc830505fa)) (q (w 0x1dba659c7591056 0x3f0c43bc7dd10ee 0x1e245398a4c9af3 0x3d3e7a7885294e7) (w 0x29cc7e58887149d 0x1f42443c4751f8a 0x1e0c6608a3314ae 0x3eec4434a738fba))) (q (q (w 0x32cc3978d7914e6 0x42436f482b9056 0x241c3e54887932e 0x35401c8adc94e7) (w 0x23cc3f785250142 0x133c27d843d08b2 0x3f0434787cb15bb 0x1daa659c68d0d06)) (q (w 0x161c6594fb795ba 0x1a0c7e0868f1f6e 0x161c3ec4cb38d1a 0x32cc4154fb78ede) (w 0xdec0ca8c529967 0xa5c0a480a69f77 0x10f406b84591ed6 0x10f413d8cf104f6)))))) (q (q (q (q (q (w 0x221c00640a78a96 0x29c4b9879106a2 0x151c796868f1f76 0x1d2c347868d1f92) (w 0xa947a38e5c814f 0x24b4427414994ce 0x1f445d8149050e 0x114c39780a71f96)) (q (w 0x32cc41586830d1a 0x3c344b98782814f 0x295c3e4807d0fa2 0x25cc39941498e82) (w 0x24b40f4807d0e7a 0xc141ab82fd0606 0x1a346598149014e 0x1cfa053c82b0d1e))) (q (q (w 0x1db20a4c7431f46 0x1d5a1a8c7711f46 0x20ae3ad83579f46 0x29c2bf857b1596) (w 0x2f744b9873c9597 0x1d0c39f88650b32 0x8e42f84cb38e62 0x36543b54e5d909e)) (q (w 0x16643e34f478eda 0x213c11c89e70be2 0x2c544b98f4700fa 0x32cc17e8a190eb6) (w 0x15fc2c08acb05fa 0x3972659c0a70af6 0x207403e8a1910ca 0x32cc39987610f0a)))) (q (q (q (w 0x2b2c18182fd0c86 0x29c2bd857f0b02 0x1a3c53987849967 0xc0c2bf8cb30d1a) (w 0x29e053843d1596 0x275c25f861111f5 0x255a47dc59910da 0x3c9c2ba4a738c76)) (q (w 0x35044cb8cc49597 0x2eca659c285036e 0x2ece50c83050656 0x265a72ec05d1a41) (w 0x2a3444c4f279a82 0x9fc5514fc3939a 0x1e5c7d187929f8b 0x130435a86669f93))) (q (q (w 0x11642ff88f306d6 0x10f44428f6b1546 0x161c2c2882a86d7 0x2c542e18fa69057) (w 0x1fbc07d82f29547 0x2a8c3c24fa78432 0x2b747d38fd18f06 0x3e9e2c085870396)) (q (w 0x10f47de8aa30eb5 0x13ec7e88a1905fa 0x28640658d791f4e 0x20ac16c82fd0606) (w 0x20ae0e585870b02 0x15ec1a88f771f91 0x3f4330875b1f42 0x10f422c87ef097e))))) (q (q (q (q (w 0x1d22551c11f0e96 0x2f743aa4fa19056 0x3e9e137874d1eee 0x2a8c3ad8fa11c2e) (w 0x3f43a64aa39056 0x3c9c7e8c7ef1f7b 0x2a8c7d0826f06ba 0x3c5dc4aa38eb6)) (q (w 0x3a2c1e980fb01ee 0x22141b384590fde 0x1db47db80d10a8e 0x3e7a007c43d0ec2) (w 0x3b0c3c18a61065a 0x3e8608e80d11db2 0x39364428e4d1771 0x10f472684d908b1))) (q (q (w 0x1fbc26cc0fb01ee 0x3e847e889cd02aa 0x15fc2eb8663001e 0x2f32726ce170b06) (w 0xa147cc8d0d132e 0x1d8c2a3862715d6 0x29425e6c76d1f6e 0x1f427e9c7e71f96)) (q (w 0x2f347e98ee91966 0x15fc2eb8e4d1fab 0x20ac5518e170b06 0x35742bd88769547) (w 0x3e5c3c4487786a2 0x3e5c3ca4d5d8f06 0x2a641ae4e4d8f36 0x1f5a7ebc26f1c2e)))) (q (q (q (w 0x3f5c43b4fd99f46 0x340c70b87969faf 0x11d47eb87710fc2 0x3c8c3fc4fd7823a) (w 0x363c5284f23925e 0x26b26c7c79b0fce 0x27343ee8fa1151a 0x35e470b8d8f1a06)) (q (w 0x15fc2eb811d08ea 0x1f727d0cfd70b06 0x340c7edca4f1f96 0x3e8470b8bcd1fa6) (w 0x15fc2eb811d08ea 0x20ac5518fd70b06 0x21042a888849547 0x3f5e729874b1f43))) (q (q (w 0x20ac7eb8fa70e91 0x21a27d3caa309f6 0x21a63a480cb1f16 0x9bc3a68f2706b9) (w 0xd5c7d388690e92 0x492434c75b1056 0x27340aa84d989b2 0x394c35687490e9a)) (q (w 0x394e43485831056 0x3e9e07e80cb0959 0x3f4e7e98ee90ead 0x160c7298fa71fa9) (w 0x20ac43485d70afe 0x1d847c68ee690d3 0x13cc41586430eea 0x394e05388691546)))))))) (q (q (q (q (q (q (q (w 0x20ac3a580d10d59 0x340c5284ee7814e 0x2f7473d4f8d8fc2 0x9bc7268d031eee) (w 0x15ec2c18ee71f1a 0x2a8c08e84750a96 0x39ee72980a710d2 0x1f741ae825714c1)) (q (w 0xfe46c78d03149e 0x340c7ec87e09f1b 0x29843eb4fa79f92 0x3e34681832d0fba) (w 0x3e9c2eb857f1b1e 0x47423a8e7b1dce 0x363e72980a710d2 0x160c2a58877175d))) (q (q (w 0x7e431d887a90ef 0x116445f85c3097e 0x1f3c065843113ce 0x9bc51987dd1ad2) (w 0x25d44174d69887a 0x10f46b487e112eb 0x21de2bd858310ee 0x15fc60d8d1b1f6d)) (q (w 0xd443b686370bae 0x28cc7ec43518eea 0x1f842bf8fda9a37 0xd4468d89751ad3) (w 0x363c279843d10ee 0x29c4158aa310d2 0x21a62e189e686a3 0x1d2c44285510539)))) (q (q (q (w 0x25d60d78f2090ef 0x3d1a43bc0cb10ed 0x151c7d84aa3962a 0x15fc3b78d1b910a) (w 0x1db44838aa30ee2 0x1e4a483c43d0ec2 0x2ae478e4aa392ea 0x32c21e888506ce)) (q (w 0x1d526c7ce171546 0x13ec3568aa31b2a 0x1f9a6c7c0cb1b1e 0x265c7e14d1b9a36) (w 0x6bc6ff81e29ca7 0x1ab4551874b1a36 0x21dc48388651b1e 0xbf418282d91432))) (q (q (w 0x21de41583030196 0x15ec2a58d5d1499 0x1fe47268a50920f 0x35e44328975120e) (w 0x1e12483c54b0af6 0x1e0c3bf857f1946 0x1d843c48bb30d36 0x32c50c843d0ff2)) (q (w 0x1dc268dc2d90606 0x1d8c2bf8ba30b8e 0x1f3a6aec7751af2 0x171c6ca8d798d36) (w 0x363e06585990be2 0x394c3cd8bb30fcd 0x35744328aa31b1e 0x10f450c89071a36))))) (q (q (q (q (w 0xbf418282d91056 0xd4443b83030196 0x3dc1b54351814e 0x3b5427d87ef1c5a) (w 0x161c2c08f930f96 0x20ae08e81cb0b0a 0x152c2bf84fb001d 0x20ac5d787710ed6)) (q (w 0x21de2c1875a801f 0x1ab470b84fb1d95 0xa3415f4907823a 0x6dc1968399001a) (w 0x3eec5308cd50c4e 0x3b0c551c57f0f06 0x4740688ed51db2 0xdac77b879099ab))) (q (q (w 0x3dac2ff86670aca 0x11e407d80f7070e 0x1f221b5c43d0fde 0x392c2bf80f3135a) (w 0x13ec27f87910f96 0x221422c83d306d6 0x2a8c3c2436b887a 0x33541b58a4d0eee)) (q (w 0x21dc4158907001e 0x1a0c347868d014e 0x161c3ad400f86a2 0x13ec70b8af086d7) (w 0x295c5d787cb1966 0x29c321854b0b06 0x3c1a8868f0d1a 0x21de75686ac9057)))) (q (q (q (w 0x241e08e8e1709f6 0x2a8e3b8857f1799 0x1f4e3e9857f0fa1 0x20ac4838fd31545) (w 0x1a34053800f06d6 0x12b21b5c3510d1e 0x1ab43cd89ad01e6 0x35a43ee878901a2)) (q (w 0x3f042bf85870b06 0x1a34053864315f6 0xdaa053c3510d06 0x3e053800f0606) (w 0x17c2053c21905e5 0x2d0c58a42f39f52 0x8246a48f9c86a3 0x156c6698559041e))) (q (q (w 0x1e9c3d285990a8e 0x16142c385810f46 0x3c3a7436b8396 0x12b61c88f84801f) (w 0x2e72415c5a11dfd 0x241e30f81f9125a 0xf2447bc37311ed 0x2bc620f8f8e9547)) (q (w 0xf242e1841f0bdd 0x275c5a1863903f2 0xe8c7ca4b9d8b32 0x23b42e185ef0be2) (w 0x34342ac8373173a 0x16642c087a50a8e 0x6fe0df800c973b 0x2f3600680691e6d)))))) (q (q (q (q (q (w 0x198466ac5a103f1 0x1974308863b165e 0x2ff62e08bfc9a37 0xf226aec22d0be1) (w 0x17242f74d69883e 0x357611c8d5c9b1f 0x37fe66982090ab5 0x26ba725c1a31ea5)) (q (w 0x39363358667062e 0x184431d8b2f03f1 0x39ee0b083489ca7 0x3bd22e8c5d112b5) (w 0x58c0954ec381ee 0x1a947644ecb80ba 0x11644cd845a9dab 0xc9c14a40038006))) (q (q (w 0x15e02b8128864f 0x17424cdc3dd146d 0x12fc67145d19efa 0x3b9e16583089db3) (w 0x3b224cdc99b0cb1 0x17344d94ef5848e 0x3bfe0be82949def 0x267a1f3c3e71b61)) (q (w 0x144c247499f892e 0x29261428a48891f 0x25da57fc62515fd 0xa146d64977892a) (w 0x36c62488de69b5b 0x355a58dc6811635 0x1a2c69c4d578d0a 0x367e24d8d9e9a73)))) (q (q (q (w 0x36526efc4951bbd 0x189c5974d958d16 0x36be3118dae965f 0x37a25a9c62516a5) (w 0x1a1c45e4de78c52 0x37a633f8eee917b 0x328a2d6c0750b59 0xa145224ca38d0a)) (q (w 0x3b063078ec0948b 0x3062777c68d1eed 0x185458b4c199b2a 0x3be61568ef8962f) (w 0x340a790c68f1efd 0x1a2c7984d038d06 0xdae5ce836a9e63 0x36aa5cec4a31e69))) (q (q (w 0x198c77c4dab85ee 0x3ad63418eb49df3 0x11722f1ccc10bc5 0x18ec66a4f35829e) (w 0x17da66ac65d0cc2 0x3d1e20f8f378b92 0x3cfa7b5c3930769 0xd9279fc63909c2)) (q (w 0xb1a106c65b041a 0x197a7bbc6090c2a 0x3a1c32f4f7d8c22 0x16f2743c4bf06ce) (w 0x2aac429470f8e1e 0x3ce45038ea49557 0x3dfe0bf82989e73 0x281e7528a071739))))) (q (q (q (q (w 0xed279cccc11e71 0x26a27c2c12900a6 0x3bdc0fc4f8d85fe 0x1a7c6d285269f1f) (w 0x8bc25886789f27 0x16646c585f109da 0x275c47685c71752 0x1e226c5c67f0c6e)) (q (w 0xb2c19b4f9581ae 0xad22e8cda30ba2 0x33c07e8be51e82 0x1d027a0ca89087a) (w 0x6bc0f44f9d8196 0x2b5c17f88ed1dca 0x3ea62d483c89f4f 0x281a7d8c8ed10bd))) (q (q (w 0x15ec3b74a079e72 0x11623b6cb1f0eda 0x3a1e21e88851d0e 0x3ce63b585810f91) (w 0x16043b84fc197ea 0x13ec08f4fc38afe 0x1dd42c087dc823f 0x37e419f89309f93)) (q (w 0xfcc29486670cda 0x11ec479803907d6 0x1baa498c43d09f6 0xe471d84cb0982) (w 0x23cc498843d08f6 0x19b2260c43d09f6 0x13ec4798de51c96 0xd9c7ca88849bcb)))) (q (q (q (w 0x38ee2cc85470ab2 0x2a8e2a38bfd1545 0x18e47cacbfd0791 0x16646564fd38c12) (w 0x17fc6fc8002995b 0xe42b286330cce 0x13ec47989310fde 0x171c2f74003887a)) (q (w 0x362c4eb843111da 0x3f562cc86370cfe 0x3eca7ebcbf5001d 0x33327d9c0d705d2) (w 0x37927ecc4f31402 0x290c71d4fdb8636 0x3eac2a385991bfe 0x23b47298cac9487))) (q (q (w 0x16642ac83671a1a 0x34362a38b2f0c4e 0x3eac71d867f1485 0x3a246c587ce9487) (w 0x151c2ac83671486 0x3eac2cc843d08a6 0x28401c8e569487 0x13cc23d84790a4a)) (q (w 0x115c00c83671cf2 0x3f2464a84bf08b2 0x152c21e8a431e72 0x18e45514a439f56) (w 0x2f1c1078cad0c12 0x16642a3855906ce 0x2b72551c43d1f56 0xc6c7464add8ac6))))))) (q (q (q (q (q (q (w 0x221422b8add0f22 0x3434521855906ce 0x16642a38aa319a6 0x2a8e21e800f1f56) (w 0x2b7630586190581 0x3c5218aa31f81 0x138427486fc9487 0x3f242188c950bde)) (q (w 0x3e6a37ec68b0b32 0x3f4c2f78ba509c2 0x151c2ac83730862 0x1a2c7d585990dfa) (w 0x83c66946fd9486 0x1d32551c547178e 0x182c30c83131796 0x37fc119834318aa))) (q (q (w 0x10c46ca85ef0482 0xb6434585991546 0x10c46218d94995b 0x1bf447d8cad11da) (w 0x3eac2cc8a430d16 0x1bf67d7800f087a 0x130621e8fdb0981 0x8f41c38edf0dbd)) (q (w 0x189c0de89b30aea 0xe6400648fb8a8e 0x290e2808f409367 0x19fc688882b0665) (w 0x16fc7ec8c009057 0x10f43af86370cfe 0x641f48d7a9887 0x116422b85170142)))) (q (q (q (w 0x2d1467184bf0962 0x11ec23c83870072 0x19fc6888c0109e6 0x310c30586110ebe) (w 0x158c37e843d08ea 0x32b61c38cc69887 0xe1c5a28d5319c5 0x187c58d84f308f2)) (q (w 0x1d7c31b8d111802 0x1bf421e8c430d16 0x1f5c2bd87dc9637 0x1e042bd87829887) (w 0x338e2bd87588f03 0x2c6e58d8d0d8eae 0x384242ec85d0f91 0x1294663847917a2))) (q (q (w 0x11641b383d306da 0x10f422980d1110a 0xb1c189866c894b 0x15d428c86190b62) (w 0x23cc23d838701e6 0x1dfc5e8c4fb0c4e 0x15526c5c1b7087a 0x17ec1b48457199e)) (q (w 0x362433482930782 0x89462a86330cda 0x36466d86c31566 0x240c7d08ea11512) (w 0x10f426087910636 0x3f6c3bf45558ac6 0x3f6c3c945fb8eee 0x10f42fd85550f8e))))) (q (q (q (q (w 0x158c26087548aab 0x72c6c585548983 0x130400786fd1636 0x26c2260c00f1636) (w 0xd9c23c845709e6 0x128c7688ea5070e 0x10f421884a50e5e 0x2c6c37e874b094b)) (q (w 0x1d5c260868b001e 0x23cc2b389028983 0x10f43e887c70006 0x2c6c260878119c6) (w 0x129437e4003801e 0xc3ab868b001e 0xe58d84c10f02 0x3f6c479800508f5))) (q (q (w 0x32543af400589f6 0xd9c21e8457097e 0x16642a38559094b 0x143aa44c18006) (w 0x221406280d901a2 0x232445b4005887a 0x1304002874a8aab 0x151c2ac8367001e)) (q (w 0x3e42002c0030b32 0x138427483c90862 0xcf4002868b1462 0xc2cc86fd001e) (w 0xb640188ec2800b 0x59c743812b024a 0x3c2a5843d01a2 0x17ee4b987548983)))) (q (q (q (w 0x13663998eb309b1 0xd2412089170bf1 0x12fc16c8161122f 0x39cc3bf867f10a6) (w 0x3c32185fb0f12 0x175c00185990a96 0x1164081845a8bf7 0x24c423d80391bf2)) (q (w 0x10f427d84c111e6 0x39aa081c00f0a96 0xb641b3829d02f6 0x166421e8e8708b6) (w 0x15962b284788983 0x24c615681030ea9 0x19b42b382250d85 0x238c01c831b1206))) (q (q (w 0x10f427d88f30206 0x40e00786fd0396 0x3a840d48ed51d8d 0x1e4418d890304f6) (w 0x36449881030f92 0x72c21e84c1018a 0xc2cc854b0dfa 0x1d2c00785fb000a)) (q (w 0x10f455c8a30800b 0x14345800f067a 0x40e06b86fd0006 0x5742028ed109b1) (w 0x9c43908a311aa6 0x40c2188d950bde 0x152c2cc80050d16 0x1bf4007833d0006)))))) (q (q (q (q (q (w 0xab467d88cc8007 0x1d1c7578124800b 0x3b6c3968169000a 0x6dc41580f30f9e) (w 0x12dc1e441039e02 0x2cdc6f48ba30812 0x310c6a78b310cfe 0xa1408184c18a92)) (q (w 0x136621e8d788207 0x11e425f83871e35 0x344437e843d08b2 0x19fc60084f30c3e) (w 0x35ea26cc4d90c6e 0x2f9409484f91baa 0x33c0b38e1701fa 0x3ec22b3c43d017e))) (q (q (w 0x1d1c2fdc07d1986 0x40c3e7879b0ace 0x158c00786fd0006 0x3f42390c4d90172) (w 0x1bf42fd872f09e6 0x19fc60080b90006 0x40c26c87210c6e 0x136600786fd0006)) (q (w 0x159c1e6857b1771 0x2f94094852b006a 0x6405f816701fa 0x159e21e845908ae) (w 0x1c8639f857b0e81 0x13cc65880771d7d 0x1044295852502d2 0x3ec412d85c70bee)))) (q (q (q (w 0x116405c85670e42 0x19fc42e8d83099e 0x10f408184d91886 0xc37e800f067a) (w 0x6dc21e8bd08207 0x58c09244d98dfa 0x1cf467d88c88acf 0x136476d87250ace)) (q (w 0x3cc0db800f0206 0x136600186fd1e02 0x2e47d88cad1689 0x3c0431380f309b2) (w 0xed226cc0030dfa 0x22cc1cc888b0bda 0x3ec407080db001a 0x1cf403e8cc311da))) (q (q (w 0xd9c22c86ad097e 0x10f45fa8791110a 0x40c00186fd0396 0x1cd22f6c4d9001e) (w 0x17ec21e8fdb023e 0x2e400780030dfa 0x23365218e16823f 0xc6c46685fb0e79)) (q (w 0x17b405c811f0f22 0xc37e856309b2 0x217208fc00f0206 0x32c39044d99fae) (w 0x47c26c81028bdb 0x64c2528e6a8207 0x47e37e81030006 0x47c4428bf51d59))))) (q (q (q (q (w 0x33040c98e6b06ce 0xc37e800f0206 0x3b6c2b3872c8207 0x3c040db874701e6) (w 0xc37e800f1056 0x129614284c0823f 0x12944158eaf023d 0x3c0400286fd0006)) (q (w 0xc37e84a51056 0x99c76c8458800b 0x10f46638387168a 0x3cc31381030d16) (w 0xa1466283131e02 0x47e37e8003036e 0xe1c05c8b451f61 0x189c0798cc7023e))) (q (q (w 0x1437e80031e02 0x23b455081f8823f 0x10dc11d809a84cf 0x58c0798cb1057a) (w 0x14c095812702aa 0x6bc12d8d3903d2 0x12fc3458d5104ce 0x47c39085ed08b2)) (q (w 0x1bf40018103087a 0x33ec5ce409b801e 0x11d400286630136 0x40c00186fd08a6) (w 0x99c12d8868800b 0x12fc08fcd510137 0xc37e843d08b2 0x1c0211dc1030d16)))) (q (q (q (w 0x3abc31b8c011bd2 0x32c11d44a58d16 0x2bc41208e308983 0x1a2c27084e90792) (w 0xc6c21888bf0136 0x8ec25284c10e6a 0x40c34580030dfa 0x1ab204dc005001e)) (q (w 0x146c186fd0396 0x1c84065809b0e42 0x128c503409b8136 0x114c23a80050136) (w 0x1608180030dfa 0x18444eb8f310791 0x3dbc61584e109d2 0x40c34580050326))) (q (q (w 0x1f4a001c6fd0006 0xc7e7400594ae 0x186414589068137 0x40e0db8333198a) (w 0x1d6a11dc23d14c1 0x15fc3ac44a58006 0x1e0a252c4a50983 0x298226cc7850afe)) (q (w 0x151c79688fb0206 0x129437e809b0006 0x26c2a38fb2894b 0x1d6a2b3c74b001e) (w 0x30343f345ed8afe 0x1294001856709b2 0x386c76e400f801e 0x129637e809b001e)))))))))) (q (q (q (q (q (q (w 0x99c0d78cff057d 0x15847ac86530cae 0x3ba418382850326 0x194e03e87428acf) (w 0x1bf421e89450acd 0x1d0a2b3c00f0136 0x1bf40e586ad1982 0x1f4e007809b0006)) (q (w 0x1bf46608eab0949 0x1d02252c00f0136 0x1f4c2bf86ad1982 0x3c0e585670fce) (w 0xc25286fd0136 0xe0018ea70acf 0x159c001857f1f39 0x26c37e8cc1094a))) (q (q (w 0x9fc14c4003801e 0x26e70e8346801f 0x26a252c0f70249 0x3ec092456785ce) (w 0x33cc25584788dfb 0x159a255c6ef0d96 0x18e451b45679dea 0x3a2c0148ba68ddf)) (q (w 0x151c1bb88dd093a 0x21a627583c88fa7 0x39fc4b6488589c6 0x2ecc41048cd89e6) (w 0x28642e185f691c7 0x241e014847291f7 0x1d7a1c1c38312c2 0x1d6c3138f9b11ca)))) (q (q (q (w 0x13cc3a884e309d6 0xc25f8c230a4e 0x26e595809a9263 0xa724a2c0030ea1) (w 0x346a0e9c34903a6 0x13ec58b49738c4e 0x26c44b987e09363 0x74c16c865d0c6e)) (q (w 0x4ac09280f31262 0x74a498c5870e96 0x1ddc095897385d2 0x28d440749319262) (w 0x24c43a449b18c6e 0x149c27d88329263 0x3e4a503c5630c86 0x16c07b8a31882a))) (q (q (w 0x38b409581250a56 0x20ca503c74f140e 0x346a419c5630c86 0x1d6c38f827311f6) (w 0x13ec29484110c4e 0x29f2419cc451066 0x35ec23c88fb8886 0x23ca51ac5290826)) (q (w 0x14a42098d7b11f6 0x238c3af48fb89f6 0x49402d80f711f6 0x158c4198e2d0256) (w 0x24c450384bf0e9e 0x29c50c48338e92 0x20cc3a640a785b2 0x25cc3a5483382b6))))) (q (q (q (q (w 0x25aa498c12b0e9e 0x25ae1a282970626 0x2bea498c9310e91 0x149c29584fb1462) (w 0x1a7c6d28a34940f 0x28d669885289463 0x134c35384fb0782 0x28c2521cafb098a)) (q (w 0x3dc5038a4309a6 0x38b4095812500b6 0x281e19e85630c86 0x17fc4a38e550ccd) (w 0x1b6c14e82990c6a 0x104c47d84ab0026 0x149c1e785290062 0x1dd4252812b024a))) (q (q (w 0x281c3b088cd0ee2 0x24c419e868d0d06 0x1d34419856308ea 0x1dc613c82c68ec3) (w 0x2a7c466c68d1f5d 0x1dc23b0c7611066 0x286414b8997037a 0x1dc631382d9060a)) (q (w 0x2cb23b0c7610e5d 0x25cc3d048338486 0x75c1a348fb89ce 0x197430a82c10626) (w 0x1d3c0e982d90c4e 0x3cc001875111f6 0x1d7a0ebc7490256 0x26a47dc8fb1c8a)))) (q (q (q (w 0x39940e986a505b6 0x1a942b3409b9cfa 0x26c3a781d30eb6 0x26e001875111f6) (w 0x1e840c087d30f45 0x26c16c81d3053a 0x3dc001805b0ea2 0x1d240eb812b01f6)) (q (w 0x4943a6874b0ec2 0x12746a5409b9c92 0x11f41f88d7a81ef 0x74e302827f1016) (w 0x11b20ebc1590f15 0x6f47bb456781d2 0xd861b0865d1116 0xd8247dc7610ea9))) (q (q (w 0x169c59143618ee2 0xca450c81f917b6 0x139c0798361065a 0x1f4c39343618d1e) (w 0x74c14c818101ee 0xd84093805d00b6 0x38b434784e70ac6 0x1c7a02dc7490e96)) (q (w 0x176095874900ba 0x23ec02d815502e2 0xd9202dc09b128a 0x3c2207bc35f1ef2) (w 0x1a3c05380f702aa 0x1e343c88e2d09ce 0x26c02d87630eee 0x16e39787610006)))))) (q (q (q (q (q (w 0x78c6cd82110341 0x29e65f81e48137 0x78a07bc22f03f1 0xd3c4cb865b0422) (w 0x6dc64f82bd0c2a 0x37c41a241d3939a 0xa5c13c815919fa 0xd8631381b705d2)) (q (w 0x151c3b0c19512c1 0xd861b0874a8ec7 0x16c428c8801129d 0x17f43f986670626) (w 0x23ee31384fb17a2 0x28bc0bd8405014d 0x9e430c88010532 0x27646cc40a7836e))) (q (q (w 0x189c30c828d014e 0x8ee11d8dba814f 0xd8602d83610e9d 0x185430d8a5d1b39) (w 0xb7417686cc9003 0x13fc22184ae9263 0x3cc3b881d2895f 0x74e4e68155024a)) (q (w 0x49a3b8c68f0e96 0x7a402980a71386 0x74c34686831ec2 0x340a053c1b70c4e) (w 0x23ec3c441d39766 0x1dc40db80a70efe 0x16c23a836103a6 0xa5a02dc72f0e9a)))) (q (q (q (w 0x186466240a784fa 0xe1c2d883130af2 0x11ec23f88430fe6 0x111436141d38c4e) (w 0x80c16486c086c3 0x353451d82211baa 0x9ec4208db90566 0x392c421477181fa)) (q (w 0x1dc23bfc9131976 0x3f413d88411622 0x16c2b18d4d0e96 0x11ec190836080b7) (w 0xd8607e8ce11976 0x25161738f110539 0x1dfe27d80fd0efd 0x379202dc05b0e5d))) (q (q (w 0x11fa4a7c4fb0fe6 0x40415989738076 0x16e064805a9387 0x23ea1bec37d0791) (w 0x59c1a24a07836e 0x15e07d8056945f 0x253a02dc05b0e95 0x5f46764a318636)) (q (w 0x25cc1b04a438302 0x290a1b0c0fd1976 0x3754361497384f6 0x290e09482b30632) (w 0x1cba52bc44308f5 0x11146ed4a5d80b6 0x68c7a988f294c3 0x13ec46c87f30cda))))) (q (q (q (w 0x69447c4a7d8636 0x270423c4a898642 0x2a860848efc9383 0x27063f989c10cd9) (w 0xf661ec84010791 0x21aa55ac1011569 0x271255cc68b09ce 0x1b3c38a4b1182de)) (q (w 0x2c5e69583c88e2b 0xd8c1b282351431 0x2cae06e846c9637 0x6ee50c834d0375) (w 0xd742fc85a1132d 0xddc62b83ba9663 0x183c5dd4b9d9836 0x321460b4ba78c1a))) (q (q (w 0x10e25d9c59906ee 0xddc5ce83bb18ba 0x138c224846a973b 0x2f4606488029777) (w 0xd72410c4e31041 0x17c2568cacf15a2 0x28ec05c846d0cae 0x34a42e3860d05b2)) (w 0x2c745688a19069a 0xbf584de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,16108011748),(7,29139474219027),(14,792726454290980997),(19,18135842856281024290144260),(35,13825794191),(40,7932847631706153353351),(43,391835709717291015),(45,9335092931777203462169),(46,756683904383131668),(67,539804728798110070748749037703),(77,8744783610621226983590),(83,32989308690452),(85,108312298430598),(118,116560313385109),(119,116560313360519),(120,139653010940118),(123,105015844151468),(129,1148544910854815913),(130,84023517582450822507331602),(141,8265100717857529208985),(143,633901773564576424795401789609),(164,633901771793495298795885068312),(214,10847144917140509089798),(221,76471679385118692879810695),(223,1040432130444902532),(230,2398355985748178935849),(233,69822218338743175975985174),(235,864791187637411865),(237,8707894634869595381927),(248,4648867771589467684908),(262,5192923331761425220952177470046368),(273,30239925592079),(285,76775645023141754001875113),(292,35737148137504),(302,1139534413736370321),(304,1085469776657350801),(307,9445872497403442348204),(327,9335160511064274591891),(350,104465886920854),(354,1148540514956067020),(377,633901773564598946090261651632),(389,138551351550132),(390,1148555906575147156),(392,972895731307806868),(403,787363113913812902760973451300),(405,140200686117036),(409,140200551833772),(412,76775866208404963610247316),(424,77380587593330981445533873),(427,9445872508949119860836),(432,314467601055266492132563820548),(437,77380587593330981377409065),(446,1031444175731146949),(449,8449626720235536687237),(462,8191327264457945718919),(466,8117526774614909689990),(469,9076883578783452749993),(480,224306412503116),(487,53332622811168),(492,131406270963909),(499,15905980557),(506,38387453479846891496267846),(508,9445818439365111021737),(509,125908847091925),(530,77379554490087314904318097),(579,999917878962077846),(582,123709488226454),(583,1148538315932745878),(594,391830761445163027),(597,8214628457660128986473914811645958),(598,132506654990502),(599,572007736318550042),(608,1884273),(620,131956831846452),(642,4649011904371877331020),(652,130857387475110),(654,1031423831812808851),(678,3726688205987186515988),(682,1040432130579177604),(690,499956189795901522),(691,544758907139085341219313827972),(697,1040456870329131143),(699,9445881510650816422063),(712,37783101318059662709833774),(714,563017030409134125),(726,9298240002965606924421),(731,572024230469156911),(744,42540468506038256780661740131931570356),(753,5192928280801093412942544173867161),(758,1966183),(765,76473450461699854371594388),(793,69826371084375),(794,69825297096763),(800,9076816018191838306482),(809,1080956828496298008),(818,4685972946511357853718),(828,1153061708313116862),(829,9298239938638539014164),(844,213856219611140),(845,53332018872340),(846,216055242866692),(847,218254266122244),(848,1153027620096827559),(849,213858904293420),(850,222652312633348),(851,224851335888900),(852,9224412492627606724791),(854,3210116305033042796564),(855,3186967),(857,53332622876737),(858,4095636601008636354566),(860,3252517),(862,3350821),(863,3186983),(864,30829748429675369062522886),(865,30829305680793252013326340),(866,2361467000100808409132),(867,47832447107091),(868,217707194990636),(869,222657145061452),(870,222105241501740),(871,224854020571180),(873,3187007),(878,3350847),(879,1040435979809554582),(881,3219781),(882,3689754181594427990020),(883,3318085),(885,3763541157889266212870),(886,3285319),(887,77380587588826833874542796),(889,3318097),(890,217709342736460),(891,3318111),(892,9664471073),(893,4132476041012858945552),(894,391830761445163015),(895,563017029469773901),(896,140202833862860),(897,1085494518890045575),(900,2990417),(902,201766424133708),(903,12064675088394053337134),(904,117111210000518),(906,33854018585804027250196524),(907,1139534415078260870),(908,1148538315999994054),(909,18135842856281025699545094),(912,126459139260440),(944,1031448573777354885),(945,1040457422299537541),(950,15436906664),(952,30830818381368988665061396),(959,8522967772538641768473),(960,126459139489844),(1001,76473081517835373134643368),(1010,463924093772251215),(1011,131956831862838),(1012,382835107532316694),(1013,1107989974220185750),(1014,69827377741886),(1015,51682885672982),(1016,563009333223923780),(1017,69825297276990),(1018,77077323026176458423279776),(1019,382838957635182617),(1020,382838957366747161),(1021,9408812373322977894598),(1022,172880058922299996417120099891054009958404),(1023,1108016365720461478),(1024,633901773527669423100053332147),(1025,391843406298685460),(1026,1153061708313116883),(1027,12483518613),(1028,572017629976780822),(1029,51682885394454),(1030,34088551882774),(1031,1153061709319864540),(1032,50583374045204),(1033,9408839395470833500310),(1034,69827377725500),(1035,972894631594459269),(1036,972894631594729605),(1037,32989040255001),(1038,8744567407048492089396),(1039,8744711522236567945300),(1040,9408979008708415070396),(1041,8117540287063797440665),(1042,633891797232867035849656401960),(1043,192970331111500),(1044,106113677860960),(1045,9408979020804250853545),(1046,1148557009375428796),(1047,1148557007965921461),(1048,119307280056406),(1049,571992889958408224),(1050,1139543212245663940),(1051,977386682524008512),(1052,68311392817365298125914152),(1053,1108012517094514854),(1054,1040450275608510614),(1055,69827377872990),(1056,30240126828564),(1057,572017632124526614),(1058,118210855846020),(1059,572010484829126688),(1060,53332018757652),(1061,990910679573217485),(1062,125354526449688),(1063,869296994006646920),(1064,69827377872958),(1065,1153061709319864508),(1066,1031448024155627655),(1067,977381184965869622),(1068,572025878461554743),(1069,1148557008301686972),(1070,126459139850336),(1071,846776247426293908),(1072,135802303979668),(1073,3172948079714691497988),(1074,106115355779241),(1075,990910679573176468),(1076,1139532216391082190),(1077,9445818456959310102681),(1078,9445872508951536042172),(1079,3320765255823988736044),(1080,1148550412171165868),(1081,968374537145360519),(1082,117110606307475),(1083,554643080323162441116197126169),(1084,1107986125593690175),(1085,9445872513898734166197),(1086,990910129817165977),(1087,1148522370866495638),(1088,8892344046363901894791),(1089,9408879913571680878758),(1090,139103053717710),(1091,8523265057398753271955),(1092,9408978994412616229012),(1093,9445872497403912134830),(1094,118761014739080),(1095,105015844151461),(1096,9445872508950931939516),(1097,131956697399320),(1098,571992890495336480),(1099,100617327526020),(1100,855784546259771542),(1101,9297843613625530097688),(1102,7895931627206777421888),(1103,1085473624411111560),(1104,9335178524913900683425),(1105,69825498669118),(1106,9445872508952140095696),(1107,116010759012502),(1108,1139534415481462938),(1109,77380587521269540660576461),(1110,9445872508952140095664),(1111,1148518522441482390),(1112,46733808001044),(1113,127005405552775),(1114,1144045712428294318),(1115,1040432130579153028),(1116,77379554463061318557016224),(1117,869294245496037512),(1118,9408924951217222000800),(1119,9445872508950126370985),(1120,4685909891719199383574),(1121,1085493419378909320),(1122,118207768879236),(1123,968374537145335958),(1124,100615582834820),(1125,1085473624411127944),(1126,141304224293032),(1127,69827377766453),(1128,454896551270359060),(1129,9076816019291618558130),(1130,65289225819766613115871252),(1131,972865490711134353),(1132,571992890495352870),(1133,972861641278545941),(1134,125909249728676),(1135,45633759518740),(1136,33854018585810625662386222),(1137,1148557008704340161),(1138,9445881522749001547998),(1139,28715308994614063085436932),(1140,2140029502323630850052),(1141,9298240007366002417800),(1142,139100905971886),(1143,32989040255012),(1144,9445818439364641202336),(1145,572010484829143110),(1146,792726454156796037),(1147,139103590695117),(1148,34088551882790),(1149,8523220012053610373207),(1150,100617327853740),(1151,8032641370782863038724689525047302),(1152,69827377856604),(1153,571992890495377446),(1154,9335160511064878760114),(1155,8117540287062857785477),(1156,8855464076159572877366),(1157,77380144857956366622785709),(1158,1153054011731607725),(1159,77380550699847784177729740),(1160,140204578291884),(1161,4685909891719534927897),(1162,97311141625888),(1163,633898146602046584692788396064),(1164,67626139820052),(1165,414377898519330836),(1166,77380550699847784177467564),(1167,563000535318700052),(1168,83015275585556),(1169,7969961813278951940243),(1170,8892362091552226476165),(1171,81919790981188),(1172,103366375415972),(1173,69823804956922690162450582),(1174,1040433780048076967),(1175,382836208453320729),(1176,222105711386670),(1177,4612100396326712680473),(1178,563009333223923732),(1179,106115557138606),(1180,68725651431484),(1181,563000536661000252),(1182,75318694191124),(1183,99517749108884),(1184,382835108740366361),(1185,1139536611954204808),(1186,292763115857379348),(1187,69825297104947),(1188,53332622876704),(1189,53332622934041),(1190,572010484829167686),(1191,8522967772538641825847),(1192,122602056810528),(1193,121509256011858),(1194,247720521641435143),(1195,9224227824150620070042),(1196,81915763957782),(1197,9445881522749001547966),(1198,30240126844950),(1199,391851654179504150),(1200,1031448573777313925),(1201,563017031214735452),(1202,238708374114467845),(1203,68725651243059),(1204,563000534983155732),(1205,609121813218970453612662358036),(1206,9371909852130196578344),(1207,9224480046622218576019),(1208,53332153114644),(1209,1764713253186938012756388855562244),(1210,68915524037109542349537449),(1211,999917329071923353),(1212,563017031214342189),(1213,4649007398023202455628),(1214,1013402835629580436),(1215,67626274054214),(1216,125352715100269),(1217,88515048620092),(1218,68725315903508),(1219,1148550411634450625),(1220,968391031027835033),(1221,9445602264933125587089),(1222,954846694020915332),(1223,1153060604975915181),(1224,68725181661204),(1225,139650863194285),(1226,1108012517295841446),(1227,106115691372716),(1228,117657945956485),(1229,77380587633869427754893521),(1230,74357239914028594649227462),(1231,127008694296791),(1232,972895730301067411),(1233,77077322904565522776719508),(1234,9408965501208202059959),(1235,69827377668161),(1236,1026924081684324520),(1237,9076694401208206639236),(1238,9372026980360896454806),(1239,38387490413869084560539692),(1240,1153061709319733421),(1241,127006948868228),(1242,972869339471618183),(1243,7969808689242353901701),(1244,1148550409084117152),(1245,9445746396616225038496),(1246,9445872500154570481824),(1247,572025879736918076),(1248,609136323133165828765366542398),(1249,423386197420032007),(1250,1139543209829392544),(1251,1040435979809603759),(1252,121504558719036),(1253,5132068667752713950691749931401348),(1254,9445872482560169549984),(1255,1148524020133937318),(1256,609134509597110200597730304150),(1257,103366240837765),(1258,534852968419571580972435554436),(1259,9445872513900143747260),(1260,1108012517093875847),(1261,9335065917328211574932),(1262,7969952822025031950489),(1263,124807187701924),(1264,124806717800596),(1265,35737685065760),(1266,77380661420849018577494191),(1267,1153054011731746992),(1268,130303671771268),(1269,8302021240249378193558),(1270,9408852906269715513494),(1271,1031445275242807444),(1272,16107995177),(1273,1040432131183132807),(1274,77380587570812985120686244),(1275,1031423832416747653),(1276,1108016912255041711),(1277,9445881522744773222548),(1278,1107986125795221654),(1279,1040435979809628310),(1280,109407715909714),(1281,1040450275138142343),(1282,9408852906269715611798),(1283,8523220013702877814871),(1284,69827377725505),(1285,1148524020133961878),(1286,1148550411634352305),(1287,68010194880076613185478804),(1288,972894629648466067),(1289,1085491219751551112),(1290,9335065929974743187604),(1291,132506520928461),(1292,139101174472878),(1293,68725181661237),(1294,138551150149807),(1295,68725181653069),(1296,1108016365720871110),(1297,7969952822021810364549),(1298,8892371098751481217159),(1299,1135007166018068534),(1300,77380661402831873436532908),(1301,1135033556780195901),(1302,1040455772025577638),(1303,436884902144081945),(1304,8522967772538641850423),(1305,9408979020801700700329),(1306,4685909895568966672416),(1307,77380587633869427754893516),(1308,8412688191692588884104),(1309,32989040254996),(1310,8449424030210194456708),(1311,1148518522240204950),(1312,117108257235078),(1313,1137456434190005660549595778869261667550773252),(1314,77380661434346623454322867),(1315,7969817686545534091396),(1316,959367338091946117),(1317,824258248953725061),(1318,131956697628724),(1319,139654084722814),(1320,131956697645110),(1321,138554573095036),(1322,131956697890900),(1323,51683154124822),(1324,7785350250756039655556),(1325,77380144799411771899838671),(1326,1139537711398584407),(1327,631425893449098665299034153170),(1328,51682885427219),(1329,98410451886102),(1330,103908211294240),(1331,103366241173637),(1332,77380587534764394274947232),(1333,382828510462550033),(1334,1080994217999442085),(1335,77380587620352029118341288),(1336,382843355748802580),(1337,9334908288592877379738),(1338,77380587534779238151790760),(1339,1787959290313760772),(1340,869291495843684413),(1341,1837530776884428881),(1342,69820151992636554038665266),(1343,9261373529272213880982),(1344,22542136057861),(1345,3173083187703512612868),(1346,212944427136656475319624056836),(1347,490942942623146004),(1348,571987392802971689),(1349,34088551653395),(1350,88520819679252),(1351,53332421550148),(1352,69825498669088),(1353,572010485097603104),(1354,1153060608666992766),(1355,9445881522747390746814),(1356,106115690905654),(1357,1080994217999442092),(1358,391851654649405465),(1359,105559626096665),(1360,1040432130579177619),(1361,8707903660211597377704),(1362,117110136283270),(1363,7969930302377627287687),(1364,65894427099298018381332615),(1365,9445881522749269713084),(1366,1148536666665402575),(1367,1139529467276443853),(1368,222652782518278),(1369,69822679752751),(1370,391843407506776071),(1371,9408979023552426025150),(1372,9335137992516583030937),(1373,14646962519995230396420),(1374,563003285440167968),(1375,4648867771589669011500),(1376,120960709206164),(1377,68725651284027),(1378,8389361723),(1379,247606143699950350403966746630),(1380,69827176046639),(1381,76775866424604137023193254),(1382,69825296998447),(1383,1148557009039663292),(1384,77380661434357068881952944),(1385,127008492937429),(1386,119861197504711),(1387,103366375415956),(1388,1108007568553975958),(1389,9408979023553701462238),(1390,124807321936022),(1391,9408979020803647135934),(1392,9408924967160811806901),(1393,118209782145156),(1394,2398355982998862823446),(1395,68725651152941),(1396,382828510462550021),(1397,1139516820879220884),(1398,9445881516150924902576),(1399,1139516820879220900),(1400,1153054011261837488),(1401,27203708975691972105781252),(1402,69825297080375),(1403,69825297129531),(1404,1157565308946219072),(1405,1157494381789184064),(1406,9445881516150925017278),(1407,130857387729111),(1408,1148550411634622679),(1409,103908211408928),(1410,572024229395554336),(1411,572025876515348512),(1412,108312969494662),(1413,76473450488747290592059524),(1414,631425591586592153365460287678),(1415,127008023158934),(1416,9335137992515241042073),(1417,968378385771700374),(1418,132504104681649),(1419,77379554481081215765545120),(1420,76170591758970140204089492),(1421,9445872482559699771552),(1422,1148557006153785504),(1423,15436906537),(1424,33853944789827131569438764),(1425,1867817),(1426,563003286044188704),(1427,68725584339004),(1428,1148550411634647206),(1429,8117540287063797211283),(1430,571992890025566240),(1431,1085494518957400239),(1432,633901773564472824409638756528),(1433,9408947493957323702462),(1434,972895731106373767),(1435,9408979020803646873781),(1436,50583642480708),(1437,9408947495606255362220),(1438,563017030409265229),(1439,77380587633869978248642737),(1440,1040450275608494216),(1441,9445872508951535780027),(1442,9076883578782177681577),(1443,609133602681357536392912240786),(1444,68725987065888),(1445,8523287566048020906046),(1446,121502545199136),(1447,563003284902903825),(1448,138000857333908),(1449,8523395679381877997718),(1450,9297978721614351212598),(1451,118211795656837),(1452,972891882479747205),(1453,68726725247067),(1454,1040453574210543766),(1455,68916741666348989961797764),(1456,8412688191692588777604),(1457,74357461319984127709347974),(1458,1085486270740832391),(1459,72543814291113554859917448),(1460,118761216065669),(1461,8412688191693260423366),(1462,7969952822025031950483),(1463,633902378359595187678180262094),(1464,633902378470248625024578281678),(1465,7969930297429825085575),(1466,999917878961954951),(1467,8523395679932774531204),(1468,9408974517204422500559),(1469,9445881522748665798861),(1470,972865490711117959),(1471,1144046262788169902),(1472,33853944789819434383802372),(1473,2271899776764091374508365482336317),(1474,463906499438460975),(1475,463901001544548359),(1476,2089231806845254059076751080964100),(1477,292766964148019217),(1478,9076653868811560542377),(1479,563017029805056045),(1480,563017030878896181),(1481,123709890928846),(1482,33853944789819433645621292),(1483,571992890830938144),(1484,9445746397715736682656),(1485,1035950524204638342),(1486,348491518001450540941942293827955824132232),(1487,84122438541444),(1488,972877036053012613),(1489,9445881522748464226476),(1490,9335178533710866424028),(1491,9113718510237695410329),(1492,9445872513900143747292),(1493,9445818459157528420528),(1494,74357129233564152391721113),(1495,16107995304),(1496,9408979023553701093557),(1497,9335137994715808047252),(1498,1153061708514320560),(1499,122606351818844),(1500,3689691126247949647876),(1501,1139531116745236676),(1502,8412530547011919970436),(1503,88517196365916),(1504,103912372674652),(1505,1085493419445756077),(1506,572025878663045180),(1507,129757876101284),(1508,9076770979996407218326),(1509,74357424264358147099312296),(1510,571997214891512016748615450756),(1511,572019281391935567),(1512,391843407708028953),(1513,1031448024491663570),(1514,68010194880081561658917012),(1515,1035925232349929606),(1516,69520245214845237038596230),(1517,9445872506202488479932),(1518,1153054011597529264),(1519,563000535318634528),(1520,9445818456959444320409),(1521,9445818456959444770976),(1522,391858252256043033),(1523,9224480049372071608498),(1524,990910679573217413),(1525,887312492832915590),(1526,29139205824534),(1527,53329870921750),(1528,436884899660742676),(1529,53332018757657),(1530,42540468506036744737866945662152007733),(1531,9445881516150320775343),(1532,8302025742199402438809),(1533,9445818456959444811991),(1534,1108018014988288207),(1535,140203236540623),(1536,9445881521099398504670),(1537,130857387704535),(1538,9445881514501254799550),(1539,9445881516150522241214),(1540,35737685082132),(1541,53332018733109),(1542,46733606707253),(1543,8523368657784919343254),(1544,8449559153044570308740),(1545,968366838886088852),(1546,1031427680908943508),(1547,1031443076219551892),(1548,76473450434696951191093424),(1549,1148557008569901247),(1550,68723033915417),(1551,127008962683044),(1552,129757741752484),(1553,4685909894469454929945),(1554,972894631594926228),(1555,9076798002144061571207),(1556,4612068860133533720601),(1557,1139543212245663908),(1558,9076770979996205637767),(1559,4686035998007800373303),(1560,81917643235378),(1561,35737819324436),(1562,139102651064525),(1563,1040450274332835975),(1564,1130525566757953671),(1565,76472860125378542650794137),(1566,68723839320089),(1567,1031443076219043987),(1568,9445818463005819019433),(1569,139653413634174),(1570,436871705521192977),(1571,1031445275242569881),(1572,968373436022988947),(1573,35738154827793),(1574,77380144857966262831538351),(1575,8302007728900203028615),(1576,1085493419378417797),(1577,127008962543780),(1578,571992890830938160),(1579,1153061706366836926),(1580,74357129233564152391417988),(1581,1153060608667254995),(1582,9445872495206566863053),(1583,7969930297429825101957),(1584,130857387614374),(1585,571992890495377430),(1586,562985691106394148),(1587,127008022667411),(1588,1108012517094137991),(1589,129757876101316),(1590,129757876101333),(1591,1085493418707820751),(1592,129757741613093),(1593,9445818463005751771311),(1594,1040450275138723976),(1595,53330676531260),(1596,8228220748206714683528),(1597,65289927291495658212761735),(1598,633902378027517763353822347440),(1599,127004935749767),(1600,563003285440184388),(1601,9076798003793396162710),(1603,9408979012007084171447),(1604,1085491219751534728),(1605,35738289086496),(1606,1040432130579267720),(1607,125908376821907),(1608,972865490711134343),(1609,972878135564640391),(1610,1148557009375502556),(1611,1148524020133838998),(1612,972891881876037785),(1613,9335065929974743187652),(1614,1148557009039925461),(1615,1040432131183288470),(1616,959366238378950809),(1617,1148550411231551657),(1618,98410317651988),(1619,1144037465621381325),(1620,97311141642300),(1621,9335011874132817518745),(1623,100617461989524),(1625,9335092938926110187689),(1626,1031424932129874068),(1627,562985691710398496),(1628,8744783630414852522182),(1629,423386197419933718),(1630,99516071190662),(1631,1144046262788145329),(1634,1040435979809603750),(1636,8818579613909079687364),(1637,125359158239381),(1638,1148548762367180998),(1640,38386715538020300621275180),(1641,8707894651362471149736),(1642,9445872508950931800238),(1643,79171347292193),(1644,83569393803297),(1646,563003285440069692),(1647,15101280465),(1649,1884261),(1650,959359640101134484),(1651,1108017464158240809),(1652,8302034750497363517593),(1653,1013428677710069965),(1655,563000534513369133),(1656,391858251249369095),(1658,9076667382909313130665),(1659,68725987065921),(1660,9408852905718818726041),(1662,35735805804564),(1664,68725315903513),(1665,631425892489710327135999434904),(1666,959382181498790021),(1667,1148550411634647255),(1668,9335065929424987136153),(1669,116010624778388),(1670,1884388),(1671,125908511531156),(1672,1148557009375518910),(1673,815248301188522150),(1674,1040429932092973222),(1675,572025879535558743),(1676,563003285574426644),(1678,959372835650085017),(1679,1031430430090764457),(1680,13745237663752),(1681,792728653515522181),(1682,1107989974488637606),(1683,1153027620231053373),(1684,77078356160951919358492861),(1685,9445746396616225054880),(1686,572010485164728352),(1687,9445818456959310536864),(1688,4685909891720273322016),(1689,114905475432480),(1690,436884902009765913),(1691,77380624486822979638263982),(1692,1139543211977056432),(1693,1040449725516685462),(1694,77380144799411771630887057),(1695,454893802491289620),(1696,9334921796642577686697),(1697,1148524020133937302),(1698,454892702778163205),(1699,9408979023553500029150),(1700,1153060606586691772),(1702,391843405828882440),(1703,9408979012556504359090),(1704,9445872508950931742893),(1705,139103322218702),(1706,9445818456959444811989),(1707,9408924968811555397777),(1708,423386199231766547),(1709,824251651548455047),(1710,1153054011597119655),(1711,31133160660864922755940356),(1712,423386197419933721),(1713,8301994206003068993669),(1714,1139534415213011140),(1715,8818336396986193051784),(1716,132505782591692),(1717,139652338819167),(1718,139646366089276),(1719,138544975429664),(1720,58337607564899076342235230),(1721,1144031959606591520),(1722,999917878961823879),(1723,999917878961578119),(1725,3763487110841554223108),(1726,38386900045993434027507756),(1727,1022438075987951764),(1728,824255500174696583),(1729,126459139506230),(1730,7896165820435117408342),(1731,1085498366040055973),(1734,14905261978522136944672),(1735,9445818463005819134127),(1736,572013781216305199),(1737,999917878961954963),(1738,1139543212245655728),(1739,77380587570810235804811452),(1740,92918531563654),(1741,96768366002309),(1742,1153060608667254963),(1743,999917325045055623),(1744,968389931113570457),(1745,105565801316527),(1746,1783478785128718412),(1747,7423676388582859890083266424193084),(1748,15089828512194930057237),(1749,8389304373),(1750,1031424932129742981),(1751,9408965508355497320620),(1752,1139534415213011077),(1753,120960574496901),(1754,8117540287063663362181),(1755,1022421581635739802),(1756,391847256133115929),(1758,563003285440184340),(1759,572025878663061566),(1760,7969952809929397239961),(1761,1108016365720846471),(1762,9076766458802244731033),(1763,972865490711109768),(1764,314473646016419480950440149036),(1765,382835107062530056),(1766,562982392705753108),(1767,7969952794534355206277),(1768,77379554481080115716956305),(1769,9445881521099197178046),(1770,391843405828792327),(1771,549493036447842323),(1772,81917643251765),(1774,959350843269759108),(1775,968391028141875336),(1776,7969961814378463568008),(1777,4685909891719199383577),(1779,8191327264456335212694),(1781,121501739794500),(1782,1107989974220185766),(1783,968388282382753937),(1785,436884902143983641),(1786,68726725238869),(1787,135802303979684),(1789,4612122914324849532953),(1790,69827377856572),(1792,382843355748802585),(1793,17114986961677228093904426061900455940),(1794,17531453733450004876681220),(1795,810742502202318997),(1796,247715573369307155),(1797,549493033964593171),(1798,68723436593188),(1799,572024229798355023),(1801,8302034753247283642528),(1802,143617668984422448746939432964),(1803,423386199433338905),(1804,68726724976693),(1805,108307734503444),(1806,1819524072808636460),(1807,1062975419496824969),(1808,725148265993715797),(1809,14647106637931078631428),(1810,7969952790685863182469),(1811,972886384317628497),(1812,91813382119477),(1813,14647097629632178044934),(1814,391835709247488007),(1815,14905541204448014311456),(1817,9408979023552627589310),(1818,463918595878346759),(1819,572025878461669447),(1820,572025877991931983),(1822,76472380379407893694447762),(1823,184661330094096391),(1824,14462814842529937571886),(1825,76472970819353782246613160),(1827,68726725025851),(1830,314473646016437503046470606892),(1831,6752310062980900307046),(1832,35737684967444),(1833,76473819464168312483012780),(1836,77380587521267341637304480),(1837,1085491219751551172),(1838,22541666254865),(1839,1148541615004565708),(1840,9076838540037124972679),(1841,9076667379610442629270),(1843,1085491218543575193),(1844,1148550411634647238),(1845,1139543212245418148),(1846,382836208453361669),(1847,68726725247027),(1848,4612172457768839995430),(1850,1035927981732978822),(1851,633901773564567414845756317716),(1852,9408979020804116955332),(1853,53330676514864),(1854,1157564208629153856),(1856,9445881521099398504638),(1857,9445881521098123124919),(1858,1319609671501783044),(1861,76473007717332334281031812),(1863,1148557007965921332),(1864,68725181661252),(1865,138546988810332),(1866,16912195669),(1867,106113677393944),(1868,8892344059559316725920),(1869,1819489987813892140),(1870,68726724984883),(1871,1157565304919687264),(1872,391858251249393671),(1873,563009333223759925),(1874,1085491218409136281),(1876,1134990677303271445),(1880,7121294493398921978023),(1881,98966247743509),(1882,77078356030321141080203417),(1883,1085493419445690537),(1884,1085493417432424617),(1885,9445881516150320717996),(1886,572010484829167648),(1888,77077913330979720920457388),(1890,67623992074276),(1892,1819489987679658030),(1893,292756517445337105),(1894,563000534983155748),(1895,37782953708079374922121269),(1896,1085491218543354009),(1897,1139541013222342862),(1898,19647295310230786880356356),(1899,8412399899736201928725),(1901,132502493905041),(1904,77078097622773475076047017),(1905,1013402835159793812),(1906,132503634845865),(1907,864796144500637868),(1908,1031427681043259561),(1909,53332622934081),(1910,633902378470275643323539177662),(1911,76473450488728050480898217),(1912,77380661380312225092722871),(1913,76167972019532010070442038),(1915,1148544913941913775),(1916,1148518522239320087),(1917,3136266277794537988117),(1919,270245118056177705),(1920,1040432131384615062),(1921,508942495712141344),(1922,9372053975570247237780),(1923,1040435979809603753),(1925,42540184495352216104079571086353113257),(1926,1031430429688012936),(1927,1013410532210974855),(1929,761192459464155270),(1930,626455393059973521956687487112),(1931,1157557610485874752),(1932,572024227247915055),(1934,9445872508951536042180),(1935,633891798266001797567702925336),(1936,76472970819352132979171496),(1937,722987209224346665920328048644),(1938,722987208043732520057752944644),(1939,9334921801040758481065),(1940,954863736451145863),(1941,69521130771166710578872454),(1943,77380144848943670346776751),(1945,1153060608197492941),(1946,382843355815747604),(1947,9445818447612588982447),(1948,126458870956128),(1949,29319956398883712532529156),(1950,1035937327917416615),(1951,5192925808548198156435245766475990),(1953,12483657775),(1954,68916594074382001775902852),(1955,1153054009650970799),(1956,132506520756388),(1957,1139543212379906212),(1958,1008928926910283980),(1959,633902378470176563582182523068),(1960,1112515014659842217),(1962,129757741392005),(1963,3136216737647807332357),(1964,135805055565988),(1965,8486322021958314688646),(1966,37782363340203724858834988),(1967,4648867771589668995111),(1969,1153054011597365424),(1970,5192893614550836907584111668412592),(1971,255033179546521786635035754500),(1972,76775645023141753464889494),(1973,936862535100989575),(1974,722987208486467894123423760388),(1975,9335137994716412084388),(1976,1085491219885859022),(1977,132506252427473),(1978,270245116042616837),(1981,633902378470293669817414828225),(1982,1139540463332327612),(1983,238718270792957957),(1984,103907405889556),(1985,5192905994554511962466671706652840),(1986,7674737355143680040982),(1987,454910297111830548),(1988,9408979020804653899959),(1989,725127372453650452),(1990,1139536062601142440),(1991,9408879935012359037100),(1994,9076883578784057082060),(1995,9445881522748665946305),(1996,125909249466501),(1998,1035911484024725525),(1999,9445602264933595472041),(2001,9445872508951535820988),(2002,9335137995816191828137),(2003,76473450245527072257769608),(2004,1139541012484047021),(2005,1867944),(2006,1376369),(2007,1966248),(2008,1139510223205376148),(2010,1040435980078080166),(2011,131956831748198),(2012,8523265059048020844697),(2013,127008962322565),(2014,100061396803607),(2015,139654083887145),(2017,16107503719),(2018,247613700556247612757293187076),(2019,131956697989216),(2020,139653413142654),(2021,9335092958717990576297),(2022,1867889),(2023,1966308),(2026,9408979020804116873397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725234,get4 s2725234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d645fa85810e91 0x34a44104bf58e9e 0x2a643a686231dda 0x2086331852108ea) (w 0x145a456c8ad1b05 0x19e4271865718fa 0x1d3c5fa882098fb 0x2fd47cb874e97eb)) (q (w 0x32b603e88ca990b 0x17d2551c5991545 0x200a213c72d084e 0x28ec410480382b6) (w 0x18341d684710172 0x171c6948c7d0bee 0x148423a8a190656 0xf221d6c30505b2))) (q (q (w 0x2c541d64821976a 0x9cc0ba43ad85fa 0xcac568835f1963 0x14841d68acf0b42) (w 0x1d2a1d6c4a10eb6 0x32543c04ad18606 0x7e419585c718fa 0xc0c18282fd162a)) (q (w 0x15f43a44c7d9f2e 0x1d2c3ac87571466 0x148463e89d71f2e 0xa8a519c63708ea) (w 0x7d419d4c7d8316 0xcac6944cc183e6 0xb3430e4cc3860a 0x32544d885490612)))) (q (q (q (w 0x344477684e30892 0x82c2fa43098c6e 0xba43c54cc78b42 0x138c184865c999f) (w 0x331a184c6371dda 0x7d419b4cc787fe 0x18144794cdb83e6 0x33b630889d699c3)) (q (w 0xdf2679c0c917e1 0x33ee5d48f1d0c72 0x11ca67fc4e30791 0x18dc4078a3707c2) (w 0x346e0b78ab8901f 0x34a623880b91ced 0x3cba6a5c4090be9 0xbf617e8a19162a))) (q (q (w 0x188c5d18cc711c9 0x142c6004cc78b8a 0x285430d8bd49af3 0x286466a4bd589ce) (w 0x9bc20f8b3099ab 0x9bc6398a189663 0x7cc137897498e7 0xdc4380875e92eb)) (q (w 0x36262738d551d4a 0x36243a38b7b1cbd 0x326c4c4e71aaa 0x112423680dd1102) (w 0x12746d9851f0342 0x144477386789b17 0x139c42d85c51362 0x96c79b4dbb8ebe))))) (q (q (q (q (w 0x36ec6a8842304ce 0x12845574dbb89ce 0x376e1818f50955f 0x1fd624f816f0fe9) (w 0x139c24f80e5101d 0x127c72f8c3a9bcb 0x30ee64e85a509ce 0x150c79f8c5d0791)) (q (w 0x3276273849f02de 0x34ae24f816f1a55 0x139c3fa8c3b1335 0x9dc0f047f58c6e) (w 0x368c0d085d10372 0x4cc306800d02da 0x297c2a180e301ba 0x26c442d849f101e))) (q (q (w 0x21fc27386371336 0x203c2a1812d1dce 0x216c24f8de51002 0x139c31b899b1362) (w 0x9de20e85388267 0x32722e8c0a901d1 0x2f6a400c4e71a56 0x18541818c7d0b56)) (q (w 0x14e2407c4e7146e 0x286242dc49d0852 0x316c64d49b1835e 0x28de273837d1da6) (w 0x333a61dcd5104cd 0xb6442985a11746 0x316e4988d8c9747 0xd1a269c4d30a55)))) (q (q (q (w 0x316e62d83190486 0x34c454886cb1c5d 0x2bdc0b083cf0a52 0x1643534c9b89f6) (w 0x129437e83c10df6 0xf3c54880c90256 0x1de237ec4fb0a52 0x1d3a64ec75f1466)) (q (w 0x1d7c667c2911466 0xfcc387838c9aa3 0xabc479856b044a 0x4043f9866d128e) (w 0x40627d88c10636 0x1bec43782ed1715 0x14a41e78a911a62 0xeb2387c4fb15ee))) (q (q (w 0x2fd43a788c18bae 0x1d7c2cc88531546 0x2212548cd51193a 0xd442fa42fd85fa) (w 0x275c31586670b62 0x1d3c27d859905fa 0xc141818cd285fb 0x16645d4886d0c22)) (q (w 0x149420882fc95ef 0xdac57b84bf09f6 0xbf67d587491522 0xd2420882410be9) (w 0xddc694436b8a52 0x11c2548cba90c26 0x109a238c9f50542 0x17241a48241049e)))))) (q (q (q (q (q (w 0x30ec0b0847106fa 0x175c32188250f12 0x184c64a85990a96 0x21b416c8ba90c72) (w 0x16c40b0836a86fb 0x2a441be84fb0cce 0x2ea4436862b05b2 0x17143af436b8b32)) (q (w 0x90420885f50792 0x58416c83490a56 0x12fc27584e30b32 0xdf62cc8a9506d6) (w 0x12fc1be84fb1dd5 0x1d547d582fd06d6 0xdae0af871c85fb 0x1d6a1beca010765))) (q (q (w 0x324c00642fd85fa 0x1d242c382fc884f 0xddc250846a85fb 0x17263328d6088e3) (w 0xd241a2824d1d35 0xc745668df28ccb 0x19fc3ba896d0e1e 0x1c3e0b084750bae)) (q (w 0x1dd613c80f310fd 0x1d2a412c41509a5 0x13ec51a496d81ca 0x311c6d98e8a93eb) (w 0x8a42de4a0186ee 0x2a462fe87f30cce 0x3421d806706f9 0x11ec01c86ea86fb)))) (q (q (q (w 0x31b43d2403988f2 0xbf2375c68d0b32 0x1e9a466c521119a 0x1d942c385810dd6) (w 0x3eac29082fd119a 0x13d426285268dd7 0x36cc1be8470919b 0x149c29484bf0822)) (q (w 0xdf664784a106ee 0x3e12387c70f0e61 0x3eaa23bc38708ee 0xdf6375816106fa) (w 0xbf41be870f0dd5 0x326c7e4470f8a42 0x1c3c1bb85590a8e 0x148417e867f0dd6))) (q (q (w 0x27ba387cfab0b32 0xf2214fc61d053e 0x194414f8a958892 0x297447b855917fe) (w 0x18dc2a3861f183e 0x3f0c34a8fb706ee 0x148417e837d0e1e 0xa7e375833d1f56)) (q (w 0x19fc2cc8c6d1f91 0x3eac14f84fb1f5e 0x2fd214fc52105fa 0x170c66a437d9182) (w 0x149c20884bf0bee 0xdf2375c68d0a52 0x1d7c1bec68d067a 0x53c0a68a3a8e1f))))) (q (q (q (q (w 0x149c2628a7a9183 0x20dc6424a7b8a52 0x4ea57bc0030f56 0x3947d34b8b9862) (w 0x1994781893097eb 0x232409d4c318d96 0x31063468c40988f 0x1d2a636cb1d0fc1)) (q (w 0xddc64c4c858236 0x324e2cc8c41106e 0x326e1bb84a10775 0x326264ec11d0ca6) (w 0x1d3264cc3770942 0x33946e380e3084e 0x109e0aa84a100fa 0x245a07fc0ff1c45))) (q (q (w 0x19fc4eb84bf05b2 0x245e2cc8637192a 0x19fc600870f15ed 0x185c47b4d298c6e) (w 0x1b2c76486649a63 0x30c64128c308ccb 0x1a9a645c3131915 0x2bca6a8c0cd017a)) (q (w 0xf3c23f83eb098a 0x134a262c5290a4e 0x17c2628da5082e 0x2ec34f869d0d56) (w 0x4a46ea805f8022 0x3f40e58417824a 0x35ec0668770898b 0xee01d83f30ad6)))) (q (q (q (w 0x72c01d88430ebd 0x3f423f8a61053e 0xfce1bb83b48077 0xa141838ee111d9) (w 0xc4c18444d38c46 0x1aae0348d988613 0x49423f803500bd 0xc742de405f8252)) (q (w 0xfe218ec8a30c66 0x16f61818f270d1a 0x28ca319c19315dd 0xeb45ce4a3386fa) (w 0x143298c6d02d6 0x2be451987430f0a 0x15fc2b185210cc6 0x1c3c3f043ad853e))) (q (q (w 0x194e2bf85630f12 0x232c1db82391e79 0x215c456837700fa 0x9bc34685631b06) (w 0x1f46ae88ca8e1f 0x1d5c1ab85991432 0x215e346857b053e 0x31cc78f842b19fd)) (q (w 0x5242cc83771882 0x190c34688570e42 0xa7c2bd857f0ac6 0x146998c9c8293) (w 0x215e2bf85630e86 0x10ac456cbbb0791 0x1e8c6498377083e 0x215c0a48737106e))))))) (q (q (q (q (q (q (w 0x5262bd829f0006 0x1eaa1d6c3ad0ca5 0x1cdc3bc87a71a52 0x52427984fb075a) (w 0x3e5c51941498afe 0x2d3447143ad8d06 0x317462b84388ca7 0x1464c8c1b0942)) (q (w 0x194c58e816b0d06 0x194e1d6829f0a42 0x194c471ca5d0e81 0x306c3ab46538292) (w 0x187c55b875b0b06 0xeb432984f30eb2 0x1bac3ac46538292 0xa7c23a826f1ad6))) (q (q (w 0x194e0a486530eb6 0x323c1bb89b3076d 0x1bae3b184a100fa 0x1d642c1829f0eae) (w 0x194e0a488e30ca6 0x26ce331867f15ed 0x28ce2c186eb0f45 0xee4548838711e5)) (q (w 0x20dc255807d0e26 0x14a429383cf0822 0x1eac27d8a351386 0x9ec51987a71366) (w 0x194c3bc87a50f16 0xa7c001814911c6 0x13645e887e68293 0x52408e805b075a)))) (q (q (q (w 0x3f401d8cba8ca7 0x10ac67f8cfa8077 0x20747d18c4118e6 0x15ec2bf86430f02) (w 0x28d437e481d8d1a 0x1d7c40e86fd89f6 0x15fc08e805b053e 0xee27d803a903b)) (q (w 0x20743f084d90fce 0x52408e805b0afe 0x3243b846538ca6 0x72c32987950f06) (w 0x52408e805b053e 0x15ec3ab41498e9e 0x20760a489170ca7 0x17da41bc57f0eb6))) (q (q (w 0x13cc1a382411a66 0x16fc6888c010626 0x18dc0a4867f0eb2 0x13d41e58664922f) (w 0xff429483c909f2 0x3c0c20883b71776 0x128403e8c9906ee 0x1e543c180050fb2)) (q (w 0x2caa332c149053e 0xee41cc800d0896 0x1bac7e749b39b66 0x293251ac29f1387) (w 0x28d43324ab78dd6 0x20de41b88e3122e 0x158c62181011b05 0x104464c49178afe))))) (q (q (q (q (w 0x2eca51ac29f0a52 0x1e6c25082e91bb2 0x52448b8a3509f6 0x1ddc0808788922f) (w 0x245e2bf8149122e 0x28d639a81010e8d 0x245c3f084fb10ad 0x52414f857f146a)) (q (w 0x4043ee4857906e 0x29f43af41018f2a 0x12fc4d9491784f6 0x1f429485270822) (w 0x245c3cd84fb0942 0x238c41b829f0202 0x4062eb814910ae 0x1ddc3c48a310f05))) (q (q (w 0x215c41b81490202 0x245c3758a508203 0x199441b8149053e 0x2adc42b88e30202) (w 0x215c47181010cca 0x1bf43cd4101853e 0x20742eb810117a2 0x1ddc6f187888ccb)) (q (w 0x4040a4881d0cca 0x33405e8a428ccb 0x3f413d8771101a 0x33ca3bbc7950f06) (w 0x19943c2879701fa 0x47402d87770afe 0xa7c0e581490202 0x52633f8cce8203)))) (q (q (q (w 0x19960c983771cd5 0x1dde2bd829f0eae 0x1e8c181868d06ad 0xd5e2bd829f0cca) (w 0x1e92332c7770201 0x17ea3bbc7410236 0x1e1639785fb81ca 0x1994080829f0eb2)) (q (w 0x105e07e84168ccb 0x19943a684c5053d 0x2a4418e8038898b 0xf3c07d84ab0e26) (w 0x13ec611805f0a52 0x277c46e405f93ea 0x1e9c18ec1930606 0x12ae2b1857f000a))) (q (q (w 0x46c332ca330f4d 0x1cdc7e588928237 0x46e25587770236 0x12ac3d2831d0009) (w 0x1e9c4ac8888863b 0x1a445d44ab8b06 0x37c27585ab001a 0x2224417885301ce)) (q (w 0x12ac3d183030d06 0x12ac3bf8a4e8957 0xa7c08d80fd063a 0x64c60f411b8a42) (w 0x294218ec31d0957 0x40414f831d0236 0x9640bc411b898a 0x33947d881b303d2)))))) (q (q (q (q (q (w 0x224a12cc0e500fa 0x14840028259082e 0x105e19e829f0396 0x13ae3a0857f0e85) (w 0x307c2f6c5ed0eb1 0x105e14f84170326 0x105c3f384ab14a1 0xa7c08084c50236)) (q (w 0x1a3458d8cac8203 0x15ec3d1411b84de 0xec39044178f4a 0x105c1be811b1886) (w 0x35a201dc29f0f02 0x128464c8aaf1776 0x10d437c437d86ee 0x185c1be87371882))) (q (q (w 0xec2cc83770ab2 0xee0ad829f02aa 0x40401d83570eb1 0x1c3c0ad87348077) (w 0xc01d878b0f2a 0x1d3a01dc101053e 0x55414f8a5d0236 0xa7c3c2803b0202)) (q (w 0x1dfc3a6411b8076 0x47402d81490ebe 0x4040b0803b0236 0xf246988aae8077) (w 0x32645dd83b707fa 0x46e1bb84a100fa 0x1408d815b09d5 0x52601d8101053e)))) (q (q (q (w 0x29721abc03b1f9d 0x5241ab831d0dd6 0x13aa0a4c03b053e 0x270c18ec0050236) (w 0xec080814902ce 0x12ac4494357853e 0x59c18e835714ba 0xa7c080803b0292)) (q (w 0x2cc42ea85f08077 0xeb40d78a191dde 0x1f4465826f0d1a 0x46c01d829f082e) (w 0x55437e4101853e 0xeb44e287811886 0xa7c20b87210b7a 0x40608085d70076))) (q (q (w 0x265c15f89b11f45 0x182c30c874f0d1a 0x16641bb8eb90ab2 0x40601d829f0202) (w 0x2c246d98bbb10d1 0x12b46468573001a 0x2a84250807d0bf6 0x281c3d54149836e)) (q (w 0x20ac0a48a5d0b7a 0x52614f803b0202 0x1d8c7d2855514b9 0xa7c0808149063b) (w 0xc241a241018076 0x19fc311833d08ea 0x19742e288848293 0x19fc0a482d91746))))) (q (q (q (q (w 0x52619e82ad0c6e 0x36046ad82650341 0x36cc62380dd001a 0x310c27d8527097e) (w 0x40429087810292 0xab4213807d0942 0x1f45fa829f0076 0x25aa0a4c03b053e)) (q (w 0x324174812501e6 0x1e040b3803b0c46 0xc2608081490e42 0x1e0418486fd1885) (w 0x52439081670bae 0x119432e43098202 0x19fc2698d4f13f6 0x17a1abc2850c6e))) (q (q (w 0xd5c62187570af6 0x52439081670612 0xec14f81cb0a92 0x221202fc1010bae) (w 0x19fc64a8853198e 0x16c419341498b32 0x387436e85f303fa 0x1b2c2088241159a)) (q (w 0xf3c1a483450782 0xba446689f50a52 0x3942184c4fb02c2 0xc9e3a387890192) (w 0x5ec19383090e95 0x197c05c8f808613 0xc22193c6111afe 0xddc08d8e6b0292)))) (q (q (q (w 0x17c2cc81010076 0x6bc0f14149853e 0x3ba417f88ed1dca 0xa7c02f81490326) (w 0x5e4672405f8076 0x15cc76d800d01c6 0xcf42908a5d1542 0xec02f81b70202)) (q (w 0x179459f4149853e 0x7a47d38f151ca6 0x13401f89930a32 0x3c044158627001a) (w 0xc260db8285198a 0xeac5a283a708dd 0x112c06f8fa71f62 0x52452486270612))) (q (q (w 0xec02f8101067a 0xa7c02f831d053e 0x15fc3d2405f8076 0x3cc5f641018f4e) (w 0xc267ba812a8293 0x17b218ec17b064d 0xca47da435780be 0x199403e837d909e)) (q (w 0x1e8a1d3c1b71126 0x32cc1d5c7a70b06 0xa7c1d3811d00b6 0x16e02f83570076) (w 0x6340818a07149d 0x1f42b98c8d001a 0xa7c2908aa104b2 0xcf402f83570076)))))))) (q (q (q (q (q (q (q (w 0x8bc476425980b6 0x1d6a117c92903c6 0x293c42383470bbe 0xc4c117818b0206) (w 0x224c1428167198a 0x17c02d825914ba 0xa7c01d8357036e 0x1bac0c98a5c8077)) (q (w 0xd5c01d805b983e 0x17e79c803b853e 0x139c5d2861317a5 0x17e3b6859900be) (w 0x24c201dc03b0ea9 0x337c1dd41039562 0xeec02183b0845f 0x1d6402f8fc284b3))) (q (q (w 0x28641a68b8c80bf 0x200214fc61b0c1a 0x139c3478d2b0fea 0x1a9407f8b8686af) (w 0xe9e18a8e9b0d92 0xeb63458dbb1b11 0xf3e20f842b0791 0x3ee07d838b08fd)) (q (w 0x1d2a1c5c4451ab1 0x1aac11744178326 0xddc5e98bbb0896 0x194c01d84e7093a) (w 0x4ca02fc75900be 0x8be1d681338d02 0x26b21d6c32912ad 0x198c11744279192)))) (q (q (q (w 0x362a117c03b023a 0x10c47688403117e 0x1116273868b1aaa 0x119630b860d18d1) (w 0x30ea255c49d17a9 0x1a2c08f41f783ee 0x12b616c8982823f 0x13160db86271bd9)) (q (w 0x127450a84650e2d 0x297c65f88b289a7 0x11941dc8519083a 0x47c1cc81b900d2) (w 0x134c06f80e7001a 0x1c5a08fc49d09ce 0x36cc5d787031bba 0x8bc222446589ce))) (q (q (w 0x297423284751a36 0x2942117c05f0076 0x4cc33284271866 0x2e41178a4d06ae) (w 0x29746d9846509a6 0xec273805f08ea 0x14641cc8aa48267 0x170c25585f7045a)) (q (w 0x2ebc34584311876 0xec099811f09ce 0x194417e411f80be 0x156452e87d31402) (w 0x17c02d854706ee 0xe641d84133823e 0x2eec06f800d19be 0xec273849d141e))))) (q (q (q (q (w 0x16c2d381330336 0x151c60f83770ab2 0x34ea01dc05f023e 0x125c242405b8222) (w 0x242c0fc405f8a1e 0x18f431f8b2f0ade 0x16fc5068dd30c22 0x146208fc32f0d0e)) (q (w 0x3892099cb530ce2 0x39c4fb422f80e6 0xd5e266864885fb 0x109e22384910909) (w 0x32222c5c11441 0x237c22c446596d2 0x134e0d28e148957 0x1f52294c58b1721))) (q (q (w 0x15563e687b71186 0x2aea2b9c3d50b2d 0x9ec05e80cd09a6 0x15bc02781c08bbf) (w 0x1a045b845e58ae2 0x2c416781408bf7 0x2f4c4cd40b18cba 0x112427086390862)) (q (w 0x1946532865c8283 0xcf429c843302e5 0x4ea329c4e10a7a 0xea432e82cf100e) (w 0x18e445480b1090e 0x19421d4c4e10a72 0x194c1d487c104a6 0xc29e81550c72)))) (q (q (q (w 0x94e27085390862 0x14f429083a91139 0xc3a9465189c2 0x1d34420874a8ca7) (w 0xe8c4cd855d02f6 0x121c759860b0c52 0x5cc058887b0912 0x14e421984310a7a)) (q (w 0x194c22688a90163 0xc31c82530ca2 0x2c4391425389c2 0xea429c84330006) (w 0x94c391844d1152 0x138429c86390866 0xba453840b18006 0x5043a8425381ae))) (q (q (w 0x1e7401d879e8283 0x14e405881408753 0xec3a840b189c2 0x1d3c0b1871e8283) (w 0x194602782c68867 0x1a3c28484970161 0x50600181408ccb 0x1d4a338c50b1d05)) (q (w 0x29a2332c1410cca 0x25d466a46ab939a 0x1b76273868f0b7a 0x272a375c86506b9) (w 0xafc15e86090152 0xd741a882750d42 0xc0c3478199132e 0x2bac5778029050a)))))) (q (q (q (q (q (w 0x364c71e427584ba 0x3c84273852d0f5a 0x1a3c13a86ab1c86 0x16143d842758282) (w 0x7cc0e28b0f0ece 0x18a40898e630586 0x1ef2355c28d0016 0x1aac37ec7690b0a)) (q (w 0xe3c24246ab8282 0x36c40748a148e07 0x1bf4387c4470922 0x9d40a086ab0ea2) (w 0x9de286827684eb 0x28dc2868d9318b1 0x18a422384911b62 0x1a3c33287530d57))) (q (q (w 0x9d60a082750ea2 0xd3450c81491131 0x1a3c4e681550e27 0x1baa319c6330efa) (w 0x19742d3863b132e 0x1aac39d863317b6 0x9d40a086650d1e 0x52464f45a789ce)) (q (w 0xc4c33485b30f7e 0x18ac31d886506ba 0x340c32e87c50c2a 0x1a3c4e6815509ce) (w 0x169c13a86dd0f82 0x1df438981410e76 0x1a3c4e681550e76 0x99a0a4c14104ea)))) (q (q (q (w 0xc0c6a08f271f3e 0x139c13a868f0292 0x16f46a4880e8293 0xf22133c68f0606) (w 0xb04286834d1a92 0x1c3c14681131b26 0x12446b28267139a 0x1a3c2d381490c52)) (q (w 0x29520a4c2750cca 0x1a3c6a483c91662 0x2dd46cc42678cca 0x364c20e838f0766) (w 0x15fc3d945a78a1a 0xd7412b888a8b67 0x354c33085a9132e 0x99c24b85a70792))) (q (q (w 0x1982133c68f0cca 0x16a61e48d530b4a 0xdec5ba8d930019 0x16a428684970b4e) (w 0x99e347866504ce 0x28640d78ca5057d 0x32413382d9069a 0x1a3c4e686290ef6)) (q (w 0x38f40898e6284cf 0x99c2d3c2851a82 0x5243d687390c52 0x169a0a4c14104ea) (w 0xca40a242678c52 0x113c08982c1016e 0x198213ac629051a 0x1234244852d1f52))))) (q (q (q (q (w 0x27343148665092e 0x24f40f544898d1e 0xd3c2448a59031a 0x18a41608e63069a) (w 0x9d406589cd02aa 0x2862244c6650d1e 0x19722d3c34d1132 0x186c2d388a113a2)) (q (w 0x273431484890c2a 0xadc37544898d1e 0xb5c43242b78516 0x14c09145a986ba) (w 0x18ce10881e10247 0x16a44cb834f0576 0x50c4e681550cb6 0x1a3c15b80f30cca))) (q (q (w 0x63400e8216856f 0x198200ec64d001a 0x265c15d801d0c66 0xadc31d886506ba) (w 0x1a3c06589cd02aa 0x199413a811501e6 0x101411f401d8912 0x14cc24283c9080e)) (q (w 0xf2210bc4e90a5a 0x14e415bc3fd07ba 0x20ec2e743dd890a 0x22c1e4823f0b3e) (w 0x125c10b83dd0a1a 0xafc30c82171b3a 0xd5450c829f035e 0x122408a801d069a)))) (q (q (q (w 0x273412e826701da 0x52422986650d1e 0x29ca00ecc870c52 0x85e1a7886506aa) (w 0x9766cd81b709d5 0x228432e85331bcd 0x21cc0da85a70c2a 0xa7e34789cd022a)) (q (w 0xf2424384050be9 0x13a429685330a6a 0x50c10b8eef0cc2 0x114c13380ed04ea) (w 0x1a3c4e686650292 0xd746cd82bb04ba 0x1a3c4e68143042e 0x3b413a829f001a))) (q (q (w 0x740a4845304ce 0x6bc6cd401d8cca 0x50c10b801d1432 0xa7c006868f139a) (w 0x114c13380ed04ea 0x52200ec6650292 0x7600e81498ca6 0x85e28684970e05)) (q (w 0x119212ec3550cc1 0x10741c78b751b26 0x246a133c50d092e 0x14345cc42758302) (w 0xf761e4829f892e 0x2ebc2cf825d1a71 0xf2427489bd1e66 0x74332868f04ce))))))) (q (q (q (q (q (q (w 0xf7200ec149092e 0x161c3da414982de 0x97600e87671622 0x1da42c38b110f81) (w 0x9740018149003a 0x5bc34789bd0cca 0x2734273801d0946 0x2c5c00e816f0d1e)) (q (w 0x199434784a3137a 0x15e200ec01d02de 0x52631284850c2e 0x109212ec6211a8d) (w 0x27ac1e443dd8a1a 0x122628480b0884b 0x5bc14f84991cb2 0x12241e445338d1e))) (q (q (w 0x15e64de829f0a6b 0xee202fc62100bd 0x337c1e4850d1aee 0x125c2448ad5001a) (w 0x34fc39f45a78d1e 0x49439a87310e66 0x1d440aa801d1d66 0xc0c1aa81a103c2)) (q (w 0xecc6a48373060a 0x14cc079803f0096 0x1a3c4de8429186a 0x29fa2d4c397092e) (w 0x193632c86338c12 0x193461a85a51971 0x10a424b868f09d2 0x169c00685a9072e)))) (q (q (q (w 0xa7c546848c8b4f 0x125c34785348b53 0x199600381168a6b 0x1aae17882f9157d) (w 0x121c24584b70a35 0x13f42da866c896f 0x172c1cd8ccc8dbb 0x1c0e17b881a8dd7)) (q (w 0x1c3e09480110249 0x1c4e310850f1c65 0x1c5e09f80790e3d 0x1d8e734804f1651) (w 0x30923bbc2f51dfd 0x57c5a4477b8c36 0x1df62c5864a82bf 0x4a4140803311d1))) (q (q (w 0x2b9415882b50e1e 0x186c24247819516 0xc3c647858c1e 0xa2c58a47898f1e) (w 0x1f4e5e583630f4f 0x2b14324862f0b21 0x2a408c459189aa 0x17fc29485608feb)) (q (w 0xbac14e829702f6 0x79c6ad8f128a53 0x1eba400caa1036e 0x217a403c0030076) (w 0x1454162480f926e 0x126c6168464858b 0x20761ca862518ce 0x140a415c4990a81))))) (q (q (q (q (w 0x143c12e4503904e 0x202618d880884bb 0x275a413c161172d 0x2f1241bc6370cfe) (w 0x16e4281483b85d6 0x31406c8a84908f 0x314715485784f6 0x222e220845890d3)) (q (w 0x272244ec4e51375 0x24e422c48a185b2 0x1a24287882a9153 0x22ee2618b5a9057) (w 0x22a245fc4cd1269 0x33c35248a98196 0x18b44b140bf817e 0xd7c44783649197))) (q (q (w 0xbd40c18ec4919b 0x3244b448df92f2 0x143461348e385ee 0x245e2848c269217) (w 0x3742058c6810161 0x11ba21bc691086e 0x12c4e7493d81c6 0xa924acc2851416)) (q (w 0x2f434e496381ca 0xa6e4b3829a92d7 0xc4bac4cd0fc5 0xa9468a885e92f3) (w 0x11161cd844490bf 0x7cc10482111a6d 0x241e01689069307 0x266e60b83771821)))) (q (q (q (w 0x398a4d6c27b18c9 0x141c29248fd91fa 0x18941cd899c8a0f 0x26c624683c8933b) (w 0x26ce10382010691 0x3c1a4ddc5471459 0x270e0db884f0516 0x272e06482f70539)) (q (w 0x106a4e8c44b16d9 0x27ae295852707da 0x320a4fac2f11895 0x9bc0f149f78a12) (w 0x28061ca8e5a93f7 0x23aa49ec3791279 0xdec7aa83bb0852 0x112c06f846c91d7))) (q (q (w 0xa4056800c940f 0x28561788b96941f 0x14aa510c68515d9 0x3d8a516c4cd143e) (w 0x42c24545a38b46 0xf0c1e384ee9463 0x28d61ff84389467 0x3a251bc23d03f1)) (q (w 0x148c1a34a43800e 0x84c51b466d8cda 0x28de16585f90bee 0x29262f7825f0ba9) (w 0x1502136c26d11e9 0x1e9c1ae48f598ae 0x292652485f88f4f 0xd4252ac42b1755)))))) (q (q (q (q (q (w 0x11121a8c25f1432 0x166c63544458c4a 0x111c24a848494b3 0x29963148bac94bf) (w 0x188c59d4a698936 0x110426982b294e3 0x189452f4a738c0a 0x29f63438c0094bf)) (q (w 0x10041fe88050ff5 0x201618d866887fb 0xd4253fc59d18d5 0x6437243518d1a) (w 0x1a0c3108f7a951b 0x115c54684589523 0x2a867dd800c951b 0xe542a382390ae9))) (q (q (w 0x173e2e785d30c4a 0x17ea557cb09076d 0x1cc5cf45fb8a1e 0x2aee1e18ca6956f) (w 0x171428a862115b5 0x2b163108b3a957f 0x2e5a566c39f181d 0x44c1614adb82ce)) (q (w 0xfca579c629051a 0x288a57bc0690726 0xbbc1914a2381c6 0x20fc114863510de) (w 0x1b2c36d862d0cd6 0x18d60058a428647 0x2ae23580ab0979 0x1e0456d81ff068d)))) (q (q (q (w 0x2dba25ec1670636 0x1a1c57e4a438c7a 0x2bf633f8b7a95f3 0x25a438c8711b5d) (w 0x2b8c5874085810a 0x3344b54b1186f2 0x319c1ca8aae92d7 0x82c07b4aaf8936)) (q (w 0x82e0f080f78596 0x12144f6844f022d 0x210258bc6210a1e 0x25964b280cd0026) (w 0x398258dc0c90e75 0x234a595c6270732 0xb2c56b445188a2 0x234c05a89fe91a7))) (q (q (w 0x2a44ff40af815e 0x187416882d515ae 0xa142a38627015e 0x2d6178879c815f) (w 0x6642ad82131251 0x2bc2a381bd03f2 0xa1405482c285a3 0xaa216ac62705a2)) (q (w 0x234e0cc855b0426 0xb5446989f903f1 0x189c05782d10ae2 0x15d2057c2850a8e) (w 0x189c7cc89ab037e 0x2be05782850a8e 0x340cd89610019 0x189c1cf8e60837f))))) (q (q (q (q (w 0xb56226890485a3 0xe060cd83810abd 0x24a21cfcaf30019 0x157e4cb89370332) (w 0xce2469c11513e5 0xce6142893f147e 0x1cea454c4db1151 0x1d42482c7390006)) (q (w 0x1be43aa46538ca6 0x27ce0b0875492c3 0x19ea4ffc0d10ea1 0x11ba33dc7b51d66) (w 0x2382598c4490c6a 0x87c2ee83f70952 0xf5c1a1866b0cd2 0xbac40a862d1722))) (q (q (w 0x1776145888e843f 0x8ba447c24f13e9 0xddc53f422f8942 0xdc421583ba93eb) (w 0x8741e8886e94ff 0x2b0c1a483450c96 0xcc4af4b3f97be 0x5c41ee4035806a)) (q (w 0x257e0648d2087bb 0x191c6d383d70e19 0x1924254862d102a 0x21443f683f70c5a) (w 0xac40d682b28e1b 0xd0c1008646835b 0x8a441f4b4585de 0x3f0c7db4b4d8fda)))) (q (q (q (w 0x2c628580b096b7 0x31f25b6c32d1131 0x139442d4b718602 0x2dee24e8cea90b7) (w 0x19c2415c16f1055 0x125c13b46718c7a 0x245e226891684ef 0x2802518c44f1461)) (q (w 0x14541fe4a01892e 0x157e196855e87fb 0x47a5c3c68d1f45 0x3dc51b411f8c46) (w 0x2e363048e52946f 0x2b92007c0bd001d 0x1d44754ae58632 0x2e5e0b08c3091d7))) (q (q (w 0x27404a82310119 0x1f6c2bd87d4811b 0x13ac34889e6812b 0xc0449b892d0472) (w 0x344a04ecd1f10ca 0x1314194899710ca 0x10c45104231836e 0x131663f8aa08473)) (q (w 0x340268e1b076d 0x286c526492d8172 0x4fc49688eb14a6 0xc03e813d1b8e) (w 0x3ebc0b784a3087a 0x371c5e6800491d7 0x3ebc03e897d1e1a 0x128c0b788eb1742))))))))) (q (q (q (q (q (q (q (q (w 0x114c07548eb88a6 0x213c17d885f11d6 0x3c3400281b91166 0x3f3a075c00d00d2) (w 0x213e075800b147a 0xc4498d0114a5 0x22ce2bf87da90bf 0x2740d98d4d0fcd)) (q (w 0x7e402981e316da 0x3c345b882a310ca 0x2a442f81931a3e 0x3ac144884f0172) (w 0x3c3442f409d91d6 0x276475809d00ea 0x274475845301d9 0x1d14356879881d7))) (q (q (w 0x72c47589850006 0x3b604e88eb1d66 0x2cac00680b31989 0x151c7b481b70476) (w 0x15fc50d87da8477 0xc22984d90cf6 0x2cc4e744d9887a 0x6dc11d8b2b001a)) (q (w 0x3b426c8547116e 0x294a059c8eb013a 0x27475980b3130a 0x265a04ec00311d6) (w 0x1464689c3031a 0x3b404e80750b5a 0x2767d780eb0006 0x2ee2059ce1b0a51)))) (q (q (q (w 0x115c32580eb87aa 0x3b617880d509b6 0x3a8c766858b18e1 0x8ee175836708aa) (w 0x200222ac8b30fbd 0x28ec14e879902f6 0x13663d482e901ae 0xe1c23e80f31dc5)) (q (w 0x2e422b8367076e 0x128c21e898509b6 0x13122d6cfaf00fa 0x13643c381930a3a) (w 0x2742d68a5308aa 0x1d7204ecfaf0006 0x136668084c58006 0x27626c809d0e5d))) (q (q (w 0x1476348816f17c1 0x14042d6c4db1519 0x10f4748467b89fe 0x1e1e2c58c6a8d5b) (w 0x38e42b180391bea 0x13fc2d64801887a 0x1ab41b388010b5b 0x38e431686ff0a96)) (q (w 0x10f42d646ad887a 0xc356875c8b5b 0x20061b98a588d5b 0x2c9c6fa8b831671) (w 0xefe21e83bf098e 0x151c1e48bff0ebd 0x8b42f2484f8d5a 0x213a42fc5f30ae2))))) (q (q (q (q (w 0x35e2427c09d1002 0x21aa459c6850c7a 0x22de0b7851d0962 0x213c475c8b30ebd) (w 0x115a356c6ad013a 0xc75283671d2a 0x2a32427c09d087a 0x1d62496c6ff1c72)) (q (w 0x270e3a489858b02 0x28f6356872f109e 0x385c37f85010b59 0x28f43a684c50c5a) (w 0x1de251ec54b0ebe 0x16043b285e31436 0x1cca2f1c7370f4a 0x167450d81f91a3e))) (q (q (w 0x1cc4651826f0bf2 0x10c428e87410b02 0x3b2399c50b0d0a 0x10f44c880c31c6a) (w 0x1f44408f5a8187 0x152c0c980c30e82 0x142c68087330bc6 0x2743568a3d0d0a)) (q (w 0x30c3b740ed887a 0x34f444787288ef3 0x22062c087410946 0x1e0c3828da90165) (w 0x3b4061854b0b12 0x1ccc2f188810ef2 0x152c2eb843d1a02 0x142c04e86850d5a)))) (q (q (q (w 0x254c29c40b3947a 0x10c421e84a31d4a 0x12fc7c5853e8187 0x30c3a28ea908b2) (w 0x2cc3ed85810ee6 0x1ab4218843d0006 0x28f4285809d0d0a 0x37ac29f40b38e9a)) (q (w 0x1d92061c34702aa 0xd9c06187a50b02 0x90413282090ac2 0xc4c199859d17ba) (w 0x19c431e850b0cee 0xe2061c6850c46 0x18b437f8e390b5a 0x1ab42a5843d0fba))) (q (q (w 0x1bfc33d40ed894e 0x129e21e854b0c5a 0x129c29fc565107d 0x1d743af80ed087a) (w 0x10f405980c30006 0x2ce356809d0862 0x1d1a061c3331a49 0x136439740ed9042)) (q (w 0xe1c1b38e66894f 0x13cc25f847908ae 0x1a440b7851d10d6 0x136c26244d9887a) (w 0xd9c75287488acb 0x27421e856508ae 0x129a2d6c581094e 0x18b449645e3909e)))))) (q (q (q (q (q (w 0x159444086851f92 0x129c08e843d09e6 0x1ab42d685e30ede 0x2742eb854b077e) (w 0xfa401c4565898a 0xdcc22b83c909ae 0x11e41c38e6706ce 0x175c21e83bf0aca)) (q (w 0x1314059854b013a 0x1e92059c5ad094e 0x129c2d680b309b2 0x2ce204ec09d0d5a) (w 0x131c6fa83bf0a9e 0xefe427872e8167 0x2761df809d1f55 0x2721dfca0d1441))) (q (q (w 0x129e001875d1a02 0x1844488822d0ae1 0x108c20744d98c3e 0xc50d875c8acb) (w 0x81447745ad887a 0xf222f1c2f51bfa 0x2804222899f06e6 0x18bc25486488cf7)) (q (w 0x1ab600187b08953 0x1e7a399c997057d 0x1c523b2c79d094e 0x26bc11485db07de) (w 0x176e3f6883f0a4a 0x26523b7c10f0019 0x38415547798c4a 0x64c1d1885e8f07)))) (q (q (q (w 0x2f1c2a386250ade 0xec3d943a398d6 0x20863df856f8006 0x20fa427c3f11c6d) (w 0x7e21f7c3ef07da 0xa2c56e88991d6e 0x13ec592485f8582 0xec41ef8b6a90d7)) (q (w 0x223e45c8c889103 0x226622484df17a5 0x64c68f886503c5 0x22e60b2872a8327) (w 0x2d724a9c56b1085 0x1d469149958936 0x286e0ca81ea935f 0xe9a51eca1d0d41))) (q (q (w 0x42477943a7970a 0xc401a4a4d8f32 0x294e3438aec806b 0x381a52cc3951bdd) (w 0x2da2550c9ef074a 0x2c9e4cf8aed99be 0x1a7c3538da514f5 0x112426f8bf88d4f)) (q (w 0x288c0108d0a94f7 0x36c4d54a2381ca 0x324259cc28501c2 0x231a5aec10f0936) (w 0x248c00648c7850a 0x2db624d8ba116ba 0x1264085844f1409 0x1a945588e08940b))))) (q (q (q (q (w 0x2dc60ac8a8118b6 0x16412a86dd172d 0x1a9455886d10256 0x228c55989310d46) (w 0xbb407c80f5112a 0x59c56d84bd05ba 0x12f407c8b710636 0x12f61c983b885db)) (q (w 0x1b764e281551ae5 0x20521bec1b706f9 0x130c2578527028e 0x13ec5a6414789f6) (w 0x228e3428d54895f 0x2dda46bc16b11ad 0x59c55e4931918a 0xdfe1bf847295b7))) (q (q (w 0x9824fcc9f91795 0x1d45ac426184d6 0x304401088dc84d7 0x165c6fa4b598c2e) (w 0x37f25b8c70b0782 0x143467449b39366 0x4ce1ca81329707 0x1aa25c2c6890ce1)) (q (w 0x3932354c1f91222 0x2cfc29549119afa 0x2e5e26a82f1167f 0x134429283d10c89) (w 0x10d403d83f29733 0x2e766d08a6887e7 0x349a50dc0751435 0x18ac31f864910ca)))) (q (q (q (w 0x1a8a31fc32f1d06 0x13e429248658632 0x5845cb4ba38826 0x85610a89e8972f) (w 0x17224f4c3c71485 0x26a458a45c981fa 0x26a6137830306a2 0x1fb2436c86d14e9)) (q (w 0x1a2c4524a439ad6 0x156415b83b6914b 0x29d64dc874a856f 0x17925d2c2f71475) (w 0x179630f85bf0a8e 0x1efa5d5c9370e95 0x160c3de4bad9a22 0xefe21883be975f))) (q (q (w 0x1d725e2c4311e15 0x242c1e44bcd8076 0x151c5e1490b922e 0x187c31e86769787) (w 0x135426787b697a3 0x22ae34588aa97a7 0x1ab25eac60d0671 0x16dc59046ad8076)) (q (w 0x1fb433483f710de 0x21bc1238b208b6f 0x1fcc5e78cd0848f 0x2c4658883b68fe7) (w 0x2b321bfc4e506fd 0xc343a54bcf821e 0x2f6e1428ca0861b 0x281c5f0cbe90019))))))) (q (q (q (q (q (q (w 0x13ec71c803897db 0xc0c4d483648073 0x2fd628989e886cb 0x1172607c0d11a31) (w 0x259453b4c1b8ae6 0x6a4559822a985b 0x88e19082230b76 0x8ae01d80030f69)) (q (w 0x1b6c0668dcd0649 0xe245cc86cb1abe 0xe2c23f85fd0886 0xacc0d48db908f6) (w 0x2e02618c27b01fa 0x192c2a98c4787aa 0x36422b8cef1d9a 0x13341ab89690bfa))) (q (q (w 0x154c5c04c4b84f6 0x210449a845d0036 0xacc1108f668aa7 0x320a5c0c27b101a) (w 0x219a62bc6210a26 0x128c072886789ca 0x31661c983b081cb 0x541e680f911cd)) (q (w 0x14ac0958441087e 0x1a6c5f98949024a 0x10fe0ad84cf0196 0x27aa220cbeb0621) (w 0x42c609469b945a 0x29b415548e781b6 0x20be1818acf105e 0x64a4a4c07d1e19)))) (q (q (q (w 0x9b40ba41939d62 0x13544b3426d8322 0x4e24b3cc1d05ee 0x8ac3ef49eb9482) (w 0x29b613f8dd69483 0x2fae02780410765 0x286c13589af0b5d 0x1a4400e826f17ba)) (q (w 0x143c75d426b8862 0xaf451e88fc935f 0x286e4cb86291626 0x287418782cd1795) (w 0xc3e3d38f82859b 0x125c218848116d1 0x1e9e00e86911436 0x2f7250ec3e50b5d))) (q (q (w 0x2da251ec69106aa 0x17542fb4b69872a 0x13c25f9c43104ce 0xf1c2868277084e) (w 0x17d42ea88b50786 0x265c196834b0426 0x18a42188691003a 0x97c1aa87d284ef)) (q (w 0x1a4451e83628697 0x28743d38bfa884f 0x1e9e00e86910426 0x1a4413b834b084d) (w 0x18544fc42778c52 0xcbc28789a50cf2 0x7c657434b8c52 0x1e9c166819b124a))))) (q (q (q (q (w 0x7418782770426 0x10c45b4834b0c52 0x9de348849704d6 0xca41968b1517e5) (w 0x9ac348834b04ee 0x9de218849716d2 0x24d2166c2f71bf9 0x3243a5430f8b16)) (q (w 0x109e13485a28697 0x129c3a846798792 0x1f4e0bd89ca8f4f 0x1d9c3d882f711a1) (w 0xd2e148834b094e 0x3d223b3cdab0f59 0x1d9c1a588d18fa6 0x1d41be8f2a8697))) (q (q (w 0xdf61ba83c3000e 0x9dc3ae84310696 0x27439d434b803a 0x1cc644409d8e72) (w 0x1c8a3b3c3750946 0x1e9c3d6876914d6 0x1d2c74c815502e2 0x10c41be809d0696)) (q (w 0xe8204ec2770ece 0x13946da851f130e 0xf1404e849d10b6 0x1c21886910786) (w 0x301c1e4409d84ee 0xd2e348832f0ce2 0x137c239801f1911 0xdf61bc849d0792)))) (q (q (q (w 0x2f62338c3911cb5 0x15044cc85f7069e 0x1a445cd84050a3a 0x19c413580070862) (w 0x9ae24e837906fa 0xbdc1bec9d30e95 0x1d7c3ae881505b2 0x36d41d984bf003a)) (q (w 0x10c424e837904d6 0x12c42a1426b8696 0x34448d451d8a82 0x1f1425387b88ecf) (w 0x274e3d387529237 0x1d6c13b809d04d6 0x162c1b38c70813b 0x9de17b8d6c84d7))) (q (q (w 0x9dc478c8f10e95 0x12fc00e875d0d22 0x2ef213bc6911a5e 0xfc15e4a1d850a) (w 0x265c4618a3d8082 0x284449f8a1d001a 0x17249fc49d050a 0x24fe49f874b0192)) (q (w 0x24fc02ec0b900b9 0x2da49fc17102aa 0x5141ae828d0576 0x7d4109800d0136) (w 0x332c2d78069101e 0x35541bb84630772 0x2bc42048cc9080a 0x9bc4f38bdd1e8e)))))) (q (q (q (q (q (w 0x10c4348801d127e 0xd2c13b83c9093a 0x148474b409b93a6 0x192416c835e816f) (w 0x9de31687ed0626 0x1d145268f0f13d5 0x150425f84f304ee 0xab43af80b71a5e)) (q (w 0x12742188691003a 0x26e4e9834b0136 0x8442ea81b713f5 0x279c5ee85af03e6) (w 0x2de348801d04de 0x1fc00589290acd 0x25bc00642778772 0x84c13b83990ada))) (q (q (w 0x12e422485af0422 0x7448786271aaa 0x10dc1e38899016e 0x127434888b709be) (w 0xeb458a40b78862 0xd2c05b8bdd06aa 0x12e4218849d0a3a 0x1a4426f8d550976)) (q (w 0x29240f985ae816f 0x7448780b70baa 0xf1c1a584310d22 0x1d6c4e9809b1132) (w 0x27dc1e4409b813a 0x26844fb8ad4816f 0x84e31484970226 0x125c08a89171361)))) (q (q (q (w 0x84c00642778c52 0x26e04e809b04ee 0x1a4400e84271435 0xd2e2c582cc84ef) (w 0x219a13bcae304ed 0x129c3d9435f893a 0x256408c43998f7e 0x5bc05485d10a3e)) (q (w 0x127442d889d06be 0x10de1e283c30d22 0x274a231cae10e95 0x112c5bd4437886e) (w 0x5bc28f8a0b01d2 0x127442d889d06be 0xf1413b843713a6 0x1a4404e809b0786))) (q (q (w 0xc0c436409b8eb6 0xa7204ec68d0b7a 0xbd46fe8205840a 0x22f45db863e84ef) (w 0x64c774435f8d0e 0x10de2bd87bc8327 0xd6a25cc4fb0f7e 0x2c4c089800d04da)) (q (w 0x3722136c28510e6 0x2cf417c82e50626 0x1d5c295881504da 0x64c25c8bc10eb2) (w 0x18b408e826f0462 0x165a0c9c4f702b6 0x8c61e8841b0e12 0x2e4480852b188a))))) (q (q (q (q (w 0x152c16c82f915ae 0x64c3a48b230c92 0x1d6c0ad894b09fa 0x64e316874b0136) (w 0x111c2498b3517d9 0x1d7426a819284db 0x24045cc85da8327 0x205417c82e5028e)) (q (w 0x7120a3c4d50c5a 0x32f40068c1318ce 0x2fac55d838485cb 0x27f424d82e516ea) (w 0xa1431481110586 0x65e0cb878285f3 0xbe41cb841f096d 0xb0c4fe849b05ca))) (q (q (w 0x65c14286290222 0x23f449b855f12c6 0x18a408889fd0fd6 0x2052172c663050a) (w 0x9cc17cc7ed14f2 0x135429381550df2 0x1cbc17286631ad6 0xb963ad809b0e96)) (q (w 0x20521e8cd6b1691 0x9cc37c441b89aa 0x64c172875c84e7 0xb9625f89ee8327) (w 0x64e04d81930ea9 0xd741fc8a0d17ad 0x33d42bb8f388973 0x25644e784b9126e)))) (q (q (q (w 0x1f3c311832f1d3e 0x5546b744bb850a 0x3f244dc8ae109e6 0x24dc4cb89c7035e) (w 0x12ee18084bb050a 0xa1425d89cf0ebd 0x256425c89ce8977 0x12ec3af832f0d0e)) (q (w 0xa1404d875b0326 0x18c00641938e96 0x5d44d584350766 0x365c655887508ce) (w 0x29bc0cf85a10b46 0x2745338b871996 0x2bbc57583651352 0x64c34685bd0606))) (q (q (w 0x26c3ad874b050a 0x146c20f8d4a813b 0x16c43348a988327 0x18ac31c83cf0bea) (w 0x2c5418982ad0cb6 0x1a344cb85a10652 0xc0e1968a190eb6 0x1db2194c01f0019)) (q (w 0x1a3418183f9170e 0xec3a943658eb6 0x12ee40387ba8973 0x1eb2083c107024d) (w 0xe1c23f86dd099e 0x19846b585eb16d6 0xf1425a84bb1b66 0x3cc08881311192)))))))) (q (q (q (q (q (q (q (w 0x221c36f83ad0286 0x27141ae8269162a 0xd721d6c68d170e 0xeb434689c51962) (w 0x11fe21a8174875b 0x18e45c68bfd0cf1 0xd9431383ad0c22 0x1d6c34683030136)) (q (w 0x11421a808a86cb 0x186411f85f7058e 0x2cbc2e181bd15e2 0x15f43a0408b8c4e) (w 0x1bf21d6c7310e7e 0x6f452e8519072a 0xa4408e876d0b86 0x1a3404541bd9432))) (q (q (w 0x15f43de408b84be 0x15ec356451d8ed2 0x2e2a28ec8210a3a 0x9e4146800d00e6) (w 0x152416c864f0c3a 0x147e24d86290222 0x64c16084b11b39 0x368408881bb0a3e)) (q (w 0x271428e8629173a 0x22c12f868d075a 0xc0c04d81bd1432 0x22e04e875b06ca) (w 0x17c4305861913f1 0x22c2cc8aa319a6 0xc0c346809d0522 0xd9450c825f060a)))) (q (q (q (w 0x3b6c0ba408b8eb6 0x22c4e681af195a 0x1a3404d83651432 0xb6c3fb408b8eb6) (w 0x6ee77b86a88327 0x2f420dec5ff1721 0xbbc36743038a16 0x6f60de8296860b)) (q (w 0x20f21b2c431111d 0x37c15443ad95c6 0x13d452b450b8512 0x147626a864a89eb) (w 0xedc28c83d90771 0x146601b885687b3 0xc6c63189030532 0x1464157451f84f6))) (q (q (w 0x2d4a28cc27b0562 0x318c48180f30346 0x15b62e58c048acf 0x280a220c4410e95) (w 0x5841a3457d93b2 0x168e07e87528b43 0xf6601f804b07b1 0x16be3ce80030f3d)) (q (w 0x2a2c4aa8ae911d1 0x16f618d8b071066 0xa5a2e5c5df0d91 0x9ec50a8815029a) (w 0x337c25e414d85e2 0x10f464044bd8792 0x177e18a88648bb7 0x11b231fc62113d1))))) (q (q (q (q (w 0x193e31c84e30156 0x1d2a1e2c3c50ddd 0x138c1e246799b82 0x1fec20288e4878b) (w 0x1bd2356c6210a2a 0x33c434f8ac70b26 0x17f431780c101a6 0x33bc3248a3b0c96)) (q (w 0x25fa36ec27b05ee 0xbdc36e864907d6 0x1b7e6778f5e87d7 0x1bfc322854f1519) (w 0x299c3a5454f887a 0x11be309846e8ddf 0xc8e3f68cd10645 0x250237ec38f18f5))) (q (q (w 0x34430186010a9a 0x180e4d98e1c8a9b 0x19d2217c42f1155 0x1d2a384c5c7189a) (w 0x130c29342898512 0x127c071837e8e63 0x564064894481c7 0x20ac34483fc86ff)) (q (w 0x1e0e0878b0e8e7f 0x1d2a0c5c18b0e95 0xa9c3a542a38546 0x1fae3f5874a854f) (w 0x1d2a152c2a50e95 0xc043a542fb85f6 0xaa6154874a8603 0x3a2155c2ab0e95)))) (q (q (q (w 0x36c3a540e98522 0x37e06f874a81b7 0x1d2a070c0e10e95 0x6443a540e781ce) (w 0xa16142874a8323 0x1d2a143c2870e95 0x6643a542ff85fe 0x66e0cd874a8333)) (q (w 0x6820cec2910339 0xa4418541a18522 0xa86150874a8617 0x1d2a183c3070e95) (w 0x24a43a547f79046 0x201e4ee874a8ff7 0x1d2a407c9890e95 0x23b43a54823931e))) (q (q (w 0x215e4fe874a9057 0x1d2a42dc9b70e95 0x277c3a548659316 0x21b64f0874a90cf) (w 0x1d2a443ca4b0e95 0x2bac3a5488f9626 0x22de577874a9157 0x1d2a45ecb370e95)) (q (w 0x28443a548e595ae 0x206640c874a91db 0x1d2a487caa50e95 0x2ec43a549299346) (w 0x24fe60a874a926f 0x1d2a43dc87b0e95 0x31243a5494597f2 0x2556684874a9297)))))) (q (q (q (q (q (w 0x30424acccbd0e95 0x2d5c3a5497f8522 0x262e682874a9313 0x1d2a4c7ccb50e95) (w 0x21f43a549a3995e 0xe961d2874a90fb 0x3ba491c9230e95 0x34743a540ef8522)) (q (w 0x26c65d0874a9357 0x1d2a4d9cdf70e95 0x22bc3a549b79b5a 0x26e6782874a915f) (w 0x1d2a4e2ca450e95 0x3c343a549cd9d82 0x2776780874a93b3 0x1d2a4efcee90e95))) (q (q (w 0x21843a549db93b6 0x2226444874a90c3 0x1d2a4f0ceb50e95 0x3e643a549e99f1a) (w 0x258e4b1874a93d7 0x1d2a4fccddb0e95 0x2e9c3a549fb9faa 0x250e4a1874a93fb)) (q (w 0x1d2a0fbc1f70e95 0xa4452e4a039876 0x174614885d09417 0x1d2a503ca070e95) (w 0x21d43a549d193a2 0x157e2af874a90eb 0x1d2a19cc3390e95 0x6fc3a543818702)))) (q (q (q (w 0x28361488b30837f 0x1d2a31ac2910c69 0x2bc3a542fd85fa 0x284653d874a815f) (w 0x1d2a1d1c3a30e95 0x2d443a548c7918e 0x28661488b58942b 0x1d2a50dcb390e95)) (q (w 0x2f6c3a54a1d9446 0x29165b6874a9447 0x1d2a136c26d0e95 0x142c3a54a4b97aa) (w 0x65e0cb874a8a17 0x266a4d4c9a90e95 0x239c3a542918522 0x25264a4874a91cf))) (q (q (w 0x1d2a072c0e50e95 0x20bc3a5499b9786 0xdb44588d448e97 0x116c302894086db) (w 0x22c600a8013105f 0x140a526c0f91c7d 0x18b433487ed07ee 0x297653b812694af)) (q (w 0x299e06c8f570539 0x9ec1598a891c09 0x29be0668f7e94d7 0x5f447c831f14d5) (w 0x1a2447a4a6b82fe 0x1b72288c511065e 0xfac29246dd89aa 0xfae26a86dd09f2))))) (q (q (q (q (w 0x143c58b8d770979 0x17ec20283c30912 0x12f612e8681092e 0x51236ec4971681) (w 0x267c31f4145896a 0x143c2a08be319be 0x6fc30b8c168c7f 0xec41dd8043121e)) (q (w 0xb7c18241bf93a2 0x121430b8bfe860b 0x26c247ac3950c4a 0x124c5564a7982de) (w 0x54c7654a7b888e 0x1a7c55884a482a7 0xc5c70e86c900ae 0x31dc12488331502))) (q (q (w 0x2cd45f0405782c2 0xb32124c497088e 0xe5468644a59302 0x20ce1fd84971342) (w 0x212e24b84471095 0x2f22124c8330491 0x2ac1e4483396e6 0x18245f485d1091a)) (q (w 0x2ae4258447092e 0x260624b839716c9 0x122a540c0a9022d 0x242c08b89f715aa) (w 0x1234212490b892e 0x5ca212c397092e 0x355429d86911302 0x120c7e784970862)))) (q (q (q (w 0x242c5f4800d084a 0x9241fd8447092e 0x2ac64142499096 0x2a424683c90a12) (w 0x212c24b800b140e 0x43c21240ab8492 0x212c6d980dd001a 0x111c24b846d0156)) (q (w 0x28ec1718b808157 0x9ec14c8183030a 0x1d5c3ae872f0192 0x61617b89688307) (w 0x60c39a88e30f31 0x1d7c40a875c8307 0x60c3c282a505b2 0x2b5453d850d01e6))) (q (q (w 0x343c24b84bf013e 0xf24246810b0152 0x139c272821309be 0x125c4ce87590156) (w 0x2ac27284df0792 0x35dc194409f888e 0xddc60b81838766 0x11a40c14213888e)) (q (w 0x14341098fce8307 0x125c1e48cdf15aa 0x27c05584e509be 0x45c01f8a128427) (w 0xe3c2468213013e 0x111c10b8629092e 0x60c40b800c822f 0x45c1ce838f088e))))))) (q (q (q (q (q (w 0x27c05584970a1a 0x13941e482130862 0x2b5204fc0ab09be 0x211a055c4e109d2) (w 0x205442887ed0992 0x45c26e8814822f 0xe04041411785e2 0x21b40b5830107ce)) (q (w 0x1cc1bd82ab005e 0x19ca017c19b1362 0x20e310863d0a26 0x60e70f83af0909) (w 0x183c30d82891215 0x84e0578b228337 0x32124c5cf15fd 0x183c153432985a2))) (q (q (w 0x24d454385528703 0x126c0878136875f 0x2c1443743e780ce 0x109620b856087f7) (w 0x97e343825f06b9 0x11b64ad80f70be1 0x247c175823b19b9 0x8a447c423b899a)) (q (w 0xa241524483844a 0x142631e83c889c3 0x326a29dc2e90f3d 0x13ba2a9cc8f156e) (w 0x13544b4460f87b6 0xddc15b467385ee 0x2adc22486170942 0x2aa215bc553191e)))) (q (q (q (w 0xddc44c84e519be 0x323c006806708e2 0x154e25082b7127a 0x7a2210c421154d) (w 0x13c21c813d0126 0xedc51983db009a 0x30dc5ad811b1932 0x323c006855300ce)) (q (w 0xadc23884a1127a 0x2e7c1dd411b86ee 0x154e37c852a8873 0x138c2a981850aa9) (w 0x114c2a580670792 0x104425f8c170172 0x107c21a847107b6 0x46c647893d0872))) (q (q (w 0xddc25082b7100e 0x128415b893d001a 0x259c39d411b991e 0x257c3a241858f86) (w 0x257c39e42b78e56 0xdac29544398e4a 0xadc08d896708e3 0x138c21c80530236)) (q (w 0x10c421a841f0792 0xec4029841107b6 0x12fc08d8377076e 0x21043398798856f) (w 0x2e45078be70c4e 0x13bc22484b3182e 0xe8460f880102f6 0xadc23a803b1466))))) (q (q (q (q (w 0x2e433944398a42 0xddc61a88ac8aab 0x56c46a480798de 0x15544038745102f) (w 0x46c1bb8d0f0172 0x205c39d4847897e 0xddc21c88471636 0x12ea21cc4bf0236)) (q (w 0x1f4c60f481789ce 0x1f3439e8a330742 0x10e440b82b70236 0x211e219812a8fa7) (w 0x77c20285f70d22 0x2e40ce83c900f6 0x156460b80210422 0xddc305860d1eb2))) (q (q (w 0x14c27288990862 0x1a445e2484b9186 0x305c00f807e915b 0x22b42a08a1902e2) (w 0x10c408d83771736 0x3e520b8c6911186 0x75c09548ad8a8e 0x6740ee82c31082)) (q (w 0x75e029817b1b0e 0x776029807b108d 0x2462a080910bed 0x2442f485370131) (w 0x158410a81dd00fe 0x2a405680b903ae 0x2e6c08d800d187e 0x5c41bb84311992)))) (q (q (q (w 0x212c45683a1080e 0x1f4c461889909ca 0x286460b407f856e 0x2461bb8075003e) (w 0x19c40b885290e6d 0x30fc1e487450172 0x1394048800d00fe 0x205c3e988c31132)) (q (w 0x10e415b811b06ee 0x1f3c1a5855880ff 0xddc56c88130c16 0x13ba04cc09f088e) (w 0x174404c84b111a2 0x201c3e68d0f0122 0x1fc04f811b0e7a 0x2a404c40918872))) (q (q (w 0xb343e740999a1e 0x162c2f085e70106 0x26400680290ac2 0x2441dd860f0962) (w 0x343c04f88070f9a 0x1fe1bb843900fe 0x2461e188010741 0x1a450b88c309dd)) (w 0x305c5d982910c2e 0x1fc0038635141a 0x3fc11b06ee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,16108011748),(7,29139474259987),(14,139103321989303),(19,18135842856281024290144260),(23,69218973035656213433458740),(26,47832446869511),(28,314474552673922236670552981580),(29,16980287575),(35,13825794191),(40,7932847631706153353351),(43,38386973832963681685938201),(45,1040449725516931225),(46,756686660678451225),(47,1148541614467727558),(63,8892362089353203851317),(65,1153061708313092311),(66,515044718053547153251739172996),(67,539804728798110070748749037703),(69,1144053406526529648),(70,62871743399174749788635270),(72,8892362085504174841990),(74,138553902006396),(77,123708011634800),(78,106115153920052),(79,15101255893),(83,32989308690452),(85,1139534415615680711),(87,127008962437172),(88,1148557008301678808),(89,563011532180086869),(90,954868682508107837),(91,74357239914028594380767382),(95,1824004580007124998),(97,9408947465916823994534),(109,84122639949876),(111,117107988783156),(112,84122639835188),(113,1013427027905290373),(114,1013427027905290292),(115,117107988668468),(116,684629066775560245),(117,4021840605965778468868),(118,633898145938445729384700559384),(119,116558232870965),(120,139653010940118),(123,12819341489),(125,463922444504342535),(127,1787976884513071108),(128,131956831944768),(129,2398351474449956642822),(130,84023517582450822507331602),(131,688320655740154108318809391110),(139,38388006922706447634014270),(141,15369674905),(143,1148550411634352311),(145,617010742813704212),(153,9408879927316113047702),(160,2072663),(162,14832582811),(163,572025878663118935),(164,71939609662750368669941926),(166,572025876515315765),(169,3431387165223611998225),(175,68725987065873),(193,4990057139416048119476405323202697),(194,9298122867039265275957),(197,95119098552372),(200,92919806599220),(201,382841706414252057),(203,846771847970201652),(204,125905692565556),(205,68010010372108977739857972),(206,774711505958502453),(208,1026915284114505781),(214,88859811125191751070040070),(221,77077544427643237276508332),(222,4612172442925298786324),(223,8449581680390435274804),(230,2398355985748178935849),(233,69822218338743175975985174),(237,8707894634869595381927),(248,4648867771589467684908),(251,9445872508950931791924),(258,490925348289355796),(261,7047507509406495703176),(262,5192923331761425220952177470046368),(265,127005874356265),(267,1108009217821393103),(271,4686036000755103023157),(273,572013781216280623),(277,139104327958615),(279,117108257243269),(280,33853944789822183766851600),(284,1148550411634614448),(285,8449171789044414685237),(291,2211030262009598127979195036737580),(292,9372026980363983839438),(297,46733808115765),(300,118761216049287),(302,1148557009174143191),(303,9408924951217691918511),(304,132503634845841),(307,123709488226487),(309,125901396811813),(310,990910129817182260),(313,1085473624947433505),(314,3726656680787848798228),(315,572025875709927444),(322,12282388532),(323,12550823988),(324,12013690932),(327,9335160511064274591891),(333,4612100382582011887636),(335,1153045214095073440),(336,103914923008052),(337,103366039732276),(338,103366039601204),(339,97867541938228),(340,846774597487591476),(341,103365100077108),(350,104465886920854),(354,140202699579596),(358,69827377856565),(360,1040455773166428295),(362,9335160511064878801074),(370,1031441426750275677),(374,572010483352526873),(377,633901773564598946090261651632),(380,58337164770965571198763100),(381,106115557187636),(382,1031441424602669108),(383,139100906020916),(384,106115557072948),(385,9445881510652964200638),(386,1842040971433844782),(387,139100905906228),(388,2213847997219260760069),(389,138551351550005),(390,1148555906574876724),(391,1067421837338255380),(392,972895731307806868),(398,626468994877572400713565511733),(401,314474552378742799696000426028),(403,626468994877572400713564594212),(404,8523413693779380682884),(405,140200686117036),(409,140200551833772),(412,9076662876008936013876),(424,1139543212245393585),(427,563017030140862524),(431,631422264937443185707147075676),(432,314467601055266492132563820548),(434,77380144799408471955210376),(437,684626314707345432),(438,454910295165534213),(446,103363288014900),(447,35737685041177),(448,135800693096500),(449,8449626720235536687237),(453,51682885181459),(460,1035951623716372582),(462,8191327264457945718919),(463,968374536339767428),(465,596759038729724023150615117876),(466,8117526774614909304884),(467,2089303610390326816050881071562756),(468,1139528366354497600),(469,131956697727040),(470,8523368657784919220356),(471,309518863138878024112683712532),(479,1148550411634614465),(480,224306412503116),(482,9445872508401713111253),(487,16175022289),(488,1144031961485680672),(492,8523377665533124206727),(494,77379554463065167384551569),(499,968361891083747463),(501,4612122915423690072104),(503,69827377635407),(505,8892362084953949020305),(506,38387453479846891496267846),(508,9445818439365111021737),(509,2576168106353119658521862110281760),(510,9445881502405955821775),(523,125905424130100),(525,69827377766460),(528,7969925792727263412359),(530,1062975419295539252),(531,1153054009516892333),(535,9335137992517187469517),(537,105562780213273),(539,125358687707222),(543,53332018651161),(544,65289927318511755197464628),(546,1085494519158989007),(552,9076816019291618295955),(554,138554573111420),(561,9408924967160811806772),(562,972891882010067078),(566,633902378470275652670730371261),(567,1130522268021588116),(568,5608458770086533660696),(571,62871374171527409349951513),(575,1085490669525672088),(577,61026586763311),(579,999917878962077846),(580,9445872500154771898583),(582,123709488226454),(583,1148538315932745878),(594,1026890542418370613),(595,15100207189),(596,68725852823612),(597,414377898989232148),(598,103914653884478),(599,572025878663061551),(603,628947897159993720095716720790),(604,16980295893),(605,139103255052384),(606,631425893449107672498221531288),(608,1884273),(610,8322211925),(617,17531453724441157293981700),(620,9408970011955728621740),(624,103364026327092),(629,131956831617048),(634,53332421566486),(641,3542202753600629358668),(642,4649011904371877331020),(643,866596112242166784197556568142),(644,140204578554060),(645,959370085729984564),(648,77077323008157111104757920),(652,25995041347460474903658517),(654,68726725287996),(655,314462765019847561098163421208),(660,8449491560009778503700),(665,1139534415212847257),(666,9335065929424517562561),(669,963875879145414709),(671,4686036001306805198930),(678,454917993894682649),(679,309521885453449596278091137093),(681,79171347513424),(682,81922005671989),(687,1031430430359216180),(690,72846562295392469364818062),(691,571995401465826033167269027893),(694,9445881510652964102334),(695,139103656788055),(697,13429734148748914237484),(699,9445881510650816422063),(700,9445872500154570563744),(702,9076838540038333137031),(712,37783101318063511000547374),(714,563017030409134125),(720,53330676531248),(721,117651435364375),(723,9335065929423644672132),(724,9445746393866840514580),(726,5839167541),(727,1139528367697559616),(729,126458065199188),(731,21104030036376312445122396702735024172),(734,2576175530365655480172649411510297),(740,4685972942113311342617),(741,143617669242685874627529613333),(743,9372026984762030350542),(749,563003285574426692),(750,860288146155643045),(751,1751935993403334700),(753,572025875844210733),(754,77077913371533558110601384),(758,1966310),(765,77078356133924276428005582),(769,122106193817057960648998944),(775,1135030266232520913),(793,1130522268155822230),(794,83572884037685),(799,9445881507353825304736),(800,9076816018191838306482),(806,633901773380059439514267467926),(807,76472749431401102286930054),(808,74356280566225577106915463),(809,16980295892),(818,819738705199775877),(822,38387453493360987906490416),(825,68725986730004),(828,7969952809927987896372),(829,1085494519159070935),(844,213856219611140),(845,831933489464146074151954939920),(846,216055242866692),(847,218254266122244),(848,1153027620096827559),(849,213858904293420),(850,222652312633348),(851,279803768539697356875224891396),(852,77077544414123640489361580),(853,567522276753776686),(854,77380661434343326463181007),(855,3186967),(857,53332622876737),(858,4095636601008636354566),(860,3252517),(862,3350821),(863,3186983),(864,30829748429675369062522886),(865,30829305680793252013326340),(866,2361467000100808409132),(867,47832447107091),(868,217707194990636),(869,222657145061452),(870,222105241501740),(871,224854020571180),(873,3187007),(878,1040455223410819208),(879,2555893122877587136624299470110759),(881,3219781),(882,3689754181594427990020),(883,3318085),(885,1148544913740849359),(886,3285319),(887,103366039478324),(889,3318097),(890,217709342736460),(891,3318111),(892,9664471073),(893,4132476041012858945552),(894,7969961827575019020423),(895,563017029469773901),(896,140202833862860),(897,68723168157721),(900,633902378359595188228338614447),(902,38388006963242141405921340),(903,17593863946245),(904,117111210000518),(905,1148557008301646014),(906,33854018585804027250196524),(907,972865490711117840),(908,1148538315999994054),(909,18135842856281025699545094),(912,126459139260440),(920,563003286044237856),(921,9076667379610442629286),(927,77077323008161510090875033),(933,77078356133923174768345140),(944,1031448573777354885),(945,1148550411634647175),(946,1013427578131185728),(947,414377898519330841),(950,15436906664),(951,968358042658816132),(952,30830818381368988665061396),(954,1148522370865455127),(955,562979093835259945),(956,127008962699430),(957,972894631259168916),(958,130300517253180),(959,8522967772538641768473),(960,19647332212725034982252566),(961,1040449725718012039),(962,999917878962077875),(963,127008962543725),(964,1139528367697477686),(979,15101231191),(1010,463924093772251215),(1011,131956831862838),(1012,382835107532316694),(1013,1107989974219931700),(1014,69827377741886),(1015,51682885672982),(1016,563009333223923780),(1017,314470925601283958557255327788),(1018,963853893275656326),(1019,8117540287063797211188),(1020,382838957366747161),(1021,103366375276596),(1022,172880058922299996417120099891054009958404),(1023,1108016365720461478),(1024,132506655170765),(1025,436896996301938708),(1026,572024230267854903),(1028,572017630178107414),(1029,51682885394454),(1030,34088551882774),(1031,968391031027605556),(1032,50583374045204),(1034,69827377725500),(1036,972894631594336308),(1037,32989040255001),(1038,8523364151436378431641),(1039,8744711522236567945300),(1040,139103657705574),(1041,1153060604707446836),(1042,62128917159968),(1043,572010483352567863),(1044,106113677860960),(1045,139100905914420),(1046,1148557009375428796),(1047,3136252766444759228436),(1048,119307280056406),(1049,609131789255725618004038811783),(1050,1139543212245663940),(1051,1148557009375502524),(1052,68311392817365298125914152),(1053,4686035998007666155573),(1054,1040450275608510614),(1055,69827377872990),(1056,30240126828564),(1057,572017632124526614),(1058,118210855846020),(1060,53332018757652),(1062,125354526449688),(1063,69827377619015),(1064,69827377872958),(1065,1153061709319864508),(1066,1031448024155627655),(1067,1107986125392363572),(1068,572025878461554743),(1069,7969795168547397214260),(1070,126459139850336),(1071,74357830268372002803097750),(1072,135802303709236),(1073,3172948079714691497988),(1074,9445602264931716177972),(1075,124807187562548),(1076,1787975784867209222),(1077,4686035998007800537120),(1078,124805576818740),(1079,3320765255823988736044),(1080,77078245457959033134047404),(1081,968374537145360519),(1082,117110606028852),(1083,554643080323162441116197126169),(1084,1107986125593690175),(1085,9445872513898734166068),(1086,990910129816936500),(1087,1148522370866495638),(1088,8412710711890688999622),(1089,9408879913571680878758),(1090,139103053717710),(1091,824251650474549300),(1092,9408978994411810750516),(1093,50583239294995),(1094,118761014739080),(1095,968378385771446324),(1096,9445872508950931939516),(1097,131956697399320),(1098,571992890495336480),(1099,100617327526020),(1100,125909182669013),(1101,9297843613625530097688),(1102,9445746394417000456352),(1103,1085473624411111560),(1104,121508719485053),(1105,9408924968812025708757),(1106,9335137999664482885840),(1107,116010759012502),(1108,68725181480985),(1109,1139516820878950452),(1111,1148518521434718260),(1112,3136185197056112009221),(1113,1148550411634614491),(1114,1144045712428294318),(1115,1139516820879081524),(1116,9297807599672186118169),(1117,68726725288027),(1118,9408979020803646873652),(1119,563009333559468052),(1120,51130982113313),(1122,118207768879236),(1123,968374536339898420),(1124,100615582834820),(1125,572025879736918108),(1126,9445602263833949544608),(1127,69827377766453),(1129,1040449723704950919),(1131,972883632652992657),(1132,571992890495352870),(1133,972861641278545941),(1134,125909249728676),(1135,563012082606710829),(1136,33854018585810625662386222),(1137,68725651185689),(1138,103366375145524),(1139,968366838886064180),(1140,2140029502323630850052),(1141,1085494518890586238),(1142,972894628775878708),(1143,32989040255012),(1144,9445818439364641030196),(1145,572010484829143110),(1146,9408879931166081867983),(1147,139103590695117),(1148,34088551882790),(1149,8523220012053610373207),(1150,9076667379610174193814),(1151,8032641370782863038724689525047302),(1152,69827377856604),(1153,571992890495377446),(1154,1139528367697231896),(1155,990910679572848773),(1156,8855464076159572877366),(1158,1153054011731607725),(1159,117107988676660),(1160,21103969142100037119945102567420575788),(1161,4685909891719534927897),(1162,97311141625888),(1163,9076811514592278274183),(1164,67626139820052),(1165,1144038014773264510),(1166,77380550699847784177467564),(1167,563000535318700052),(1168,83015275585556),(1169,7969961801733610037300),(1170,8892362091552226476165),(1171,81919790981188),(1172,77077322904565521367334964),(1173,69823804956922690162450582),(1174,2576175541549510750351607013744722),(1175,382836208453320729),(1176,8523395679932774555780),(1177,4612100396326712680473),(1179,9408979023553701093428),(1180,68725651431484),(1181,563000536661000252),(1183,1031427680103465012),(1184,382835108740366361),(1185,1139536611148628020),(1186,8302025742199402209332),(1187,69825297104947),(1188,1031430428882575412),(1189,968358592548855860),(1190,572010484829167686),(1191,8522967772538641825847),(1192,122602056810528),(1193,38387195225429858958237718),(1194,9335065929424986906676),(1195,9224227824150620070042),(1196,84122639843380),(1198,30240126844950),(1200,15033565217),(1201,959370086669557812),(1202,247727118711201797),(1203,68725986730009),(1204,563000534983155732),(1205,1769943792292634630),(1206,117108257234996),(1207,9224480046622218576019),(1208,53332153114644),(1209,1764713253186938012756388855562244),(1210,9372080965826292457557),(1211,999917329071923353),(1212,9371513496330056687701),(1213,4649007398023202455628),(1214,1013402835629580436),(1215,8449559153043764707381),(1217,9445877012551230136485),(1218,1884201),(1219,1148550411634450625),(1220,118211795263540),(1221,959382179619577908),(1222,954846694020915332),(1223,1031424931324395572),(1224,68725181661204),(1225,139650863194285),(1226,1040453574142926998),(1227,106115691372716),(1228,117657945956485),(1229,1085494519158644788),(1231,127008694296791),(1232,972895730301067411),(1233,100616321007668),(1234,9408965501208202059959),(1235,69827377668161),(1236,1139543209829343284),(1237,959372834844647476),(1238,562985691240636452),(1239,77380661380305078736838828),(1241,135802303840308),(1242,972869339471618183),(1243,1031424930250530868),(1244,9372053975568166846516),(1245,1040457421293019302),(1246,9445872500154570481824),(1247,572025879736918076),(1248,609136323133165828765366542398),(1249,1884328),(1250,77380661434346623454306356),(1251,1040435979809603759),(1252,121504558719036),(1253,68723033800729),(1254,77077913330979720786182196),(1255,1148524020133937318),(1256,972894630654926900),(1257,15101247700),(1258,534852968419571580972435554436),(1259,9445872513900143747260),(1260,1031430428882436148),(1261,9335065917326802190388),(1262,1040432130579152948),(1263,1031427681043161140),(1264,77078356030321140274765876),(1265,35737685065760),(1266,77380661420849018577494191),(1267,1153054011731746992),(1268,1139536062601035828),(1269,125909249073204),(1270,9408852906269715513494),(1271,1031445275242807444),(1272,16107995177),(1273,15032918049),(1274,1085494519158972589),(1275,9076811514592278274198),(1276,9335165016312028405812),(1277,9408979020804116873268),(1278,9113718510236822872116),(1279,116551789518869),(1280,1085494518890553540),(1281,9445872508950931685428),(1282,1148541614467260563),(1284,69827377725505),(1285,1139537709519003701),(1287,98417364869254),(1288,1013430326977044532),(1289,1085491219751551112),(1290,137999716352052),(1291,132506520928461),(1293,9076694401206528942132),(1294,7969952790684990742580),(1295,68725181653069),(1296,9408924972110761820336),(1297,959367336950964276),(1298,8892371098751481217159),(1299,1135007166018068534),(1300,77380661402831873436532908),(1301,1135033556780195901),(1302,563003285440143392),(1303,436884902144081945),(1304,9076770979995400216723),(1305,138553499295951),(1306,8855446084306689687696),(1307,1153054009718202557),(1308,8412688191692588884104),(1309,32989040254996),(1310,104465886683271),(1311,1148518522240204950),(1312,131949717749847),(1313,9371909829592087273534),(1314,118208238657588),(1315,7969817686545534091396),(1316,633902075796053849198806286529),(1317,7785390790849267400756),(1318,247720521171632135),(1319,139654084722814),(1320,131956697645110),(1321,9408924972109620846768),(1322,1153054011127603376),(1323,38388006891177951707627582),(1324,1040449725382467729),(1325,77380144799411771899838671),(1326,14646962506250126950404),(1327,8523395679382884892825),(1328,51682885427219),(1329,98410451886102),(1330,8191327264458147291289),(1331,46733271146501),(1332,999917328870596761),(1333,38385424153325907137044505),(1334,549493036447866899),(1335,238718270792998917),(1336,9408924967160811806892),(1337,210474894029341685010047090692),(1338,1148550409083945012),(1339,1787959290313760772),(1340,8302007716801951080500),(1341,140202162692303),(1342,9408965510005369061569),(1343,1085486271747956872),(1344,819738705199800454),(1345,3173083187703512612868),(1346,212944427136656475319624056836),(1348,571987392802971689),(1351,53332421550148),(1352,77078356178959722744570049),(1353,572010485097603104),(1354,117112150016204),(1355,9445881522747390746814),(1357,1080994217999442092),(1358,391851654649405465),(1359,105559626096665),(1360,4645216557236566517705732846297222),(1365,9445881522749269713084),(1367,8523364126693675565190),(1369,69822679752751),(1370,391843407506776071),(1372,9335137992516583030937),(1373,139653010940109),(1374,563003285440167968),(1375,1148557009375387855),(1376,120960709206164),(1377,68725651284027),(1378,9408924967162288283820),(1380,69827176046639),(1381,76775866424604137023193254),(1382,8523368657784918950023),(1383,1148557009039663292),(1384,139101174472756),(1385,127008492937429),(1386,119861197504711),(1388,1108007568553975958),(1389,4612122914325856264217),(1390,124807321936022),(1391,9408979020803647135934),(1393,118209782145156),(1394,292764215503224854),(1395,68725651152941),(1398,1013429777422925957),(1401,118209782268051),(1402,69825297080375),(1403,8449568166842706763911),(1404,9408924972110560370878),(1405,1157494381789184064),(1406,1148557009375371469),(1407,130857387729111),(1408,1148550411634622679),(1409,103908211408928),(1411,572025876515348512),(1412,108312969494662),(1413,76473450488747290592059524),(1414,631425591586592153365460287678),(1415,127008023158934),(1416,69823436044575708527648904),(1418,132504104681649),(1420,76170591758970140204089492),(1421,963853888912793621),(1422,1148557006153785504),(1423,15436906537),(1424,33853944789827131569438764),(1425,1867817),(1426,563003286044188704),(1427,8523409190731657035909),(1428,1148550411634647206),(1429,127008761110663),(1430,571992890025566240),(1433,9408947493957323702462),(1434,972895731106373767),(1437,9408947495606255362220),(1439,309514329667076999896604573728),(1441,9445872508951535780027),(1442,563017027993190445),(1443,609133602681357536392912240786),(1444,68725987065888),(1445,8523287566048020906046),(1446,69827377741871),(1447,563003284902903825),(1450,9297978721614351212598),(1454,118208238657671),(1455,68916741666348989961797764),(1456,8412688191692588777604),(1457,74357461319984127709347974),(1458,1085486270740832391),(1459,72543814291113554859917448),(1461,8412688191693260423366),(1463,633902378359595187678180262094),(1464,1010196855121254340687550840876),(1466,999917878961954951),(1467,8523395679932774531204),(1468,9408974517204422500559),(1470,972865490711117959),(1471,1144046262788169902),(1472,255033179546553311831286497284),(1473,8302003220901925413017),(1474,1148541614736023735),(1475,1139543212245393596),(1476,2089231806845254059076751080964100),(1479,563017029805056045),(1480,563017030878896181),(1481,123709890928846),(1482,33853944789819433645621292),(1483,563003285775695937),(1484,563017030140936269),(1485,1035950524204638342),(1489,508960090381541455),(1490,68723168157716),(1492,9445872513900143747292),(1493,106115557081140),(1494,77078356138419077612617814),(1495,125358687789142),(1498,1153061708514320560),(1499,122606351818844),(1500,3689691126247949647876),(1501,1139531116745236676),(1503,88517196365916),(1504,103912372674652),(1507,129757876101284),(1508,9076770979996407218326),(1509,74357424264358147099312296),(1510,14295203927),(1511,8523368657784918974599),(1513,138552692973661),(1515,1035925232349929606),(1518,1153054011597529264),(1519,563000535318634528),(1522,391858252256043033),(1523,9224480049372071608498),(1524,990910679573217413),(1527,53329870921750),(1528,436884899660742676),(1530,77380661402831324217827543),(1531,9445881516150320775343),(1533,9445818456959444811991),(1534,1108018014988288207),(1535,140203236540623),(1536,9445881521099398504670),(1537,130857387704535),(1539,9445881516150522241214),(1540,35737685082132),(1541,53332018733109),(1542,46733606707253),(1543,4612122915425703338009),(1545,968366838886088852),(1547,1031443076219551892),(1548,76473450434696951191093424),(1549,901254202544546668358113001492),(1550,68723033915417),(1551,127008962683044),(1552,129757741752484),(1553,4685909894469454929945),(1554,972894631594926228),(1555,9076798002144061571207),(1556,4612068860133533720601),(1557,1139543212245663908),(1558,14646962521644095184919),(1559,4686035998007800373303),(1560,20937876489857849469331680205572841497),(1561,35737819324436),(1562,139102651064525),(1564,1130525566757953671),(1566,68723839320089),(1568,9335137998563561709737),(1569,139653413634174),(1571,4132561619850535206916),(1573,37783064370525569775231029),(1575,8302007728900203028615),(1576,1085493419378417797),(1577,127008962543780),(1578,571992890830938160),(1579,1148538315999994006),(1580,972891882614456455),(1583,7969930297429825101957),(1584,130857387614374),(1585,571992890495377430),(1586,562985691106394148),(1587,127008022667411),(1589,129757876101316),(1594,1040450275138723976),(1596,8228220748206714683528),(1601,9076798003793396162710),(1602,8265100717856723771444),(1604,1085491219751534728),(1605,105007722962976),(1610,1148557009375502556),(1611,1148524020133838998),(1620,97311141642300),(1622,1085473624411127961),(1627,562985691710398496),(1628,8744783630414852522182),(1629,423386197419933718),(1632,139650796011693),(1633,9408979023553701093565),(1634,1040435979809603750),(1643,79171347292193),(1644,83569393803297),(1645,105565935550637),(1646,563003285440069692),(1647,15101280465),(1648,572010484829044787),(1649,1884261),(1651,1108017464158240809),(1654,9445872508951536099516),(1655,563000534513369133),(1659,68725987065921),(1660,9408852905718818726041),(1662,35735805804564),(1663,1139532216055480524),(1667,1148550411634647255),(1670,1884388),(1671,125908511531156),(1672,1148557009375518910),(1675,572025879535558743),(1685,77379554481078466382405785),(1686,572010485164728352),(1690,436884902009765913),(1691,77380624486822979638263982),(1692,1139543211977056432),(1694,77380144799411771630887057),(1695,454893802491289620),(1697,1148524020133937302),(1700,1153060606586691772),(1702,391843405828882440),(1704,1842001386330562566),(1705,139103322218702),(1707,9408924968811555397777),(1710,1153054011597119655),(1711,31133160660864922755940356),(1712,423386197419933721),(1713,8301994206003068993669),(1715,8818336396986193051784),(1717,139652338819167),(1718,139646366089276),(1720,58337607564899076342235230),(1722,999917878961823879),(1723,999917878961578119),(1725,3763487110841554223108),(1727,1022438075987951764),(1730,7896165820435117408342),(1731,1085498366040055973),(1735,9445818463005819134127),(1736,572013781216305199),(1737,999917878961954963),(1738,1139543212245655728),(1743,999917325045055623),(1748,15089828512194930057237),(1749,8389304373),(1751,9408965508355497320620),(1752,1139534415213011077),(1753,120960574496901),(1755,1022421581635739802),(1756,391847256133115929),(1758,563003285440184340),(1759,572025878663061566),(1761,1108016365720846471),(1762,9076766458802244731033),(1765,382835107062530056),(1767,7969952794534355206277),(1769,9445881521099197178046),(1770,391843405828792327),(1774,959350843269759108),(1775,968391028141875336),(1776,7969961814378463568008),(1786,68726725238869),(1789,4612122914324849532953),(1790,69827377856572),(1792,382843355748802585),(1793,17114986961677228093904426061900455940),(1797,549493033964593171),(1798,68723436593188),(1799,572024229798355023),(1801,8302034753247283642528),(1804,68726724976693),(1808,725148265993715797),(1811,972886384317628497),(1812,91813382119477),(1814,391835709247488007),(1820,572025877991931983),(1824,14462814842529937571886),(1827,68726725025851),(1831,6752310062980900307046),(1832,35737684967444),(1838,22541666254865),(1841,9076667379610442629270),(1844,1148550411634647238),(1845,1139543212245418148),(1846,382836208453361669),(1847,68726725247027),(1848,4612172457768839995430),(1850,1035927981732978822),(1852,9408979020804116955332),(1853,53330676514864),(1854,1157564208629153856),(1856,9445881521099398504638),(1858,1319609671501783044),(1863,1148557007965921332),(1865,138546988810332),(1867,106113677393944),(1870,68726724984883),(1872,391858251249393671),(1873,563009333223759925),(1884,1085493417432424617),(1886,572010484829167648),(1894,563000534983155748),(1895,37782953708079374922121269),(1898,19647295310230786880356356),(1899,8412399899736201928725),(1912,77380661380312225092722871),(1916,1148518522239320087),(1917,3136266277794537988117),(1921,508942495712141344),(1931,1157557610485874752),(1932,572024227247915055),(1937,722987209224346665920328048644),(1938,722987208043732520057752944644),(1940,954863736451145863),(1946,382843355815747604),(1948,126458870956128),(1949,29319956398883712532529156),(1953,12483657775),(1954,68916594074382001775902852),(1956,132506520756388),(1957,1139543212379906212),(1958,1008928926910283980),(1959,633902378470176563582182523068),(1964,135805055565988),(1965,8486322021958314688646),(1966,37782363340203724858834988),(1967,4648867771589668995111),(1970,5192893614550836907584111668412592),(1973,936862535100989575),(1974,722987208486467894123423760388),(1975,9335137994716412084388),(1976,1085491219885859022),(1977,132506252427473),(1982,1139540463332327612),(1987,454910297111830548),(1988,9408979020804653899959),(1991,9408879935012359037100),(1998,1035911484024725525),(2005,1867944),(2006,1376369),(2012,8523265059048020844697),(2014,100061396803607),(2015,139654083887145),(2018,247613700556247612757293187076),(2019,131956697989216),(2022,1867889),(2023,1966308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2725234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c225838301d1 0xddc03f846b08e6 0x107c57b407f8236 0x112c1e4897f001a) (w 0x107c62c409986ee 0x274400640a98792 0x962056c37700fe 0x2062054c0a90856)) (q (w 0x2b2074c9eb0c2e 0x1fc07483770152 0x2b6238873c8153 0x154c3928e5d0ed5) (w 0x226408d8411015a 0x10d425f8c170172 0x2744074800d04b2 0x11241bb807f08d6))) (q (q (w 0x17ac0f441718152 0x10c0278171084a 0x2744074800d04b2 0x1c920b8c37700fe) (w 0x2b409581570df2 0x12fc05c88990236 0x96423584350822 0xedc0298449182e)) (q (w 0x3a4054800d02e2 0x1fe1bb807f13a2 0x2a639781650e3d 0x14aa056c11b06d5) (w 0x2b2054c11b0152 0x3a621a80ad82b6 0x12fc224805d13dd 0x10d405480e90e5e)))) (q (q (q (w 0x10ac1e4811b0822 0x2e4172405d883e 0xfe2054c29d1d9a 0x14aa074c6870656) (w 0x1d7a056c0ad09aa 0x104405641719202 0x22e43a240ad886a 0x1cec0b2872283af)) (q (w 0x15620b2c1d70076 0x16647358425063a 0x14ac25f875d06ee 0x2b40b2805d0822) (w 0x46c03f8493086a 0x17603f849d0eaa 0x2b603f849d0ea9 0x3d6a0b2c0691ed5))) (q (q (w 0x5941da84031b5e 0x1a1c52a41658b8a 0xbac05441d784de 0x7762798b3a8153) (w 0xed4020803f058d 0x18f450b83c8842b 0x13432842598c22 0xa46144861c809b)) (q (w 0xade2ce81990ac1 0x210c427856b11c1 0x13442618d611226 0x13ec6df89010642) (w 0x135448042e581fa 0x1fc24987c3063b 0xd2e2cc858b015a 0x175c08d82e50e5d))))) (q (q (q (q (w 0xb96056834b0b16 0x244c421856b0fb5 0x1d1407e877f1ac2 0x16641a584fb05ca) (w 0xd82172c0ad0236 0x3f46b0891312a6 0x310429d434b89f6 0x3341a543618f86)) (q (w 0x72c1b0803b0e8a 0x1efc6c88b8886d7 0xd2e13d80cd0696 0x110c7078b990645) (w 0xd2c39d874109f6 0x178c70686070146 0x210414a836b0c5a 0x46c0e5842504f6))) (q (q (w 0x2b402e807f0926 0x5ec2ac854518d6 0x28e1bb82e50ac2 0x1efa191c1470e89) (w 0x1ad21a5c7690b02 0x244c27a8843034e 0x1f6c3168cbb1732 0x1d2407e84fb0b02)) (q (w 0xec27d83230076 0xb9463580a30696 0x1fc249811b06ee 0x148c23b40a3815a) (w 0xacc3028e6f17ca 0x18720d3c0fd1ac2 0x319431584b1139a 0x39bc32287370792)))) (q (q (q (w 0x8d425f8a53034e 0x2a5455081a3045a 0x39a42f2861f1652 0x1d7c2c58bff0ec6) (w 0x31ac4fa875d02f6 0x270c2a38c1f1002 0x28c056805d06ee 0xb9601d811b055a)) (q (w 0x32542f7840919fd 0x166457e8e790cfe 0x182c599432386ee 0x124c172875286d7) (w 0x26b420b42e580fe 0x124c3a9438382f6 0x168c39743f980fe 0x14c13781e4880f))) (q (q (w 0x2e40938bf10e9e 0x192c35582b083cb 0x7946bf84bf1cde 0x1d640d381a30352) (w 0x162c203872f0eba 0xec051805d0ac2 0x2b417283f90a8e 0xddc08d807f0926)) (q (w 0x1d3c0ee8c30834f 0x182c3ae87590706 0x1b7a0d4c4170a8e 0x9ec0bd82950706) (w 0x6a439741dd882e 0x28c056811b034e 0xec17283771d72 0x28c3af41a787f2)))))) (q (q (q (q (q (w 0x112404c41a7834e 0xb9c4b58e408133 0x7743ed8b890356 0x68c59489ef097e) (w 0x257414a82210592 0x2e405e80cd1b72 0x1d7c0bd803b1082 0x105c04c827b0146)) (q (w 0x285c172876111ba 0x28e1fc80fd034e 0x105c05183eb0e89 0xfe401d81a711ba) (w 0x2b408d82e50396 0x21c418589568147 0x18f425884b514e2 0x1df42b040bd8666))) (q (q (w 0xddc05482eb02f6 0xec3a2845f097e 0x46c03f84930e76 0x1a1c0eb80ec834f) (w 0x3ae408d8663017a 0xbe2076c26f06ee 0x1d1c27d852702aa 0x69c39b826f01da)) (q (w 0x1cec39a803b0e8a 0x2b403f84930236 0x1d4a076c4bf0146 0x162c2f985b11a2e) (w 0x1d7c3ae826f1202 0x2b402e807f0926 0x6a61af874c834f 0x6a43cc80bd0791)))) (q (q (q (w 0x69c34381d7176a 0x3ae425f80a3015a 0x31020d3c26f06ee 0x69e02e81a70b32) (w 0x5ec1b08b1b0539 0x190c2cc8e6b0076 0x1fc249811b06ee 0x22d41da41a980ba)) (q (w 0x17e42f781df04b6 0x2a43c541ab8d26 0x76c15f40a98f32 0x1bec02a8f3a83af) (w 0x4a4387852707da 0x56c27a800f0a56 0x17141e483cb030a 0x75c56e85f301e6))) (q (q (w 0x6ac0548333017a 0x1584305861902f6 0x175c08d855918d6 0x28c02e849d0926) (w 0xddc75c845f097e 0x69c05681a901da 0x19143ae405580fe 0xa620d5c4bf0c56)) (q (w 0x155c30e82790192 0x162c22f817b0356 0x1fc07681a900aa 0x1f0c61187a88357) (w 0x6ac311875f1202 0x12fc05184930152 0x6a4076807f08be 0x1542c581a7015a))))) (q (q (q (q (w 0x10cc29340a982f6 0x171403d8daf09e6 0x12fc05e83c902ca 0x2a7c29341658c22) (w 0x12fc24981651ad6 0x1e64751878a82cb 0x2a460f88dd02ca 0x6a402a858b0b36)) (q (w 0xddc75c80ed034e 0x28c056805d00fe 0x1a1c3a74055897e 0x2f41e485c50cea) (w 0x3a8c3af86110666 0x1d343ae84bf1202 0x23742b0858b0b3a 0xddc7ac8f491cd6))) (q (q (w 0x1ccc34940a98146 0x17bc305861917ae 0x3a4a076c5590be6 0xe4420280ed0b16) (w 0x67401083b5000e 0x12fc02a805d06ee 0x1fc24e80a90ebe 0x2f9c15c892a81db)) (q (w 0x6142a388fb0c4e 0x3b41e483a10966 0x46c22f80ad0ebe 0xddc01083b50122) (w 0x1c03f849300ba 0x3b602a80a9033a 0x19f430a89990581 0x2f41e484050806)))) (q (q (q (w 0x24407683330c46 0x6740038021076a 0x46c02e849306ee 0x24602a80a900fe) (w 0x175205ec66f1795 0x182c30c80bd1466 0x8246c385590bf2 0x2440f989f50b3a)) (q (w 0x1fc02e849d06ee 0x394202ac0550152 0xc8c04583a91636 0x46c22980550076) (w 0x17403f84930bae 0x28c3a680a902f6 0x263c05789c280ab 0x1d3403f805508ce))) (q (q (w 0x28c3a640558146 0x2e6c2e2836a8123 0x361c05e85f88147 0x15642b086190412) (w 0x7cc75c89f50b3a 0x244311805d06ee 0x13602682148153 0x1a411f80490769)) (q (w 0x6742e3825b035e 0x186414588dd03f2 0x188c02e8377009a 0x12604880a90666) (w 0xccc311885f0339 0x1243fa80910152 0x2f608d807f0926 0x2372051c0a30741))))))) (q (q (q (q (q (q (w 0x1243fa80bd15ba 0xccc03f84930236 0xed2024c0910152 0xa400f88dd0146) (w 0x124c1bb8049000e 0x2a4199805d00fe 0x151c0dd40498122 0x118404880a90092)) (q (w 0x2d243a2404980fe 0xe1c67082988147 0x4ac05140a9830a 0xed41f980530df2) (w 0x46c0c284fb0152 0x1fc24980b900ba 0x1243af859902f6 0x15642ce819d015a))) (q (q (w 0xa646e802906ee 0x2b4193811b0309 0xddc0bd807f0926 0x28e014855700aa) (w 0x202c18980f315b9 0x17fc05184fb0cd6 0xa405c80910532 0x2b4024875f02f6)) (q (w 0x39ac2aa87448053 0x46c05683770052 0x28e4b3875c8093 0xddc0148e6b0092) (w 0x23cc1a54029815a 0x2e6c2028daf0ebe 0x1c01083b5070e 0x2640ca859d17fa)))) (q (q (q (w 0x1834309843b152a 0x27bc46e8559142e 0x124c1bb80291afe 0x154056805d00fe) (w 0x54c02b40298122 0x1f0c3b987a90e56 0x1be442885270e8a 0x18c01e840f0b62)) (q (w 0xed43af8d6b01e2 0x1341c983130666 0x112c54a8599001a 0x156450b89eb0c1a) (w 0x46c6bf89ef131e 0x154056805d093a 0x175c04e8377056e 0x124c0488029050a))) (q (q (w 0xa847be403d80fe 0xddc2cc8e6b0ab2 0x12601e802900aa 0xccc02aca430ebd) (w 0x162c18e40578626 0x182c31185590ebe 0x264026890e8133 0xddc15b805d00ae)) (q (w 0x2b401e8493050a 0x1d7403f80910052 0x363c41540298092 0x18c210403d8caa) (w 0x262406f800c8093 0x13ec0a3404d9a1e 0x176301834480af 0xfea031c685180d))))) (q (q (q (q (w 0x13442618201160e 0x2e440b38f190692 0x1fe31682eb102a 0x19a2048c4f70e61) (w 0xfb467b40998906 0x1924317852b172e 0x14e2056c4d50153 0x7f447740bd99be)) (q (w 0x3c61f68b7081db 0x20ba0a3c49914c9 0x15642ad836702f6 0x34428c415381a2) (w 0x61606b84aa82cb 0xde47c80371019 0x1b920d3c5ff19dd 0x115c22c83cd019e))) (q (q (w 0x6ae49382a88353 0x6ee006837b18bd 0xbac7518ecf19b9 0x3641b641d7899a) (w 0x1a0405880bc83b7 0x2242058c4970a1e 0x125c2bc40bd89d2 0x77e0a0875283bb)) (q (w 0x34ac55c83c50791 0x5bc4de84e70236 0x796329868f0946 0x79439d803b1209) (w 0x184c296848483cb 0x85632d86610c12 0x167c5ee83551a91 0x77214ac68f1402)))) (q (q (q (w 0x1a3c29081e51d2e 0x10a41ca83b083bb 0x120f2c49707c2 0x7960f2859f0b4a) (w 0x14d420e838f1971 0x1992150c09f092e 0x48c1dc42b78012 0x85c4ea89f90192)) (q (w 0x169c150800b089e 0xf740798155056e 0xe3c20e848d053e 0x1a3c15681e50a6a) (w 0x48e24b81dd023a 0x79616c881b15a1 0x1a3c1c7829f042a 0x856091849703ba))) (q (q (w 0x14d427481e50cc1 0x7743478123042a 0x12e20eec6530247 0x1d42091c1dd0246) (w 0x2c2c32d41dd92da 0x2b4415241e593ae 0xaaa14fc289042b 0x232452542a18322)) (q (w 0x288c4b68945120e 0x196c54d865c856f 0x26619080988573 0xfd2105c20b057d) (w 0xb961f785b90a02 0x1d2217cc01f0621 0xc6c10f430b93be 0x3d407c8698843f)))))) (q (q (q (q (q (w 0x372c01981ac8623 0x1adc35f831112ba 0x2d543c641ad9e46 0x1ee400187c48623) (w 0x1e34253878e863b 0xe5402f43238f22 0x6b613d81ac80bf 0xc9e1e183c709d9)) (q (w 0xd2e091801d0f1d 0x1741828ac91659 0x2d3c04886cb0782 0x2f2202ec62d02d2) (w 0x206400688c5072e 0x26ac08d89fd11da 0x2463a98447092a 0x12c44308ad109dd))) (q (q (w 0x5bc0218d771792 0x25b40878b7d0276 0x21f440783df092a 0xd7e49b874a860b) (w 0x19da0f5c1eb0e91 0xd8628786891252 0xdf416c84db1ad9 0x8450a838106c2)) (q (w 0x126409f875d0ea2 0x3843aa816f13b6 0x32048c0910ea6 0x1d5424c816f1246) (w 0x21ea048c7530122 0x121c3198abb1e9a 0x1c4a18b5e86c3 0x2b3a1b5c067072e)))) (q (q (q (w 0xdb65688e8f07ca 0x2d721bec4170e91 0x1d4c048875502de 0xe0630d82a48123) (w 0xe0e0068c670eb1 0x319c006439380ce 0x36c14482a68753 0x1cc033800d076b)) (q (w 0x1d242c08392878b 0xe4e3a983c50042 0x3844b68a1b16c1 0x444447813b0abe) (w 0xf163a9849b0c52 0x65a1e5c951090d 0xbc3b641978602 0x1f5a017c49b01c2))) (q (q (w 0xbc3a943cd902a 0x21b2017c753118a 0xe543128b63155e 0x43c017800d01c2) (w 0x1d4c1c983c50216 0xf1642283ca805f 0x1be407080db09aa 0x126c01788d70276)) (q (w 0xbe1c980910ea6 0x192c1b3858b0ac1 0xf2e16c83939276 0x223c09a835306c1) (w 0x2b444728a1b0222 0x36c14f43618c52 0x12541828440853f 0x2b443a8830592da))))) (q (q (q (q (w 0xf76017875d0ea6 0x1a8411e8c61163d 0x2e1c1ae89e90676 0xd843a4868d1352) (w 0x29142908ad1060a 0x14ac20c871e86c3 0x5ac1b0875b099e 0x2441ee8a4502aa)) (q (w 0xd863a9802f0eba 0x8340cb81351261 0x2a5c548832b06be 0xc9c1e48f4d17ea) (w 0x1a0c747863706da 0xc141b08621126e 0x1d4c017875d15a2 0x320a017c0910a42))) (q (q (w 0x4b419383c91e9a 0x2c744f08e8f06da 0x4d63108c851112 0xaac106c12d0789) (w 0xcac1a6818b032e 0x291424d88e702aa 0x148409a875d09aa 0x554070820c832f)) (q (w 0x19d2106c49b11ce 0x2eac1ac83551ace 0x340c882a1142a 0x65c1068c13021e) (w 0x135452288e700fa 0x188429081350eba 0x6444228b60826b 0x126c03e889f13b2)))) (q (q (q (w 0x4d4048419791ce 0x1d4a09ac753005e 0x14840178c85032e 0x133c3a841978122) (w 0x304a182c521190a 0x121a150c2a10ede 0x34422836b1576 0x291415080e1025a)) (q (w 0xa7c5688c850936 0x160c1e6429f8a42 0x8343ad82a105b2 0x239c522807d13b2) (w 0x65c182829f0eba 0x2443a9802f026a 0x24606d84e0805f 0x122a09ac11110ad))) (q (q (w 0xe042454197908a 0x10e087813b0086 0x1312106c01703b1 0x1854152429f8bb6) (w 0x1d240c580e88543 0x3a63ab85850eb6 0xcac0fc89e506b9 0xc140cc80e8860b)) (q (w 0xa8443085d70d0e 0x3a615282870556 0x3eb4074893f1f9d 0x3eb2074c0e90eb6) (w 0x6663ad8fcf127e 0x258c152c7a7005d 0x21ac1398d70860b 0x9ce316802f1c42)))))))) (q (q (q (q (q (q (q (w 0x128433c84d5177d 0x1d546b582730ea2 0xbc23a80e90332 0x1d42139c0e90ebe) (w 0x1a8465681e51316 0xd7430d82870676 0x1a344d488ab042a 0xbc139875d098a)) (q (w 0x66407482ab0542 0x2334143830481d3 0x664074816f0d22 0x23b415240e98556) (w 0x25f45be8a79001a 0x120ccc4a302de 0xbec18089491f72 0x3ce20f2c75b1f5a))) (q (q (w 0x162c31e8dd30a3a 0x24742f885171292 0xb645d585c717ee 0xbc23a8ad10eba) (w 0x2c54180832b176a 0x66407482fb03ca 0x192c5d1859083cb 0xc4c02a427389aa)) (q (w 0xbc23a88650eaa 0x6640748ad10eba 0xf4202ac16b03ca 0x135469642a188ea) (w 0x1d74150802e854b 0x25840f2875515a2 0x156074819900aa 0x1d6a0ccc1990ea9)))) (q (q (q (w 0x2b443ae82d904e6 0x2eac10c802f0332 0x15607480550d0e 0x66402a841b0ebd) (w 0x3a4568875d05b2 0x15405c899080ab 0xbe017843d098a 0x772032c0650e91)) (q (w 0x1472017c055005e 0x79c3a4405585ee 0x6662e18c6081d3 0x2b520eec88d0791) (w 0xe5c2238c350c9e 0x79e24c873e83cb 0x2014139c3f70e29 0x9a150c5ff128e))) (q (q (w 0xc41a2837f043a 0xba409581250692 0x6bc10540278192 0x221c377801f1056) (w 0x295a105c191050a 0x1c7a10ec4c709ae 0x56439742fb82ba 0xc9e66c8754860b)) (q (w 0x274a19dccd70ea9 0x1c7a1a6c49f0932 0x424006815d00d6 0x55409c8b7d027e) (w 0x4f403082fa80d7 0x1ac4b689591e52 0x1864f98155069a 0x1ae38e81670e49))))) (q (q (q (q (w 0x58e0b181690e79 0x1d62030c0610609 0x1d242c08fab015e 0xbee04f875082d3) (w 0x62c2a4828f03f1 0x277441587fb13be 0x34089844f10ae 0x18a40b488730416)) (q (w 0xa143ae81410ea6 0x82e21888a482d3 0x2aaa05ec68b0179 0xec3c4428f8c6e) (w 0xbc39743058f1e 0x1ae0b1806a869b 0x13120b1c62117e9 0x127444e4359981e))) (q (q (w 0xd8624d86fc86bf 0x18fa1b5c51511e9 0xcc412f436d892e 0xcc659284c484bf) (w 0x27ea1bfc6ff0989 0xa1439943818052 0xf3634289ae878b 0x13121e8c09f1831)) (q (w 0xbac0de40b38166 0xade01782b6837b 0x11b21eec62d1e31 0x195c01e43df8cfe) (w 0xb961c482e4807b 0x91a1c4c17f12e5 0x33c45842018402 0x91e1318748819f)))) (q (q (q (w 0x1d22131c2650e91 0x62c3a4418d831a 0x95e12b87488317 0x1d22132c26f0e91) (w 0x96c3a4426f84e2 0x1de03b874884b7 0x1d2203dc07b0e91 0x1c43a4407d80fa)) (q (w 0x1b6036874880e3 0x1d22034c0690e91 0x6bc3a441918322 0x6c60d88748835f) (w 0x1d220d9c1b30e91 0x6dc3a441b98372 0x63e0c78748836f 0x1d220cac1950e91))) (q (q (w 0x6d43a4407580ea 0x78e0f18748836b 0x1d220f0c1e10e91 0x72c0e341e983d2) (w 0x70e0e581c2838f 0x7120e0c1cb0381 0x72c0cf41c58396 0x6760e5819c833f)) (q (w 0xec20e5c54f0989 0x39ba138c49719be 0x9940f443b18b16 0xfbe0db857487cb) (w 0x126c1f9c07d076d 0xfe60da800c87eb 0x258a11ac2350381 0x189c1f743fb850a)))))) (q (q (q (q (q (w 0x10160db82bc87df 0xa82203c2770d89 0xac415a8281044a 0xfb42548b3e8503) (w 0x24044bd42a18a56 0x165414042b19176 0xa06316831b100a 0x33409380130531)) (q (w 0x86010839e8533 0xdba15ac6051f89 0x3a21cfc45b07a6 0x10c436e43d380fa) (w 0x1ae035812a881f 0x1d4199818d01d1 0x33140c68996882f 0x18a46e2441981d2))) (q (q (w 0xba418480268837 0x1a92013c1590192 0x7e205fc0bf1116 0x3a8a184c26304b6) (w 0x1f41dc441d899a 0x10960db89ce8843 0x3f45f2856912b9 0x37409c44298c02)) (q (w 0x10ce0388d628857 0x32215c1090855 0x1ce221cca47147a 0x2082221c7450076) (w 0x2702224c4751416 0xaf416183130c32 0x189c0db81d301e6 0x291c032800c83a7)))) (q (q (q (w 0x117e0c681e08897 0x173c200857d08c9 0xe543128aff0a8e 0x21fc19a81c48803) (w 0x34633828d15e6 0x4ec039807d00ce 0x1c640ee43358222 0x2dd40e241dd86d6)) (q (w 0xf2428a848686d7 0x5e2230cc5715aa 0x119609d813900ee 0xeec02383e3012d) (w 0x10b41e1826f03d2 0x118409e8179012f 0x9bc0f543c380fa 0x4b430d819687c7))) (q (q (w 0x24415582a301c2 0x4340da8c96832f 0x11861ca8b10821b 0x1062166c58d0599) (w 0x95c0d081f90516 0x6dc0f480e9048e 0x16c0db88a68343 0xa2c184405b8222)) (q (w 0x291a20cc41b03d2 0x644155441b9b9e 0x8c17c446781c2 0x7ac73a80e88047) (w 0xb0c2ee81e885f3 0x6bc0fc446d857a 0x28fc199828b057a 0x11ce13181ea88e3))))) (q (q (q (q (w 0x7a223bc37d1345 0xa346a14483836e 0x91c038845e8953 0x186c14686a9001a) (w 0x109408681b70c32 0x6c00c884088bf 0x237c70c81f08963 0xb8c1c444b38b1a)) (q (w 0x29a1c4c8411476 0xfc423d44b585c6 0x17343ff43f188fa 0x187c22f8425036e) (w 0x12a608484a888bf 0x26ea061c6230185 0x11b407444b9836e 0x13860da806909a3))) (q (q (w 0x139615f80f703c5 0x3ea036c06d07c5 0xa43e540fb89f6 0xf8e3e4885d0afe) (w 0x330a274c5471069 0x12c0e244ed8c42 0x2c5413480c311fa 0xcbc1ae825f04ca)) (q (w 0x2eac0d783c4838b 0xf6c38442698602 0x167c14786591056 0x171c041428f8c6e) (w 0x1884147882b0792 0x6143ce43c5957e 0xb6425f84e3030b 0x20dc1e284ed192a)))) (q (q (q (w 0xf2457e818487b7 0x325416c84bf07b6 0x20dc1e284ed157e 0x144c2268a68830b) (w 0xf6e0c5832a878b 0x2b1401f859d1e89 0x21141e48513091e 0x2e2f0800b000e)) (q (w 0x123e03481b507c9 0x1040fc818b03d5 0x20c1e440418362 0x4c609884708107) (w 0xd442cc82f3170d 0x336c16582b885e7 0x367c0dd42b9866e 0x143452d41bb889e))) (q (q (w 0x52411b80888597 0x159424c8d3d073a 0x1e52044c50d0736 0x743c64149803a) (w 0xae211bc79d0246 0x18dc0f38cf90376 0x103435683fd047a 0x125c287825d1aa6)) (q (w 0x2c638980b10156 0xf40ddcced1855 0x2bc1d141e786fa 0x98c2fc423d8b32) (w 0xdf42b0425d8b3a 0x314442a800c84c7 0x13c41e282f88573 0x21146448b0906ea))))))) (q (q (q (q (q (q (w 0x125c210807d072e 0x136219bca050862 0x16fc1a8ca21121a 0x10e407183c886eb) (w 0x127c0b784a90a22 0xf22071cb85065e 0x1dea181c56d0606 0x4641b186350a5e)) (q (w 0x7e433b89a5048e 0xaf430a828d0516 0x187c0db84250aee 0x38e197830301c6) (w 0x112a020c04103c5 0x127c0b7842b0866 0x1fec0c589968233 0xa2e132826906ba))) (q (q (w 0xaf616c84bf0955 0x150429e84df19bd 0xc0e1af8701093a 0x84400581c903c5) (w 0xefc2878ac5084e 0x17dc2e38bb517ba 0x32005c43104ca 0xfe2108c06500e2)) (q (w 0x8420c6c46d031a 0x62c3fd435f851a 0x42406d8338878b 0xa1442d844a87fb) (w 0x22bc07083f8881b 0xfe631183fd0672 0x231a213c8790689 0xf1208ac1b5022a)))) (q (q (q (w 0xbc41504307860e 0x10321e2c4cd0a4e 0xfe41fe812f025a 0x39ba096c62308ee) (w 0x91410d82af0462 0x2dc43678319068e 0x28b45ef852b07da 0x4be2668ac30a4e)) (q (w 0x1d9c45f826b08b9 0x322a10dc4cd01a2 0x186c09e887f02aa 0x143c3cc81470222) (w 0x51e50282110932 0x1d12118c4a70ea5 0x10fc3aa426b804e 0x11c40c681ea87f3))) (q (q (w 0x1cd427681c4831b 0xff634386210e8a 0xff2206c1230eb9 0x8ec3c943fd9b56) (w 0x28c4006442b83ae 0x9ec67783ae8867 0x10e60798b80875f 0x1d3a225ce851ed9)) (q (w 0x112a236c7551816 0x116422d84cb0036 0x11c661681248897 0x51a058c6810161) (w 0x94a0a3c0b11b56 0x125c0a38c8906ce 0x51e2368c0d00fa 0x1152129cabf1aa5))))) (q (q (q (q (w 0x342fd837b0a52 0x143c5ba8d9304ce 0x1152133c005092e 0x99c25e87e71852) (w 0x9aa133c4eb01a2 0x143c3428bfb04a6 0x1c8412e83cc8957 0x10c425589330e6a)) (q (w 0x143c3428bfb097e 0x11b40a38267181a 0x94c19b41478e9e 0x94e287868517f6) (w 0x380a0a3c1470ea1 0x34d451d8315049a 0x2594781827b145e 0x2e540de424d82ce))) (q (q (w 0x8ec26241bd896a 0x1f6a133c7cb0f82 0x15fc3e488210476 0xa82133c00504ce) (w 0xcde2628331099a 0x10743f283d50dc9 0x131421e80b3053e 0x11b653385d70ea6)) (q (w 0x13143ae88370f79 0x11b4255c2d905d6 0x8ec3e8446d8af6 0x11b441087db03ae) (w 0x8c40a382670eaa 0x51e3a8874f028e 0xafc37781af1055 0xc1c51f833315c6)))) (q (q (q (w 0x22a2133c621050a 0x271416a446d85e2 0xa3c2a483c90a26 0x188455f867f0702) (w 0xbe40c8800c85ab 0x28e226cc10f0216 0x126c09683351436 0x11ca19ac62100fa)) (q (w 0x10fc39744738316 0x55416c891489bf 0x126c522819703d6 0x13641e1419780fa) (w 0x1cdc03e849b0787 0x2c413384bc89b3 0xd9c30c81aa8163 0x6ae2c585610ab6))) (q (q (w 0x2c60a382d50161 0x5cc0c5806d0019 0x143c08a83cd1b26 0x404310819680db) (w 0x13ac0a3800506fa 0x126c19a83c28203 0xa84359419780fa 0xc9c1e242a185e2)) (q (w 0xb543ae81970e7a 0x13620cbc1470202 0x4040cb8737066a 0x4bc3aa4101828e) (w 0x1e620cbc11d064e 0x217219ac7cd087e 0x1d340cb854b087e 0x14c0f54197866a)))))) (q (q (q (q (q (w 0x2e41a4812b0482 0xdf4185847705b2 0xc9c0cb8d0d066b 0x4042f682d5023a) (w 0x36f2080c1470982 0x1d3a0cbc4cd1272 0x2a0415441018202 0x13c451b891718ae)) (q (w 0x9747a48a290336 0x10c424b862106fa 0x3434287868517f6 0x94c342836d00da) (w 0x2c424b81470bda 0x15fc3e0406d8202 0xe4a058c0031042 0x1d7426d810185e2))) (q (q (w 0x51c002837d0162 0xfb40d440b180da 0x2b6c21e80b3164a 0x1e443c784cd02ce) (w 0x6a60b3812e8337 0x10da129c25b03d5 0xaa600188210702 0xc2414383cb0545)) (q (w 0x1f43aa81eb17a6 0x1cd216ac37d0eba 0x1eea097c73d025e 0x4bc0cd81a910ee) (w 0x175c2a582d5064e 0x584054412f8eba 0x4bc42e8bd305e2 0xb6419b40a98eba)))) (q (q (q (w 0xc2c19a873d0e76 0xa82096c061025a 0x184096885d17a6 0x2c4154875d0152) (w 0x2a63a7806d028e 0x2a2058c4db0725 0x1b63a8806d0462 0x2a615d80f703c1)) (q (w 0x13e074804f05f1 0x6aa096c57f0f91 0x1dd4092412f85b2 0x56c4124147852e) (w 0x7ac0c185608337 0x1134562818f0b3a 0x2ed452a83c90a26 0x60e310868704ca))) (q (q (w 0x68c42088db0565 0x126c0f581e902f6 0x60c390827b00fa 0x1b42f6874d04ca) (w 0x60c2d687528307 0x78c03481c88307 0x99412f81a983d6 0x7261fc874c8357)) (q (w 0x4440c641838306 0xff4311807d0952 0xfca0c6c2ad04ca 0x7ac584820f0262) (w 0xd8c247807d0952 0x4c61328687065e 0x13cc208825d1675 0x1cf43438331157a))))) (q (q (q (q (w 0xe843ae81310e42 0x123c5da818d0ea6 0x55431181c51986 0x994343832f06c6) (w 0x4c603681830bda 0x55409880d1028d 0xcbc0e2836305b2 0x1a1c13281830c46)) (q (w 0x2a098c06d0bda 0x175c09882310136 0x1d4403685ed0d0e 0x5bc1b28a128017) (w 0x6aa098c07d0946 0x1a1c132835d07b6 0x11fa0a3c5d7013a 0x2eac2e385f713ce))) (q (q (w 0x60e017868714ea 0x17b40058265028e 0x13143a9400b80da 0xea20a3c23b00db) (w 0x6e41ca83f506f6 0x126c0ee418d8ef2 0x1cbc0d5c39500fa 0x14c03d806a8373)) (q (w 0xcfc23886c880d7 0x3a40d188f90632 0x2104101817b00d6 0x3440c9874d0ff2) (w 0xb1a035c1ab0372 0x112a099c61f0266 0x248409941939f0e 0x1864193872f01a2)))) (q (q (q (w 0xe5403581b707de 0x1ae005874f0356 0x4ce03581470ea9 0x3a8406280d901d5) (w 0x10f44b8829f083a 0x1f02075c7bd098a 0x3ac2c181d71482 0x1ac3aa813314a2)) (q (w 0x824199888281d7 0x6dc03e83d303d2 0x51c0998892828f 0x1f02075c00b01d6) (w 0x3f1c6fd84c5175e 0x3ae03580eb0266 0x1cdc0a383eb0f15 0x1e7c1d587a90436))) (q (q (w 0x1ac07587a10b5e 0xf6400640eb8016 0x17c4f68aed089e 0x17e24b899f072a) (w 0x4ce253800b0ea6 0xf7c42940eb81d6 0x16fc30f867f1f12 0x207438c83ce8373)) (q (w 0xe542df8c610936 0x1e3a0e2cb010c2e 0x13143ae81b9181a 0x75c76b41dd8016) (w 0x8ec48f842b028e 0xbac3aa8c4b099a 0x3ac2eb800b03ba 0xd6439b41dd80d6))))))))) (q (q (q (q (q (q (q (q (w 0x1e843cf878b028e 0x51e005806b03ba 0x1c142c4836911fd 0xebc6d488690de2) (w 0x13340a38ea108ae 0x16bc3cf87a9087a 0x158c03581dd0f42 0x1ae07585d70016)) (q (w 0x18441ba86eb1ee1 0x22cc342850f1802 0x3ac0358231028f 0x18641f7406b8016) (w 0x1ac1ca874d084a 0x2c0d584df0016 0x1ae6d5806d0eaa 0x2c035805f0461))) (q (q (w 0x1d34133875c80bf 0xd9c3f8406b80be 0xdf42ad855d0b16 0xac459240eb8a8e) (w 0x24242958413082a 0x1cd40b3831101d6 0x190c3cb878b0f22 0x331420b800c83bb)) (q (w 0xa140db8af3022a 0x2c03581ab03ba 0x20a035c47500be 0x20e55f867f051e) (w 0x71600581c500d5 0x340c884e50ff5 0xa140db8af3022a 0x2c341898c3c83bb)))) (q (q (q (w 0x2c043088b2509e6 0x1e2c3c8873502ce 0x20c3ae81c503ba 0x2c30f806b0b7e) (w 0xa1c151406b80be 0x2a041c82b03f2 0x1d400641ab8356 0x137c03541c580d2)) (q (w 0x1b4035c7550356 0x58417883368357 0x826329875c83bb 0x6ac03581dd0ea5) (w 0x1092035c7550e9e 0x10fc1a641ab850a 0x17c03581ab0e9a 0x1d4409987550016))) (q (q (w 0x1ae11d875680bf 0x4ce3ad858700bd 0x17a062c0c51115 0x21020d5c7590b02) (w 0x18c41ab41dd839e 0x151c47b421b85c6 0x97e017874e84bb 0xd1a133c2870c81)) (q (w 0x2eb43ae428f80c2 0x2c7c68887d48543 0xaa602f85850266 0x4cc45e8adf0609) (w 0xba473d87548563 0xb1e68387588577 0xd2416c8f4f1059 0x1d740b0867f0562))))) (q (q (q (q (w 0xc4c15d81330eaa 0x341c0c287da8563 0x2bec02f85810552 0xaee09985d70cc6) (w 0x2bec59181850eb9 0x13142eb87530cc6 0x616158805f0266 0x311a158cd070f8d)) (q (w 0x3b340eb841d02fa 0x25a406c893908ae 0x1e4a0bec2eb099a 0x311c20e42d59a0e) (w 0x175c0be432f99de 0x1d540c2805f0266 0xb5616a879482fb 0x1d342c082130eb1))) (q (q (w 0x1e8a0bec17d00be 0x1cd2198c11f1a0e 0x23c219ac78b005e 0x4cc3438463176e) (w 0xd6608887ea866f 0x1d621b1cdab0309 0xcdc3a743318662 0x13340be83630e9a)) (q (w 0xaa20bec755030a 0x4cc02f8581058e 0x15cc32541858626 0x14aa154c4cd19ba) (w 0xcfc516852701e2 0x177c36787070552 0x3c62668319062a 0x6160c282f11cf5)))) (q (q (q (w 0x1614078816117bd 0x13142c082a081e3 0x61402f83130266 0x61426680f0830b) (w 0x5f402f81330bae 0x131415d875281e3 0xeba0c2c31301e2 0x39b4018886301a2)) (q (w 0xa4c1d742bb818a 0x257415d81d91896 0x86c062877709a6 0x86e2668e6d04f6) (w 0xa4e2668c1b117d 0x28614180a10565 0xdbc1de8a1f0a0d 0x192c00c8c468507))) (q (q (w 0xaee266819719ba 0x5440a5808f0d35 0x1af4379870b0526 0x13340ea81890d76) (w 0x311c22e408f8b0a 0x218a0a5c4cd117e 0x39ba090c0310242 0x29cc1598457188e)) (q (w 0x7640a580a10242 0x3d7c0f88227011e 0xaec164821b099a 0x354149408f8b0a) (w 0x762050c6a30e0e 0x83200ac01b002a 0x69400a845d0022 0xaec164808f0142)))))) (q (q (q (q (q (w 0xc92008c585099a 0xf541b786e10da6 0x13343318cdd0c96 0xa0a00ac05f0b0a) (w 0x1b5436d86e30dee 0x81c6fa87f1064a 0x11d42668663002a 0x7b40f7805f0b0a)) (q (w 0x65c00c8cdc802b 0x22fc00c87f08037 0x4400a801b040e 0x4cc2eb866308ea) (w 0x1334078817d00be 0x29f45864011830a 0x287c29284f30eb2 0x39bc3158ab51772))) (q (q (w 0x3d7c62386c70c8a 0x4cc2eb86630576 0x160432184cd0626 0x25c414f80190b0a) (w 0x17fc55a401580be 0xfc423e837f071a 0x1b8c37680ff06de 0xc9436a86d90dae)) (q (w 0x6400a81ef03da 0x25c414f85810b0a 0x6140088753087a 0x5f402f866301e2) (w 0xd4474040118eaa 0x6e21886850b7e 0x51c33b8259163d 0x1a1402f86210a1e)))) (q (q (q (w 0xe62031c13300c6 0x17c2c080630036 0xc4c008801b8266 0x2ca43b182348023) (w 0x1ae2c2806a80c7 0x4cc68381b90fa9 0x84a047c05f0b0a 0x6ac158808f00d6)) (q (w 0x16142c0813305aa 0x12ac1a1406b80be 0x17c2c280110266 0x284147874c8143) (w 0xb52035c01100d6 0x16142c081330662 0x36ac04e40a180be 0x17c2c087950f4a))) (q (q (w 0x175c0508753098a 0x100c28440d58266 0x2be44c38e691d02 0x3c63c587930d0e) (w 0x13e4586862b0395 0x39a41c3847909e6 0x1e843d184cd053e 0x10f426280f1023e)) (q (w 0x18c3c940038006 0x3c408f874e81e3 0x17c2c280b30006 0x4cc2eb80a10ea6) (w 0x1ae035800381aa 0x17c0998d071645 0x31ac1d882ae8143 0xd9c3ab8b290346))))) (q (q (q (q (w 0x1d4c262829f099a 0x1ac3aa81ab0142 0x17c2c280110266 0x5cc03789248023) (w 0x2dd46c982b9001a 0x143c24b836d0136 0x175c1cc8b1f0f2a 0x4cc342805f0b02)) (q (w 0x337c778406b8022 0x1ac2df88b301e2 0x4cc342805f0b0a 0x1ef2035c0110036) (w 0x6ac0a3806380c6 0x129c00d806b055a 0x4cc02f85850022 0xaa41a0869a8023))) (q (q (w 0x1b3435186f30e0e 0x93c12184cd1586 0x39c200dc4cd15ce 0xa7c00a8019188e) (w 0x1b2200ac75312e2 0x23c16a401994ba 0x17c2c285630266 0x1e3c0dc875c80d7)) (q (w 0xa82035c13300d6 0xab4050856300c6 0x6ac09984c500d6 0x2962031c05f0b0a) (w 0x175c00d406b886a 0x17c00885850266 0x52001c00300c6 0xc573801b0142)))) (q (q (q (w 0x4cc2eb8063099a 0x440e885850356 0x2f72001c75500be 0x12fc18740158b3a) (w 0x355c5fd8bdd1f3a 0x143c2c081470e52 0xc09986850482 0x4402f824f00c6)) (q (w 0x1d4a00dc0030462 0xc2538133028e 0x1e9400a8ac480c7 0x143c0318581163e) (w 0x129c342801b0ea6 0x17c00882410006 0x1102001c7510266 0x21f44b686550086))) (q (q (w 0x46c0024011892a 0x80432340158006 0xb140f284848037 0x124c2238621186a) (w 0x1d64175824c8087 0x1a41d9405f8eba 0x27443078845001a 0x124c223898908d6)) (q (w 0x1d6a031c3c906e2 0xc021874d00be 0x18c3a7872f0eaa 0x29ec021869702c6) (w 0x1cba00ac003002a 0x1d1202fc00312ee 0x2584092873d0ce6 0x2e40bb860f011a))))))) (q (q (q (q (q (q (w 0x11bc5f48023004a 0x25dc5b780f315c6 0x124c59a862115b2 0x58c1e48371088e) (w 0xc53d80430d2e 0x122c6ef88448047 0x111c088807d045e 0xc9c5a440258926)) (q (w 0x1be39b873d0e8a 0x23e012896704d5 0x1d3a050c96708a9 0x1884012806f011e) (w 0x58c031802309e6 0x540218a7b0d2e 0x2b200ac7550006 0x259c3aa402385e2))) (q (q (w 0xc021875c804b 0x46c484805480df 0x1d0202ac0030e6a 0x12cc3ab408f8afe) (w 0x8843ad833d0cc6 0x46c079880d12ba 0x1d6c02a808f0006 0x2fbc001809f002a)) (q (w 0x188456c80f300de 0xc04f83e30006 0x15605084ea802b 0x1d52047cbef0e89) (w 0x10c00a897700aa 0xa4200ac003013e 0x134422863d0a92 0x121400a898900c6)))) (q (q (q (w 0x124c53d8043184e 0xc2238621013e 0x1560ca81ea802b 0x584011406380ea) (w 0xc56980148047 0x1d653b895c802b 0x3432050c4511631 0x2b4c00180150052)) (q (w 0x23c3e640158006 0x309c0e38ce6811f 0xc22386210926 0x2b60018ad3002a) (w 0x10c56c80f3011d 0xc05689770c42 0x10c4b3805e8087 0x2c7a021c755015a))) (q (q (w 0x10c00a8ad30052 0x7943ae40158006 0x111c3108493090a 0x152405040438006) (w 0x13448783a50512 0x26246138485108a 0x111c310849315a6 0x5400180430c86)) (q (w 0x1d5200ac003013e 0x25b461240438046 0x2d2202fc447092a 0x29fa047c01509e6) (w 0x23c03740a180fa 0x4dc0408ddc80df 0xecc1cb8481011a 0xdc437c8079085a))))) (q (q (q (q (w 0x144c1e48003092a 0x1cbc0aa80150a2a 0x183c419406f80de 0x2744235890f108a) (w 0x262461a8371184a 0x28c03740798926 0x145428983c9186a 0x188403c8003002a)) (q (w 0xf242878003088e 0x1d5400a85150a26 0x1d7c00ac0150a1e 0x1174258869c80df) (w 0xdc08281650d62 0x7aa03cc0c504f6 0xdc76a4081831e 0x236544831b039a))) (q (q (w 0x1cba047c4b5080d 0x16640a940a38222 0x8b40e140ad8a8e 0x122416583c881ab) (w 0x1ea2078c68b085e 0x1e7407fc7a1099a 0x1f7c26687b4820b 0x48644d8738823f)) (q (w 0x1ce2099c9750f71 0x42c108413789b6 0x1b220a3c13f0272 0x311a0a5c2e305ea) (w 0x1174322860514de 0x34448c80d108b2 0x125c24680b682a3 0x34e456a83d0816f)))) (q (q (q (w 0x58624b868b0912 0x2c9a055c0ab1101 0x3741084163872a 0x3040698a8481bb) (w 0x170404440d384f6 0x107c1c784208113 0x126462741778936 0x616174882682fb)) (q (w 0x95c4e38063112d 0x151c5958acb065a 0x1b12031c627036e 0x62627f87ed169a) (w 0xa340cac1c50341 0x6dc2b841a5884a 0x29b45c441ab8a8e 0xb0c1af84d08373))) (q (q (w 0xcba0e3c627036e 0x364175893b03ae 0xc0a0e5c4cd123e 0x42410841cd8d12) (w 0x4c634881308213 0x7463a0811b0fa1 0x1de0b680770835 0x1265dd80490791)) (q (w 0x244c14c84f51abd 0x13ec1c5827b01fa 0x7561ee871a82db 0x1d636486c100e9) (w 0x2acc0ebc0370d81 0x59c18d8903112a 0x16d427e866683b3 0x6ae31381aa83cb)))))) (q (q (q (q (q (w 0x7b60648f351c01 0x1e7a0f7c8210fb5 0x3d404641f18696 0x12d400c408d98c6) (w 0x80611b87b68033 0x1e6a0f8c1f10f85 0x38a103c123003a 0x11243ae40e38d12)) (q (w 0x1e545e38792841b 0x84e74e82968423 0x1b143f6827310a1 0x88603787528437) (w 0x89e3c780150f35 0x84168861911a5 0x6dc13283e503c6 0x1f7400a87be8043))) (q (q (w 0x1f3405687c6845b 0x1f8c00a87c2845f 0x9dc25a821a846b 0x1eac00a879e8437) (w 0x124427380f0846f 0x29e16d80a681e3 0x84a121c3050f31 0x2102102c2f5040a)) (q (w 0xbca101ca3b0406 0x3b462a424d8d1a 0x2bfc3c940ed85ce 0x1c9a127c7950f1e) (w 0x966391872915fe 0x9fc0008013020d 0x32414e8297030e 0x1f1c00e87d48003)))) (q (q (q (w 0x9f41708296820f 0x7600e875484d7 0x1eba0f8c1f10f75 0x2bcc0ca42778402) (w 0x5410387ce832b 0x240a103c23503e2 0x1b720ebc31b03ae 0x1f1c11ac99f19be)) (q (w 0x6ae12781ab0f7a 0x1ee0d5807b04b1 0x1d3a0d5c0f317dd 0x1e42127c74d0116) (w 0x2b02010c7a10042 0x49429380b9097e 0x2c3c56980f309e6 0x9f604f875484b3))) (q (q (w 0x117426585230fe5 0x12c44b28a8f08b6 0x522141c0d1035a 0xc8471441498246) (w 0x2940c9428f83c2 0x33c541827f001e 0x6ac587400f8062 0x160c14187508327)) (q (w 0x12e43a642838326 0x6dc0ca4291872a 0xa0c14883ab14a2 0x99414741958bae) (w 0x1e740bd805300ea 0x21044b2812b01f2 0x56c1358bef087e 0x2b43ce42838192))))) (q (q (q (q (w 0x22c3c640ad849a 0x314541424d8f3a 0x4ac01884cf019e 0xa3e064815b17de) (w 0x540c98283049a 0x1d640ca875d0eb6 0x76416d881a8327 0x1fa4007812a832b)) (q (w 0x9643a8816701a2 0x1d640c98167032a 0x12c479a8964801f 0x9dc06887f9035a) (w 0x2684200416784fa 0x27c24987911f8e 0x29420c9c395002a 0x16a2083c3ab020e))) (q (q (w 0x12e441c87910d1e 0x41c2a38aff0b9e 0x59c0c9827701a2 0xe5400a85d70b06) (w 0x8bc09187a2820f 0x49407c807482cf 0x17f404c826b029e 0x76c2a8845b08ba)) (q (w 0x3443fc892f02ce 0x2b613e8277015a 0x841e882650e9d 0xe54083875b015a) (w 0x372c079883c815b 0x1b7422d80530876 0x9c466f80d106ce 0x125c04f899f04ee)))) (q (q (q (w 0x2b61ca80ad0f9a 0x159c0d184f31695 0x2b2083c31b1206 0x8843ac800f004e) (w 0x80a007c20d0ea6 0x59e00780ad8192 0x49c02984610e99 0x64e58780f30926)) (q (w 0xfbc30c87330e9d 0x18940fd874d036e 0x3c0138759072a 0x282c3a9400f82ce) (w 0x3e007816783de 0x6dc0d280c31f1d 0x3e007875c8187 0x524095815b0f91))) (q (q (w 0x23453587a5039e 0x8b4064884102fe 0x29bc046414988ea 0x6ac13e408d84f6) (w 0x1ff45f7417f961e 0x34fc13d8a6f04d6 0x29aa0cac841149a 0x6520d5c7790346)) (q (w 0x1f1a0cac17f13fe 0x34fc0d587a30246 0x65413b80d1125e 0x234007814902fe) (w 0x2b423a8221001e 0xa3c2c3824c811b 0x314a056c01508ea 0x11743c9817b06ce)))))))) (q (q (q (q (q (q (w 0x48e06882750ece 0x150c12e829513e1 0x12fc2d48cdf0a6a 0x48c24b868f133e) (w 0x48e068878b0f22 0x9dc091801d0e9d 0x3c013817f015a 0x1e8a007c08d0eb2)) (q (w 0x1d7200ec7930116 0x3e3ae8167001e 0x3f44ae81dd1a99 0x3d44b288e8811b) (w 0x56c135820301f2 0x9ec11180c917de 0x15fc00740ad8442 0x3c0568015049e))) (q (q (w 0x2b601381410ea6 0x2e2207ac0030639 0x7b40a784b1018a 0x1b243fc827b08e2) (w 0x80c11180d104d6 0x9f413b80d104f6 0xad479289408247 0xaf45d4414981a2)) (q (w 0x16640a9861113ae 0x15fc3ad801d1cfa 0xe7a00ec0d10af6 0x1a6437380bf014a) (w 0x3440a486b70d76 0x198c091801c814b 0x80200ec27d04ee 0x12ec0f884a70076)))) (q (q (q (w 0x8da00ec01d017f 0x2fc23a801d040e 0x3e00780ad004e 0x4ac06780310149) (w 0x1d7200ec0d1024a 0xcc4ae400f801e 0x12d403a801914ee 0x1d4a019ca3b0296)) (q (w 0x63c60f40758326 0x3a052c0c3034a 0xc3dc40ad92ce 0x52c26188148187) (w 0x3346a8869f0782 0x1fb45cc816d011e 0x12bc27d807f0716 0x1fe31680fb1c1e))) (q (q (w 0xca066c1a7171d 0x1d43ac40338132 0x18b44b2803280eb 0x9fc7054033840a) (w 0x74067854d1506 0xc401980750ea2 0x3c31681250256 0x1ec3ac401d8442)) (q (w 0x140c10c83e90ba6 0x1324428883f011e 0x37f440a85d90b1e 0xbdc2c1870302ae) (w 0x3c2eb82210cc6 0x2018c01d015a 0x1c1c38586af0d7a 0x10c470940018b2e))))) (q (q (q (q (w 0x8a441f84f30042 0xf5c25f84c914ae 0x1c0c6fe88150436 0x1d6c3ac822105ee) (w 0x740aa80310ea6 0x1d4a00ec0ad001e 0x344056875505f6 0x15ec000401d803a)) (q (w 0x2e9440a8dfd09ba 0x8842bf820505ee 0x6007801d0192 0x84461084050fa1) (w 0x1ecc2028322803b 0x4c09380f3003a 0x1bd418986b9030e 0x162c0bd862d0b6e))) (q (q (w 0x26fc30284dd1c72 0x30744e588151bfa 0x1dc40c4847505ee 0x1d542538205096a) (w 0x1e4405280028027 0x763e487a10f9e 0x8443e880e30fad 0x5ec2c5858d1842)) (q (w 0x1d3c17b89cb0426 0x4c00e84a70186 0x26c3a640138ee2 0x863aa801d8e9e) (w 0x3c06480130ee2 0x6e2009c001015a 0x36442f1831f0532 0x9ec6dc80fd0852)))) (q (q (q (w 0x15fc01040318c5a 0x141423d40218062 0x132426e8ef907e2 0x307447182790c0a) (w 0x15fc00e87cf0f22 0x400980210e06 0x3d92000c0ad001e 0x9c0004013872a)) (q (w 0x8604f87528003 0xa44518b791725 0xce001875e8063 0xf740c085870379) (w 0x247c26b8205053a 0x1d63a882eb01a2 0x8403a85870039 0x29aa00ec00f0002))) (q (q (w 0x2644978019039e 0x344102801d1cda 0x4010862d0ea2 0xa45914019801e) (w 0x54200ec5870eb6 0x1d4406884cd040a 0x743aa85870b0a 0x6600c800f0002)) (q (w 0x1e8a00ec2eb03a9 0x1d6c01487930136 0x862c38585004e 0x2a242f1831f0b95) (w 0x860108db9011a 0x7671682050039 0x400c80210f4d 0x1fc10d4021801e)))))) (q (q (q (q (q (w 0x23400e8755095e 0x6401085870192 0x88400cc001001e 0x860c089ca803b) (w 0x1d5c013c0290eb5 0x7425380c30042 0x6600780010032 0x9400c85870001)) (q (w 0x1c42000c72f001e 0x12740e28c89144a 0xc0c1378172801f 0x6634283bf0472) (w 0x110a00ec43d0a7d 0x113c10b4021898a 0x125c31282490802 0x1d4c2078754804b))) (q (q (w 0x2d8203ac00100fa 0xe544cf809f15da 0x20c403a87c10f96 0x1d63ac800100fa) (w 0x403dc18d0ea5 0x8d203ac75900ea 0x3f1c3de807f80fa 0x1ec2c185d70002)) (q (w 0x1d63ac800100ea 0x302203dc07d081d 0x9ec000811d01a6 0x71a01bc31b006e) (w 0x243a680011192 0x1d443ad8755001e 0x2603a8755094e 0x1d401d821f0eb9)))) (q (q (q (w 0x4098874e801f 0x1d6c0048755001e 0x1d43aa84a70ea2 0x408c874e8013) (w 0x1d5c166875c801f 0x1d4400480750076 0x2603a8755094e 0x2841c888eb0791)) (q (w 0x30c24f807d1426 0x1d540048001094e 0x30ca004c75b00ea 0x3f34004408d8172) (w 0xeac0b781cc8013 0x129c0618001149e 0x37409e408f8eaa 0x204cc0010272))) (q (q (w 0x129c3a880090236 0xc2004c0750eaa 0xc624f80a10e02 0xea2004c0090eb1) (w 0xe543c183f506f2 0x9044f140758ea6 0x6dc20d81e902aa 0x403e84a10e9a)) (q (w 0x2861f580088137 0x158c01d80a58eba 0x326110809b015b 0x26c2b181850011) (w 0x2f34110409b8192 0x26e04d874e8193 0x3242b180a10441 0x1d3422f875e8193))))) (q (q (q (q (w 0x26e00080c90136 0x26a064c3eb0eb9 0x33e2b18009119e 0x2b406781d30f31) (w 0x158c004803b09f6 0x1d4000409b8136 0x72c3d540758136 0x26e13d80030f72)) (q (w 0x10f4059837f0071 0x18b410f879d0f3e 0x8ec52740398136 0x26e00187b90f56) (w 0x31475080d91af5 0x1e7c21e894d12e2 0x87c0f2879d020a 0xe42eb809b0c5a))) (q (q (w 0x19b201cc5210c86 0x7840eb8241044a 0x59403c817b014e 0x253c0d187ad0a3e) (w 0xc7418d80ed11b2 0x1f401c875d0b5e 0x158c0048001023a 0xe613d80750006)) (q (w 0x41c3a7407980de 0xe603c8039072a 0x1d4a03cc0750065 0x1d410485630142) (w 0xf1c0a18db68137 0x2dfc5b381f91806 0xd3c132824706aa 0x5ac07481eb0366)))) (q (q (q (w 0xfd45b0813f005a 0xe544468a3916d6 0x126c0c6807d18ce 0x148400080390136) (w 0x1d400185630012 0x1e2c41d878c805b 0x13ec03a802d03a6 0x1e43ae85630012)) (q (w 0xe603a86530ea6 0x18e0d083e500c5 0xc3cd81b700fa 0x401c802d00ea) (w 0xc0db806280f3 0x18e000807d00ea 0x13ec4b88efb0fdd 0x29e3c6809b929a))) (q (w 0x1d42b1800900c6 0x1d4c03c8039005a 0xe402d874c8073 0x10e2016c001005a) (w 0x230409c80cd1586 0x28ec060800102aa 0x3985d6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,2089172),(2,16108011748),(4,56081535901736),(5,140203169316904),(7,8301994200499537485864),(8,77682819070744941636558900),(9,42540184497829003209065446983423623344),(10,2089175),(12,77077913371531361167540264),(13,20771662135726167583965475826318131249),(14,4686036001306805198933),(16,83571205922840),(17,8389402689),(18,9372026980363983921367),(19,15369674864),(20,16175112405),(22,15502581800),(23,12953264180),(24,77078319244936979051388968),(25,1736830),(26,47832446869511),(27,572004436038574133),(28,4381366942423121469134538201636868),(29,16980287575),(30,76473450416678704055296052),(32,6862981519123384008744),(33,15033409601),(35,13825794191),(36,76472528043444021796937863),(38,1031442526463115316),(39,8486398590298805567528),(40,7932847631706153353351),(42,1031421080818982952),(43,69827377766487),(46,4686035998007196393489),(47,968391031631585332),(48,100609676443681),(50,84121834545192),(52,9195020328),(53,1085494518218956945),(54,14362312789),(55,1761406),(56,84121834528808),(59,68010047306130069816221736),(61,8892371098751414247464),(62,10268778536),(63,1040455223410368552),(64,1031421083302035496),(65,1139506374780420148),(66,515044718053547153251739172996),(67,539804728798110070748749037703),(68,77380144826435018595885209),(69,1144053406526529648),(70,81917978796085),(71,72543961459681697483718709),(72,103364361871412),(74,138553902006396),(75,8892303533757189652520),(76,7969952794534153199656),(77,4685909891720541552693),(78,106115153920052),(79,15101255893),(80,4612145433421826924584),(81,118209782145048),(82,9297618428144053035048),(83,64079783626428661365129269),(84,57733181580107307199561768),(85,626466576952150700410548158672),(87,127008962437172),(88,1031414483010625596),(89,61578758774869),(90,954868682508107837),(91,1108009217821343894),(94,1139543211977056444),(95,1139528361791193152),(97,14228111444),(100,9297595910145916182568),(102,68725651185709),(106,1035927981732978729),(109,84122639949876),(111,117107988783156),(112,84122639835188),(114,1013427027905290292),(115,117107988668468),(116,91270472073256),(117,69823915254531130474790952),(119,116558232870965),(120,9335137992517187461333),(122,139102583947390),(123,12819341489),(127,9298167925025503092800),(128,8449347444823514849345),(129,2398351474449956642822),(130,9298167936027263213632),(132,824242854582886440),(134,9408708772935536533544),(138,968374534258720808),(139,38388006922706447634014270),(140,8301994206005082398760),(141,15369674905),(143,9298239993615932465245),(144,9298113859840010592280),(150,126458870505568),(151,69217054195936639607873588),(152,1085491218207678504),(153,9372081013107238641757),(154,9076766458802043297844),(155,954846692275626008),(160,2072663),(162,14832582811),(163,7969961801733610045480),(166,572025876515315765),(175,68725987065873),(176,1139543211977138352),(177,1040455223477985413),(180,12281937972),(184,139646366220380),(187,1085485721589063720),(190,1013428127551135879),(193,9408924951217624711220),(197,95118829191208),(198,1040457422433624104),(200,90718635196456),(203,563003285440004116),(204,1085494518219137190),(205,62128917159961),(206,774709854475821097),(207,1026915284114505769),(212,8486322025807276703784),(215,100617059360808),(216,96218475716648),(217,127005338427432),(218,100616522227752),(219,127005875298344),(221,9445872508951535780004),(223,8449581680390435274804),(224,819750800901324841),(225,1035927981531652137),(226,9799016488),(228,123157516820505),(232,1035945019129495576),(239,2072790),(240,792724804889280552),(241,96768164659240),(243,5192923329040936266926642786893864),(244,96768164429864),(245,96768030212136),(247,126458199507046),(251,9445872508950931791924),(260,14363033724),(261,1139543212849668321),(266,1139516820543406132),(270,38388006891179600975142974),(272,1032278),(275,100064014549046),(277,139104327958615),(280,15101247573),(285,8449171789044414685237),(286,76473450493252543580921908),(289,117659959001142),(291,106114751766568),(297,1085463728470687784),(299,106114751782952),(301,132503030849576),(302,139103724937421),(303,10268180532),(304,132503634845841),(305,1062975419294580776),(306,132504104607784),(307,9076816018191838306356),(308,9076667382909312073768),(310,990910129817182260),(311,132503030603816),(313,33854018585813373099032620),(320,314474553042879642188718202902),(322,12282388532),(323,12550823988),(324,12013690932),(325,77380329338894157630308392),(333,4612100382582011887636),(335,53332153114692),(337,103366039732276),(338,572025878663061536),(339,97867541938228),(341,103365100077108),(347,68010194893609953062494260),(348,8892362091552159506578),(370,572025879065714767),(374,572010483352526873),(380,8486322019207656554536),(381,15101255764),(382,1031441424602669108),(383,139100906020916),(384,106115557072948),(386,139102583701558),(387,1139511322648936488),(388,132503634845736),(389,1031427681042202664),(390,1148555906574876724),(392,9298113876332685008950),(404,8523413693779380682884),(405,140200686117036),(409,140200551833772),(410,819690320177823768),(412,9076662876008936013876),(413,123154966519841),(422,12952436760),(427,563017030140862524),(428,9076766462650870865972),(432,968387732492722311),(437,569519521424225352752196542505),(446,125905154768936),(449,968358041517850726),(452,309511305987302251089151295506),(457,8449347444823514849340),(462,8191327264457945718919),(465,596759038729724023150615117876),(467,2089303610390326816050881071562756),(468,1040449721691324548),(470,8523368657784919220356),(474,90170222338100),(499,968361891083747463),(501,4612122915423690072104),(504,47834259382294),(509,959370087005102132),(518,123708011151415),(524,72845713555983104425918504),(525,7969952807179208827016),(528,972891882010124328),(531,74355690216353873346920480),(537,74356907868122318575288452),(543,53332018651161),(544,65289927318511755197464628),(546,1085494519158989007),(552,9076816019291618295955),(562,67707815756634327472046120),(563,846760851511083048),(566,68725181521945),(569,1085462627079323688),(571,1031424929914322984),(577,1040432131048800296),(579,999917878962077846),(580,9445872500154771898583),(583,1085473625350397992),(594,1026890542418370613),(595,15100207189),(596,1148524020133732499),(598,103914653884478),(603,628947897159993720095716720790),(608,1884273),(610,8322211925),(616,9076622334266440745000),(623,83569393967159),(624,1107986123714519080),(626,74355911599816155940028456),(628,1139543212379906244),(645,959370085729984564),(665,1139534415212847257),(695,139103656788055),(720,53330676531248),(724,9445746393866840514580),(727,1139528367697559616),(729,126458065199188),(734,2576175530365655480172649411510297),(740,4685972942113311342617),(753,572025875844210733),(758,1966310),(793,1130522268155822230),(806,633901773380059439514267467926),(809,16980295892),(829,1085494519159070935),(846,216055242866692),(848,1153027620096827559),(849,213858904293420),(851,279803768539697356875224891396),(857,53332622876737),(865,30829305680793252013326340),(868,217707194990636),(887,103366039478324),(893,4132476041012858945552),(902,38388006963242141405921340),(903,17593863946245),(907,972865490711117840),(912,126459139260440),(946,1013427578131185728),(960,19647332212725034982252566),(961,1040449725718012039),(962,999917878962077875),(963,127008962543725),(979,15101231191),(1014,69827377741886),(1019,8117540287063797211188),(1021,103366375276596),(1025,436896996301938708),(1028,572017630178107414),(1032,50583374045204),(1034,69827377725500),(1039,8744711522236567945300),(1041,1153060604707446836),(1044,106113677860960),(1045,139100905914420),(1058,118210855846020),(1060,53332018757652),(1062,125354526449688),(1064,69827377872958),(1066,1031448024155627655),(1067,1107986125392363572),(1068,572025878461554743),(1072,135802303709236),(1075,124807187562548),(1076,1787975784867209222),(1078,124805576818740),(1079,3320765255823988736044),(1082,117110606028852),(1085,9445872513898734166068),(1086,990910129816936500),(1088,8412710711890688999622),(1090,139103053717710),(1094,118761014739080),(1097,131956697399320),(1098,571992890495336480),(1100,125909182669013),(1104,121508719485053),(1108,68725181480985),(1109,1139516820878950452),(1114,1144045712428294318),(1115,1139516820879081524),(1123,968374536339898420),(1125,572025879736918108),(1127,69827377766453),(1143,32989040255012),(1150,9076667379610174193814),(1152,69827377856604),(1159,117107988676660),(1160,21103969142100037119945102567420575788),(1165,1144038014773264510),(1166,77380550699847784177467564),(1174,2576175541549510750351607013744722),(1189,968358592548855860),(1191,8522967772538641825847),(1194,9335065929424986906676),(1196,84122639843380),(1206,117108257234996),(1207,9224480046622218576019),(1208,53332153114644),(1212,9371513496330056687701),(1217,9445877012551230136485),(1218,1884201),(1220,118211795263540),(1222,954846694020915332),(1225,139650863194285),(1226,1040453574142926998),(1229,1085494519158644788),(1232,972895730301067411),(1235,69827377668161),(1241,135802303840308),(1242,972869339471618183),(1243,1031424930250530868),(1244,9372053975568166846516),(1252,121504558719036),(1257,15101247700),(1269,125909249073204),(1275,9076811514592278274198),(1281,9445872508950931685428),(1284,69827377725505),(1287,98417364869254),(1288,1013430326977044532),(1293,9076694401206528942132),(1294,7969952790684990742580),(1299,1135007166018068534),(1301,1135033556780195901),(1302,563003285440143392),(1305,138553499295951),(1306,8855446084306689687696),(1308,8412688191692588884104),(1309,32989040254996),(1310,104465886683271),(1314,118208238657588),(1316,633902075796053849198806286529),(1327,8523395679382884892825),(1328,51682885427219),(1329,98410451886102),(1339,1787959290313760772),(1348,571987392802971689),(1353,572010485097603104),(1358,391851654649405465),(1367,8523364126693675565190),(1369,69822679752751),(1370,391843407506776071),(1373,139653010940109),(1382,8523368657784918950023),(1384,139101174472756),(1385,127008492937429),(1389,4612122914325856264217),(1393,118209782145156),(1394,292764215503224854),(1402,69825297080375),(1407,130857387729111),(1409,103908211408928),(1411,572025876515348512),(1412,108312969494662),(1424,33853944789827131569438764),(1425,1867817),(1426,563003286044188704),(1429,127008761110663),(1441,9445872508951535780027),(1442,563017027993190445),(1443,609133602681357536392912240786),(1458,1085486270740832391),(1467,8523395679932774531204),(1473,8302003220901925413017),(1490,68723168157716),(1493,106115557081140),(1504,103912372674652),(1508,9076770979996407218326),(1510,14295203927),(1511,8523368657784918974599),(1513,138552692973661),(1518,1153054011597529264),(1522,391858252256043033),(1533,9445818456959444811991),(1534,1108018014988288207),(1557,1139543212245663908),(1559,4686035998007800373303),(1562,139102651064525),(1564,1130525566757953671),(1569,139653413634174),(1571,4132561619850535206916),(1587,127008022667411),(1594,1040450275138723976),(1596,8228220748206714683528),(1620,97311141642300),(1627,562985691710398496),(1628,8744783630414852522182),(1632,139650796011693),(1634,1040435979809603750),(1647,15101280465),(1649,1884261),(1659,68725987065921),(1662,35735805804564),(1670,1884388),(1691,77380624486822979638263982),(1705,139103322218702),(1710,1153054011597119655),(1717,139652338819167),(1722,999917878961823879),(1730,7896165820435117408342),(1737,999917878961954963),(1738,1139543212245655728),(1752,1139534415213011077),(1753,120960574496901),(1761,1108016365720846471),(1770,391843405828792327),(1776,7969961814378463568008),(1786,68726725238869),(1790,69827377856572),(1811,972886384317628497),(1827,68726725025851),(1831,6752310062980900307046),(1841,9076667379610442629270),(1886,572010484829167648),(1931,1157557610485874752),(1953,12483657775),(1957,1139543212379906212),(1966,37782363340203724858834988),(1975,9335137994716412084388),(1977,132506252427473),(2014,100061396803607),(2015,139654083887145),(2022,1867889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2725234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd2465b81fd074d 0x23bc00b80c10072 0x128413d808d1476 0x2943a782eb0002) (w 0x5e01d875d0076 0x46c3aa8131011d 0x32400b833d0002 0x26200bc7530076)) (q (w 0xe6000841b0212 0x1d5462180310009 0x46c01d802d0046 0xc65e6874f0002) (w 0x28cc29583a11c4d 0x341bc8db3097e 0x1f4016810d0952 0xe40aa81190eaa))) (q (q (w 0x1cb202dc0010942 0xec02d8d6b02be 0x1d54250803902d6 0xc400b874d0232) (w 0x1d4c01d875d0002 0x5c0a6874e802f 0xfac3a640318e9a 0x4c4252875a80b7)) (q (w 0x5c018805b0eaa 0xec3ae80010236 0xe40aa82a48063 0x1d5202dc0010942) (w 0xc400b805b001e 0x164c2648910801f 0x2054122824b062e 0x18b41a483451bfa)))) (q (q (q (w 0xbdc007871f0eae 0x16c004875500ee 0x128408d803902aa 0x1d740008031002e) (w 0x1d72004c7530076 0x2c3af400f8282 0x1e5200bc02d0012 0x1e32018c02d0142)) (q (w 0x13ec01883eb003a 0x1d5200bc0170012 0x2400b80318f4e 0xa6a00bc0090412) (w 0x7ac0bd80d705ee 0x4cc11d87ab04ca 0x1d5403e8c430fc2 0x246c3ee84c50afe))) (q (q (w 0x2400587b901ea 0x1eca01cc001005a 0x743ce405b8136 0xd5c3a8401d89f6) (w 0xb402d801d05d6 0x18b400b82ad0012 0x82400480310072 0x233c01c401d8012)) (q (w 0x22a018c0090062 0xc43ae81ef0afe 0x240058017003a 0x1bc004c753005a) (w 0x2c01b874e8017 0x2e3a6800908ea 0x1a3469b8d5d03d1 0x34342f6859904ca))))) (q (q (q (q (w 0x54016807d0eba 0x233c00580010012 0x1d5200bc00900de 0x24000875d0a66) (w 0xc624c8754803b 0x245d280b9028d 0x7401880011052 0x2c00b80090002)) (q (w 0x204042400b8e9a 0x9bc21a809700aa 0x5dc02381791a1a 0x1f42688de1005a) (w 0x2431480010222 0x5e01685ed0016 0x342f785311b25 0xdcc01583e1000a))) (q (q (w 0x22341dd81af116a 0x337c6f084d10276 0xb403e80b709c2 0x408889f7002a) (w 0x5c004800b0c52 0x7624d8000802f 0x260a00bc0170012 0x283c47e82c106a6)) (q (w 0x99420c81eb035e 0x1f409d8de10c52 0x202018c48f0222 0x140d788fd048e) (w 0x126c03e803109a2 0x4443148015005a 0x5c00480010016 0x260338000800b)))) (q (q (q (w 0x4742238acd03a1 0x43c00285810b0a 0x7409d80ef0002 0x26000810f0012) (w 0xe541db837b0ead 0x142c085850eb2 0x403983828017 0xea200ac0050b02)) (q (w 0x160400a87590016 0x126c00080050012 0x2bfc1c240098002 0x12dc55d840906c2) (w 0x1c087878316ee 0x1e1ca86250936 0x1d5a005c0090ea5 0x2410440158236))) (q (q (w 0x42c28014802f 0x5600b8001800a 0xe2436488690ea1 0x9ec55a8a6115ea) (w 0x29c2f18a8909f6 0x540058001000a 0x5600080030ebe 0x2400a89d30ea9)) (q (w 0x114432f40158002 0xf24107828d0c72 0x2ff41bd819d1612 0x8ac40f84e91e96) (w 0x9742c28587098a 0x2cac31380010eba 0x240f780150a8e 0x5e00580050b02)))))) (q (q (q (q (q (w 0x5c200ec0010ea1 0xa7c06680d9188e 0x2c00e84cd12e2 0xc00285850b0e) (w 0x2a00bc0170002 0x400b87550f4e 0x129c04d87548017 0x2c3d887bd0fae)) (q (w 0x40018015055a 0x600280090b0a 0x18945e7839b0865 0x2608889b8800b) (w 0xeda005c00104cd 0x134249839700d2 0x3dba00ac00106ee 0x2d0a00bc00106fa))) (q (q (w 0xd3200ec00105fe 0x337c0df402d8002 0x41bb8899093a 0xde178870c8063) (w 0x1cba01cc00104bd 0x543e040478236 0x546c2404d8052 0x1341be854b0afe)) (q (w 0x37c15340158002 0x3754353404d8512 0x200c06381290176 0x5407e815b0336) (w 0xc43aa8027008e 0xc6000804c802b 0x5600a8587004d 0x89c3fb8a271391)))) (q (q (q (w 0x43218735066a 0x18a44b68008804f 0x1d32004c72f0002 0x3dc51e4015802a) (w 0x11e0da81e301d2 0xc2c01882fd001a 0xc6000828506fa 0x161c2c080290fb1)) (q (w 0x400a80af0062 0xa60978900802b 0x212439c40318726 0x96c020800d01b6) (w 0x20ac17f80b90056 0x98c433886d06ce 0xdf400a85991856 0x5e44da402b8002))) (q (q (w 0x13c07482f916ca 0x41be818d00fa 0x1c417c40418936 0x4043dc404d801a) (w 0x148419e804080ab 0x1d1c09080308083 0xdf400a80410e72 0x43a9802b0eba)) (q (w 0x28d2015c0150006 0x6c404140418126 0x1940f580e91046 0x6cc415405b8002) (w 0x134038846701d2 0x41da805b001a 0x10202dc37d0eba 0x13c6ba83b9111a))))) (q (q (q (q (w 0x291402681eb01d2 0xdf41da818d00fa 0xc2020c49b0002 0xac02040318002) (w 0xae39785210ea6 0x319c4f580070019 0x1d72020c0010a8e 0x1044c240638046)) (q (w 0xac00a80030a42 0x1d42015c72f0ea6 0xa41ab4041802a 0x148400a879d020a) (w 0xe2014c0010c5a 0x20aa015c72f0056 0x134433806504a6 0xdf41da8f4b1856))) (q (q (w 0x13ec67b40718002 0x1d745e9805500e7 0x54001837d00e2 0x15ba02ac0010056) (w 0x1d7418d8581129e 0x2cc4964075985e 0xc14188843d0c5a 0x152c03a878d0486)) (q (w 0x1d62eb8475002a 0x15403a80f500c5 0x156015801508ea 0x16e039800100b5) (w 0x1d742bf80eb0fb9 0x3d43dc87e112f2 0x54001847500b6 0x9442d0405b8002)))) (q (q (q (w 0x30bc18d875d0456 0x1ce2c3879680c7 0x16c03980631f7d 0xac29080550d2a) (w 0x15600a8003067a 0x1cd43a38c2f0041 0xac00a800300aa 0x16bc1be80288043)) (q (w 0x131400187ab08ea 0x400a802f0f3a 0x1e941b387868053 0xa42c084571202) (w 0x131421e80030f56 0x16bc290879d01fe 0x400a8475005e 0x86010802b0e5e))) (q (q (w 0x102014c0150065 0x863a68021087e 0x19405a8ca903d5 0x1c41da804d0eba) (w 0x30c18d856306fa 0x5439c802f0f3a 0x77a015c5810002 0x740fc85c3047a)) (q (w 0x44cd875d0d16 0xcc05a870c8067 0x30c015831b0f66 0x1ed43d7802f0f3a) (w 0x401080150e72 0x354c21181e68057 0x1c439e868b002e 0xa8a020c0010042))))))) (q (q (q (q (q (q (w 0x415340558002 0x18e000830080b7 0x36a038c0010555 0x406f40738002) (w 0x1de00080e080eb 0xa1203cc00101cd 0x414340818002 0x21600082fe8107)) (q (w 0x1fea045c00115a1 0x45d5408d8002 0x24e0008822811f 0x215a04bc0011055) (w 0x418640998002 0x28600088aa8137 0x1bba052c001116d 0x443d40a78002))) (q (q (w 0x2ce000894a815b 0x21f205ac0011311 0x44d940b78002 0x31600089b68183) (w 0x2182063c0011371 0x40fb40c98002 0x33e0008a02819b 0xce2068c00110e9)) (q (w 0x448740d38002 0x2be00080ae81af 0x231a06cc0010745 0x450d40db8002) (w 0x37e0008a1c81bb 0x2562070c0010881 0x413640e38002 0x276000809c81cf)))) (q (q (q (w 0x392074c0010a15 0x44cd40e58002 0x3b6000895481d7 0x25b2077c0011421) (w 0x401e40f58002 0x3de000837c807b 0x5a2017c001005d 0x404840fb8002)) (q (w 0x3fe00082148123 0x182080c0010321 0x415b40618002 0x41e000818a820b) (w 0xed2084c0010269 0x4185410d8002 0x46e00084768233 0x119a08ec00107f5))) (q (q (w 0x40c141218002 0x49e00083068247 0xa2a097c00108e5 0x408a41318002) (w 0x4ce0008268822b 0x17a008c0010021 0x41ac405f8002 0x43442a804c8003)) (q (w 0x1f2c3a1813581ee 0x158c01087530082 0x160401584c50eba 0xb6407b80b08083) (w 0x7ac184808300aa 0x158c086804d00ca 0x2c84723404d81ee 0xc426b84c71eba))))) (q (q (q (q (w 0x21442dd85b9168a 0xc3a3862d0a96 0x1d1c07b831b002a 0x10402680150006) (w 0x2f0435040658056 0x9940f181a9026e 0x1d1c03287370d22 0x3dc2b180150006)) (q (w 0xac020804d0e7a 0x843aa40418042 0x1062c08040809b 0x843e585630269) (w 0x1f2c01584a70ea6 0x160402087430042 0x2e0058f428083 0xae2019c0330eb1))) (q (q (w 0x9ca032c0f7021a 0x1fb442882df05de 0x28ac38640838e1a 0x702058c31b0c86) (w 0x15c46e180830432 0x151c31288510b62 0xcc032831b0162 0x129c1108041009a)) (q (w 0xbc3a7804d0056 0x13401584a70ea6 0x135c005886e8067 0x24046fa8e470792) (w 0x21642c5859b07ee 0x21442d880d9168a 0x18b407585470636 0x1cea005c625088a)))) (q (q (q (w 0xcc3a084a70cf6 0x1d6c02680410056 0x6ec01e8d528057 0x10c43ae868b002e) (w 0xc200bc04d01ee 0x8400a8751043a 0x3dc23a80218636 0x7e200bc06f002e)) (q (w 0x82c6ca80930466 0x1f6c00ec68b003a 0x2612018c5810cf6 0xc400a87510016) (w 0x2e037804d002e 0x16f200bc0150ca5 0x129c01080f702b2 0x1d743168b450ea2))) (q (q (w 0xc48d831b002e 0x2c015804d002a 0x103400e87a88017 0x162c2d48a48802f) (w 0x1a4426d89010196 0x1d443a7801d8862 0x88433d80150006 0x11d4005804d002e)) (q (w 0x544e9400b8056 0x1d6c026800b002f 0x8625387c08017 0x1304005c00b0e99) (w 0x13433180248057 0x2e015800b0bae 0x132012c0390e5d 0x2e014800b002e)))))) (q (q (q (q (q (w 0x38a00bc0030e8d 0x3dc00a8739008e 0xa6005811b0232 0x13143a9862909c9) (w 0x1d7404b81af0052 0x2c08c80f70102 0xc60d784e48057 0x1edc61580970c16)) (q (w 0x3dc04080150f6a 0x25a019c00b0232 0x3cc21340318062 0x46416c8081024a) (w 0x2c030811b0172 0x1060058629007b 0x182c01e404d8056 0x1343e0875d1856))) (q (q (w 0x3dc0158033098a 0x314086800c8057 0x5a019c00b01ee 0x46416c8015102a) (w 0x136c00581150066 0x1be01580658052 0x3af40238033002d 0x3dc00a84a70eaa)) (q (w 0x1bc3a9800b0232 0x5e00580610052 0x13241728b070035 0x18b440a834909ba) (w 0x1eb4030854b0186 0x2c05780150f66 0x2c08c82d90082 0x5a00dc0170056)))) (q (q (q (w 0x5e015801b08da 0x99404781af03c5 0x543da879d0037 0x5c005811901ee) (w 0x4cc01887a88053 0x2c08c80f70102 0x2943cf402b802e 0x131401586290eba)) (q (w 0xa400b80f70016 0xcc45487368057 0xb6431481150266 0xa400b800b0232) (w 0x27439b40318056 0x3af43d540418016 0x54020815b0006 0x1e7c02380330052))) (q (q (w 0x46400d87a10062 0x10600b800b01ee 0x1f2c3e0811f1021 0x46c05c80150082) (w 0xa401586430016 0x6c3b2402b8062 0x2c08c80f7002a 0x840158031002e)) (q (w 0x5e01480310056 0x19200dc01f0151 0x2c314804d007a 0x2c05785b2803f) (w 0x1b2010c015002e 0x4b2014c021003e 0x46416c80af032e 0x5c005811b0172))))) (q (q (q (q (w 0xa60108029002f 0xa4010801f0461 0xafc00d8ae2803f 0x18a404081af0132) (w 0x25c45487a88037 0xcc39b879d0036 0x5431481150266 0x46416c811b01ee)) (q (w 0x16ba00dc01f0016 0x3dc0058015014a 0x1d7200ac01b003e 0x8c40108015002e) (w 0x1d642c080210036 0x21a005c00b015e 0x5e40e180d503e6 0x561f3806700a2))) (q (q (w 0x7d4167819f01d1 0x2c05b80b3028a 0xe742058014802f 0x107c00b800d021e) (w 0x221402f80f5016a 0x221200ac0b709c6 0x5600a80b702ee 0x2dc00bc4bf1411)) (q (w 0x5e200dc75d0e9e 0x4fc1ff85f504c2 0x37c52f80850cae 0x17041cd801101c2) (w 0x543128bcf000a 0x2dc24a801b110a 0x1d6c397844701ea 0x1d32002c7510ea6)))) (q (q (q (w 0x143a7801185da 0x16409540058eaa 0x29dc368810304aa 0x1e0436486a301f2) (w 0xd1455981ff05ba 0x2200ac31b112a 0x29c00640098cc6 0x12fc073401b81a2)) (q (w 0x6c16c80fb102a 0x2c0408b23022a 0x40402d401f8ea2 0x7c002402180f2) (w 0x44c06940058ea6 0x454010800d00ea 0x7e59186290102 0x43c08580b50019))) (q (q (w 0x161c24a80f508ca 0x1d4400880050e5e 0x163a787550ea6 0x1d44002800b003d) (w 0x2c0c03840058ea6 0x1ac5578a390676 0x126c03e8007072a 0x1d6c3ab8d0d0b0a)) (q (w 0x198c18d800b0e5e 0x1e3a6800508a6 0x1cc03b88451471 0x2c24d807d0276) (w 0x7e0058fcc8023 0x1d3c00281c9000e 0x1f4071813a800f 0xa608a81110936)))))))) (q (q (q (q (q (q (w 0x1c4169810703f1 0x48400680730166 0xc6014872e8057 0x36a019c00b0ead) (w 0x42424d899506d6 0x1acc279884d0c52 0x67a01ec00b0146 0x25c03b808d1326)) (q (w 0x18a4000810901a6 0xf401840418016 0x18459280fa8063 0x17446586fa807b) (w 0x1d5c2668adb145a 0x2a4c01e84fd01f6 0x14018800b00c2 0x1d4c3a78755000e))) (q (q (w 0x197c34685aa800b 0x1e005808b015a 0x1c2348c791109 0x18cc06480c1020e) (w 0x21140e28bc9090e 0xc605a808b01a2 0x7e42048257047d 0x18e431d8c390a36)) (q (w 0x41c0f04007800e 0x5d41ad403d848e 0x11a40fc804904ae 0x1e1461c80c905ae) (w 0x2114223802f168e 0x34018804b007a 0x138c0a181c5016a 0xee2023c08b01a2)))) (q (q (q (w 0x1c442804707fe 0x12c01e8045108a 0x71405a800d0062 0x1c2003c08b01a2) (w 0x34406b800d0202 0x454099801a807b 0x3fa00dc0810c52 0x56c09280b914c6)) (q (w 0x1c07983130e9a 0x198c2498c350062 0x14016875d0036 0x29c4c68e62800f) (w 0x20431480a1024e 0x1d4200dc08b005e 0x2b4c6864007800e 0x13540ad852709e6))) (q (q (w 0x40400640318016 0x1c0188750808b 0x2c8c3aa8005005a 0x6cc0cc40078016) (w 0x1401784de805b 0x2743a6402f800e 0x1d5c465875c8063 0x114c5e980310016)) (q (w 0xc400d874c8063 0x14003802f08a6 0x2c59140058eaa 0x163a98005000f) (w 0x408480970055 0x4440634001822a 0xae02b80048037 0x13143a88bcd0009))))) (q (q (q (q (w 0x163aa802b000a 0x125c21880ab17f5 0xae00580f10d16 0xc242868d530199) (w 0x2f2015c1610056 0xf247b98543095a 0x2e0c6a9402f9aa6 0x42400d80cf01ba)) (q (w 0x18a4002868b0cc6 0x2204571864c8037 0x10c41ca81631972 0xc6005868b092e) (w 0xe5c027810b0089 0x10c4210807d0022 0x52008c499013e 0x27c0ef401582b2))) (q (q (w 0x1f040768742808b 0x142908116808f 0x1143ae80370636 0x26201bc0050636) (w 0x36c439a862915c6 0x1a2c067875301da 0x1163ae84e7008e 0x1e3c2238491004d)) (q (w 0x127c00b8104804f 0x11401380090e76 0x32004c005006e 0x48404883c902fa) (w 0x12643458489017a 0x25c12d8160802f 0x1fc3ec4017802e 0x22040674017802e)))) (q (q (q (w 0x125c2188395005a 0x5c3a187210d16 0x2401980050af6 0xba00bc00b0eba) (w 0x1a2c24487590112 0x142c0875b0932 0x1d7400b872f0636 0x6c3a640178ea6)) (q (w 0x1e5c31480008037 0xc439040018036 0x1400087430e6a 0x44402040018016) (w 0xcf4331801b0f2e 0x1d4c00b80010e5e 0x42000c0090eba 0x4600282ad00f6))) (q (q (w 0x1d4c00880290e99 0x444d387b48023 0x1cbc00380010012 0x33041ae40018072) (w 0x4397400980c6 0xcc2c280150003 0x56345802a8023 0xeb44d086170651)) (q (w 0x343424b8163072a 0x2c00880050e9a 0x5e17d80048023 0x1d3c04a82650025) (w 0x3c5c24b8431002a 0xe5400e40138016 0x1a441328bdd1972 0x198c24b84310e9e)))))) (q (q (q (q (q (w 0x4c0058453000a 0x142c2801708a6 0x1d4c00880010066 0x14c12084828003) (w 0x3cc0308129068e 0x6dc15f83130586 0x1d6a008c0810c4e 0x57438b40018002)) (q (w 0x3d4178834502aa 0x5043a8875d093e 0x400284a70636 0x474450875c8027) (w 0x1401d849f020a 0x129c009874d0ea2 0x943978001000a 0xa042b58a9c8027))) (q (q (w 0x1d34404831b0b92 0x3c0008fbd0066 0x338a007c0010e9e 0xcc19e800f0022) (w 0x148405f875c8023 0x23c1ae401588ea 0x21443ac83130b86 0x242bd891d0b62)) (q (w 0x198c007869104ca 0x2c3218033000a 0x1a4431381308013 0x242bd874f0eb2) (w 0x540088033000a 0x4c00080050022 0x2c7e6875b000e 0x1d7a002c2210003)))) (q (q (q (w 0x15ec01940078002 0x3404d896e8013 0x232006c62301ae 0xfc19981070152) (w 0x340da82c3057e 0x3631180810042 0x8c3aa80191125 0xec3ae80090e82)) (q (w 0x1d62007c00b0006 0x3bc1e48cdf18ea 0x10c250807d01ca 0xec3ae8009001e) (w 0x3e00380050006 0x18145f283f10719 0x1a7436186e90566 0x2b9438780bb006a))) (q (q (w 0x3f40ac8cfd0252 0x1d3400780050012 0x1f740068002800b 0x3600580010a92) (w 0x16c054803f01ad 0xc199810700aa 0x6dc7278cc5000e 0x204004833d001a)) (q (w 0x163a78001000a 0xd74034812f0655 0x9943438123007a 0x1d6c0618007000a) (w 0xa000c01f0002 0x2c8c003800108a6 0x16 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h79 h92 h100 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2725234 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨Z286,(R u57 Z1248 57),Z2214,Z3293⟩,⟨Z532,Z1537,Z2399,Z3755⟩,⟨Z898,Z1757,(R u60 (R u52 Z2656 52) 60),Z4042⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1140 21),(R u100 Z2044 100),(R u121 Z3037 121)⟩,⟨(R u1 Z408 1),Z1331,(R u100 Z2264 100),Z3322⟩,⟨Z567,Z1571,Z2435,Z3901⟩,⟨(R Z934 u81 81),(R Z1817 u97 97),Z2794,Z4070⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨(R u14 Z465 14),(R Z1390 u92 92),Z2330,Z3500⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1620,Z2486,Z3933⟩,⟨(R Z983 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2838,Z4129⟩⟩,⟨⟨Z172,Z1218,Z2147,(R Z3210 u122 122)⟩,⟨Z499,(R u14 Z1506 14),Z2358,Z3632⟩,⟨(R u14 Z793 14),Z1656,(R (R Z2593 u116 116) u122 122),Z4017⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),Z2888,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u121 Z1271 121),Z2219,Z3300⟩,⟨Z541,(R Z1547 u78 78),Z2409,Z3816⟩,⟨(R Z908 u17 17),Z1782,(R u52 (R Z2670 u36 36) 52),Z4049⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R u100 Z2048 100),(R u121 Z3041 121)⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),(R u37 Z2278 37),Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1580,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3911⟩,⟨Z954,(R u100 Z1851 100),Z2799,Z4077⟩⟩,⟨⟨(R u65 Z127 65),Z1193,(R u121 Z2096 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z471 14),(R u21 Z1449 21),(R u14 Z2339 14),Z3521⟩,⟨(R u14 Z681 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z988 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2842,Z4134⟩⟩,⟨⟨(R u100 Z177 100),Z1223,Z2161,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z506 u78 78),(R u14 Z1512 14),Z2369,Z3644⟩,⟨Z797,Z1729,Z2610,Z4024⟩,⟨(R (R Z1040 u92 92) u116 116),Z1958,Z2900,(R (R Z1040 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),Z2011,(R u121 Z2939 121)⟩,⟨Z396,Z1288,Z2250,Z3310⟩,⟨Z548,(R Z1552 u78 78),Z2416,Z3823⟩,⟨Z923,(R u100 Z1797 100),Z2768,Z4056⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),(R u100 Z2054 100),(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3424⟩,⟨Z598,Z1588,Z2471,Z3922⟩,⟨Z968,(R (R u100 Z1865 100) u116 116),Z2806,Z4116⟩⟩,⟨⟨Z139,Z1200,(R u121 Z2109 121),Z3198⟩,⟨Z475,(R u85 Z1482 85),Z2343,Z3545⟩,⟨(R u14 Z688 14),Z1641,(R u52 Z2557 52),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u52 Z996 52),(R u37 Z1908 37),(R Z2855 u117 117),Z4141⟩⟩,⟨⟨Z181,Z1227,(R Z2168 u122 122),Z3257⟩,⟨(R Z511 u78 78),(R u14 Z1516 14),(R Z2380 u78 78),Z3651⟩,⟨Z823,(R u100 Z1749 100),(R Z2642 u116 116),Z4030⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),(R Z2907 u116 116),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,Z2031,(R u121 Z2943 121)⟩,⟨Z403,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2256,Z3317⟩,⟨(R Z560 u79 79),Z1558,(R Z2431 u79 79),Z3866⟩,⟨Z927,(R u100 Z1801 100),Z2790,Z4063⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),Z2061,(R u121 Z3137 121)⟩,⟨Z459,Z1381,(R u101 Z2316 101),Z3491⟩,⟨(R Z614 u92 92),(R Z1603 u79 79),Z2482,Z3929⟩,⟨Z972,(R (R u100 Z1869 100) u116 116),Z2823,Z4123⟩⟩,⟨⟨Z152,Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨Z479,Z1500,(R u14 Z2347 14),Z3610⟩,⟨(R u14 Z789 14),Z1648,(R (R Z2588 u116 116) u122 122),(R (R Z3974 u15 15) u79 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1932 101),(R u52 Z2860 52),Z4150⟩⟩,⟨⟨(R u100 Z185 100),Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3261⟩,⟨Z520,(R u14 Z1520 14),Z2387,Z3670⟩,⟨(R (R Z827 u78 78) u79 79),(R u100 Z1753 100),Z2646,Z4035⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),(R Z2911 u116 116),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1081 21),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨(R (R Z297 u69 69) u78 78),(R u57 Z1251 57),Z2215,Z3294⟩,⟨(R Z533 u15 15),Z1539,(R Z2404 u15 15),Z3756⟩,⟨Z901,Z1758,(R u60 (R u52 Z2658 52) 60),Z4043⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1141 21),Z2045,(R u121 Z3038 121)⟩,⟨(R u1 Z415 1),(R (R Z1336 u92 92) u122 122),(R u100 Z2267 100),Z3323⟩,⟨(R (R Z587 u44 44) u140 140),(R Z1574 u15 15),Z2439,Z3908⟩,⟨Z936,(R u100 Z1845 100),Z2795,Z4071⟩⟩,⟨⟨(R u65 Z118 65),Z1187,(R u57 Z2076 57),Z3158⟩,⟨(R u14 Z466 14),(R Z1391 u92 92),Z2332,Z3505⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2487,Z3936⟩,⟨(R Z984 u81 81),(R u101 Z1889 101),Z2839,Z4131⟩⟩,⟨⟨(R u100 Z174 100),Z1219,Z2148,Z3211⟩,⟨Z500,Z1507,Z2361,Z3633⟩,⟨Z794,(R Z1657 u92 92),Z2594,Z4018⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1938 101),Z2889,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨(R (R Z348 u69 69) u79 79),(R u121 Z1274 121),Z2220,Z3304⟩,⟨Z542,(R Z1549 u78 78),Z2411,Z3817⟩,⟨Z920,Z1785,Z2753,Z4050⟩⟩,⟨⟨(R u65 Z70 65),(R Z1154 u151 151),(R u100 Z2049 100),Z3105⟩,⟨(R u65 Z437 65),(R (R Z1340 u92 92) u122 122),(R u37 Z2281 37),Z3352⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3916⟩,⟨Z956,(R u100 Z1853 100),(R Z2802 u117 117),Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z1196,(R u121 Z2100 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z472 14),(R u85 Z1475 85),Z2340,Z3522⟩,⟨(R u14 Z683 14),Z1634,Z2541,(R (R Z3964 u15 15) u79 79)⟩,⟨Z989,Z1905,Z2849,Z4137⟩⟩,⟨⟨Z178,Z1224,(R Z2164 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z507 u78 78),Z1513,Z2372,Z3645⟩,⟨Z820,Z1730,Z2613,Z4025⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1959 37),Z2901,(R (R Z1041 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1111 85),Z2019,(R u121 Z2940 121)⟩,⟨Z399,Z1305,(R u100 Z2251 100),(R Z3313 u124 124)⟩,⟨Z554,Z1553,Z2420,Z3824⟩,⟨Z924,(R u100 Z1798 100),Z2770,Z4057⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),(R u100 Z2055 100),(R u57 Z3117 57)⟩,⟨(R u65 Z446 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3427⟩,⟨Z602,Z1592,Z2474,Z3923⟩,⟨Z969,(R u100 Z1866 100),Z2811,Z4117⟩⟩,⟨⟨Z141,Z1202,Z2117,Z3199⟩,⟨(R u14 Z476 14),(R u85 Z1487 85),(R u14 Z2344 14),Z3606⟩,⟨(R u14 Z690 14),Z1642,Z2560,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1001,(R u37 Z1910 37),(R Z2856 u117 117),Z4144⟩⟩,⟨⟨(R u100 Z182 100),Z1228,(R Z2169 u122 122),Z3258⟩,⟨Z512,(R u14 Z1517 14),Z2382,Z3663⟩,⟨(R (R Z824 u78 78) u79 79),(R u100 Z1750 100),(R Z2643 u116 116),Z4032⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R Z2908 u116 116),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1130 21),(R Z2034 u36 36),(R u121 Z2944 121)⟩,⟨Z404,(R (R Z1313 u58 58) u154 154),(R u100 Z2258 100),Z3318⟩,⟨(R Z564 u79 79),Z1560,(R Z2432 u79 79),Z3868⟩,⟨Z929,Z1808,Z2791,Z4064⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1169 85),Z2064,(R u121 Z3138 121)⟩,⟨(R u14 Z460 14),Z1384,(R u101 Z2317 101),Z3495⟩,⟨(R Z615 u92 92),(R Z1605 u79 79),Z2483,Z3930⟩,⟨Z979,(R (R u100 Z1870 100) u116 116),Z2824,Z4124⟩⟩,⟨⟨Z155,Z1215,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3206 u122 122)⟩,⟨Z488,Z1501,(R u14 Z2348 14),Z3611⟩,⟨(R u14 Z790 14),(R Z1653 u92 92),(R (R Z2589 u116 116) u122 122),(R (R Z3977 u15 15) u79 79)⟩,⟨Z1016,(R u101 Z1933 101),Z2862,Z4152⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1239 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3262⟩,⟨Z521,Z1527,Z2388,Z3690⟩,⟨Z883,(R u100 Z1754 100),(R u60 (R u52 Z2649 52) 60),Z4039⟩,⟨Z1076,(R Z1983 u167 167),(R u57 Z2923 57),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1083 21),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1265 121),Z2217,Z3298⟩,⟨(R Z534 u15 15),Z1541,(R Z2406 u15 15),Z3800⟩,⟨Z903,(R Z1763 u97 97),(R u60 (R u52 Z2662 52) 60),Z4046⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1142 21),Z2046,(R u121 Z3039 121)⟩,⟨(R u1 Z421 1),(R (R Z1337 u92 92) u122 122),(R Z2272 u124 124),Z3325⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1577 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨Z941,(R u100 Z1846 100),Z2796,Z4072⟩⟩,⟨⟨(R u65 Z125 65),Z1190,(R u57 Z2080 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z469,(R Z1392 u92 92),(R u14 Z2333 14),Z3517⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3938⟩,⟨(R Z985 u81 81),(R u101 Z1891 101),Z2840,Z4132⟩⟩,⟨⟨Z175,Z1221,Z2150,Z3231⟩,⟨Z501,(R u14 Z1510 14),Z2366,Z3635⟩,⟨Z795,(R Z1658 u92 92),(R u52 Z2600 52),Z4019⟩,⟨(R Z1038 u116 116),(R u101 Z1939 101),Z2894,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1277 121),Z2221,Z3305⟩,⟨Z546,(R Z1550 u78 78),Z2413,Z3820⟩,⟨Z921,(R (R Z1788 u33 33) u36 36),Z2764,Z4054⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨(R u65 Z440 65),Z1341,(R u37 Z2287 37),Z3359⟩,⟨Z592,Z1584,Z2465,Z3917⟩,⟨(R Z959 u17 17),(R u100 Z1855 100),(R Z2803 u117 117),Z4114⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R u121 Z2102 121),Z3192⟩,⟨Z473,(R u85 Z1478 85),Z2341,Z3524⟩,⟨(R u14 Z684 14),Z1635,Z2551,(R (R Z3965 u15 15) u79 79)⟩,⟨Z990,(R u37 Z1906 37),Z2850,Z4139⟩⟩,⟨⟨Z179,Z1225,(R Z2166 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z508 u78 78),(R u14 Z1514 14),(R Z2377 u78 78),Z3647⟩,⟨Z821,Z1732,Z2632,Z4026⟩,⟨(R u21 Z1044 21),(R u37 Z1960 37),Z2905,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1112 85),Z2025,(R u121 Z2941 121)⟩,⟨Z401,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2253,(R Z3315 u124 124)⟩,⟨Z558,Z1554,Z2425,Z3825⟩,⟨Z925,(R u100 Z1799 100),Z2771,Z4058⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R u100 Z2056 100),(R u57 Z3118 57)⟩,⟨(R u65 Z447 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3430⟩,⟨Z604,Z1597,Z2476,Z3924⟩,⟨Z970,(R (R u100 Z1867 100) u116 116),Z2814,Z4120⟩⟩,⟨⟨Z146,Z1205,Z2135,Z3200⟩,⟨(R u14 Z477 14),(R u85 Z1488 85),(R u14 Z2345 14),Z3608⟩,⟨Z777,Z1646,(R (R Z2566 u58 58) u178 178),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u52 Z1005 52),(R u37 Z1911 37),(R Z2858 u117 117),Z4146⟩⟩,⟨⟨(R u100 Z183 100),Z1231,Z2170,Z3259⟩,⟨Z515,Z1518,Z2383,Z3665⟩,⟨(R (R Z825 u78 78) u79 79),(R u100 Z1751 100),(R Z2644 u116 116),Z4033⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),Z2909,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1131 21),(R u100 Z2042 100),(R (R u121 Z2945 121) u122 122)⟩,⟨Z405,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3319⟩,⟨Z565,Z1562,(R Z2433 u79 79),Z3895⟩,⟨(R Z930 u81 81),Z1809,Z2792,Z4068⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1170 85),(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨Z462,(R Z1388 u92 92),Z2325,Z3496⟩,⟨(R Z616 u92 92),Z1606,Z2484,Z3931⟩,⟨Z980,(R u37 Z1873 37),(R Z2829 u53 53),Z4125⟩⟩,⟨⟨Z158,Z1216,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3207 u122 122)⟩,⟨Z489,(R u14 Z1503 14),(R u14 Z2349 14),Z3612⟩,⟨(R u14 Z791 14),(R Z1654 u92 92),(R (R Z2591 u116 116) u122 122),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1018,(R u101 Z1934 101),Z2863,Z4153⟩⟩,⟨⟨(R u100 Z187 100),(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263⟩,⟨Z522,Z1530,Z2390,Z3694⟩,⟨Z894,Z1755,(R u52 Z2651 52),Z4040⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u57 Z2924 57),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z333,(R u121 Z1268 121),Z2218,Z3299⟩,⟨(R Z538 u15 15),Z1544,(R Z2408 u15 15),Z3810⟩,⟨(R Z906 u17 17),Z1765,(R u60 (R u52 Z2665 52) 60),Z4048⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1143 21),Z2047,(R u121 Z3040 121)⟩,⟨(R Z429 u137 137),(R (R Z1338 u92 92) u122 122),Z2276,Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1579 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3910⟩,⟨Z944,(R u100 Z1848 100),Z2797,Z4075⟩⟩,⟨⟨(R u65 Z126 65),Z1191,(R u121 Z2093 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z470 14),Z1393,Z2335,Z3519⟩,⟨(R u14 Z674 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3939⟩,⟨(R Z986 u81 81),(R u101 Z1895 101),Z2841,Z4133⟩⟩,⟨⟨(R u100 Z176 100),Z1222,Z2156,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z505,Z1511,Z2367,Z3639⟩,⟨Z796,Z1712,(R u52 Z2604 52),Z4023⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1941 101),Z2899,(R (R Z1039 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),Z2009,(R u121 Z2938 121)⟩,⟨(R Z374 u136 136),(R u121 Z1280 121),Z2222,Z3306⟩,⟨Z547,(R Z1551 u78 78),Z2414,Z3821⟩,⟨Z922,(R u100 Z1796 100),Z2767,Z4055⟩⟩,⟨⟨Z87,(R u85 Z1157 85),Z2051,(R u57 Z3111 57)⟩,⟨(R u65 Z441 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3422⟩,⟨Z595,Z1586,Z2468,(R (R Z3919 u15 15) u79 79)⟩,⟨Z967,(R u100 Z1859 100),(R Z2804 u117 117),Z4115⟩⟩,⟨⟨(R u65 Z130 65),Z1199,(R u121 Z2106 121),Z3193⟩,⟨Z474,(R u85 Z1481 85),(R u14 Z2342 14),Z3525⟩,⟨(R u14 Z687 14),Z1640,(R u52 Z2553 52),(R (R Z3966 u15 15) u79 79)⟩,⟨Z992,(R u37 Z1907 37),(R Z2853 u117 117),Z4140⟩⟩,⟨⟨(R u100 Z180 100),Z1226,(R Z2167 u122 122),Z3246⟩,⟨(R Z510 u78 78),Z1515,(R Z2379 u78 78),Z3649⟩,⟨Z822,(R (R Z1735 u33 33) u36 36),(R Z2641 u116 116),Z4027⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R Z2906 u116 116),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1128,Z2026,(R u121 Z2942 121)⟩,⟨Z402,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2254 100),(R Z3316 u124 124)⟩,⟨(R Z559 u79 79),Z1557,(R Z2430 u79 79),Z3854⟩,⟨Z926,(R u100 Z1800 100),(R Z2776 u53 53),Z4061⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),Z2057,(R u121 Z3132 121)⟩,⟨Z455,Z1379,(R u101 Z2313 101),Z3488⟩,⟨Z613,(R Z1600 u79 79),Z2477,Z3925⟩,⟨Z971,(R (R u100 Z1868 100) u116 116),Z2815,Z4122⟩⟩,⟨⟨Z149,Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3204⟩,⟨(R u14 Z478 14),Z1496,Z2346,Z3609⟩,⟨(R u14 Z788 14),Z1647,Z2574,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u52 Z1008 52),(R u37 Z1913 37),Z2859,Z4147⟩⟩,⟨⟨Z184,Z1232,Z2188,Z3260⟩,⟨Z516,(R u14 Z1519 14),Z2385,Z3668⟩,⟨(R (R Z826 u78 78) u79 79),(R u100 Z1752 100),(R Z2645 u116 116),Z4034⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R Z2910 u116 116),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1133 21),(R u100 Z2043 100),(R u121 Z3036 121)⟩,⟨Z406,Z1322,Z2262,Z3321⟩,⟨Z566,Z1566,(R Z2434 u79 79),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z932 u81 81),Z1811,Z2793,Z4069⟩⟩,⟨⟨(R u65 Z116 65),Z1180,(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨Z463,(R Z1389 u92 92),Z2329,Z3498⟩,⟨(R Z617 u92 92),Z1609,Z2485,Z3932⟩,⟨Z982,(R u37 Z1875 37),Z2837,Z4126⟩⟩,⟨⟨(R Z164 u36 36),Z1217,Z2144,(R Z3209 u122 122)⟩,⟨Z495,Z1504,Z2356,Z3613⟩,⟨(R u14 Z792 14),(R Z1655 u92 92),(R Z2592 u122 122),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1027,(R u101 Z1936 101),(R u52 Z2878 52),Z4163⟩⟩,⟨⟨Z188,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3292⟩,⟨Z528,Z1533,Z2394,Z3752⟩,⟨Z897,Z1756,(R u60 (R u52 Z2652 52) 60),Z4041⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R u57 Z2925 57),(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
