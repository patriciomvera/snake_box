import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228414548) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 14430036103) (lf 1117020816129425576)) (node (node (lf 92918464454789) (lf 1925315) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 14027448463) (lf 8523833435)) (node (lf 83417800140907063963435012) (lf 3959873587) (lf 8255168603) (lf 3260709)) (node (lf 121508719730837) (lf 4094074925) (lf 53332689952801) (lf 3252619))) (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 1044953874766020744) (lf 130307497500845)) (node (node (lf 9731956871) (lf 14362173526) (lf 9731956871) (lf 9731956871)) (lf 11611185293) (lf 14027448465) (lf 69827176546398)) (node (lf 47830433718291) (lf 34638307680295) (lf 6510321741) (lf 3277107)) (node (lf 14966841499) (lf 140200551866551) (lf 57731139264549) (lf 9664552976))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 468400752277372964) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 46734747664404) (lf 3187075)) (node (lf 963870385950048390) (lf 101717107974313) (lf 995415378645057692) (lf 3227975)) (node (lf 2214797329) (lf 4026925088) (lf 495453140528414758) (lf 15435874328))) (node (node (node (lf 13355835527) (lf 15772074038) (lf 13355835527) (lf 13355835527)) (lf 8560118005452542083208) (lf 15906611405) (lf 811059)) (node (lf 15944596496403) (lf 26941055115281) (lf 999917878962077846) (lf 3178773)) (node (lf 120407060603027) (lf 12819341499) (lf 140202833862871) (lf 3211615)) (node (lf 1351717) (lf 13758931077) (lf 8121032807) (lf 126454307012636)))) (node (node (node (node (lf 548883) (lf 15301640227) (lf 548883) (lf 548883)) (lf 8412526040113556504708) (lf 127008023044231) (lf 876643)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 16040845519) (lf 8255283261)) (node (lf 117108525670547) (lf 1482805) (lf 14967070875) (lf 3211559)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 53332622835744) (lf 85771570872336))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 647235) (lf 8523735143)) (node (node (lf 13892706439) (lf 125359358771296) (lf 13892706439) (lf 13892706439)) (lf 1433647) (lf 123709085556881) (lf 141304358887615)) (node (lf 47832446984211) (lf 34088551858214) (lf 51132995575837) (lf 3211583)) (node (lf 14966841487) (lf 17114325175) (lf 57731139018789) (lf 10469212184))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 1679437) (lf 7449976881)) (node (node (lf 7674638256168252833928) (lf 16644923512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 52232641470535) (lf 3260675)) (node (lf 18143619751945) (lf 136351858475188) (lf 53332690001999) (lf 3162443)) (node (lf 10625756950164750401552) (lf 680003) (lf 128108608413863) (lf 17046683672))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 1695823) (lf 2040021)) (node (lf 46731190509587) (lf 3288702993) (lf 15101272279) (lf 3326229)) (node (lf 1286173) (lf 1548349) (lf 17114603743) (lf 3318163)) (node (lf 55528894308389) (lf 117111747289221) (lf 7047258153) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 15638077639) (lf 1941613)) (node (node (lf 112709673787525) (lf 126458065109076) (lf 112709673787525) (lf 112709673787525)) (lf 4094009381) (lf 6510223439) (lf 8188166204)) (node (lf 117110136348821) (lf 32988906012708) (lf 6510321755) (lf 3326247)) (node (lf 10805764239) (lf 8523341883) (lf 8302034753247350751392) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 11275165736) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 876635) (lf 8523735087)) (node (node (lf 1771031555610981269512) (lf 136354475212896) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 4228243495) (lf 6107603027) (lf 140754602934462)) (node (lf 10256777044238822162438) (lf 105015777091751) (lf 123709890978005) (lf 3350935)) (node (lf 999903581619568782) (lf 4228358177) (lf 468429893160960036) (lf 12080021528))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 101716168335497) (lf 6241755205) (lf 60480388137040)) (node (lf 3422740499) (lf 1450033) (lf 47834259308566) (lf 3350935)) (node (lf 17593863929864) (lf 4228358203) (lf 69825364418639) (lf 3293515)) (node (lf 123705863938193) (lf 1613893) (lf 1071984270166769830) (lf 98966515908636))) (node (node (node (lf 13745036271621) (lf 15033983072) (lf 13745036271621) (lf 13745036271621)) (lf 876603) (lf 6375989319) (lf 1745077)) (node (lf 46731190542357) (lf 401425) (lf 16711885013) (lf 3293463)) (node (lf 3394471143134332141580) (lf 4094124085) (lf 140202699579599) (lf 3309923)) (node (lf 88253503491431971867082756) (lf 56630151012359) (lf 15638257893) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 1044953874766020804) (lf 893005)) (node (node (lf 112710479093893) (lf 139652204838996) (lf 112710479093893) (lf 112710479093893)) (lf 12685025453) (lf 5436448785) (lf 2089087)) (node (lf 954862087049461892) (lf 103916265447589) (lf 6241869853) (lf 3260715)) (node (lf 12819062935) (lf 69823216705591) (lf 9445746396616225063072) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1794253) (lf 140203773452495)) (node (node (lf 97316510998665) (lf 15772450916) (lf 97316510998665) (lf 97316510998665)) (lf 7449600047) (lf 1744981) (lf 17249059064)) (node (lf 12282159239) (lf 104465954168998) (lf 123709890928797) (lf 3293509)) (node (lf 2214830105) (lf 4161241136) (lf 61029808365639) (lf 14227767320))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 128105521225897) (lf 14027432133) (lf 1007715)) (node (lf 10403094675) (lf 3288719377) (lf 122060287959238) (lf 3293449)) (node (lf 1270064576834265106) (lf 4228341787) (lf 123710025195735) (lf 3244369)) (node (lf 417827) (lf 11953868503918561476612) (lf 1908841) (lf 116558702215196))) (node (node (node (lf 9740061023700435124228) (lf 15436636262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532077) (lf 6375989263) (lf 1153058409375531192)) (node (lf 29139004465157) (lf 97318457409680) (lf 6376104027) (lf 3244321)) (node (lf 121506572230797) (lf 499765) (lf 9371954918371161194702) (lf 3211631)) (node (lf 95119098552453) (lf 14430101703) (lf 15638257833) (lf 1597475))))) (node (node (node (node (node (lf 155653) (lf 14362001443) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 15503777927) (lf 1925227)) (node (node (lf 9731907717) (lf 16643981379) (lf 9731907717) (lf 9731907717)) (lf 1532067) (lf 14966972615) (lf 8523833403)) (node (lf 83418980732527781374738436) (lf 3691405331) (lf 4501428942933745877018) (lf 3309861)) (node (lf 121508719730829) (lf 4094074909) (lf 53332555735073) (lf 3187075))) (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (lf 100617059377319) (lf 1044953874766004360) (lf 130307833233580)) (node (node (lf 11745239183) (lf 15772336214) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 123709085573265) (lf 69827176546366)) (node (lf 30238247673863) (lf 34638307680279) (lf 53332555702301) (lf 3309875)) (node (lf 12819030159) (lf 17114325179) (lf 59930162520133) (lf 15771762704))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 468396903785332744) (lf 1794243) (lf 1144045712696787118)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 50583239688212) (lf 3195139)) (node (lf 18143619768341) (lf 136901614297269) (lf 1826911) (lf 3260743)) (node (lf 53328528744465) (lf 1597507) (lf 468430992672604198) (lf 876568))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 14832738445) (lf 679987)) (node (lf 29138736029715) (lf 3288703017) (lf 122060220711062) (lf 3227925)) (node (lf 12550627475) (lf 12685107355) (lf 15101321431) (lf 3244383)) (node (lf 29140078370853) (lf 15369674949) (lf 7047274537) (lf 10469859356)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 9887797121271134789636) (lf 117661971955796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 16040714383) (lf 8255152189)) (node (lf 117110136283283) (lf 33538661834773) (lf 122060556427418) (lf 3227943)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 53332488618016) (lf 10939924496))) (node (node (node (lf 4630618117) (lf 123156577386536) (lf 4630618117) (lf 4630618117)) (lf 127005875314855) (lf 745551) (lf 7449927759)) (node (node (lf 13892968591) (lf 126458870415456) (lf 13892968591) (lf 13892968591)) (lf 3288719399) (lf 15101206673) (lf 140203773386943)) (node (lf 47832446984199) (lf 34088551858198) (lf 6241820701) (lf 3277119)) (node (lf 855771900466610318) (lf 17114325167) (lf 59930162274341) (lf 286744))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 5436448837) (lf 7449747505)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 52232641372183) (lf 3293443)) (node (lf 17593863946260) (lf 136351858475176) (lf 69825498701911) (lf 3195211)) (node (lf 10805813393) (lf 811075) (lf 131407143297191) (lf 10469269532))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 876589) (lf 5436465223) (lf 2039989)) (node (lf 46732801122323) (lf 3288670225) (lf 136904298930391) (lf 3211543)) (node (lf 33537051025429) (lf 4094124085) (lf 140202699612375) (lf 3342687)) (node (lf 55528088969221) (lf 8412670172895966150788) (lf 66527500738601) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 14564253833) (lf 893029)) (node (node (lf 95118293082253) (lf 14227955796) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 5436465169) (lf 8188035132)) (node (lf 117110136283269) (lf 32988906012692) (lf 53332555816989) (lf 3162411)) (node (lf 12819112087) (lf 4228309039) (lf 9445746397716005191840) (lf 9664225296))) (node (node (node (lf 9463472261) (lf 15771959336) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 2951623176328392572936) (lf 139653010145376) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3154436111) (lf 5704933395) (lf 1153061708313116862)) (node (lf 12282159251) (lf 105015777091735) (lf 123709890977949) (lf 3178821)) (node (lf 999903581619536014) (lf 4228259873) (lf 486445941139210276) (lf 12214255640))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 101716705222821) (lf 7315497029) (lf 60480388137008)) (node (lf 5570224147) (lf 3288719401) (lf 51682885550102) (lf 3178761)) (node (lf 1270046982634954770) (lf 4094124083) (lf 12913153249393756520526) (lf 3342667)) (node (lf 1335331) (lf 55531042086981) (lf 127558852591782) (lf 100066027552796))) (node (node (node (lf 22541666164741) (lf 15301640259) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 7449731143) (lf 136354744402100)) (node (lf 29138736029701) (lf 97318524493969) (lf 16711950553) (lf 3244315)) (node (lf 3394471143134332092428) (lf 4094124061) (lf 14967038159) (lf 3342691)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 128108608659625) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 17046683683) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 972891882010476680) (lf 892973)) (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 6510223377) (lf 69827243663455)) (node (lf 954862087519248516) (lf 12416622741) (lf 53332555767885) (lf 3309867)) (node (lf 14966546583) (lf 69823216672815) (lf 6913040483) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 1925325) (lf 140203773452463)) (node (node (lf 114908697043081) (lf 136354743648356) (lf 114908697043081) (lf 114908697043081)) (lf 4058562945784431820814) (lf 51132995510293) (lf 17249059040)) (node (lf 14429642887) (lf 104465954168982) (lf 123709890863261) (lf 3342661)) (node (lf 53328528777241) (lf 4161241120) (lf 56631493189671) (lf 14362001432))) (node (node (node (lf 13355786375) (lf 125356540198966) (lf 13355786375) (lf 13355786375)) (lf 6789194545579406164104) (lf 14832771277) (lf 1007699)) (node (lf 10403111059) (lf 401455) (lf 999917878962077846) (lf 3326217)) (node (lf 10537361555) (lf 8254906427) (lf 140202833862875) (lf 3342673)) (node (lf 811043) (lf 11953940561512599404548) (lf 7047274597) (lf 117658213859356))) (node (node (node (lf 92918464454791) (lf 876611) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 14027448519) (lf 1040507)) (node (lf 46731190509573) (lf 3691421747) (lf 6241869907) (lf 3178789)) (node (lf 121506840682645) (lf 4094009373) (lf 1843297) (lf 3285391)) (node (lf 125905692598437) (lf 15503843527) (lf 16712016101) (lf 1335363))))) (node (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 125905692565637) (lf 127008023109831) (lf 893035)) (node (node (lf 11342520453) (lf 16644595832) (lf 11342520453) (lf 11342520453)) (lf 1925307) (lf 16040714439) (lf 8255135803)) (node (lf 83418980840616371454885892) (lf 3959840787) (lf 14967087323) (lf 3326245)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 53332622934096) (lf 3219847))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 647245) (lf 130307833036972)) (node (node (lf 13892722831) (lf 136353804124246) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 15101206733) (lf 69827176415294)) (node (lf 47830433718279) (lf 30239992635415) (lf 6510321693) (lf 3326259)) (node (lf 14966513807) (lf 12819292335) (lf 59930162520101) (lf 136349106503696))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 1925339) (lf 7449976937)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 990910679573102740) (lf 3227907)) (node (lf 13745439023113) (lf 136901614297257) (lf 53332690034775) (lf 3293511)) (node (lf 6509830169) (lf 565315) (lf 495453140528185382) (lf 1925144))) (node (node (node (lf 13355901063) (lf 139650191573046) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034107016) (lf 15906480269) (lf 67076786634802)) (node (lf 46730922074131) (lf 3288702993) (lf 123709622509781) (lf 3277077)) (node (lf 14698111123) (lf 12819325083) (lf 140202833862863) (lf 3277151)) (node (lf 55528357437477) (lf 14295801989) (lf 66527500754985) (lf 15771861020)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 14564253893) (lf 1941739)) (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 8781650092566125265038) (lf 7315628093)) (node (lf 99516339626117) (lf 29140480991253) (lf 1810525) (lf 3260711)) (node (lf 8117414157133615890572) (lf 1564735) (lf 141302345474265) (lf 92368640737296))) (node (node (node (lf 2483200005) (lf 125355600674856) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 876623) (lf 7449927727)) (node (node (lf 1187857) (lf 15033262176) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 1008921229322190992) (lf 140754603065566)) (node (lf 10256632912558071889926) (lf 30239925518358) (lf 6241755165) (lf 3309887)) (node (lf 999887088542466190) (lf 1144019321196298414) (lf 486445941139456068) (lf 1335320))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 97318121824393) (lf 6241787981) (lf 7315529777)) (node (node (lf 1543675923) (lf 17047576702) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 51682885648454) (lf 3318163)) (node (lf 13745371906056) (lf 136351858458792) (lf 69825498701903) (lf 3244363)) (node (lf 15100813469) (lf 1614019) (lf 130857454854342) (lf 10940022812))) (node (node (node (lf 13745036271623) (lf 14362894422) (lf 13745036271623) (lf 13745036271623)) (lf 483375) (lf 6376005711) (lf 1876181)) (node (lf 15944596496389) (lf 401449) (lf 16711885015) (lf 3227927)) (node (lf 33537319477269) (lf 4094124061) (lf 14967070935) (lf 3162467)) (node (lf 55528894341157) (lf 1630279) (lf 8121032745) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 14027366537) (lf 7315693645)) (node (node (lf 112710479126669) (lf 15772319828) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 6510223437) (lf 67077457805372)) (node (lf 810733704834072708) (lf 29140413874196) (lf 6241869909) (lf 3195179)) (node (lf 14966595735) (lf 8523341879) (lf 9445746397716005126304) (lf 13087408144))) (node (node (node (lf 10000343173) (lf 136350717116456) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 1695949) (lf 69826438291503)) (node (node (lf 97316511015053) (lf 126459138850916) (lf 97316511015053) (lf 97316511015053)) (lf 7449468967) (lf 6107619411) (lf 140203706269886)) (node (lf 14429642899) (lf 105015642742935) (lf 121510733455517) (lf 3195205)) (node (lf 1318945) (lf 4094042145) (lf 1062977070777794724) (lf 548888))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 97318121808009) (lf 5167947789) (lf 60480119504944)) (node (lf 3025491222364862709779) (lf 26941189333009) (lf 122610110881991) (lf 3211529)) (node (lf 1270064574820999186) (lf 8254890043) (lf 12913288357932669026382) (lf 3178833)) (node (lf 303139) (lf 46734412128261) (lf 1071984270166769830) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 15302418532) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 5302181903) (lf 2039929)) (node (lf 46730922074117) (lf 97318390276241) (lf 1117015867454570708) (lf 3277083)) (node (lf 86322065875085) (lf 4094074925) (lf 17114587351) (lf 3211625)) (node (lf 88255274414894044026257412) (lf 12027664488512300269574) (lf 16712016103) (lf 12215148598)))) (node (node (node (node (lf 1597587) (lf 17046986878) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 1044949476048404616) (lf 7315693645)) (node (node (lf 918828892453707908) (lf 125358687682646) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 12396644407632502292496) (lf 69827243532351)) (node (lf 1237015) (lf 846777897163456660) (lf 6510321749) (lf 3326251)) (node (lf 12819062927) (lf 11732696719070832541742) (lf 106993846205060452603936802) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 1695939) (lf 140203773255855)) (node (node (lf 114910844559501) (lf 139653278580836) (lf 114910844559501) (lf 114910844559501)) (lf 11879702695) (lf 50583239802948) (lf 17249009888)) (node (lf 14429905047) (lf 101167352037526) (lf 121510330736797) (lf 3162439)) (node (lf 2214830097) (lf 34088887386144) (lf 61029808136231) (lf 15033171992))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123428) (lf 14027432077) (lf 1007667)) (node (lf 84672462880915) (lf 3288719377) (lf 122060287959190) (lf 3244301)) (node (lf 12550643867) (lf 3959840795) (lf 15101321435) (lf 3178845)) (node (lf 1351843) (lf 14295867589) (lf 66527500755045) (lf 123155772080156))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 1433763) (lf 14966989007) (lf 1007707)) (node (lf 46732801187861) (lf 3959857203) (lf 8255152219) (lf 3195173)) (node (lf 103914386137229) (lf 499757) (lf 53332690051153) (lf 3309935)) (node (lf 99517145063557) (lf 13893165191) (lf 15638241449) (lf 1597603))))) (node (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (lf 8412490009117514285188) (lf 118211393151111) (lf 909419)) (node (node (lf 11342585993) (lf 17046683715) (lf 11342585993) (lf 11342585993)) (lf 1053944579064430754) (lf 13893165199) (lf 8255283293)) (node (lf 99516339626131) (lf 92484965266054652776169490) (lf 14832853147) (lf 3162407)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 53332622934048) (lf 9663873040))) (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 745549) (lf 1957999)) (node (node (lf 11745222791) (lf 139652339056726) (lf 11745222791) (lf 11745222791)) (lf 8707709976289488437388) (lf 14027432081) (lf 69826371108926)) (node (lf 47832447000599) (lf 34638307581975) (lf 6241820749) (lf 3162431)) (node (lf 14966841495) (lf 140200551833775) (lf 55531981545509) (lf 139647641436176))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277356552) (lf 1053962173398220994) (lf 7449976913)) (node (node (lf 7674638256168252850312) (lf 16643981419) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 1761367) (lf 3252619)) (node (lf 18143619768329) (lf 136901614280873) (lf 69825498701915) (lf 3342663)) (node (lf 6509830161) (lf 581699) (lf 131407277777063) (lf 16643981336))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 8707854109071898083468) (lf 2040037)) (node (lf 29139004465171) (lf 401453) (lf 14564384981) (lf 3293461)) (node (lf 981886983818403986) (lf 104466222637210) (lf 15101321423) (lf 3293535)) (node (lf 29139809902597) (lf 15369543813) (lf 8121032805) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 25841275035655) (lf 14564335815) (lf 1958123)) (node (node (lf 95117487743109) (lf 125358553464916) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 1712209) (lf 8188166236)) (node (lf 117108525670533) (lf 33538661720085) (lf 53332555817045) (lf 3309863)) (node (lf 10805797015) (lf 4228341815) (lf 9445746397716005191888) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 126455112319016) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 745539) (lf 8523735119)) (node (node (lf 44532435656713) (lf 15772418144) (lf 44532435656713) (lf 44532435656713)) (lf 7449485359) (lf 5839167571) (lf 140754603065534)) (node (lf 10256777027746147745798) (lf 34088551759894) (lf 105180088500219139439820828) (lf 3326271)) (node (lf 999903581619568790) (lf 4228358193) (lf 486445941139456036) (lf 11274616856))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 128104984289447) (lf 7315529805) (lf 7047094321)) (node (node (lf 3422724115) (lf 139654620758136) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715618958) (lf 51682885648406) (lf 3326211)) (node (lf 17593863946248) (lf 1531963) (lf 69825364451415) (lf 3260747)) (node (lf 15100813457) (lf 1630403) (lf 130857454854310) (lf 92369446043676))) (node (node (node (lf 22541666164743) (lf 15033172035) (lf 22541666164743) (lf 22541666164743)) (lf 876591) (lf 7449747535) (lf 1876149)) (node (lf 29139004497941) (lf 3288670225) (lf 15101272277) (lf 3277079)) (node (lf 3394471143134332141588) (lf 499771) (lf 17114587355) (lf 3228003)) (node (lf 55528894275589) (lf 56630687948871) (lf 13282196222757368004648) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 56627600613383) (lf 14564237449) (lf 7315693613)) (node (node (lf 95118293049477) (lf 136353669906516) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 53331750395921) (lf 7248511036)) (node (lf 954862087519248530) (lf 32988905898004) (lf 51133398294557) (lf 3244331)) (node (lf 10403111055) (lf 8523341871) (lf 9445746397715736690848) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 1679555) (lf 110621361574202983892762670)) (node (node (lf 97316511015049) (lf 15301697636) (lf 97316511015049) (lf 97316511015049)) (lf 4228243471) (lf 5839151123) (lf 141304358969569)) (node (lf 118209782145171) (lf 855785096552431766) (lf 123709890928845) (lf 3227973)) (node (lf 18143888220177) (lf 34088887386144) (lf 1892455) (lf 1597464))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 101716705222793) (lf 7315628109) (lf 59380607877168)) (node (lf 10134659219) (lf 3288719401) (lf 122609976533143) (lf 3227913)) (node (lf 1270064576834273307) (lf 4228341811) (lf 12913288357382577635406) (lf 3211601)) (node (lf 319523) (lf 55531042021381) (lf 130857387475110) (lf 13087506460))) (node (node (node (lf 9739988966106397196292) (lf 15435874371) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417379) (lf 7449862223) (lf 17249018041)) (node (lf 46732801155093) (lf 97318457409704) (lf 1794139) (lf 3326235)) (node (lf 103914386186381) (lf 4094074909) (lf 17114587343) (lf 3228009)) (node (lf 99517413531813) (lf 12027736546106338197510) (lf 136904835915945) (lf 548899)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 1044953874094915720) (lf 7315693613)) (node (node (lf 1216014783430647814) (lf 126458199326806) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992677) (lf 15101206735) (lf 69826438225983)) (node (lf 30238247673875) (lf 1499191) (lf 53332555767837) (lf 3227955)) (node (lf 14966546575) (lf 12819325111) (lf 1876069) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 1794255) (lf 1144045712696983758)) (node (node (lf 6493974569610265067656) (lf 15435915366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 50583239802900) (lf 3162371)) (node (lf 118209782145159) (lf 104465886920854) (lf 1008927827197329612) (lf 3211591)) (node (lf 6509830173) (lf 4161142816) (lf 495453140528414790) (lf 15301640216))) (node (node (node (lf 11208351879) (lf 12214689846) (lf 11208351879) (lf 11208351879)) (lf 8560081976655523119240) (lf 14832738501) (lf 811091)) (node (lf 1220629) (lf 3288703017) (lf 118761685827734) (lf 3293455)) (node (lf 14698127515) (lf 4501284810151336230938) (lf 123710025162959) (lf 3293533)) (node (lf 1368227) (lf 15369609413) (lf 57731273498665) (lf 125354795368476))) (node (node (node (lf 11342520455) (lf 1597547) (lf 11342520455) (lf 11342520455)) (lf 1532079) (lf 16040730831) (lf 1007675)) (node (lf 46732801122309) (lf 3557187603) (lf 6376087635) (lf 3227941)) (node (lf 121506572181645) (lf 499741) (lf 53332690051105) (lf 3342703)) (node (lf 125906229469349) (lf 15503909063) (lf 16712016041) (lf 14227767331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23461f785490999 0xc72469c5e110b9 0x235608682030712 0x235e08681fd0639) (w 0x133a46cc67b0d49 0xa840c248db895e 0x196c25e429f853e 0x196c35248dd8d1e)) (q (w 0x6cc032848c91bf 0x238615f82c30ace 0xfaa471c5f90839 0xc4a472c66f0ce2) (w 0x23a617d88e781ee 0x52a475c57109b1 0x1cc00548ed81ee 0x49c0a548ef80de))) (q (q (w 0x23ce31486a291e3 0x1a9447ac65d0655 0x159c2ae844691ef 0x23ee33184ce91f3) (w 0x12fa47ec2fb0655 0x41c0c248ff895e 0xfe426d490182b6 0x3bc18949038abe)) (q (w 0x1dec386490586ee 0x241e2cd85be8e1b 0x242642684f1107d 0x242e3e384f30f79) (w 0x1332486c7850e95 0x15d426e490f895e 0x1952488c841109e 0x17fc33c49138bc2)))) (q (q (q (w 0x245e1d4833a922b 0xffc48cc22b0ba5 0x24761ff85d29237 0x137248fc3ff09bd) (w 0x196c35049218ac6 0x138620084e09247 0x22e414349258aea 0x249e0ee81f703fe)) (q (w 0x1382494c3950d49 0x8b4034492b8ac2 0x24be2ee88a8925b 0xca2375c6eb0259) (w 0x1312159c2b70566 0xbec18a493187ba 0x1b3636686f09267 0x10cc38d87690ea1))) (q (q (w 0x8a419e46f184e6 0x24de200801e926b 0x1c7249cc1f70639 0x16c238ec2730da2) (w 0x1e04376493b8cc2 0x107c22c84208ddb 0x2064442801e927b 0x24fe20084de910b)) (q (w 0x17524a0c5e70f7d 0xe8414345d58456 0x250e30987be8743 0x130249bc3cf126d) (w 0x1a043524945895e 0x252633184c0928f 0x98a38dc71b04e5 0xcf24a5c5f9045a))))) (q (q (q (q (w 0x584285494d8456 0x253e46f84ce82c3 0x25460ef833d0fe9 0x1a4a4a9c6130d2d) (w 0x14f449849558a4a 0x256617683c092af 0xbec4adc3790621 0x1a4a4afc1e912bb)) (q (w 0xe5419449618cf6 0x25960f4831092c7 0x120c284c5090af1 0xc4a2bcc1b30356) (w 0x1e0436249678cc6 0x25ae005871712d3 0x10cc00589690e99 0x25b6018824292d3))) (q (q (w 0x1d324b7c2fb0621 0x19642d749718f02 0x25d62a584cc92e7 0xca24bbc395077d) (w 0xbec19449798cc2 0x25f604a80c092f7 0x6cc0d683650759 0x1b3e36886ce92ff)) (q (w 0x1b4625e865f0b59 0x14744a9c37912a5 0x1ec433387bf1303 0x7a412049838cd6) (w 0x1ee24c3c5e9130b 0x1a3a4c1c6691306 0xe544bd49898cf6 0x263632f84c09317)))) (q (q (q (w 0x263e28f80fd097d 0x23a24c8c5750d59 0x7142c3499386f2 0x265e309885a932b) (w 0x1aba198c3310d5d 0x135435649998752 0x19a444544d58cf2 0x26761bc83c09337)) (q (w 0x134a4cfc2ed0489 0x186c34849a1824e 0x1a424d2c3791347 0x15b426e49a78c92) (w 0x26ae176899c9353 0x1a3a4d6c49b0b11 0x19ec28e89af8c26 0x26ce07887d09363))) (q (q (w 0x1a4a4dac6671089 0x26e633d89b786f2 0x26ee36386c50015 0x5424dec6671179) (w 0x5740d749bf838a 0x270e25789749383 0x13424e2c65d0659 0x114c34749c7824e)) (q (w 0x272e11382869393 0x9ca4e6c0f71265 0x1974189496b92d6 0x26dc1bc80f7139f) (w 0x27424e9c81f13a3 0x1c5c13949d58a3a 0x12fc32d868e8e2f 0x276632e868e93af)))))) (q (q (q (q (q (w 0x10ca4edc6590b59 0xe1c143474d8e9a 0x196c34943878712 0x1ad24efc4bd13bb) (w 0x57c28549e18a86 0x261a4f2c56f13c7 0x3dc18a498785da 0x26ce07b89b293cf)) (q (w 0x23ba4f4c15d06cd 0xcea362c6c70d8a 0x197435246c78686 0x12f24f5c96311df) (w 0x1afc00549ed8a36 0x56c0d746bf8d82 0x27be0e2814e8d83 0x134a4f8c51f0b0d))) (q (q (w 0xea435a49f3823a 0x213c2c3854313eb 0xfb44ea81c51386 0x27de335851d0b96) (w 0x27dc4fcc9d11081 0x27e24fbc66b0a3a 0x20e24fcc66b0a3a 0x27e425789d5138e)) (q (w 0x27de1f6866b13ee 0x161a4fcc5430b0d 0x15bc35a49fb8a3a 0x27fe333889c93fb) (w 0x260a500c123029d 0x111a4fbc3ff13ee 0xbec1964a0382be 0x281e1ff888a940b)))) (q (q (q (w 0xcb2325c64b0b11 0x1342504c4d10cc6 0x199c4474a0b8cc6 0x283e0938a08941b) (w 0x26aa508c3790d21 0x8ac41389ab838a 0xfb41058a0f10aa 0x260c4fb866b107e)) (q (w 0x284e33b833a9307 0x281a50ac0f302a1 0x6224c1c9f71306 0x197434949f782b6) (w 0x260a50bc313140f 0x56c06e49838cd2 0x62250dc1091433 0x12bc4c74a1d82be))) (q (q (w 0xe0c07e8312943f 0x36606c81ac9443 0x2436219890d0ec1 0xd8c1c545578aae) (w 0x288e32d84cc86c7 0x162a512c2f10781 0x18c43504a278936 0x28ae33d89289453)) (q (w 0x15a43564a2d8a96 0x226a518c5cb145f 0x28c43de88591342 0x260c1f686ad0a86) (w 0xcc42e589910b96 0x268442c43318b96 0x13cc485889b0752 0x135435786ad0a86))))) (q (q (q (q (w 0xfb433a83310cf2 0xcc64c185cb0b92 0x226426ac4af138d 0xfb41ff88a70cd2) (w 0x172619887c910ca 0xde40f480f7062d 0x19a445e88991343 0x20dc335884f0cce)) (q (w 0xcc43e485c90456 0x6bc2438a028663 0x17261e788f90366 0x26f247cc5630b21) (w 0x280e1058837130e 0xcb2518c6691131 0xffc4538a33824e 0x8ac43282fb0416))) (q (q (w 0x12bc2684a039406 0x280e50187c8946b 0x213a51bc3d10989 0x210a501ca030cd6) (w 0x199c33588a9130e 0x260c1988a030d6e 0x6e41e049878416 0x23a43de4a3986fe)) (q (w 0x22344218a3b86f2 0x8ac42c86690cd6 0x280c35b89871056 0x1a4a198c9830662) (w 0x280e1c189878a56 0xc5451ec6610b5d 0x290632f85be947f 0x3c43e94a4389a2)))) (q (q (q (w 0x291e29588fe948b 0x2ac0d84a4981e2 0x292e05180c68157 0x12fa526c6290d41) (w 0x24c0c64a4f8a56 0x19ac19c883894a3 0x295631d828694a7 0x137a52bc55909b1)) (q (w 0x15a43584a59826e 0x29762cd85c094b7 0x261a39ac7850e69 0x19c19e4a5f8cf6) (w 0x78418e4a6180ca 0x29962a0858e94c7 0x1bc2533c4850c85 0x170a534c6330c6a))) (q (q (w 0x141c0b34a6b8cbe 0x29b63148a5c8a0f 0x1662537c6590b7d 0x158c2cb4a71894a) (w 0x1564299859294e7 0x29de309869094eb 0xb3a53cc6270d59 0xfb42e94a7b8146)) (q (w 0x29fe117833894fb 0x1372535ca6b09a1 0xdc18e4a8189ca 0x18a44484037806a) (w 0x2a1602d85d29507 0x136a367c6cf0015 0x16419e4a878ac2 0x2a2e118833c9513))))))) (q (q (q (q (q (q (w 0x6ca546c4ab018d 0x2840634a8f8146 0xe861d383a09523 0xce2549c52b0d2d) (w 0xb1419e4a958592 0x100c2104a978676 0x2a6e2b084dc9533 0x298a54ec6290ca5)) (q (w 0x189c35a4a6386d2 0xcdc16381b2953f 0xe8419d4aa1874a 0x2a962cd85c29547) (w 0x1e1a553c29705ed 0x29424642ef85de 0x2aae1e880469553 0x1a8a556c0fd149d))) (q (q (w 0xdfc3e94aaf8cf6 0x2ace1c686b09563 0x1cda55ac65d0656 0x25c61ed843312e2) (w 0x1ac255bc6130c32 0x81a55cc2870746 0x81e0ee803d0542 0x102a150c60f0c7d)) (q (w 0x183c320440b879e 0xfae1e683ea8c7f 0x240a320c3cd11c9 0x77c11948e589d2) (w 0x8de0ef82368467 0x190a11ac1df0469 0x183431246438c1e 0x188e30686228c4b)))) (q (q (q (w 0x299a104c1dd0411 0x75c10e49038c1e 0x8860eb8220843b 0xc1a10fc1d7043d) (w 0xf141ed430783b2 0xfd61e383f487b7 0x7c21fbc3c707ed 0xf141ec41f183aa)) (q (w 0x18de303863687b3 0x7ca2cec6090b39 0x7540fa41f383aa 0x24ae274892a83eb) (w 0x252a492c13b1249 0x7342e4494b80fe 0x299e2ed8a6c8b93 0x29a2536c605156d))) (q (q (w 0xb044704a698c0e 0x2ade2ed8a5c91c3 0x2a365c6cb0015 0x1b2400546c38d86) (w 0x1b2638982728017 0x9ca389c71504e5 0x1c7c18342738e32 0x1c6639083068e2b)) (q (w 0xc1a38fc723060d 0x1d2421943078e4a 0x1c8e3a584328e43 0x10ca392c74f0865) (w 0x1d4c21947498ea2 0x1d2e3b7859c8867 0x16723a7c7730b39 0x1db42ce47518ee2))))) (q (q (q (q (w 0x1c9e3c187268b3b 0x1cf2383c7830e0d 0x1e0c364473d8f06 0x1c863c187208d93) (w 0x1bf22cec7830b39 0x1e1436146fd8f0a 0x1c4e3c287128d87 0x1b5a391c7850e45)) (q (w 0x1e0437146d78f02 0x1bfe3c086fe8dc7 0x1cda385c7810e15 0x1e043a047378f02) (w 0x1d4e3c087768e83 0x1d2a38ac7810e29 0x1dec380474b8f02 0x1d0e3bd87428e03))) (q (q (w 0x9ca005c77b0015 0x1dec39242738ef6 0x1b663b486d88e4b 0x1b9a36fc7690dbd) (w 0x1da439c46e78ed2 0x1d163b487448e73 0x1d9a3afc7690ebd 0x1da436547678ed2)) (q (w 0x1d263b487488d97 0x1c12397c7310e5d 0x1cc437b47058e62 0x1c4639887108def) (w 0x1ba236dc7310db5 0x1cc418346e98e62 0x1cc6440801e860f 0x7a21ec43d003d)))) (q (q (q (w 0x1fe400f43cd879a 0x1db643f801e8ed3 0x7a1e1c3c3003d 0x10dc00f43cf879e) (w 0x110e221801e886f 0x7a3b7c825003d 0x21a400f477190ea 0x1dde444801e8ee7)) (q (w 0x7a3bdc86d003d 0x21e400f478190a6 0x1e163db801e8f07 0x7a3dbc871003d) (w 0x1e5400f47f9907a 0x7e3eb801e8f2b 0x111a00ec01d088d 0x4c22347d78ffa))) (q (q (w 0x6600c84468027 0x1cc2223c8150fad 0x74c3b44731902a 0x1db6409876c8ed3) (w 0x1d3a1e1c7fb0785 0x76c3a8474f83b6 0x16760ed859c8ea3 0x1dba3a5c1db0e95)) (q (w 0x202c3b8476f8fda 0x1dce40087728ee3 0x1dea3bbc81d0eed 0x1fd43c0477b900a) (w 0x1e0e40787828f03 0x1eda3c2c7ad0f09 0x1fc43fc47b7900e 0x1e2e3c587948faf)))))) (q (q (q (q (q (w 0x29b200fc7cd003d 0x7a451f4795878a 0x7a449d83108ff3 0xbfc17e896a8ffb) (w 0xc5c18981e7104b 0x6400e8884907b 0xf02429c8c90026 0xa5c104486986ee)) (q (w 0x8b42fc894b04c2 0x21c617d831290db 0x181414784530de1 0x211a43ac5af0b62) (w 0xbc41df48798c52 0x22062f3884490ff 0x216a444c5e71179 0x179c447493b8bce))) (q (q (w 0xde41bf87d09297 0x29b611585ce947f 0x2aee53b865d12c9 0xf6255ec6831251) (w 0x1c840f58abf8e66 0x632560c5af0b5a 0x1a3a561c31d040e 0x25a2562c5af0cb2)) (q (w 0x162a563c4b30962 0x7842d84ac9892a 0x12f406f865f063a 0x2b1c25f4acb8986) (w 0x2b360a8807300de 0x25aa4a4c9490625 0x902567c211042e 0x47c4dd4ad18416)))) (q (q (q (w 0x18a410a85c095a7 0x151c4a34ad58b36 0x124424a8432928f 0x2b66083877295af) (w 0x297256dc6150ca1 0x1bbc0984add842a 0xc9c1224adf8016 0xc044b54ae1829e)) (q (w 0x1814303865295c7 0x75c0ea824095cb 0x2ba609a80dc95cf 0x1dc4575c10702b6) (w 0x14456f4aed811a 0x53c12280f501ca 0x2b32577cae702a2 0x52a566c51f01e2))) (q (q (w 0xcaa578c11f01ca 0x2bd608f8af38606 0x2bde2f685e91175 0x2be628785470b0d) (w 0x2bee2d382210481 0xcaa57ec5a70cc9 0x168c3324aff8cc6 0x2c0e2ba86b49603)) (q (w 0x1b92582c51b1591 0x7ac1ec4b078016 0x1362584c5ad0b5e 0x1b1438b4b0b8aea) (w 0x23aa362c39315c2 0x38436548eb87f2 0x2b8631485be81c3 0x12442c54b0d8b36))))) (q (q (q (q (w 0x2c4604680c8961f 0xcb2589c65d0651 0x20c0644b158426 0x1f45484b17811a) (w 0x28404980be9523 0x2c6e30386509633 0x16bc4044b1d8c0a 0x194258fc1d503b6)) (q (w 0x48c5694b2188ee 0x2c8e09f877695a7 0x16b2270c13b09c1 0xf2c4398b258c26) (w 0x14742c54b27878a 0x181430586909653 0x2cb633d8a769657 0x19f41aa871d15ad))) (q (q (w 0x2cbe34b868f0b16 0x2cc6309851d1589 0x6341018461054d 0x2bb41438013021a) (w 0x28c0af815d0ee2 0x6cc0d780a1014a 0x2bb657588b91016 0x10cc32a84770b11)) (q (w 0x2b02599cae515ae 0x2cba560c6590cfa 0x79432983bf0572 0x14745728b310c26) (w 0x1dc406f8aaa966b 0x28425f84bd154e 0x6cc56380b50582 0x1ac039806f15da)))) (q (q (q (w 0x2bbc575813d0396 0x161c2a1823910b6 0x2b343ef849b0f3a 0x162c24a8ae70922) (w 0xefc1c683c106d2 0x2d457886c4816b 0xf041df836f06fa 0x2c9c28e81c5166a)) (q (w 0x2cca05acae515ce 0xae438e8b2f0a22 0x194c1b7837d092a 0x7141e083bf0cae) (w 0x2b9405a888f0c26 0x2bdc59382ed15ce 0x1b16305868e816b 0xf62555c13b127d))) (q (q (w 0x2b3612385b300e6 0x1c74576c35111b1 0xae41df4aef8c6e 0x166c56681e515de) (w 0x1c8c39987791612 0x160c2be8b330e42 0x2b0453b868f0a22 0x195c3298491092a)) (q (w 0x1de65728ae70c26 0x1a4a560c3010cc9 0x2bbe1b98acd8cfe 0x2cd205ac6710169) (w 0x22741768779038a 0x2bdc59380b51006 0x2c5c5488884816b 0x2bc610682448ef3)))))))) (q (q (q (q (q (q (q (w 0x2c2609a813b1109 0x2cbe15682af0d45 0x2cce1e483c50979 0x2cd630586070d45) (w 0xab41558b13165d 0x2cde01785b29627 0x136259cc7210ea9 0x1b3c39d4b3b87fe)) (q (w 0x2cf61e2802f07b2 0x29ea59fc4e709b9 0xea43584a7b874a 0x2d0e30485ae9683) (w 0xd5c5a2c7150e2d 0x2d2633085c2968f 0x2d2e15682ab065d 0x1992362c6050d89))) (q (q (w 0xa3434b4b4d8b36 0x18741e986d0969f 0x2b361b78acc96a3 0x112c5a9c9db0d1d) (w 0x2c1c0824b558c3a 0x2c1e02985c2820b 0x2d5e15782ab14b9 0x2d6603980f502a1)) (q (w 0x2b1a5adc59b0b5d 0x2ccc25f84c307a6 0x2d7e23b85be96bb 0x1cec1ec4b6188e2) (w 0x2c1e0288b0696c7 0x16b25b2c44b07b1 0x7ac59b4b678b36 0x114422b85b2966f)))) (q (q (q (w 0x182c30386a096d3 0xe4434186a496d7 0x2dbe25d8b3c96db 0x17325b8c4570b59) (w 0x166c5834b7387fe 0x162423786a096eb 0x18145a14b778a9a 0x187c14686909687)) (q (w 0x2dee1c883ba96f3 0x2df634385a50cc9 0x21924edc9db0d21 0x3340824b7f8aea) (w 0x187c4b98b789703 0x28060378a0096f3 0x12fa5c1c02d0485 0x1dc2069c0e501a6))) (q (q (w 0x2e16009801d0032 0x1ac25a7c28f169d 0x1cc1234b878d7a 0x139c48f4b8983d6) (w 0x2e3609e833e9717 0x1b425c7c54309b5 0x2e3a5c8c44b089e 0x2e4e08e8b8f87da)) (q (w 0x1a5a04fc09f0161 0x15343524b958b56 0x181430485ac972f 0x2e6e34186a29733) (w 0xcfa5cec13b0ee1 0x741e74b9f8416 0x112c22788dc9743 0x2e961be896a9747))))) (q (q (q (q (w 0x1c6a5bdc36f16f5 0xefa5d3c2d305be 0x643bd4ba9872e 0x2eae451801d0026) (w 0xe723bcc1cb0ef1 0x4fc26f472b8e56 0x5ac2814bad8802 0x2ec625884bc975f)) (q (w 0x30a5d9c4e71675 0x1082061c0c90322 0x151c3a4419187fe 0x151c3a64bb58a9a) (w 0x15d444c4bb78a9a 0x2eee31386a69773 0x195a5dec13d122d 0x125c2c54bbf8c26))) (q (q (w 0x2f062928586892f 0x2f0e08e83ed09c5 0x2f16565836913bd 0x2f1e28e86130da1) (w 0x2f260888113003d 0x2e861fc84011741 0x16b25e5c37f0775 0xf842114bcd8896)) (q (w 0x1a3a5e8c4a7179f 0xdf41e04bd38cfa 0xfe42b984d897ab 0x24f41f5841e97af) (w 0x2f260858bc897b3 0x8ca47bc39511ed 0x8ce2e985cd0592 0x2f425edc56d09b1)))) (q (q (q (w 0x19ac05a4bd18106 0x108401c8418816b 0x2f7e1f5841897bb 0x1ac435682cb0c7d) (w 0x100409f84da97c3 0x2f9633d86a097c7 0xb0606082c1154d 0x2fa53fc3a514fd)) (q (w 0x3c45274aa78142 0x2fa6247858a97cf 0x219a5f5cb57077d 0x2d842c44bed9666) (w 0x2fbe02a83f496c3 0x237630e83d311b9 0x2fc61c982190651 0x2b4c5f9c21b0659))) (q (q (w 0x2fd638d87170d96 0x2fde237846b0b7d 0xcc0624b6196c2 0xb941e04033818e) (w 0x2fe6111833885cb 0x2fee1f8821b0b85 0x1dc25fec56b09b1 0xa4c0f84bff826a)) (q (w 0xf5c07a84c29803 0x1ad431385c09807 0x173419885ce980b 0x6fc4f843318d32) (w 0x301e08e833693e3 0x159c604c49f0b2d 0x30363148be49817 0xec231817f0139)))))) (q (q (q (q (q (w 0x27606080c70536 0x194a241c4830815 0x56c3b74c0f8c26 0x304e30989da9823) (w 0x2a1260ac6110b69 0xde46094a8580b2 0x30662f3882c982f 0x1a9a60dc49b0cad)) (q (w 0x123c20e4c1d8c52 0x1afc39983da983f 0x17344c185ce9843 0x2a561658a949307) (w 0x308e09981390edd 0x8d2612c1070edd 0x18bc3504c2780c6 0x13b41ff84189853))) (q (q (w 0x30b61d086b09857 0x8d2617c1e11589 0x4e419e4c31857a 0x166c2ed85ae9867) (w 0x30960868c24986b 0x6560ca819b030d 0x30de28885450b0d 0x30e61be8b4f0781)) (q (w 0xcac57a821915c5 0x13fc25f4ae3865e 0x76419444ff89f2 0xf1c4e34c3b83ae) (w 0x5142684c3d8792 0xf141e483c7128a 0x21cc2f38b26987f 0xf2407b84c09883)))) (q (q (q (w 0xde455d4c43878a 0x311e33d8664988b 0x297a624c66b1075 0x14745994c4b86fe) (w 0x313e077814a989b 0x21aa628c1c50295 0x31344334c53987a 0x19bc4394c558cd2)) (q (w 0x269e4d386a298af 0xf2462cc2fb0cc9 0x317633d8c5b8796 0x27c262fcc4d10dd) (w 0xf9426249f18a96 0x179c2d64c61821e 0x1642631c3cb078a 0x12ac2c84c65839e))) (q (q (w 0x31a63098c6298cf 0x31ae31c83fb0b99 0x25d2636c5eb0b61 0x1342637c3c9078e) (w 0xf0a638c3c9078e 0x21ca639c01d0026 0x7a46364c758cda 0x1aca636c3cb078a)) (q (w 0x2f745ef4c778ad2 0x31e6336886697bf 0x19bc41d8c7b9886 0x2a6a63ecc410f6a) (w 0xf8c2da4c7f89d2 0x320e2fa88769903 0x220a642c1990d61 0xeea643cc7d0cd2))))) (q (q (q (q (w 0x7142c54c8986f2 0x317e62f88669917 0x24f2646c2eb077d 0x317a49ec3ff0bea) (w 0x189c2df4c5f990e 0x323e62e883a990f 0x221a648cc5d1891 0x324e2a185691456)) (q (w 0x29da648cc91110d 0xe543514c9586f2 0x31f43358882992f 0x3212647c851191e) (w 0x21446298a9b0ac2 0x323c44386b70f6a 0x321663e888318be 0x16fa629c4eb18a5))) (q (q (w 0x29e61e583c714f2 0x1ed44288c531909 0x314e63e888318be 0x16b262fc1cf0b2d) (w 0x13b426f4c858d12 0x4ec2714c8f80c6 0x323e64785d29933 0x21ba64dc06309bd)) (q (w 0x7342c94c5598aa 0x327e1ca832a993b 0x1adc6484ca185f6 0x328e093832a9923) (w 0x1ed2652c37f0781 0x70c4d64c3d987a 0x238647080c6994f 0x1382654c1b90775)))) (q (q (q (w 0x1642655c56309d2 0x14e45f64cad894a 0x1d40a84bed8a1a 0x73c3ea879301e2) (w 0x1312657c1b5039a 0x646394cb187c6 0x32ce0de83c098e7 0x1892639c87d18e5)) (q (w 0x6e40a54625854a 0x32de2b38590996b 0x32e62ac855f18e5 0x1ed265dc3950771) (w 0x156c2854cbd9886 0x33062ae8c72997f 0x14ec661ca210fa9 0x1adc62e8886998b))) (q (q (w 0x14dc662886698bb 0x3314649858e998b 0x31f444182fb18ba 0xdf44d14c5d90a2) (w 0x33160fa82469347 0x14ec663c1cd0b21 0x220c62e8c489993 0x243c4354c4998fa)) (q (w 0x221c53c85431972 0x320c43983c7161a 0x220c334866710ce 0x243e2ec8c4918fa) (w 0x29e262ec1271941 0x176c58688871926 0x14cc6614a79878e 0x18e46398cbf1907))))))) (q (q (q (q (q (q (w 0x311c44343318662 0xbec53c88770662 0x199c41d886710e6 0xf24487866b0cd2) (w 0x220c62988510796 0x317a198cc4918fa 0x3244428490f8ad2 0xcc663e88830662)) (q (w 0x320a53cc49f18e5 0x142c41d886705f6 0x214453c866b0cd2 0xcc463e888318a6) (w 0x214423e8cc090a3 0x13cc19884a50662 0x1952198cc7d1106 0xde434b485185da))) (q (q (w 0x31261988c5494f3 0x17d41ff8c8f0465 0x21bc6268c7898a7 0x31244418c410662) (w 0x31260f085b48663 0x16b262ac51d0979 0x317e1e583c50bba 0x21fa639c38d067d)) (q (w 0x8ac1304c79838e 0x320e17683b898fb 0xee2647c3a9067d 0x71c1e04c91871a) (w 0x32e663983309927 0xce265fc62713e9 0xde45964cc18752 0xe3416883b89987)))) (q (q (q (w 0xf2c1e38ae09997 0x3336385822095c3 0x221a63dcc7b0f69 0x13bc4378975191e) (w 0x310c43383310456 0xf1c1e484d1023a 0x310e63688230f6a 0x19940a1835b0775)) (q (w 0x1c4c1b582fd0626 0xad40f6821d0e12 0x177455285bf0b62 0x21cc6368c4310ee) (w 0xf241e384d118f6 0xf14003887b0fee 0x1ed4198831f0796 0x27d44434c4390d6))) (q (q (w 0x189c2a183310d36 0xeec1a98b448d37 0x2443d87f7168e 0xefa3fbc331063e) (w 0x1c3410e82df1972 0x1c3fb82690e32 0x82c198831f0012 0x13bc4334007856a)) (q (w 0x7140a1886f0982 0x170c34d8665000e 0xf141e483c70b7e 0x1e08e87b50796) (w 0x133400385dd18ad 0x21ac1e483c709a2 0x1e4a003cc431076 0xe24175818d0126))))) (q (q (q (q (w 0x50c3ea83bf17da 0x251465780df01e2 0xa1c43784ef10ce 0xe941cf882318de) (w 0xcf419f8341071a 0x1ed41e2887d0ff6 0xcc4621883b10d6 0x25c143469b823a)) (q (w 0x6340ad815d0786 0x1f545f683870312 0x251465780df01e2 0x21f43fd886709ea) (w 0x21ac33a87b5078a 0x13bc4ba886e8fef 0x8bc11888230fee 0xf241e3869b0456))) (q (q (w 0x310c41d886b0662 0x1fda34dc00710ee 0x8bc11888230ce2 0xea419d8c8f0682) (w 0x20ec08e869b110e 0x1c43b83311886 0x21ac1e483c709a2 0x21ba34dc4e7000f)) (q (w 0x219c0038c4d09d2 0x21413040078d36 0x106a3fbc5f90d37 0x3dc4784b458106) (w 0x310e47d832c968f 0x64009801d0ee5 0xe8c4f44c57912a 0x1024050892c98f7)))) (q (q (q (w 0xe3c066896a925b 0x25ae1948bf1065a 0x10ca65cc2c30c85 0x1bc2667c45709f2) (w 0x872668c3990736 0x334e2df85c3056a 0x2aa266ac3451229 0x51c2c44aa98942)) (q (w 0x3ac07f86ce99af 0x277e28e89de99b3 0x4c00c801d0f09 0x35c06c4cdb8f8a) (w 0x127c252801881b3 0x49c47d832a99bb 0x10401a825a99bf 0x2096412831299c3))) (q (q (w 0x255633d838312a9 0x97a671c3810d25 0x339604081f905ea 0x7ca673c5f31231) (w 0x1b2c37f812b162a 0x1a5a58ac71b0e2e 0x122c31f4ce98526 0x33a4188463f859a)) (q (w 0x1542684ce98702 0xfda675c12b065a 0x152c4a74ced88d6 0x7644ad494f872a) (w 0x2b9a0eac7ef03aa 0x8ac19c47ef85da 0x33be09c876895cf 0x24d2678c50d12c1)))))) (q (q (q (q (q (w 0x17643f74cf3827e 0x20243098b1e99eb 0x176467a87eb0bfa 0x2c7e09e833c9013) (w 0xe345e5c1b91795 0x1eac0838cf58f96 0x33d267bc3410676 0x8a467b8769021a)) (q (w 0x1eac1a0833d0676 0x7f401a826099eb 0xd04404833519de 0x32d43e54cef81ae) (w 0xce40318769021a 0x33d408e80d719de 0x33be06f87ab0682 0x19c43ff84af188d))) (q (q (w 0x1f2a623c1db03b2 0x1ffc18e83871492 0x88c3b4867103fa 0xea419c81330272) (w 0x74c623881b122e 0x33bc3d583411022 0x1da40fe825c8fff 0x2a5c19c8137057e)) (q (w 0xd0467988090446 0x1ffc09e88029013 0x2f2c1c387ca988f 0x74c0fe87cb863a) (w 0x202467787ab1022 0xd04623833b071a 0x1f2a5e5c7ff1006 0x3741b2828703ee)))) (q (q (q (w 0xcec1c68bcb0ed2 0x200c6798809188e 0xd0440881d30ffe 0x173a0e9ccef0f56) (w 0x17b43f74365845e 0x74c3f5866b102e 0x1da609e84e283a7 0x248c26747cb8a86)) (q (w 0x1fbe11c834a8fd7 0x1ffe0ec81d712c5 0x2932404c07b1259 0x152c52648118a86) (w 0x75c51949238cf6 0x152c350492d83b2 0x147447f4a338cf6 0x1fcc49687aa9797))) (q (q (w 0x178460247ab83a6 0x19ac40b81db03ae 0x13a426e41db8aea 0x24b627484da902f) (w 0x76c406857507fe 0x2e1a0edc7ab1006 0x1eac401880d8aea 0x47461d838d03b6)) (q (w 0x206c0ec81d7065a 0x74c3f9866b0ffe 0x1adc52d41d383aa 0x75e28e84be83ab) (w 0x164a0ecc0df146d 0x152c4ca41db8ad2 0x1fce27785988f57 0x285a3ffc1c50781))))) (q (q (q (q (w 0x2c5a401c3790a3a 0x1d4240dc1d10956 0xf2c3a547518796 0x1d3e1e5874e8e97) (w 0x18922cec3cb0b39 0x1774552446588ca 0x28de2ee8b748c4b 0x24f2552cc3f0f69)) (q (w 0x4ec404493d89da 0x2dd63028cce9013 0x2b5248dc5f31235 0x176c5864ad58bc6) (w 0x30162ee8b5a961b 0x21b246ec52711b9 0x179c592486d801a 0x2de61458b78964b))) (q (q (w 0x1ed25eac2e717a9 0x3c08d4c3b995e 0x177c56e400f822e 0x46e03f886c822f) (w 0x2e42436c52716a1 0x11345aa4add889a 0x2d562938ba296a3 0x2e462f285eb1169)) (q (w 0x2e8e41a80870f49 0x30fe41a807f1109 0x10ca623c1e91265 0x382657c50f0a36) (w 0x1ab2070c1d301da 0x1c5a076c6390aca 0x333e0e986070c2e 0x3082677c1ef0629)))) (q (q (q (w 0x12ac2cc4c2183a6 0x12dc09084d099eb 0x25e64bc85c099ef 0x53267cc2af055a) (w 0x22e45c24cfb824e 0x53c0668b3c970b 0x133a59ec1d302a2 0x151425a8cfd8242)) (q (w 0xf6439987210d7e 0xfbc4b44cff83a6 0x74c46d84cd0242 0x1c8c3b0855492d3) (w 0x340e44388cb1a03 0x341621985150979 0x341e0e986cf1842 0x342609483030659))) (q (q (w 0x272629389c90979 0x12f4349802f1749 0x18da5d2c1d3097e 0x1b840804d0b856a) (w 0x7d2686c1d30d7e 0x49c6214d0f8516 0x344e31d86b49a23 0x25ce309897314ed)) (q (w 0x295268ac627059d 0x1e2a52ac5d70c1e 0x1e8c00c8013003a 0x4a40958d0c9a2f) (w 0xad432a4d19824e 0x196c6144d1b8556 0x347607b87f89853 0xb9268fc37d0d25))))))))) (q (q (q (q (q (q (q (q (w 0xeac05542e58382 0xca4028812e8157 0x4d426e412f8656 0x295a691c5631a43) (w 0x153c3504d2587fe 0x23d43514d278d02 0x34ae3a383f69a53 0x1bc21eac3d50981)) (q (w 0x34b60e9854f0aa2 0x4a697c2fd11cd 0x161a698c4a90946 0x1b42699c589089a) (w 0x74c5344d358bba 0x20f60e9883c94d3 0x21d2567c1d3159d 0x74c35f487583a6))) (q (q (w 0x2e0e9800a8d7f 0x2b1a361c1d30d85 0x74c3674ac783a6 0x26ee0e989ba8d9f) (w 0x1c6a365c1d30d95 0x74c38e471b83a6 0x1c5e0e987168e3b 0x1c4a364c1d30d91)) (q (w 0x74c139471383a6 0x2d760e98b5c84e7 0x1bc256fc1d315bd 0x74c5d346f183a6) (w 0x2dbe0e98b6e974f 0x2e02082c1d30209 0x74c5694b8183a6 0x2fd60e98bf495a7)))) (q (q (q (w 0x25aa571c1d315c5 0x74c668496b83a6 0x20960e9882499a3 0x2c5266cc1d319b1) (w 0x1c3c10f41d383a6 0x19b444e4b158d96 0x34e62f88b729a6f 0x173a69dc6cb0e35)) (q (w 0x10ca69ec22b0be6 0x1afc3694d3f99b2 0x1c0a6a1c0791a83 0x8726a2c1f30d96) (w 0x161a6a3c7170e16 0x643db4d498a96 0x352e457801d0026 0x2e9a6a6c6cf0865))) (q (q (w 0x353e1dd83c1071e 0x17025e0c1bf1781 0x13726a8c32d0cc2 0x3bc3ec4d53826e) (w 0xa8c0c64d5581ee 0x77c4e542a5854a 0x1c843ae852e9397 0xc4c0168d448ebb)) (q (w 0x8142da4d458622 0x1a842368650840b 0xc3c2d94d578c5e 0x1bae36186ea9ab3) (w 0x494013828b1049 0x356e0a58151062e 0x3432395c2730e55 0x15143a64d5d819a))))) (q (q (q (q (w 0x3f450b4d5f8a92 0xe8435a4d618a56 0x131401a841a9ac7 0xbec6514d6587ca) (w 0x359e11585d69947 0x35a63a6874107ed 0x303a6b5c67b11e5 0x3dc0a64d6d8c52)) (q (w 0x35c619c88609adf 0x113c59ccb390939 0x1954693854b0aa2 0x180c3148a9d0fd6) (w 0x183c63b4d7390fa 0x12f4017897098ef 0x180c25788ff1a4e 0x2eaa6bac62910fa))) (q (q (w 0x16542868d7509d2 0x123c2a1846d0b2e 0x2a7432a86a10c32 0x31dc46686290cf6) (w 0x178c22284410876 0x1bc2220c8951066 0x85468844458c36 0x344610a824498ef)) (q (w 0x309e19c8c270675 0x236c6bac66d1129 0x1d3402a89ba9aef 0x35ee1f685d09af3) (w 0x27ca6bec6cf1a55 0x271a4f9c33f07da 0x21826bfc32d0cc6 0x82c11583ed141e)))) (q (q (q (w 0x2dcc45185cf0b9a 0x4a42674d818c1e 0x9ec2fc82f69b07 0x12ac17c4d858502) (w 0x19c444a4d878842 0x25fa6c5c4af1b13 0x25da6c6c06500c2 0x9ec17b4d8f838a)) (q (w 0x13426c9c2811b23 0x14e42ca4d958dd6 0x36663078a6c9b2f 0x2bfe0938aff138d) (w 0xe546cdc6b51199 0x359a6cec60f071a 0x36043e24d678c1e 0x1bc26c2cd931b0a))) (q (q (w 0x113c14a8bf717e2 0x2e6c32e86590d02 0x18a44798a9d0caa 0xb4443e86030bc2) (w 0x32ec1ca8d851182 0x132c6b94d9f85a2 0x23cc35386590b7e 0x230416885e10c52)) (q (w 0xb446b94da19b0a 0x35ce6c288c10bc2 0x94c18882fb1ae1 0x3dc3e2425383c2) (w 0x19b41e888951292 0xee41c682530b6a 0x94e1bc82d10c1a 0x23326b8c0870845)))))) (q (q (q (q (q (w 0x1f12581c3951606 0x158435a4da3838a 0x2e344304da58c1e 0x22bc6d288cd1976) (w 0xee41e0838d1b46 0x351a6d3c2d106f2 0x2a740928a5d0c2e 0xf040e08d730c52)) (q (w 0xe541cb87c506f2 0x8e416886030722 0x36a66c288c10bba 0x23346d5c5690d69) (w 0x36a6307838d1b52 0x36a46d6c3790771 0x368c1e04da985a2 0x36a445783791b5f))) (q (q (w 0x94c45c8da71146 0x7f4398425385a2 0x15a46d788ae9b4f 0x324430786b505a2) (w 0xd0419c4c9185a2 0x332c65d88611b53 0x212c1688c91119a 0x19bc45c4c9184a6)) (q (w 0x4cc09c87309997 0x36be1a0833d11ae 0x24a455786351a59 0x19ec6d78861072a) (w 0x3614460887d0c06 0x36ce265832e9b63 0x14542aa4db58c4a 0x13445d283ef0a3a)))) (q (q (q (w 0x180c3328303064a 0x230410d821910fa 0xf5c0f843259b0a 0x1a243458d350b5e) (w 0x1c4c37f8761064a 0x180c6da82190e2e 0x361446085dd0b36 0x1f12192c36f06fa)) (q (w 0xc9611c832519be 0x150c2b489fb115d 0xc941c683b10d6a 0x36bc43088cd0c1e) (w 0xdbc43687e51b62 0x362c44a837d06fe 0x23042ee884b0ce2 0x332c64883691b0a))) (q (q (w 0xc96129884b1146 0x2c0e307838d1605 0x324614882950b5d 0x127269ac1b90f89) (w 0x2d443e281c50382 0x324430187130eae 0x194c32b862d0c56 0x166c168836f0c26)) (q (w 0xefc6c288c10bba 0x9826c5c2d11606 0x369e1a08cf31b4e 0xb445818d8b0771) (w 0xcf409b8da69b17 0x332c6c588610682 0x362e19282531096 0x1f1403d81c10f45))))) (q (q (q (q (w 0x1f926d3c1070e62 0xdc18e8da71a6a 0x2c0c1dc83bf06d2 0x95c12a8b1f10c2) (w 0x94c42583251b16 0x2c0c430425385a2 0x95e33688b884ab 0x1bc20d0c1a10311)) (q (w 0x19ac42543258572 0x19a444a851d13a2 0x28be35b8a2e9a6b 0x6226c5c13d066d) (w 0x14343f2818b0076 0x6644e8852b0e62 0x225409981390326 0xce419e838b1096))) (q (q (w 0x9ec1a2866b0cd2 0x264c4254193850a 0x176c6b64da78cd6 0x369c33488949b5f) (w 0x94c464819310c2 0x275445741938f8a 0x8545a4896284a7 0x369e36787469693)) (q (w 0x251407b86411095 0x10ee1e8843b112a 0xdbc320c37d0de1 0xe3408e833e9b63) (w 0x35066a080769b6f 0x29ae1f9812b14d5 0xbda6dcc2910781 0x64e140827b0326)))) (q (q (q (w 0xbda6ddc1c5077d 0x368c1df4dbd8472 0x183c35782d1071a 0x15ec2ff86bc9b7f) (w 0x36fc140827b05ee 0x1bfc38b4dbf8326 0x1a3a6e1c1f11b83 0x2d946e2c67d0a2a)) (q (w 0x1d5c39a872316cb 0xc42258bf7093a 0x180c2d785ad0cae 0x23042cd82d110fa) (w 0x22e439ac6131b0a 0xbdc05685d90bfa 0x64c140827b05f2 0xea452d47579b7e))) (q (q (w 0x8546da8c7697ef 0x64c2ff8d9298ef 0xe546c588609b6b 0x367c4644d8b871a) (w 0x1d5c4668d9f9b6a 0x364c12c8b1e9b7f 0x2c7e6df88610326 0x301a6dfc0eb0dd5)) (q (w 0x9646d08d73071a 0x9ec17c82f7015a 0x36d446481930502 0x2c7c4518757119a) (w 0x64c6cf88608327 0x27aa0c9c757119a 0x8541ca8b491b66 0x164126823484b3))))))) (q (q (q (q (q (q (w 0x19e0338c9a849b 0x13bc31283ed1b0d 0xa04126820b04f6 0x36144608193049e) (w 0x1d5e6c9866d1172 0x212a3bfc71d0efd 0xf041bc8b1f8ce2 0x22bc16887c5038a)) (q (w 0x9242da47578eae 0x93c2104249849e 0x9ec17c82f70956 0x18941f68281049a) (w 0x64c1058d851182 0x9241f3843a9693 0xbdc3ab81930c1a 0x228c3e2828104f6))) (q (q (w 0x2b439a443b89d2 0x10ec45c85dd05f2 0x3614460828104f6 0x2d24457443b915e) (w 0xde44a4443b8876 0x92442583d101ee 0xa0413d82f71996 0x1d5c44a81930c1a)) (q (w 0x10ee21d88b90f8a 0x30842e183f112e1 0x3ac22986590cfa 0x277c3498697005e) (w 0x21f43018379142e 0x361446081930416 0x1d5c44a851d0b3e 0x1cd6337884b0876)))) (q (q (q (w 0x212c1e8837913bd 0x17944198ccb0492 0x64c306859f0e6a 0x1d5c44a8d851182) (w 0xb4432b42498876 0x230412488b90bba 0x1bc2306c48f1b0a 0x21f430187358c5a)) (q (w 0xc2433a86729693 0x10ea603c7570492 0x143c5a44c9b9b46 0xefc2c58c9106a2) (w 0x10742478c9b0782 0x30142d8845307a2 0x2254140824d05a2 0x2974239859b0eae))) (q (q (w 0x10ec2ee862507da 0x361446082491172 0x2d260c9824f0416 0xf442d5860d0839) (w 0x18941f68281049a 0x361446082491172 0x9360c9824f0416 0x2254126851d1595)) (q (w 0x22e421d85dd0eae 0x2d246c288c10492 0x64c1258c071096 0xda464d83c08493) (w 0x9ec17b82d10492 0x19ac46442498502 0x13cc129424d8492 0x9244648669112a))))) (q (q (q (q (w 0x19e43e2824d1096 0x93c12582491192 0x199c464424b8326 0x299c466424f8492) (w 0x22544ea88af0d6e 0x92c12788b90cd2 0x2304126884b0f8a 0x23240c9820b1b0a)) (q (w 0x64e1408d910492 0x9263358c451095 0x22e2125c3451066 0x92e125824d8cce) (w 0x1f12127c67b0d21 0x212c44a837911d2 0x92c430866b0cd2 0x94e69a87c48497))) (q (q (w 0x19e412984f3115d 0xc467f424b8496 0x152c1ca86a685ef 0x18361ca8d6a8877) (w 0x23323abc20b1315 0x212c1bc86b7165a 0x92c12988af0cd6 0xe346b5424b849a)) (q (w 0x94e25784bc849b 0x92412585ff1065 0x92612585fb1172 0x3cc125c0e317e9) (w 0x2d2656987169597 0x1a82603c2fd0621 0x2e0264dc54d0c66 0x13942c84b81805e)))) (q (q (q (w 0x2ec267fc5390ac6 0xb7c1234d358a2a 0x49c6694d7383ca 0x36162cd8a370996) (w 0x212a50dc1331435 0x225439889a115d6 0x1f9458b8cff1956 0x1e8c0da81930372)) (q (w 0x3940a649a18382 0xf5c2d84d878242 0xfcc3124d9183d6 0x3dc4a44d93842e) (w 0x36861c88b9a9b3f 0x368e30a8add0cad 0x133247cc4e911f1 0xce2614c46b1852))) (q (q (w 0x13e446c4db38416 0xec43188b510de2 0x195c6ab868f06de 0x180c3098a770ca6) (w 0x36d633d89a310fa 0x115c21985151ae9 0x18bc38e86930d22 0x236435083970762)) (q (w 0x268c43e860316da 0xbb46da88b90cf6 0x371e12488c90bda 0xdbc6968d391145) (w 0x1864318869f0772 0x180c30786570caa 0x19ec4d182ed10fa 0x372612488c90bda)))))) (q (q (q (q (q (w 0xec46e5c647155d 0x165428689610d1e 0x371c2a18dc9091e 0x36d445c81b50cf6) (w 0x92446485ed05da 0xe346cb84409b8f 0x244c6b58543091e 0x371c4608629149a)) (q (w 0x6d40dc87e51b6a 0x92446485ed0f8a 0x110633d883305da 0x14542cc84ef1129) (w 0x123c5a886f10a1a 0x184c32b8d570d1e 0x20cc2f6887d0c06 0x332c33d82491192))) (q (q (w 0xe5c42587e5039a 0xefc5bd837906fe 0x19ec4d184410782 0x22bc34c82ed0d72) (w 0x2aba220c2491066 0x33126cbc6f106a2 0x1bec017814901ee 0x1bc43648bb109fe)) (q (w 0x95a662c87d0c06 0x1c7456b4db58c26 0x14741c883970b16 0xf041df8af9052a) (w 0x1f1443e8603038a 0x12fc07a89709b8f 0x1a8432d8681097a 0x161424a84910c8e)))) (q (q (q (w 0x191e3e2887d0c06 0x372638b82131375 0x371c16b86491b2d 0x258432385470a9a) (w 0x184c43e86030a3a 0x2252323c6190c36 0x1902323c6471b6a 0x190646c8a2906a2)) (q (w 0x14446ab887d0c06 0x191c34786910a42 0x924464867b0bda 0x36d617686569b2f) (w 0x191c3478d970afa 0x20cc2f684410cf6 0x36aa220c2491192 0x49c43086478752))) (q (q (w 0x212a6cbc60f11b6 0xe341dc83790cde 0x365c6e3c8a31b4a 0xbb43e28441119a) (w 0x346c1974dcd9066 0xea44308127198a 0x186c3098441119a 0x1a3432a84770c32)) (q (w 0x17b41c683b906de 0x92446487c51066 0x183c35a838d077e 0x373e2a18441119a) (w 0xea40a48af110c1 0x1a341b788ff198a 0x1ad41c683bf0772 0x23343078dcf08da))))) (q (q (q (q (w 0x186430d86130882 0x232441985ed0f8a 0x22e46e685430492 0x11044668dc70c26) (w 0x20cc17686131172 0xe343078daa95e3 0x22e45788d74998b 0x33144664af18c26)) (q (w 0x35d64578441198b 0x365c45c89a11145 0x2bc432b848f1b9a 0x20cc12488c90bda) (w 0x225422088cd0f8a 0xee41bc884b0ce2 0xbb44578d75077e 0x13e434749a19066))) (q (q (w 0x2d5444a4d978cfa 0x212c3b086710e46 0x180c1dc83790aaa 0x195c6cb844110fa) (w 0x20cc2f6865308ee 0x268412488c915e2 0x20cc1768d75115e 0x1abe35e86ae9343)) (q (w 0x15ec22088cd0c1e 0x11061c682491342 0x2bc646d814311fd 0x161c2c4851115ad) (w 0x48409286ce9aeb 0x1f142208dba9b57 0xdc434844419342 0x124437849a18cfe)))) (q (q (q (w 0x20cc17684409b8f 0x20ce2d583108883 0x373646085f91b31 0x17642f08d991181) (w 0x366622082491192 0x19640928d470b81 0x37343148a4d0fd6 0x110411c86030722)) (q (w 0x1fae6cc831f0f8a 0x1bc26e6c3410675 0x268c3f54dcf851a 0x28ac33d839710c2) (w 0x191a3f5c8af198a 0x233443086478c1e 0x22bc3f588d919be 0x17e42e847eb8f8a))) (q (q (w 0x11043078a4d1182 0x212a662c65b0416 0x29dc6c583790682 0x23041158d3d1172) (w 0x19ec220860f149a 0x22bc1c68da5119a 0x23326c5c7eb1146 0x22bc46c8dd18c8e)) (q (w 0x2c0c4514d8b9b16 0x362c43087eb1ba7 0x36062fc8d809bab 0x2c7a6ebc4410f8a) (w 0x2a0408e832b05f6 0x3766665884a963f 0x22543e288e914ee 0x1c845fd86be9bb7)))))))) (q (q (q (q (q (q (q (w 0x1a3c0f885150df6 0x184c4368c050b36 0x7f412f85fd1172 0x8dc3988021010a) (w 0x21f430184e9124a 0xa0422082390326 0x232443089a31182 0x1f94575884b0492)) (q (w 0x376c1bc837f1096 0x2c7c44a8dd715ea 0x64e43087c50ac2 0xa061be82e70771) (w 0xc41eb89cd1bb1 0x2fc45fa80f50982 0x180c32e865b0cfe 0x64a398c7c510fa))) (q (q (w 0x230414087310bc2 0x158458f88951bae 0x22bc57a88d9119a 0x21843e287eb1146) (w 0x375412488c91b16 0x17845b988c08fd7 0x924464860f0bb2 0x1954147865096e7)) (q (w 0x351c10e871115ae 0x17042df82b100aa 0x18a432c86810d06 0x180c6eb88c1149a) (w 0xc7c220823910fa 0x362e1e8894497f7 0x16b42df805505ed 0x180c602859b14ba)))) (q (q (q (w 0xbde12488c910fa 0x375603c86d70e2d 0x23325fdcbfb0fd5 0x183c1c68bfb0d5e) (w 0x2fee12487eb0af6 0x376628e8af113f5 0x1af4466860f1331 0x1fac5fd88d90af6)) (q (w 0x71464449998492 0xbda6edc84b17f7 0x22e4309868f0a42 0x23046bb85bd07de) (w 0x196c66288cd14aa 0x134c267820b07da 0x9ec6ec81271886 0x1fac3e28285102a))) (q (q (w 0x95213dc99910c2 0x95613d88a31332 0x27ec44a86711bb5 0x1f143f58255038a) (w 0x9ee09388da84ab 0x19b45b988951146 0x179c6cc88b910c2 0x9543e282491192)) (q (w 0x1d74226865484ab 0x21f430181b90766 0x115c32842858f8a 0xf041738d2d089a) (w 0x1a7c1cb8391050a 0x153c2a8887d0c06 0x13bc2c8428584aa 0x1fae16d86f085ef))))) (q (q (q (q (w 0x49c027804d1afd 0x357c36b8078902b 0xfcc6b388c09333 0x3d451a86cf07da) (w 0x1f1443e814301ca 0x12ac2ca4a558882 0x295447f850d16e7 0x15442a789c90866)) (q (w 0x191c46686b90cf6 0x21f430181c10f46 0x9243e282550a86 0x1e8e0da88a3095e) (w 0x153c4e48d79065d 0x21f4301867b072a 0x9542388127095e 0x29563e280f501ca))) (q (q (w 0x331643e86031a01 0x9546cb86131995 0x1b0c32e8cea9997 0x155466287611392) (w 0x271c238887d14aa 0x3d40728255095e 0x55a52acccb0f8a 0xc0c06ac0d506b2)) (q (w 0x10cc37b86cf15ea 0x33ec29388150052 0x2954527894511fe 0x218409389c708e2) (w 0x95443e86030f46 0x228c66584af115e 0x7c42d941578f8a 0x1a3c21984bb0e0a)))) (q (q (q (w 0x180c33d85511346 0x954220823910fa 0x374430987c501ea 0x19bc45c886d1996) (w 0x2d3c38d48b99096 0x195c33f88f50572 0x18644e485270ca2 0x1b2c4dd874d16aa)) (q (w 0x271c0a78471102a 0x3d445c8861024e 0x95443e860301ca 0x1f144258ccb095e) (w 0x191c2a888cc9173 0x49401489bb0e9a 0x54429388610242 0x251447f88f10296))) (q (q (w 0x180c66581571172 0x228c457825510fa 0x1c220abc84b0f8a 0x150c6ce48b98e26) (w 0x55c6c4884a94ab 0x1a4430c875c82af 0x19ec2a8854f12c2 0x180c3d18647119a)) (q (w 0x228c457825510fa 0x1f140ab83790372 0x218452a8ca28f47 0x1f1445182550f46) (w 0x113432847a382ae 0x258252ac6190d1e 0xe3407b8d9b050a 0xf041dd82db1ab6)))))) (q (q (q (q (q (w 0x21f4301860f06f2 0x1f1445182550a86 0x23020abc7a302ae 0x37344668285849a) (w 0xd0409e8647129a 0x1cc40c947a38882 0x35ac4668b1f112a 0xa0457a8dd71182)) (q (w 0x1f143d188611606 0x55c45782550a86 0x1e8e30986508e63 0x258428684e90b25) (w 0x9542a183790d72 0x1cc44258157115e 0x87a581c2490d32 0x29dc12b48b99172))) (q (q (w 0x22bc0e68b0284af 0x1cc44258a030fca 0x4f454047e58cf6 0x22541bc82569407) (w 0x1cc4425867b0fca 0x50c47a819284af 0xeec323886110e2 0x23346d2838d06f2)) (q (w 0x55c398884b04ae 0x37320abc7c5115e 0xd0409e894d050a 0x152c6e941938882) (w 0x3604460425784aa 0x218412b8d6b050b 0x11042a588a30326 0x64e3e2815704aa)))) (q (q (q (w 0x95e46686bd0d65 0x64c46686bd0d59 0x15ec12a85430c1e 0x1c6a0c9c24902ae) (w 0x2ed4323c3970722 0x19ec34f89a514aa 0x95c12a887d0c06 0x9542a1860f071a)) (q (w 0x212c12481570af6 0x64c4258bfb0326 0xa120abc7c502ae 0x11043e281570bc2) (w 0x23ca0abc2491192 0x28dc51a419394de 0x95625789c88493 0xcba12bc4730865))) (q (q (w 0x19fc53b42858416 0xa2c18844418e2e 0x19642e046039a8a 0x1ace3148a4d0c1f) (w 0x125a398c2151a11 0xe3c38b44978a42 0x1f9610d8a6a8f8b 0x212e15882b90b81)) (q (w 0xee44bd823b0621 0x2c377486185f6 0x71c646412f825e 0x2884331898e90fb) (w 0x228e1bc8312912b 0x3fc4dd48af85f6 0x232623986549183 0x1b0c39f8ced07ee))))) (q (q (q (q (w 0x236c2668121024a 0x79438d48cd895e 0x4940a6498f8e92 0x15412249c980de) (w 0x29be1fb804f14d7 0x1ea439f85170e45 0x12bc26688cd14de 0x29bc2684b0395ca)) (q (w 0x1c8c219873f1b56 0x2d3e23588c8963f 0x2c0e25784cd1606 0x323623b846d0ca9) (w 0x2c0c662c4ff163e 0x11441e282ed15ca 0x2c0e25784bf0982 0x332e46688d90f91))) (q (q (w 0x2abc1b786311a59 0x13fc6468b1f0f92 0x130422883c51996 0xee457284af097e) (w 0x70443f4ccb85da 0x13341e388cc9ab7 0x1d1c5374d67895e 0x1bc0a286cf09a2)) (q (w 0x13441f685d69aef 0xcfc1c683bf0286 0x35da6bcc2450416 0x359c6468d79154a) (w 0x16dc2578b8901ca 0x14c6ae4aa585da 0x12bc46d84cd1aff 0x185c6964d818f6a)))) (q (q (q (w 0x1a7c32a865315ba 0x36265728391072e 0x40453780cd1469 0x10cc3a686e90e82) (w 0x7ac1234d998f6a 0x184c6cb4d9b804a 0x36766c08c8d1b32 0x2b945528da31b36)) (q (w 0x36962db830905da 0x2c5c6e8ca190edd 0x1b3c3c680490956 0x36242198d5b039a) (w 0x20c441188370a9e 0x374e6b38c8d1b46 0x1a643098d971a01 0x368c6b38c8d1ba6))) (q (q (w 0x374e41588311046 0xa1c0ad839f06cd 0x284051876f070e 0x31c04981570fda) (w 0x12ac0e880c9162e 0x37661788dd78f1a 0x20ac07a80e51ba6 0x5a42db8da50f5e)) (q (w 0x359c6468d769bb7 0xbb407a80e51af2 0x376c439882d0f7e 0x359a6bcc5b7095e) (w 0x130422883c5198a 0x331657284af097e 0x349c332863115f5 0x1c8c38880d10d02))))))) (q (q (q (q (q (q (w 0x29bc39f87470d86 0x232257dc053078a 0x13345728afb1852 0x1cfc28a872295f7) (w 0xf142668b4f14de 0x130457284bf08a2 0xa046654b4f895e 0xf5c66287c91b12)) (q (w 0x12bc26083c505da 0x30a434c85549853 0x13fc64687250eca 0xf141768ae5169e) (w 0x12bc26084bf08a2 0x30a66b484d0969f 0x1409084ff191a 0x11441e28dd31ace))) (q (q (w 0x12bc26083d7097e 0x1ebc4158dd91062 0xc41234ccb969e 0xbb466280731bb3) (w 0x1304665882d0f7e 0x332e2db84af1af2 0x1d1c5378ced1191 0x236c26680530d9e)) (q (w 0x5b41dc48c9895e 0xdfc4c3416d877e 0x362435a87c8930f 0x23242a1816d071a) (w 0x2a946cd80e90f6a 0x2d3c17685b71b4a 0x32346b34aa58b6e 0x10cc36a807905e2)))) (q (q (q (w 0x145c29486cf0d86 0x130409081250052 0x3c40a58151097e 0x20c43d787cf0372) (w 0x2c0a294c4af1046 0x1f7c0dc80f116b2 0x332c2948aa50f7e 0x11c42684aa58b6e)) (q (w 0x2a92665c8db1607 0xc6e33a834b0636 0xa45a78cc50f7d 0x12bc26082ed048a) (w 0x35e461285289af3 0x16dc19e820b0462 0x2e246624c2581be 0x20843d9885b05da))) (q (q (w 0x30962db80df184a 0x13e45d885ab1b2d 0x3946bb8b1f048e 0x359c6d18cc5191a) (w 0x1ecc42d82ed1712 0x2a94198885f1042 0xc6c2db84af184a 0x1546d38cec8637)) (q (w 0x50c1228c7109a2 0x12bc0a480f501ca 0x2a9617683bf1286 0x194c552868d097d) (w 0x12bc17683b90caa 0x356c6eb4aa58b6e 0x2a943d7882b0a52 0x189c2db833f071a))))) (q (q (q (q (w 0xbb44cb8652954b 0x171c3138aa51042 0x1b0a552c5f10636 0x35dc39f82450426) (w 0x39446d847114de 0x12bc09389c701ea 0x16dc6ce4b1f987a 0x30966d18d9b15ca)) (q (w 0xe5446489e10f91 0x30940b680e9071a 0xbb458f87bf1b36 0x309661e85b70612) (w 0xc726b3c5b71ba5 0x31c10380a3070e 0xbc43c684ab0192 0x3940e68d67040f))) (q (q (w 0x20ac416852901ea 0x37c61287ed0f5e 0x19d418f834b0b6e 0xa46624c2582ae) (w 0x359e25784c119f6 0x30f446d81291191 0x4a409586ce9193 0x1d343a08a6f146a)) (q (w 0x232427f8c8d0866 0x2b946b387bf07ae 0x13042288c3d05da 0x10ca464c4af097e) (w 0x205403c84ff0db6 0xf5c46d84710382 0x49c4e388f119f6 0x232441887af105a)))) (q (q (q (w 0x12bc25f84c108a2 0x250c32948c9987a 0x303a58fc2ed163e 0x14a40e682070c4e) (w 0x2c7c3f6882b105a 0x232406f8c250c4e 0xc7c1a585f10b6e 0x81e0ab8675154a)) (q (w 0xac41a882910e35 0xf0412282470d96 0x50c0a28125077e 0x5246dc81f49193) (w 0x12f2552c2450482 0x194c2278b751842 0x1c0c55285bd1226 0x32341f986cb0d9e))) (q (q (w 0x12bc46488db09a2 0xbb457280e501ea 0x2c7e1f984d09227 0x195a612cdab0d9e) (w 0x2ec26b3cb550c32 0x1cec21983db09f2 0x9140258a349aef 0x8d210bc21707e6)) (q (w 0xea40d9805f058e 0xee26bcc1cd191e 0x362638f835706a6 0xf4c25e8b750b59) (w 0x134423885010e9a 0x3d425788c911b6 0x3624332860b01ca 0x12bc61286cb1376)))))) (q (q (q (q (q (w 0x166c10b80e501ea 0x50c34683c09b37 0x366c5998c7118be 0x19943448c0498bf) (w 0x32443818d8903e2 0x50c51b83c10d96 0xd742814d9b8b36 0xf4c5b884bc86bb)) (q (w 0x1f4c64787e896e3 0x9c438c86649b3b 0x11dc52e4da38c16 0x16c43a689690476) (w 0x1c6c56684bb0a2a 0x166c16982df095e 0x39407a89bb0d96 0x3d4257800b1b46))) (q (q (w 0x332a11dc59b01ca 0xd5c3a683bb0286 0x2b341b786650a2a 0x1b2c4dd871b0cfe) (w 0x332e07280f5095e 0x341639d83db1a09 0x29726d2c4fd0cc9 0x369e3038b43047a)) (q (w 0x2d7e4b483ef16bd 0x3624332860b0866 0x36e62578c250d96 0x8f4378861f1809) (w 0x7945344dd38422 0x374a6ebca5d0482 0xc146eb823d1686 0x374e2cd867b0cca)))) (q (q (q (w 0x15543b08da70e45 0x236c26884711ba6 0x14546dc81211b0e 0x369e6c9859b095e) (w 0x12fc22883c50612 0x36e625784c107ae 0x2f926e9c5691af1 0x15442668dd788e6)) (q (w 0x9261f982489bb7 0x1d326eec1c100f1 0x2c4dd8da316be 0x36e46624b5f895e) (w 0x36e625784c107ae 0x31c24380a10815 0xbb46dc4ddf883a 0x378615882409b73))) (q (q (w 0xb342e58c8f1205 0x81c18d841d018e 0x162467684cc840f 0x33144688cae859b) (w 0x52c6d582ed15ca 0xf5c1e284bf038a 0x331218dc4af0982 0x12fc22883c51b4e)) (q (w 0xc6c25784c107ae 0xc6c6dc4cc585da 0x4840928b5e9b4f 0xf140dc85170296) (w 0x12bc25f84c108a2 0x10cc36d80788a2f 0x1ac60f86569b73 0x13440a6861307da))))) (q (q (q (q (w 0x20dc2b48d79023a 0x145c3e786011ada 0xc2433a85b70b36 0x13041eb83d10b3e) (w 0x369c4158821095e 0x53402783f6983f 0x1d346d5874109a2 0x233427f8c8d0866)) (q (w 0x12fc22883c5183e 0x20c425784c107ae 0x307441b48cd9b4e 0x4741d984f91ba6) (w 0x361c0a6815116be 0x145c6ef87cf00d6 0x16dc2cd82490c02 0xf442cf84c70cea))) (q (q (w 0xf5c25f8451078a 0x130425582d11042 0xbc43c681cf095e 0xed44dd84408493) (w 0x361c0a68151024a 0x2c5c611820700d6 0x73c124882f0a52 0xb9c16d878d0956)) (q (w 0x20ac46682d105e2 0xf141e8859f0612 0x12bc260883107ae 0xb32103cda71042) (w 0x1d1c2198d5f11a2 0x4840928dab1376 0x81c0e2850f0296 0x11441eb8da71062)))) (q (q (q (w 0x12bc25f84c1078a 0xc241768c5e840f 0x1bc5354249840e 0xb366d586cf09a2) (w 0x236c268847114dd 0x9bc4644441895e 0x91436187090442 0x1d1c2208145024a)) (q (w 0x39407a84af059a 0x145e3048da28883 0x19642d2836f0d21 0x88466587170486) (w 0x1b0c00587090a2e 0x12bc0a281251376 0xb4c16f80e501ea 0x1c5c28a8acc8a53))) (q (q (w 0x19f434945a58e9a 0xbb446448cd8a2a 0x924176844091a3 0x145c4644249840e) (w 0x12bc09285290016 0x110643680e501ea 0x1d32124cc690491 0x34cc2c3846b0a1e)) (q (w 0x14a62578589099a 0x32bc535cadd0b15 0x145c29485491abe 0x4946d589bb0016) (w 0x199260fc1c5095e 0x20dc5b686810e3e 0x2d7c3848dd31b0a 0x47409286c30d96)))))))))) (w 0x2dc42db88211046 0x5afc4af0b36 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14563614787),(5,1805979735667294212),(7,116560313417877),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,7674638256168252850309),(27,846777897163235461),(51,118761685573767),(78,66800826099900788803485832),(79,5476443726140886613743508215889926),(85,9408839390520346411162),(90,8412530502476195242009),(97,7674638251220450508936),(105,414377896640176147),(106,5719862362222146245051168197869587),(108,999887088206897294),(112,14942159953224739758086),(118,1153061707843379407),(130,207993875794555023565875363844),(139,495452590638030889),(141,8523422683936004055175),(151,1744450652739608897723787269685252),(171,235),(176,999920078253432979),(182,34088081924117),(200,8560329700476840444040),(201,4685968447862754295870),(202,8228238735114278961292),(208,67405731871198902352060564),(233,1182075622925584638699248678375628351238979588),(234,140204444491966),(235,53332018872340),(236,990910679572062229),(237,9445881507354093748384),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(258,8707908163811694452869),(259,30077191149060060410086027550968193044),(260,1026919682631049348),(267,31435871731119442756968455),(270,10846928735012546469894),(271,10847144907794660253702),(272,10847144912193109417990),(281,8560329690579020873862),(282,1035923583082487942),(283,1035927981531652230),(285,77831448727692301190119783195442555906953018823843846),(292,30077191149060060410086027550968324121),(293,1182079702824601934320332160512943456423944196),(294,12818833511),(295,8523710524),(297,50583374045252),(298,67076048461901),(299,123314529255307582965866562),(300,4685941425714160394281),(313,1806001728584532012),(317,423386199433338905),(320,507949),(322,91813382119446),(335,6383316631413488566420),(336,139654017630414),(338,8744747577974843482260),(345,30239925592079),(352,515036557509085332374604054664),(358,67958890870528956026075907254936289284),(370,32988368936977),(375,79168125870104),(379,8302034753247149424800),(387,15089697890763104739346),(397,257522057127364576764909264916),(402,2251609936497372893390938420232236),(408,1491011),(430,36875705900513246224801843),(433,103915929829531),(434,1071984270166646959),(451,8633927506343123763357),(464,9408893424920318804130),(481,80273342496835),(486,887298196832829572),(487,896305396087570564),(490,382851053470777349),(492,1459212463857246212),(493,1459221259950268420),(501,1026937276964839556),(506,1468220762757849094),(507,1468229558850871302),(517,1035945575865442438),(537,15053020595190753755202),(539,923326993851793540),(541,572017632325853239),(542,932334193106534532),(544,1159777602312564373142786944775852303797379093),(545,986377388634980484),(546,269902968419197943425664499758),(547,119860593524899),(562,1941645),(577,1035950524204638342),(587,53331481591825),(618,391859901523484697),(624,122060287959175),(639,52232909922324),(643,995397782700515474),(644,9371954918370892693659),(651,14757877189211370979346),(660,980480551227332701892322541600),(683,311992929939422362203222278210),(700,628941247698974383220416757902),(718,213861857525859),(722,980480550784538780480666189868),(740,70730462401132714161053846),(746,8781695141206178586793),(769,2028404386586195586889184733970438),(774,8523669559),(775,554003234286264358),(785,15906668716),(786,544992186539229222),(795,13503584176538181550126),(799,16040902799),(800,2576168109073350389668759342694461),(801,139654017433774),(803,1819524075560099884),(805,499952891260706848),(845,8560118005452542083205),(855,1148554260395065534),(857,572014334193680422),(863,1751936540138848260),(864,8191210140627708854419),(865,1769950938648330244),(866,876636),(867,1121500773102297238),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,3984965149814021595204),(875,3252489),(876,3318025),(877,3350793),(879,3318031),(881,3252501),(883,3318037),(884,3350805),(885,19949268380100378662846468),(886,3252503),(888,262470492037476332793191841836),(891,3350811),(894,3219749),(895,3252517),(896,3285285),(898,3350821),(899,3186983),(901,3252519),(902,3285287),(904,3350823),(905,1769972931565568044),(906,14646976032994075500562),(907,1783483730447679532),(908,14757656497436332810258),(909,1819512527466643500),(910,1842030525603495980),(911,14905230450026009223186),(912,14352044320389790793794),(913,14499618272979467206722),(914,14794766178158820032578),(915,3187007),(917,38085074311363111413989420),(919,3350847),(920,463918594066292755),(922,2251609940426824538008949281472556),(923,3252549),(924,3318085),(926,3187015),(928,3252551),(929,3285319),(930,3318087),(932,14942340130748496445506),(933,218259904036963),(934,14610298737421724516418),(935,224307217989731),(936,222108194734179),(937,3252585),(939,91817744195637),(942,2150173130585465956269840052797468),(943,3318109),(947,3318111),(948,122060220711095),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(955,1143994578694602878),(956,74961075454361527884324984),(957,963850593599782998),(959,1652879341253935148),(960,819735405523927094),(961,1035908187637710950),(962,80273342496792),(965,657604719426961424),(970,490941842641690628),(977,60480119677008),(981,572010485164728345),(987,1008886589873487968),(994,14610298722576773791788),(997,118210789040223),(1003,810728206269186100),(1010,468430991934283783),(1013,262470492037476332793191866412),(1015,136351858475049),(1017,9445746396616023736480),(1019,8523224517305122979973),(1020,3984965149811403989012),(1022,3837377668281373466665),(1023,53330340872217),(1025,53332018634772),(1028,1040449722765156487),(1030,1148554259455467710),(1032,122604070322279),(1034,391843405828792327),(1035,123709958054038),(1037,1013406683718885509),(1042,2150098844208105591415719610859524),(1049,4021845109568224796722),(1054,2150098844208105591415721020260358),(1061,468430992672546863),(1064,60480119504937),(1065,1117012568181407864),(1072,279256165937225769),(1076,29140279623709),(1078,57181383336013),(1080,32989040254996),(1082,17282012711237326575327518455906025508),(1084,1035926878865449012),(1086,53330475032593),(1087,4161011729),(1088,1026919679208005684),(1090,1116972980930379896),(1092,1144039658134380649),(1098,53332018634781),(1105,3557179412),(1111,3691421716),(1116,262474118076930293647676858374),(1120,119989023840511190087385094),(1124,144297005303156170526322161114781669539844),(1126,6107603004),(1128,17614380530170430714124959957339226116),(1129,1035927977974374454),(1130,828761848849604741),(1131,6936804533563372576901),(1132,8523595838),(1133,51682885672982),(1134,6778691661),(1135,69825297276990),(1136,4564057206446336809721012212007047),(1137,8523332619641111781512),(1138,123709488226454),(1139,382838957232504857),(1140,382838957366747161),(1141,140202229817551),(1142,382835107532316694),(1143,69825297104947),(1144,391843406298685460),(1145,69827176489022),(1146,67624126308374),(1147,69825297047574),(1148,1013430876867526816),(1149,51682885394454),(1150,34088551882774),(1151,50583374045204),(1152,6936791011218812985484),(1153,139654017376430),(1154,29140413816857),(1155,495453140528439366),(1156,977380083239649332),(1157,119305065463832),(1158,12950091770787864870978),(1159,9445881507353825247377),(1160,7969804170247281492020),(1161,164713947643015223703873009587186800205845),(1162,1153058408301527209),(1163,140200082071702),(1164,1044962120432017577),(1165,1040457422433869993),(1166,127558852731046),(1167,127008090284182),(1168,123709555400854),(1169,69825901371479),(1170,140202229817479),(1171,6863004042621361627236),(1172,69827176415287),(1173,1148541614467235975),(1174,1013431976379072662),(1175,8412724170455587283040),(1176,990910679573176468),(1177,30240126828564),(1178,828762948092739719),(1179,968383332164452484),(1180,6936804533563641110676),(1181,1026920778719633462),(1182,1121523315238346888),(1183,118761685434503),(1184,125352446599192),(1185,15301713944),(1186,47834460618772),(1187,69825498669118),(1188,382843355748802580),(1189,1026937271394050132),(1190,1040432681274646678),(1191,572010484828921878),(1192,101166009729078),(1193,6778748981),(1194,69825498357789),(1195,972894631258988692),(1196,4026867744),(1197,3557179428),(1198,3691421732),(1199,55529028624425),(1200,8523579452),(1201,69822679760934),(1202,454896551270432809),(1203,45633759518740),(1204,1182079707477549035912689670677829907248103428),(1205,17614360195764021198591594200123359236),(1206,3837233538248413872133),(1207,32989040255012),(1208,262473514794756239832709087236),(1209,57181383131172),(1210,572010484829143110),(1211,69822679744544),(1212,4058752127206357917734),(1213,34088551882790),(1214,62871706505693199774892168),(1215,76774980719648480066453646),(1216,55531847458869),(1217,1121527164670107745),(1218,3837377660034230853670),(1219,8187977757),(1220,8523710556),(1221,69822679785510),(1222,54431530385428),(1223,17614319690372888063741565640026431525),(1224,140754603065559),(1225,46732935602201),(1226,53332622934041),(1227,125356540272694),(1228,144295842390971137499199861702962712723460),(1229,136903559659604),(1230,3557163040),(1231,57177356419080),(1232,7248240693),(1233,999469),(1234,8187715629),(1235,572024227046588465),(1236,120411020517526),(1237,53329871052825),(1238,53332622442513),(1239,8188108892),(1240,69825767153749),(1241,810733700538114069),(1242,136901278072884),(1243,8188035125),(1244,8523579445),(1245,1787965337157812228),(1246,139654687866980),(1247,53327991832584),(1248,8191210155471317213334),(1249,572010484829167686),(1250,67623656407062),(1251,391858252256043033),(1252,391835709247488007),(1253,8634116660276118233255),(1254,382836208453320729),(1255,67623992074260),(1256,50583239565337),(1257,6641584521856076283929),(1258,53332018634777),(1259,59379802611732),(1260,7248511027),(1261,486445941139210300),(1262,6174695484),(1263,53332018757692),(1264,140203706007647),(1265,122060556427421),(1266,140202498285725),(1267,382835108740366361),(1268,104466222637213),(1269,572008833883758630),(1270,436895898602676292),(1271,53327991848968),(1272,572010484829167645),(1273,7342659925882056720471),(1274,140203706269879),(1275,8117414157133615890579),(1276,122602056810528),(1277,53332622876704),(1278,140203706245310),(1279,136903559774294),(1280,247720521641435143),(1281,1013431976379195575),(1282,30240126844950),(1283,6174507059),(1284,391851654179504150),(1285,47833453846550),(1286,136903425556564),(1287,391851654179504153),(1288,8188166197),(1289,1157562006184059030),(1290,238708374114467845),(1291,50581561843732),(1292,86321730322579),(1293,117110270566547),(1294,8117553784115428565140),(1295,436896998315434013),(1296,46732801359901),(1297,67626274054214),(1298,4026794001),(1299,53332488224785),(1300,69827176415279),(1301,8523595831),(1302,69825498636343),(1303,140204444598497),(1304,139654687866964),(1305,69826371133527),(1306,47834460635158),(1307,544992186538844167),(1308,3221463065),(1309,1008859098793828405),(1310,486445941139071012),(1311,12080873533),(1312,495453140528291910),(1313,4058752127208035762198),(1314,6715317451105014849557),(1315,47834460299284),(1316,47834460299289),(1317,7674638264415596716168),(1318,69827176489054),(1319,46734747344916),(1320,66497856833787026402869393),(1321,9187334333802767368244),(1322,67077592121421),(1323,1013430327178879174),(1324,972895730301067411),(1325,140754602959038),(1326,495453140528439334),(1327,69824693108765),(1328,109413756493959),(1329,828761847171096613),(1330,5192853998655932791576339200704668),(1331,69825901404198),(1332,314470321470415540720478142508),(1333,31435797989182994966487072),(1334,1071984270166646953),(1335,98531291680769657035685929),(1336,9445746396616225038496),(1337,9445746394417134698656),(1338,77379554476576516559077533),(1339,8188108860),(1340,7248511029),(1341,8781474434586324025489),(1342,127558852329543),(1343,127005942538415),(1344,1013431976379195542),(1345,1035944471051493460),(1346,127558852092039),(1347,9408852906269715513494),(1348,828762946817564807),(1349,1040432681274491015),(1350,8301827554674377605256),(1351,8191210148874247389329),(1352,936845490254913671),(1353,59379332644893),(1354,131403989049519),(1355,101167352111254),(1356,8560329700476370092167),(1357,1148541614534877334),(1358,572016533284118576),(1359,140202632265839),(1360,8191183131675536392342),(1361,77077654905422054251839638),(1362,48518931464351934798516192926700314628),(1363,6493974569610130817159),(1364,1071978770998018193),(1365,14497276039),(1366,46734747541533),(1367,8523726910),(1368,100066027610166),(1369,140754602934335),(1370,9445881505698315427862),(1371,60480052568102),(1372,77380661348778229326250146),(1373,55529364168745),(1374,69825297080375),(1375,1747442840008957956),(1376,549493036112371767),(1377,4624934140076169162931527503552660),(1378,486445941139406884),(1379,262468981064678267941168398340),(1380,53332488593440),(1381,144296838723706290810587421937615168020501),(1382,753723),(1383,2150190453584585897409895756611588),(1384,752158315597078564),(1385,14647012062339038109700),(1386,572013784303329321),(1387,15053020599039849799746),(1388,64079746868077093224218708),(1389,495453140394049613),(1390,468429892288651341),(1391,25994340335139282386731012),(1392,69825968529475),(1393,17614360195766137003243353391516139524),(1394,7181500464),(1395,1040435979876753577),(1396,118207835963539),(1397,118209647976595),(1398,69825297096763),(1399,6174498845),(1400,3468402264857574121497),(1401,34088551628819),(1402,34088551653395),(1403,136354743525417),(1404,572010485097603104),(1405,95042183363922777043736289024934859371766342157000708),(1406,4501460462632102674469),(1407,391851654649405465),(1408,4501496501875354673202),(1409,427889798859579414),(1410,53332018831392),(1411,468430992672219143),(1412,1117010915222388856),(1413,140202229817542),(1414,69825901404230),(1415,53332488609824),(1416,62870636594536924620849285),(1417,69822679752751),(1418,252559716987521837668862312452),(1419,7674638256169058181253),(1420,53199119357155448965890183),(1421,59380809400400),(1422,7181500496),(1423,463918595878076423),(1424,486445940736655439),(1425,76774722469722402436710526),(1426,66527232278596),(1427,15301673027),(1428,53332018855968),(1429,876604),(1430,8523653180),(1431,69827176046639),(1432,468429893093990436),(1433,6174711875),(1434,8523702334),(1435,3984965149810598518789),(1436,262472305868950137102397882384),(1437,127008492945623),(1438,25390246427772384673071110),(1439,122060220833942),(1440,140754602934455),(1441,58830852235300),(1442,7969930297429825036421),(1443,3210116305033915269145),(1444,2150098843603716468584700197396484),(1445,30239858483222),(1446,549495786166698034),(1447,257522359506433966510990237716),(1448,57181383303245),(1449,486445941139406916),(1450,5704917069),(1451,468430992873758767),(1452,382828510462550021),(1453,486445941273698340),(1454,262473817100029646078455365636),(1455,11299813078191888633335816343212018409382689709493855780487172),(1456,3837386691975785865248),(1457,1837514832556367876),(1458,11953976598556760907780),(1459,486445941273698372),(1460,468429892825489444),(1461,8523702366),(1462,8523595835),(1463,3431436709216217350150),(1464,3837377684775725842509),(1465,9445746397716004733073),(1466,15053034108739421585474),(1467,572024229395554336),(1468,57181383041069),(1469,8523309088),(1470,4021845122763840700453),(1471,1004420926618452022),(1472,207994783005536658841307095046),(1473,3837107435808439205893),(1474,1026940575633997924),(1475,1148554259455525054),(1476,3837377657284981891077),(1477,127008023158934),(1478,118210252169382),(1479,972895727079120967),(1480,1035953266741813289),(1481,972895723387936791),(1482,454914144530300965),(1483,572024229395554366),(1484,58830852235332),(1485,69826370846779),(1486,8412683654554367066212),(1487,104465886789671),(1488,70730204196258027511496836),(1489,1116968032187777040),(1490,20272877098944614066588075082010214406),(1491,1819512527466668073),(1492,69822209974304),(1493,981902380337037398),(1494,118761685704839),(1495,302085782737004513073710735381),(1496,50583642480708),(1497,127008492937429),(1498,122408425186410819356295234),(1499,119688342092277903713206338),(1500,1004420928631717972),(1501,131400163115070),(1502,140202162454711),(1503,57181383295024),(1504,6510329885),(1505,122060219670551),(1506,55617265892057517652615236),(1507,468429893093990468),(1508,959366236432547868),(1509,53332153114644),(1510,3984965149814424215629),(1511,8560262142083711697029),(1512,1044953874564259973),(1513,7248511067),(1514,368672),(1515,14497276111),(1516,70126110225840184721735812),(1517,120411020517574),(1518,1044953874766020741),(1519,70126110225840185393381574),(1520,1153061707776245966),(1521,999917878961954951),(1522,8523726942),(1523,46734747344921),(1524,114905475416096),(1525,3837386693622704234528),(1526,123709890469955),(1527,1468220762757849127),(1528,56628540227631),(1529,463901001544548359),(1530,144296838723706290810476723457673614475268),(1531,140754602959031),(1532,855785096552505513),(1533,53330475130905),(1534,1148538315999994054),(1535,8412683654553561759844),(1536,10773389459995748507652),(1537,454914145603756037),(1538,544994935452770340),(1539,32989308690468),(1540,9445746397715736682656),(1541,1153045214162182304),(1542,8523669598),(1543,60480119676976),(1544,6198813159129051332648),(1545,57181383196732),(1546,1044961020786016365),(1547,57181383196725),(1548,1026913082138239016),(1549,486445940870610961),(1550,69825901346878),(1551,1159776240518482691496475154825510250357080068),(1552,30225949706249592599789572),(1553,824251100920053800),(1554,1012666085185398941849200246788),(1555,8486358059002946240680),(1556,17614339972785212019921104479910543366),(1557,9187523510828929777860),(1558,77380661348778229930229922),(1559,743153319124181084),(1560,1035925232349929606),(1561,101167352037511),(1562,59380540940324),(1563,53332421566496),(1564,6174384160),(1565,1013398432549199913),(1566,5839020087),(1567,9150242661430939549736),(1568,15301812291),(1569,423386197419933718),(1570,6778429481),(1571,454893802491289620),(1572,1062977070777794597),(1573,8523522077),(1574,6510256195),(1575,238708374383042582),(1576,53327991848980),(1577,1121523315238158504),(1578,53332018872388),(1579,981901280825409620),(1580,549493036112338997),(1581,67074706038837),(1582,572004985123282969),(1584,990910679572783237),(1585,66527702065219),(1586,8302034753247350751377),(1587,8302034753247350358161),(1589,140203303690447),(1590,544991084745760809),(1591,69825498636355),(1592,5839020054),(1593,100616455241791),(1594,14295007299),(1595,299612623073551253372299190297),(1596,6510067729),(1597,140200350539933),(1598,70126220762173494038659208),(1599,140202833797270),(1600,1062977070777933988),(1601,4161241129),(1602,4538367472025710657597),(1603,1076417492459208774),(1604,4161183776),(1605,53332488618009),(1606,57180980633648),(1607,140200014823574),(1608,468429893160902701),(1609,53330340872209),(1610,8188108853),(1611,69827176546359),(1612,122060220711047),(1613,572024229798355023),(1614,9445746397716005191837),(1615,69822679760918),(1616,69822679785494),(1617,391847256133115929),(1618,3221487645),(1619,53332622385169),(1620,34088887230489),(1621,15101255815),(1622,8302034753247350726816),(1623,123314344747336099095494722),(1624,1031445275444158612),(1625,32988570296337),(1626,15944596504596),(1627,8302025743848535875744),(1628,139654017433777),(1629,69823015346224),(1630,5704802357),(1631,140202632208495),(1632,140200082071718),(1633,8523653173),(1634,20106683056935817559807321515602681876),(1635,8302034753247350751389),(1636,8302034751047790600349),(1637,144296008382206382024313496803159641858054),(1638,14647174191377277050886),(1639,14610321265866765189166),(1640,2576128490155799620174094440783916),(1641,727940178971584252433408524294),(1642,1153058408301519017),(1643,3579091732646768861193),(1644,15089819494550180372486),(1645,119860593524760),(1646,1053966022494265479),(1647,423386197889835033),(1648,6789194545579406041221),(1649,67076383744045),(1650,8560068465856640852101),(1651,1040457421293019305),(1652,50581092057133),(1653,391858251249369095),(1654,1468229559052197894),(1655,454892702778163205),(1656,14832099388),(1657,968375087236718727),(1658,9445746396616224669841),(1659,47833453633555),(1660,3837386668333064380454),(1661,391843405828882440),(1662,423386199231766547),(1663,8302003224201131196573),(1664,311992929976338370547801489474),(1665,76771438557433324471173196),(1666,8275485591804491839785072629137412),(1667,17614299395585093018868970260237697028),(1668,47832447107091),(1669,13503584176538181550119),(1670,163423802254450952530827460612),(1671,10773348927599706152964),(1672,3837386668332997222408),(1673,1148544913472209071),(1674,7010555477762455486575),(1675,981897982155816976),(1676,215421516141055859897210675204),(1677,57179973738535),(1678,32644834507272614469509145),(1679,8188035117),(1680,122060287959187),(1681,123709555400851),(1682,1040455223679320279),(1683,69826371084375),(1684,572017629976780822),(1685,1837524728295251974),(1686,2576128491667288936085707345477676),(1687,382838957635182617),(1688,8634089656273022886021),(1689,53332622811168),(1690,6107603012),(1691,117662039179350),(1692,130857387729111),(1693,262463237744553761983627837444),(1694,1071983720276615337),(1695,2150158272886700134584118252052486),(1696,19948161548430509430849540),(1697,19948751844240868136501252),(1698,2028404386586195586886435954900998),(1699,262460819745340580137078677510),(1700,572010485164728352),(1701,1008926177124515936),(1702,262470492037476332790507159556),(1703,14905446626106859135008),(1704,4058752127205888016406),(1705,999917878961954963),(1706,954848886466486293),(1707,572024230133956687),(1708,32644834507263269157642261),(1709,4160954385),(1710,163423802254450953630540414980),(1711,119687567288493311217205314),(1712,46733271146525),(1713,77077802704576066511798434),(1714,8117540287063663362181),(1715,57180309528624),(1716,262474119257666047147430658054),(1717,8523669566),(1719,382835107062530056),(1720,8560262142083107987601),(1721,468429889603969032),(1722,15053020599040118112288),(1723,8275485591804860788177345702281220),(1725,1071984270166507591),(1726,30830486412040401280090116),(1727,175807434773135138068101242884),(1728,232759024658408804971605827588),(1729,423386199232012307),(1732,14905212434527920979986),(1733,108307734503444),(1734,76774980796214072717869191),(1735,572010482681380889),(1736,3837377684775725506565),(1737,4464575992130506661895),(1738,1764772678842775185929809761976324),(1739,7248535643),(1740,649855940684398061813355949069495191393513743652202127364),(1741,741805673227817892937825379767511227693438647215732178948),(1742,6125021676485269176348),(1743,382843355748802585),(1744,8523726907),(1745,120896530006092538398015506),(1746,441403896880578610),(1748,855784546662424742),(1749,15089828501747556081668),(1750,4161183792),(1751,69825901404208),(1752,32039854985043497655443502),(1753,104465954168871),(1754,59380607877161),(1755,100616454529047),(1756,17614096554156082120555970151365787652),(1757,53330475089945),(1758,97318457409577),(1759,1724168240718031684000146964660228),(1760,1319612968828518444),(1761,262460819671553603842240454660),(1762,7248502869),(1763,2150175605558518084890695901233196),(1764,17613609726801645310645872814238875652),(1765,69826303893566),(1766,855784546662424726),(1767,2150158270771006118243477641109550),(1768,50780677377074887096565800),(1769,77077507516117049029140630),(1770,2150079032935904588249800676261892),(1771,69825297244231),(1772,3837233542096905895941),(1773,69824827506767),(1774,79790579982723954497339396),(1776,3837206520499544596516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7c134826d0b49 0x26ec36585010cca 0x13441f783f30866 0x30945b88b5f11b6) (w 0x20c441184af0b36 0x4c29d818c84db 0x56c0af876f011a 0x1e340d981af014a)) (q (w 0xadc41b80b10ad2 0x1c6c04586470462 0xda41a8837d067e 0x20c41df83c1071a) (w 0x2c60ab87cf039a 0x8c42558b171821 0xade1d48c8f035e 0x2cc41b878d0ad2))) (q (q (w 0x11ac239847517ca 0x20bc25784cd1a56 0xb6c2d24475839a 0x1e322d2c8311046) (w 0x15440598837056e 0x150c2d2846d08f2 0xb445bc808b08ea 0x1b740e6886d0162)) (q (w 0x4946d589bb0d96 0x37c08e8143028a 0x2084136882f1046 0x3d407280f10f9e) (w 0x22e1248309040e 0x184c32b8d971671 0xade30f86908163 0x11d641888230161)))) (q (q (q (w 0xb4458b8c231ba1 0x7043c684ab08ea 0x124027814f036a 0x1344238886d1afa) (w 0x20ac136808b11b6 0x3d406f8309095e 0x3c43e7882301ca 0x22e1248821040e)) (q (w 0x10cc136c3d30979 0x15242a286cf195e 0x53c46d84d1009e 0x20c404581c5183e) (w 0x3d407282491046 0x22e18484af040e 0x45c68486071a99 0x2d0c3914207842a))) (q (q (w 0xfdc684873f047a 0xf5c40a82071afa 0x130467d84ff08a2 0x271c2388c3d097e) (w 0x92609388db095e 0x333c38b81e51809 0x26ec1c783930c0e 0x11d66c98c77022e)) (q (w 0x39407a84711af9 0xcbc1d982448b4b 0x1694500821300de 0x92407a80e508ea) (w 0x236c25789c7187a 0x20546dc4475824e 0x13fc22883d70382 0x12fc26088f119f6))))) (q (q (q (q (w 0x12bc4e38471187a 0x2b8a2d2c12711b6 0x2e9468f86dd8726 0x13e428086650602) (w 0xfcc6128b710866 0x271c2388c3d0b36 0x3d409388db095e 0x11d441885a501ca)) (q (w 0x30f46be4b398116 0x236c25789c708e2 0x169407280f5024e 0x2ce404584751062) (w 0x7041d980b08b4b 0x53c1978b71038a 0x33ac40a80550cc2 0x11c423a88310b4a))) (q (q (w 0x30f409389c711b6 0x1c7a045c4af0116 0x1c7a058c65d06ba 0xaac110435786ae) (w 0x32ba1aec243048e 0x15fc2a4814b1b56 0x5322d2c4af097e 0x1541214b3980de)) (q (w 0x49403784d116bf 0xc0c0db80d496e3 0x1b6c367807915ea 0xf5c40a84330dee) (w 0x23c467d84ff08a2 0x271c23884bf0982 0x35609388db095e 0x4940dbc1211841)))) (q (q (q (w 0x114426686f7878e 0xc417682469823 0x1a4262fc029183f 0x317c6084c698cfe) (w 0x236c25784bf0982 0x914133822098ef 0x333e1ae8d0f03ea 0x1b2c38487031226)) (q (w 0x3d40a289138d86 0x49c045830918ee 0xf1c46d81250242 0x308263bc4af099a) (w 0x35b60908d2b878a 0x13044e4845118be 0x35e625784bf0116 0x1cdc3ac849d0ca1))) (q (q (w 0x25c41ed86050c0e 0x11c403980750afe 0x35e4268814d0296 0x130427f83c508a2) (w 0x31dc04584af097e 0x3d407289129af3 0x5141848127024a 0x164a489c08b1af2)) (q (w 0x19d434c80070d72 0x1bf43868cce9b0b 0x374c3b087650b6e 0x30ec6c288870aaa) (w 0x10a42a1830910de 0x267a214c331085e 0x152c4438c8f0416 0x2ccc3ea850d0852)))))) (q (q (q (q (q (w 0x4940a289130662 0x31dc045811d024e 0x10a66bc80f501e2 0xb343678d0f16e1) (w 0x7d45b8442f8e0a 0x9ac28b87010016 0x1a0c2de86a29227 0x343c5d383b30486)) (q (w 0x1a741dc43b38e06 0x16ec0fa86650522 0xecc12282471b12 0x11c43658d7d0e06) (w 0xfcc1768a6e8767 0x1344238814f0766 0xece489842f0e8e 0xeec2dc83530cc9))) (q (q (w 0x2e9c32386831736 0x16ec332499f85be 0xefc5528d890d3a 0x1b2c6be8703133e) (w 0xece1d9806f0292 0x10bc489876b0aaa 0x22c07a80e518e2 0x10a426884710612)) (q (w 0x35e463b84f9095e 0x13442388913195e 0x10a4638842f18ee 0x22c6bc80f501ca) (w 0x35f24cfc4af0612 0xe5412c832f0426 0x13e42aa899f154b 0x1dac63b84d108e2)))) (q (q (q (w 0x3942148c71085e 0xc240458d7901ea 0x15f458d499f895e 0x10bc5ba899f195e) (w 0x22c6bc80f501ca 0x13442388c710612 0x267e63b84af0852 0x155458dc4271aed)) (q (w 0x134423883b29877 0x3d40728c711226 0x11c44898c3b095e 0x31c4217876b09a2) (w 0xece25780f501ca 0x13442388c711549 0x10c458d4913895e 0x11c41d989130aaa))) (q (q (w 0x10bc3b58c7709a2 0x3d4072842918e2 0x12bc184808b1af2 0x34446878242954b) (w 0x1b2c6be8703042a 0x162c22583da9637 0x10bc39d8aa5038a 0x3d4072842918e2)) (q (w 0x12f4184808b1af2 0x912214c4af133e 0x30824cfc2431a1e 0x268c3784aa588a2) (w 0x22c337882c98e3 0xa4610408b8852 0x11c401489708853 0x54263bc4d1029a))))) (q (q (q (q (w 0x12fc2d2857f0052 0x31da2d2c4af0982 0x130422888db09fe 0xcba667c4af097e) (w 0x15541ca8d290b7a 0x11c43618d7d0ec2 0x361e17886569af3 0x362625586b90b29)) (q (w 0xc5a6c9c917109d 0x369e68e81e90d1a 0x369c4248969169d 0x130422881250a2a) (w 0x12bc26683c7097e 0x182c5084b4f91b6 0x2d3c6084db98c0a 0x12bc25f84c111b6))) (q (q (w 0x374628a8432969f 0x12bc2608c5f169d 0x3d442488d0969f 0x236c0908b4f01ee) (w 0x22c25784cd078e 0x2dac23986f0969f 0x31da6efc3c717ca 0xf144e488491ada)) (q (w 0xf144e481b69adb 0x12bc25f84c108a2 0x182417f8664836f 0x53466784290c16) (w 0x33120dbcd6d036e 0x12bc25f8da70492 0x13fc4e481b68493 0x12fc2608451078a)))) (q (q (q (w 0x2d3c0458249095e 0x10cc17682cc836f 0x110411d88c88493 0x11d407280f7024a) (w 0x1b2c38f423b90da 0x16ac3328b71059b 0x365c25e8acd0b46 0x92425784f90a02)) (q (w 0x21b411d84d108e2 0x20ec07284af08ea 0x10ca11dc0f71092 0x153c2a8867b04aa) (w 0x3dc46883b28493 0x20ec424823b01ca 0x6dc07b808b169e 0x271c2388c3a8767))) (q (q (w 0x1dac42482490766 0x20ec5a7823b085e 0x6dc072808b01ee 0x307c26041b7895e) (w 0x6dc03984af01ea 0x236c18d8c10836f 0x8ee25784bf0982 0x8ee11d81c516b1)) (q (w 0x14a218dc3d313d9 0x3d44dd88490286 0x236c09081250476 0x8ee25784cd078e) (w 0x25a42358cd706b9 0x1b0c3028caf0e12 0xf5c68e81e91b56 0x236c0928121024e))))))) (q (q (q (q (q (q (w 0x143c26084cd078e 0x12bc07b84bf0a36 0xecc21489be8767 0x3dc25f84c10a36) (w 0x48409283c70476 0x8ee25788db099a 0x26ec6d5806f13dd 0x15142a48d5f0866)) (q (w 0x21242d280e501ea 0x12bc18d883b0476 0x12f42258c8a8637 0x10bc2198caf0767) (w 0x169407a80e50636 0x1524257883b1092 0x6dc045823b0a8a 0x4741a689168637))) (q (q (w 0x232c5a3814b10be 0x3dc25f85a50afe 0x8ec2a5831b197a 0x19d404584af036e) (w 0xdd40f68316836f 0x1a9c27e82568477 0x36ac36586470d4a 0x114407b83d70476)) (q (w 0x1bda12bc1250242 0xec4477431b88a2 0xc6c01889e7062e 0x20dc12b842902a2) (w 0x20c4411834d122e 0x3dc25f84c108a2 0x47425784cd103e 0x49c41081250242)))) (q (q (q (w 0x6dc33a808b11b6 0x236415c8dde84af 0x13c6ee431b97ca 0x36ac268814d0296) (w 0x47448b442f8db6 0x154426888370883 0x2084217843308e2 0x20c441183d701aa)) (q (w 0x12bc25f84c108a2 0x19d41a6825709fe 0x6dc045881f01ee 0xc41bc831688eb) (w 0x20dc2a884331b56 0x4740938821122e 0x208c1a68475199e 0x12fc26084511062))) (q (q (w 0x3dc12b84ff095e 0x19d404581b7103e 0x1d145d38afa8117 0x344332859b07ee) (w 0x1ed45b689290dd6 0x13f421584cd00a6 0x114446d808b095e 0xdf415b425787ae)) (q (w 0x11d60f28240856f 0x1d040688b4d07ed 0x11cc219874d0d9e 0x95c0298be50cf6) (w 0x12fc228808b0f6a 0x13041eb88db099a 0x11ac4284257895e 0xae452e44fd88e6))))) (q (q (q (q (w 0x2e9c1dc839d0422 0x344332867f0d16 0x10cc3a4872f0d9e 0x14a6029859b07de) (w 0x1e8a27ec4fd1ad1 0x1bde23586a588e6 0x1cbe0d9863f0d69 0x81c29448c98752)) (q (w 0x35a2294c05307de 0x95c28a85290dee 0x12fc228808b0f6a 0xf5c46d84cd00a6) (w 0x35f212bc4af0982 0x3440058da3040e 0x10b421886090cca 0x1ed41eb82570c16))) (q (q (w 0x12fc26084510116 0x236c25784cd00a6 0x14a60948c2084af 0x1c4412085bd0441) (w 0x11cc34884330526 0x19ec13382df06fa 0x145418d8be51456 0x14c22887b516da)) (q (w 0x88646d84af099a 0x4b218dcbbb0ba1 0x7d412048d18d9a 0xe7413382b11253) (w 0x19fc3458ba70772 0x1c9c2ce87050cca 0x344399873b0e72 0x25c461083db07de)))) (q (q (q (w 0x31a2393c05308a2 0x317c39349ed86de 0x3082393c515095e 0x13f4214821512da) (w 0x88428a87270252 0x12fc26084510f6a 0x236c25784cd00a6 0x2b92110c08b04ae)) (q (w 0x886110825785da 0x13f61f782110de1 0x1c5a393cccd0e2d 0x8c42e9447588ea) (w 0x2bee0128b8292db 0x2d1e012802d048d 0x2d3e6c08b4d85da 0x1baa468c8d1174d))) (q (q (w 0x3343da8b4f01f6 0x236c25784cd00a6 0x182c304866496e3 0x22c2958b4e9707) (w 0x11cc3284bbb8442 0xb5438b4c1188d6 0x78c1ba831685ab 0x30ee07f8dbe983f)) (q (w 0xa3c1234cc58f6a 0x335e3da86ea999b 0x14c61d4d1d80a6 0x2840344c3b8f6a) (w 0xd5c23987489adb 0x2dac32e88ef0d42 0x23be235858886af 0x14c3da81e70dd5)))))) (q (q (q (q (q (w 0xa446882469b47 0x368c18a82fd1a3a 0x12bc26684c100a6 0x1cdc1ed48d191b6) (w 0x1ccc1f7859c9a3b 0x1a2c33283db12e2 0xbfc451468b88a2 0x22c110825711a2)) (q (w 0x149c28a874c91a3 0xb5617082d49b47 0xb541558d410485 0xb563da89bb0e2e) (w 0x1a52170c371180d 0x902603c67f06e6 0x2b3e3da8acf05aa 0x1334468808b1875))) (q (q (w 0x335a61dc8db095e 0x22c5b84cd7819a 0x1992468cc3b11a2 0x2d5c05887170d0a) (w 0x26ec3678d7d0866 0x2c600585170d96 0x1a16120820d0e2d 0x2a9625f8aa50981)) (q (w 0x24ca5b8c21512d5 0x2a9261dc0ff03ce 0x369e61d84af188e 0xdd41b58ba70d09) (w 0x7a46dfc2fb0622 0xd6c1c987169bbb 0x1d4417586650772 0x78c6a78b710392)))) (q (q (q (w 0x2e0c3da8dbf06f2 0x12bc0e4c6f905f6 0x3f43da89bb0d96 0x26ec3658da71bba) (w 0x12bc17d8b831876 0x4ac094808b0f6a 0x369e29584bc8df3 0x5646a081bd02e1)) (q (w 0x308421284271636 0x1bcc257852b097a 0x1ed409581291376 0x140c0b583b682b3) (w 0x2dc40de865d0646 0x1154148815882d7 0x30841208b830e2e 0xc9c1918393071e))) (q (q (w 0x12bc295816d097a 0x1ed409581291376 0x236c6c084af099a 0x236c37c822105da) (w 0x2eba0acc08b11a2 0x14ac25788cd0cfa 0x35040f2816a82e3 0x344410382410c0e)) (q (w 0x36046be8215022e 0x22c3da81290256 0x133437c82210976 0xf4c46888db095e) (w 0xe3c23a411782b2 0x10b40b683270726 0x36040ac89bb022e 0x4a409586f90442))))) (q (q (q (q (w 0x22c3da88d111b6 0x1be41108d811b4e 0x22c46888db095e 0x22c5a7411785da) (w 0x1be4110811701f6 0x341208bc8d111b6 0x3fc66c846b0896 0x12fc25e86c50b0a)) (q (w 0x236c26680530a3a 0x45c04587b5095e 0x36020b5cbbb02b3 0x12f42c3802f037e) (w 0x35fa103c08b095e 0x236c25e84cd005e 0x81a191c7b5095e 0x45c0ac822102d6))) (q (q (w 0x26146768d1a82b3 0x2b3c38d82d50e8e 0xbfc17e86cf0d96 0xc5418b83d7052a) (w 0x2d0c3da84c10ff2 0x36fc375416b83d2 0x133402986cb1376 0x3ac3da88db095e)) (q (w 0x236c029816b01fe 0x22c0f48b43099a 0x2eec0acc159095e 0x5ac103811682d7) (w 0x8d208bc1590442 0x122c35a415980be 0x13c5af416b8366 0x1440258242840f)))) (q (q (q (w 0xce2103c20709a2 0xbfc367422183be 0x1fe418a83d716ea 0x90e0f484bf0982) (w 0xbfc1dbc4711b29 0x130418a824307ae 0x90e0f487b5095e 0x25c222ac2fd159d)) (q (w 0x323421944758a92 0x11b423b88508917 0x79c468c9710df3 0x149c1bc83171656) (w 0x1ed425f84c109fe 0x114c6104acf895e 0xc2c32e84bb0d2a 0x3fc257830d040e))) (q (q (w 0x368a58dc7b501d6 0x12bc10389bb076e 0xede3da80eb01fe 0xc2c58d84bd1656) (w 0xc2e56784af061a 0x233434b84530915 0x2e0c1bc8acd174e 0x1404332430d895e)) (q (w 0x3364365830c8917 0xc2c07580ff0f6a 0x234258dcacf0976 0x2346466869708a6) (w 0x12ec58d8207061e 0x3fc257830b1706 0x22c3da8117159e 0x11c409684d09637)))))))) (q (q (q (q (q (q (q (w 0x2c21986ef169f 0x3fc3da84af19b2 0x191c2aa400b81d6 0x1c8c3b082ed0772) (w 0x149c27c851d0e92 0x12bc5c187b50df2 0x12f41db81e3061e 0x2b3c1858b831636)) (q (w 0xc2e25781170116 0x3014332861f08a9 0x14042688d7d0b36 0x3ac00586eb0856) (w 0x2d0c103824301fe 0x12bc18581e910da 0x2e08b808b0f6a 0x149c345852909a1))) (q (q (w 0x12fc26084ff0626 0xbec6758b831876 0x8542e24243895e 0x2ab428e81c88617) (w 0x90c07589bb0d96 0x1ed425782fb19d6 0xc3425e41c99876 0x3ac66c86cb0392)) (q (w 0x45c04587b50486 0x12bc17d8ceb1876 0xab44bd41c98016 0x1b2c38d820d130a) (w 0xc4407583710702 0x33ac0e481e91266 0x2c17d8c3b1706 0x2e04587b5095e)))) (q (q (q (w 0x7261ed87390e05 0x13440258051133e 0x25c4121c00108e2 0x1ed44b8430d8002) (w 0x19bc45b43b7805e 0x14a634e866488ab 0x14a4345c12915e5 0x1be468045298606)) (q (w 0x2d1c0b68d0c8ddf 0x267a37cc7b505da 0x4ac10984d1009e 0x244a567c6fd0d86) (w 0x1be2489c3950d16 0x1a2c01789130256 0x55c14346f9872a 0xe1e0ab8386850f))) (q (q (w 0xe822e4c1570b91 0x55c55c43a182ae 0x2a8e0ab8aa29573 0x62009c1570025) (w 0x55c00e401982ae 0x2bce0ab8ba0803b 0x337258dc1571859 0x55c6984b5f82ae)) (q (w 0x2e860ab8d6296e3 0x4020abc1571395 0x162a4e5cd0915f6 0x1b3c0df84330896) (w 0x2ebe01787b51a1a 0x7d2190c3210cc9 0x7d25ddc6e50e02 0xd4c38c4c2d8526))))) (q (q (q (q (w 0x1bec380859d0cca 0x14046cb88cd185a 0x12ec0db86c5076e 0x90c1038005005e) (w 0x12bc11c81170016 0x1ccc2ce866486a7 0x140468383db019e 0x1ed408b84af076e)) (q (w 0xd4c0178239036e 0x1c6622a88488b3b 0xd4c2ce8cd71605 0x2c0178719022e) (w 0xd4e2578239036e 0x1344028804b133d 0x81c6878a6f0b3b 0x335c1fb84d0933f))) (q (q (w 0x1d9437e8743133e 0x114c4c485550ec2 0x12bc1a98425084e 0x8e40058117036e) (w 0x16721a9c02f0976 0x1b94390870108e2 0x408087190dc2 0x35a22cec7b5000a)) (q (w 0x335c268874388e2 0x1b345a7499f8f6a 0xd74384870f0e46 0x267c0018025005a) (w 0x34b24cfc59d0f6a 0x34341808b4705c6 0x84c10685290cca 0x368c37489cb0e96)))) (q (q (q (w 0x92433d852b0a4e 0x6dc3da800b095e 0x2b02171c239022e 0x1c0468745298cfe) (w 0x34343728207042e 0x1ed400584af0202 0x134210bc239036e 0x1094238824319ae)) (q (w 0x1b9600987d68487 0x29ba19bc139066d 0x1c4c39e86e98422 0x1dc26886d50da6) (w 0x81c120824719ae 0x134437482448da7 0x40400280cd00ee 0x1cf436486d90dce))) (q (q (w 0x1b4c0fa86fb0e06 0x6fc0e3837d076a 0x112c229858b0d2e 0x152400581b7076e) (w 0x2b3436281170a8a 0x315401782390a3a 0xdfc46846d3895e 0x1b1408b81b70f6a)) (q (w 0x315401782390a3a 0x1cc410b46e9895e 0xcbc1098bae8e63 0x151423a473d8d16) (w 0x162c1d8869688eb 0x1cf423a844b08a6 0xbc36986e91a32 0x151428e8c550d8a)))))) (q (q (q (q (q (w 0x2c08b84af0a92 0x11d611c81b70f6a 0x1a5c229830d1841 0xdfc38c84bd119a) (w 0x12bc07480fb0a56 0x6dc3da800b022e 0x844120430d8472 0x1a5c1be871303ea)) (q (w 0x1d9c22986fd174e 0xd4c2aa8d010ec2 0x6dc3da800b022e 0x12f40178acd08ea) (w 0x402369c4af0472 0x1ba600282071776 0x1c7461682d30481 0x19946bb85bb0e0a))) (q (q (w 0x3340678d1f09a2 0x85c21385011b2e 0x2c08b83530da6 0xc3423a81b70f6a) (w 0x8e425e802f159a 0x12f40178243095e 0x2c08b81b7095e 0x11c468042438472)) (q (w 0x3574369c4d106a7 0x6dc3da800b095e 0x8e408b84f908ea 0x149c2ce8b4d0a4e) (w 0x45c257824309f2 0xc3411c81b70016 0x90e11c800b0e32 0x30b40b683270481)))) (q (q (q (w 0x1b2c26886fb174e 0x155467584710d7e 0x1a4c34b87610cba 0x2bbc1bf8acf119a) (w 0x12bc07480fb0a56 0x6dc3da800b022e 0xc9e12184750472 0x1d943a5848b0aa9)) (q (w 0x342410682730e2e 0x11c43748d0d019e 0x122e3da8d1909a2 0x233434b84531a01) (w 0x2b3423a848b06fa 0x346426884710e62 0xc9c00584bd005e 0x12bc12181b70f6a))) (q (q (w 0x1b4a245c239022e 0x1ed400584af1a32 0xc9c1218475036e 0x149c11c811709f2) (w 0x90e12b8b4d0916 0x16e455789a30c8d 0x357406784d10cca 0x15443a4859d042e)) (q (w 0xc3433d8255133e 0x90c257800b0a9e 0x8e408b81b70f6a 0x8e40058719169a) (w 0x12f430382e2842f 0xe5437c82590d46 0x90c2a8867b042e 0x2c08b81b7095e))))) (q (q (q (q (w 0x1ed437742178472 0x2f2c08b84ff036e 0x12bc10b84bf0a4e 0x317c26042438472) (w 0x25c212cc4af042e 0x1ed412c82430aa2 0x45c27f84c1036e 0x12bc10b84bf0a4e)) (q (w 0xe4c38d42178472 0x2c38c82168487 0x12c26842178472 0x298c34b4259848a) (w 0xc1c58042e3958a 0x2d5c12043079312 0x35a4378830d89fa 0x81c6ae84d108e2))) (q (q (w 0x1a5c33f85ab0c3e 0x2c08b88cd0d26 0x21b411c81b70f6a 0x85c25784bd07ae) (w 0x19940678d0c864f 0x365c2d585a3040e 0x91223ac7b50a02 0x2aba245c0510096)) (q (w 0x2cbc12082b50562 0x166c1ae44fd8cf6 0x4012802d1b22 0xc3438d435d8202) (w 0x1a1c30f8665060a 0x2c02186c59b0b5e 0x21f403b459d8d0e 0x84452e82450572)))) (q (q (q (w 0x4046cc871d000a 0x1b5c3718ba706fa 0x1d2456683d7064e 0x31545e58d5f0866) (w 0x12bc2a485450a3a 0x6dc3da800b022e 0x1de11c821710da 0x8463da80cd0da5)) (q (w 0x2e9c238820f04b1 0x1b8437387210d92 0x83e3da81011a1a 0x84433d8b011311) (w 0xdf423a820f019e 0x12f4566832707ae 0x45c0db84af11fe 0x8e410b886d0016))) (q (q (w 0x1ed4680421180ee 0x11dc3d1425989f2 0x6dc12c832788da 0x1dc11c886d022e) (w 0x16b203bc2170422 0x9662cd830d16fa 0xd76371870b06b9 0x143a4830d1ad1)) (q (w 0x16746d88690861b 0x13f418684d101a2 0x29a4614430d8cf6 0x1994351830501a2) (w 0xc340f285a70c8e 0x15443a4867b095e 0x45c27c821710da 0x1411c81b70f6a))))))) (q (q (q (q (q (q (w 0x134412c8d68860b 0xc1426080cd019e 0x15443a484af000a 0x84427c821710da) (w 0x45c0db87b500ee 0xdbc38a42598472 0x169c2d586650d22 0x13041eb89bb040e)) (q (w 0x19ec3a6825906ba 0x84427c80770aa2 0x1ed40058117095e 0x8e410b886d036e) (w 0x904158871680ef 0x81c16a89bb02da 0x3a407d85ab0c3e 0x2bbc52384bd0d2e))) (q (q (w 0x12bc03b852b06fe 0x8e410b81b70f6a 0x1de11c81b70f86 0x1d0a0b6ccd11a01) (w 0x4a468484d1042a 0x6dc3da84af000a 0x13e410b807710da 0x1a1212cc239022e)) (q (w 0x187c29482d585aa 0xc163da89bb0b46 0xb563da89bb05a9 0xb5432c83850d29) (w 0x81c1828c070b5e 0x3a407d837f172a 0x12bc25f84bd0422 0x85c03b8239036e)))) (q (q (q (w 0x16ac10383048423 0xdbc1be82d4860b 0x81c2d786590d22 0x8341c982ba840f) (w 0x1c5c5d3847908ee 0xb564dd86cb1b46 0xb5409589130da5 0x81c0f285a70a52)) (q (w 0x1ed425783d7060a 0x85c03b886d036e 0x8e408b84f90a3a 0x85a03bc21104b2) (w 0xdf410742078c26 0x81c4ed8b3706de 0x14ac12c80770982 0x6dc257821109f2))) (q (q (w 0x21b411c800b022e 0x1eba005c257042e 0x10ca03bc00b0116 0x2ccc07283d3184a) (w 0x12bc60184bf097a 0x45e043841a8117 0x7c20dbc5f90831 0x184c59886970522)) (q (w 0x11c423b8906840f 0x12f459983d31a02 0xc3c34b420f895e 0xf4c6758d3e8423) (w 0x1ec462a8bcb05f6 0x85e18f8331095e 0xb8a12cc53319b5 0xbec67542d58c26))))) (q (q (q (q (w 0x2cc4108820685c7 0x11b459043058c26 0xc363098d971a02 0x1b921aec2e319b1) (w 0x202a23ac01d0032 0x33a46a244fd8cde 0x109421385548a53 0x4c00e876e8b3b)) (q (w 0x1a1e1d582868d0b 0x20e434ac0f70f65 0x211c0728c248da7 0xd7236bc4af0f62) (w 0x20544dd435d895e 0x1ec40728ad3029e 0x2d2a1aec6d306ba 0x1a2c1df89bb0256))) (q (q (w 0x30e438d46e58726 0x357c1ae84328dd3 0x15142a4844b0b02 0xbec294435d805e) (w 0x1ec41bc82e301d6 0x1b4c1ae8c8b042e 0x23fc2a285490016 0x85e59984af097a)) (q (w 0x1b941aecacd0dd1 0xedc30f86968dcb 0xe4c1c783b10e36 0x1d2437181010d16) (w 0xbc2a285491abe 0x23402343b7837e 0x1ba62d581f28dc7 0xd741e082ad0775)))) (q (q (q (w 0x1bbe53c883886bb 0x95434b83b111e9 0x15ec33a86bc8df3 0x1b3c02784d08e2b) (w 0x7140728dab029e 0xedc3724719895e 0x10cc3a487190f66 0x2ccc2a285491abe)) (q (w 0xede25784bd005e 0x322c398c66f0f7d 0xeda39ec3d30896 0x12f42a1873d1682) (w 0xc2438a88ff095e 0x1cf6337885a876f 0x12bc25e84530df1 0x1d0e32e83108df3))) (q (q (w 0x150c5a083b7042d 0xd0403b42178e2a 0x1c564db87b0876f 0x322c38c844b0865) (w 0x12bc25e802f1666 0x19bc45e487d91fe 0x21f410b87c891a3 0x340210bc5490a8a)) (q (w 0xb5439e487d8662 0x244e16a87be91eb 0x20545d286dd1af9 0x12bc2688d1f159a) (w 0x1545718d7c8dbb 0x1b740a783b1065e 0x1b241c9832e8dbb 0x40468686e100aa)))))) (q (q (q (q (q (w 0x16ec38e874e8203 0x342433283930b46 0x1b923a7c0cf0d16 0x155437c87630ece) (w 0xbc34b837f1a32 0x12f42298427084a 0x1be639e86e5895e 0x14044668d1f0db9)) (q (w 0xc341ed47639a02 0x13446d5873b133f 0xbc198887d08e2 0x1ecc10b84af097a) (w 0x184c39e487d91fe 0x267a43ec87d1b2e 0x33409586bf0e66 0x12f4017847109a2))) (q (q (w 0x4024cfc8ff095e 0x3464268874f0dba 0x365c4668d1f06fe 0x21f44cf8d010a02) (w 0xbc1848331042e 0x2b3447f84af097a 0x4041e986f88203 0x23fc1848331042e)) (q (w 0x1072080c4af097a 0x17cc42e46dd810e 0x11c423b85b50b7e 0x7842d58d0110b6) (w 0x233432e86590622 0x1bbc1bc86110d26 0x85c00588211072 0x40425e83d10662)))) (q (q (q (w 0x16ac6a246f9895e 0x29e41bc8ce90622 0x12fc07582e305f6 0x1d8a3a7c4af097a) (w 0x267c07289c7024e 0x12fc25e802f0f62 0x2c37c874f095e 0x1be60808331042e)) (q (w 0x114c3778a790dc9 0x12fc19882170df2 0x4062578101097a 0xc446a2828b0771) (w 0xdac1ba871a8dcb 0x1be633789128ddf 0xf6c10789171189 0x4746d5894d0e76))) (q (q (w 0x85c680847109a2 0x12bc25e802f1666 0x83e08083b711fe 0x7dc5d086270ca1) (w 0x22f434b8369063a 0xf4c225845309fa 0x1dc33786f9041e 0x12f447f80df0a86)) (q (w 0x83e08083b7095e 0xb5237cc37f0f9d 0x1dc23a7c8ff01be 0x22f448b81390266) (w 0xc7403b81fd0e9e 0xedc34983690cde 0x83c28088ff01be 0x3dc421420f8202))))) (q (q (q (q (w 0xde4419474f8f7a 0x1c543d8865d14f2 0xf4c1938d008ec7 0x12bc25e8b33042e) (w 0x16d42f987c0864f 0x11c423b81e10b7e 0xde468086110622 0x1efc32e865914f2)) (q (w 0x2ccc10b87150f62 0x83c25784bd07a2 0x3082419c32700ee 0x340423884d1024a) (w 0x2ccc10b883301ca 0x23fc25784bd005e 0x1dac2ce4833864e 0xfb467386d710fb))) (q (q (w 0x13446d5887c9227 0x29e43d888451226 0x85c193883308a6 0x12f40178b330202) (w 0x1dc10788ff095e 0x85c599830c864f 0x341210bc327084e 0x12bc1f68ce70dae)) (q (w 0x36ac6824833908a 0x3dc10b883309a2 0x10ac21385010e2a 0x2ccc0808077064e) (w 0x23fc25784bd005e 0x1d0c3494101841e 0x7260e481f2841f 0x1e4210bc1c10f11)))) (q (q (q (w 0x3f43d843278936 0x165207ec9b30f52 0x3dc3df4427839a 0x344a419c8450e2b) (w 0x3d438c487d8756 0x244e28e81008e33 0x23404a80190f01 0x57c04480b30f22)) (q (w 0x2260c4818d02b6 0x9a4665830d0ea1 0xab410e839d0b8a 0x2241b483bb0782) (w 0x734365870f0e5a 0x3d40a18145024a 0x143400587b310b2 0x11dc23c846d08d2))) (q (q (w 0x11c451a80cd01be 0x149c27c83311a02 0xc3439840898202 0x11c42578089138e) (w 0x149c27c83311a02 0x271c3d440898202 0x17f42da40b38fa6 0x216c0a2c61103fe)) (q (w 0x11b4198830d0ca2 0x5143df41ff88ee 0x7fc4e3830d0ca2 0x2cc04484c107a2) (w 0x3404238846d08ee 0x1dc19884f9095e 0x40429581010a4e 0x149c68040899226))))))))) (q (q (q (q (q (q (q (q (w 0x5161b783ba8167 0x28d20ffc6130b65 0x235c1e18d0108e2 0x4740998223070e) (w 0x245c09c82210672 0x1dc29384f90752 0x28d223cc3b70202 0x340448b8471023a)) (q (w 0xedc27c84790faa 0x11e6080852b0a4e 0xe9c1d083871271 0x22448984788e5b) (w 0x1106220814a8113 0x2ce27c851d0165 0x11e626a84710202 0x1ec2489c1cd01f9))) (q (q (w 0x24e6044883b08f2 0x34024cfc0a3017d 0x1c642d249b789f2 0x4042a48caf0f62) (w 0x4022d2c0891076 0x2dc45884719936e 0x57c05087d70102 0x1e3c0d781b302b6)) (q (w 0xb44178811d0752 0x1c642388c8d09a2 0x20ec2a184af039a 0x24e441c800b103e) (w 0x1f4429385a51086 0x22604481010a56 0x323c2df822b1155 0x4741bc83130cc2)))) (q (q (q (w 0x2cc238847709a2 0x1ef43a7847910b2 0x21bc0448309095e 0x40428e800b1056) (w 0x3540938cce8167 0x2045b880c881ab 0xa1c3c28cdb0136 0x56c0af80a10146)) (q (w 0x6bc168878702ba 0xea464682f10366 0x169623485430f5a 0xa4c49cc6fb03e5) (w 0xc434886bf0b56 0x367c18983170cba 0x2c07b81250242 0x1ecc0e685a4936f))) (q (q (w 0x28d408e89b70f52 0x13e4680847106f2 0x1dc059857b0112 0x22465e81010a4e) (w 0x32322d2c1010a56 0x4a41bc830d0c06 0x13e4680847109a2 0xc7c19881010a4e)) (q (w 0x169425782e305f6 0x2c04480b30af6 0x2ce5be89da8113 0xc361d2839f050d) (w 0x2534462890711a1 0x11c423b84d1023a 0x16962cd8cd2873f 0x213c1db839f1a05))))) (q (q (q (q (w 0x2c41b84f9095e 0x2194080851d0a4e 0x26dc581439f8112 0x147444384af0e32) (w 0x2241bc81010a4e 0x40604487c9073e 0x221c08084790f91 0x2bc437540898112)) (q (w 0x13342c3802f00a6 0x23fc06684bd1666 0x22428e84af11b6 0x123c08b87868203) (w 0x161c2c283d1038e 0x131c27a84af097a 0xfb42bd84b90cea 0x40413d84cd0a3a))) (q (q (w 0x40604484af00ee 0x45e11280a700d1 0x7a112c0a10f1d 0xe7e009801d0032) (w 0x11e6421866f1151 0x23d227aca450f65 0x47447f80df122e 0x2d5c1de460391b6)) (q (w 0x180e0448602877b 0x1d4430d82db1995 0x11cc3d186510caa 0x1b2c4b4843308d6) (w 0x14c1e380f51b56 0x236c09084af099a 0x10cc67686a48dd7 0xf5c6d589690e8e)))) (q (q (q (w 0x13341e388db00a6 0x130439e86a5895e 0x245c25787b30dd6 0x1e1238cc8db023a) (w 0x1d463d48107021a 0x180c29385150e31 0x4746c946038112 0x224301883911b6)) (q (w 0x140e33e85028c07 0x1c5c16d8d670dd5 0x54c2818af11872 0x14c07a89bb0de6) (w 0x3c456684cd078e 0x12bc46d8121097e 0x1b723d1c7b30e33 0x5440e087910956))) (q (q (w 0x1a9442d84290bfa 0x145437584c107a2 0xf1c03b87a30a4e 0x12bc266805307da) (w 0x216446d87b30242 0x70411246dd876e 0x10a401081510fae 0x1bac26086a5154a)) (q (w 0x7340d981af02b6 0x14ac29385150fa2 0x4842b483a90e32 0x1b743d883491086) (w 0x47426683c700a6 0x19d4257860311b6 0x368a112c1010112 0x180e1eb89bb0dee)))))) (q (q (q (q (q (w 0x12ac04388e30f81 0x6f43a6878707de 0x1b2c34b835d08a6 0xf441bf81711376) (w 0x12fc25e832301f6 0x12bc26683ed00ee 0xb40ff873082e3 0x1ec425d8d5d037b)) (q (w 0x180c39843238a56 0xcc40b883230982 0x4ac09487b1063e 0x40413d87bd11b6) (w 0x2242578225099a 0x5c61bc89b68203 0x2a92112c0311549 0xbfc01886910b56))) (q (q (w 0xc4c18b84c10cba 0x7b41884323895e 0x114c1ed435d86ea 0x12bc25e876314f2) (w 0x331419146038612 0x14c65e837902e2 0x12bc04488db099a 0x186c60843238202)) (q (w 0x12ec6d180b303e6 0x2c1bc86030622 0x1cec4dd827b05f6 0x3fc35f86fb19b2) (w 0x32f425784cd00a6 0x40446d83230252 0xc8c17d88a30112 0x6434240b38202)))) (q (q (q (w 0x166c61c80b08203 0x368c5e28d9b07a6 0x3d433789bb117a 0x253446288870286) (w 0x219441b811d109e 0x25a41eb88d08163 0x130425f84510a2a 0xfbc09081250162)) (q (w 0x213c1db894d118a 0x21940058837023a 0x236c25784cd04f6 0x2c60598089110e) (w 0x236c058888702e1 0x22604480b30f92 0x2c61c982db077d 0x1a2c059c2b1043d))) (q (q (w 0x17e448c41299a12 0x922191c78302e3 0x1740d746039b56 0x1a1600580d480bb) (w 0x87a352c229066d 0x34a419785bd056a 0x1d141fb46dd872a 0x154375c21f0e1e)) (q (w 0x34a419785bd056a 0xe542a884af09a2 0x1baa37bc00b0112 0x27ac23985bd056a) (w 0x14c00583950d4e 0x22446d84af099a 0xe1c1868bf88dd7 0x1eda38cc8d711aa))))) (q (q (q (q (w 0x10ba3b1c1330272 0x2c25784bb07ae 0x3d430f81f08f47 0x1e8c26085ad0b62) (w 0x2534455808b0b36 0x1f7438287190ec6 0x2c2578a490492 0x201c43785510a9e)) (q (w 0x152c03b8479076e 0x1c2436e408b8112 0xcbc07a80550d86 0x49c34284d515ea) (w 0x1ef40458859072a 0x2242a5800b10de 0x39407a86ce8117 0x23fc3d18c768c3f))) (q (q (w 0x13441e382490a9e 0x22433d8255095e 0x25c456683068dbb 0x1b7407280f50976) (w 0xf1c12485510a9e 0x19ec12a84af09a2 0xbcc54643078112 0x1e441c380870146)) (q (w 0x53c06d81c10312 0x1434024804f0282 0xc1c26084bd0c3e 0xf1c1248077098e) (w 0x7343fa84af09a2 0x2243d98a490fa6 0x33c38f47a38116 0x2b344c485a30cca)))) (q (q (q (w 0x19ec01784bb12e2 0x1c643d445a38e92 0x1f8238fc7ad0f0a 0x4438c417182e2) (w 0x3d4612832302e2 0x12f4295871f01ca 0x15442a784af0b46 0x1c7a0b8c3ed078e)) (q (w 0x5c42608a47060e 0x13441e3824900ee 0x22433d8255095e 0xedc3d181390266) (w 0x36243c847a38f46 0x1434027814f0382 0xc1c26084bd0c3e 0x9242a186990cea))) (q (q (w 0x73425784d1078e 0x1ecc0448a490fa6 0xb460047f58116 0x1f042cd85b10b5a) (w 0x2a841c348a38f7e 0x203c0ad81cd0312 0x1241f981710fc2 0x143429588a30c3e)) (q (w 0x2c25785a3097a 0x22c2a8854f0a86 0x924382867b04aa 0x25343378089078e) (w 0x1c7a0b8c077076e 0xfcc36780cb126a 0xf1c3df87c107ae 0x291c183894d0cde))))))) (q (q (q (q (q (q (w 0x92403b81710982 0x22425784d1078e 0x5c63fa83b70f46 0x187c26083d70e79) (w 0x22425782490c06 0x5c43d981250662 0x168c38288a2860f 0x2c25787b50492)) (q (w 0x19ec12a85510a9e 0x7346c2471f8112 0x3d430187d517da 0x2242a1871f1492) (w 0x4744a6866f0116 0x1dc18383b702e2 0x1f0451b85a48e3f 0x57449345a58f7e))) (q (q (w 0x2a841c38189063a 0x19bc27e87df039a 0x1c442d2860307ae 0x291c28683c50492) (w 0x12bc38f88ff0982 0x22c04485430016 0x4744a6866f0996 0x1dc18383b702e2)) (q (w 0x49c01781bc8117 0xe5434582490d9e 0x22c61e86f70256 0xf5c39841718112) (w 0x1b3c0b884c1037b 0x1a2c61e84af0492 0x4ac0938089072a 0x30ca045c08b0dee)))) (q (q (q (w 0x1ecc3a883b70452 0x12bc36e84c082e3 0x22a46c4879c860f 0x6d40e0866f07ae) (w 0xc1c6d5802902a2 0x1a6433a8a4702e2 0x10cc286854b0a86 0x15442a788ff08a2)) (q (w 0x12bc06f84c1078a 0x6f436741718112 0x1bdc342868b0256 0x11442198171072a) (w 0x37c47f84c1078a 0x153c03b84af0116 0x1a8a03bc0890aa2 0x12bc2d1408b8c62))) (q (q (w 0x2e920b8c67b04aa 0x4b41cb86ed1b46 0xf1c5b6867b11b2 0x236c25784cd00a6) (w 0x3d46d5412d8112 0x95409685150866 0x12f426683c70cf6 0x236c25784c1019a)) (q (w 0x13345f284730112 0x1dc096c089095e 0x33425d8ba4837b 0x19940688356860f) (w 0x23fc28a8d690b72 0x9541cb8473060e 0x2db433d88d917ca 0x12bc2668053078e))))) (q (q (q (q (w 0x6f4183c08911b6 0x1a0452641bd80ee 0x1dc37581bc86af 0x17e41f6891880ef) (w 0x92430186d709a2 0x3d441c883b095e 0x207c25784c10f62 0x6f603b80890016)) (q (w 0x13f667389031a79 0x5440e08d890f1d 0x1f442868029039a 0x5c452388ff085e) (w 0x1a6433a84af0492 0x152c42185431076 0x153c2a881bd0f62 0x5c603b80890016))) (q (q (w 0x714477412d825a 0x5c4183812c837b 0x1bdc09387b0825b 0x1de03b812d0dd6) (w 0xee2096c2930621 0x191c0b8c6a30c92 0x19ec1bc8691134a 0x1544217c749060f)) (q (w 0x22403b8cbd0a9e 0x168e25784bd0a4e 0x169618689c1050d 0x1da2dccb2f0771) (w 0x19ec12a8749060e 0xf14044854f0aa2 0xc437445a38b46 0xde434883170526)))) (q (q (q (w 0x1a1631886528c07 0x3ac07f89bb1b45 0x180a36bc4c1097a 0x19ec25d8da30dfe) (w 0x14c5f284730dae 0x11ce2578cbd099a 0x2bb407580ff1a75 0x11cc4b084bf19c6)) (q (w 0x13345f280530572 0x19ec46c8cbd11b6 0x1dc044800b095e 0xa440f940778b46) (w 0x11ce18a83130113 0x1dc303860b192d 0x4cc4a688be8b47 0x8410e876d0b82))) (q (q (w 0x9c428b82cd0e1a 0x21ec304860704de 0x1f8a166c85f1062 0x1db40a581b90e32) (w 0x204c065812101ca 0x22dc67388be8c07 0x13445a183ed07e6 0x1c04000812503e2)) (q (w 0x20c41358517059a 0x1a943e1860310be 0x12bc33286a3071a 0x20c430486070c16) (w 0x168c42f83b70016 0x22fa135c0771092 0x181c105822b0b82 0x20c466082cd8c12)))))) (q (q (q (q (q (w 0xedc13588cb0016 0x2e03b884910be 0x1f0a135cb9908a9 0x10c46bc802919f6) (w 0x182c332830310f6 0x12ec25784d10c12 0x1814347851d04d6 0x1dc305800b1092)) (q (w 0x9ac09387c284d7 0x2b92135c0770016 0x182c3028691075e 0x134402a832f00ee) (w 0x12bc005826b0256 0x9ac13d87c284d7 0x1dc6dc80770016 0x52c08e8c8e8017))) (q (q (w 0x1fc4335881880ef 0x22c4335884284d7 0x4e4099888484f7 0x10c6186833a876f) (w 0x2a841c3831d03ee 0x115638c866b076e 0x61414c808504b5 0xc340cc829f012e)) (q (w 0x4e409987d70672 0x211443c8a5c853f 0x8ac42385178cce 0x734135829f0416) (w 0x145a14fc00b109a 0x253419e88470416 0x11544268517853e 0x37c1358543039a)))) (q (q (q (w 0x240c2e745a38016 0x1f9c07887c68c07 0x3f436ec66b0daf 0x2c13d800b0b46) (w 0x1adc5a045a38a96 0x73422a884d109e 0x36c1b346e984d6 0x235c0fb8885050e)) (q (w 0x88c1148387063a 0x233c3968dcd0672 0x1bae279891486cf 0x2c37446ed8d6e) (w 0x1bde33583668dd3 0x1ad4422862714b9 0x211c005884d0cce 0x16d423280468e03))) (q (q (w 0x82c11587008e1b 0x1bdc42783a90672 0x1c7e2a1800b04d6 0x1cb63f480f10f91) (w 0x1c7c07e800b0db9 0x11522d1c0df0b46 0xe1c0d04455839a 0x214c29d8a970676)) (q (w 0x11541db85670aba 0x68613581cd0e32 0x22c44fd81c50f8d 0x2c2d180df0342) (w 0x1ef222ac00b0dae 0x115238cc7dd01e2 0x37c28b44558cd6 0x145e0058455109a))))) (q (q (q (q (w 0x27ec398c1c50f61 0x168c28b873d9086 0x115622a80fd08aa 0x2c36e800b0ded) (w 0x15a4374451781be 0x27ea36ec84f01be 0x1b7439e46e9838a 0x9ac2d184550a2e)) (q (w 0x115428b80fd0016 0x3522135c00b04d6 0x68445881c50a3a 0xcf20d0c00b0f8e) (w 0x4344428229076e 0x2c0d08455820e 0x145e62587e68343 0xd9a0d0c1a10016))) (q (q (w 0x2c0d0881908aa 0x2c52387e68343 0x686335826b0342 0x210c1b3c54b11b5) (w 0x18fc0d8429f853e 0x168e2ff869a88ab 0xa7a34dc71f11b5 0x4740d0869b023a)) (q (w 0x46402085a2853f 0x213414f84b901ae 0x211208cc1a10016 0x2134423866714ce) (w 0x150c380429f8016 0xa7c427811d11b6 0x464105822b066a 0xcd619e81198342)))) (q (q (q (w 0xcd4115820b053d 0x68408c8d930342 0x46452387d08233 0x22ea08cc1a104d6) (w 0xd0442641a18cde 0x4660058119068a 0x2c2fc8d6b1185 0xda453b426b872a)) (q (w 0xbc45d18262853f 0x214a19ac23905a2 0x21b437845a38a66 0xdbc1be86310d37) (w 0xcc419a8a77181e 0x218c51585510a9e 0x9ac142800b0cf6 0x218c1ca87c7024e))) (q (q (w 0x3402135c1190016 0x12bc4e3847110da 0x29dc19ac67d11b6 0x2c3e3857b06d2) (w 0x1bde63d82868dbb 0x23c2380cc8d1a01 0xbd438fc7a50382 0x50461f806304b6)) (q (w 0x7dc18e80df01ae 0x2c43187c70472 0xc40f8473d898e 0x230c2cd8c350b5a) (w 0xdf436486fb10fa 0x1bdc1548a7706de 0x1b7446b82390e7a 0x184c1988863023a)))))))) (q (q (q (q (q (w 0x233c08c88190ad2 0x1f1c19a800b04d6 0x4644318331023a 0xcd6005826b0af6) (w 0x1cf66808471138d 0x1c7c25582f50ef1 0x7dc18e80df020e 0x221238fc00b0f8e)) (q (w 0x6bc0d9815b014e 0x235c38f86f70756 0x20640e685690dba 0x2c3e38127119e) (w 0x4644318331066a 0x1a3a053c00b04d6 0x7845984335956a 0x1af430983348dbb))) (q (q (w 0xcd60e285870a86 0xcd238fc1071431 0x147443187c7024e 0x464053800b1162) (w 0x29e005826b119e 0x1f9c25786d7149d 0x14ac1bf869684d7 0x29c3f38613066b)) (q (w 0x2c0d040a78016 0x1ec58c40a7814e 0x1bde1c386f68343 0x3382053c66b014d) (w 0x2cbc34247a3846e 0x228e30f84328feb 0x2512468c0551af9 0xa2c32948ef81e2)))) (q (q (q (w 0x23fe1cb88d891eb 0x149c28a873d11b5 0x682481c127095e 0xfbc26941a185ea) (w 0xd9a49ac549124f 0x8642e04969824e 0x186422249b78c5a 0x14cc29d801c888b)) (q (w 0x12ac6c3878e9397 0x331a50cc48f13d7 0x23bc25e87d10a1a 0xfb44e348ef895e) (w 0x286447783d10832 0x13cc2ff84af0c26 0x26d4477c00b109a 0x1bb44278a2b0a86))) (q (q (w 0x20e43d8800b109a 0x210a50cc119014e 0x29c2578a1918aa 0x357c37f8304948b) (w 0x75c07a8a4507a6 0x8e425781c50b0e 0x2864421851d0662 0x26d405381190f62)) (q (w 0x29e053800b109a 0x1a8a182c61f15ad 0x361c3d24a19856a 0x7342ca848f0956) (w 0x2c13586130d72 0x236c2a186990a1a 0x1f1c08c8863024e 0xd1c00588bb1162))))) (q (q (q (w 0x19ec4d7426b814e 0xd1c45d826b148b 0x271a135c00b014e 0x240c3e34a4787de) (w 0x365c39e49038016 0x12bc25e83d30c26 0x218c19887c71206 0x2c05383470232)) (q (w 0x195c237865287a7 0x49c1e988da8e7b 0x29c1a388630f8e 0x22ec13581190016) (w 0x9ae05383470016 0x9b46af86ff040d 0x81e0eb858701ea 0x46419884af0a3a))) (q (q (w 0x1f1c13581c51176 0x8e400580a7068e 0x9ae04b8046814f 0x1ad2136c0290981) (w 0x19bc05343d38c7a 0x210c2a188ee814f 0x29c08c88390f62 0x20e43d8812711b6)) (w 0x29c42280a70232 0x11df 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14563614787),(5,66527433515093),(7,116560313417877),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(25,7674638256168252850309),(27,846777897163235461),(46,8191210140627507470471),(51,118761685573767),(59,9408663727585292918804),(68,10773348932546904498180),(69,69827176153135),(78,66800826099900788803485832),(79,5476443726140886613743508215889926),(83,54710128814497624928985140),(85,9408839390520346411162),(88,3691372576),(89,10847144917140509089798),(90,8412530502476195242009),(97,7674638251220450508936),(105,414377896640176147),(106,262469585601320996808448745492),(108,999887088206897294),(112,14942159953224739758086),(118,1153061707843379407),(126,98966516178965),(128,981897982156013608),(130,207993875794555023565875363844),(139,7305698876042572267655),(140,6752269496495165317172),(141,8523422683936004055175),(148,88859811269309687924940806),(150,490925348289396781),(151,1744450652739608897723787269685252),(162,4161232928),(171,1040433780048076967),(172,1035923583082487951),(176,999920078253432979),(181,9408839390521353044118),(182,17614218290707897049534109230584750124),(184,572024230200721468),(200,8560329700476840444040),(201,4685968447862754295870),(202,8228238735114278961292),(208,6383334645811997974663),(219,8523368653935823323305),(222,436900846203625497),(228,30225949706237499448532996),(233,1182075622925584638699248678375628351238979588),(234,140204444491966),(235,53332018872340),(236,990910679572062229),(237,9445881507354093748384),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(255,57181383196708),(258,8707908163811694452869),(259,9683608123557750417207914013746418059162408976409),(260,1026919682631049348),(263,50581561843748),(264,486439340847964181),(267,702640708921819161),(270,10846928735012546469894),(271,10847144907794660253702),(272,104465954168995),(274,2028451434957370807081445693210630),(281,8560329690579020873862),(282,1035923583082487942),(283,1035927981531652230),(285,55528894341140),(289,14905446627756328017964),(292,123315119551120691188899906),(293,1182079702824601934320332160512943456423944196),(294,12818833511),(295,8523710524),(297,50583374045252),(298,67076048461901),(299,7181500457),(300,8302030241950336262168),(309,59243748473242993550229637),(310,382851049645481989),(313,1806001728584532012),(317,123153356161076),(320,507949),(322,91813382119446),(323,102266259734690),(335,12684574821),(336,139654017630414),(338,8744747577974843482260),(345,30239925592079),(347,8188108845),(352,515036557509085332374604054664),(358,824251651749404776),(362,6789217052028509659228),(368,3959857188),(369,391858251249393671),(370,32988368936977),(375,79168125870104),(379,8302034753247149424800),(386,2150175605558665681361281499701254),(387,222109872504885),(389,4058752127206894788649),(390,105015642783906),(397,70126220825214540153864254),(400,4501446951832817950759),(401,59848580340443732211957862),(402,2251609936497372893390938420232236),(403,819734303528853558),(408,1491011),(410,7248453661),(411,855785096552431751),(425,311992929976338370547667230786),(427,69825901346907),(430,55528894382125),(433,103915929829531),(434,1071984270166646959),(435,572010484829167638),(451,851279847053607069),(463,981897982155915292),(464,1148522920622260386),(473,3579082728200118837273),(475,1116993323036344440),(478,31435871794157193961791520),(481,80273342496835),(486,887298196832829572),(487,896305396087570564),(489,1148539964663251119),(490,382851053470777349),(492,1459212463857246212),(493,1459221259950268420),(501,1026937276964839556),(506,1468220762757849094),(507,1468229558850871302),(517,1035945575865442438),(531,9445746397716005126301),(532,30225949706249592599814150),(535,38387305887874955239505973),(536,828762948294164630),(537,15053020595190753755202),(539,923326993851793540),(541,572017632325853239),(542,932334193106534532),(544,9408668240530769125396),(545,986377388634980484),(546,32947139699609123282173998),(547,119860593524899),(554,8818579617206003564698),(562,1941645),(569,88255274419400942389723140),(570,981897982156111924),(572,123152013983796),(577,1035950524204638342),(581,468400752277250055),(587,53331481591825),(618,391859901523484697),(624,122060287959175),(634,819740899793092629),(638,9371986446864738533545),(639,52232909922324),(641,423388948615282714),(643,995397782700515474),(644,9371954918370892693659),(651,1116978478018658389),(660,2028468761281885424013803822137350),(683,311992929939422362203222278210),(700,628941247698974383220416757902),(718,1576329145255452749),(721,74961702846348959168045176),(722,549700692219197857197966205078),(732,572024227046588463),(740,8301953676907440742550),(746,8781695141206178586793),(769,9371990951564951273638),(774,8523669559),(775,554003234286264358),(783,15089819494548301324294),(785,15906668716),(786,544992186539229222),(795,13503584176538181550126),(799,16040902799),(800,2576168109073350389668759342694461),(801,139654017433774),(803,1819524075560099884),(805,499952891260706848),(834,572016533283668015),(835,1148522920823586978),(837,47832917008403),(842,819701865049923605),(845,17614380564840006992585488338237374508),(850,855785096552456327),(855,1148554260395065534),(857,572014334193680422),(863,1751936540138848260),(864,8191210140627708854419),(865,1769950938648330244),(866,876636),(867,1121500773102297238),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,3984965149814021595204),(873,819754093932625941),(875,1116978477548609557),(876,3318025),(877,3350793),(878,743151119899566165),(879,3318031),(881,59243416400319521383055493),(882,2028404387190916764624879892971526),(883,3318037),(884,53332622876697),(885,1153058408905506985),(886,1148554809278136489),(887,1819512527668027438),(888,262470492037476332793191841836),(891,9408654724793481052317),(892,92369446215720),(894,3219749),(895,3252517),(896,2555846084784052486769590776905776),(898,3350821),(899,3186983),(901,3252519),(902,70126147029229947958919301),(904,3350823),(905,1769972931565568044),(906,1026875696326549525),(907,1783483730447679532),(908,1008892084881104917),(909,1819512527466643500),(910,1842030525603495980),(911,99516339634323),(912,14352044320389790793794),(913,14499618272979467206722),(914,14794766178158820032578),(915,262474118076966323544475885574),(917,38085074311363111413989420),(918,1144000075715485717),(919,9408875427564709216406),(920,98962556485665),(922,2251609940426824538008949281472556),(923,3252549),(924,3318085),(926,59380607868976),(928,3252551),(929,67623992074276),(930,3318087),(932,14942340130748496445506),(933,218259904036963),(934,14610298737421724516418),(935,1008905279020638229),(936,815233455163146264),(937,3252585),(939,91817744195637),(942,2150173130585465956269840052797468),(943,3318109),(945,1008906931979452512),(947,3318111),(948,122060220711095),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(955,1143994578694602878),(956,74961075454361527884324984),(957,963850593599782998),(959,1652879341253935148),(960,819735405523927094),(961,1035908187637710950),(962,80273342496792),(965,657604719426961424),(970,490941842641690628),(977,4665409825786960047547857780129925),(981,572010485164728345),(987,1008886589873487968),(994,14610298722576773791788),(997,118210789040223),(1003,810728206269186100),(1010,468430991934283783),(1013,262470492037476332793191866412),(1015,136351858475049),(1017,9445746396616023736480),(1018,572024230133956655),(1019,8523224517305122979973),(1020,3984965149811403989012),(1022,3837377668281373466665),(1023,53330340872217),(1025,53332018634772),(1028,1040449722765156487),(1030,1148554259455467710),(1032,122604070322279),(1034,391843405828792327),(1035,123709958054038),(1037,1013406683718885509),(1042,2150098844208105591415719610859524),(1049,1026919677798555669),(1054,2150098844208105591415721020260358),(1061,468430992672546863),(1064,60480119504937),(1065,1117012568181407864),(1072,279256165937225769),(1076,29140279623709),(1078,57181383336013),(1080,32989040254996),(1082,17282012711237326575327518455906025508),(1084,1035926878865449012),(1086,140203236507823),(1087,4161011729),(1088,1026919679208005684),(1090,1116972980930379896),(1092,1144039658134380649),(1098,53332018634781),(1105,2150158272886700134584116373004294),(1111,3691421716),(1116,262474118076930293647676858374),(1120,119989023840511190087385094),(1124,9408875427564239454358),(1126,6107603004),(1128,30830486412040402689474564),(1129,1035927977974374454),(1130,828761848849604741),(1131,6936804533563372576901),(1132,8523595838),(1133,51682885672982),(1134,6778691661),(1135,69825297276990),(1136,4564057206446336809721012212007047),(1137,8523332619641111781512),(1138,123709488226454),(1139,382838957232504857),(1140,382838957366747161),(1141,140202229817551),(1142,382835107532316694),(1143,564551738941190294206700757044),(1144,391843406298685460),(1145,69827176489022),(1146,495455339618344997),(1147,69825297047574),(1148,1013430876867526816),(1149,51682885394454),(1150,34088551882774),(1151,8523595823),(1152,6936791011218812985484),(1154,29140413816857),(1155,495453140528439366),(1156,977380083239649332),(1157,119305065463832),(1158,12950091770787864870978),(1159,9445881507353825247377),(1160,7969804170247281492020),(1161,1013408883010084885),(1162,1153058408301527209),(1163,140200082071702),(1164,1044962120432017577),(1165,1040457422433869993),(1166,127558852731046),(1167,127008090284182),(1168,123709555400854),(1169,69825901371479),(1170,140202229817479),(1171,463922444504784918),(1172,5922721126019523290836145675747332),(1173,1148541614467235975),(1174,1013431976379072662),(1175,8412724170455587283040),(1176,990910679573176468),(1177,30240126828564),(1178,463924093772226582),(1179,968383332164452484),(1180,14315123785353289572356),(1181,1026920778719633462),(1182,1121523315238346888),(1183,118761685434503),(1184,125352446599192),(1185,15301713944),(1186,47834460618772),(1187,69825498669118),(1188,382843355748802580),(1189,1026937271394050132),(1190,1040432681274646678),(1191,572010484828921878),(1192,101166009729078),(1193,6778748981),(1194,69825498357789),(1195,972894631258988692),(1196,4026867744),(1197,3557179428),(1198,3691421732),(1199,55529028624425),(1200,8523579452),(1201,69822679760934),(1202,454896551270432809),(1203,45633759518740),(1204,4685909891720541560857),(1205,17614360195764021198591594200123359236),(1206,1044962120432017543),(1207,32989040255012),(1208,262473514794756239832709087236),(1209,57181383131172),(1210,572010484829143110),(1211,69822679744544),(1212,4058752127206357917734),(1213,34088551882790),(1214,62871706505693199774892168),(1215,76774980719648480066453646),(1216,55531847458869),(1217,1121527164670107745),(1218,3837377660034230853670),(1219,8187977757),(1220,8523710556),(1221,69822679785510),(1222,54431530385428),(1223,17614319690372888063741565640026431525),(1224,140754603065559),(1225,46732935602201),(1226,53332622934041),(1227,125356540272694),(1228,144295842390971137499199861702962712723460),(1229,136903559659604),(1230,3557163040),(1231,6494042131851214160008),(1232,7248240693),(1233,999469),(1234,8187715629),(1235,572024227046588465),(1236,120411020517526),(1237,53329871052825),(1238,53332622442513),(1239,8188108892),(1240,69825767153749),(1241,810733700538114069),(1242,136901278072884),(1243,468430992672481327),(1244,8523579445),(1245,1787965337157812228),(1246,139654687866980),(1247,53327991832584),(1248,8191210155471317213334),(1249,572010484829167686),(1250,67623656407062),(1251,391858252256043033),(1252,391835709247488007),(1253,1013431426018943123),(1254,382836208453320729),(1255,67623992074260),(1256,50583239565337),(1257,6641584521856076283929),(1258,53332018634777),(1259,59379802611732),(1260,7248511027),(1261,486445941139210300),(1262,6174695484),(1263,53332018757692),(1264,140203706007647),(1265,122060556427421),(1266,140202498285725),(1267,382835108740366361),(1268,104466222637213),(1269,68009788903053015204364340),(1270,884795),(1271,53327991848968),(1272,572010484829167645),(1273,7342659925882056720471),(1274,140203706269879),(1275,8117414157133615890579),(1276,122602056810528),(1277,53332622876704),(1278,140203706245310),(1279,136903559774294),(1280,247720521641435143),(1281,1013431976379195575),(1282,30240126844950),(1283,6174507059),(1284,391851654179504150),(1285,47833453846550),(1286,136903425556564),(1287,391851654179504153),(1288,8188166197),(1289,1157562006184059030),(1290,238708374114467845),(1291,50581561843732),(1292,572024227046481959),(1293,117110270566547),(1294,8117553784115428565140),(1295,436896998315434013),(1296,46732801359901),(1297,67626274054214),(1298,4026794001),(1299,53332488224785),(1300,69827176415279),(1301,8523595831),(1302,69825498636343),(1303,140204444598497),(1304,139654687866964),(1305,69826371133527),(1306,47834460635158),(1307,544992186538844167),(1308,3221463065),(1309,1008859098793828405),(1310,486445941139071012),(1311,12080873533),(1312,495453140528291910),(1313,4058752127208035762198),(1314,8523653212),(1315,3800421137437027655705),(1316,47834460299289),(1317,7674638264415596716168),(1318,69827176489054),(1319,46734747344916),(1320,66497856833787026402869393),(1321,9187334333802767368244),(1322,67077592121421),(1323,1013430327178879174),(1324,972895730301067411),(1325,140754602959038),(1326,495453140528439334),(1327,69824693108765),(1328,109413756493959),(1330,5192853998655932791576339200704668),(1331,69825901404198),(1333,31435797989182994966487072),(1334,1071984270166646953),(1335,98531291680769657035685929),(1336,9445746396616225038496),(1337,9445746394417134698656),(1338,77379554476576516559077533),(1339,8188108860),(1340,7248511029),(1341,8781474434586324025489),(1342,127558852329543),(1343,127005942538415),(1344,1013431976379195542),(1345,1035944471051493460),(1346,127558852092039),(1347,9408852906269715513494),(1348,828762946817564807),(1349,1040432681274491015),(1351,8191210148874247389329),(1352,936845490254913671),(1353,59379332644893),(1354,131403989049519),(1356,8560329700476370092167),(1357,1148541614534877334),(1358,572016533284118576),(1359,140202632265839),(1361,9408668240540165488790),(1363,6493974569610130817159),(1364,1071978770998018193),(1365,14497276039),(1366,46734747541533),(1367,8523726910),(1368,100066027610166),(1369,140754602934335),(1371,60480052568102),(1372,9445881505701738938530),(1373,55529364168745),(1374,69825297080375),(1375,1747442840008957956),(1377,4624934140076169162931527503552660),(1378,486445941139406884),(1379,262468981064678267941168398340),(1380,53332488593440),(1381,144296838723706290810587421937615168020501),(1382,753723),(1384,752158315597078564),(1385,14647012062339038109700),(1386,572013784303329321),(1387,15053020599039849799746),(1388,64079746868077093224218708),(1389,495453140394049613),(1390,468429892288651341),(1391,25994340335139282386731012),(1392,69825968529475),(1394,7181500464),(1395,1040435979876753577),(1396,118207835963539),(1397,118209647976595),(1399,6174498845),(1401,8043748802220791185540),(1402,34088551653395),(1403,136354743525417),(1404,572010485097603104),(1405,468396903785209861),(1406,4501460462632102674469),(1407,391851654649405465),(1410,53332018831392),(1411,468430992672219143),(1412,1117010915222388856),(1413,140202229817542),(1414,69825901404230),(1415,53332488609824),(1417,69822679752751),(1418,252559716987521837668862312452),(1419,7674638256169058181253),(1421,9445881505702342918306),(1422,7181500496),(1423,463918595878076423),(1425,76774722469722402436710526),(1426,66527232278596),(1427,15301673027),(1428,53332018855968),(1429,876604),(1430,8523653180),(1431,69827176046639),(1432,468429893093990436),(1434,8523702334),(1435,3984965149810598518789),(1436,184661330094096391),(1437,127008492945623),(1438,25390246427772384673071110),(1439,122060220833942),(1440,140754602934455),(1441,58830852235300),(1442,7969930297429825036421),(1443,468400752277233669),(1444,2150098843603716468584700197396484),(1445,30239858483222),(1448,57181383303245),(1449,486445941139406916),(1450,5704917069),(1451,468430992873758767),(1452,382828510462550021),(1453,486445941273698340),(1454,262473817100029646078455365636),(1455,123709689569415),(1456,3837386691975785865248),(1457,1837514832556367876),(1458,11953976598556760907780),(1459,486445941273698372),(1460,468429892825489444),(1461,8523702366),(1462,8523595835),(1463,3431436709216217350150),(1464,1013429776952729733),(1465,9445746397716004733073),(1466,15053034108739421585474),(1467,572024229395554336),(1468,57181383041069),(1469,8523309088),(1471,1004420926618452022),(1472,207994783005536658841307095046),(1473,7181320242),(1474,1026940575633997924),(1475,1148554259455525054),(1476,3837377657284981891077),(1477,127008023158934),(1478,118210252169382),(1479,972895727079120967),(1480,1035953266741813289),(1481,972895723387936791),(1483,572024229395554366),(1484,58830852235332),(1485,69826370846779),(1486,8412683654554367066212),(1487,104465886789671),(1488,9408911456361258516642),(1489,1116968032187777040),(1491,1819512527466668073),(1492,69822209974304),(1493,981902380337037398),(1494,118761685704839),(1496,50583642480708),(1497,127008492937429),(1498,122408425186410819356295234),(1499,119688342092277903713206338),(1500,1004420928631717972),(1502,140202162454711),(1503,57181383295024),(1504,6510329885),(1505,122060219670551),(1507,468429893093990468),(1508,959366236432547868),(1509,53332153114644),(1510,3984965149814424215629),(1511,8560262142083711697029),(1512,1044953874564259973),(1513,7248511067),(1514,368672),(1515,14497276111),(1516,70126110225840184721735812),(1517,120411020517574),(1518,1044953874766020741),(1519,70126110225840185393381574),(1520,1153061707776245966),(1521,999917878961954951),(1522,8523726942),(1523,46734747344921),(1524,114905475416096),(1525,3837386693622704234528),(1527,1468220762757849127),(1528,56628540227631),(1529,463901001544548359),(1530,144296838723706290810476723457673614475268),(1531,140754602959031),(1533,53330475130905),(1534,1148538315999994054),(1535,8412683654553561759844),(1537,454914145603756037),(1538,544994935452770340),(1540,9445746397715736682656),(1541,1153045214162182304),(1542,8523669598),(1543,60480119676976),(1544,59380607868999),(1545,57181383196732),(1546,1044961020786016365),(1547,57181383196725),(1548,1026913082138239016),(1549,486445940870610961),(1550,69825901346878),(1551,29140078370836),(1553,824251100920053800),(1554,1012666085185398941849200246788),(1555,8486358059002946240680),(1557,9187523510828929777860),(1558,10773389486384832880644),(1559,743153319124181084),(1560,1035925232349929606),(1562,59380540940324),(1563,53332421566496),(1564,6174384160),(1565,382836208453361669),(1566,5839020087),(1567,9150242661430939549736),(1568,15301812291),(1569,423386197419933718),(1570,6778429481),(1571,454893802491289620),(1572,1062977070777794597),(1573,8523522077),(1574,6510256195),(1575,238708374383042582),(1576,53327991848980),(1577,1121523315238158504),(1579,981901280825409620),(1580,549493036112338997),(1581,67074706038837),(1582,572004985123282969),(1584,990910679572783237),(1585,66527702065219),(1586,8302034753247350751377),(1587,8302034753247350358161),(1588,7248248891),(1589,140203303690447),(1590,544991084745760809),(1591,69825498636355),(1592,302089409440617830573041729582),(1593,100616455241791),(1594,14295007299),(1596,6510067729),(1598,70126220762173494038659208),(1599,140202833797270),(1600,1062977070777933988),(1601,4161241129),(1602,4538367472025710657597),(1603,1076417492459208774),(1604,4161183776),(1605,53332488618009),(1606,57180980633648),(1607,140200014823574),(1608,468429893160902701),(1609,53330340872209),(1610,8188108853),(1611,69827176546359),(1612,122060220711047),(1613,572024229798355023),(1614,9445746397716005191837),(1615,69822679760918),(1616,69822679785494),(1617,391847256133115929),(1618,3221487645),(1619,53332622385169),(1620,34088887230489),(1621,15101255815),(1622,8302034753247350726816),(1623,123314344747336099095494722),(1624,1031445275444158612),(1625,32988570296337),(1626,15944596504596),(1627,8302025743848535875744),(1628,139654017433777),(1629,69823015346224),(1630,5704802357),(1631,140202632208495),(1632,140200082071718),(1633,8523653173),(1635,8302034753247350751389),(1636,8302034751047790600349),(1638,4021858607171692167176),(1640,2576128490155799620174094440783916),(1641,727940178971584252433408524294),(1642,1153058408301519017),(1643,1992356458997481521156),(1644,15089819494550180372486),(1645,119860593524760),(1647,423386197889835033),(1650,8560068465856640852101),(1651,1040457421293019305),(1652,50581092057133),(1653,391858251249369095),(1654,1468229559052197894),(1655,454892702778163205),(1656,14832099388),(1657,968375087236718727),(1658,9445746396616224669841),(1659,47833453633555),(1660,3837386668333064380454),(1661,391843405828882440),(1662,423386199231766547),(1663,8302003224201131196573),(1664,311992929976338370547801489474),(1667,17614299395585093018868970260237697028),(1668,47832447107091),(1669,13503584176538181550119),(1672,3837386668332997222408),(1674,7010555477762455486575),(1675,981897982155816976),(1678,1787984032748314628),(1680,122060287959187),(1681,123709555400851),(1682,1040455223679320279),(1683,69826371084375),(1684,572017629976780822),(1685,3689691126247949647876),(1686,2576128491667288936085707345477676),(1687,382838957635182617),(1689,53332622811168),(1690,6107603012),(1691,117662039179350),(1692,130857387729111),(1693,262463237744553761983627837444),(1694,1071983720276615337),(1697,19948751844240868136501252),(1698,2028404386586195586886435954900998),(1699,262460819745340580137078677510),(1700,572010485164728352),(1701,1008926177124515936),(1702,262470492037476332790507159556),(1703,14905446626106859135008),(1704,4058752127205888016406),(1705,999917878961954963),(1706,954848886466486293),(1707,572024230133956687),(1708,32644834507263269157642261),(1709,4160954385),(1710,163423802254450953630540414980),(1711,119687567288493311217205314),(1712,46733271146525),(1714,8117540287063663362181),(1716,262474119257666047147430658054),(1717,8523669566),(1718,7305658333200229924999),(1719,382835107062530056),(1720,8560262142083107987601),(1721,468429889603969032),(1722,15053020599040118112288),(1724,15952663001182005323420496666931806212),(1725,1071984270166507591),(1726,30830486412040401280090116),(1729,423386199232012307),(1731,59380607877137),(1733,108307734503444),(1734,76774980796214072717869191),(1735,572010482681380889),(1736,3837377684775725506565),(1739,7248535643),(1742,6125021676485269176348),(1744,8523726907),(1745,14610298739071461736514),(1746,441403896880578610),(1748,855784546662424742),(1749,15089828501747556081668),(1750,4161183792),(1751,69825901404208),(1752,32039854985043497655443502),(1753,104465954168871),(1754,59380607877161),(1755,100616454529047),(1756,876597),(1757,53330475089945),(1758,97318457409577),(1760,1319612968828518444),(1761,262460819671553603842240454660),(1762,7248502869),(1763,2150175605558518084890695901233196),(1764,17613609726801645310645872814238875652),(1765,69826303893566),(1766,855784546662424726),(1767,2150158270771006118243477641109550),(1768,123314344729317302069723202),(1769,77077507516117049029140630),(1770,2150079032935904588249800676261892),(1771,69825297244231),(1772,3837233542096905895941),(1773,69824827506767),(1776,3837206520499544596516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240e1ca81d5109d 0x2c426866711dd 0x298e28e88ef814e 0x81e25781c5040d) (w 0x81c00589b51099 0x8e43d88a630662 0x29e4778119014e 0x168a08cc3f30b89)) (q (w 0x159442942078a76 0x16ac50845a38ab6 0x16e2477c949062e 0x325405345b9872e) (w 0x29a647387c694c7 0x29c1bc8a630cba 0x12ec1894a8d8016 0x284254bcc1714f2))) (q (q (w 0x2a961bc8aa1939e 0x2b060538ab581ee 0x2a360058a8d1175 0x1f22567c2db0d09) (w 0x184c531867b1582 0x330c0534a638d6e 0x246453f860295c7 0xe344794aed8456)) (q (w 0x2c0631385d095e3 0x2972493c551124d 0x297619e86290416 0x102a531ca631519) (w 0x2144b8841f08d2 0x4cc09c87710042 0x284c4a483d110e6 0x13cc57688b5049a)))) (q (q (q (w 0x145429384c70bfe 0x1c541bc87bf13a2 0x1c5605386b7117a 0x216c17d88330625) (w 0x29c1bc83090e2a 0x216c62e87be8e2b 0x298c45e8715068a 0x1c5654686b7014e)) (q (w 0x16d2419c6990d71 0x21ce2fe820107ce 0x2c5608611076e 0x641ef841c9427) (w 0x221461f80610152 0x102c43e85a480c3 0x10742e484870c42 0x3404283e710e6))) (q (q (w 0x17f440c823900c2 0x6bc0ad815f0366 0x1862b481cd0752 0x127c054c4a510a5) (w 0x7340d7815f00c2 0x1ae450983a90ad2 0x1f1c4e8852b0fce 0x29c0058715098e)) (q (w 0xbec1bc8a6880c3 0x2c03080a710c6 0x102e018894880c3 0xbec1ca812b0dc9) (w 0xde418480eb0da6 0x132c2df44878662 0x18433387148da7 0xc442d58a7880c3))))) (q (q (q (q (w 0xbec28e837913be 0xcb423888d08e2b 0x234625784d111b6 0x2342509c0610d79) (w 0x26040534a6385f6 0x2a3628e89b894d3 0x2b02576c1c7144d 0x2bc419d4ac18c26)) (q (w 0x22cc4a6867b1156 0x273c53b4af1868a 0x2c0e4748858939f 0x1844548ac10f79) (w 0x1c5638a87b280c3 0x1844ea8a690f7d 0x29841e74061814e 0x284c333806094c3))) (q (q (w 0x98415e823680c3 0xfcc294423784ca 0x3ac17d851d0472 0x3ac5314a13814e) (w 0x14741bc8a1701fe 0x12bc50984d094c7 0x29c28e8379142e 0x14a609585289427)) (q (w 0x3ac17d82391426 0x29c28e8379142e 0x149c28a86f09427 0x289e0e18a2694d3) (w 0x298a4e0c3a31381 0x2c3e345298a52 0x2c463088a1094c7 0xedc66188bb10e6)))) (q (q (q (w 0x19ec08e8ca110c6 0xcfa58cc00b014e 0x8ac27e8b21874a 0x82c08c89ba9667) (w 0x934493833f1b46 0xbfc59988c30c52 0x220c18b83130816 0x29c4e880f706f2)) (q (w 0x46600588bb119e 0xc4c33086d31499 0x46459988c30c52 0x233c33d80f706f2) (w 0x46600588bb014e 0x330c08c88e910c5 0xde400588cf1632 0xea44314119814e))) (q (q (w 0x12944f288528da7 0x15a40e68595093e 0x2744286852b0fce 0x298c03088b10232) (w 0x298c4ea80a70016 0xd143754119814e 0x336a493c11900c2 0x2b8c2434a638a76)) (q (w 0x8e43e487b31942 0x29c3d988af014e 0x164c2528258890f 0x15a40e68c0b0b2e) (w 0x1ea42bd800b1216 0x29c03084af155a 0x327212cc927090e 0x199c42d44878ad2)))))) (q (q (q (q (q (w 0x46456088e915c7 0x96449380a706f2 0x4742a188da84b3 0x249e1d489170d62) (w 0x24544858a8d0f92 0xd1403080a70016 0x92447d4ac18232 0x4743b18021184a)) (q (w 0x19ec33282ff15e2 0x275443784af1166 0xd14493859b014e 0xc32124c0610232) (w 0xd144a6876303f2 0xce42098c7d100e 0x924455822b1232 0xd1403085ff122a))) (q (q (w 0x22a405389d50232 0x46433380a713aa 0x1ef2030c2591582 0x1f02124c0a70e2a) (w 0x4643de8ae31426 0x14a238ac2490662 0x2b8c17d8a1701d6 0x1c542db87bd0a3a)) (q (w 0xcc408c82390492 0x2c0a08cc0a706f2 0x29c1bc811913aa 0x972030c06104b2) (w 0x98a08cc1dd03be 0x92611589190826 0x2c0212cc21b1a75 0x126c32a426387da)))) (q (q (q (w 0x1c566e081f28a53 0x23b2493c6fd0da9 0x12442c44a13838a 0x2b8e1788c1a9583) (w 0xc5a121c38f0485 0xc5a112c949044a 0xbec5104af1804e 0x2c0e1a2894c9603)) (q (w 0x2c7a58cc1271425 0x13cc42c4b1f8256 0x2d3e03185d2969b 0x2df641585eb1151) (w 0x22a25cac5ed1831 0x18ec2e74ba58bce 0x2eee2f587be975f 0x207a5e2c5ed0f5d))) (q (q (w 0x17b44174bed8bda 0x180e30185d297f3 0x23a2600c3fb0ba1 0x22d2044c9cd0112) (w 0x55c5d74c078bc2 0x26c4294157850e 0x2ebe0c4818d02be 0x1f725adc5df16b5)) (q (w 0x82c1314c0b8372 0xe8e1d1868684c7 0x1bba343c4a10181 0x1bc0a74c198d96) (w 0x2c861178b209843 0x1bba612c69f0ca9 0x18ec1b24c2985b6 0x1cd631587349867))))) (q (q (q (q (w 0xc4261fc09508cd 0x13a46924c5583c6 0x25361a0894c98bf 0x2aa5b7c45116dd) (w 0x17b412b40ab8aee 0x31ee0e68cfe98ef 0x3442563c3c9158d 0x1ed46ae4c9d8bca)) (q (w 0x332e1e38d7c998b 0x25c2214c3c70851 0xf1c6b44971878a 0x9262fc8248999f) (w 0x1cd2222c6050889 0x86467c47358c0e 0x4a6002812899bb 0x2342670cac71a0d))) (q (q (w 0xf1c6bc48d1987a 0x10a6027842899c7 0x35820d0c1cb0341 0x179c16a4cf98706) (w 0x33fe2ed806085ab 0x22f2681c3450f65 0x27040ab4d058bf6 0x1744240864282af)) (q (w 0x8b403481170842 0x18a466541178806 0x2a3c2d244818c5e 0x28c0d84a8f861a) (w 0x129424f80129a0f 0x15dc31c8aa89a1b 0x34462f182409a1f 0x6ba3bfc77f0c6d)))) (q (q (q (w 0x79c18a4d1382be 0x346e2b28c089a33 0x347e0df81c50f51 0x349603a81c1029d) (w 0xf4e2bb83ab07a5 0x24c343c0a50d0d 0x1ebc07887ce9a63 0x350625185949a7f)) (q (w 0x343a479c60f11e5 0xb6c38e4d0f87f6 0x17744174d5d85ce 0x22aa5c8cb91105a) (w 0x1f026b0c82b0bca 0x1eba6b1c7af0bca 0x17b44154bbb9776 0x35a62f688309acf))) (q (q (w 0x231265bc49f196d 0x211a6bbc8bd0bba 0x22aa6bcc8450bba 0x29f44ba492f925e) (w 0xbec17186e494fb 0x17743e04d7d872a 0x7040a54d7f8f7e 0x301e2f38c069b03)) (q (w 0x361611583a10671 0x2a6c4c5e71015 0xb2c27e4d938bce 0x36662f088469b2b) (w 0x1f026cdc5e11155 0x4746504d9f8bc2 0x36fe32383be9b4f 0x16426eec125099d))))))) (q (q (q (q (q (q (w 0x1f46b64ddf8946 0x378e11884030272 0x1ad2020c0410989 0x77c19e4de58c72) (w 0x2ea61698ba89bcf 0x30a61dd8c29077d 0x17ac3fc4de98c8e 0x33d62778cf49bd7)) (q (w 0x302218cde70861 0x65e0af819716e2 0x159c6f6c0a50365 0x6cc23e80c69bdf) (w 0x19b44544df1814a 0xa4c14586569be7 0x37de33687be9beb 0xb6c3954df983d2))) (q (q (w 0x37f615f82869bf7 0xeea6ffc66910a9 0x36de0dc8cb51b6e 0x36da700c2e70c8d) (w 0x27cc2e84db786ee 0x237c350838d0c4e 0x237e2a58a7d0cb6 0x65a4f9cd951a79)) (q (w 0x1c6a0cbc08d039a 0xf021bdc36d06f6 0x16c253ec3bb1c02 0x99c37745b18052) (w 0x45a53ecde914fa 0x45e2fc813900fe 0x2bfa69ec2fd0625 0x49c69486271af6)))) (q (q (q (w 0x108a142c127050a 0x13bc1f18d7b8956 0x12dc5c1871287c7 0xd4410f8b150e12) (w 0xac401388150522 0x328c1968cfb10e2 0xc7c19882fb1266 0x4243eb4d95824e)) (q (w 0x27de08489f69bd3 0xdd418b828b0781 0xcb402a84d29c03 0x13bc6584e038256) (w 0x38160e08a249963 0x7141dd4e078f2e 0x30860928c209c13 0x74e0f481e303a5))) (q (q (w 0xf041dd8391174d 0xcc417d81d29c17 0x58400e41d3863e 0xfc01c80c09c1b) (w 0xfe25a84ce8073 0x1b840814e0f8a9e 0x360a708c7b50d7e 0x12dc2674d83896e)) (q (w 0x25ea66bce1119ae 0x1e32709c39b041a 0x30270ac2ed05e2 0x11fc00c4e178142) (w 0x37c262445988b2 0x1ff40ec83169c33 0xbec10a832c83b3 0x6ac28481b28ffb))))) (q (q (q (q (w 0x21c2284c0a31be2 0x35c08a4df181de 0x387615a86f09c37 0x162a70fc37b1a9d) (w 0xb4c1df4e218a46 0x272169ce1f0726 0x360c708409d814a 0x388e05281b09c3f)) (q (w 0x3542359c2150d65 0xae43954e25842a 0xeec17382429c4f 0x12547104e298782) (w 0x2c5c548876e9c43 0x1cc6d54a918396 0x38ae0398a14962f 0x38b631583ef120d))) (q (q (w 0x333a717cb6b1195 0x38c626684cf00a6 0x38ce25384a10201 0x38d62a285130b0d) (w 0x16242c3851315ad 0x38a4058837a8a27 0xdec7144e378e92 0x38e61c7871286f7)) (q (w 0x38ee07980e30d9d 0x16fa71ec7450e1d 0x16c2264c65f0992 0x16ca2d8ca1503de) (w 0x36da71fc0270052 0x21ec3644db781de 0x4940f986fb0d7e 0xc5c15682fd05fe)))) (q (q (q (w 0xeec189814b1c02 0x21ee1bb80ef0782 0x21ec578caf102a1 0x212a43dc37701de) (w 0x4e419f4e418cc2 0x34a434e83209c87 0x4941f984d28643 0x33f625b8cfc8d3b)) (q (w 0x6e465a80e106f5 0xdee0e88c6681c3 0x290a43dc1b910f5 0x134a722c12507e6) (w 0x49c57f8a430d3e 0x290e1ca82848d3f 0x36a2721c2311c85 0x3347084da98456))) (q (q (w 0x1c4c1b583109c23 0x87c58a870903de 0x1a2c195812b06ba 0x136210fc2fb12f6) (w 0x39262b08e4789d2 0x35a42f3891b116d 0xffc2fc85d29ad3 0x138c35585d09c97)) (q (w 0x3dc33488928d57 0x393633588490f86 0x393e30285e90ff1 0x20c47278667116d) (w 0x224a727c85f1606 0x4f47274e5193aa 0x19ac4244e4f90be 0x39364508e4d1c9e)))))) (q (q (q (q (q (w 0x35a412b891b1061 0x22fc72688c7116e 0x6da6b4c85f1142 0x2c7424783ff09d2) (w 0x6de5cc83d1117e 0x1e841ff808711c5 0x22b458e848f0936 0x20c45cc83d1036e)) (q (w 0x22fc6b488a104ae 0x39342f388c6836f 0x6de0db8d69117e 0x1a4a12bc13d10bd) (w 0x19a47284b1d8a3a 0x22845de885e9ad3 0x35a44244e4d9196 0x31dc10e4e4f8686))) (q (q (w 0x1541fa87470e22 0x10b42f085bf0b82 0x231c304860704de 0x39340db885f1c9e) (w 0x13a445641b78f86 0x136210ec8ad1536 0x95c10e426f89ca 0x6de46588a1036e)) (q (w 0x13a410ec13d09b9 0x22fa12bc85f1142 0xcfc11582cd0bc2 0x1a8c1c68c771062) (w 0x6dc303860b027a 0x95a166c85f1142 0xcea12bc8a10ac6 0x182c351838d027a)))) (q (q (q (w 0x31dc418442d8c0e 0x231c450842d0682 0x259c25f442d8cd6 0xb346b488c68c13) (w 0x95c456842d1092 0x6de42f81b70f86 0x372212bc5f50b99 0x14c42c842cd841a)) (q (w 0x159c6ef442d8aba 0x184c2f4865292cf 0xb34569832c9ad3 0x372617d80e301e6) (w 0x89633182ff0449 0xeb26efc1cf16e5 0xfe426c43ad8596 0x393e2af84e91c9b))) (q (q (w 0x3026274855f1811 0xf32729c53513c9 0x37c272ac13f026e 0x940a54e578706) (w 0xfcc5074025829e 0xdbc69643f38436 0x125c2194e5986fa 0xb6438e8cdf0a92)) (q (w 0xeec1df837d06de 0x2b3438b42d9986e 0x28fc1e04cdf9872 0x5440258b5c9cb7) (w 0x31525aecc030296 0x387c66b4c558702 0x34cc288843299af 0x19ec5bb854b0f56))))) (q (q (q (q (w 0x1c743898729073a 0xa4563439d838a 0x54426184bf0096 0x13c2e147298296) (w 0x28de51b814f009a 0x34ea5a5cb4b077d 0x940a78301009a 0x2bd45a5832b065e)) (q (w 0x39761e784d89c3f 0x147472fc6710ee5 0x2b6e24a8ada9cc3 0x199c731cc45111d) (w 0x19fc33e84449ccb 0x39a635b8bf69ccf 0x31f61a285f718f9 0x78432e8b110b69))) (q (q (w 0x2c461bc83170626 0x15c62b8856b08e9 0x175a735c533088d 0x199c40545d783be) (w 0x33262548cc89cdb 0x154a735c53b1cd5 0xbb46b4490d921a 0x175e1ff85d69cdf)) (q (w 0x39c6262850d0d2d 0x2a739c61316cd 0x16ac7384e758bc2 0xde46414e7187a2) (w 0x32b629d8cac9cef 0xbec07580ff025d 0x230607588c0825f 0x29c273cc4b3097d)))) (q (q (q (w 0x2e343c04a718a6e 0x5c008801b072a 0x16fa73dc38d03be 0x2d8a5f7c5c117de) (w 0x31a428e85210e3a 0xab4173802f0d2e 0x71470483c113b6 0x22142f387ad1026)) (q (w 0x184c00b801b0022 0x1b240e280b096c7 0x19fc1a086fb0f02 0xa4434787ed03e2) (w 0x2c07a8b31016a 0xc7433888010a3a 0x7743f88b6306d2 0x167c3d680df1026))) (q (q (w 0x6c00888850bce 0x133a5b1c613002e 0x20146d58e7d9abe 0xf64273873b0e6e) (w 0x14841e8865f098a 0x2b142d985af0a1a 0x443b988130ff6 0x39f22d9c0170036)) (q (w 0xf644028737024a 0x196c2908b6f09ce 0x276c53b86971ce2 0x38c3b985b3061e) (w 0x184c5b180f701e6 0x221440987fb0bce 0x37c00b801b0022 0x14445e9430f8f5a)))))))) (q (q (q (q (q (q (q (w 0x2d8e33687728b67 0x5c008801b01ee 0x2dbc33787f096df 0xc3e3d6830f1016) (w 0x1f5c33689d51001 0x5c00d80110cde 0xe725b7c7ad1016 0x35a41b7837d0572)) (q (w 0xbb44ac88f1077e 0x1fe43f880b5038a 0x167c40987fb0ede 0x2dbc2f386130f5a) (w 0x6c0088885061e 0xd044a84bd3802e 0x5c008801b0f02 0x1f5c1c68bfa9cff))) (q (q (w 0x47c3c08e7f067e 0x12c71f8ae31a86 0x7140a58151023a 0x184c3d687fb03be) (w 0x22141878b6f0bce 0x8e400b801b0022 0x21c17c430f97a6 0x33ba08cc2610232)) (q (w 0x46217cc1ef147a 0x9f40ef81dd04ee 0xde433587f08233 0x27543348772947b) (w 0x17fc08c83470fae 0x71418789590fda 0x28f400d80170022 0x121a08cc7ad061e)))) (q (q (q (w 0x176c54e430f8a1a 0x264c5fb8780947b 0x207435b86691002 0x201c33587d71986) (w 0x4400d87ad0232 0x190a54ece6d002e 0x9f42eb83ff1c92 0x14c42c9427d9c9e)) (q (w 0x2dbe3378d888baf 0x2dbe5b7800b1cbd 0x4400d80f11cbd 0x27745274bd3802e) (w 0x19c440089dd8a56 0x7c3d6837f17a6 0x293e00b801b0022 0x73465b8cad088d))) (q (q (w 0x77c09e8c8e97a7 0x13a44f28bd297ef 0x19ec286881d0ac2 0x1dc43098a770d2e) (w 0x293c08c88070cde 0x2f4e00b801b0022 0x323438e876b0aa5 0x19ec46c808b09fe)) (q (w 0x204c1d88bf7103a 0xdf41b784c70232 0x11bc19283be99df 0x36d41a58d6919de) (w 0x204c3fd823905da 0x14541be836f10da 0xc9654e861313ae 0x48c08f8e3f1a75))))) (q (q (q (q (w 0x1fec0a581510162 0x123c47c4cef9026 0x33bc0da83b50cae 0xdf41b78119100e) (w 0x33be30989d70a1a 0x1fb467783410f01 0x5c008801b064a 0x39ac4f28446864b)) (q (w 0x13a45eb881d195a 0x7342b184bb1312 0x2d9c13e880e9b13 0x293c08c88071b12) (w 0x6c3b883250c26 0x254213ec0170022 0x37c6778781027a 0xda40ee827d063a))) (q (q (w 0x5c00d80110ee2 0x7764008bd30cde 0x17b44078e4b0fd9 0x2a7444281df0bc2) (w 0x9f600b801b0022 0x1eb413e867103b9 0xe544d38cba83bb 0x2dbc402427d8cf6)) (q (w 0x4454e888503ba 0x111a0eec0170036 0x14e46f7818d012a 0x1dcc3e68e53039a) (w 0x395c40e838d01be 0x3174651887111d2 0xde426387810282 0x506008801b002e)))) (q (q (q (w 0x394c22384a305ed 0x2540c4833f0336 0x1f3429c81d1031a 0x1e2c0a081df1b6e) (w 0x9dc1c583791c0a 0x1eb408c88070506 0x6c00881dd0fae 0x18641a9419b802e)) (q (w 0x1a4c34884d109f2 0x1fec32e866311f6 0xcfc08e86991026 0x38143c581410752) (w 0xa0c13b838b06f2 0x201c00881dd0fae 0x1eb400d81df0232 0x66c3b94325802e))) (q (q (w 0xc9418980df01ee 0x38143c581410752 0xa0c13b838b06f2 0x440ee87d70f5a) (w 0x46440380170036 0x12d42a78ddc8283 0x3bc071852f0d96 0x66e3af80f301ee)) (q (w 0x73c28686b919e9 0x2584702878b100e 0xde408c8141103a 0x2a740ee87d70f5a) (w 0x9de00b801b0022 0x2c2a1864517c9 0x143413b88011bbe 0x1ae433d89610d22)))))) (q (q (q (q (q (w 0x38143c58141103a 0x46440387ad06f2 0x2a7444281dd0fae 0x50600b801b0022) (w 0x1e0213bc0f71b29 0x4400d887117ee 0x3dc1bc8283802e 0x7743eb88010f5a)) (q (w 0x6c00881410ef6 0x14e41bd4325802e 0xa0c3c580ef0f9a 0x201c27285611c0a) (w 0xc941bc87ad0232 0x7743eb81410ef6 0x46600d8011002e 0xd344f98d6b0f05))) (q (q (w 0x4f44a8833f1cf6 0x29dc13e880b0f02 0x1dec0ef867b06f2 0x1f5c08c881d0282) (w 0x6c0088a9d03ba 0x12ac47c4017802e 0x50609e8a8e8233 0x391a0eec4eb09b1)) (q (w 0xa0e2b18017079e 0xa0c6a581c519b5 0x5c21b843d0886 0xc961be82428507) (w 0xd4e00b83cf1c91 0x5c1e784e709bd 0x111e3378b848717 0x150c322c9fb0ee5)))) (q (q (q (w 0xa0c1e784e30716 0x10dc21e83531a96 0x1fee09e80170886 0x162c3268d9715ad) (w 0x1f5c38e8e610b0e 0xb9c1dd837906de 0xf0c3b680b1077e 0x352c3fd87810506)) (q (w 0x110c21b843d06a6 0x13b458547fb802e 0xd4c5c38017079e 0xd4e3fd8575071a) (w 0x1e0a3fdc6190d1d 0xf3c2ec85e10ba6 0x192c6a54813802e 0x138c2a185630d4e))) (q (q (w 0xefc1738e1f023a 0x110c1e1876d072a 0x5c21b843d079e 0xd4e1a987770506) (w 0x1e0400b83cf0f95 0xe2c322464b86a6 0x4f427185631a96 0x10f41e784430c96)) (q (w 0x1e041418017086e 0x10f421b8cdb06a6 0x1b2a141c0170886 0x190a1a9c0e501ea) (w 0xe2e2e985cd0592 0x111a322c5e30d65 0x15840ee44478bce 0x1ace04981848c97))))) (q (q (q (q (w 0x2d8a3e5c6671709 0x199c44285ed0016 0x10dc21e82831756 0x1dc240ec0170886) (w 0x1fe240ec81d188a 0x350a3fcc5ed0c26 0x5440a58a370242 0x152437848fb8b36)) (q (w 0x144416e82e9134f 0x289c24b86570b12 0x269a0e1c1c30936 0xabc16ec5210a22) (w 0x194432b858b0b12 0x350c07188fa85d3 0x2d9c51b85b1167a 0x125447187830b36))) (q (q (w 0x21c1e783cd091e 0x184c4d081c30f16 0xf0c1418bab0bce 0x10dc21e84430eda) (w 0x70e40e876f002e 0x70c32b8b7905d1 0x179c4d083c30eda 0x10f41418bab0c26)) (q (w 0x70e00b8443086e 0x26941c081ed0e85 0x1e140e281c285d3 0x13c427788851a96) (w 0x5c21b843d0886 0xde44e741c38972 0x70c26280df0787 0x5c1e6866d0ee2)))) (q (q (q (w 0x19b44a987708387 0x12b20e1c1c30a1a 0x49c66d45b1810e 0x82c3c082fb065a) (w 0x1842f088130646 0x1db45c28667110a 0x1dcc40e876f079e 0x110c14181c31756)) (q (w 0x1e0e00b843d086e 0x13cc6a589d50f09 0xc243c1859f0ce6 0x10dc22181c30ee6) (w 0x1e12339c017087a 0x1784191878104ee 0xa0c5d583cf0016 0x5c21b843d0886))) (q (q (w 0x70c3b9881d0ede 0x9de1bc8e048387 0x107c04387850f16 0x19cc0e188530bfe) (w 0xf3c1e6881d0ede 0x5c21b843d0886 0x70c33587d68387 0x111c0538e5e8647)) (q (w 0x2eac3b68323110a 0x10dc21e84430506 0xc8e0e187d7002e 0x1dca223c6b7090d) (w 0x19ac33888850016 0x10dc21e82831756 0x70c3eb80170886 0x17a43e588528387))))))) (q (q (q (q (q (q (w 0xc8c3b781c30bda 0x5c21b843d0886 0xe0c0778a168387 0xe143fa86f08647) (w 0xdce296851906e6 0x121e25a8d970999 0x1382339c55f09c1 0x2e040a8476d8ab2)) (q (w 0x129c20e4783829e 0x32343178be48f17 0x355c1b98a768f97 0xdce309867b1312) (w 0xef2409c0e30d85 0x4121dec59b1096 0xc7c198868b1946 0x8fc1458dc2903b))) (q (q (w 0xf041dd835b10ea 0x166c0018009077a 0x2d446da81f0847f 0x1b2437886890df6) (w 0x261aa80030012 0xd562cd884b17d5 0xd5400486890b5d 0x2e0c280823f1922)) (q (w 0x52c07180cf0cca 0x1e2004c59b029e 0x1400181f1124e 0x8fe00981c2819f) (w 0xd6e2528b5f003a 0x76e27986b703b5 0x2f7a280c07d1c2d 0x2592344c5f507f6)))) (q (q (q (w 0xe3c16e4875940e 0xeec2c58589055a 0x14842c542dd8782 0x106022804091f7) (w 0x142a493c2ed1a21 0x197453b416582ca 0x269e3098c3492cb 0x1dda527c73707b1)) (q (w 0x13623bbc1350276 0x2c8a2e6c5cd0912 0x2d3c1194a9d826e 0x14f429a80129617) (w 0xa5414783c09647 0x35c06d8184969f 0xe1430d869696bf 0x61c1b1818c96c7))) (q (q (w 0x2dbe1bf8cb286c7 0x8da5bcc55909b9 0x3212033c26100ce 0xaf46b64b818cb2) (w 0x142605085790a12 0xeea17bc53905ed 0x21c3c74579872a 0x2bcc1fc801297a7)) (q (w 0x2fae5e9842295e7 0xe2c21a847f0d11 0x7142c44bf784ae 0x32ce334883e990b) (w 0x29a265dc4510eb9 0xbc45b74cef8c5e 0x20e2688c7d119eb 0x2edc1ab4d898752))))) (q (q (q (q (w 0xd5e39f87410e46 0x137409d81351cb9 0x377609e8838976f 0x1f5a723c3951071) (w 0x2f8272ec13f026e 0x158426c83f907fe 0xe2a72fc4e90d6e 0xffc2fa8e619c9e)) (q (w 0x39ee5ee87d69cdb 0x2d9a73fccf10b29 0xb32740c6130bb6 0x12442ab4e838602) (w 0xd5e1ab8bee9d0b 0x2202743c15f0361 0x4d43eb4e898cda 0x105620a84c49d17))) (q (q (w 0x1cc4421850d17d1 0x14c6624be99086 0x14e26688db005e 0x127c23a85331a21) (w 0x2fa4255878f08b6 0x127c62f847497d3 0x3a3664587b09a23 0x28fc4b04e8f9086)) (q (w 0x115622a86b49d23 0xb626c4c1271b11 0x71459442d9838a 0x3a5614b8d849d27) (w 0x211274bc6131b69 0x20fc3098e998cda 0x3a362478e8c9d37 0x178474689eb1085)))) (q (q (q (w 0x2132746ce9b091e 0x20fc7468e9b8cd2 0x1e3c3098d869d1b 0x123c33684ab108a) (w 0x19a44268d878bc2 0x33c6a14e9d907e 0x28dc01882e70f06 0x30145b38e970cae)) (q (w 0x19b442286130b36 0x123c41d87b1038a 0x20fc334884d0bc2 0x10fc21c84ad015a) (w 0x3a3474e88430a4a 0x64e3148192819f 0x43c3d88cb50fa1 0x2c1c5f9443981be))) (q (q (w 0x15b42b98474895b 0x189c69c88788f07 0x13641f685be960f 0xb242e94bf38cbe) (w 0xa8432183ff0be2 0x3a361ff84e28543 0x213a74ec4ab121d 0x2343434e9f8aea)) (q (w 0xf8404c84669d43 0x5060e581409d47 0x2fa62cb8be90b25 0x2b1e07a8ac70979) (w 0x24fa752c1370679 0x370a49fc13b09ce 0x43c6f44ea79922 0x1f440dd85869bd3)))))) (q (q (q (q (q (w 0x1e0c754c50d0a7a 0x11d2755c5430f62 0x210c2af8ead8a6e 0x3a2a2afc5051d56) (w 0x58c5744e8b8276 0x157c498878282c7 0x1e0e74584dc8abf 0x3872574c55f07ca)) (q (w 0x2abc195832f0602 0x3346515854719a2 0x4f441c8a2b0a9a 0x262408e82950c3a) (w 0x143426e884512c2 0x210c57484c50cda 0xa562af88491076 0xa5428685391d21))) (q (q (w 0x142c06d8442852b 0x1384221caf307ca 0xa5426284d909ba 0x3a2a14ac55f0fe2) (w 0x157c26e84c507d2 0x33446ee4ae9852a 0x3aa44b0854d070a 0x14dc29e88430fa2)) (q (w 0x137408e8ae90a1a 0x20ec2af82950892 0x37a214ac7b11092 0x19021c2c7d1127e) (w 0x14d44f1455f8cf6 0x212441d83728c83 0x213433688451d12 0xa5614a83850cd2)))) (q (q (q (w 0xefa1c2c3951c11 0x387c1c289e3851a 0xa52574c1c5072a 0xf74221429589ce) (w 0x24fc26c8de9098a 0x33463f884e7167e 0x139c1ee8de90989 0xa5474f493f927e)) (q (w 0x38760e885909bbb 0xf4426284391c35 0x2a6c08e861313b6 0x28fc292884309ca) (w 0x3a2414a884f0fa2 0x21142868669109a 0x10e6286893f0cda 0x24fe2868ddd19a1))) (q (q (w 0x24fc3e885251085 0x110c70c814a99a3 0x6e421c87f10a1a 0x9bc3d8893f0fa2) (w 0x2a6c08e8ddd09c2 0x33442728295109e 0x110e2988eac8873 0x117622e84630b21)) (q (w 0x2e2a231c2cb0c85 0x34ea272c3e51caa 0x24fe2cd8b57146e 0x37f2409c0f31025) (w 0x315214cc3610532 0x24ca5abc9a30cba 0x285650a80f3004e 0x1f6a668c4a70a01))))) (q (q (q (q (w 0xf626eec7bb01de 0x2442334dfd8052 0x1144695409187d2 0x25b270cc4c1097e) (w 0x118c2e7496d8806 0xd94165833e9cab 0xdfc3ec4365845e 0x3aa608680469d23)) (q (w 0x3aae16d82e70e55 0x70a756c13f1515 0x2ab2757c107021a 0x2c4204eb1895e) (w 0x140a759c83f109a 0x2842281c4b10a2a 0x5c61bc867b02e2 0x40629885370201))) (q (q (w 0x29dc3188b511cb1 0x2dba74bc67b1d2e 0x311445d42eb85d6 0xab422786f096df) (w 0x2b341e083bb0d2e 0x1345044eb59872 0x38f40594a09809e 0x2c944224e3d87ee)) (q (w 0x9402a881c9d6f 0x49c57f88f1065e 0x50e0a183ba903b 0x2ce19580b30659) (w 0x1ad2563cac70985 0xa3c3484aff990e 0x214a643c37d0772 0xcba75cc5310a6e)))) (q (q (q (w 0x5740d84ebb824e 0x2fe62f08bf89d7b 0x37a2501c5631405 0x73c6f74de98222) (w 0x4660e781189bdf 0x5aa75fc4ed123d 0x10142e6416b8aee 0x17362528d10880b)) (q (w 0x2a3a688c0551c79 0x10d43444a8f8396 0x2d2e1c98b4a8d13 0x337a1b9c5e706e5) (w 0x1ed40974cdf8d8a 0x28de2ee8a36825f 0x3ad22afcb6b0abd 0x177449f4b6b8d8a))) (q (q (w 0x5342148a34927f 0x251425784bf08a2 0xc23889708853 0xe51a842911b6) (w 0x3dc214cd8b1621 0x2fb26c5c00b0bb2 0x2c5ca8d8b0cde 0x114e2298d2a9c7b)) (q (w 0x10a600585d90851 0x29e410786111891 0x31261bc83d10976 0xa9623282a506c5) (w 0x11960058e3d1789 0x13f2599cc8f1665 0x134408e8365191e 0xd96673822b07da))))))))) (q (q (q (q (q (q (q (q (w 0x474144856902ad 0x23446a287c9039a 0x1ecc17182fb1afa 0x3ac07f837906ca) (w 0x16dc21480fd01ee 0x5c00585d9095e 0x32f418484650472 0x362c6cf41578b3e)) (q (w 0xa0abc00b02ae 0x11442d48225024a 0x2cac18b8313128a 0xde407b89d1119a) (w 0x2c65e81571282 0x49c4a6893a8007 0x1e820abcc07023a 0x7044718ccf0956))) (q (q (w 0x5340a5806b009e 0x12fc1e884510a2a 0x301c2db84af128a 0x28d446d847107da) (w 0x2504001888102ae 0x22da112c00b08ca 0x20cc68043658bce 0x1434293851516e6)) (q (w 0x12ac47183d1097a 0xd942f3879d010e 0x13c0a781b50382 0xf1c07a80e51996) (w 0xfb42a18471044a 0x16dc0ab8a3511b6 0x15ec4a08c071102 0x119433a84af0016)))) (q (q (q (w 0x377c3c841578006 0x70434c8a430d72 0x13c3b2814f0aaa 0x149c28a8ce10e4a) (w 0x12f407a80e50a1a 0x1764257857b128a 0x11c42a183c70016 0x89633a8a3511b6)) (q (w 0xcbc0a783b10d25 0x234402a804f0cba 0x3d407284bb1996 0x894337883901aa) (w 0x11c41e3859f0472 0xfb467385b711b6 0x55c0018465146a 0x8963378d9881ab))) (q (q (w 0x55c001800b01aa 0xd96337815681ab 0xd9441c822b1665 0x35408e8127044a) (w 0x55c00184650016 0xc33787b081ab 0x19bc424422582ae 0xc0ab822501aa)) (q (w 0x3567178e308007 0x55e299855d084d 0xb92112c3e70839 0x5c1d042e586fa) (w 0x57c0ad823e86cb 0x93c149896e878f 0x13e434944278702 0xa2c2d744298cfa))))) (q (q (q (q (w 0x12f61738e1e88cb 0x334227cc5f11239 0x12ac68b44fd812a 0x394c2b482f7195a) (w 0x16a629c84ef196e 0x333a392c56109c1 0x85410989c704aa 0x28ac19785510a9e)) (q (w 0x95609384af072a 0x2e9c6a78325077d 0xc9661088f106a6 0x1fea3b2c4711bad) (w 0xa640d847fb88a2 0x36606c815b030a 0x20ce15882b90b89 0x39522ebc55d0bad))) (q (q (w 0xd141158ae70d6e 0x24641fd84f319aa 0x976168825c91a3 0x236e0e082f112ed) (w 0xb32471c3c70311 0xbb42f48b891ae6 0x106422f8bde923b 0x2b9e0528038928b)) (q (w 0x2cce27986b71d39 0x3182490c13d1241 0x32b45794b738a72 0x57c299850a974f) (w 0x9a41c78e1e9997 0x141429f426984e2 0x1e2a138c18b035a 0x57c22a453f87be)))) (q (q (q (w 0x1e2e2b786b088ab 0x32162a484911909 0x2c2a504c04b1411 0x2c2e2b684e30ed2) (w 0x26ec3678d5f0a25 0x14843474513820a 0xdbc5cb86f1088a 0x2c4c18f83310cf6)) (q (w 0x25dc1468395128e 0x2d9a146c385038a 0x12bc1d943858bba 0x161a1d9c83f1082) (w 0x212461089bb1abe 0x3941d981c51076 0x20fc25784bf01ea 0x2c5c0a843b39082))) (q (q (w 0x2b5c47d4b138296 0x35d42a485450866 0x2c5e74d883e91f7 0x396a47fc54b11fd) (w 0x6d4255878f05e2 0x3acc2778be90b1e 0x31925b3c675098e 0x13bc67a878f0956)) (q (w 0x319633d89a2972f 0x26ba668c5751765 0xefc1dc8b810b06 0x18dc12282b91bfa) (w 0x1c843be87331a16 0x20ec42485b30e92 0x2d4423782ed0c26 0x1c8455f45838bd2)))))) (q (q (q (q (q (w 0x7ac33e8b810c6f 0x17a456289af0d2e 0x36ac3a341eb8c26 0x1241fb84cf1712) (w 0x13ec2438d970f62 0xdfc51f875d1bd2 0x184c2f4883b1092 0x16ba399c83f05da)) (q (w 0x196433e82b9131e 0x11bc6348a770772 0x36d45a882ed1ad2 0x21fa3bec5e90c26) (w 0xbdc15c849d036a 0x1d042b287130eb2 0x255c53784750e7e 0x28fc2478733090e))) (q (q (w 0x210c277837d06de 0x1df41bf875d09ee 0x11bc34c858303d6 0x36d45a882ed1ad2) (w 0x211c41f8cd11082 0x20ec42485e90c26 0x15842748b3a83d7 0x19d425c8eb3090f)) (q (w 0x189c4c845658bd2 0x3acc2b286bd1ad2 0x211c2f481eb0972 0x1fca0f5c67505da) (w 0x144441f8843039a 0x123c5a886f114d2 0x29146da86850a1a 0x27b41b98d570fa2)))) (q (q (q (w 0x213c35c867b18ca 0x20ec424867503d6 0x7ae17686130bd2 0x33bc6b44565962e) (w 0x164442785431452 0xbb441d884903b6 0x244c2c1c4f30a1a 0xdbc1be88430982)) (q (w 0x2f1c36886590cbe 0x184c24785ad13b6 0x17d461546858bd2 0x12e428e83b28da3) (w 0x10cc6d58d248767 0x160c52244938926 0x213c33d8c6513da 0x20c3eb89cb03b6))) (q (q (w 0x100c0e684930f1e 0x13cc34484190846 0x1b4442083b31086 0x212434283d107ae) (w 0x17d425c859f1076 0x184c6e287b1091e 0xcd43e885e916a2 0x7ac42685650c26)) (q (w 0x17a41768657108e 0x304426641eb8c26 0x1bc439c8b648927 0x7aa2b2c44b0e36) (w 0x2b5a2c1c2ed1b5e 0x1cd2342c6130b66 0x16cc24a895906fa 0x1a2630989ed038a))))) (q (q (q (q (w 0xdbc1be85651b69 0x184c2f483850efa 0x21321c2c62d0c56 0x21243138385145e) (w 0x1ec41768b891076 0x160c42785e903d6 0x20fa1c2c2ed1ad2 0x195a2b2c51d0872)) (q (w 0xe144218e6f0d12 0x7ac3d882ed1076 0x2b1a1c2c5e90c26 0xe144da458394d2) (w 0x1b461c288448d13 0x23ea399c3b31965 0xe4c5ea87418e3a 0x212441c81c5071e))) (q (q (w 0xb6c6dd47599076 0x51414087408efb 0x212441d877d038a 0x53c0268eba8e83) (w 0xb6c6ea477d824e 0x53c0a283bf05e2 0x1a24424877d004a 0x1df61be8839024e)) (q (w 0xeea3f9ca0b0655 0x1354659477d8efa 0x21c255842107da 0x207c41c85ff09e6) (w 0x1e3c3a088430d12 0x13123bec77d0382 0x1a2440f43e987d2 0x23462ec88d090ff)))) (q (q (q (w 0x211c4c7c5db1369 0x1a2440f80a711a2 0x21243be8669107e 0x29c65946898f62) (w 0x211c33388450bb6 0x240c41c477d9092 0x19a441f80a711a2 0x1df4344838d1092)) (q (w 0x1df654a8c268d13 0x2fa2344c68910fd 0x2cb442748d1839a 0x28fc33388451cbe) (w 0x13ac2b18be9039a 0x1c6a481c6891082 0x17dc536499186a6 0x282e2a18c0c935f))) (q (q (w 0x211458683ed03ba 0x39b4423884f0cce 0x240c35b86891082 0x1a262478bea83bb) (w 0x1e0a481c085179d 0x211c1f68b0d1d3e 0x1e0e74584df07fe 0x199c42285ff1206)) (q (w 0x199c3c188449207 0x211c2ed8c1a9453 0xbc45148085127a 0x210c48184a70f1e) (w 0x199c422861303ba 0x19dc36e80669207 0x210c42385db019e 0x19dc11b406783ba))))))) (q (q (q (q (q (q (w 0x2f840338423008a 0x211c586884f0ae2 0xfb41fc83ff15e6 0x21142ff831f0fe2) (w 0x21400689030cce 0x18e45fe8012808b 0x3a04423898317ee 0x11420f83d107ca)) (q (w 0x17fc0ee8843010a 0x1e0c4818667108a 0x210a022c667108a 0x210a033c1dd0e62) (w 0x1372067c1dd0aca 0x33c0ee884313f2 0x11441c8067027a 0x210c399804590fe))) (q (q (w 0x2f5438e406783ba 0x3a4c5138688819f 0x19c40f85ff07a2 0x210c334883f0a3a) (w 0x1aa452943f983ba 0x33544d7822b0d76 0x33a2b2c31f068a 0x159441c87410726)) (q (w 0x184c4f68e81108e 0x23ec033881f07f2 0x2104424883b038a 0x26d40ee8843008a) (w 0x19e28e8252808b 0x36ea022c0450f61 0x263c05340cf8726 0x210c3d883b3103e)))) (q (q (q (w 0x210433a890903ba 0x29e424804509da 0x77442187590e81 0x1143d884ed1082) (w 0x1f5c0fc87f684a7 0x2c0c6c286a50266 0x1fc41a283a90456 0x29c42383b3103e)) (q (w 0x1ec42578975109e 0x11427688411212 0x94c33a81dd1086 0xfb448c825287f3) (w 0x17fc053884707f2 0x24243d883b3103e 0x774421804509da 0x2d3c12740458cea))) (q (q (w 0x34cc1ce85110abe 0x23fc5bb88d90b0e 0x152c33d81c516f6 0x213c18f883b1092) (w 0x1f4451f8ca8814f 0x207c0f58e9883bb 0x13bc08b41eb8b6e 0x210c001883f03d6)) (q (w 0x45e022884d014e 0x318408b8a1b0fad 0x21141b987d10a72 0xc41f84ef0cda) (w 0x20ec42480a71086 0x29e022884d109e 0x37145f2851d1219 0x184c52a8d57148a))))) (q (q (q (q (w 0x2114440867b0c4e 0xffc48d85f90baa 0xa5441f883b1092 0x29c022884d1082) (w 0x12243b44117909e 0x210411785cb0c86 0x29c42084f9014e 0x21044228d39108a)) (q (w 0x296473d40a7814e 0x29a0f5c4e90b9a 0x1ec408b881f070a 0x45e1ff86aa814f) (w 0x8ac0538133191d 0x94e2fc896c845f 0x12642378583107d 0xf441f2806d0572))) (q (q (w 0x53c4f686530cae 0x52c06f8047077e 0xe760e0883b1092 0xe7408e8c73077d) (w 0x21cc42288810c26 0xb4414d829d0382 0x214672825f0f1e 0x8bc12987d703f2)) (q (w 0x21342fc822b0512 0x2102117c7b1008a 0x150c26b83ed09a6 0xcfc08e8ba10baa) (w 0x8bc1d0822b0bf2 0x30a129c0a70fe2 0x123c12f878f007a 0x194c32882d105e2)))) (q (q (q (w 0x3acc33688450c26 0x94c3138e4b008a 0xe8411585f9067e 0x21405387f1045e) (w 0x30e336883e807b 0x47467383ed146a 0x8bc1d0822b067e 0x97a14dc0a70fe2)) (q (w 0x82416882f117a6 0x2204309803d0ca6 0x94c313829b108a 0x11442685f90456) (w 0x220401e4209845e 0x4fc09b891b0506 0xe8419f82091082 0x11442687f1045e))) (q (q (w 0x207a01ec22b014e 0x2132104c03d070a 0x8be01e804517da 0x114117866d1d65) (w 0x1b42104c209108a 0x94e40f822f8cda 0x20c29f8b0b08e9 0x31ac3d88a270f1e)) (q (w 0x17c40f58843014e 0xf440f8385108a 0x210c28e83ff001a 0xe1442285f103d6) (w 0x3401e881f07fe 0x172c35a41eb907e 0x94c0f5428389c6 0x1af201ec03d0412)))))) (q (q (q (q (q (w 0x210a0f5c0450af6 0x1ac40f5825389d2 0xf472e80a709ba 0x82405385750412) (w 0x1af201ec0a70752 0x15d426e86b109d2 0x94a053c13d0752 0x295432384dd176a)) (q (w 0x19ec6b585431346 0x29c4278879181a 0x12e46cc8eb3027a 0xf4423883b1092) (w 0x1652053c045109a 0x20fc29c81cd1b0e 0x2d9a0f5c045109a 0x21040f58a3f19e2))) (q (q (w 0x114426883f052a 0x366433d88471022 0x1a64022884d0d72 0x82643c8a3283d7) (w 0x210410481eb1085 0x29c01e883f052a 0x4f42ba8b3e83d7 0xea40228b868413)) (q (w 0x1f5a129c1eb109e 0x1e3c01081cb09fa 0x286c47d849b0d9e 0x2f042c484750fa2) (w 0x15dc2b78cfd0d3a 0x20ec42482530a86 0x8244208847038a 0x213c01e88430f62)))) (q (q (q (w 0x826053883f03d6 0x162a129c5430d61 0x14941bf829b96d6 0xaac15785c4873b) (w 0x1ec2157c833077e 0x32fc48343b38372 0x150c33688451af2 0x29c41f81eb109e)) (q (w 0x114426803d108e 0x37c0a587b087f3 0xf442c884c5036a 0x21142cd8b251b0e) (w 0x13bc022884d0cda 0xeec1568e668933 0x1a5c1d9883b0782 0x14e43e88a3f0d26))) (q (q (w 0x210426584990a1a 0xfe41f6847104de 0x8242a1803d108e 0x20fa1fcc0a7107e) (w 0x126610480a71406 0x362432f8d9915fd 0xf442384d3099a 0x2132265c045109a)) (q (w 0x1f4226bc0451b32 0x6d40dc81c10b52 0x30e439581dc8a7f 0x13142868539159a) (w 0x14fc0a8835501be 0xc7c424841b00d6 0x19b442284d709de 0xfe442084cb07da))))) (q (q (q (q (w 0x211c24c81eb109e 0x20fc10487b1007a 0x3adc42641dd814e 0xfe6422859b008a) (w 0xfe41e88d8703b9 0x824053883f0cda 0x114426803d108e 0x8240f5884f0ad2)) (q (w 0x1614227868e807b 0x2f0c2e140a78a42 0x776331865f065a 0xf6a0f5c3930d91) (w 0x2b5c5d884ff005e 0x2f5466f871d0e6e 0x2c458285870b16 0x147456687310413))) (q (q (w 0xe1441c883b1092 0x207c41f803d1086 0xfe60148dd8870b 0x8be40f822f0709) (w 0x210c14a8a2d1081 0x210a1c2c03d1072 0x113e01e8839145a 0x211224cc03d1c8d)) (q (w 0x2abc265ca45160e 0x147422788410932 0xe164218385107e 0x1ec409381bd09a5) (w 0x210c01e88390a92 0x1b3c0e28024837b 0x196c25a80a70866 0x360c26984cf00aa)))) (q (q (q (w 0x6f441d88491886 0x20e442187b1024e 0x399c332444f807a 0x16f42dd82b10ca2) (w 0x34241818cf70bc2 0x282428984b70252 0x53c0a580250e1e 0x15fc2be8749103a)) (q (w 0x212428e85210a4a 0x6f411782391076 0xf441c87b1024e 0x113c2a28045109a) (w 0x126674781bd9086 0x9436d8a0900f1 0x12642c08ad7029e 0x113c2a281bd144e))) (q (q (w 0x8bc11c883b1092 0x20e442187b1024e 0x10e42c341bd807a 0x1ec40e286e9107e) (w 0x8be0de88411086 0x2c4422871d0d09 0x322c5668c390cda 0x20ec424883f0872)) (q (w 0xf40de88411072 0x10e63d88843038a 0x2c43098d1d19bd 0x3d46e28bb1038a) (w 0x3a4c23687290aae 0x20ec424851d160a 0x71411781bd070a 0x210c41c84390f62)))))))) (q (q (q (q (q (q (q (w 0x184c4f541bd807a 0x123c33688451102 0x21344208003107e 0x3872117c1bd008a) (w 0x15a40de43858a72 0x18641d98e368873 0x1a4c34b84690cfa 0x28fc5cb850d0886)) (q (w 0x212421c83850fa2 0x20fc01e88391076 0x21340de88410006 0xbda1d9c22f008a) (w 0x331a21cc569039a 0x33d43e885390ad2 0x6f44208003107e 0x1e3c1178045109a))) (q (q (w 0xc41f84ef0766 0x6f4022884d1082 0x17340de422f909e 0x12ac0de43b3845e) (w 0x73422a8474889f 0x1f441c684a5093e 0x6f42b08cf51ab6 0x1e3c3d8884f045e)) (q (w 0x2f821d9c3b3089e 0x13a4117443f887e 0x6f4427890f037a 0x2d143eb444f8766) (w 0x15843f88cab174e 0x6f40e7884f045e 0x32d224cc1bd0a66 0x11d226bc7d11366)))) (q (q (q (w 0x14ec299849915ce 0x2a6c09a8e8b09ae 0xecc3d881cf045e 0x6f4227858d109e) (w 0x28e4168803288eb 0x110c74587d1014a 0x11d441f8911070a 0x8bc2b084c70b1a)) (q (w 0x6f422787b1039e 0x73c47c884f0766 0xe161d981bd045e 0x26ec0a580e5107d) (w 0x1b438b8a3f18f6 0x2d2c1e08bd500e2 0x21240e0814f04d2 0x6f401e88391076))) (q (q (w 0x1e3c17883b3045e 0x2e9a038c7b1070a 0x31fc0de438589d2 0x1c408e884f045e) (w 0x16440e687d080e3 0x1734265850d0a56 0xa5441f81bd09d2 0x8be0de856300e2)) (q (w 0xa560228e891099 0x20fc0018e611081 0x11442685d9052a 0xa560388699037a) (w 0x20e41ca8879155d 0x23421d9c071007a 0x3acc13e8a3f09de 0x2abc46c822f0a86))))) (q (q (q (q (w 0xe5435c83b3052a 0x1a640de803d1072 0x164a117c04500e2 0x14e40e682f7081e) (w 0x6f413e86b9147e 0xf441c822f0d32 0x150c0228eb300e2 0x8bc1ff807111b2)) (q (w 0x1c401e8839072a 0x210400180c2852b 0x114426888107fe 0x30e14a822f037a) (w 0x6f62df8659192d 0x6f2074c0e91a75 0x30c42388791b32 0x20e4038822f07da))) (q (q (w 0xf6022884d007a 0x16fa022c38310e1 0x47c5fa407188e2 0x1db433980188187) (w 0x8be57d8104837b 0x33da14ac02f0c6d 0x1f121d9c005199e 0x1b9c081868b0726)) (q (w 0xb40f987030dfe 0x110e7018cd6881f 0x6ac05080dd0ee1 0x6943208b84889f) (w 0x1dc20d2c095014a 0x2e1223aca1b0272 0x132e72984998aee 0x11d442d811d129d)))) (q (q (q (w 0x132c289c8bd09af 0x5f422781a50362 0x2540bb81cb011a 0x15742b38b848a7f) (w 0x15c609d8bfe8acb 0x1594454853f113a 0x72c22781a50362 0x5dc0be808d012a)) (q (w 0x15cc2b68b8482ef 0x5f4516889c82fb 0xbda0d2c5651152 0xda470488a90956) (w 0x216c45e81a50f7e 0x5dc1c6830d0746 0x25404981cb1016 0x2ee05d848c82ef))) (q (q (w 0x101c16282cb00d2 0x57c09d80190366 0x72c4fb81890ee2 0x5f40518177011a) (w 0x15c40d641a5812a 0x72c0be81a502f2 0x696051808d012a 0x144a203ca2d10b5)) (q (w 0x2e1445481ad0156 0x2ae29a853902f2 0x363c21d82d11a29 0x113e25188e08877) (w 0x18f416780bd0919 0x22a421d80bd917a 0x18c3df885b089e 0x66423a805700ca)))))) (q (q (q (q (q (w 0x2ac4fb87710032 0x2340bb81cb0146 0x2ea289c15f012a 0x11ec063405b80b6) (w 0xb2c15f805b00d2 0x6428981b3058a 0x27dc0c4877102be 0x23404a81cb0156)) (q (w 0x69444e80a302ee 0x1efc21d885a8157 0xafc15e850908ea 0x2274051808d0396) (w 0x287205dc8a9117a 0x29ec20342cb8a6a 0x31a05cc0b900b2 0x227405180b90176))) (q (q (w 0x22a426588bd034a 0x2e1423e84890aca 0x2540e581770596 0x286c20340b98156) (w 0x22f445480b90ee2 0x227405584cb0aca 0x2ae0468095034a 0x2e61d185770361)) (q (w 0x28b444e81631739 0x3af40d6830d10b6 0x101a05dc15d1016 0x6aa0b1c80b061a) (w 0x5f444e816309ae 0x22a405c88bd0176 0xa1c0ae81890a72 0x234049880b0156)))) (q (q (q (w 0x5dc1658b85014a 0x216a055c0950396 0x47423a88bd1942 0x72c0d881ab0996) (w 0x44401e8175012a 0x2ac08487710142 0x47447e40b9811a 0xf40ba81cb035a)) (q (w 0x4243b880a10222 0x216c1c6808d0156 0x24c40580b9061a 0x5f462e889c8177) (w 0xe8c42d88bd0176 0x1efc01e80b9061a 0x24c40580ab0222 0x150c37440ab812a))) (q (q (w 0x223c04a85651152 0x27a205cc7bf0156 0xa1c3b881610306 0x29405180a1170a) (w 0x23404a80931016 0xd9c05e40bb8172 0x18c44e844f1152 0x1dc409d805700ca)) (q (w 0x56c143811d170a 0x6c475e81b302be 0x24c0e5880b0176 0x2ac447808d012a) (w 0x25a444e40658172 0x1a4454813b0f7e 0x16c063847b0946 0xa1c1d682c5057e))))) (q (q (q (q (w 0xe8c45e830d10b6 0x189c351405b9016 0x22a433d84a3091a 0x4ec3df889d12d2) (w 0x16c13f8d8d12fe 0x22f4186885b071a 0x164202dc80b0746 0xc45d853309e6)) (q (w 0x12ac45e89691152 0x25a445480b90396 0xc3442d80ab111e 0x24c03283a3117a) (w 0x227404a8b851016 0x57c0d6813b0f7e 0x2540e5805b170a 0x19405c80ab111e))) (q (q (w 0x17fc6b8405b8126 0x95425584f3105a 0xc45d867b116e 0x1efc44e89691152) (w 0x1dc40ad81ad026a 0xfac44781cb00b6 0x2e404680950156 0xe8c45e830d10b6)) (q (w 0x16e405809300ca 0x1dc406e817f0a15 0x294050819d170a 0x2e4032805b0346) (w 0x22a202dc095011a 0x1963df89cb13aa 0x4244478107007a 0x11dc04586f080d3)))) (q (q (q (w 0x3832055c8d90d46 0x1a60d480a500d2 0xa1c151841708cd 0x164414c83610192) (w 0x2e64e584a90316 0x2ee45489d50079 0x223c3df80690172 0x72c4058109020e)) (q (w 0x28c052815b00b6 0x27543df40698352 0x22a429e80b9911e 0x2e206ec9cb017b) (w 0x22f406e8b851ca6 0x272c01e88a912c2 0x61c1b483870a1a 0x2940518069030a))) (q (q (w 0x56c02d81cb1016 0x116c23e8b8480d3 0x61c14c8505018a 0x9c205cc80b030a) (w 0x72c0d6805b0aca 0x37429d80ba81bb 0x16c0d680b90302 0x159205dc88f0396)) (q (w 0x1ac4df88a90952 0x62c14c80bf018a 0x42408387bf0176 0x1a40d680b901be) (w 0x56c02d81cb1016 0x2e625189ca80d3 0x1ac05c89ef1151 0x3640c380bf018a))))))) (w 0x68c0d380d70f7e 0x72c4058069023a 0x34c15b00b6 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(3,14563614787),(4,17282053283485685419283147776214614035),(5,66527433515093),(7,116560313417877),(9,119860593524869),(11,163),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,17593863946245),(25,7674638256168252850309),(27,846777897163235461),(28,7674732831760427630725),(30,1474612),(31,51683154124822),(32,990910679572848773),(34,30240126771220),(41,1906761930002791919634795867602965),(45,1026907036435193956),(46,8191210140627507470471),(48,761166618121920597),(50,564567458666432817946551820341),(51,53332153114692),(52,8412575571461912272996),(56,4058752127208774164559),(59,9408663727585292918804),(68,722987209224346665920328048644),(69,69827176153135),(72,71334740884036637108084869),(78,66800826311576018872311944),(79,5476443726140886613743508215889926),(83,67076719624269),(84,9150598490336890830968),(85,2576168109073202752659176873738284),(88,3691372576),(89,88859811125191751070040070),(90,8412530502476195242009),(94,68917036854787112965013557),(97,144296838723706290810476723457673614516228),(103,436879403646312473),(105,414377896640176147),(106,628904371033766610350828535884),(108,549698878387692531539994853516),(112,262463237633873289295503212550),(116,17613995112392062015314716584002502660),(118,1153061707843379407),(126,98966516178965),(128,8302030245798761267240),(130,207993875794555023565875363844),(139,77077581330132535361192086),(140,123709823836305),(141,8523422683936004055175),(148,10847144930335655264275),(150,490925348289396781),(151,212951378718396210410770571270),(160,67103315912816914985099409),(161,279256163923714069),(162,4161232928),(171,1153045214363517085),(172,1035923583082487951),(176,999920078253432979),(178,122060556427411),(181,1148531717184946326),(182,17614218290707897049534109230584750124),(184,8523333685),(190,1026943325017047140),(200,8560329700476840444040),(201,572014334193483838),(202,8228238735114278961292),(203,68007870329103000978653317),(205,67294743390343628106073905321132367893),(208,779215654804922503),(219,7181353014),(222,1013428677844238471),(225,9798992004),(228,30225949706237499448532996),(233,17614035657403322253988199937570127876),(234,140204444491966),(235,53332018872340),(236,4462664967279476049690038114787364),(237,1148554809278431392),(238,67103315556994605969236006),(245,14352044305545041469484),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(255,57181383196708),(258,8707908163811694452869),(259,9150598491985956544632),(260,2150183035314779850399964608258080),(263,50581561843748),(264,486439340847964181),(267,702640708921819161),(270,122060287959223),(271,17614340000019892293831591029203386408),(272,104465954168995),(274,8560320688878397751429),(279,17281667831034415822194456043303616518),(281,8560329690579020873862),(282,1035923583082487942),(283,574473698252265855907775185030),(285,55528894341140),(287,981897982155833478),(289,1819512527802261548),(292,8523373144340304363689),(293,1182079702824601934320332160512943456423944196),(294,12818833511),(295,8523710524),(297,140754602672223),(299,136905171460294),(300,17614360195764928077432756408097587204),(302,8560118005452542083121),(305,1044962114592628775),(308,2435235960346393124886),(309,59243748473242993550229637),(310,382851049645481989),(311,1013431976379195590),(313,1806001728584532012),(315,3556974609),(317,123153356161076),(318,8523317303),(320,507949),(321,77077544396111991228653718),(322,70126220505415531538866201),(323,102266259734690),(326,572015433302335513),(330,262470492258846274375257702421),(333,29319845731931171890626592),(335,12684574821),(336,1144045712361316558),(338,8744747581823134179476),(343,468430990793367584),(345,30239925592079),(347,8188108845),(352,515036557509085332374604054664),(358,2150098843603716459575852614696964),(361,14905446623357140467741),(362,6789217052029650509916),(364,262472607989657013525521047569),(366,2150175604651786781652281591169056),(368,3959857188),(369,391858251249393671),(370,3020103697),(372,6778429485),(373,2751701009),(375,79168125870104),(379,8302034749398522790045),(380,3984965149811403816965),(386,2150175605558665681361281499701254),(387,222109872504885),(389,4058752127206894788649),(390,105015642783906),(391,9445881507353824829533),(397,70126220825214540153864254),(400,314470019054515717622022332438),(401,50581091885081),(402,2150150845246021619373858416230425),(403,819734303528853558),(408,1491011),(410,7248453661),(411,855785096552431751),(425,14942245541958624911366),(426,468430992873742368),(427,172881721430971722681351005769601171161154),(429,123709689569486),(430,55528894382125),(433,66497561681378247422673036),(434,140200551833772),(441,4686017988558032748573),(445,8302034753247350333585),(450,557140121105158535093331165341),(451,851279847053607069),(453,1144041864204763334),(462,3579073717151499288605),(463,981897982155915292),(464,1148522920622260386),(465,140200551743650),(473,262474119257706580643923828755),(475,1116993323036344440),(478,3837386693622570016800),(481,6778429460),(483,927853683961716870),(486,887298196832829572),(487,896305396087570564),(489,17114456239),(490,382851053470777349),(492,1459212463857246212),(493,1459221259950268420),(497,8560320698225253294216),(500,8117540287063461625989),(501,1026937276964839556),(505,463918594066161671),(506,1468220762757849094),(507,1468229558850871302),(508,468412297619251205),(514,1044962121640239311),(517,3136216737647807332357),(519,144296340689202846025530915252882672648213),(522,8117540287063730061449),(531,69822679785517),(532,6376087612),(534,8302021240249244057760),(535,38387305887874955239505973),(536,101167352086678),(537,15053020595190753755202),(539,923326993851793540),(540,1148541614333493405),(542,932334193106534532),(543,1153061707776245979),(544,9408668240530769125396),(545,1906761929699564254969570930106372),(546,4021795574920528740398),(547,9408960997608910422173),(553,4021840605965778468868),(554,77077507502626042832748701),(556,1076480171736342663),(558,8302034751047588905101),(561,139654017433791),(562,3984965149814423953453),(569,88255274419400942389723140),(572,123152013983796),(576,4685972933314735030276),(577,1035950524204638342),(579,140203236532439),(581,468400752277250055),(585,3984965145965395329103),(587,53331481591825),(588,9408866420917089697892),(598,3837386691972967055367),(606,262463237892168249719669334038),(612,4058752127208572772435),(618,391859901523484697),(624,122060287959175),(626,8523364153084907806882),(634,819740899793092629),(636,127008962699430),(638,923325895078453383),(639,52232909922324),(640,936836693155217543),(641,51683154108442),(643,995397782700515474),(651,1116978478018658389),(660,495453140125351953),(683,311992929939422362203222278210),(687,38386863166017186210267197),(690,1026944425065545828),(700,69823015346208),(718,1576329145255452749),(721,9408956494009484279928),(722,549700692219197857197966205078),(728,8265082710607388811401),(729,7248552027),(732,69827176136751),(740,8301953676907440742550),(747,9445746396066469290144),(769,1144041864204501158),(772,414377898989232148),(774,8523669559),(775,554003234286264358),(783,15089819494548301324294),(785,15906668716),(786,544992186539229222),(795,262470492258846274375257702404),(799,16040902799),(802,572013783833567273),(803,1819524075560099884),(805,1148554809278390470),(834,15053020601239342817346),(835,932333093527847048),(837,47832917008403),(842,819701865049923605),(845,17614380564840006992585488338237374508),(846,463922444504342535),(847,38387232159450402956697625),(855,1148554260395065534),(857,56825896815999337094086801),(863,1751936540138848260),(864,8191210140627708854419),(865,1769950938648330244),(866,876636),(867,1121500773102297238),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(873,1148554257240096822),(875,1116978477548609557),(876,3318025),(879,3318031),(881,59243416400319521383055493),(882,2028404387190916764624879892971526),(884,53332622876697),(885,1153058408905506985),(886,1148554809278136489),(887,1819512527668027438),(888,262470492037476332793191841836),(891,9408654724793481052317),(892,92369446215720),(894,3219749),(895,3252517),(896,2555846084784052486769590776905776),(898,3350821),(899,3186983),(901,3252519),(902,70126147029229947958919301),(904,3350823),(905,1769972931565568044),(906,262473513614020486333089488900),(907,1783483730447679532),(908,1008892084881104917),(909,1819512527466643500),(910,1842030525603495980),(911,99516339634323),(912,14352044320389790793794),(913,14499618272979467206722),(914,1148541614534877319),(915,262474118076966323544475885574),(916,262471096758649569834780794900),(917,38085074311363111413989420),(918,1144000075715485717),(919,9408875427564709216406),(922,33551491928950896100589612),(923,3252549),(924,3318085),(926,59380607868976),(929,67623992074276),(930,3318087),(932,14942340130748496445506),(933,218259904036963),(934,14610298737421724516418),(935,1008905279020638229),(936,815233455163146264),(937,3252585),(939,91817744195637),(942,2150173130585465956269840052797468),(943,3318109),(945,1008906931979452512),(946,8523472967),(947,3318111),(948,122060220711095),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(955,1144032512986611838),(956,74961075454361527884324984),(957,963850593599782998),(958,8818579599613415055528),(959,311994441502579288907440308268),(960,819735405523927094),(962,80273342496792),(965,140754602909886),(970,490941842641690628),(977,4665409825786960047547857780129925),(981,572010485164728345),(987,1008886589873487968),(997,69825968332848),(1010,468430991934283783),(1013,262470492037476332793191866412),(1015,136351858475049),(1017,391851654649405462),(1018,572024230133956655),(1020,544991083806138388),(1021,8187912261),(1022,463901001746030614),(1023,53330340872217),(1025,53332018634772),(1028,1040449722765156487),(1030,1148554259455467710),(1032,122604070322279),(1033,14499438108649850052614),(1034,391843405828792327),(1035,123709958054038),(1037,1013406683718885509),(1038,26297235908875983368978457),(1042,2150098844208105591415719610859524),(1054,2150098844208105591415721020260358),(1061,468430992672546863),(1064,60480119504937),(1065,1117012568181407864),(1072,279256165937225769),(1076,29140279623709),(1078,57181383336013),(1080,32989040254996),(1082,454914143926263849),(1085,3689740657049234284569),(1086,140203236507823),(1090,1116972980930379896),(1092,1144039658134380649),(1098,53332018634781),(1105,2150158272886700134584116373004294),(1111,3691421716),(1116,262474118076930293647676858374),(1120,14647097636781151133702),(1124,9408875427564239454358),(1126,6107603004),(1129,1035927977974374454),(1130,828761848849604741),(1131,6936804533563372576901),(1132,8523595838),(1133,69822679556113),(1134,6778691661),(1135,70126220757660545743331415),(1137,544755884492395821133022265478),(1138,123709488226454),(1139,382838957232504857),(1140,382838957366747161),(1141,140202229817551),(1142,382835107532316694),(1143,4501460464280766160916),(1144,391843406298685460),(1145,4685968447862754230310),(1146,495455339618344997),(1147,69825297047574),(1148,1013430876867526816),(1149,15053020599039648350240),(1150,34088551882774),(1151,69825498636335),(1152,6936791011218812985484),(1154,29140413816857),(1155,495453140528439366),(1157,119305065463832),(1158,262472306053458114634320543810),(1161,1013408883010084885),(1162,1153058408301527209),(1163,140200082071702),(1164,1044962120432017577),(1166,17614319630945720774069387765739569160),(1167,127008090284182),(1168,123709555400887),(1169,69825901371479),(1170,140202229817479),(1171,56627600605220),(1172,5922721126019523290836145675747332),(1173,1148541614467235975),(1174,1013431976379072662),(1175,8486529217774857560160),(1176,990910679573176468),(1177,30240126828564),(1178,463924093772226582),(1179,968383332164452484),(1180,14315123785353289572356),(1181,1026920778719633462),(1182,1121523315238346888),(1183,1349339381350536310497796526711815125044707332),(1184,125352446599192),(1185,15301713944),(1186,70126110248360382821957830),(1187,69825498669118),(1188,382843355748802580),(1189,1026937271394050132),(1190,1040432131384615062),(1192,101166009729078),(1193,6778748981),(1194,69825498357789),(1195,972894631258988692),(1196,4026867744),(1197,3557179428),(1198,3691421732),(1199,55529028624425),(1200,8523579452),(1201,69822679760934),(1202,6778486835),(1203,8302025743848468381841),(1205,17614360195764021198591594200123359236),(1206,127558852468871),(1207,32989040255012),(1208,32040223973969267557703684),(1209,57181383131172),(1211,69822679744544),(1212,4058752127206357917734),(1213,34088551882790),(1214,62871706505693199774892168),(1216,55531847458869),(1218,3837377660034230853670),(1219,8187977757),(1220,8523710556),(1221,69822679785510),(1222,54431530385428),(1224,2150145887743171632728846970822662),(1225,46732935602201),(1226,53332622934041),(1227,125356540272694),(1228,144295842390971137499199861702962712723460),(1229,136903559659604),(1230,3557163040),(1231,6494042131851214160008),(1232,7248240693),(1233,999469),(1234,8187715629),(1235,6913040420),(1236,120411020517526),(1237,53329871052825),(1238,53332622442513),(1240,69825767153749),(1243,468430992672481327),(1244,8523579445),(1245,1787965337157812228),(1246,139654687866980),(1247,53327991832584),(1248,9408839379524223475862),(1249,572010484829167686),(1250,67623656407062),(1251,391858252256043033),(1252,391835709247488007),(1253,1013431426018943123),(1254,382836208453320729),(1255,55529364168724),(1256,50583239565337),(1257,6641584521856076283929),(1258,53332018634777),(1259,59379802611732),(1260,7248511027),(1261,486445941139210300),(1262,46733270949908),(1263,53332018757692),(1264,140203706007647),(1265,34088954470432),(1266,140202498285725),(1267,382835108740366361),(1270,884795),(1272,572010484829167645),(1273,9371986446865275478185),(1274,140203706269879),(1277,53332622876704),(1278,140203706245310),(1279,136903559774294),(1280,247720521641435143),(1281,123709488275639),(1282,30240126844950),(1283,6174507059),(1284,47832446869511),(1285,14966317159),(1286,136903425556564),(1287,391851654179504153),(1288,8188166197),(1289,436895896656093206),(1290,247727118711201797),(1291,50581561843732),(1292,572024227046481959),(1293,117110270566547),(1295,436896998315434013),(1296,46732801359901),(1297,67626274054214),(1298,4026794001),(1299,53332488167441),(1301,8523595831),(1302,69825498636343),(1304,139654687866964),(1305,69826371133527),(1307,36573806527539157284364295),(1308,3221463065),(1309,1008859098793828405),(1310,572016533216993328),(1312,495453140528291910),(1313,8560329651539981819929),(1314,8523653212),(1315,3800421137437027655705),(1316,47834460299289),(1317,7674638264415596716168),(1318,69827176489054),(1319,1787975236655292420),(1320,66497856833787026402869393),(1322,67077592121421),(1323,1013430327178879174),(1324,972895730301067411),(1325,140754602959038),(1326,55617339886213689806479461),(1327,69824693108765),(1328,7342632904284024488068),(1329,8302030248547540246552),(1330,5192853998655932791576339200704668),(1331,69825901404198),(1332,262471398990104467996261335084),(1333,31435797989182994966487072),(1336,9445746394417000456352),(1337,9445746394417134698656),(1338,77379554476576516559077533),(1339,8188108860),(1340,7248511029),(1342,1819524075560017952),(1343,127005942538415),(1344,1013431976379195542),(1345,1035944471051493460),(1346,127558852092039),(1347,9408852906269715513494),(1348,828762946817564807),(1349,1040432681274491015),(1350,69825498619957),(1351,67102135271651103778979985),(1352,62870636630565721706995752),(1353,59379332644893),(1354,131403989049519),(1355,32644834507272614939369522),(1356,8560329700476370092167),(1357,1148541614534877334),(1358,9371914363979785339006),(1359,140202632265839),(1360,59377654865940),(1361,9408668240540165488790),(1362,7248191508),(1363,6493974569610130817159),(1364,1071978770998018193),(1365,14497276039),(1366,46734747541533),(1367,8523726910),(1368,100066027610166),(1369,140754602934335),(1370,59379332587545),(1371,60480052568102),(1372,9445881505701738938530),(1373,55529364168745),(1374,69825297080375),(1376,53332622827552),(1377,4624934140076169162931527503552660),(1378,486445941139406884),(1380,53332488593440),(1381,144296838723706290810587421937615168020501),(1382,753723),(1383,69826236973103),(1384,752158315597078564),(1385,14647012062339038109700),(1386,572013784303329321),(1387,15053020599039849799746),(1388,64079746868077093224218708),(1389,495453140394188877),(1390,468429892288651341),(1391,25994340335139282386731012),(1392,69825968529475),(1393,59380608016401),(1394,7181500464),(1396,38387305919393554151710742),(1397,118209647976595),(1398,6510313489),(1399,6174498845),(1400,2213847997219260760069),(1401,981902929958592674),(1402,34088551653395),(1403,136354743525417),(1404,572010485097603104),(1405,468396903785209861),(1406,4501460462632102674469),(1407,77077212210542447646490694),(1408,46732935602205),(1410,53332018831392),(1412,1117010915222388856),(1414,69825901404230),(1415,53332488609824),(1416,1044961020785106964),(1417,123615875086324776118198292),(1418,252559716987521837668862312452),(1420,3579060210200169848857),(1421,9445881505702342918306),(1422,67076719550524),(1423,463918595878346759),(1424,127005875363990),(1425,995412629462950021),(1426,66527232278596),(1427,15301673027),(1428,53332018855968),(1429,876604),(1430,8523653180),(1431,69827176046639),(1432,468429893093990436),(1433,140204444491921),(1434,8523702334),(1435,3984965149810598518789),(1436,184661330094096391),(1437,127008492945623),(1438,25390246427772384673071110),(1439,122060220833942),(1440,140754602934455),(1441,58830852235300),(1443,468400752277233669),(1444,2150098843603716468584700197396484),(1445,30239724142614),(1446,1121515616441466934),(1447,7315234848),(1448,57181383303245),(1449,486445941139406916),(1450,5704917069),(1451,3557138473),(1452,382828510462550021),(1453,486445391383175204),(1454,262473817100029646079260827668),(1455,6936696433976968110220),(1456,3837386691975785865248),(1457,6174384157),(1460,468429892825489444),(1462,8523595835),(1463,1117018059966947369),(1464,1013429776952729733),(1465,1013428677709635717),(1466,15053034108739421585474),(1467,572024229395554336),(1468,1013430327178879126),(1469,8523309088),(1470,8412724196295184293984),(1471,1004420926618452022),(1473,7181320242),(1474,1026940575633997924),(1475,1148554259455525054),(1477,127008023158934),(1478,118210252169382),(1479,972895727079120967),(1480,1035953269896061033),(1481,972895723387936791),(1482,125355600846953),(1484,58830852235332),(1485,69826370846779),(1487,104465886789671),(1488,9408911456361258516642),(1489,1116968032187777040),(1490,1026943868463816800),(1492,69822142816288),(1493,981902380337037398),(1494,118761685704839),(1495,5030582337589516297595698224988280),(1497,127008492937429),(1498,122408425186410819356295234),(1499,999917878961782916),(1500,1004420928631717972),(1501,1026913082138239000),(1502,140202162454711),(1503,57181383295024),(1504,6510329885),(1506,92367097765912),(1507,468429893093990468),(1508,959366236432547868),(1509,53332153114644),(1510,3984965149814424215629),(1512,1044953874564259973),(1514,368672),(1515,14497276111),(1516,70126110225840184721735812),(1517,120411020517574),(1518,1044953874766020741),(1519,70126110225840185393381574),(1520,1153061707776245966),(1521,999917878961954951),(1522,8523726942),(1523,46734747344921),(1527,98531513050719486512644174),(1528,56628540227631),(1529,67103352950386161726840915),(1530,144296838723706290810476723457673614475268),(1532,126455112474729),(1533,53330475130905),(1536,1071984270166843558),(1537,454914145603756037),(1538,544994935452770340),(1539,126459139006569),(1540,1153045214095073440),(1541,1008892084880678937),(1542,8523669598),(1543,60480119676976),(1545,57181383196732),(1546,1044961020786016365),(1547,57181383196725),(1548,262463237855265752722788368388),(1550,69825901346878),(1551,29140078370836),(1552,391835709717291015),(1553,824251100920053800),(1554,4685941421315644186672),(1556,1819512527735136288),(1558,10773389486384832880644),(1559,743153319124181084),(1560,1035925232349929606),(1561,1148545463831945391),(1562,59380540940324),(1563,53332421566496),(1564,6174384160),(1565,382836208453361669),(1566,5839020087),(1567,71334740861516989099909265),(1568,15301812291),(1570,6778429481),(1571,454893802491289620),(1572,8560320621249774919701),(1573,8523522077),(1574,6510256195),(1575,238708374383042582),(1576,53327991848980),(1577,1121523315238158504),(1578,29140413947945),(1579,981901280825409620),(1580,549493036112338997),(1581,67074706038837),(1583,127008694296791),(1584,990910679572783237),(1585,66527702065219),(1587,8302034753247350358161),(1588,7248248891),(1589,140203303690447),(1590,544991084745760809),(1591,69825498636355),(1592,302089409440617830573041729582),(1594,14295007299),(1595,8121049129),(1596,6510067729),(1598,9187518980837935972488),(1600,1062977070777933988),(1601,4161241129),(1602,53332153065497),(1603,8187789357),(1604,4161183776),(1605,53332488618009),(1606,57180980633648),(1607,140200014823574),(1608,468429893160902701),(1609,53330340872209),(1610,8188108853),(1611,69827176546359),(1612,122060220711047),(1613,572024229798355023),(1614,4464575966839121977352),(1615,69822679760918),(1616,69822679785494),(1617,391847256133115929),(1618,3221487645),(1619,53332622385169),(1620,34088887230489),(1621,15101255815),(1622,8302034751047588905117),(1623,123314344747336099095494722),(1624,1031448024491663508),(1626,15944596504596),(1627,1013430876934627488),(1628,139654017433777),(1629,2150173130585465956269839583035420),(1630,5704802357),(1631,140202632208495),(1632,140200082071718),(1633,8523653173),(1634,15717068780757343856017412),(1635,8302034753247350751389),(1636,8302034751047588880529),(1637,123709958086813),(1638,4021858607171692167176),(1641,727940178971584252433408524294),(1644,15089819494550180372486),(1645,119860593524760),(1646,468430989786751023),(1647,217709476692000),(1649,1947346557761475209648865485570052),(1652,50581092057133),(1653,391858251249369095),(1654,1468229559052197894),(1655,2576140874392449195289967728115756),(1657,968375087236718727),(1658,237585),(1659,47833453633555),(1660,5704687645),(1661,391843405828882440),(1662,51682885181459),(1663,6235476935105957257301),(1664,311992929976338370547801489474),(1665,1121498023382663192),(1666,1144051210187161700),(1667,8191210148874247422097),(1668,47832447107091),(1670,123709689569413),(1671,140203236384913),(1672,3763487110844574400551),(1673,8191340761509778399382),(1676,238718270792957957),(1677,9445881507353825239200),(1679,10469777441),(1680,122060287959187),(1681,123709555400851),(1682,22541666271249),(1683,69826371084375),(1684,572017629976780822),(1685,3689691126247949647876),(1686,2576128491667288936085707345477676),(1687,382838957635182617),(1688,7637731257222756966536),(1689,53332622811168),(1690,6107603012),(1691,117662039179350),(1692,130857387729111),(1694,32989308690452),(1695,756690505009790997),(1696,77379554490089513927573649),(1697,19948751844240868136501252),(1698,2028404386586195586886435954900998),(1699,262460819745340580137078677510),(1700,572010485164728352),(1701,1008926177124515936),(1702,262470492037476332790507159556),(1704,4058752127205888016406),(1705,999917878961954963),(1706,954848886466486293),(1707,572024230133956687),(1708,32644834507263269157642261),(1709,4160954385),(1710,224857241894961),(1711,119687567288493311217205314),(1712,8486511172590022500448),(1713,1035920281392979992),(1714,8117540287063663362181),(1715,1008898683628757088),(1716,60479917916201),(1717,8523669566),(1718,7305658333200229924999),(1719,382835107062530056),(1722,15053020599040118112288),(1723,9371981942711529709673),(1725,8560302678877800636552),(1727,1035953266741813272),(1728,13745371906065),(1729,51682885427219),(1736,3837377684775725506565),(1737,66527232188501),(1738,30830818381368988665061396),(1739,7248535643),(1741,1035951067718557792),(1742,6125021676485269176348),(1743,126451958226968),(1744,8523726907),(1745,14610298739071461736514),(1746,441403896880578610),(1747,83021651173429),(1748,1040435979809628329),(1749,15089828501747556081668),(1750,4161183792),(1751,69825901404208),(1752,32039854985043497655443502),(1753,104465954168871),(1754,59380607877161),(1755,824249994830913561),(1756,876597),(1757,53330475089945),(1758,97318457409577),(1759,14905541226987331616800),(1760,1319612968828518444),(1761,262460819671553603842240454660),(1762,7248502869),(1763,2150175605558518084890695901233196),(1764,65965089389670053909351535265074847765),(1765,69826303893566),(1766,855784546662424726),(1767,2150158270771006118243477641109550),(1768,123314344729317302069723202),(1769,77077507516117049029140630),(1773,69824827506767),(1774,963856087936049173),(1776,3837206520499544596516),(1777,127005875118215),(1778,1148544913472348350),(1779,101167352012950),(1781,4464598510126361813012),(1782,8191286718314249896081),(1783,1013423728363749521),(1784,270246217769000985),(1785,123159597318240),(1786,57179973722149),(1787,14295007256),(1788,959295860439818264),(1789,38085074311363111414013996),(1790,1459212463857246217),(1791,136901412159542),(1792,29140078297108),(1794,4026736657),(1795,954842291477381145),(1796,53330475188249),(1797,14905541226988136898592),(1798,8191345273908451582099),(1799,69825095983126),(1800,25388475337674377253666820),(1801,571987392802971689),(1802,11275468849),(1803,7674566190327542120583),(1804,30226281806164425760096260),(1805,810733704968315012),(1807,262463237892168246970890264598),(1808,53331481591837),(1809,8191286718314249928849),(1810,4058752127205888040982),(1811,38085258972461381534007340),(1812,1819512527600934944),(1813,238713322386694149),(1814,468430992874070095),(1817,981899629007347752),(1818,436899197472735261),(1819,262470492037476332792990400541),(1820,14499618258134516482092),(1821,15089733919008555704326),(1823,486445941138726917),(1824,468430990323638319),(1825,127006345191559),(1826,4058752127208035393543),(1828,140202833797318),(1829,127008022798502),(1830,122060287959247),(1831,15101255887),(1832,954821951384625177),(1833,140202431127709),(1835,30240126771225),(1836,314468810017979606455774847022),(1839,140204444491991),(1841,1026937268910596137),(1842,1121512861085376553),(1844,140204444491959),(1845,1013431426018992285),(1847,7382802473),(1848,65289853238753650522161189),(1849,57181517684804),(1850,66527366406229),(1851,4161183785),(1852,50583239294995),(1854,980480551227301173945547898902),(1855,77379554490082913703419964),(1856,6913040452),(1857,2150098842696874520912291057254404),(1858,2555846082668395386435645477584962),(1859,8191340761509778399374),(1862,127008492937366),(1864,116558702215229),(1865,53332018855961),(1866,631419242290852760208438239394),(1867,2576140874392855095733128241102889),(1872,7637672708777528328325),(1873,8707854109071897763973),(1874,968375087236694163),(1875,144297005587189137069596036043523271991300),(1876,59244043621148172366184581),(1877,4649056922773817311281),(1878,1040449723772100743),(1879,99516339626118),(1880,47834460495901),(1884,9150598491986426708088),(1886,8191210155471317213326),(1887,136904701567126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223a05cc5050931 0xe1c729803d1632 0x6c405280a3170a 0x2e60e5880b0172) (w 0x2ee0e283690775 0xf42a18d07070d 0x14f44478b19132a 0x2ec1ca88bd0172)) (q (w 0x2e628681cb1016 0x272c05285670361 0x61c44e80b91152 0x35c09a87bf10b6) (w 0x56c02d81cb0266 0x2f45c240b980d2 0x2940d785051396 0x6ac0518387007a))) (q (q (w 0x2ee40581cb02b6 0x16dc2578ddb01a9 0xcfc19d8345046a 0x28ac45d851510b6) (w 0x22f4224800313a2 0x158c2b48565113a 0x223c3df89d51152 0xf405d81870212)) (q (w 0x6ac2a180a3070e 0x72c40580b9035e 0x1a40ad801500b6 0x294032888e8173) (w 0x6140d5803d0212 0x2e45af818b1202 0x16c0e5815b00d2 0x1a60e584fc80cb)))) (q (q (q (w 0x120205cc0650ee2 0x270c0eb80ff01d6 0x5f4454889d1466 0x1dc402480b90aca) (w 0x5f205cc8bd00ca 0x1943b881cb09fa 0x2e605c84af113a 0x15dc2b784fd0031)) (q (w 0x1943b881cb0172 0x2e1425185008173 0x2ee0e685330a76 0x36406080830ee1) (w 0x29402d84a3018a 0x14ec2b28533170a 0x16c05d880b039a 0x2f600388828177))) (q (q (w 0xfa2062c4e5083d 0xc0c74140d58a6e 0x3762b5843e81b3 0x43e08781090385) (w 0x332a0aeccab0385 0x4d459f41638aba 0x31845eb8b2282eb 0x13840ba81778386)) (q (w 0x337415d417589ce 0xe6c15986350432 0x5fe50a8ad282fb 0x23f419682b104b1) (w 0x14dc498418185f6 0x6265878b5c8307 0x281a0c5c0830dc5 0x67648283830a4a))))) (q (q (q (q (w 0xd41ff86010845 0x129429b80d51aca 0x70a06ac3e509d2 0x1eea0d1c13f026e) (w 0x22620d2c7b90006 0x20120d3c8a70006 0x1f620d4c8010006 0x315a0d5c7db0006)) (q (w 0x2bca12acbab0006 0x13a409b8a5916f2 0x60e277818284b3 0x9c644f80031121) (w 0xc5a14cc9a10de1 0x14943ec42a38526 0x27543d942b38a3a 0xafe1b58d2e8577))) (q (q (w 0xb165d486ef1c15 0xb2e18980e31a89 0x344a1b0c0f71795 0x197450843678ade) (w 0xfa60e68362875b 0x104c65c8e9518f9 0x24642e78249090a 0x8ac1a285f7002e)) (q (w 0x245435484628493 0x24642e78249090a 0x8ac1a285f70672 0x101e335803c8493) (w 0x215420bc7b313aa 0x10ee124885909e2 0x92421d857b1699 0x92420b88588877)))) (q (q (q (w 0x216a20bc2491bfe 0xf41bc8667165a 0x1f4a227c249068e 0x12bc55689d1061e) (w 0x397c334885710aa 0xf422788650d6e 0x92420b843b068e 0xf433d8a10861f)) (q (w 0xc3c376866b10ca 0x105c333885b0c26 0x330c432430f8492 0x340c33586ed007a) (w 0x924333885b061e 0x31142034249882e 0x2084333885b061f 0x31143d743478492))) (q (q (w 0xdf438e44178492 0x1efc20b84068877 0x39a441b44178cce 0x113e6228379165a) (w 0x159223ac669104d 0x12ac2c880b917a2 0x19a444781d10bea 0x2e428689d08173)) (q (w 0x223c1bc8e050f3a 0x199c22784f30cd2 0x101c20b83470492 0x113e62287de8173) (w 0x21a223dccf9104d 0x11ee0dc847b05da 0x19a423d844f0f9d 0x105c05c866b007a)))))) (q (q (q (q (q (w 0x76205cc2490cce 0x143443a41d983d2 0x31143df41d983b2 0x1ebc4ea8474882f) (w 0x11ee36788fa88eb 0x105a23ecb1311f5 0x4f475f44178cce 0x2d401e4347868e)) (q (w 0x223c1b087be816b 0xd1c6228669113a 0xc244e943478cce 0x9241a3847486c3) (w 0x19a44464347880e 0x20ac18788a888eb 0xd1c05c86670492 0x92662288a88173))) (q (q (w 0xd1e29d85330025 0x2d2240c3870319 0x43456c448d93aa 0x264c3e444998fb2) (w 0x132e335803d0172 0x26f226bcb550de1 0x10a41ce44e5988a 0x132e2658a30873b)) (q (w 0x2d4a01fc545007d 0x1340a745058c26 0x328c1c9832d162a 0x714093831f0662) (w 0x8e407980e305f6 0x49c62880b90b6e 0xe3c0a245098172 0x14fe28484068a27)))) (q (q (q (w 0x1faa2b2c2f11925 0xb9c34b8acd0c32 0x174422c84208ad7 0x19a43dc4459883e) (w 0x87e155821e8ae3 0x90c095802d0d95 0x3424188831306ba 0xc7c198897b065a)) (q (w 0x269414c457d85f6 0x19ec2578c588533 0x16042d0896e8b03 0x199c454458186f2) (w 0x111c2998a628b07 0x19d435b890b01da 0x2cd42c0806081db 0x15c407684cb072a))) (q (q (w 0x1eec3d4803d0172 0xbec3de85711442 0x1efa076c03d0172 0x19ac07685818cce) (w 0x4be028812e81db 0x4ac53c86191cf9 0x17bc3ba87530d86 0x285c07580ff12a6)) (q (w 0x19d4335803d06f2 0x2e418f83310b6e 0x12bc3e180610472 0x3b42b8851d0f76) (w 0x3b628e857080c3 0xf403087571c95 0x132a095c0b90cd6 0x28843d4812b088e))))) (q (q (q (q (w 0x15c407687bd09d6 0x19ac01e82fb00c2 0xca2030c50d0172 0x3b617d832b025e) (w 0x4ae53c86671285 0x186335803d00c2 0x3284097c11d09c5 0x199c18787be8653)) (q (w 0xcba030c0610f5e 0xc7c198832b01b2 0xde455d858281b3 0x16861bc84068ae3) (w 0x184c4ed8e7112e5 0x16f65428a988b53 0x6c22e1c51d14f1 0x1aca2e5c0a30756))) (q (q (w 0x56c2e586f7070e 0x24c37b4107820e 0x8fa2e6c5cb030a 0x272c1e740198032) (w 0x34345ee423f868e 0x118e23185d0879f 0x107a2e8c52b0d1d 0x11622eac403150a)) (q (w 0x28e222cc05700c6 0xdfc3ed45ef85da 0x272c29980188bef 0x7400c46358a76) (w 0x36430d89d88033 0x18bc222463d8656 0x190e45c89628c83 0x6ee0dd851f0311)))) (q (q (q (w 0x222a28fc9931119 0x184284867393aa 0x18405c851f080e 0xfac2ea4509880e) (w 0x11fc2d843eb801a 0xfac119825717be 0x2e418f86670cd2 0x2f6c28445b18bea)) (q (w 0x8cc2d88bd90026 0xc7c12b8bdf08fe 0x199c33483eb0172 0x135444642578bea) (w 0x398c41343eb9136 0x275433384070a12 0xfb41ff83eb09ab 0x95c05c8061080e))) (q (q (w 0x19cc44d42578cd2 0x21409a843687d7 0x392c48f893d03be 0xc24334811b0a12) (w 0x46e12b8667080e 0x142472582511279 0x46e08d82570cd2 0x18405c86690a3d)) (q (w 0x19a462984d5080e 0x46c20380b9063e 0x754265411b80c2 0x328c05c838d072a) (w 0x46c20380610172 0x4d4474888a826b 0x18405c840706f2 0x192c1c541358cd2))))))) (q (q (q (q (q (q (w 0x17d409a83ff080a 0x257c203411b8236 0x344465141358172 0x16dc26884cf08e2) (w 0x2e40308127080e 0xfac03041d5826a 0x46c27684f109e6 0x7541964251880e)) (q (w 0x101c17d8251024e 0x209a05cc0610172 0x944257888d0a7e 0x13cc03081350172) (w 0x160a05cc11b09e2 0x13cc030840713aa 0x13c450680b90236 0x15e2030c0b90236))) (q (q (w 0x1a4205cc1c506f2 0x1c5a08dc381025a 0xcc462a88711b92 0x222a096c2fb063e) (w 0x1efa09ac7bb1326 0x264c3e087c319fe 0x19a43338e5f026a 0x4d6335803d00c2)) (q (w 0x1e5c1c681c11911 0x4d43dc8b3314b6 0x1adc334866b007a 0x76c68d8634826b) (w 0x215a0eac4f30d6e 0x215442f885b19fe 0x397c1a2813510ba 0x18433486eb0cce)))) (q (q (q (w 0x11fc53241358d6e 0x10fc5f086ad086a 0x199c59688b483b7 0x19ec2a18061149a) (w 0x1541558d4684a3 0xf407b89ce84af 0x19a433588bd1132 0x94609a82510cce)) (q (w 0x9443e08c0d0f91 0x16842a1813500c2 0xaae30687c084a3 0x199c01e8c950f7d) (w 0x4d43e4867b0cd6 0x184c4b28a968717 0x176c265c379080b 0xf4278c89909ab))) (q (q (w 0x199c3358669117a 0x4d609a8061118a 0x299c6d7820b04b9 0x19ec07b88ee84bb) (w 0x32dc00c450986f2 0x73428fc163195a 0x33e44b087df0a1a 0x13cc333850906f2)) (q (w 0x101c1c5813504a2 0x269c0f0825c84a3 0xd14333888f0bfe 0x944448860d10aa) (w 0x1e4209ac13500c2 0x6e410b42519c0a 0x9760da8c67042f 0xd5a09ac6690269))))) (q (q (q (q (w 0x166c64d8a450a42 0xd5e314867b0bb6 0x30d2284c3951839 0x249a0f6c61703da) (w 0xe3c0f5453f842a 0x1842ad843e83d7 0x351430e874c8ab7 0x39c07c8ceb1376)) (q (w 0x21c434b865b0cfa 0xbec1c18ce90d26 0x1a4c2358a2281cf 0x37b207cc38301ce) (w 0x19b45ca45798aee 0x86c4c845a1906a 0x1d7452242198432 0x16ec190421b86e6))) (q (q (w 0x293434f84c91aa2 0x16ba190c1270c52 0x20a2264c61711ea 0x20d22d8c8270016) (w 0xf22eac82f00c2 0x2e544ce85f58cde 0x71403088350c9e 0x2cf401681fe8c2f)) (q (w 0xecc4dd8e3f02a2 0xece30985b30e9a 0xecc325c66d1059 0x124430b800b104e) (w 0x20c441181c5092a 0xece03088350b6e 0xf230bc6130c95 0x44401e464f8ce2)))) (q (q (q (w 0x19c637c83790cdf 0x209c28e866b13a5 0x285a335c6690f5e 0x1b1c01e467386f2) (w 0x1a2630c86968cef 0xf1a30ec61d0d2d 0x6bc0d98cc90142 0x444240468f9bde)) (q (w 0x12061d4878a8223 0x2472348cc25077d 0x338c447882700e6 0x17e42a7830100aa) (w 0xcac197868b0be2 0x2ba452188f70fe6 0x49c4498867072a 0x6e40778e008603))) (q (q (w 0x284414587428657 0x1a7e1ba8b4f0782 0x48c08f80230d95 0x38a40a5815102e6) (w 0xd6439540238372 0x8c51c83bb05b6 0xdfc0dc816f17aa 0x5be1c4803c8047)) (q (w 0xf20b9c2030079 0x235401e41f783ee 0xd0e1a1803c8407 0xf218ec31d0079) (w 0x235c01e43599202 0x45618481148713 0xf2086c10d0079 0x44c01e410b8216)))))) (q (q (q (q (q (w 0x7f60fe803c8227 0xd321a0c3410079 0xc241a4434d8612 0xc6618c803c8693) (w 0xf21c3c3870079 0x2bac01e4037806e 0x1aa65e4803c8d4b 0x3a355cac30079)) (q (w 0x373401e400f8612 0xb5616a803c8d67 0x3f2363c3090e9d 0x1d4401e40fd8612) (w 0x1b6e4a6803c8da3 0xf236ec6f70079 0x36a401e46e78e3e 0x1bb61848e1a8dd7))) (q (q (w 0xf21b1c30906c5 0xc2448946f79d52 0x1c7e757803c8e1f 0xf2152c3090549) (w 0xc241f444998932 0x41e083803c8613 0xf21f4c5cd0079 0x198c4f3403d8222)) (q (w 0x44601480270982 0x173644b80611121 0xa62398c1231671 0x184c6ab8dc50fea) (w 0xa662f388dd0cf6 0x1e52399cad30299 0x102c18b43f987f2 0xf7c233440b81fe)))) (q (q (q (w 0x4cc3bd4741812a 0x14f400c47438272 0x384c5a445358a6a 0x34623a7c2fb065a) (w 0xe643a7475181e6 0x1d3e0f381e312f6 0x25da3a9c11f0d95 0x2c145da475785b6)) (q (w 0x142647386ef0a12 0x184c6ab8d970435 0x2cbc6e7421b8cf6 0x355c3298d9706a2) (w 0x29545f28aaf049e 0x149407346ef8cf6 0x152407c858481cf 0x1494349860b01ce))) (q (q (w 0x39e1c1831f0662 0x304a07cc53102c9 0x1eba0b2c7bf1282 0x199c3df8135061e) (w 0x256441a41358f8e 0x1f9c1bf85a8861f 0x70c07c88528eb3 0x230c1f283fb0806)) (q (w 0x17642ed84230842 0x60c2d184ef0eb2 0xc3a07cc66d1176 0x33d43d243fb810e) (w 0x1f9c0dc837f07f6 0x12ac51287a487f7 0xdfc0dc83fb01f2 0x1e9207cc1350fce))))) (q (q (q (q (w 0x13bc29c837b1c0a 0x193a1fdc1830b46 0x4d407c83fb06f2 0x127c1ad40f98cd2) (w 0x13cc03081da86b7 0x76e07c85690d6e 0x76c1fdc1cd03a9 0xc742868c2e83b7)) (q (w 0x2d4437844038d56 0x39bc6da82b908de 0x371434d44218c26 0x231c21044238c26) (w 0x27b441a8af71106 0x184c07c88971b8a 0xefc0ed837d1176 0xc3c0ed883505da))) (q (q (w 0x294436e430f83b6 0x291c431446f870e 0xb0c5d084231186 0x11bc13a82a910fa) (w 0x196c2868119114a 0x25cc53b869703ca 0x1de43098883118e 0x127e2b481070956)) (q (w 0x9d404683b7151d 0xeda2d1c46f031a 0x15e405280c10106 0xea42d1863502f2) (w 0xda41f484030696 0x2bdc00b89ed093e 0x20d419a87e7188a 0x3e444b88bb0c26)))) (q (q (q (w 0x1e942558569036a 0x76c09a830f0382 0xc3e04180c0826b 0x10120c8c4e90321) (w 0x56c21b434b8bb6 0x6cc0d788530142 0xea41db84550af2 0x1a940ae4403802e)) (q (w 0xd6c62f843e880b 0x166221fc5610b2e 0x13a41038a750152 0xdbc21d40a99812) (w 0xfa42e58386840f 0x186c6e08c2c87d3 0x1484344443b8c26 0x31847268b22893f))) (q (q (w 0x15c26f459989ce 0x23aa200c4010836 0x42421b44df89ce 0x295c1ad45a398c2) (w 0xf6234dc4e91aca 0x305c53c81ef08a2 0x1c6c39c861312b6 0xcb417489a10562)) (q (w 0xbec603861311fa 0x13a426e864f023a 0x19b445a88bf0972 0x21742ac86691186) (w 0x2a02355ca0318be 0x328408e87598ac6 0x1db63278a0310ba 0x1c942d180450fc1)))))))) (q (q (q (q (q (q (q (w 0x193c06f876d118a 0x280c42e84e90306 0x1aac00c4045901e 0x11602286ab9c9e) (w 0x35c20d80570385 0x1145c583ff0d36 0x1aac25283dd0306 0xd243d1404589d2)) (q (w 0x119c3118275053a 0x35c0e1803b01aa 0x1142db8a030cda 0x100432786690306) (w 0x1d6427484a507ba 0x63c28580128077 0xec7278a810dda 0x1f1c13b87a480af))) (q (q (w 0x20b410a885a81ab 0x189c11b89070b8a 0x1ae42db89fd0692 0x142c0cc80d5180e) (w 0x2de400e40d58822 0xec27480d711ca 0x164406a859281af 0x19a40208013006a)) (q (w 0xfb4327811500ae 0x158c7278a8104de 0x13a406b8cab0232 0x1142db8a030cda) (w 0x31840ae40358076 0xd601a810909d2 0x70c70685590039 0x6f472784c507ca)))) (q (q (q (w 0x106274803b006a 0x7c1c18df10f59 0xf945018781079a 0xd40de864f098a) (w 0x7e02084e90076 0x156426e80db0a15 0xec727801f003a 0x291445a401d89d2)) (q (w 0x393c00c401f918a 0x7600e85370a62 0xd63ec8e911951 0xbac28681190f2d) (w 0x1784190403b92c2 0x10418088908083 0x1192020c88b0cf6 0xc46e14045851e))) (q (q (w 0x184c562850515de 0x20401c86e280af 0x126405284a303fa 0x46440486350ee6) (w 0x7343528d5b0f2e 0x5c4446803502d2 0xe540208893051a 0x189c55740399122)) (q (w 0x143408c40d59a72 0x1e5c4c4888d01af 0x398c6ad8613016a 0x1042638039104e) (w 0xdea01cc88f072a 0x35401c40db8a1a 0xe61ca80411122 0xe42db8a83155d))))) (q (q (q (q (w 0x17d405a4039872a 0x3561508d388083 0x3332084c1ab0fcd 0x2ddc378411583c6) (w 0x63e20388a482bb 0x227a0ccc99b1149 0xde445280610696 0x8de0f58938837b)) (q (w 0x3b607f80ed12de 0x6640c781bd13fd 0x31244ef418f914a 0x66628e867306f2) (w 0x1c520dec3d10dc5 0x33a434b867f0c26 0x15241ce426f8d26 0x20ac37c87cf0b0e))) (q (q (w 0x37c588429d9052 0xc06053855e85d7 0x23ec5898c211c75 0xfbc52084cc8643) (w 0x11ea1a5c5490c56 0x621cec69d004a 0xd3419d43cd8942 0x26741688a908803)) (q (w 0x6fc411829c8823 0x70a14ec82b0f9e 0x149414e441b8106 0x192a14ec57b02d2) (w 0xeec395867f14ee 0x6e41e082e705b6 0x1ebc1bf831f1062 0x100401e44658d32)))) (q (q (q (w 0x17c2d281c3012e 0xea419f81b3058e 0x11943e7447b9436 0x11ec61184ef18c2) (w 0x73429c85690fda 0x1bba232c4650f9e 0x349c2a88bf9088a 0x16dc411883117ca)) (q (w 0x35ac3148391072e 0x1196232882088f7 0x28e4349867d0ad5 0x1f3c41188310df2) (w 0x14e40e889668a0b 0x259c28685048a17 0x11a43d7850b039e 0x7044ce864e8a0b))) (q (q (w 0xd6c2c8450b8f5e 0x1e3470a850a8ab3 0x1682282c5050a17 0x305c327455f8cea) (w 0x131465883d1105a 0x23c4232456b8202 0x37c33a81b50f5e 0x20a4282855f0ad6)) (q (w 0x15a42c84465803a 0x406282810108ca 0x20dc232c617049d 0x157c2b586710202) (w 0x12ac28541018a0a 0x31c2080c4ef0202 0x1d943d58b6d0a22 0x29c47f88231062)))))) (q (q (q (q (q (w 0x19ec080882b0a96 0x16241d9882e814f 0x4942a581c508f6 0x20ac2a580a709a6) (w 0x152456040a78202 0x404642882a8767 0xea4200864e88f7 0x100608e81271042)) (q (w 0x940a7804f0d9d 0x1444219840109a6 0x20c467e85871a66 0x71441b86751046) (w 0x11ec080882b014e 0x23416086f6809f 0x10443b78a9107ca 0x208471981cb1436))) (q (q (w 0x12403688150f1a 0xa743e78e53038a 0x20dc080882b098e 0x31a2036c06b014e) (w 0x1b3c3958cdf16ea 0x267407182ad1376 0x193c5fd83790d3e 0x13c23d88231062)) (q (w 0x53c03680250296 0x40441580a7038a 0x38c5fa88b88583 0x9a417d8a050d3e) (w 0x125c03c43e59696 0x71412186f10db2 0x30e429089988823 0x2d2c40e841105ca)))) (q (q (q (w 0x53c03682c104d2 0x12e44118831004a 0x11ec0e284c7053a 0x404415804f0a8a) (w 0x19d405388370802 0x6743d7404f8f5e 0x2082036c1011056 0x20b2053c38f177a)) (q (w 0x9433680cb127e 0x1384417811d0ede 0x20c45d98599167e 0x13c41484e71046) (w 0x32c2a18d748197 0xab434f80a70e3a 0xd340e28bfb0782 0xde403687cf0f5e))) (q (q (w 0x19d44118831106e 0x13c41481011056 0xa3c5bd815c809f 0x16e41e085210a22) (w 0xde44b08a11038a 0x1194027406d8cf6 0x20aa027c64f06f2 0x19a441a40a78ac6)) (q (w 0xd6c2c7404f809e 0x40633388348197 0xb9c18882930ca5 0x1546a3415d86ea) (w 0xa3e1b58d3c84d3 0x13c41386e90f5d 0x1be469f89dc8583 0xc4602788270f9e))))) (q (q (q (q (w 0x74425584e90b21 0x3602208c5610803 0x2a6c08e87af01ee 0x1196027882709d2) (w 0x1584274837b0621 0x20ac2fa84650f1a 0x119660688370582 0x119441480030201)) (q (w 0x13c41382c11056 0x234086818c88cb 0x13c374882688f7 0x19c02981d689a7) (w 0x20ac14e84d30332 0x20d441484af0006 0x14e027882700c2 0x1dbc11983df04b1))) (q (q (w 0xd6c1e785bd0832 0x17c43f68c5f09d2 0xb04415423387fe 0x20bc2f880530466) (w 0xd842fa405388ca 0x8ce41587af0a3a 0x2fba12cc9e30775 0x1a8c38986590e7e)) (q (w 0x264c2fa429d9736 0x208402788270f5e 0x14c2a184dd027a 0x14c274823280a7) (w 0x17d2029c04f104e 0xc2ec882b0332 0x209c02988290b62 0x138a029c101009e)))) (q (q (q (w 0x14447e4101826e 0x33a4076405192f6 0x3b61bc867305f6 0x4de261844b0e51) (w 0x14340278361104d 0x14e2fa87af00a6 0x19d40ea817b0269 0x2bcc59d89450c02)) (q (w 0x13c3f6853b0a66 0x331c2b084e900a6 0x2efa0eac56109d2 0x385462f882f0bb6) (w 0x75424784ab06b6 0x3a120eac053105a 0x184c74989fb0b66 0x75441581c5160a))) (q (q (w 0x20b441188310d32 0x131c027882700a6 0x26c441341d58f5e 0x20dc029882d009e) (w 0x1434522423383aa 0x1bba160c053105a 0x1843178835172a 0x30346df882f0e92)) (q (w 0x20b430988231062 0x176c2ea436180a6 0x112e029882d172a 0x7041b087cb1219) (w 0x29c1bd878d1c2a 0x29144d18dc50a4e 0x13c41388231062 0x20ac27487af098e))))))) (q (q (q (q (q (q (w 0x20b4309844b0466 0x75441b867b00a6 0x29e0ea88370582 0x108a0eac35b11f1) (w 0x268c4f68acf1aae 0xb06309867b0467 0x14c41684d5080d 0xc41a8061105e)) (q (w 0x29c414804f104e 0x20d45ca85b086c3 0x29c1b0882b0cd6 0x13e188804f00a6) (w 0x38e2029c5671a81 0x2cc47e87090726 0x1617d8005019a 0x29e1cd8a1912f5))) (q (q (w 0x33671586cb0589 0x13c040807b1109 0xb1616882ed017e 0x34b2188c5f51281) (w 0x303452a8da1072e 0x19ec4d186291ad6 0xe6e32787b886c3 0xc46188844b8016)) (q (w 0x23ca232c2b70c8d 0x27cc5e244d38c52 0xe6a270c9411b3e 0x5c42fa87bf0582) (w 0x1f0c3da869909c2 0x19f465d439b871a 0x170412b85be89c3 0x18d420845058ca6)))) (q (q (q (w 0x1bc456b84690f7a 0xbc416d87870e3a 0x1ed439a86530ca2 0x1542df44118f86) (w 0x1c5c32c860f1182 0xde45668693142e 0xe6c1d487c880ab 0x1e1c17785288737)) (q (w 0x11a628e89d685df 0x142e08f81230d7d 0x28146b7804d0165 0x22437d87070a16) (w 0x22628e8854809b 0x215a059c9d51131 0x157e42c88550006 0x70a026c2fb0099))) (q (q (w 0x1d5c284456b8266 0x2b12284c1c505f6 0x994027458f8c26 0x2d8c57780e884cb) (w 0x16662f6800a81d3 0x29a22d0c613111d 0x2aec02745b187de 0x149434b438b8716)) (q (w 0x98402745c58706 0xe4c1c78b4884c3 0x87e10f897a8bab 0x54408f81231a85) (w 0xab4412460f8296 0xf0402583bb0656 0x3bc1bb81510296 0x185e07889dc8657))))) (q (q (q (q (w 0x144325c02d1c21 0x88c1c3466b91fa 0x8861a082210672 0x1eec2fa8d7f0895) (w 0x112e20387c7177a 0x15d43b483ed15fd 0x1efc005859b0f76 0xea432785f50f72)) (q (w 0x9d405082348ce3 0xea42ba81410366 0xf416486ae8d37 0x20c05f403d8a7a) (w 0x15dc5918194817f 0xd046b18670832b 0x1f0420387c70896 0xfa404181968593))) (q (q (w 0x15de2778b728897 0x562338c4070f8d 0xea40d986b30146 0xc7c10b8d9d0ad2) (w 0xb240dc8699036a 0x1a7638f818c82b3 0x245a0accdd302b1 0x22320acc1590682)) (q (w 0x358404a800b007a 0x1a6c4588d4b1136 0xd9c33b85790d66 0x201c3cd83a9191e) (w 0x7040da81590fba 0xf616481b9038a 0x30c411a80a3017d 0x2fe3b1808d0272)))) (q (q (q (w 0x2c0acc64f1119 0xce41a188b11ac2 0x4f444d83a9017e 0xd041108388817f) (w 0x1e6c3b183a9017e 0xe240e140bf8fba 0x8861d483410442 0x16342fa86011289)) (q (w 0x121404b818d0a72 0x1ad436e838708fe 0x296c086801107a6 0x1e5a008c1b50ad2) (w 0x1e7c3cc87a51cea 0xbdc1f080470106 0x2640c6831906b6 0xd0c0088013068e))) (q (q (w 0x70c22a810d0442 0x15a409e81390266 0x7140dc803d017e 0xea40da82c90382) (w 0x443be89f48023 0xea409c81330442 0x6e401e80bf0ad2 0x6d416481c1038a)) (q (w 0x1adc32781088023 0x4e2b487cd1572 0x14c41cf81671c45 0x9e420381090a6e) (w 0x9fc28385ca808f 0x26402380128133 0x422009c3a90ad2 0x13bc12e4047880e)))))) (q (q (q (q (q (w 0x4f40998013008e 0x2fc00882170ad2 0x7040e281b9007a 0x39ba008c1b50592) (w 0x6e43ef8013997e 0x1bac02785690bea 0x39ba01ec0110752 0x7941dc89ed1c4e)) (q (w 0x184c1bf82ed12e6 0x1efc4a087c30f52 0x1a6418f803d0f8e 0x1bac02780610bea) (w 0x1ee201ec0110752 0x1f1c3dd80030aee 0x4e009804e808f 0xc0098577111d))) (q (q (w 0xea42b486eb0bea 0x1c7c37585f5026a 0x1e6204cc3a91c86 0x11c0e080990896) (w 0x5c0e1803d0e3e 0xea4721813d0266 0x4403081b50ad2 0x4e0ca8012808f)) (q (w 0x2df4086800b111a 0x22a444d8763011a 0x7040e2879b1162 0x1bac09e85f500c2) (w 0x26600880470752 0x1e1c3dc808d0025 0x1ef45dd81c70016 0x1efc3dd87850da2)))) (q (q (q (w 0x4cc37580990f8e 0x17d403083a91c86 0x5a4023813d0022 0x347c60587bc8027) (w 0x4e02380130133 0xd1a01ec03d0131 0x70c04b818d02d6 0x16941c3871f02b6)) (q (w 0x323c2b481df035e 0x6d41d48e431642 0x11e01e80110026 0x1ee4005880d0f75) (w 0x15e42378cdb0a7a 0x1b445dd81c70f0e 0x5a403087c70f7a 0x62a05fc1b506ce))) (q (q (w 0x43423d817308be 0x24c6a583590f6e 0x7040e2879b0af2 0x77c36e8387017e) (w 0x390c5908c8f06ce 0x6d401e80470752 0x4400986db0bea 0x1e9400187968023)) (q (w 0xc443dd40138f32 0x4e45448e16807b 0x5bc04983590ee6 0x65c0c240478406) (w 0xa7c01bc08d006e 0x1dcc2fa888f017f 0xcec09c81330932 0x200433d8047061a))))) (q (q (q (q (w 0x2fc19d404782d2 0x80c44e830d0cf6 0x2fe402810d0bea 0x1b9c3bd80591c2d) (w 0xcec19e830d0126 0xc40280bf0e86 0x69c00984ab008e 0xf40e08675036a)) (q (w 0x24b2023c64f0022 0xcec186820314c2 0x4f42b186a51bce 0x7143cd4047808e) (w 0x71c3de40598f0e 0x134c45540bf8382 0x1edc7568cf31722 0x17d41cd81c51166))) (q (q (w 0x82c1c6830d0406 0x1a946f3833d0676 0x4d60238011027a 0x5640b3cba50015) (w 0xf40e2889b0bea 0x19c2023c047026a 0x4d6023827b038a 0x70c05184ab0065)) (q (w 0xce40998139057a 0x43401b4033874a 0x4cc09c83870386 0x4d40da8033002e) (w 0xde02386708067 0xdc0e084070f49 0xce0238033006f 0x221201bc047006d)))) (q (q (q (w 0x206418682030dce 0x177c607410d8676 0x68445d82c5009e 0xcec18685f50126) (w 0x2a2c05088c30c52 0x2064467810d002a 0x11c0198037080e 0x1f1a00ac011036a)) (q (w 0x6aa019c7e70372 0x101c01940378c9e 0xcec09e8036808f 0x43600a81b90132) (w 0x17d43ef85eb0581 0x1f8c3ea8135809e 0x1b6c6b587e082b3 0xe3450187d902b2))) (q (q (w 0x1fa40868037027a 0x5404c80110372 0x4f41cd833a806f 0x11c01b803d021b) (w 0xd0409a4015802a 0x1fa43ec87e30faa 0x541a180330022 0xde0dc80991406)) (q (w 0x3a5c023c3b111b1 0x1f7c2f58a771cde 0x1f541a0804f0bea 0xdc3ed867b0fc6) (w 0xcc00881b90fd2 0x1ee201bc0150686 0xf43d48a031896 0x26401980370f92))))))))) (q (q (q (q (q (q (q (q (w 0xde00a83430022 0x63429d85c90ed1 0x1e141c385a5012e 0x6cc02f82c70da2) (w 0xcfc35281690ac6 0x2dc37b4097827a 0x5cc230845f054e 0x1b443c28cdb031a)) (q (w 0x2940af816f0126 0x6cc0d7814100be 0x4f419f86a502d2 0x1ee40238b1c80bf) (w 0x17c2a1864f0cf6 0x25c05f87bd00b2 0x1f243d681b50736 0x541a187c7007a))) (q (q (w 0x34d201ec0370022 0xccc0d6404787a2 0x20c21e405f8362 0x56c0bc80c10a02) (w 0x159c052805300be 0xc3c21b40538956 0x1c7c0c3815b033e 0x642ca809509fa)) (q (w 0x12ac0ab80530c6a 0x1ae400b8037036a 0x14e00880150686 0x4c00c866f0305) (w 0x4a02fc5630aba 0x17c2c984e909de 0x17d43ce405f8c6a 0xdc0da805e812f)))) (q (q (q (w 0x70402980110d72 0xde00a8343007a 0x14341d88dcb1311 0x6d424785951cfe) (w 0x36d4309809680bf 0x17b401b856700be 0x1ae402987a50f4e 0xd0402783430022)) (q (w 0xde01e81c1002a 0xdc2fa86131151 0x2362029c03d038a 0xb045a883b10436) (w 0x195c2fa88a9165a 0x13c6b382ed00a6 0x22cc456886f0682 0xd0c01b88b10022))) (q (q (w 0x4601e81c5002a 0x1d7200ac34f050d 0x1aa424c4037889a 0x14e35b855a807b) (w 0x38b202cc0bf00b1 0x13bc53840978bb6 0x2fe735823e816f 0x1dfa09ac4e9087d)) (q (w 0x1845c341578c0e 0x5ae1e2863682b3 0x41a0b7c3c50529 0x18c4320401b8036) (w 0x5ce302843a820f 0x16e20bcc56f08a9 0x72c1f441878cf6 0x63633a81da8317))))) (q (q (q (q (w 0x163a0cac1cb08dd 0x79c0e941978bce 0x44607a8110833f 0x28da0d0c5db14b9) (w 0x254455141a78b36 0xbd402741ad863e 0x74e0fc804e8367 0x13a0edc1f7009d)) (q (w 0x17cc02741df8bfe 0x7e62fe804e83ef 0x13a10bc5f9009d 0xbcc027421b868a) (w 0x21e043804e8443 0x13a040c081009d 0x1fc027407b80f6 0x7f60fe804e80ff))) (q (q (w 0x13a11ac341009d 0x89c02742238446 0x8b6116804e844f 0x13a115c22b009d) (w 0x80402741fb83f6 0x216042804e8403 0x13a114c229009d 0x97c027423f84b6)) (q (w 0x8e611c834c809f 0x2aa0ddc0f10375 0x12f41df40ab8c0a 0xe0408a824e84b7) (w 0x97611585d2822b 0x76212fc3ad12b5 0x308406641d986f2 0x11b4214829a819b)))) (q (q (q (w 0x26242ab42798b16 0x26ec66f427b8b66 0xa560d3835504ff 0x1963ef80650f39) (w 0x3cc0a680270629 0xa6e02c8150829b 0xd9419981d304c1 0x11ca08bc085022e)) (q (w 0x74e37e86c305fe 0x23c0d980810191 0xddc578832a811f 0xa9e0dc829f81de) (w 0x1f1c3f38033189d 0x1f9c36b8022857b 0x1b72011c7c7118e 0x1b2a160c20307a6))) (q (q (w 0x22fa162c3531cf2 0x1c32163c8c700c2 0x8a164c20107ce 0x8e3f388830a56) (w 0x2812179c5631115 0x197c09389c70b76 0x7ce01681f285eb 0x11fc2de8bdd0385)) (q (w 0xffc69c85f10542 0x22a45d28c128543 0xc3e2f581d885ef 0x17040f2862b0845) (w 0x8542cd861316b6 0xc461c783930bc6 0xc5607b866d1119 0x31610b83ff0189)))))) (q (q (q (q (q (w 0x64e60e8b8f0325 0x59a18cc44d1a01 0x87c37241678bea 0x1441dc868b17e2) (w 0x87e1c982fb10c2 0xb5c6b482b51309 0x134423884ce856b 0x25743958dac85af)) (q (w 0x97e12f861b05c2 0x7de11581f70ba5 0x91a195c07b154d 0x25e2123c07303ce) (w 0x159c00c4333842a 0x14c41ad43418bae 0xd0e27785970b26 0xcf21a2c5751191))) (q (q (w 0x4fe11a8229027e 0xd3642a800b10ad 0x10ca1a7c5751681 0x8d45de43659aba) (w 0x260428e80ec86cf 0x3d41ed8d3481db 0x30e70080c28713 0xe7e0e280110f65)) (q (w 0x161a1d2c4fb1b49 0x219c1598e9104f2 0xee61f885be875b 0x15602a86190e69) (w 0x19645f884ad01d1 0x1042074c0fb0cba 0x2dc404740fb9b8a 0x2ac44ee43c58a66)))) (q (q (q (w 0x17d43df43d38fa6 0x1954235897087d3 0x1cac1d78355055e 0x72c193865487e3) (w 0x474395872f05b6 0x71415f88ed1c02 0xe3434c87b30d2a 0x10461788528864f)) (q (w 0x1cac36a835503a5 0x3804088804b00f2 0x3dc15f88ed02a2 0x6d40e584110f0e) (w 0x189c193813d068a 0x6dc34c838d0d6a 0x74e2ba8cbd098e 0x1e1c09e81cb0689))) (q (q (w 0x12c03c43278f66 0x30a40a886d90222 0xc9c0e280f711da 0xc9e26381b718f2) (w 0x10441a281cb0f3d 0x1ad442e8627027a 0x15d4193838d03a6 0x1af41a782ba83a7)) (q (w 0x1b641f88c28864f 0x1e418984c10a1e 0x104417f84b31cf2 0x444025862715be) (w 0x380415f89f5160a 0x314404c87e102a2 0x74c07e87a90fa6 0x6dc34c88950aea))))) (q (q (q (q (w 0xd3a03cccbd098e 0x1e442c80fd8d7a 0x27546cf40798cea 0x1e603c81d39b36) (w 0xfc626387c301d9 0x10de70080b10e2d 0x2b4c21b860515c5 0x285415f814b0c1e)) (q (w 0xcc41f881c501ee 0x10de6cf83f1863e 0x17741df88bf0485 0x1b2c132847305a2) (w 0x48c08f806b0df6 0x38040a8850b03c2 0x3dc50a89cd11da 0xfc42ec8437038a))) (q (q (w 0xc7c1a4833105f6 0x82c11f411f8cea 0xe341d1897b0366 0x474397423f802e) (w 0xcc40bf814a87e3 0x8fc1f8417f863e 0x1641d8808711fa 0x15d438b817f036a)) (q (w 0x273415f837503c2 0x1ef43638bf111d2 0xd2408f88ad1156 0x19d403c831f05f6) (w 0xb241f382ea80b3 0x1efc0e181f9010a 0x1ecc2658be31aa6 0xa4c2d581c880f3)))) (q (q (q (w 0x102c18b89490a4e 0x3dc1bc89d1154a 0x13a42b08079023f 0x1c3c0b181d480f3) (w 0x2574205826f0a1a 0x1ea45f88379115e 0x1e458082fb0f82 0x1e603c8db91326)) (q (w 0x354c0e183e71621 0x1764274856117c6 0x264c46941c9980e 0x1e46cf80f70392) (w 0x4f4397405980b2 0x215434c8bb90752 0x1e5c313841080f3 0x1a645dc81cb13ea))) (q (q (w 0xa7c3ec85e100f2 0x224c0e288671122 0x16444687b910aa 0xe3c173824a80f3) (w 0xbec70487ff10e2 0x7260e28a150162 0x2fd438b80e302fd 0x28540e4837506d6)) (q (w 0x1e40e4c2fb0162 0x219c44987b9038a 0x1e602c888d1122 0x6e404781410fb1) (w 0xee4222408f836a 0x146429686610e6a 0x24141478aa5104a 0x206c3ec8d550646))))))) (q (q (q (q (q (q (w 0xf0415682d105ce 0x70c010808f0776 0x224c00b8be31aa6 0x1e5c25584e910ce) (w 0x602010c5e11c0a 0x143408e8acd19d2 0x784200823f0d1e 0x1f640e680f301c6)) (q (w 0xbec72b887112de 0x21c01088550692 0x224c33a8e050f2e 0x1ee4274856110ce) (w 0xde402c889100f2 0x16645080ec8043 0x1ffc4748e011bf5 0x71407b82bf1c12))) (q (q (w 0x2c45086990f76 0x74c005889b06f2 0x23e08f87bc80f3 0x1eea03cc02100f1) (w 0x1e400180ed823e 0x6fc1d640798042 0x15fc67441418fb2 0x192472241818d3e)) (q (w 0x27b417e83790596 0x2674156869f0e56 0x27b43098bfb038a 0x2674156869f0e56) (w 0xf920e9cbfb038a 0x49c45787e5142a 0x22343dc81c503a6 0x224443388930d32)))) (q (q (q (w 0x74e01080791116 0x1cac04980a30029 0xb4415680c9018e 0x1a7c4ce83bb0fb2) (w 0x219c4498017053e 0x3904395401586f2 0x95211fc28f0626 0x3240638095014a)) (q (w 0x18fc75e40a5839e 0x6cc110828713ea 0x6e43ec8179014a 0x12ac04381cf002a) (w 0x5c34c8e050f2e 0x21541d4856906f2 0x133c16b8554802b 0x1d8408d865b0cfa))) (q (q (w 0xe3c071881317ea 0x22bc5f887e5029a 0x5409382fb1946 0x219c44986990f72) (w 0x8403c888b1122 0xb2200ac1d30af6 0x604221402183f2 0x257401682fb081e)) (q (w 0x178400a40a5915e 0x334a00ac0791122 0x1e62cd81a707ea 0x6c425084a7078d) (w 0x1cbc31f813b018e 0xf041c682d10d6a 0x216a0c0c1cb0776 0x39407a82950bea))))) (q (q (q (q (w 0x2ca44fd846d026e 0x1ecc42c8089038a 0x6c600581b70662 0xc7406f87290da1) (w 0x2c6c1b4837f03b6 0x162c2a1827908da 0x313428e8b050b0e 0x74e0088235002e)) (q (w 0x1f74125c37f0c2d 0x541b381b084ab 0x4fc35e81d28363 0x19d40d888ab10ba) (w 0x6c600581b7002a 0x69c60180e504fd 0xa240d641d386aa 0x52c5ae811d14d2))) (q (q (w 0x187c6e88294835b 0xd5446e81ad01ea 0xe8a0d6c011034e 0x5c3588be11a62) (w 0x9b4307427f8396 0x9b618f833102a2 0x1b1418f83310411 0xfa2104c51d159a)) (q (w 0x3a9a149c209038a 0x166c5928031136e 0x1bfc0588cde852b 0xdf43e081f1038a) (w 0x1a5c14a8bc70062 0x2b341498b310c26 0x9fa149c51d0d8a 0x38143cd80870aea)))) (q (q (q (w 0x1a5c29587dd0f7a 0x184c4f68c35052a 0x22b445585f51152 0x5433a86bd0526) (w 0x76c18e41b18362 0x1ca458d836901be 0x27ec248854304f2 0x1eec35e851d1d26)) (q (w 0x19d411a8011160a 0x21ac4508805002a 0x9fe0d8800b1136 0x824248861304f5) (w 0x2c1428e8e9313f6 0x9fc1a687bb038a 0x2c44d886b1142 0xfb472441b18362))) (q (q (w 0xe6c19c820b0c4a 0xfa43d987c1046a 0x1c7c04282c88413 0x9fe0fc8cab080a) (w 0x261c1bf80e913b9 0xe3454f40e98a56 0x3ec14084c90527 0x2374309859b13da)) (q (w 0x3a43d4827f0f7e 0x158410487c10f86 0x3a600a81b10f6a 0x371439e84d70cad) (w 0x82627a83d281f7 0xc745d08a95070d 0x1a5a13fc71f0406 0x141206dc25101b6)))))) (q (q (q (q (q (w 0x27b406d837d0e6a 0x265c46e859b1b8a 0x6dc42e885b0412 0x17d41b38b270016) (w 0x136206dc4e90ac2 0x15840e68163070a 0x9b2128c4e9002e 0x2fcc1da82f10976)) (q (w 0x2b9445f88b71732 0x9b630386c51656 0x381434b80d70f11 0x184c60289ed052a) (w 0x9b412887e10fbe 0x3a406d824b0bea 0x540d884e90ac2 0x2334344874c81af))) (q (q (w 0x1fec39a40db9b46 0x12c45f98aef16c6 0x2f9c29584c30cb6 0x7f413f40e981e2) (w 0x4242fb8a9281e3 0x132438d426d8cea 0x166c0d686cb0c56 0x27b40088355034e)) (q (w 0x6b674083d70c26 0x22740d680e50881 0x228411a80110bea 0x1b720d6c00b10d6) (w 0x28404980c70442 0x70a050c0870a02 0x6c050871f0dc6 0x381400984ab010e)))) (q (q (q (w 0x27b41e881e1052a 0x22743098e81186a 0xd342b481cd0bea 0x19d412581ab035a) (w 0x2c3dd88a10352 0x2c0d880d7113e 0x17d460340d7802a 0x17d206bc01501ae)) (q (w 0x2ee40c041a9802a 0x21c3dc8295038a 0x2b8c61a89ed0f2e 0x21540d4888f0c26) (w 0x178444980150d32 0x60606b888d1122 0x30140188b6102d5 0x166c59285110a42))) (q (q (w 0xf444782d50c26 0x4fc11a80110bea 0x224c00a81690302 0x35c44688910bc2) (w 0x60606b888d0282 0x117431f89fd0a81 0x73c08c80c9018e 0x21c25584e90ac2)) (q (w 0xeec1688797071a 0x3a440dc8a3919ea 0x6043dc82510fb2 0x246c140c781ae) (w 0x23c40128105096e 0x1b72004c1a7024e 0x4cc11181c30406 0xea448b833900c6))))) (q (q (q (q (w 0x223c0048855046a 0x1ee40e2834b0bea 0x219c4008015111a 0x22442f080c71116) (w 0x6f208cc16901ae 0xf40e18b2503fa 0x12ac04380a10036 0x6d40e087970ad2)) (q (w 0x5a443388010012 0x1ee42f080970b36 0x4cc07881c28013 0xea448b833900c6) (w 0x2442a82350ad2 0x5408c85f5111e 0x2244063888b1002 0x6fc71a400981ae))) (q (q (w 0x19f4296816a807b 0x29dc34b8031012e 0x17844498b2512e6 0x18e44786130b36) (w 0x38413383931c3d 0x6e42f081270fca 0x3a442fa806281e3 0x224400a80090fb2)) (q (w 0x2606b80c71116 0x564558e751135 0x1964695862b0771 0x1a5c34986190f2a) (w 0x18e28e89df119a 0x85c08f81990f79 0xe3408e8282818f 0x174c105897b140a)))) (q (q (q (w 0x85c3d980d78aea 0x4bc0a5411987fe 0xffc42c81c516fe 0x21c14d411f81ee) (w 0x2b9438b412f80d6 0x25ec1c983b102fe 0x984132820b05a2 0x24cc14881e1025e)) (q (w 0x85c15f811f11d2 0x179c026411f81ee 0x2e940e281510222 0x46407b811f1276) (w 0x19d419880c70692 0x85c12e85b70d32 0x662026c00907fe 0x31e0478009042e))) (q (q (w 0x16600580590699 0xb8c07580ff08a5 0x12bc5e580670b86 0x44649d85e7113a) (w 0xd74058817f0e2d 0xbec07b81c5057e 0xd344508059113a 0x23c06381110016)) (q (w 0x31c4a04059809a 0x23e02687bb0016 0x2c44d81c500ed 0x1de07b80090456) (w 0x31c03b89d51749 0x1360268059011e 0xc004848701d9 0xaec42c404d809a)))))))) (q (q (q (q (q (q (w 0x125413d89fa80b3 0x17d44cb858b0922 0x21643d981c50112 0x70a03bc1b70662) (w 0x3a9409f8339022e 0x85c03b82350456 0x1de263804d0012 0x22603f80850385)) (q (w 0x72c04981b30191 0x1b2416d873c811f 0x32440f886fb0e42 0x169c0188dc50d2e) (w 0x21b45988bc70c26 0x1b1456687bf1282 0x1a141c440c78a3a 0x1c7409b86f10e6e))) (q (q (w 0x2c1461c849119be 0x31c0e28e930162 0x1b14566831f0662 0x134063c5f50a3a) (w 0x23c3cd407780ee 0x1944329848f05e2 0x1a9404486ad0c4e 0x22a45d2861304aa)) (q (w 0x15d443e8ab90bea 0x19d435e80770f7a 0x1de0268009002e 0x3302064c93b0699) (w 0x44611a80ed8456 0x44406385f50191 0x31e03b804d0012 0x13406381671135)))) (q (q (q (w 0x4ec6b6407780ee 0x31e204822d00f6 0xb940e080b101f5 0x27b418f833105e2) (w 0x1dc24380088193 0x4460888008822f 0x1342fa4119809a 0x1b74110881a823f)) (q (w 0x21c050808f0386 0x4c2b4801b0956 0x5c0d280c9039a 0x15ec2af88a1009a) (w 0x184c08c85e704da 0x45c33a811f113a 0x972026c0770006 0x1de00483ff042e))) (q (q (w 0xffc03b80d710a9 0x1de0268009042e 0x40c33581eb0dc1 0xecc71b40a1805a) (w 0x7ca01ec03d1c42 0x27b4170828f0c26 0x1a7c16d87050e3a 0xde40e287ff11f6)) (q (w 0x1600280a08193 0x1dc44580c90f71 0x13444688671126 0x1c2c09489ba8143) (w 0x2a9458885a081af 0x2341b180df0086 0x18d454781330386 0x21c6f18d0f011e))))) (q (q (q (q (w 0x7442b482170956 0x36dc70287d90f2e 0x8ac050801706f2 0x10e02687b90012) (w 0x268432d82e31171 0x184c1748a770afa 0xbec4ad823706f2 0x2c54171865b0236)) (q (w 0x38c50282b10143 0x328c6ca812701e6 0xbec3dc80771116 0x242db804310aa) (w 0x10e02688671126 0xe840d182030281 0x8d41158339067a 0x10c0268009002e))) (q (q (w 0x27b46e3865080ef 0x189c3098adb0b66 0x17d4356888f1296 0x2ee443e86dd0512) (w 0x71435e80b10282 0x19d403b88550f72 0x224c00480170d32 0x134446804310ce)) (q (w 0x40e021811080ef 0xeac0518221059d 0x23ea088c63b044e 0x71416e8b4b040e) (w 0x23c3dc848f024e 0x21c08886dd0512 0x219c4498009002e 0x45e02681410086)))) (q (q (q (w 0xf042a485451b61 0x126c24b80b10b12 0x45c3cb81c705e2 0x222c44688671126) (w 0x134081885500ee 0x45e004848700ef 0xcac34e83c50385 0x1b741c381b30126)) (q (w 0x4440e785690036 0x1c5c50480d68233 0x2c4289814f004a 0x35e09381c105ca) (w 0xe4c0a78a0901c1 0x46408480350372 0x1ee409380d70f2e 0x242db80170cea))) (q (q (w 0x1dc02188671126 0x45c445810310aa 0x8e45de4009809a 0x10e33a8326806b) (w 0x227c026c84b0e55 0x19fc2f685991cee 0x1a4c0f1860b0cb2 0x10c28e8379041e)) (q (w 0x52021c0090d32 0x1af40218859069e 0x2acc73b40158cea 0x2433a86bd0aea) (w 0x2fc456680548087 0xde462a88cd0b86 0x1664021889f0a3a 0xc7c19882fb0bda)))))) (q (q (q (q (q (w 0x28ec004801518ee 0x104c6a94015802a 0x20c03e81c30202 0x15609e83448087) (w 0x1a5203bc0eb1cf1 0x25640da823f00aa 0x1a641bc8b571cee 0xc0db80090bca)) (q (w 0x47440b40d7802a 0x542b080d70ffa 0x6d402a40d78012 0x386004837912b2) (w 0x1f04070899310b9 0x8fc73b40d781ae 0x1eec07b8c1f06f2 0x9c42f288a10d32))) (q (q (w 0x2406b80150006 0x78c4b588ae81c3 0x327429f804b004e 0x38417d82150ffa) (w 0x9c443588a105da 0x2400a800301ae 0xdc433f8b1c802b 0x4f450987b281af)) (q (w 0x542ba8e8d023a 0xd633a803481c3 0x38607088590012 0x25ec33a86bd1565) (w 0x1b1403b82cd0aea 0x32f428e80d718aa 0x240708c3b05f6 0x52070c0e11476)))) (q (q (q (w 0x662070c0e1090e 0x54622889d0be2 0x242cc80e11136 0xce42e389f48207) (w 0xe342af83d11622 0x36b4457889d1292 0x3dc2b48c4506f2 0x15ec17687bb0472)) (q (w 0x2433a85990206 0x389200ac0e1002a 0x38610a832f0526 0x40e0e189371931) (w 0x52419683031c31 0x3274039806f028e 0xe341294117842a 0x147417683bf0b0e))) (q (q (w 0x46e0b980fa8233 0x14fc64e862d004e 0x17b414082ed0666 0x2acc3d987c1023f) (w 0x147456686c5189a 0x1af408c8011038a 0x15d400a80090cea 0x19d435e81188253)) (q (w 0x19341fc41198012 0x17b428e84690986 0xcbc0258cc4825f 0x83427f8afb048a) (w 0x11dc0ab86190aae 0x14744288db50b0a 0x4ba099c2ed0f6a 0x4be24881d70962))))) (q (q (w 0x2d1c31e848b1989 0x2acc1408133025e 0x1a6417681bf159a 0x14742f686c5098e) (w 0x541cf8118825f 0x71435e812e8267 0x4cc00485b70cea 0x15d400a81290232)) (w 0x233 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123703179010133),(2,144296672935282762316802668069547252318229),(3,14563614787),(4,140201960611880),(5,66527433515093),(7,116558702747701),(8,12281348129),(9,9150598488138068394000),(10,1148534461332889653),(11,163),(12,14631420108),(13,77077212075463598836686900),(14,15101255893),(15,1144040764490956892),(16,1031405687656194088),(17,1116978477951549525),(18,17593863946245),(25,136349911810081),(26,9408807852125190529065),(27,2150173130585465956271489454456860),(28,7821991510931617013785),(29,557138005263216900611787530269),(30,32040113279987427938926621),(31,53332421566486),(32,436896446344929305),(33,999917327058346121),(34,468429893160804397),(35,13221191765),(38,2555846084784310754682576977707052),(39,8560081975006121230376),(40,34088551882759),(41,140204444491995),(42,1148544363246575776),(43,2150192940044019804427009216806941),(44,1008906377793814581),(45,1026907036435193956),(46,8191210140627507470471),(47,9445746397709762961441),(48,2040039),(49,257522661700999884519302643716),(50,1026901535856230416),(51,53332153114692),(52,112710479126663),(54,4685950429613470949401),(56,4058752127208774164559),(59,50583239565331),(60,3635421659530673657595164001299092140122701849),(61,79723788034088),(63,9195020328),(64,79723788017704),(66,9195003944),(67,9731907624),(68,9799016488),(69,69827176153135),(71,7674624743720103247912),(72,71334740884036637108084869),(75,56631627538511),(76,15033663521),(78,66800826311576018872311944),(79,5476443726140886613743508215889926),(80,9683585803751587992259435634071719893858972221444),(82,17614299425297165340258961291275894808),(83,572024226576769071),(84,77380403053824951515848824),(85,2576168109979897117370148754767916),(88,3691372576),(89,9371900821841197309977),(90,8412152194057900466201),(91,1153045213960839328),(92,572010482681421849),(93,8412728729034286047332),(94,16644776003),(95,8302030241950000717958),(97,9683596925539139045952161058921978751829556756484),(98,571993588077164196010753327144),(99,1040449721154461736),(100,32040113279987427804774425),(101,9445746397716005208280),(102,2576128489248662430008816125026322),(103,436879403646312473),(105,414377896640176147),(106,1144041314314805454),(107,53332018683957),(108,32038821863774984626946052),(109,14610298734672945365052),(110,1153061707776221399),(112,77077211823232326715121686),(115,3579060193707361107997),(116,4503229787091242309366191227117593),(118,1148544910922014760),(120,299613529841702942838041583641),(124,1148541614333001848),(125,2190762711917916460146935384621100),(126,1148554259455467703),(128,999917328065290387),(129,999917325649068164),(130,207993875794555023565875363844),(131,4685972954210288287802),(132,9150598488138068492316),(133,117107988783156),(134,968375087236325400),(135,117108525670534),(136,1148544910317723688),(137,117107988668468),(138,4685941398223551012872),(139,20106662772049729255980366662312665113),(140,77077286110168108004810837),(141,144297005262591354341739301268519070769156),(143,20106723626706179856439640490645028905),(149,136895372107800),(150,262461424355864877386193772569),(154,1153061707440644256),(155,262471096758663081733174534164),(159,968374534258720808),(161,279256163923714069),(162,4161232928),(166,238718269719232517),(172,1148544913606688958),(174,495453137172578349),(176,999920078253432979),(177,15101288605),(178,1026887240057847832),(181,32039855012066195602448388),(182,17614218290707897049534109230584750124),(183,32039855012066195602448405),(184,8523333685),(186,122060220833949),(187,7969961830870936600710),(188,9408875425915441774749),(190,4685941425712012869679),(193,123709353992340),(195,8523317295),(196,262473817284528615862038634516),(197,631416521395984781813470076980),(198,140204444491924),(199,14362280022),(200,8560329705424642769032),(201,65289927034751440615432254),(202,631415917375819351915316256820),(203,66527232229412),(205,67294743390343628106073905321132367893),(206,53329870954521),(207,2150150837085366486082543937691666),(208,6789226060328819548261),(210,1013427578130604056),(211,4464575992126815543303),(217,97318390079528),(219,7181353014),(221,3911164660520807800857),(225,9798992004),(228,262474421747321313095049281561),(233,20106683061891809215711530133670273045),(234,1013430877068910752),(235,53332018872340),(236,7969952763744539287593),(237,95118829191208),(238,67103315556994605969236006),(239,16712015912),(246,56631627259949),(248,10773132750418941878276),(250,10773348927599370608644),(251,1040457421293019176),(252,15638241320),(253,125905692565544),(254,90718635196456),(255,57181383196708),(256,125905155432488),(257,828757449729155124),(258,8707908163811694452869),(259,224857241919534),(260,100066027806774),(264,486439340847964181),(267,15638257704),(268,17614360242809067532637432951517421589),(269,136901614297128),(270,122060287959223),(271,32039744250527063038402607),(272,97318524297256),(273,100617059360808),(274,8560320688878397751429),(275,127005338427432),(276,100616522227752),(277,127005875298344),(279,17281667831034415822194456043303616518),(281,314473646200958994677353848898),(282,101717106917416),(284,136351857418281),(285,55528894341140),(287,20937491126553072411074072443735080980),(289,1819512527802261548),(291,3837161484502868107269),(292,1026943866785669161),(293,5704491033),(294,12818833511),(295,8523710524),(296,140202833797277),(298,1008892084881104921),(299,262464748901864311817639362599),(300,4161118240),(301,32038969469258818404950038),(303,4649056917275588018212),(305,1044962114592628775),(306,8560118009300698333224),(308,262464748901864310168371920935),(309,59243748473242993550229637),(311,2150163217090148449205513728860164),(313,1806001728584532012),(315,3556974609),(316,3579096242846217764896),(318,8523317303),(320,507949),(322,70126220505415531538866201),(323,102266259734690),(326,572015433302335513),(327,3959857172),(332,38387859362267405551681589),(334,21103725760616665366321801553984733228),(336,9371986446866953461906),(337,490925348289355796),(338,8744747570827816501301),(339,477417847941996569),(341,126452360470552),(343,468430990793367584),(345,116558702321757),(346,468429890140889129),(347,8188108845),(350,1116978477548347414),(352,77076658781230528057090100),(354,122407133819733020384477188),(355,8053940326),(358,2150098843603716459575852614696964),(361,14905446623357140467741),(363,47834259382294),(364,262472607989657013525521047569),(368,3959857188),(369,391858251249393671),(370,3020103697),(375,5313157746368476160024),(377,1013432525932642388),(378,3800475183379724541977),(379,8412724170454983016508),(380,3984965149811403816965),(384,314473645795076574162090213437),(386,2150175605558665681361281499701254),(387,222109872504885),(388,68010194695420780783697973),(389,4058752127206894788649),(390,105015642783906),(391,7969952773090388123689),(392,262474421894980840125630963753),(394,8449617644855620739093),(396,2555846082366163945044986089291842),(397,70126220825214540153864254),(398,846777896022474804),(400,262472607989657008576779255833),(402,2150150845246021619373858416230425),(404,8191322751507100000309),(408,1491011),(410,7248453661),(411,855785096552431751),(416,77379554494590914934702240),(417,1153045214564884640),(419,1013431426018943109),(420,136351858475061),(421,468430992605634639),(422,7896161326732369788982),(425,14942245541958624911366),(426,468430992873742368),(427,38387305946434396188491842),(428,6936696433976699617332),(429,15101280465),(430,55528894382125),(432,4685950433464244953154),(433,66497266479428222669914165),(434,32039854985043497655418929),(441,4686017988558032748573),(445,8302034753247350333585),(451,851275997957562420),(453,9187491914152879235096),(461,105015642365976),(462,17614360272528092026184551226365100050),(465,140200551743650),(466,53882311630898),(475,1116993323036344440),(478,3837386693622570016800),(481,6778429460),(483,927853683961716870),(486,119860794851473),(487,8560302679978654875781),(490,382851053470777349),(492,1459212463857246212),(493,1459221259950268420),(497,8560320698225253294216),(501,8265105231896140750873),(505,463918594066161671),(506,1468220762757849094),(507,1468229558850871302),(509,140204444491933),(513,42374172972745419269566520577018069112),(514,1013428124195520564),(515,2039860),(517,46733271146501),(522,8117540287063730061449),(523,136892754763800),(525,80274080735366),(528,2150192940043946080510455950180393),(529,2150192940043761667114563650568236),(531,69822679785517),(532,6376087612),(534,8302021240249244057760),(535,38387305887874955239505973),(536,101167352086678),(537,15053020595190753755202),(540,1148541614333493405),(546,4021795574920528740398),(547,9408960997608910422173),(551,1026906480504545308),(556,70126220915314025257164935),(561,76775349875223930735157414),(562,14905541235787317420095),(570,136904230830164),(572,123152013983796),(574,262472607989657001979105452052),(576,140754602909879),(577,1035950524204638342),(579,140203236532439),(582,8412152194060115058713),(585,3984965145965395329103),(587,53331481591825),(591,6510190652),(617,572014334193418278),(618,56631627522101),(623,140202162692303),(624,2494998853555135106257854975721500),(626,1144051203005915177),(632,9371900821841600356405),(636,127008962699430),(639,52232909922324),(640,936836693155217543),(641,51683154108442),(644,2576128494085509550728836330987545),(649,3959873568),(651,1116978478018658389),(655,8302034753247350358173),(666,121510330744989),(671,56628540153892),(683,311992929939422362203222278210),(684,8302034753247485034656),(690,6510051345),(693,100615448477828),(696,1121519458960449577),(704,16710926360),(705,136904230862944),(716,66526292647977),(718,1576329145255452749),(721,544758907139062813325907894406),(724,7969952787933996818492),(728,17614360262622456017952743823327477804),(729,7248552027),(738,59380137893917),(742,116556286443604),(744,67077457747997),(746,262463237929061735117839589380),(759,2751701017),(762,1876020),(763,117658213859389),(769,1144041864204501158),(772,414377898989232148),(774,8523669559),(782,55531511849020),(783,15089819494548301324294),(785,15906668716),(794,123709890871453),(799,16040902799),(801,21103644621060826027381917074181128198),(802,572013783833567273),(803,1819524075560099884),(805,25388807397082652425232390),(807,1744948),(823,117108525670452),(825,6174449684),(835,932333093527847048),(840,4685941421315644063776),(842,819701865049923605),(847,3557138464),(850,118208037281844),(864,8191210140627708854419),(865,1769950938648330244),(866,876636),(867,1008859098793811989),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(873,1148554257240096822),(878,9408623198495906701364),(879,3318031),(881,59243416400319521383055493),(886,702644564997996597),(887,4685968450061979156546),(888,262470492037476332793191841836),(896,2555846084784052486769590776905776),(898,3350821),(904,3350823),(905,1769972931565568044),(906,262473513614020486333089488900),(907,1783483730447679532),(908,1008892084881104917),(909,1819512527466643500),(910,1842030525603495980),(911,86321663098932),(912,14352044320389790793794),(913,14499618272979467206722),(915,262474118076966323544475885574),(917,38085074311363111413989420),(918,1144000075715485717),(920,247720521171632135),(921,119988322814681399993368580),(924,3318085),(926,59380607868976),(928,71335072956955161271705745),(930,3318087),(932,14942340130748496445506),(933,218259904036963),(935,2576128482901396048662391750434841),(936,238718270792998917),(937,122406174453910658544091140),(943,3318109),(945,1008906931979452512),(947,3318111),(955,1144032512986611838),(956,74961075454361527884324984),(997,69825968332848),(1015,136351858475049),(1017,391851654649405462),(1018,572024230133956655),(1020,544991083806138388),(1021,8187912261),(1022,463901001746030614),(1023,53330340872217),(1025,53332018634772),(1032,122604070322279),(1034,391843405828792327),(1054,2150098844208105591415721020260358),(1064,60480119504937),(1065,1117012568181407864),(1072,279256165937225769),(1078,57181383336013),(1080,32989040254996),(1085,3689740657049234284569),(1086,140203236507823),(1092,1144039658134380649),(1105,2150158272886700134584116373004294),(1111,3691421716),(1120,14647097636781151133702),(1124,9408875427564239454358),(1126,6107603004),(1132,8523595838),(1133,69822679556113),(1134,6778691661),(1135,70126220757660545743331415),(1137,544755884492395821133022265478),(1138,123709488226454),(1140,382838957366747161),(1141,140202229817551),(1142,382835107532316694),(1144,391843406298685460),(1148,1013430876867526816),(1149,15053020599039648350240),(1150,34088551882774),(1158,262472306053458114634320543810),(1163,140200082071702),(1168,123709555400887),(1169,69825901371479),(1170,140202229817479),(1172,5922721126019523290836145675747332),(1173,1148541614467235975),(1175,8486529217774857560160),(1177,30240126828564),(1178,463924093772226582),(1181,1026920778719633462),(1184,125352446599192),(1187,69825498669118),(1188,382843355748802580),(1189,1026937271394050132),(1193,6778748981),(1194,69825498357789),(1195,972894631258988692),(1196,4026867744),(1198,3691421732),(1200,8523579452),(1201,69822679760934),(1206,127558852468871),(1207,32989040255012),(1208,32040223973969267557703684),(1209,57181383131172),(1211,69822679744544),(1214,62871706505693199774892168),(1216,55531847458869),(1219,8187977757),(1220,8523710556),(1221,69822679785510),(1222,54431530385428),(1225,46732935602201),(1226,53332622934041),(1227,125356540272694),(1229,136903559659604),(1230,3557163040),(1231,6494042131851214160008),(1232,7248240693),(1233,999469),(1234,8187715629),(1235,6913040420),(1236,120411020517526),(1237,53329871052825),(1238,53332622442513),(1240,69825767153749),(1244,8523579445),(1245,1787965337157812228),(1246,139654687866980),(1247,53327991832584),(1248,9408839379524223475862),(1250,67623656407062),(1252,391835709247488007),(1254,382836208453320729),(1256,50583239565337),(1258,53332018634777),(1261,486445941139210300),(1264,140203706007647),(1266,140202498285725),(1270,884795),(1272,572010484829167645),(1274,140203706269879),(1277,53332622876704),(1280,247720521641435143),(1282,30240126844950),(1284,47832446869511),(1285,14966317159),(1286,136903425556564),(1287,391851654179504153),(1288,8188166197),(1290,247727118711201797),(1291,50581561843732),(1293,117110270566547),(1295,436896998315434013),(1299,53332488167441),(1302,69825498636343),(1305,69826371133527),(1308,3221463065),(1310,572016533216993328),(1314,8523653212),(1316,47834460299289),(1317,7674638264415596716168),(1318,69827176489054),(1319,1787975236655292420),(1322,67077592121421),(1324,972895730301067411),(1327,69824693108765),(1331,69825901404198),(1332,262471398990104467996261335084),(1333,31435797989182994966487072),(1337,9445746394417134698656),(1338,77379554476576516559077533),(1339,8188108860),(1340,7248511029),(1342,1819524075560017952),(1343,127005942538415),(1345,1035944471051493460),(1347,9408852906269715513494),(1350,69825498619957),(1351,67102135271651103778979985),(1358,9371914363979785339006),(1360,59377654865940),(1362,7248191508),(1364,1071978770998018193),(1365,14497276039),(1367,8523726910),(1368,100066027610166),(1369,140754602934335),(1370,59379332587545),(1371,60480052568102),(1372,9445881505701738938530),(1373,55529364168745),(1374,69825297080375),(1378,486445941139406884),(1380,53332488593440),(1381,144296838723706290810587421937615168020501),(1382,753723),(1383,69826236973103),(1384,752158315597078564),(1385,14647012062339038109700),(1386,572013784303329321),(1387,15053020599039849799746),(1390,468429892288651341),(1392,69825968529475),(1398,6510313489),(1402,34088551653395),(1403,136354743525417),(1404,572010485097603104),(1406,4501460462632102674469),(1408,46732935602205),(1410,53332018831392),(1412,1117010915222388856),(1414,69825901404230),(1423,463918595878346759),(1426,66527232278596),(1427,15301673027),(1428,53332018855968),(1430,8523653180),(1435,3984965149810598518789),(1438,25390246427772384673071110),(1440,140754602934455),(1441,58830852235300),(1443,468400752277233669),(1451,3557138473),(1452,382828510462550021),(1453,486445391383175204),(1454,262473817100029646079260827668),(1456,3837386691975785865248),(1460,468429892825489444),(1463,1117018059966947369),(1468,1013430327178879126),(1469,8523309088),(1473,7181320242),(1477,127008023158934),(1478,118210252169382),(1481,972895723387936791),(1487,104465886789671),(1489,1116968032187777040),(1490,1026943868463816800),(1492,69822142816288),(1494,118761685704839),(1495,5030582337589516297595698224988280),(1497,127008492937429),(1498,122408425186410819356295234),(1499,999917878961782916),(1500,1004420928631717972),(1502,140202162454711),(1504,6510329885),(1509,53332153114644),(1510,3984965149814424215629),(1512,1044953874564259973),(1520,1153061707776245966),(1522,8523726942),(1528,56628540227631),(1533,53330475130905),(1536,1071984270166843558),(1539,126459139006569),(1540,1153045214095073440),(1542,8523669598),(1543,60480119676976),(1545,57181383196732),(1546,1044961020786016365),(1547,57181383196725),(1548,262463237855265752722788368388),(1550,69825901346878),(1552,391835709717291015),(1561,1148545463831945391),(1562,59380540940324),(1563,53332421566496),(1565,382836208453361669),(1566,5839020087),(1567,71334740861516989099909265),(1568,15301812291),(1570,6778429481),(1571,454893802491289620),(1573,8523522077),(1576,53327991848980),(1578,29140413947945),(1581,67074706038837),(1583,127008694296791),(1584,990910679572783237),(1585,66527702065219),(1589,140203303690447),(1590,544991084745760809),(1591,69825498636355),(1594,14295007299),(1595,8121049129),(1600,1062977070777933988),(1601,4161241129),(1603,8187789357),(1605,53332488618009),(1606,57180980633648),(1611,69827176546359),(1615,69822679760918),(1617,391847256133115929),(1618,3221487645),(1619,53332622385169),(1620,34088887230489),(1621,15101255815),(1622,8302034751047588905117),(1623,123314344747336099095494722),(1624,1031448024491663508),(1626,15944596504596),(1627,1013430876934627488),(1630,5704802357),(1641,727940178971584252433408524294),(1644,15089819494550180372486),(1654,1468229559052197894),(1655,2576140874392449195289967728115756),(1659,47833453633555),(1660,5704687645),(1661,391843405828882440),(1662,51682885181459),(1666,1144051210187161700),(1668,47832447107091),(1671,140203236384913),(1680,122060287959187),(1681,123709555400851),(1682,22541666271249),(1684,572017629976780822),(1686,2576128491667288936085707345477676),(1687,382838957635182617),(1691,117662039179350),(1692,130857387729111),(1697,19948751844240868136501252),(1700,572010485164728352),(1702,262470492037476332790507159556),(1706,954848886466486293),(1707,572024230133956687),(1708,32644834507263269157642261),(1709,4160954385),(1711,119687567288493311217205314),(1717,8523669566),(1723,9371981942711529709673),(1725,8560302678877800636552),(1729,51682885427219),(1736,3837377684775725506565),(1737,66527232188501),(1743,126451958226968),(1745,14610298739071461736514),(1747,83021651173429),(1749,15089828501747556081668),(1750,4161183792),(1751,69825901404208),(1753,104465954168871),(1754,59380607877161),(1756,876597),(1757,53330475089945),(1758,97318457409577),(1762,7248502869),(1764,65965089389670053909351535265074847765),(1774,963856087936049173),(1776,3837206520499544596516),(1777,127005875118215),(1778,1148544913472348350),(1781,4464598510126361813012),(1785,123159597318240),(1786,57179973722149),(1787,14295007256),(1788,959295860439818264),(1790,1459212463857246217),(1794,4026736657),(1795,954842291477381145),(1796,53330475188249),(1799,69825095983126),(1801,571987392802971689),(1803,7674566190327542120583),(1811,38085258972461381534007340),(1812,1819512527600934944),(1818,436899197472735261),(1819,262470492037476332792990400541),(1823,486445941138726917),(1825,127006345191559),(1831,15101255887),(1832,954821951384625177),(1833,140202431127709),(1835,30240126771225),(1836,314468810017979606455774847022),(1839,140204444491991),(1842,1121512861085376553),(1847,7382802473),(1849,57181517684804),(1850,66527366406229),(1851,4161183785),(1856,6913040452),(1859,8191340761509778399374),(1862,127008492937366),(1872,7637672708777528328325),(1873,8707854109071897763973),(1877,4649056922773817311281),(1880,47834460495901),(1884,9150598491986426708088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c41be836f0235 0x46e17685ed12b2 0x47e641836f023d 0x216407ec67501f9) (w 0x46e08d853e8253 0x46a081c0170205 0x4a4456886f16b2 0x2400a88ab0f7a)) (q (w 0xc4408b411b8232 0x77408d82ed023e 0x22ac3de8129042a 0x21bc00485ed002a) (w 0xb1208bc119115a 0xdbc12180fb0d1a 0x2c44ac83bf06fa 0x17b45ac8a0105da))) (q (q (w 0x2ae410181028237 0x9543f786a510fa 0x2400b86750d7a 0x45c07e87bd002a) (w 0x382081c5750232 0x158426e811d0ac2 0x1014160801881c3 0x15408bc7ef02c6)) (q (w 0x5c33a84e9195a 0x40c2b08009002a 0x1f4c27480e88233 0x15419887b310ba) (w 0x158400485ed0232 0x15608184870206 0x19d42748cad022d 0xc7c2b08015002e)))) (q (q (q (w 0x3a6004810300aa 0x13744c3811d1389 0x45e3e087a9042a 0x45c070824b0fc1) (w 0x1542b080e909d2 0x121c00481030bda 0x40c0e680558206 0x3a465287a881d3)) (q (w 0x1540da800905da 0x73410e820881d3 0x40c27480550ac2 0x6d445f811a822f) (w 0x3a427480e100aa 0xcc400485ed0206 0x40c2438117063e 0x3a6656801880ab))) (q (q (w 0x166444d80410f75 0x10602a80150012 0x1bc0fa82c50e05 0x194c12282410d1a) (w 0x1cac15c82b11cde 0x2d641a882ed06fa 0x1a644ac83bf0f76 0xbb4450886b0bda)) (q (w 0x242cc88570022 0x2272081c055002a 0xdbc07d86130bea 0x21ac05883c106fa) (w 0x40c2cc82ed1142 0x15400a80090bda 0x10840f28972822f 0x23341c785f5113a))))) (q (q (q (q (w 0x17b4450886b1906 0x127208cc0090b32 0x8343aa8245015e 0x36d439e80fb0e42) (w 0x2274309886d1b8a 0x4641be836f0bea 0x22844358015022e 0xbb42f681030af6)) (q (w 0x2402a85990082 0x5407e8854802b 0x1562908ac88083 0x54004803510a9) (w 0x2a1c05f837a806b 0x13a449588e50f2e 0xcfc105824500ea 0xefc1c6813d0ac2))) (q (q (w 0x28e43ec80350022 0x1042f687b905da 0xd600a800910aa 0x2ee43dc8ab31b75) (w 0x1a6433a82ed0d7a 0x10600a888d0012 0x13a407084871121 0x2401a85ed0082)) (q (w 0x7141904035802a 0x2443388930f72 0xd400a888d1116 0x15bc0af818a8083) (w 0xac4737892880eb 0x1c141038b470572 0x1ffc47d847d06fa 0x17b41768dbb038a)))) (q (q (q (w 0x224c44680410f72 0xd4445800910ce 0x543dc4041802a 0x10a4646816c815f) (w 0x67c3b38d830b3a 0x257410f838f0486 0x31542f683791cee 0x33b426840bf85f6)) (q (w 0x1b0c428811d0e7e 0x198c17f82b90676 0x272411f83130e56 0xde42f68699051e) (w 0xe3433a823916ae 0x36cc12240e19cee 0x17b40f380e10292 0xe344ce86750472))) (q (q (w 0x378412f40e19cee 0x224c34c8e7701c2 0xd444585ed10ce 0x5442a80af0012) (w 0x219c4498699017e 0xd444580410af6 0x241768009002a 0x1a5c18c84ce817f)) (q (w 0x196c33e8db50e7a 0xbb41be89a30c36 0x39bc2fa888e81c3 0xdf41b7872b0572) (w 0xbb40088959077e 0x215400488930d32 0x33ea05fc0bf002a 0xfda07ec073168e)))))) (q (q (q (q (q (w 0xb346c18cf7191a 0xe3c17682150426 0x49c07082430e8a 0x91450486ca8207) (w 0x38412181031a12 0x17b417680fd024e 0xbb407080fd01b2 0x2bc05f81270bda)) (q (w 0x15ec43388930d32 0x5401a888b0082 0x444ac40098012 0xefa00acb5706fa) (w 0x11e201ace770022 0x1ccc38b40418bd6 0xe3c1bc812c815f 0xde443040bf8726))) (q (q (w 0x2fc40618c5081b3 0x70a061c1c505f6 0x2f8203dc07b0102 0x137c33a86bd0aea) (w 0x149413c40818012 0x30a070c37f1782 0x71450a887106d6 0x2400e80808187)) (q (w 0x3860df80e08103 0x2060048bb30101 0x25740708005115d 0x2fe05f80d8800b) (w 0x1bb2040c5750101 0x21422d84150b46 0x2e2c20f841908b2 0x5c1ee84e707fe)))) (q (q (q (w 0x181c64b81b681b3 0x7ec13240fd8c16 0x21447138e768207 0x21840288c18822f) (w 0x25c208cce13072a 0x252418b823b0062 0x233c60688c28237 0x2c242a185751716)) (q (w 0x1f9c2738c6102ea 0x143428e8525112e 0x4a610d8bbc823f 0x4b61bc8bd11c0d) (w 0x4b44f288eb0031 0x249469081c30f72 0xacc28688991772 0x19a428e84ed03be))) (q (q (w 0x215410d8678825b 0x4b434c860d0d76 0x14742e681df09da 0x47e08f86690af6) (w 0x225c096c66d16dd 0x4bc3348e64825f 0x156208fc11f0a3a 0xbcc0e6813d1352)) (q (w 0x13ac263860d10aa 0x14c2b080ca825f 0x4bc44c80538d6e 0x19a42e6888d09d6) (w 0x64a065c11f0a1a 0x160a097c3951b4e 0x216410d813d0342 0x4ce03088ab0c1a))))) (q (q (q (q (w 0x22cc09488af10b1 0x32c2b886c70266 0x12a400c40cb823e 0x158c28f413b8946) (w 0x14a0a0c1cd09d6 0x504065405389d6 0xbcc10e40cb8a1a 0xde4263887110aa)) (q (w 0x22343dc8d5509d6 0x14ac3ee41418cd2 0x264c49087d2828f 0x14ac3d4852b09d6) (w 0x32c08f8141028e 0x58c0e681d48197 0x47c06588b10a1a 0x21c410e88628283))) (q (q (w 0x1f9c3e380ef06ee 0x47c45881410ac6 0x47c45884e90196 0x8844cf40cb8196) (w 0x13b40ef8678823f 0x51e3188cee8283 0x17120abcb7903a9 0x59e33688bb0c26)) (q (w 0x5b61b883810e2d 0x32c33689531175 0x4742a18e8c82e7 0x14240a585871186) (w 0x71444188c70196 0x13fc2ab417f81ee 0x2c142c3858b0922 0x220c26380f7038a)))) (q (q (q (w 0x225c0bf80cb118e 0x5fe45887c702e6 0x3bc0b38609112d 0x59e3e380cb06ee) (w 0x12c36680d30261 0x7140a888ed14fa 0x23c54740d381ee 0x289c2c587a5091e)) (q (w 0x4f42ba815100d6 0x233c07b88630196 0x5cc44b80d3002e 0x131c0bf81670fce) (w 0x1f1c0e288c70196 0x22c2096c12d1162 0x1f1c096889713aa 0x286c5d68176825b))) (q (q (w 0x2de400c413189ce 0x820b3c4e911ca 0x5c1434021810a 0x5de00b838682e7) (w 0xc320bfc0171571 0x5c36e4181802e 0x64e00b8a8e8317 0xe8a0ccc017176d)) (q (w 0x5c0ca419f802e 0x31600b80c4832b 0x1d20d0c0170581 0x58c00c4017802e) (w 0x3dc065867280eb 0x1f1c096801d112e 0x40e0fc8102825b 0x23120d1c9d11119))))))) (q (q (q (q (q (q (w 0x1f2205cc7c10172 0x18405c860d0166 0x2cc09988b28167 0x2152059c12d0cd2) (w 0x1ecc432885901a6 0x19a435d81410436 0x4b426380b3036e 0x21c6bd40b38196)) (q (w 0xe2c2c040b987a2 0x226407b8a1681a7 0x741bc80d31372 0x2ce09680cb0166) (w 0x275444888930391 0xc7c1988061038a 0x19a472f81a30cd2 0x5064a987be8267))) (q (q (w 0x2cc06581330255 0x4a442a4133825a 0x11d2094c9d50cd2 0x4ac72f812913a2) (w 0x4b405980cb0266 0x4a653a835a8167 0x26e2095c8110439 0x2cc09684e50196)) (q (w 0x4d40bd800e8197 0x14e0c680530d6e 0x19a4622848d111d 0x922099c667098e) (w 0x14c4544135803a 0x199c0998135188a 0x4b405980cb082e 0x16602c885480a7)))) (q (q (q (w 0x2932059c9d51121 0xfbc58640cb8aa2 0x19b459688ba825b 0x191a099c8cf06f2) (w 0x3dc1bc8d6b0236 0x2ad444b411b8e92 0xbf405541358f8e 0x186c3a586470cca)) (q (w 0x1d2408d81350c26 0x12bc29385151b46 0x231c4418133112e 0x14c45288cf0cf6) (w 0x15445f240ab8f8e 0x229446780ab0c5e 0x2ae46789b900a6 0x26e04d862108cd))) (q (q (w 0x39cc0b782f902d5 0x38c1ce41338c26 0xa240bf41358296 0x150c2a4887d0de2) (w 0x129c1ee8c3e82f7 0x343c0e58853054a 0xde428685650f4a 0x22ec30986971ca6)) (q (w 0x52c44b80df0cda 0x2ac1bc89d5057a 0x1f1c4318127038a 0x230a0bfc053114a) (w 0x220c431817f0392 0x5fe3e381c5118e 0x2420d1c5431681 0x214c0e182a5094e))))) (q (q (q (q (w 0x286c6878de30396 0x1e946f1810f1ca6 0x143429287e70aca 0x225c1bc817f0156) (w 0x1a5c46187c713aa 0x225c33688bb0c26 0x2463e3837913aa 0x231c44181a30269)) (q (w 0x4d60e28053114a 0x7bc09a8dab11f5 0x19b445d89a70d7a 0x22942bd88c71106) (w 0x225a09ac1c500a6 0x5fc048813513aa 0x10e2048c0ab0f8e 0x3ae209ace5306b6))) (q (q (w 0x2760e78591013a 0x9dc3d28ba30956 0x3e427788bb188a 0x2ac3e385690cda) (w 0x2720bfc0911162 0x1b4c0d7409d8ad2 0x27d20d1c11d024e 0x20c04680c10c7e)) (q (w 0x5e43d2835b0806 0x218c0a583a90382 0x7342b480f71326 0x22c44e8852b0fce) (w 0x16d410083b68107 0x2e8c047840d0326 0x3062f887a503ee 0x1de41f382051b79)))) (q (q (q (w 0x214c0d78161076e 0x18440608741078e 0x22ec2f88c33156a 0x274429587e70a1a) (w 0x1e946f18d0f0752 0x218c07b814b0382 0x12ac1bd83c31326 0x20c0a581c10f4a)) (q (w 0x7342b4850d01ee 0x22c44e8852b0fce 0x49c46488628107 0xf9c04d40c1823a) (w 0x31ac0b981c310a6 0x26e2f88c3312da 0x9dc3d2808f0325 0x26c45d8c450112))) (q (q (w 0x56c0af835b0182 0x49c0d189c110c6 0x15a40e68083023a 0x143404888b10156) (w 0x1f1c4e8852b0fce 0x14c452817f112e 0x246290861c8107 0x2eba04dc6391801)) (q (w 0xe345cf40ab8c6a 0x1eec4ea899a8183 0x223a0adc08300a6 0x1494334866712a6) (w 0x56e0ad8a1f0106 0x19a43ef82b312a5 0x56e0ad80830cce 0x56c3ee8cf908e9)))))) (q (q (q (q (q (w 0x3ac4448415b8106 0x5ce67c888e82c3 0x14c6ee88af10ad 0x5fe334808282f3) (w 0x22620c9c00f0319 0x21520d1c60d1602 0xe0c0d1886514be 0x1840b0800f031a)) (q (w 0x56c041817f02f2 0x224462588c4801f 0x36bc147825682c3 0x223c0f68ab7161a) (w 0xe0c52f8a831126 0x13c445e417981de 0x184069816102f2 0x199c334831f0706))) (q (q (w 0x77c10d86790d6e 0x56c007808309e6 0x31143338172801f 0x3e041800f02fe) (w 0x1f8430681930fd1 0x145408d416180c2 0x1fa44e8812d0a4e 0x19e43ef86b70716)) (q (w 0x86c27981df0cce 0x5fc3ec81610fa6 0x1843f080530fb6 0xde43f187d50106) (w 0x113a096c00f02b6 0x20c007812d0cce 0x1d241bc8e28801f 0xe5c1c88268825b)))) (q (q (q (w 0x7b45868d6b14ce 0x586216801882b7 0x2b12059c0b31155 0x269c44741738422) (w 0x350c0d980270206 0x86c21885650f2e 0x484092806b10aa 0x31444df88f1023a)) (q (w 0x7140bf89d510ce 0x4b2013c08306f2 0x127c0938935186e 0x245a081c379038a) (w 0x176c099412d8ad6 0x1240968021111e 0x152c6af88991376 0x37c1bc849f0a92))) (q (q (w 0x86c01380e301e6 0x224c433810310aa 0x14c1f580610166 0x144404189d502fe) (w 0x23ec6d5839c8267 0x38c07981c50266 0x2cc4498867004e 0x5fc02983eb00c2)) (q (w 0x4b2099c08313aa 0x254c024888f0042 0xde424f8d5f1376 0x9c07180f301be) (w 0x219c08188550436 0x4cc6a488991126 0xfac04180610166 0x27540bf81c500a6))))) (q (q (q (q (w 0x25640e281330b0e 0x245a013c379038a 0xf9c60a40498436 0x1243b18aa50402) (w 0x126459808303be 0x149c33d80cb0235 0x2522065c9d10a2a 0x40e28a852712e2)) (q (w 0x1c0408183ef0999 0x12417685e3048e 0x216406584d51152 0x274429385151326) (w 0x22b444686c7095e 0xfac059802710de 0x5fc041806100a6 0x5fc3dc402786f2))) (q (q (w 0x199c4a988b48093 0x4b2059c51d00c2 0x122081c9170272 0x46e01387bd1006) (w 0x3fc1ed842501b5 0x260466c873b1182 0x12bc1bc8b1f00ce 0x40c010814080cf)) (q (w 0x5fc3e480590436 0x19c06f89230a3a 0x12404180b30236 0x1ed402987bd0f76) (w 0x12428e86c5004e 0x18a010c0270f7a 0x19cc07580ff06f2 0x2cc0108c450bc6)))) (q (q (q (w 0x9c3de80490a3a 0x135444e40218106 0x222c030889f0cce 0x9e041805302fe) (w 0x1834333815b111d 0x12644980611122 0x12602483fb1131 0x18433383c31169)) (q (w 0xd6c408859080b3 0x19ec02c81cd02c6 0x274428680f709e6 0x18422388c480b3) (w 0x2192031c9d10a1a 0x264c4e8850d088e 0x1adc26a89bc80cf 0x18c033821b0cf2))) (q (q (w 0x77c279804900b2 0x5fc007808301a6 0x1062024c3790042 0x641ef80690906) (w 0x166255837b0aba 0x14347028cb70f3e 0x22d44e885fb039a 0x3c03080531122)) (q (w 0x13cc622837902fe 0x18e02480210106 0x1e4c033ca0b06f5 0x32c03387a08167) (w 0x27442868e050166 0x3c01380631cca 0x13cc024837902fe 0x1e9a013c0210106)))))))) (q (q (q (q (q (q (q (w 0x32dc45e8d0500b2 0x13cc03081cd088e 0x28344e8850d1c0a 0x5fc0078053004e) (w 0x20c0248c4506f2 0x12462285810042 0x61c41e400f8106 0x14446ab87488043)) (q (w 0x2914309871b0a42 0xc4a013c67b06e2 0x2b4c37940498286 0xd7c2a388fd02aa) (w 0xcc43418abd0732 0x3bc4b7802d063e 0xb617d831301c6 0x14e317854d0d41))) (q (q (w 0x2ba02cccbd10cd 0x1c5418b4063851e 0x9a42e040679a5e 0x88c19c40838b7e) (w 0xb6c3248082815f 0x2ce330823f1b5a 0x29dc336887b0fbd 0x32e1bc83130cba)) (q (w 0x390c047810f0611 0xea402d807b0276 0x14e40b480651ca6 0x16e056800f0012) (w 0x1961bc8e050f11 0x93c32384570335 0xde40b88961022a 0x2a943098df680f7)))) (q (q (q (w 0x2314040889e815b 0x215c040886481a7 0x45611588de81b7 0x46e3038a331159) (w 0x36e4198806d10b1 0x4ce637886e825b 0x4e644d80811165 0x2b2a016c3710059)) (q (w 0x3064024414185f6 0x5f41ca8c9f00a2 0x12607180f305f6 0x14645080811195) (w 0x50e1c082a31541 0x55630a8bcd0ca1 0xbc44d6849b0d21 0x22f4040889c82b7))) (q (q (w 0x15b44ab801882f3 0x348c044417f8ae6 0x13a462f835b0322 0x314433418d842e) (w 0xffc52c8cbd0112 0xcc443b80bd10d6 0x6205ec00f0cea 0x2ecc2b9856d01b2)) (q (w 0x36652c82a0818b 0xca410585430635 0x3120c8c3951316 0x6045c64193842e) (w 0x6a625383cc8347 0x3320d5c13d02cd 0x3362a581c519fa 0x1c8c388873f00f1))))) (q (q (q (q (w 0x2d845ae851b195e 0x1e62cd81b715f2 0xcc41ba836b0281 0x6b617d8bf1063e) (w 0x25bc145838f0281 0x30c0d683c10776 0x2fc418f8331038a 0x88452540c385f6)) (q (w 0x1a9c32c8070835b 0xe5407e8c97053a 0x1c6213817d0c52 0x20c669863307e9) (w 0x1c4c384871b0e8a 0x5f618a88a88107 0x13a409e81cd02ad 0x21ac00e886682af))) (q (q (w 0xd0c05b8340835f 0x73435c80b789de 0x139c0bf81748363 0x1b463780bc82ff) (w 0x2043ed41b39b72 0x31444c41bd8fd2 0x31610b800f0102 0xdc433f8a771a6d)) (q (w 0x28542ea814e837f 0xa2c132806b17f6 0xd243ff81e105a2 0x3c33a831f12ba) (w 0x3aaa035c1c506f2 0xfac3ff8e09037e 0x27541bc857b018a 0x144069821700d6)))) (q (q (q (w 0x1ae00781b3017a 0x32205ec0091131 0x322062cdb9187a 0x13a0dfcdb910ee) (w 0x21941158a1b0112 0x322027c2170fd2 0x6740358db90faa 0x255c00380c88113)) (q (w 0x3c6dc89d5017a 0x31ac7298018800f 0x13c0448007038f 0x37c0f081bf042e) (w 0x314395828f05c2 0x1ffc34f82ad05a2 0xde40e28bfb1b72 0x6cc03589d5017a))) (q (q (w 0x3202003c00f033a 0x4c4435404f83f2 0x4b403687d500b2 0x1ae6dc819d0af6) (w 0x1844027861302f1 0x2f417089a103c2 0xab4035872b001e 0x36e43ff869f0186)) (q (w 0xde40e289d517f6 0x46c0364089800e 0x322062c57b18de 0xf2c33240c99b72) (w 0xbf433f80c90792 0x1a7c06182ad0e56 0x7145fd8db90ffe 0x1c04480c506f2)))))) (q (q (q (q (q (w 0x2261e78198800f 0x5d2061c299001d 0x348c15040c58ac6 0x226c0c9888c8193) (w 0xbcc04441759156 0x7462f83ff09d2 0x60c65b80748113 0x1f4a03ac53909de)) (q (w 0x35620c9c865026a 0x37c26285a907a2 0x14e465888bd0c26 0x66606f84ef0fd2) (w 0x383c266812507ed 0x676215854f096a 0x14bc07b840b00cd 0x18643a2875f033a))) (q (q (w 0x93c18389a510f6 0x19ec0c38961165a 0x5820cecdb906f2 0x8ac04d84ab039e) (w 0x1fa43f08065042e 0x73403a409b89de 0x26e0c1809b00eb 0x22d43ce805b1179)) (q (w 0x184430981e1009e 0x37c55283170196 0xde470281930136 0x13e0078003017a) (w 0x13c0b480ef0195 0x13e0078003017a 0x43c0e5809506c5 0x1f740e3808f0a6a)))) (q (q (q (w 0x21c6878de30352 0x85c15380090902 0x22cc42c86bd0f36 0x67402788ab10de) (w 0x3c7028db90cea 0x2b841b0404f86f2 0x16e00785e11b72 0x1f7c04381f907c5)) (q (w 0x6642d4813500ca 0xc4a032c4ef01be 0x2a9414781430166 0x3c2f08db906f2) (w 0x1960778064812b 0x184c53b84e114f1 0x19b445482f7012e 0x254077806510de))) (q (q (w 0x178473a805b017a 0xde40078db9009e 0xbec6dc80a0809f 0xda02dc393187a) (w 0x5746fa83a50c56 0x16c2f082f50282 0x28140a6826f01c6 0x264c457838f0726)) (q (w 0x395c61e8ca3024e 0xde402782fb12ba 0x119201bc00f1b72 0x1f543ef81710336) (w 0x19ec6dc8cb100ea 0x258412784570a1a 0xda027c0df06f2 0x1d44454037800e))))) (q (q (q (q (w 0x37c10b80891bba 0x1f8403a889080b7 0x3dc01b80df00b6 0x1d46ee405b81de) (w 0x59a032c0df003a 0x734044c13d195a 0x222c179885509d2 0x19404bc0390fb2)) (q (w 0xdc07b80ef001e 0xf442ee8c128137 0x13bc65884c502f2 0x26c0de80bd0a72) (w 0xdc1bc800f00b6 0x16e07780f701be 0x4c42ee804910b1 0x5f444687dd02ea))) (q (q (w 0x22b4437889b0272 0x3c07b80ef00b6 0x1f6a024c037000e 0x19a02dc01d0362) (w 0x252418b85ab030e 0x102c0a181b7154a 0x25a033c37911d2 0x16e34c867500b6)) (q (w 0xa9a04dc067001e 0x26c1bc8871036e 0x12401b8067035e 0x22bc09888588137) (w 0x226c44682a70fba 0x19c04d88ad10de 0x19e0248037000e 0x9dc4ed80b90f31)))) (q (q (q (w 0xde400786130bce 0x5e204dc4ef003a 0x4e410b809b0cda 0xdc0078067000e) (w 0x34c43880948137 0x3c02483790136 0x226204ac03700ce 0x3c04a800919f2)) (q (w 0x4d4453409580ce 0x55c06d409b803a 0x229c33988e90a1a 0x6f404d80091132) (w 0x1240338139012a 0x3c0038379006e 0xf040da80b6800f 0x19d41bc86b905da))) (q (q (w 0xde003800f0d32 0x33e40db81af054d 0x1261bc80ef10e2 0x29a42f682ed0f95) (w 0x50c0db828f030e 0x3dc65e867311d2 0x25c033c379001e 0x362024c00f0092)) (q (w 0x8f43a7409587fe 0x124003406380c6 0x18c4e64037806e 0x3dc0a18c3b1c26) (w 0xa9c09887dc8093 0x4b4035886f1136 0x9a035c0fd017e 0x26942f68abb056a))))))) (q (q (q (q (q (q (w 0x24ca013c67b001e 0x384c33d8c5b00c6 0x18e17d8751084e 0x1b403580671119) (w 0x1c0358059036e 0x1244464067806e 0x18a024c059115a 0xb472887171b92)) (q (w 0x16470984270092 0xdc003806b00ce 0x27241bc8020805b 0x13a010c67b134a) (w 0xde01080ef0af6 0xdc0078c6d18e9 0x52403d40379b72 0x3c2f6837912b2))) (q (q (w 0x1642bd80210093 0x3c01b80031126 0x70a01bc007005a 0x46c024404f8d82) (w 0x4cc08d80210266 0xdc099811b019a 0x2f2010c007005a 0x3c01080f700ca)) (q (w 0x229c3368008805b 0x6d4247850d11f2 0x2fc4ac8117142e 0x5e40a1805106f2) (w 0x3c2f6828f0ff2 0xb60038021005a 0x3cc01bc451149d 0x1fe40ff816d02e6)))) (q (q (q (w 0x2aec0f482b50c26 0x4e2024c00f0bda 0x1c007802d1356 0xa9c3ef402d8042) (w 0x3c62088bd026a 0x17b427781d90cda 0xb400180bd000e 0xb66dc800f0042)) (q (w 0x2444c89d51165 0x26ac6f94059801e 0xb402c84b90092 0x1e6dc80070042) (w 0x2046cf80c91281 0x33e43dc402189d2 0xb600387a9003a 0x1eec04089550f91))) (q (q (w 0xb43de800f000e 0xb600387a90f76 0x6ac3d98021025d 0x13a401681cd195a) (w 0x1f240c687c10ac6 0x1c00787bb0102 0x4c454687b88043 0x3c3dd80810f92)) (q (w 0x1c01087bd005a 0x5fc555810e8043 0x54c281402d89ce 0x1c6c22286f5176a) (w 0x14c03b82730c32 0x35c2138989014e 0x1f0c3da867b0a3a 0xffc0c84049800e))))) (q (q (q (q (w 0x1f2401087b3042e 0x1c00787bb0102 0x1f046cf807080b3 0x843d982fb00b2) (w 0x1c3dd80810f92 0xd740024021801e 0xbec00387c30f6a 0x37c55240058f66)) (q (w 0x37dc1bc86130b52 0x1c26381a509de 0x69202cc00f0042 0x3c01084c70cda) (w 0x250402c4063800e 0x1ef4003800f00c6 0x150c2494059800e 0x196c290815902de))) (q (q (w 0x2b45088a79182e 0x1f0c1cd81150f92 0x250425c82170af6 0x3c01086130b66) (w 0x164003866d0f7e 0xb8c32582d680c7 0xbc32d852102d6 0x25bc53b869702ca)) (q (w 0x16cc2e287c310e2 0x1c3df800f0c26 0x1efc0318004805f 0x16400384b90cda) (w 0x45434a40058b6e 0x1f245e589f10092 0x85c00280090f72 0x3c0108059000e)))) (q (q (q (w 0x161431389e0800b 0x5ac290849502aa 0x3a042d785b303de 0xe6c3e1859b0c26) (w 0x1f246fb8007001e 0x1646cf834b1246 0x143e08e750f72 0x18e003800f0042)) (q (w 0x39d42cf8379005d 0x1f0c052402f801e 0x1ecc01780e71cea 0x143e0800f00c6) (w 0x160108059000e 0x1c3e187b50185 0x25409587c08043 0x1f2433d80210f7e))) (q (q (w 0x1ee400780070102 0x1ef400384e9003a 0x3fc08c4021800e 0x1f0c3da8c4701d6) (w 0x322017c005000e 0x2e4c185405989d2 0x1f0431486450ffa 0x17b401787bf00b2)) (q (w 0x1f243dc80210f66 0x14040801d09d2 0x8600387bd001e 0x14277830f1bed) (w 0x1ef40078021034a 0x8940e14021800e 0x122417781010086 0x354313847f0462)))))) (q (q (q (q (q (w 0xffc2f88d3909f2 0x17b400380810042 0x10ba017c005001e 0x2934314854714aa) (w 0x19ec029802f0f82 0x1f0c3da80270f7e 0x1f2401080050bda 0x9e003800f0102)) (q (w 0x1ecc01680490f71 0x844aa87a9004e 0x3c00380810f92 0xda010c0070f76) (w 0x65c0b68deb166e 0x2aec30981ff056a 0x842cc80070f86 0x37dc002800f0bda))) (q (q (w 0x142cc87b91bf2 0x1600780070042 0x1432740078bea 0x860028406801f) (w 0x23ec3a482071c51 0xc0c25b8b8305ae 0x53c0128815020a 0x38462880b100aa)) (q (w 0xfc18f8331038a 0x8ba012c005024e 0x11146da4027800a 0x2abc5668106805b) (w 0x4da017c51d1312 0x161c2c5854d060a 0x2be412d81230a3a 0xde0e2839501fa)))) (q (q (q (w 0xfe1ca821509a5 0x62a021c07d0835 0x24c1fe8aa90586 0x10c0348e170032) (w 0x12600281cb0036 0xc72029c0050405 0x141ac4059800a 0x196002866e80c7)) (q (w 0x44a033c0050215 0x140f84069800a 0x1b6002817680d7 0x2d2038c0050d49) (w 0x140c54077800a 0x6e002801a80f7 0x15a03ec0050e3d 0x140ca4057800a))) (q (q (w 0x26e00281fc812b 0x8d2008c0050021 0x140ed40a1800a 0x29e00281a0814b) (w 0x102056c005027d 0x1400b4041800a 0x5e01088b0800b 0x1dac361861f07a9)) (q (w 0x11c448685530ec2 0x196432d86810b7e 0x1a8c57a8c1d0246 0x258a058c6291a52) (w 0xe54106808b0cba 0x2ce05e88968117 0x229a05ac1391161 0x23c205bc8a50012))))) (q (q (q (q (w 0x16c425f40b98432 0x90c05c8353141e 0xe4c25783f305ca 0x61205cc1c1071e) (w 0x243e440bd80da 0x29c07440bf8f8e 0x34840e181cd02c6 0x29e655856109d2)) (q (w 0x19e03380690385 0x224c42a828d0f71 0x3c4454069801e 0x1a4007888c8187) (w 0x8ac269889080d3 0xcec19e838d0416 0x1ee403b80a1027a 0x3c44b888d1296))) (q (q (w 0x1a6061800700d2 0xe544a38331005d 0xbe3de87b300d2 0x228a064c51b14d5) (w 0x166c0d3807916c2 0x1c0648af900ee 0xf841e380bc80f3 0x2343718687023e)) (q (w 0x2360e1807d0136 0x1c402181cb018e 0x1e43e9879110ba 0x216c49d81bb02b6) (w 0xcc403b81c5006e 0x51a01bc00701fa 0x9645228aaf028a 0x1e600383951152)))) (q (q (q (w 0x6d404c80710119 0x1e6c063808700f2 0x3ea03cc8ab11b6 0x320c309828106de) (w 0xcc403c82ed0116 0x21641ca8ba51152 0x2e941ca80b1000e 0xbc07e803710b2)) (q (w 0xbe003833100d2 0x1c45889b11175 0x432017c069005e 0x444fd40378142) (w 0x22e00387be80f3 0x10cc33d82070d25 0x162c04585eb15ba 0x1ed403c854d0a3a))) (q (q (w 0xdc0088af91752 0x70c0298180806f 0x28409e80710676 0x153409b4053815a) (w 0xacc06f85870b16 0xeec052836900b2 0x14c19d838d0302 0xdc03b80a1027a)) (q (w 0x1a418f81b70972 0xde003802f0022 0x9642cd836d0105 0x24bc45583bb06aa) (w 0xcf419d822b071a 0x52c0a8811d0096 0x28402987dd0e32 0x22a4008831f036e))))))))) (q (q (q (q (q (q (q (w 0x2b440d1404b800e 0x20e14482df03ca 0x12cc0688afd0981 0x1bc1a989bb0296) (w 0xefc06082450482 0x2dec38d871705da 0x6dc09e80830cf6 0x10443788a9063e)) (q (w 0x440258ba916b2 0x1a401780370f7a 0xd5c4614037800e 0x28409e833d0456) (w 0x22ec45887c700ee 0xc7c0db80371106 0x226a017c007005e 0x1a4017889d1362))) (q (q (w 0x26346c8402f800e 0x84017403787ae 0x2841148336805f 0x2cb42d983008083) (w 0x152c62085e71aae 0x12e00386130cf6 0x1a644b807910c5 0x152c447807910b5)) (q (w 0x1a203cc007145a 0x3c51680790096 0x12e010802f0a96 0x12dc67b82d707ed) (w 0x5a034cc210242 0xbc007888d1b26 0x5e003804b1152 0xea017c06500e9)))) (q (q (q (w 0x5c00e809706fe 0x158c27480888077 0x98c557404b839a 0xeda03ac7f3065e) (w 0x1f402c833b0136 0x2bc03640418082 0x1cc0a840418082 0x1d1c03489bb004e)) (q (w 0x308438e87170e4e 0x4845ac86ca804f 0x1bc1a94069824a 0x1ee2037c14f0296) (w 0x7430985e70466 0x1eec3df87c30f8e 0x1c33d87b5002e 0x216c01f88b480e7))) (q (q (w 0x840394079800e 0x216c30688b480e7 0x63400f4089800e 0x321c13e836f14d2) (w 0x2abc30386310c5e 0x5c34c801d0072 0x18341ca867b0662 0x215200fc073000e)) (q (w 0xdbc1be80c50846 0x93c6ab87d30c62 0x24ec4cb83730dde 0xcc400b81b710b6) (w 0x165201cc0070cf6 0x1e743ef813b0176 0x36d42a9861309ee 0x81c0da805f0ed6))))) (q (q (q (q (w 0x18c42f78c8312ee 0x356c3e585430c0e 0x2bdc17688d9155e 0x15ec01c8395003e) (w 0x1a6435c8073002e 0x744054401f800e 0x5c00e88970a2e 0x236c3d286990d72)) (q (w 0x7e039801f10c6 0x8ac1ff84630671 0x1a642ec8c071c9e 0xe600380a1002e) (w 0x223c12580530fbd 0x16a046c007001e 0x29146ab8acf14d2 0x268c046861306e6))) (q (q (w 0x5c01c8b7b164e 0xc7c0db801100e6 0xe6003801f0cf6 0xec211804b0fbd) (w 0x1cc18f81b7002e 0xdbc1bf80150f96 0x445d482ed0782 0xe457b8b27003e)) (q (w 0x12c3f34039800e 0x7444b803b866a 0x1c45d8613002e 0x173200fc01f0072) (w 0x7a01cc855007e 0x108c061401f8042 0x355c318836f06fa 0x21ac2f386ef049e)))) (q (q (q (w 0x2274309867b1142 0x7c0c78007003e 0x1b2437d806a803f 0x19840008642807f) (w 0x1fec5b485ad007e 0xdf430386311a5a 0x93c55788d906de 0x7c30985e71312)) (q (w 0x12e1ca860d0cf6 0x22d404582170509 0xe54306801f0096 0x17c016404b800e) (w 0x153c64183bf06de 0x23643e586310a86 0x12c2f682ed155e 0x1ae400f8017072a))) (q (q (w 0x2ac2016c6990cea 0x265c1a6824f005e 0x5c198802d1276 0xb6003801f098e) (w 0x5c001800f111d 0x1ee2025c007003e 0xac04f405b801e 0x12741ec8dfd0002)) (q (w 0x1b7c46c83af0cae 0x1c6c72c873b0eb6 0x7fc5a18b69040e 0xdbc00b80030af6) (w 0x184c33d87f506fa 0xfa000c5e7003e 0x37c44981511c7e 0x78402c805b001e)))))) (q (q (q (q (q (w 0xdbc1be87f50002 0x318c1278d5706d2 0x12c30985e71312 0x7c00b80030142) (w 0x601680110cf6 0x31dc1b0802700b5 0xdfc1b78ba9164e 0x17b417680150782)) (q (w 0xb418f80110002 0x1c00f80170006 0x22d42f180788003 0x1c00088bb00c2) (w 0x5651e885c8007 0x1f1a013c02f0fcd 0x184155402b8002 0xe441738268805b))) (q (q (w 0x35ac6d78a67072e 0xb442f885d161a 0xae01580610112 0x1834461821700e9) (w 0x7c4318395024e 0xae010802b0002 0xdf4318862f0845 0x231c5968c0f005b)) (q (w 0x184c17689ed0662 0x400785e90072 0x52017c02b0006 0xac001861305da) (w 0xb200ac02f00c2 0x2b545968c0f058e 0xe430989ed002a 0xac17680030bd2)))) (q (q (q (w 0xe1988001001e 0x57c2ae805d1d0d 0x4241268040802b 0x19ec26380170ba2) (w 0xc05088bb0c26 0x7c000800f112e 0x29fc301402b800e 0xac461822b042e)) (q (w 0xc05080010d32 0x1f1c01385ef0057 0xefa00bc0170002 0xac17680030022) (w 0x1f1c034806e804f 0x4415b80270c8e 0x19ec44188c70006 0x5c44b802b1176))) (q (q (w 0x840038001003e 0x22a409a87de8003 0x12e4045802501e2 0x216c45e81790012) (w 0x1c19888b71176 0x2043e440038002 0x1ea00bc0010f76 0x1f1a00fc08f0442)) (q (w 0xa40b54025802e 0x2c9402a85b3167a 0x69c02884b90c26 0x17742cd81c516c2) (w 0x74c0c440278002 0xa60e285dd0a3a 0xcc401480270165 0x4001802500a2))))) (q (q (q (q (w 0x13141e88e80804f 0xa6277853900ca 0x15c228803107b1 0x1ce43098e81186a) (w 0x32a41de80450486 0x6f42fb81b91472 0x166c25c801d0052 0x7600085dd00a2)) (q (w 0x73435c812914e5 0x2dc12584e9037a 0x9400e80b30012 0x9c09c80db0006) (w 0x7c3bc401d8002 0x44678071003f 0x3743d28ba30352 0x15ec28e86bd15da))) (q (q (w 0x3c05988a5119e 0x9600085b7003a 0x233c01282510169 0x96000801d114a) (w 0x9e00080230165 0x3c05980250045 0x2ca00ec001003a 0x960058023801e)) (q (w 0x400185dd003a 0x2c7a015c7c70053 0x19407c402d895e 0xc61bf8e04805f) (w 0xc43d284ab0139 0xc607c806700fe 0x7141be84970de1 0xb9437840398726)))) (q (q (q (w 0x24d41c980390122 0x1ea01fc12705b2 0x72c0d4808f035a 0x394c01f87a51746) (w 0x22c40e28c370a26 0x231c0018331005e 0xa4431802b119e 0xc2017c001003a)) (q (w 0xcc01e88b109de 0x231c198802f0fce 0xa4431802b119e 0x3532017c001003a) (w 0xb6401c802d0c3a 0x39407a8513186e 0x26542a481c503ae 0x7a016c4af0a3a))) (q (q (w 0x72c002801b0352 0x150c01687a51746 0x14740eb899501be 0x12bc46788c70662) (w 0xbc0598a490fce 0xac0018863003a 0x356a001c0010052 0x6c00f402d8172)) (q (w 0x15a43d28ba30956 0x7e00081cd119e 0x1f9c00188b1005a 0xcc401780b31492) (w 0xa4431802b118e 0x2a001c001003a 0x3c05980091aee 0x400385b7002e))))))) (q (q (q (q (q (q (w 0x2841d380ae803b 0x92c02981bc8053 0x246bb800b114e 0x16dc00e800f0166) (w 0x7600380010006 0xae03e806d00b1 0x3c0508bbd016d 0x400e8003119e)) (q (w 0xbe00e87c6805b 0x7446780a10205 0x1f9a018c0010006 0x3404d802b1492) (w 0x2cc05080290062 0xc00e88cf001e 0xe000802f005a 0x7144fd854309c5))) (q (q (w 0x40c683ff016a 0x229c00188c50eee 0x36000800f0166 0x11b420e80470aad) (w 0x7144fd8b29091e 0x85c0c683ff016a 0xc46288cb010a 0x23740068001114e)) (q (w 0x760008022801b 0x400e800d1179 0x361988017000e 0x1c0008d931179) (w 0x22006c00d003a 0x360068017801e 0x6a4088808f00f5 0x343e3401d810e)))) (q (q (q (w 0x31c03e80048047 0x289c3d24029803a 0x233c461851d0052 0x3400185cd114a) (w 0xa60008023001e 0x233c01484870169 0x3445280031186 0x2ecc01340298002)) (q (w 0xa400088cf0aea 0xc00688c3114a 0x11240bd8ca68053 0x30dc16c8393038e) (w 0x233c46386bd0a26 0x1e9400081c50af6 0x8c4678e53003a 0x85c19888630052))) (q (q (w 0x4001800d1186 0x16242488e36803b 0xae29181c51c6a 0x148c01585491c6d) (w 0x38da015c1c51c6a 0x71471a8c8b092a 0x1f9c01589950a92 0xa401188c7003a)) (q (w 0x76006833110c6 0x2c140bd8365019d 0x30dc4ca85490d7a 0x742e6851d0a26) (w 0xcc42bd8023038a 0xc46188cf118e 0x400688630052 0x1ec03680aa803b))))) (q (q (q (q (w 0xae00081cd119e 0xb631d82270b9d 0xb401580df11e1 0x1f9c461821718d6) (w 0x173443180231492 0x233c0148003001e 0x4006801d1162 0xb40e0801e805b)) (q (w 0x29243f3801d1162 0xc00785cd0046 0x2312006c00d0052 0xce200ec001002e) (w 0x28400e822b0736 0x37c1b48058803f 0x2a740a583bb0136 0x47400880a1114e))) (q (q (w 0xe3444480250002 0x284115833d0672 0x34001801f003a 0x5e00b80070002) (w 0x5c46780ed1185 0x4001800d0142 0x8405940038042 0x18445a400d8002)) (q (w 0xc57b85e90bc6 0x3c0064017800e 0x403b80b4801b 0x1f2200ec003000e) (w 0x17ac005801d0002 0x400688cf117a 0xb4a00fc0070006 0x32d439881b90ea6)))) (q (q (q (w 0x232c39681bd006e 0x22f42f5800b110e 0x1c000800d0006 0x30241a385928047) (w 0x13a465586b90386 0x1c400f81cd0ac6 0x2fc06d80b70046 0x233c45e85eb0016)) (q (w 0x1c001800d0002 0xabc4624023801e 0x136c39583ed07fe 0xd4409e85630106) (w 0x13a41768959077e 0xc7c45e85eb1196 0x1c00180010022 0x2c05b801f0046))) (q (q (w 0xc45e88cf0bd6 0x1c000800f001a 0x2c00487c68017 0x7600e801f801e) (w 0x7c0e285130649 0x22c444188c7003a 0x34005800910c6 0xf1a00fc00f0006)) (q (w 0xa5c343826b08be 0x10c0e18185012a 0x1404031807d0ef2 0x81c154807b0126) (w 0x9c34b81cb06d2 0x162c3d2848f15ae 0x231c3098aed186e 0x7c00888bb1106)))))) (q (q (q (q (w 0x24458801d0a3a 0x1c006800f0016 0xcd405387e6803b 0x7445d86130fde) (w 0xc006800b0012 0xea00fc007001e 0x3400488bb0c26 0x7400f800f000e)) (q (w 0x794211401f8016 0x1704316862b16b6 0x5c309859b042a 0x184c4f6800d0006) (w 0x37941a388e28047 0x422012c56906d2 0x49c6924027866a 0x25f400c40298006))) (q (q (w 0x2401580050146 0x67a002c00f039a 0x12470b80150126 0x10c3bc800500fa) (w 0x4c255801b1a1e 0x4242b481cd0052 0x8c46187c71492 0x22ec44188c710c6)) (q (w 0x340078009016e 0x13200cc0070002 0xc7c2cd803505ca 0xc00082ed002e) (w 0x5e1db804e8003 0x1f400b80251c09 0x27b400088c31c86 0x15a445d8613118e)))) (q (q (q (w 0x3c00481cd0752 0xdbc4ac4023800e 0x600180110002 0xac75182750c45) (w 0x230c721807d002e 0x10d4252853b0002 0x15a445d88c70046 0x1c00481cd0752)) (q (w 0x3a840024001801e 0xea4004807d002e 0x15a400d80430956 0x122001c00f039a) (w 0x6c3bc8003002a 0xea42b480090956 0x4a001c00f039a 0x643e380030002))) (q (w 0x184c013800f0012 0x2c00488bb003e 0x1c007800d003a 0x42) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h62 h64 h76 h79 h100 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3996,(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,(R u100 Z1800 100),(R Z2695 u120 120)⟩,⟨⟨Z179,Z4094,Z179,Z179⟩,(R u85 Z1068 85),(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨Z480,(R u57 Z1248 57),(R u37 Z2290 37),Z3493⟩,⟨Z716,(R u62 Z1518 62),Z2444,Z3854⟩⟩,⟨⟨⟨Z35,Z4018,Z35,Z35⟩,Z962,(R u100 Z1869 100),Z2798⟩,⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1108 85),(R u100 Z2044 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1352,(R u62 Z2343 62),Z3559⟩,⟨(R u79 Z766 79),Z1592,Z2545,Z3912⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1896 101),(R Z2855 u120 120)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3318⟩,⟨(R Z562 u76 76),Z1422,(R Z2380 u126 126),Z3645⟩,⟨(R u32 Z794 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨Z460,Z1194,(R Z2221 u123 123),Z3412⟩,⟨Z651,(R u85 Z1475 85),Z2414,Z3752⟩,⟨Z883,(R u100 Z1751 100),(R u56 Z2652 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4001,(R u1 Z16 1),(R u1 Z16 1)⟩,Z934,Z1811,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,Z1076,(R u101 Z1998 101),(R u62 Z3167 62)⟩,⟨Z492,Z1288,(R u101 Z2317 101),Z3500⟩,⟨Z720,Z1543,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u37 Z1878 37),(R u56 Z2811 56)⟩,⟨⟨(R u79 Z344 79),Z4133,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1129,Z2052,Z3246⟩,⟨Z528,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2347,Z3608⟩,⟨(R u79 Z770 79),(R u79 Z1598 79),Z2557,(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z1016,Z1905,(R u56 Z2863 56)⟩,⟨⟨Z405,Z4157,Z405,Z405⟩,(R u85 Z1168 85),Z2181,Z3323⟩,⟨Z576,(R (R Z1443 u76 76) u96 96),Z2387,Z3661⟩,⟨(R Z799 u15 15),(R u37 (R u1 Z1677 1) 37),Z2630,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,(R u21 Z1046 21),Z1958,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z466,(R u56 Z1198 56),(R u100 Z2254 100),Z3420⟩,⟨Z671,Z1500,(R u79 Z2418 79),Z3756⟩,⟨Z898,Z1756,(R u56 Z2660 56),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,(R u100 Z1850 100),Z2753⟩,⟨⟨Z286,Z4117,Z286,Z286⟩,(R u21 Z1081 21),(R u56 Z2019 56),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z504,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2332 62),Z3506⟩,⟨(R u79 Z755 79),(R u32 Z1557 32),Z2483,Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u37 Z1885 37),(R u56 Z2815 56)⟩,⟨⟨(R Z374 u136 136),Z4138,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1140 21),(R u57 Z2070 57),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z538 u15 15),Z1372,Z2356,Z3613⟩,⟨(R u79 Z774 79),(R u32 Z1609 32),(R (R Z2565 u58 58) u178 178),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u37 Z1910 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u1 Z420 1),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1449 21),Z2399,Z3668⟩,⟨Z818,Z1712,(R Z2643 u113 113),Z3944⟩⟩,⟨⟨⟨Z152,Z4086,Z152,Z152⟩,(R u21 Z1057 21),(R u37 Z1969 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z472,(R u56 (R u32 Z1202 32) 56),(R u100 Z2263 100),Z3428⟩,⟨(R Z695 u142 142),(R u62 Z1507 62),Z2425,Z3773⟩,⟨Z904,Z1784,(R u100 Z2676 100),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R u100 Z1865 100),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨Z291,Z4123,Z291,Z291⟩,(R u85 Z1104 85),(R u56 Z2027 56),Z3211⟩,⟨(R Z509 u76 76),Z1325,(R u62 Z2339 62),Z3522⟩,⟨(R u79 Z762 79),Z1566,Z2487,Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u101 Z1891 101),Z2849⟩,⟨⟨Z391,Z4143,Z391,Z391⟩,(R u21 Z1144 21),Z2117,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨(R u79 Z555 79),(R (R Z1389 u89 89) u123 123),Z2368,Z3639⟩,⟨(R u32 Z789 32),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2606,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1033,(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨(R u65 Z437 65),(R u32 Z1190 32),(R (R Z2217 u105 105) u123 123),Z3357⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1461 21),Z2409,Z3691⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1734 u36 36),Z2647,Z3950⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4090,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1062 85),(R u37 Z1973 37),(R Z3103 u123 123)⟩,⟨Z476,(R (R Z1232 u96 96) u120 120),(R u37 Z2278 37),Z3471⟩,⟨Z706,(R u62 (R u32 Z1513 32) 62),Z2429,Z3820⟩,⟨Z921,(R u100 Z1796 100),(R u100 Z2683 100),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3997,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u100 Z1801 100),Z2700⟩,⟨⟨(R u100 Z180 100),Z4097,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1069 85),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨Z481,(R u57 Z1251 57),(R Z2299 u173 173),Z3495⟩,⟨Z717,(R u62 Z1519 62),Z2450,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,Z967,(R u100 Z1870 100),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u79 Z334 79),Z4128,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),Z2046,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1353,Z2344,Z3560⟩,⟨(R u79 Z767 79),(R u79 Z1595 79),Z2547,Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1898 101),(R Z2856 u120 120)⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319⟩,⟨Z566,Z1424,Z2382,Z3647⟩,⟨Z795,Z1659,(R (R Z2618 u59 59) u179 179),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1040,(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨Z462,(R u56 Z1195 56),(R (R Z2222 u105 105) u123 123),Z3415⟩,⟨(R u79 Z656 79),(R u85 Z1481 85),(R u79 Z2415 79),Z3753⟩,⟨Z894,(R u100 Z1752 100),(R u56 Z2654 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z272 u5 5),Z4114,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R u62 Z3168 62)⟩,⟨Z495,Z1294,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4025,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,(R u37 Z1879 37),(R u56 Z2812 56)⟩,⟨⟨(R u79 Z346 79),Z4134,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1130 21),(R u100 Z2055 100),Z3257⟩,⟨Z532,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2348 62),Z3610⟩,⟨(R u79 Z771 79),(R u79 Z1599 79),Z2560,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u37 Z1906 37),(R u56 Z2869 56)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u85 Z1170 85),Z2188,Z3325⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1445 u76 76) u96 96),Z2388,Z3663⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1678 1) 37),Z2639,Z3941⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u21 Z1048 21),(R u37 Z1959 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z469,(R u32 Z1199 32),Z2255,Z3424⟩,⟨Z677,(R u32 Z1501 32),Z2420,Z3757⟩,⟨Z899,Z1763,Z2662,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u100 Z1853 100),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z287,Z4118,Z287,Z287⟩,(R u21 Z1083 21),(R u56 Z2021 56),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z505,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2333,Z3517⟩,⟨(R u79 Z756 79),(R u32 Z1558 32),Z2484,Z3904⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,Z983,(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨(R Z375 u136 136),Z4140,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1141 21),(R u57 Z2074 57),(R Z3261 u125 125)⟩,⟨(R u79 Z550 79),Z1373,Z2359,Z3632⟩,⟨(R u79 Z775 79),(R u32 Z1614 32),(R (R Z2567 u58 58) u178 178),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1026,(R u37 Z1911 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u1 Z421 1),(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨(R (R Z639 u5 5) u15 15),(R u21 Z1452 21),(R Z2404 u15 15),Z3670⟩,⟨Z830,Z1729,(R (R Z2644 u113 113) u123 123),Z3945⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R (R u122 Z2998 122) u126 126)⟩,⟨Z473,Z1214,(R u100 Z2266 100),Z3445⟩,⟨(R Z697 u142 142),(R u62 Z1510 62),(R u79 Z2426 79),Z3774⟩,⟨Z906,Z1785,Z2677,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R u100 Z1866 100),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z293,Z4124,Z293,Z293⟩,(R u85 Z1105 85),(R u56 Z2031 56),Z3225⟩,⟨(R Z511 u76 76),(R u122 Z1330 122),Z2340,Z3524⟩,⟨(R u79 Z763 79),Z1571,(R u57 Z2490 57),Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z990,(R u101 Z1892 101),Z2850⟩,⟨⟨Z392,Z4145,Z392,Z392⟩,(R Z1154 u151 151),Z2135,(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨(R u79 Z556 79),(R (R Z1390 u89 89) u123 123),Z2370,Z3641⟩,⟨Z790,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2610,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1036,(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨(R u65 Z443 65),(R u56 (R u32 Z1191 32) 56),(R Z2218 u105 105),Z3359⟩,⟨(R u79 Z645 79),(R u21 Z1462 21),Z2411,Z3696⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1735 u36 36),(R u56 Z2648 56),Z3951⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,(R u85 Z1064 85),(R u101 Z1985 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z477,(R u57 Z1239 57),(R u37 Z2281 37),Z3488⟩,⟨Z710,(R u32 Z1514 32),Z2435,Z3823⟩,⟨Z922,(R u100 Z1797 100),(R u100 Z2687 100),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,Z928,Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z183 100),Z4098,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1073 85),(R u101 Z1996 101),(R u57 Z3124 57)⟩,⟨Z484,(R u57 Z1254 57),(R u101 Z2304 101),Z3496⟩,⟨Z718,(R u62 Z1520 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u37 Z1873 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R u79 Z335 79),Z4130,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),(R u100 Z2048 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1355,(R u62 Z2345 62),Z3561⟩,⟨(R u79 Z768 79),(R u79 Z1596 79),Z2548,Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1901 101),(R u56 Z2860 56)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R u85 Z1166 85),(R Z2165 u105 105),Z3321⟩,⟨Z567,Z1429,Z2383,Z3649⟩,⟨(R u32 Z796 32),(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u59 59) u179 179),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1041,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z463,(R u32 Z1196 32),Z2250,Z3417⟩,⟨(R u79 Z657 79),(R u85 Z1487 85),Z2416,Z3754⟩,⟨Z896,(R u100 Z1753 100),Z2656,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R u100 Z1846 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z284,Z4115,Z284,Z284⟩,(R u21 Z1078 21),Z2009,(R u62 Z3178 62)⟩,⟨Z502,Z1296,Z2329,Z3503⟩,⟨Z723,Z1553,Z2473,Z3900⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R u37 Z1880 37),(R u56 Z2813 56)⟩,⟨⟨Z353,Z4135,Z353,Z353⟩,(R u21 Z1131 21),(R Z2061 u120 120),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z533 u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 Z2349 62),Z3611⟩,⟨(R u79 Z772 79),(R Z1601 u96 96),(R (R Z2562 u58 58) u178 178),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,(R u37 Z1907 37),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1446 u76 76) u96 96),Z2390,Z3665⟩,⟨(R u79 Z807 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u123 123),Z3942⟩⟩,⟨⟨⟨Z146,Z4084,Z146,Z146⟩,(R u21 Z1050 21),(R u37 Z1960 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z470,(R u56 (R u32 Z1200 32) 56),(R u100 Z2257 100),Z3425⟩,⟨Z683,(R u32 Z1503 32),(R u79 Z2421 79),Z3765⟩,⟨Z901,Z1765,(R u56 Z2665 56),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u100 Z1857 100),(R u56 Z2765 56)⟩,⟨⟨Z288,Z4119,Z288,Z288⟩,(R u21 Z1085 21),(R u56 Z2025 56),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R Z506 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2335 62),Z3519⟩,⟨(R u79 Z757 79),(R u32 Z1560 32),Z2485,Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4031,(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u101 Z1889 101),Z2824⟩,⟨⟨Z382,Z4141,Z382,Z382⟩,(R u21 Z1142 21),(R u57 Z2076 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u79 Z551 79),Z1384,Z2362,Z3633⟩,⟨Z777,(R u32 Z1620 32),(R Z2590 u113 113),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u37 Z1912 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R Z429 u137 137),Z1188,Z2201,Z3352⟩,⟨(R (R Z640 u5 5) u15 15),(R u21 Z1456 21),(R Z2406 u15 15),Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),Z1730,(R Z2645 u123 123),Z3947⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z3052⟩,⟨Z474,Z1220,(R Z2272 u76 76),Z3446⟩,⟨Z702,(R u32 Z1511 32),(R u79 Z2427 79),Z3794⟩,⟨Z908,(R Z1787 u36 36),(R u100 Z2681 100),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,(R u100 Z1867 100),(R u62 Z2770 62)⟩,⟨⟨(R Z298 u69 69),Z4125,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R Z2033 u36 36),Z3227⟩,⟨Z512,(R Z1335 u89 89),(R u62 Z2341 62),Z3525⟩,⟨(R u79 Z764 79),(R Z1579 u15 15),Z2511,Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u101 Z1894 101),Z2852⟩,⟨⟨Z395,Z4147,Z395,Z395⟩,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨(R u79 Z557 79),(R (R Z1391 u89 89) u123 123),Z2373,Z3642⟩,⟨(R u32 Z791 32),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2613,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨(R (R Z455 u89 89) u105 105),(R u56 Z1192 56),(R (R Z2219 u105 105) u123 123),Z3375⟩,⟨(R u79 Z647 79),(R u21 Z1464 21),(R u79 Z2412 79),Z3742⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1749 100),Z2649,Z3952⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4092,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1065 85),(R u101 Z1986 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z478,(R u57 Z1242 57),(R u37 Z2284 37),Z3489⟩,⟨Z714,(R u62 (R u32 Z1515 32) 62),Z2437,Z3824⟩,⟨Z923,(R u100 Z1798 100),(R u100 Z2689 100),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4000,(R u1 Z11 1),(R u1 Z11 1)⟩,Z932,Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4101,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R u62 Z3166 62)⟩,⟨Z491,Z1256,(R u101 Z2311 101),Z3498⟩,⟨Z719,Z1532,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u37 Z1875 37),Z2806⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1128,(R u100 Z2050 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z522,Z1358,(R u62 Z2346 62),Z3606⟩,⟨(R u79 Z769 79),Z1597,Z2551,Z3917⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R (R Z1015 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u56 Z2862 56)⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,(R u85 Z1167 85),Z2170,Z3322⟩,⟨Z570,Z1435,Z2385,Z3651⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1672 1) 37),Z2627,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z1957,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z465,(R u56 (R u32 Z1197 32) 56),(R u100 Z2251 100),Z3418⟩,⟨(R Z669 u69 69),(R (R Z1496 u89 89) u125 125),(R u79 Z2417 79),Z3755⟩,⟨Z897,(R u100 Z1754 100),(R u56 Z2658 56),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,(R u100 Z1849 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z285,Z4116,Z285,Z285⟩,(R u21 Z1080 21),Z2011,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z503,Z1305,Z2330,Z3505⟩,⟨(R u79 Z751 79),(R u32 Z1554 32),Z2482,Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R u37 Z1882 37),(R u56 Z2814 56)⟩,⟨⟨Z371,Z4136,Z371,Z371⟩,(R u21 Z1133 21),(R u57 Z2067 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z534 u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2351,Z3612⟩,⟨(R u79 Z773 79),(R u32 Z1608 32),(R (R Z2563 u58 58) u178 178),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1022,(R u37 Z1908 37),(R u56 Z2878 56)⟩,⟨⟨(R u1 Z414 1),Z4166,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1447,Z2394,Z3666⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u123 123),Z3943⟩⟩,⟨⟨⟨Z149,Z4085,Z149,Z149⟩,(R u21 Z1052 21),(R u37 Z1961 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z471,(R u56 Z1201 56),(R u100 Z2260 100),Z3427⟩,⟨(R Z694 u142 142),(R u62 (R u32 Z1504 32) 62),(R u79 Z2424 79),Z3769⟩,⟨Z903,Z1782,(R Z2671 u36 36),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z946,(R u100 Z1859 100),(R u56 Z2766 56)⟩,⟨⟨Z290,Z4121,Z290,Z290⟩,(R u85 Z1103 85),Z2026,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z508 u76 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2336,Z3521⟩,⟨(R u79 Z761 79),(R u32 Z1562 32),Z2486,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,(R u101 Z1890 101),Z2832⟩,⟨⟨Z385,Z4142,Z385,Z385⟩,(R u21 Z1143 21),(R u57 Z2080 57),Z3296⟩,⟨Z554,(R Z1388 u89 89),Z2366,Z3635⟩,⟨Z788,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2594,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,(R u37 Z1913 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u65 Z434 65),(R u56 Z1189 56),Z2214,Z3353⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1458 21),(R Z2408 u15 15),Z3690⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R (R Z2646 u113 113) u123 123),Z3948⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4089,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1061 85),(R u37 Z1972 37),(R u122 Z3091 122)⟩,⟨Z475,(R (R Z1230 u96 96) u120 120),Z2276,Z3449⟩,⟨Z705,(R u32 Z1512 32),(R u79 Z2428 79),Z3795⟩,⟨Z920,(R Z1788 u36 36),Z2682,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z959,(R u100 Z1868 100),(R u62 Z2771 62)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4126,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1107 85),(R u100 Z2042 100),Z3231⟩,⟨Z515,Z1341,Z2342,Z3557⟩,⟨(R u79 Z765 79),(R u79 Z1591 79),Z2541,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u101 Z1895 101),(R Z2853 u120 120)⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3317⟩,⟨Z558,(R (R Z1393 u89 89) u123 123),(R Z2376 u126 126),Z3644⟩,⟨(R u32 Z793 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨Z459,(R u32 Z1193 32),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨(R u79 Z648 79),(R Z1470 u157 157),Z2413,Z3747⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1750 100),Z2651,Z3953⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4093,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z479,(R u57 Z1245 57),(R u37 Z2287 37),Z3491⟩,⟨Z715,(R u62 (R u32 Z1516 32) 62),Z2439,Z3825⟩,⟨Z924,(R u100 Z1799 100),(R u100 Z2693 100),Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
