import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1466419) (lf 6241869851) (lf 3227907)) (node (lf 46732801122323) (lf 9298023808194401697964) (lf 8302034753247350751392) (lf 9663963152)) (node (lf 15100813457) (lf 8412634141899923931268) (lf 1925347) (lf 126455917625396)) (node (lf 1532077) (lf 7449747535) (lf 1728691) (lf 126459138850916))) (node (node (lf 4630814725) (lf 522450545680875540) (lf 12839352759550854397980) (lf 3244331)) (node (lf 1319061) (lf 17114325179) (lf 4280131071041755185188) (lf 98966515908636)) (node (lf 99517413531813) (lf 40136939708425) (lf 69826438291503) (lf 139650862661696)) (node (lf 15906250925) (lf 53331750395977) (lf 2023655) (lf 15906250925))) (node (node (lf 40134925950983) (lf 12685107355) (lf 8265136760400524181660) (lf 3227975)) (node (lf 33537319477269) (lf 9445602264933595480224) (lf 8781695141208057757862) (lf 1597475)) (node (lf 10847144907794593103878) (lf 647245) (lf 15906709681) (lf 17046683715)) (node (lf 11879702695) (lf 5839167571) (lf 1153060609606779068) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 106115557187741) (lf 6376054863) (lf 3309923)) (node (lf 4362346525) (lf 55530236715013) (lf 128108608659625) (lf 11274993704)) (node (lf 792726454291169416) (lf 6241787981) (lf 1007715) (lf 15772319828)) (node (lf 97318524493969) (lf 972894631594852500) (lf 9445881518900173848766) (lf 97318524493969)))) (node (node (node (lf 286727) (lf 1482931) (lf 14832853147) (lf 3350935)) (node (lf 46732801122309) (lf 4362592315) (lf 9445746396616225063072) (lf 13087408144)) (node (lf 319523) (lf 56630151028807) (lf 1639370194860736556) (lf 139650057355316)) (node (lf 1925307) (lf 14027448519) (lf 958517) (lf 139653278580836))) (node (node (lf 13221568645) (lf 99517749035156) (lf 121510733455517) (lf 3277107)) (node (lf 1777801) (lf 35738221944865) (lf 1044961022799544484) (lf 116558702215196)) (node (lf 125905424130181) (lf 468414498119122952) (lf 16040911055) (lf 14228676692)) (node (lf 12684992653) (lf 114912858284177) (lf 13946306040904549089338) (lf 12684992653))) (node (node (lf 9740205138888510980100) (lf 1548349) (lf 53332690034775) (lf 3195211)) (node (lf 2213753419977885646860) (lf 581699) (lf 1908841) (lf 15033172003)) (node (lf 15503581351) (lf 1695949) (lf 1153052362330144976) (lf 123158724870216)) (node (lf 11745419407) (lf 5839151123) (lf 69826438225983) (lf 11745419407))) (node (node (lf 13825851535) (lf 139100906021021) (lf 123160269373646) (lf 3309933)) (node (lf 6510092321) (lf 97926681079912863791333380) (lf 15638241481) (lf 11275165736)) (node (lf 1044931881915957384) (lf 7315628109) (lf 811059) (lf 15301640278)) (node (lf 11879702673) (lf 51682885648454) (lf 141304359002305) (lf 11879702673)))) (node (node (node (lf 1589380) (lf 33538661834789) (lf 53332555817045) (lf 3227925)) (node (lf 14295474325) (lf 8523358271) (lf 15504023779) (lf 123154966773776)) (node (lf 29140078370853) (lf 56630687883271) (lf 16980484301) (lf 116561118134336)) (node (lf 4094042157) (lf 14966972615) (lf 1040503) (lf 139653412798566))) (node (node (lf 11074183301) (lf 135252682358950) (lf 123709890928797) (lf 3309885)) (node (lf 3959660571) (lf 35738289045536) (lf 61029942616135) (lf 126454307012636)) (node (lf 810742502202318980) (lf 119311039013061) (lf 16040714415) (lf 15033983072)) (node (lf 1433647) (lf 14027432137) (lf 17114816731) (lf 1433647))) (node (node (lf 11342585993) (lf 35738221977645) (lf 69825498701911) (lf 3342667)) (node (lf 8117288054694580748428) (lf 1630403) (lf 7047274569) (lf 2064419)) (node (lf 22542605918217) (lf 1695939) (lf 1153052362061512880) (lf 15772221512)) (node (lf 1450033) (lf 51132995510293) (lf 572024230268092478) (lf 1450033))) (node (node (lf 7674638256168252850316) (lf 106115557073053) (lf 1843297) (lf 3285391)) (node (lf 53330676293649) (lf 112713432342661) (lf 1049465172316979368) (lf 105565196386356)) (node (lf 483373) (lf 14832738501) (lf 2023651) (lf 2064470)) (node (lf 106114751766673) (lf 123709622493385) (lf 17249050849) (lf 106114751766673)))) (node (node (node (lf 4630585349) (lf 270245118056103956) (lf 53332555767837) (lf 3227943)) (node (lf 99516339626117) (lf 140200686117051) (lf 4280131071041755430980) (lf 16912613392)) (node (lf 55528894341157) (lf 113263121064130) (lf 139104127590573) (lf 126456722931776)) (node (lf 7315365933) (lf 14966972559) (lf 8523800663) (lf 17047576702))) (node (node (lf 2617319431) (lf 8254890043) (lf 139103053717709) (lf 3260741)) (node (lf 14631256219) (lf 106115557105825) (lf 4353927054535982596134) (lf 139648446742556)) (node (lf 1368103) (lf 8560226109437932765320) (lf 17248936173) (lf 1925187)) (node (lf 4228243495) (lf 14027399313) (lf 141304224522429) (lf 4228243495))) (node (node (lf 86321394720901) (lf 11658630518499585720364) (lf 8523620447) (lf 3277149)) (node (lf 51681207517210) (lf 46734412161093) (lf 57731139051561) (lf 11274838056)) (node (lf 468400752277356552) (lf 1925339) (lf 958515) (lf 123159530176596)) (node (lf 35737416605713) (lf 522468140014665748) (lf 9445881521099734106334) (lf 35737416605713))) (node (node (lf 369322658980069395) (lf 139100905971885) (lf 53332622835744) (lf 3187075)) (node (lf 106113677893777) (lf 125908377247941) (lf 876643) (lf 116560312827956)) (node (lf 483363) (lf 8707854109071898083468) (lf 2056403) (lf 15033262176)) (node (lf 12953460905) (lf 123159866671304) (lf 1157564759124213952) (lf 12953460905))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 6376087635) (lf 3252619)) (node (lf 29139004465157) (lf 9298023808194401632412) (lf 9445746397716005191840) (lf 92368640737296)) (node (lf 15101075617) (lf 8412670172895966150788) (lf 2056427) (lf 12080472116)) (node (lf 1925293) (lf 6375989319) (lf 1126035161941164210) (lf 15301697636))) (node (node (lf 9463472261) (lf 103915996881045) (lf 123709890978005) (lf 3309867)) (node (lf 1777813) (lf 17114325167) (lf 130307497435301) (lf 105563585773596)) (node (lf 95119098552453) (lf 57729796874311) (lf 13503516619794991923246) (lf 13422362691)) (node (lf 12684992677) (lf 53331750363153) (lf 2056315) (lf 12684992677))) (node (node (lf 40134925950981) (lf 16845873339) (lf 9298167940976811278492) (lf 3260743)) (node (lf 51129505521685) (lf 1153027620231053472) (lf 9076843046387410583718) (lf 13422362659)) (node (lf 11745435815) (lf 745551) (lf 15906513073) (lf 17047249022)) (node (lf 12819243183) (lf 6107603027) (lf 1139548160517701820) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 139101174472891) (lf 8523604055) (lf 3178861)) (node (lf 6509830173) (lf 55531042086981) (lf 15638257865) (lf 123156577386536)) (node (lf 1044931881915957412) (lf 7315529805) (lf 1007699) (lf 16913170516)) (node (lf 11879702697) (lf 990909030104334484) (lf 9408965512754617893054) (lf 11879702697)))) (node (node (node (lf 286739) (lf 12550840499) (lf 14967070931) (lf 3178761)) (node (lf 10182981046450943836164) (lf 69823350956091) (lf 1859683) (lf 109960827043856)) (node (lf 417827) (lf 56630687899719) (lf 16980484325) (lf 12885450816)) (node (lf 128655344124076) (lf 14966989007) (lf 7852564565) (lf 15435915366))) (node (node (lf 10000375941) (lf 846776247694688404) (lf 139103053766813) (lf 3309875)) (node (lf 10805747849) (lf 292768064666468384) (lf 1062975421309026468) (lf 10469687324)) (node (lf 99517413499013) (lf 468418346611163144) (lf 16040911023) (lf 704579)) (node (lf 15906349229) (lf 15101206735) (lf 17114833147) (lf 15906349229))) (node (node (lf 9731907717) (lf 35738222026805) (lf 69825498701915) (lf 3244363)) (node (lf 121506840682645) (lf 680003) (lf 7047274597) (lf 15301640227)) (node (lf 126455515512999) (lf 1679555) (lf 1153052362330144944) (lf 125357748158536)) (node (lf 16040452263) (lf 14698586323) (lf 572024230805094494) (lf 16040452263))) (node (node (lf 6493974569610265067656) (lf 106115557138605) (lf 139653010940122) (lf 3342701)) (node (lf 35736342732817) (lf 97926681115943859833552900) (lf 15638241449) (lf 15771959336)) (node (lf 1044931881915941000) (lf 14027432133) (lf 679987) (lf 15435874390)) (node (lf 106114751766697) (lf 64877494984786) (lf 17249067233) (lf 106114751766697)))) (node (node (node (lf 1089541) (lf 33538661834773) (lf 53332555816989) (lf 3326229)) (node (lf 12147925125) (lf 8523341883) (lf 1053968771944571074) (lf 125353990062096)) (node (lf 55528357437477) (lf 98530627489893313900199942) (lf 16980484269) (lf 12885606464)) (node (lf 7315267629) (lf 16040714439) (lf 974951) (lf 2064491))) (node (node (lf 13221666949) (lf 1531963) (lf 139103322218701) (lf 3350935)) (node (lf 6107144219) (lf 35738154827808) (lf 61029808365639) (lf 10469859356)) (node (lf 1026915284316102788) (lf 114912455598217) (lf 140203773452495) (lf 15301640259)) (node (lf 3288719399) (lf 114912724066449) (lf 17114816699) (lf 3288719399))) (node (node (lf 110512261177481) (lf 35738221977629) (lf 6510338135) (lf 3178833)) (node (lf 8117414155484147122316) (lf 1728707) (lf 7047274537) (lf 17046683683)) (node (lf 468400752277372964) (lf 1794255) (lf 1153051262549885104) (lf 16913072200)) (node (lf 35737416622121) (lf 522468140014780484) (lf 572022031244836926) (lf 35737416622121))) (node (node (lf 7674638256168252850312) (lf 139101174472877) (lf 53332622934096) (lf 3309935)) (node (lf 10805813393) (lf 125908377215173) (lf 1925227) (lf 12080144436)) (node (lf 876589) (lf 15906480325) (lf 2023635) (lf 17046683734)) (node (lf 12953460909) (lf 15101272277) (lf 17249050817) (lf 12953460909)))) (node (node (node (lf 4630618117) (lf 522450545680990244) (lf 53332555702301) (lf 3260711)) (node (lf 117108525670533) (lf 12953575599) (lf 4280131071041755430948) (lf 139647641436176)) (node (lf 55528894275589) (lf 126457663250626) (lf 9298226494919463764140) (lf 12885778496)) (node (lf 3984766962290204639244) (lf 1712209) (lf 7986798679) (lf 17047715966))) (node (node (lf 4764803079) (lf 3959840795) (lf 121510330736797) (lf 3293509)) (node (lf 1286173) (lf 869299194305052832) (lf 4353900032388126785574) (lf 11274616867)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 16040960209) (lf 1925315)) (node (lf 3154436111) (lf 15101206673) (lf 139104127525053) (lf 3154436111))) (node (node (lf 95118293082253) (lf 11658630518499585654812) (lf 69825364451415) (lf 3293533)) (node (lf 423372451980984334) (lf 55530505183301) (lf 7047028777) (lf 13087604776)) (node (lf 97318121824421) (lf 1053962173398220994) (lf 1007735) (lf 125358553464916)) (node (lf 35737416572945) (lf 121510330785941) (lf 9445881521099734106302) (lf 35737416572945))) (node (node (lf 1220629) (lf 139100905971869) (lf 53332488618016) (lf 3219847)) (node (lf 123705863938193) (lf 117111747289221) (lf 1007723) (lf 12080300084)) (node (lf 876603) (lf 1695823) (lf 2056371) (lf 15772418144)) (node (lf 11879653521) (lf 6376104027) (lf 3162371) (lf 11879653521))))) (node (node (node (node (lf 286725) (lf 3557187603) (lf 14967087323) (lf 3293443)) (node (lf 46731190509573) (lf 9298010295745849426076) (lf 9445746397716005126304) (lf 98965710602256)) (node (lf 1008911880453062800) (lf 1630279) (lf 1941613) (lf 15772057652)) (node (lf 1532079) (lf 7449731143) (lf 958565) (lf 15772450916))) (node (node (lf 10000343173) (lf 103366241173668) (lf 139103322218715) (lf 3326251)) (node (lf 1319049) (lf 1581121) (lf 1062977070778040516) (lf 13087506460)) (node (lf 99517145063557) (lf 44535120453641) (lf 13503584176538449985582) (lf 13423370312)) (node (lf 11611185293) (lf 12396576851988690042896) (lf 8523833435) (lf 11611185293))) (node (node (lf 40134926016521) (lf 12819325083) (lf 9298154428528259072156) (lf 3293511)) (node (lf 51131384602653) (lf 1153027620096835744) (lf 9076870068535266164902) (lf 14227767331)) (node (lf 127005338443943) (lf 876623) (lf 17248886961) (lf 116561655005256)) (node (lf 16040468655) (lf 5704933395) (lf 1153060608667254972) (lf 16040468655))) (node (node (lf 3154239495) (lf 103916399665309) (lf 140202833862875) (lf 3195245)) (node (lf 4362346513) (lf 55531042021381) (lf 15638257833) (lf 125355600674856)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 1007667) (lf 139652204838996)) (node (lf 106114751783057) (lf 990910679573102740) (lf 17249067261) (lf 106114751783057)))) (node (node (node (lf 9518817198302440767492) (lf 1532083) (lf 9224371956933029675162) (lf 3211529)) (node (lf 10537312389) (lf 4362592303) (lf 6913040483) (lf 116557896908816)) (node (lf 811043) (lf 47833655336967) (lf 15906676941) (lf 13087801408)) (node (lf 1417261) (lf 16040730831) (lf 7852564533) (lf 15772467302))) (node (node (lf 11074117765) (lf 103366241058964) (lf 123709890928845) (lf 3178813)) (node (lf 118757994430600) (lf 35738289143856) (lf 1062977070777794724) (lf 123155772080156)) (node (lf 125906229502117) (lf 468418346611146760) (lf 17114718415) (lf 1597526)) (node (lf 15906218125) (lf 14027448465) (lf 16980599003) (lf 15906218125))) (node (node (lf 11342520453) (lf 35738222026781) (lf 6510338139) (lf 3260747)) (node (lf 121508719763613) (lf 811075) (lf 57731273498697) (lf 15435874339)) (node (lf 1384489) (lf 1794253) (lf 1071986469257216176) (lf 126457259802696)) (node (lf 16040583343) (lf 1744981) (lf 572024230805094462) (lf 16040583343))) (node (node (lf 7674566190327676371080) (lf 106115557138589) (lf 139653010940110) (lf 3162479)) (node (lf 53328528777233) (lf 117111747322053) (lf 128108474212521) (lf 16912810024)) (node (lf 385069) (lf 14832771277) (lf 4501537042519412064306) (lf 876630)) (node (lf 97318390276241) (lf 64877025181766) (lf 17249067201) (lf 97318390276241)))) (node (node (node (lf 1409359877) (lf 29140480991253) (lf 51133398294557) (lf 3260709)) (node (lf 14295408773) (lf 8523341871) (lf 1876069) (lf 126453501706256)) (node (lf 29139809902597) (lf 98531217785703672605851654) (lf 15906480301) (lf 123158187999296)) (node (lf 4094009381) (lf 13893165199) (lf 974935) (lf 2064619))) (node (node (lf 13221798021) (lf 4228358203) (lf 123709890863261) (lf 3178821)) (node (lf 12483526811) (lf 106115691421873) (lf 61029808136231) (lf 15771861020)) (node (lf 1026919682362613892) (lf 8560262142083443769540) (lf 140203773452463) (lf 15302418532)) (node (lf 4228259887) (lf 15101206733) (lf 141304224768189) (lf 4228259887))) (node (node (lf 13490266249) (lf 35738221912093) (lf 69825498701903) (lf 3293521)) (node (lf 8117414157133615890572) (lf 1859779) (lf 7047258185) (lf 98967321215016)) (node (lf 468396903785332744) (lf 1925327) (lf 958563) (lf 139651399532616)) (node (lf 35737416605737) (lf 522468140014780436) (lf 4686022498755334094910) (lf 35737416605737))) (node (node (lf 7674638256168252833928) (lf 139101174472861) (lf 436900847076114464) (lf 3342703)) (node (lf 12953329821) (lf 117111478853765) (lf 893035) (lf 13087703092)) (node (lf 385059) (lf 13758931085) (lf 2023603) (lf 125359358771296)) (node (lf 11879686289) (lf 14564368585) (lf 141304224555201) (lf 11879686289)))) (node (node (node (lf 2483200005) (lf 522450545680990228) (lf 51132995575837) (lf 3309863)) (node (lf 117110136348821) (lf 17114341567) (lf 4280113054993776934948) (lf 10469269532)) (node (lf 88253503491431971867082756) (lf 1646665) (lf 1957999) (lf 15772155968)) (node (lf 11879686309) (lf 53331750412361) (lf 17114783975) (lf 11879686309))) (node (node (lf 4764852231) (lf 12819341499) (lf 139103053717661) (lf 3342661)) (node (lf 33537051025429) (lf 1153027620231151792) (lf 9076870068535266394310) (lf 12080021539)) (node (lf 56627600613383) (lf 8560262142083443769480) (lf 16040960177) (lf 2064451)) (node (lf 7449468967) (lf 8265082710607389065360) (lf 1153060609606910172) (lf 7449468967))) (node (node (lf 112710479093893) (lf 11658617006051033448476) (lf 6376087639) (lf 3342685)) (node (lf 1318945) (lf 55531042054213) (lf 15638257893) (lf 109962437656616)) (node (lf 97318121824393) (lf 1679437) (lf 974931) (lf 126458065109076)) (node (lf 11215841098488869093392) (lf 990910679573217476) (lf 9445881521099733975230) (lf 11215841098488869093392))) (node (node (lf 29139004465171) (lf 139100905906333) (lf 141302345474209) (lf 3309947)) (node (lf 123708011454621) (lf 125908377182341) (lf 1941739) (lf 123157382692916)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 1859795) (lf 16913268832)) (node (lf 12953460881) (lf 6241869907) (lf 3187075) (lf 12953460881))))) (node (node (node (node (lf 155655) (lf 11289668610479358230546) (lf 14832853203) (lf 3326211)) (node (lf 46732801187861) (lf 1564735) (lf 9445746397715736690848) (lf 105562780467216)) (node (lf 303139) (lf 47834058006599) (lf 1639370194860933196) (lf 16912908340)) (node (lf 1925295) (lf 7449862223) (lf 958549) (lf 16913301604))) (node (node (lf 11074084997) (lf 103366241173652) (lf 139103053766869) (lf 3326257)) (node (lf 1777825) (lf 35738356260913) (lf 1062977070778040484) (lf 109961632350236)) (node (lf 125906229469349) (lf 468418346611163204) (lf 17114718439) (lf 14227767363)) (node (lf 15906218149) (lf 14027448521) (lf 8523833403) (lf 15906218149))) (node (node (lf 9740061023700435124228) (lf 9224227824150620029082) (lf 1826911) (lf 3162443)) (node (lf 51131384569877) (lf 565315) (lf 9076870067985174806694) (lf 704547)) (node (lf 15503532199) (lf 12175328519692063703106) (lf 17248690353) (lf 13422477384)) (node (lf 12819226791) (lf 6107619411) (lf 2089087) (lf 12819226791))) (node (node (lf 13825605775) (lf 139100906021045) (lf 140202833862863) (lf 3244397)) (node (lf 6509830161) (lf 97926090784102505085681668) (lf 128108608430249) (lf 126455112319016)) (node (lf 1044928033423917192) (lf 7315497029) (lf 811091) (lf 15033172054)) (node (lf 12953460911) (lf 531476438915366982) (lf 141304359002337) (lf 12953460911)))) (node (node (node (lf 1597573) (lf 1482805) (lf 1810525) (lf 3178773)) (node (lf 12147990677) (lf 69823350956079) (lf 106993846205060452603936802) (lf 9664380944)) (node (lf 1351717) (lf 56629748359175) (lf 15906676909) (lf 109964048269376)) (node (lf 3288703013) (lf 14027448463) (lf 7852433461) (lf 16913317990))) (node (node (lf 13221601413) (lf 1564839) (lf 139103322218709) (lf 3244349)) (node (lf 1946378259) (lf 35738289143840) (lf 1892455) (lf 125354795368476)) (node (lf 125906229436549) (lf 114912455614661) (lf 17114718383) (lf 15033172035)) (node (lf 8707709976289488437388) (lf 123709085556937) (lf 16980598971) (lf 8707709976289488437388))) (node (node (lf 13490004101) (lf 33539064504349) (lf 53332690001999) (lf 3293515)) (node (lf 6936696433977169445004) (lf 1614019) (lf 57731273498665) (lf 1925155)) (node (lf 26940786663461) (lf 1925325) (lf 1153052362329948336) (lf 13422649416)) (node (lf 8781505959783715618958) (lf 51132995624981) (lf 572024230804963390) (lf 8781505959783715618958))) (node (node (lf 7674638247921714299016) (lf 139101174472885) (lf 139652943790286) (lf 3244399)) (node (lf 53330676293661) (lf 125907840344261) (lf 15638012073) (lf 139649252048936)) (node (lf 368675) (lf 15906513101) (lf 2056439) (lf 1925206)) (node (lf 11879686313) (lf 64877494984774) (lf 141304358772929) (lf 11879686313)))) (node (node (node (lf 2483101701) (lf 33538661720085) (lf 53332555767885) (lf 3309861)) (node (lf 14295670933) (lf 12953575611) (lf 57731139018789) (lf 15771762704)) (node (lf 55528894308389) (lf 127007486189767) (lf 139104127590605) (lf 125357211287616)) (node (lf 7315234853) (lf 16040845519) (lf 8523800679) (lf 17046683755))) (node (node (lf 7231862348606289805445) (lf 4094124083) (lf 139103322218653) (lf 3227973)) (node (lf 14631010459) (lf 141300197744817) (lf 4353927054535982596166) (lf 16912711708)) (node (lf 1026919682631049348) (lf 7969930299079227113608) (lf 9372022478413690945710) (lf 15436636262)) (node (lf 7449485359) (lf 15101206729) (lf 139105067180221) (lf 7449485359))) (node (node (lf 24740957921293) (lf 33538661785629) (lf 6510338127) (lf 3178845)) (node (lf 34087008157710) (lf 1613893) (lf 7047258153) (lf 105564391079976)) (node (lf 468400752277372936) (lf 1794243) (lf 958547) (lf 14227783764)) (node (lf 26941055115281) (lf 522464291522641940) (lf 140203773386943) (lf 26941055115281))) (node (node (lf 3422724115) (lf 103915996946589) (lf 53332622934048) (lf 3252619)) (node (lf 15100813469) (lf 125907571875973) (lf 909419) (lf 109963242962996)) (node (lf 876591) (lf 15906611405) (lf 2056419) (lf 126458870415456)) (node (lf 106114751733905) (lf 15101272265) (lf 17248821441) (lf 106114751733905)))) (node (node (node (lf 4630683653) (lf 522446697188851732) (lf 12839366271999406604316) (lf 3162411)) (node (lf 117110136283269) (lf 140200686117039) (lf 4280131069392286416932) (lf 92369446043676)) (node (lf 88255274414894044026257412) (lf 44535120453701) (lf 69826438291535) (lf 16913006656)) (node (lf 12685025453) (lf 53331750412305) (lf 2089207) (lf 12685025453))) (node (node (lf 4765048839) (lf 12685107379) (lf 139103053652125) (lf 3211591)) (node (lf 51129237069845) (lf 1153027620231151776) (lf 9076870068535266394278) (lf 12885426211)) (node (lf 10846892702916925472774) (lf 8560262142083443753096) (lf 17248936145) (lf 2064579)) (node (lf 7449600047) (lf 1728595) (lf 1153060609606910140) (lf 7449600047))) (node (node (lf 918820095555379332) (lf 106115557187765) (lf 69825364418639) (lf 3318163)) (node (lf 2214830097) (lf 46734143692805) (lf 128108608659657) (lf 116559507521576)) (node (lf 128104984289447) (lf 5436448837) (lf 974899) (lf 14227955796)) (node (lf 106114751783081) (lf 990910679573217428) (lf 9445881521099197104318) (lf 106114751783081))) (node (node (lf 46731190509587) (lf 7084401006900703232156) (lf 9445746397716005191888) (lf 85771570872336)) (node (lf 12953329809) (lf 7822338331541218279556) (lf 1958123) (lf 125356405981236)) (node (lf 1433773) (lf 6376005711) (lf 1859763) (lf 139653010145376)) (node (lf 7084346957107568115856) (lf 8255152219) (lf 3195139) (lf 7084346957107568115856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9a2d4c4fb0b51 0x9dc116479d8616 0xfaa04cc0990256 0xa7c0c5412b8782) (w 0x158c2e742998532 0x15741f4429f8aba 0xdd403043e987de 0xdd6136822680c3)) (q (w 0x12fa1f7c30b07d1 0x17622aec5750afe 0xcc180479f8b3e 0x16f41ee83df0a16) (w 0x2e23d0c3cb0b5a 0x1e8e06880d50482 0x157e2af856b07d5 0x1e962de857907bd))) (q (q (w 0xf523d3c5ab0b79 0xbd41f047a98782 0x19c430d47ab813e 0x1c1c28586fe8c37) (w 0x1ebe2b785bc8f5b 0x17023d8c48d096d 0xf7a3d9c5ab0bd2 0x142c3d347b5812e)) (q (w 0x1c843dcc7170f6f 0xedc23f47bb8e3e 0x1efe2d585c08f7b 0x17023e0c26f0f65) (w 0x1f0e2f385ab04f2 0x1f163a483f50eb1 0x1f141fb83f30e89 0x1f1e2b3849c8f8b)))) (q (q (q (w 0xbcc3e4c50b0949 0x1c3c1fa87108f97 0x1f3e27684a48f9b 0xf9c3e8c5630b95) (w 0xf662c383d88fa7 0x1f563aa83f70efd 0x62a3ebc5ab0b7d 0x1f6609081270f0a)) (q (w 0x1dd23edc5e70f7d 0x25c35447dd8996 0x7ac0c547df8d42 0x1f8e0fc82c48fc3) (w 0x1ab23f2c3b70911 0x8623f3c6a707ee 0x1b5210cc2210ab2 0x1bda110c6df012e))) (q (q (w 0x17122acc745012e 0x16442e747e98a16 0x188c32f864e8fd7 0x62a3f6c17d068e) (w 0x7e415e47ef8a5e 0x1fce297854a8fe3 0x17023fac26f0b81 0x182431247f78492)) (q (w 0xf041eb462582fa 0x1fee2b4849c8ff3 0x62a3fec27b0b81 0x24437c47ff8b5e) (w 0x89a3efc7df011e 0x6740c548018412 0x10fc28885c49007 0x201e13d8226900b))))) (q (q (q (q (w 0xa840c54809813a 0x1bf408186f09017 0x1d640818710901b 0x2046246849c901f) (w 0x1fe2409c5050b89 0x16942e747f98b0e 0x205e285854a902b 0x5f240cc56b07ad)) (q (w 0x10dc3fe46238c46 0x10141b8835a9037 0x207624384890722 0x154a40fc1ef02d5) (w 0xfaa410c51303de 0x23c0564823853e 0x824403482581ea 0x13bc0fc8168900f))) (q (q (w 0x1d0e3a18010904f 0x20a607a82750589 0x54a046c08d0159 0xa44158482b821e) (w 0x1762417c0e9105b 0x19dc30048318b56 0x99c13c818a9067 0x34419864a906b)) (q (w 0x19dc3254833868e 0x166422883e6906f 0x20ee078847a9073 0x62a28bc5170949) (w 0x181a41ec26904fa 0x159c24c46078c12 0xb5c252460987a6 0x45c0a9483f87a6)))) (q (q (q (w 0x210e04383d49083 0x1272422c58f0832 0xafa423c11709b2 0x14541ad4849852e) (w 0xb442a8854b0712 0x15440d085489097 0x213e2a4851b109b 0xaca428c5b30315)) (q (w 0xb741e9485383a2 0x215e1cd847a90ab 0x180630186010019 0x71e0e381c10579) (w 0x180e37b82dd0dfd 0x89242cc6250ce9 0x5140c5485b8412 0x1886310817c90bb))) (q (q (w 0x62a325c64b068d 0x9940c5485f84be 0x68c113426584ee 0x218e28c84a690c3) (w 0x17ee2fe85fb0019 0x21422fec41908ed 0x83412348518a06 0x21962d585da848f)) (q (w 0x6fc291828b10b1 0x12a242cc5cb0b9e 0x13640aa486785fa 0x11443774869822e) (w 0x51c36b486b8dc2 0x163c20c87a890db 0x1b6025806c90df 0x11da437c08710dd)))))) (q (q (q (q (q (w 0x724035487181c6 0x1b602c806c90e7 0x2b2140c2410501 0x76c159487580aa) (w 0x217e135885e90ef 0xf9243cc1a30505 0xa442e7487b85ae 0x126a43fc46310fb)) (q (w 0x220e10f88818ad2 0x12da0e4c1c900d1 0x892442c3ed0ace 0x6842df857b033a) (w 0x2c405987ec910f 0x2ce1db83368163 0x2226162819d0459 0x222e137879510bd))) (q (q (w 0x98613082710315 0x12e2446c58b07ad 0x4cc112488f891a 0x1fb2448c1810416) (w 0x12ea449c51f0a42 0xd409948958ace 0x2b40138228912f 0x79c16148998126)) (q (w 0xb1414d82609137 0x984424489d8586 0x22740f981e70316 0xf0430183d69093) (w 0xeac243489f863a 0x8c40e0814a9143 0x2296027808c9147 0x8a4113823d10f1)))) (q (q (q (w 0x229e0e082c290f3 0x1704454c57b044d 0xf4c1eb840f00f6 0xa6c0f9818a9157) (w 0x22b615f82c5052e 0x12ea457c1490461 0x22ce24688b18616 0x62a45ac51d0b95)) (q (w 0xa7411848b7852e 0xb5c24e48b98b3e 0xc2c44a83e69177 0x136c269874c912b) (w 0x22fe28585be917b 0x200a460c30b07d9 0x8b410588038386 0x4aa461c2c5044e))) (q (q (w 0x25c1f048c58b2a 0x232623188c4918f 0x176a465c57f0449 0x233614c82c3038a) (w 0x153a303c6070019 0x233e0f382c3039a 0x8c2468c0450659 0x1dba453c29b114e)) (q (w 0x166443f48d39192 0x14bc293814a90ff 0x23562cf85db0462 0xa0a405c2a31015) (w 0x4bc11448d7830a 0x236e0e5823091b3 0x167c2d582a30bb6 0x22be2d088ae91bb))))) (q (q (q (q (w 0x8a246fc30507cd 0x11f4056486190c2 0x238624684ba88fb 0x20d2459c59b1165) (w 0x176a471c20911ba 0xbcc09948e590a2 0xedc271833c91cf 0x23ae21783de91d3)) (q (w 0x23b613982630315 0xa160bf81850509 0xf82477c57b0bb5 0x14bc42848f18052) (w 0x18da479c5e10bba 0x20de1748347106e 0x144c28588970451 0x1ed41f287a50b02))) (q (q (w 0x225e04b83f3085e 0x23d613581f30589 0x23de2de85770955 0x230c2bd84fd0b7d) (w 0x230e13782bf044e 0x177e2ef856f0bc1 0x17863a982dd0f0d 0x23e601681a50265)) (q (w 0x14da017c02f00c1 0xb4418d406189fe 0x124e16a84928637 0xc0a18cc2d10631) (w 0xb3c17f4303859e 0xc06167830085ff 0xdd228dc4fd0a35 0x13d42834375811e)))) (q (q (q (w 0x142627a85088a0f 0x50209fc109027d 0x42c10341418212 0xbae16382ea840f) (w 0xc4a174c2c705d1 0xb2418a43138592 0x476083811c862b 0xb9a292c4f70a49)) (q (w 0x13dc29142e7858e 0x123e27c848e8a47 0x1b208fc107023d 0x1334459406d81e6) (w 0x1e762cd879c8a6f 0x221a423c58d108d 0xb3c40e488784f2 0x212e0c1884a903b))) (q (q (w 0x224a3d0c3570f41 0x166c460489389ee 0x1816302800c9167 0x5f2006c5ff0019) (w 0x18a4103417d8c3e 0x81e31582068bff 0xd1a30fc647068d 0x19341a346298c92)) (q (w 0x191e32783468c57 0x123a1a3c651068d 0x19f42d4448f8cc2 0x192633c866c8b53) (w 0x187a0bec67902f9 0x19ec332461f8cf2 0x3633d800c8c9b 0x1842314c67b0c51))))))) (q (q (q (q (q (q (w 0x19dc30c46118cee 0x18de33b86368c33 0x1852320c6770c81 0x19c431c46158ce2) (w 0x190e33886428c73 0x18ea315c6710c55 0x197c322463b8cbe 0x193e32f86548c8b)) (q (w 0x1812328c65f0cb5 0x197c32346058cbe 0x184e31986128c8f 0x42313c6330c4d) (w 0xd4400846338e76 0xb4e169801086a3 0x42167c2cf0021 0xb4400846558d82))) (q (q (w 0xb5616a801085a3 0x421a5c34b0021 0x1b6c008435786ae 0x197e39a80108cb7) (w 0x42330c7250021 0x1c3400846658e52 0x19c639f80108cdb 0x4233bc72d0021)) (q (w 0x1cc400846798e6e 0x19f637a80108cf7 0x42344c6890021 0x3c1ad40118d4a) (w 0xd6e086848e801f 0x87a247c34d0f41 0x45c44146a58ad2 0x1b6e08b84a08d83)))) (q (q (q (w 0x45c37ac7fb0435 0xf9417a82d28e1b 0x1d2a392c42f07be 0xcfa394c4db09ae) (w 0x4ca396c4e905e6 0x1cc61148861004e 0xcfa386c58d0e19 0x1cd627483b705ee)) (q (w 0x130a39bc2530565 0x9fa261c1470b42 0x16f42a985af03de 0x1cee275850b0b8a) (w 0x1cfe28683b50a91 0x16cc4308283044d 0xa4415747a18af6 0xedc277833c9107))) (q (q (w 0x23ee12988829183 0x23f62c385850eb5 0x13d40c983670fd9 0x1c0247fc49b093a) (w 0x152a480c6f70616 0xc3430049038a4e 0x24161f583e90792 0x241e230845d0c8d)) (q (w 0x24263c482dd0ea9 0x242e16782d10675 0x824486c1250451 0x1d5426a8788921f) (w 0x1d6c26a87449223 0x119c1d5847e9227 0x245e16783e4922b 0x24662c285890dfd))))) (q (q (q (q (w 0x246e3c384d50ea5 0x59c11882a11005 0x149c272855d02d2 0x12fa401c1470b3e) (w 0x163410d491d828e 0x7c445b491f822e 0x22de16282bf03ca 0xf8a490c29b0585)) (q (w 0x159448f492385ae 0x249e0188224924b 0x62c448c8910416 0xb1415f88870386) (w 0x23e406a49299186 0xf0c419492b845a 0x43c24e4833878a 0xf4c03d8567045a))) (q (q (w 0x1ffa496c58b07b2 0x6862e285c10342 0x24a23ffc5ab0bb9 0x69c099492984de) (w 0x15ec11282270062 0x89a497c5c50b82 0x62a448c20b1122 0x20520f8c1f103ca)) (q (w 0x113423b48158896 0x147422385d8889b 0x42408381529263 0x1136208844c9267) (w 0x204a225c44b08ed 0x16bc2e04935881e 0x112e209844a926f 0xc0249cc2550565)))) (q (q (q (w 0x3c336493b806a 0x1e640078742927b 0x25062f487fe927f 0x1b2a149c2930b9d) (w 0x250e083810d0936 0xf7a22bc45708f1 0x6dc2e9494580f6 0x17a43eb4947836a)) (q (w 0x173428e854e9293 0x187c33185089297 0x13d40c98363129b 0x253627a894c929f) (w 0x148c2e549518326 0xe9430f865292a7 0x25560c985088ca7 0x7c17386070c79))) (q (q (w 0x13e424d463d858e 0x13fc0e5883492af 0x256e32783a492b3 0x25760db81b3111d) (w 0x16144afc48d0935 0xe1e1c384b692c3 0x9bc40049638706 0x259e1af82e692cb)) (q (w 0x12624b4c5270aa1 0xe74325496b891a 0x25be137885a92db 0x25c61b283690941) (w 0x25ce39e85f30e15 0x8ae115857b0b81 0x19aa4a8c36912a1 0x255627a89550c4a)))))) (q (q (q (q (q (w 0x25d627d84f70b95 0x1fae14585a70fd5 0x25de2f285f30e41 0x25dc38f85ed0f35) (w 0x25e61b4849892ef 0x15324bdc5270bbd 0x934064497d8772 0x23862c988e092ff)) (q (w 0x17041438249055d 0x11e41c085ca9303 0x13d44ab445588aa 0x260e1ce832a92af) (w 0x197a4c2c035059d 0x164c4474987801e 0x24f638e893c9313 0x18224c5c10f0941))) (q (q (w 0x148a1afc35f06c6 0x13e424c498d8cde 0x122c24e498f89ea 0x264e29688309323) (w 0x9e44cac5130fad 0x2666448818a932f 0x148a4cdc5e50f7d 0x144c0d7499d8cea)) (q (w 0x1904325499f80b6 0x74c0ea86229343 0x14ac0a484be9347 0x269e2f28996934b) (w 0x26a63b7800f0ced 0x17724d5c29b0579 0x16ac2f289971016 0x266641a8998935b)))) (q (q (q (w 0x156e2e9855b0ba1 0x23922e8c5af0b85 0x17b40f981e70532 0x239628e85d48ba7) (w 0xc024d7c5af0b7d 0x103c23b49b1801e 0x7cc0f3818a9367 0x26de1d18478936b)) (q (w 0x13fc28185d90f31 0x26ee4cb82989373 0xcd2249c5010925 0xcd24dec33d0052) (w 0x249c11349bf8606 0x270628e888e924f 0x270e28884390f4d 0x271604e8265044d))) (q (q (w 0xe1a4aec95d0561 0xe7422b43098612 0x115e4b18478870f 0x772189c03f0625) (w 0xdf425b41dd831e 0x115e22b89638702 0x25724e3c10f0451 0x147425c495d851a)) (q (w 0x272e22984769393 0x1c4039802300c5 0x18e07785fc8047 0xc6a038c5630f39) (w 0x24c05649cd8722 0x9ac44449cf809e 0x2192444c5ef0532 0x17c42de49d18b3e))))) (q (q (q (q (w 0xf924eac50b13a7 0x142c2de49d7885e 0x23b44da892093b3 0x174a4edc8ad04c6) (w 0x11d22e9c59d0a4e 0x158c1f549dd881e 0x278622983ea93bf 0x23b415e853d1291)) (q (w 0x219229ec8650a5e 0x17cc4ed49e38bd2 0x279602580ac93b7 0x233613888cd04c1) (w 0x279e47a8299057d 0x1b9a4f4c4531189 0x239a4f5c6dd09a2 0x16541f548e785ea))) (q (q (w 0x27be430813293db 0x1ec3d449f18452 0x37423b49f38b0e 0x27de071847893eb) (w 0x27e6074845308f1 0x129a42ac58b10a9 0x73446d49fb8922 0x4ae2cd812a91b7)) (q (w 0x27f611881390a6d 0x153a4ffc8e707c9 0x23bc45c4a018736 0x2532477c1490a6a) (w 0xc2c1954a03832e 0x177446d8850940b 0x1272503c80b0bbe 0xfc44ff4a0985ba)))) (q (q (q (w 0x10bc2e249ff8452 0x28361db85529417 0xf62507c07b10c1 0xedc2434a1185ba) (w 0xfec20183d49427 0xf7401983de8807 0x285e026808c942b 0x28661f189850459)) (q (w 0x1ed250dc45310e1 0xbd41f24a1d87e6 0xeec2424a1f8136 0x288e18b84bc9443) (w 0x1762512c4d70939 0x20e2513c59d0a4e 0x1e8a514c2cb0592 0x394416405d80ba))) (q (q (w 0x872515c1db0f47 0x2da516c08704a6 0x45c5124a2f81ea 0xb1e2c482cd058e) (w 0x1712512c1a70261 0x7e44144a3184ea 0x28d617983e09467 0x26fa51bc43d0b85)) (q (w 0x9cc2df49bd937a 0xf824dfc5190b56 0x11da51cc3df06e2 0x76c1584a3b81d2) (w 0x28fe21683e4947b 0x1292520c0e90561 0x16e41134a4385e6 0x25c46383e50b02)))))))) (q (q (q (q (q (q (q (w 0x103c4fa45b987ea 0x291e2bc85c0948b 0x29262fa81030905 0x1522525c1f90aa5) (w 0xbcc1f24a4d838a 0x15419f4a4f812e 0x26ba529c4ef14a3 0x70c2a749af8a16)) (q (w 0x1cd6027873494ab 0x10320fbc1f70589 0x177a52bc4650b62 0xcda52cc38b071a) (w 0x40c2434a5b809e 0x297e13d87e894bb 0x29862d5827b117d 0x18ba531c3a70aa1))) (q (q (w 0x124425246118c22 0x14c42a54a6585e6 0x29a607782ae94cf 0xaba527c3f5149d) (w 0xec419f4a6b81d2 0x29be2be84a494db 0x15f42548a250949 0x29c61db833e944b)) (q (w 0x59a539c45307cd 0x16541f64a75828e 0x29de16582c90e56 0x16f253cc5f10fd1) (w 0x29ee2d5850b0bca 0x15b253ec1390975 0x10bc1ee4a7f842a 0x2a0e2f387a69503)))) (q (q (q (w 0x25c1144a85885e 0x2a260ed8736950f 0x2a2e14381d10559 0xf9a546c0e111f5) (w 0x25c4b24a8f8b2a 0x2a4e20785c29523 0x264a54ac2090451 0x18640a0499388ce)) (q (w 0x2a6607482b2952f 0x2a520d2c1a50261 0x3c3324a9b824e 0x24c3324a9d8ec2) (w 0x49c1058224953f 0x1f860ef87e09543 0x20f429581e30a95 0x78c0b44aa38b8a))) (q (q (w 0x16841184145828a 0x2a9e1e083ec954b 0x2aa619a83930635 0x1312555c59d0979) (w 0x4c2556c5270b3a 0x12442614aaf806a 0x62c41e85d09563 0x20404486068ba3)) (q (w 0x274640589d09567 0x16f40d5823d0315 0xfd40564ab58b82 0x39c23c4ab780aa) (w 0x13845584ab98746 0x23342bd88a69563 0xa742f782bf04c2 0xa4441148a78b3e))))) (q (q (q (q (w 0x2362466c4630b22 0x82432a8abb8126 0x2afe0cf8160957b 0x22c2507ca0f07a9) (w 0x22c608681090b36 0xaba560c09f1219 0x19243054ac381c2 0x76c1c280490a4a)) (q (w 0x2822324c4b90976 0x1b1a504c10d020e 0x139436186cd1162 0x1832562c4c909de) (w 0xd9c02485090c9a 0x1b2c4a1849d1412 0x5540ed8abd0093 0x2400281091266))) (q (q (w 0x1aec0b7810d020e 0x19362648587158a 0x25944a1c0930ca9 0x1936368864d0d7e) (w 0x3bc563c2491105 0x25c34e86bf044e 0x193436288091522 0x2662326c6d10412)) (q (w 0x238c46e8997117e 0x16ac10486cf0bca 0x1b4432686d31013 0x40c4ed464d958a) (w 0x193436486d10d9e 0x1b344e4854e932f 0x2400280489333 0x1260b7810d020e)))) (q (q (q (w 0x12428584dd1331 0xeec44b86c50b0e 0x5540e881db0d02 0x202436985911266) (w 0x43408381090be2 0x193436486d10992 0x1260a689970d7e 0x1aea326c093121d)) (q (w 0x220a024c049158a 0x2432404c24901c2 0x225e10486550126 0x2262486c9650da1) (w 0x231406e80e90f8a 0x1954231888307de 0x1b4c48686bf0412 0x89c12486c70b3e))) (q (q (w 0x24362d086cd0412 0xa8c36984631045 0x1eaa4cbc595050e 0x2324362899987ea) (w 0x272608485370d86 0x1b0c4cc88c50d89 0x1b3432a81090a6e 0x1b2c4cb82310292)) (q (w 0x266610486c7157a 0x114c2ef85ef0d91 0x1b4c46d8999088e 0x8c40a486cd1392) (w 0x1b2c3638209132e 0x26664868655157a 0x24cc0aa88b10c91 0x4244e489990d7e)))))) (q (q (q (q (q (w 0x4340838009000a 0x1b342ca865502ea 0x135c4cb82310292 0x1aec3638abd0d96) (w 0x264868209112e 0x178c0bac44707d5 0x118c1f546498b2a 0x15e41df86490da6)) (q (w 0x82446d89970012 0x2648686c70b2a 0x22486c3b70a99 0x25f436140099286) (w 0x1b443e586c492fb 0x2a4c1e947cb8b0e 0x1b142d783c1132f 0x4b416b82f30316))) (q (q (w 0x20d428584a7094a 0x2436786c70da2 0x1b2c24880490f96 0x1b0c26986cd09ae) (w 0x1f2e44b86bb09b6 0x21c23d4c5870f51 0x116443849998832 0x40403949c98832)) (q (w 0x14744be40738776 0x43408484b91162 0xe6c4fc86c88213 0x149c2a5854d0bd6) (w 0x1a0436981090d9a 0x16540e881db119a 0x1afc42f88008213 0x161424d85050212)))) (q (q (q (w 0x2af436589430d8e 0x12408681070d9e 0x1aec3e589330012 0x1f441f54009912e) (w 0x42628887d68093 0x2192340c12d10c5 0x177a35dc5270b3a 0xbfa366c51d088e)) (q (w 0x26cc3da47cb86e6 0x217c14c889a8fa3 0x272a42fc9e711ea 0x14b45314897881e) (w 0x1f961fb87e49137 0x1af42c784d51411 0x94c10d48b18012 0x40c07b86bf0d3a))) (q (q (w 0x2435e81070216 0x1b2c45886c291eb 0x163c47a89d90fca 0x1b0e2f880090d7a) (w 0x10dc1ea80870d39 0x2435e858f081e 0x23d612488129163 0x1b0a43ac3f710e9)) (q (w 0x15b42d186d11162 0x1af42c7810d0216 0x1b22361c3c10012 0x87a361c6c313d2) (w 0x2435e81070216 0x170421e869c9163 0x21ea499c24904a6 0x24cc35e487b80f6))))) (q (q (q (q (w 0x14bc47649338012 0x10bc52388ea9287 0xa6429e497d87e6 0x1f5c49985130d7e) (w 0x92436785ab0b3e 0x11dc063869c9397 0x1b3c45680dd01ea 0x127c36546cf8492)) (q (w 0x17143f482d70a0a 0x1a742bc843d07c6 0x1b3c35f82531266 0x41c4e586d308a2) (w 0x2435e8589021a 0x1b4436186c50492 0x1844045449f80f6 0x5bc005800504b6))) (q (q (w 0x127c10f416f82f2 0x1624083810b0436 0x12220bcc0090d7a 0x25432a449f8716) (w 0x1b2410d824912fa 0x1b44083810b02f2 0x1af42c486c30d8a 0x17c436841798012)) (q (w 0x114423b461182f2 0x31c06086d30cab 0x1b4435f816f0bd2 0x16942b6416f8d86) (w 0x1624086810b078e 0x1082086c0090d7a 0x27e451d869d86c2 0x17943698451021a)))) (q (q (q (w 0x94c04586130cba 0x1b24458821b02de 0x1408581790c22 0x1b0c36881070016) (w 0x1600486bd0b12 0x261db83f10911 0x11541be85631071 0x41e1cd84788017)) (q (w 0x2382002c5950009 0x92449a410b8996 0x1600286c6821b 0xd6a0b7c03505fd) (w 0x17a44df4179859a 0xd6e2f286ba859b 0x245222ac097153d 0x132c4c446118bd6))) (q (q (w 0x19761fb87348c27 0x51235dc5e514c1 0x109c247414589ca 0x1af61f88724891f) (w 0x1e8235fc58d0db5 0x132c4b046c38b56 0x1b1e4bb87ba8d8b 0x26b2364c097122d)) (q (w 0x162c30446cb8b3e 0xd7e2c5835e8c13 0x26ea367c5ed10bd 0x168447746d18bda) (w 0x1b6e2cd88848da7 0x2a9a392c0f5114d 0x163436047358b2a 0x1e862cf8a068d83))))))) (q (q (q (q (q (q (w 0x14f2024c5990091 0x21844ff453d8bd2 0x217e2728aa28f77 0x11ae235835308d9) (w 0x11b626085710989 0x1b4a1afc36106bd 0x135c3c044c18546 0x4844b744c589a6)) (q (w 0x104420b83468da7 0x45c2c6849c8823 0x10dc52f4885891a 0x9ec45487fc914f) (w 0x27aa3fec43d013a 0x132c44248a9917a 0x169453f83d6915b 0x5c01c894d1066))) (q (q (w 0xc9c1948363032e 0x123424c849d0216 0x5e00285930996 0x1c3442a810d0d7d) (w 0x19bc292436389aa 0x22c608d821e8cdf 0x2882470c5e71061 0x7d42a948ef8bd6)) (q (w 0x10dc35149158a26 0x24d61b985c49267 0x21541eb8ab30821 0x12da4b0c0050b1e) (w 0x26b624689898616 0xf9c19383bf1245 0x261e3c289869377 0x26fe2d5859f0b05)))) (q (q (q (w 0x272e28982790b89 0x279e2128433130d 0x14bc0d58ab511e5 0x14444c384651062) (w 0x264c4f387db0b7a 0x11fa4f3c5ab0f0a 0x1a924f5c3b707e2 0x135c37745558aaa)) (q (w 0x27fe0c7811e8d4b 0x2a1a4f2c09313c9 0x2b24f7c09713de 0x2b02503c3f30206) (w 0x110c1f14a098412 0x28861a58357059e 0x1dca523c45307dd 0x288252fc45908a6))) (q (q (w 0x25c504826d04de 0x25c4008a0905a6 0x298604b88009443 0x1dda531ca5f08ed) (w 0x39c33f4a7f891a 0x3c3444a9381c6 0x127c2414a9f8d2e 0x2a8e21b85c2893f)) (q (w 0x2a9e1da84350909 0x2af62d2845b0b95 0x11da562c57d07c5 0x2162564c47906c2) (w 0x140584859800a 0x224e00288928163 0x17ea47fc00511fd 0x1400645fb800a))))) (q (q (q (q (w 0x20ce0028832801b 0x1802303c0050c0d 0x143024601800a 0x188e00286228c0b) (w 0x1882312c0050c49 0x140be4621800a 0x2416002890482fb 0x268a3f6c0050fd9)) (q (w 0x1431e49a3800a 0x255600289548c7b 0x11a2002c0051565 0xe743f64ab3880a) (w 0x224e08c88929597 0x1a74566c62b0cb1 0x29ae1488a6a959f 0x2b4632981d90fd9))) (q (q (w 0x12fa569c4791592 0x2b56248814709c2 0x2b5e3b481170dc1 0x2b663a983a30d31) (w 0x221424d83670a11 0x2b6e08b858d091a 0x2b760d3819d0a99 0x2b7e3bd800f0cf5)) (q (w 0x2b8628883b10a91 0xc9a571c607068d 0x154a572c39d060e 0x2ba61db8ae78a16) (w 0x110249ac3711269 0x2bae2df85c50b5a 0x278a576c117043d 0x9c0b149439286)))) (q (q (q (w 0x15ec2de49e382d2 0x16442c9879095df 0x6b40d580d495e3 0x2bce42e846c835b) (w 0x164422f830707cd 0x5fc0c2827e95eb 0x162408c821a95ef 0x2bee2cc881495f3)) (q (w 0x178a0dbc1b70a45 0x163c5164afd9016 0x28b61fa83e48b1f 0xcda57fc2f5012a) (w 0x2c0617a83e5004a 0x135c581c1f90dd5 0x13fc1db8548960b 0x140c2df4b0789fa))) (q (q (w 0x5bc2534b0989fa 0x140427e834f094a 0x2c2e584879482df 0x2b5215ac2b5056e) (w 0x17143ca42b78b42 0x290a56ac4fd081e 0x137e28084fd09be 0x56248ec5a11239)) (q (w 0x45c0ac4b0d808a 0x2c464938632961f 0x26e2589c575124d 0x26e61ac835508d2) (w 0x290a581c4d31605 0x1d42521c50109fa 0x7f454f81d1161a 0x43c1a7835906aa)))))) (q (q (q (q (q (w 0x2c3627e8501094e 0x1ad4076841908f5 0xd641a7835515be 0xcc419988250ec2) (w 0xe6c5868b071486 0x12942538549155e 0x140427e84ff0306 0xd540fe8a9f0dd6)) (q (w 0x26a2198c34f06b2 0x12ac16b83290616 0xd541a78159021e 0x11428084fd06b2) (w 0x74419884e90ea2 0xd540fe8a9f0dd6 0xcc6581834f06b2 0x1e1419885f30f29))) (q (q (w 0x20962cf85da8663 0x17b428184ff056a 0xd541ac89a89607 0x52c1184b07869e) (w 0x2c564b78794961b 0x2c54099888b1625 0x61c0c182091146 0xcc424a84af056a)) (q (w 0x87c1e4863c9627 0xfa42af83eb0616 0x54c09e8463118a 0x74445686c506ce) (w 0x2c0c3cc8597099e 0xcc408b858d160e 0xcc658987050dd6 0xcc21e4c095140d)))) (q (q (q (w 0x11a42f1433183f2 0x281e04a80ac8b2f 0xfa2581c59d0bb5 0x16842638b07860a) (w 0x1e5451b86b49627 0x61c4458b08962b 0x1145874b178f2a 0x138c26e8751130e)) (q (w 0xd641aa834f0992 0x45c25387849633 0x2abc2524b1b821e 0x13f40c18b1d894e) (w 0x168425f4b1f8a02 0xcc43c684ff0a02 0x4e458d81529643 0x1bac27e81d11642))) (q (q (w 0x1e1258dc50103f2 0x7e458d8b05163e 0x2c6454f4b05841e 0xd541a781d103fa) (w 0x2c14198878d06b2 0x178c3cc4b058dd6 0x2c6e1f4844708c6 0x55a582c1f91609)) (q (w 0x1d440fe8a9f008a 0xd641aa834f03a2 0x51c26486eb0272 0x2c143828209154a) (w 0x138c198878d056a 0x2c6a54fc3310f1a 0x1dbc54f84bd060a 0x140427f85030b42))))) (q (q (q (q (w 0xad6198878d056a 0xcc620785c30f29 0x2c5c2fa84410b85 0xd641a785030f2a) (w 0x384416434f89fa 0x2c1614882ac953f 0x140428183bf0b05 0x15242f887949637)) (q (w 0x13fc27e8b218776 0x61c0c182b503fe 0x14042d084bc9647 0xa1c5204b2589fe) (w 0x2ca61aa8318964f 0x2cae38282091635 0x1dec596c1d1105d 0x1e6415a871d1646))) (q (q (w 0x54c08b8b2a965f 0x1d8426f878509ae 0x114c18c83e70782 0x4e418283550b2a) (w 0x13fc280859d097e 0x1dec5928b2f0ede 0x2c8e37581d11646 0x27ba585c2491615)) (q (w 0x1ec11449ef8412 0x2a1c3b082dd07ae 0x45c38282091636 0x131c09c8153021e) (w 0x140427f85a11652 0x1d4426486eb03a2 0x13743c2858509c6 0x2c8e2728b1b9646)))) (q (q (q (w 0x2c9627e85030b79 0x61c3c287d9094d 0x62628084fd0312 0x1f6628084ff1239) (w 0x2be248ecb1b1646 0x7ec34b4af984a2 0x1c743bd80f11637 0x2a8c3ca4b23856a)) (q (w 0x13f428180eb0d6a 0x1c740e882b10492 0xcc423b4b29856a 0x2ca43bd8b2308a2) (w 0x1dbc27e85030492 0x1c740e88b1b055a 0xad438e8291056a 0x22ee45d83e29637))) (q (q (w 0x140c12482531629 0x167c3cc4b1589fa 0x85c1ec4b1b9636 0x1c7407484569647) (w 0x2ca648e878d056a 0x2cae1e187391299 0x2cac59485f10ef5 0xf6420783690b8a)) (q (w 0x127424c821707ae 0x132c2c9858909fa 0x92448e878d091a 0x2c543b0879504a2) (w 0x17121ecc2b50e3a 0x20ea58ac4370be2 0x7ec2a486970736 0xad438e84fd09fe))))))))) (q (q (q (q (q (q (q (q (w 0xad4148871c9077 0x1e642f585da9653 0x13fc28182871652 0x1ad458a87949657) (w 0x2cac156824904a6 0xad438e81d109fa 0x1c740e88a40962b 0x2cae58a877b056a)) (q (w 0xa1c59485970f31 0x13fc2818b151656 0x165e58d835906aa 0x2a2e15a8a8b0e39) (w 0x2c6c54582090461 0x2c42545c5970e0a 0x1c1454582490412 0x66424d45978b2e))) (q (q (w 0x290c3a84195832a 0x2a2e26584d10f0a 0x2c4612582510c49 0x13f427f8b210ef5) (w 0x165c0c3818303fe 0x2cb438e4b15856a 0x1e1258acb15056a 0x161c2c287611486)) (q (w 0x221616e88849487 0xad438e81d1164d 0xd641aa84689637 0x140c2388b1b0bc6) (w 0x2c543cc859f09fe 0x2c6e2f5854886b3 0x2c8627e84ff0776 0x1e6459083590ef5)))) (q (q (q (w 0x60c2cb81ff162a 0x15140c1c2b5030e 0x140c143882483ff 0x9242df435989fe) (w 0x74427e8503055a 0x7fc15a871d06b2 0x2c2c58241ff8f2a 0x1c740c181d10a8a)) (q (w 0x60e0ff8799056a 0x129a0aec15d0295 0x22520ffc15f02b6 0x164c0c1813908a6) (w 0xd6648e878d09a2 0x60c28084fd03fd 0x111c2f5879e83ff 0x140c25d856707ce))) (q (q (w 0x164c0c1813909fe 0x24743c6830b09a2 0x1d443b783590ef6 0x12ec2b0887e86b3) (w 0x164c0c181390616 0xad438e83590f32 0x24743c6875109a2 0x52c0c143598ede)) (q (w 0x230225dc187123a 0x4e41f8810b060a 0x60c1ac818702ba 0x7fc3c2891d0f1a) (w 0x189433a45458976 0x8d40ca81bf0a4a 0x1a5c07882b30562 0xd6452181d109e6))))) (q (q (q (q (w 0x164c4478385091a 0x1c742a2877b0216 0x1e140af8a8b056a 0x24743c684bb03fe) (w 0xd622a2c1830272 0x7ec2a2459787ea 0xda44a645458976 0x11ec23c819707f6)) (q (w 0xb5c1cd849d0932 0x165c078833b067a 0x290c0c3815d0e72 0xc1428f848d06b2) (w 0x223c0fd86970216 0x2a2c2c982b50e3a 0x1e140c1813902be 0x24743c6854503fe))) (q (q (w 0xfc446043698976 0x42c18283690ef6 0xd6425d81ff0f0a 0x61c0c1815d0272) (w 0x52a1acc91d0f1a 0x1e3408583051182 0x24740c1815d0272 0xc6c19e4369830e)) (q (w 0xedc1b4878509d2 0x61c0c1815d06aa 0x7fc0a54355923a 0x24740c181870f0a) (w 0xda429b876e86d3 0x24743c683550ea2 0x1e121aac1830272 0xc2c3a8436983fe)))) (q (q (q (w 0xd5408583f70ede 0x1e340c1813906d2 0x60c0c3814b123a 0x7fc3754355923a) (w 0xd561aa877a86d3 0x60c0c3815f0295 0x5be1ac816f123a 0x624375882b094d)) (q (w 0x4e40e8850109fa 0x2c7a0c4c4950306 0x5bc274818903fe 0x5bc269836882df) (w 0x1e120b7c91d0f1a 0x20ea0c4c16f07b2 0xce41aa854715aa 0x9240c481ff85ae))) (q (q (w 0x42c182818702ba 0x4e448e878d0f0a 0x74454c816f0306 0xce615a871d06aa) (w 0xcb430680f1008d 0x6241d0800d0566 0x258408d8833078a 0x1d4416e830f093a)) (q (w 0x1ce4279814d0672 0xd643b0858703a2 0x164c4478385091a 0x1c741aa84cb0216) (w 0x1e340b78785056a 0x57c0c18139123a 0x4e40e888410dd6 0x5bc3c284cb0306)))))) (q (q (q (q (q (w 0xd52006c91d0f1a 0x62615a871d01d2 0xc140c3815d03fd 0x1e340b787850216) (w 0x60c0af8139123a 0x5743fc876e82bb 0x8b403d83590ec2 0x60c0ad800d0e0a)) (q (w 0x1d441988a1082bb 0x140c116807b02ba 0x1e141ac876109fa 0x56c006870502de) (w 0x624159400d8306 0x1c740e8800d0492 0x24740c3814b056a 0x43c10c400d8306))) (q (q (w 0x56e22884728297 0x184a0aec0310261 0xa1c40a415f8272 0x4f4188810a82df) (w 0x140c13d8aa28217 0x137c3c2413d89fa 0x61e2178b248307 0x6263cc859f1371)) (q (w 0x13fc28185e70f3d 0xad620b847a83ff 0xa2e147828b0c45 0x92434b80eb055d) (w 0x17c42a78b090776 0x1ad400684fd09fe 0x4f638e8291027a 0xc3e3ca85f5162d)))) (q (q (q (w 0x1e520c1c1830ea1 0x1e3209ec30f027a 0x11458c832b0616 0xeec3a8869703b6) (w 0x152c2a7839b076e 0x3427e84ff0be2 0x14dc25a8016861f 0x123457a82dd1312)) (q (w 0x1e143a883c10f1a 0x13ac1db876109ca 0x152c2a781870dd6 0x13cc27f85f1061e) (w 0x1624006873909fa 0x1e542c8813d0e0a 0x5e3b7877b0e3a 0x17d40c388d30ec1))) (q (q (w 0x5e3bd80170f2a 0x234c3198ac10ec1 0x23143b0413d8412 0x179c0ff8187088e) (w 0x5c3cc877b0f2a 0x24343a840178ede 0x13f427f84db030f 0x5c264877b001a)) (q (w 0x13fc268818683ff 0x13243bd800d09fa 0x1f643c64187802e 0x13240ff86eb030e) (w 0xdd41a74017802e 0x61e104826f1522 0xee423c80f10d2d 0x2b4a0ffc0170736))))) (q (q (q (q (w 0x3a422b8afb03a6 0x1ce42798291105e 0x123418e87eb0b2a 0x138c3c684e90f0a) (w 0x5c22881ff0a9a 0x1bac27e84ff001a 0x74c5648aca83ff 0x27e457d830f83aa)) (q (w 0x13cc148882f01d2 0x5c22887eb0e72 0x1bac3cc81ff0ea2 0xcc61cd89f883ff) (w 0x7fc38e81870f29 0x61c09e8798830f 0x61e1c087ec827b 0x2bec12889471592))) (q (q (w 0x20bc07489f90ab6 0x13cc3f5829114d6 0x1e6422885950e72 0x4f609e8705002e) (w 0x1ad20ffc0450655 0x153c414839b13ee 0x13f427f87950be6 0x5c3cc8451001a)) (q (w 0x1e52006c13d0e3a 0x342e381890bca 0x211a006c01708e2 0x4f608b82dd0aaa) (w 0x1f1a0c4c6670a11 0x3c451e433985ba 0x36006876e869f 0xd562c7856b1089)))) (q (q (q (w 0x5e3b789e9002d 0x1e3426b84db0305 0x132400b87611516 0x1f643754183801a) (w 0x1d84545878d0306 0x3600684c9002e 0xc5401d803f02ad 0xacc12a828a802f)) (q (w 0xb8c4bc83d28307 0x5ec2ff856c86b3 0x167c4f3417b89f6 0xda63ba87870f12) (w 0x107a1c0c3ff0ad9 0x107a1e2c62b0cb2 0x13e40bd43438686 0xf6617183d282f7))) (q (q (w 0x10463038411068e 0x5540ac81b30281 0xfe01f81548367 0x105e13785f5125d) (w 0x81a25dc5951579 0x172a0b8c11f02e2 0x229a26fc5c30b46 0x13ce3c4877f0be2)) (q (w 0x47c0ab816d0281 0x15b208fc1b313fe 0x13cc35c41578b52 0x60c15844f38f36) (w 0x3c33e41839346 0x13fe2f887e489fb 0x140627183b70669 0x9b6047826d1255))))))) (q (q (q (q (q (q (w 0x140e28584e90aa5 0x1a8c2a2c08f100d 0x1bfc2f387b68a8f 0x155637e87070e12) (w 0xb7e16f830715c5 0x165e13785f50589 0x18822a3c5470e3d 0x151435c45a9952e)) (q (w 0x8e611c856c8bff 0x9b2306c5470de1 0x1f0435c426d81ea 0x9b62a3826d0d6e) (w 0x171411585051315 0x105420e8ae28457 0x740ac4415810a 0x13e42b64015802a))) (q (q (w 0x40c2cb401d89f6 0x44412882188b2f 0xa4e2d382928c67 0xfdc1db84e90669) (w 0x8640cc85088ccf 0x1c3234bc1170d82 0x4361e986bf021a 0x40c35ac00d13b5)) (q (w 0xd8e16e83628dd7 0x8d62d382350b9d 0x137429384911555 0xc2c32381788b4f) (w 0x191c0ab4179860e 0x1d2a0abc30702f2 0x1abc07b877509fe 0x3dc24f47058eea)))) (q (q (q (w 0x1dfc35c893f0faa 0x1c144ec87b70b5a 0x1ce607b87e48e3b 0x202a3a8c00d13a1) (w 0x1c9438d4761801a 0x343bc87970d66 0x1dd421b86ae8edf 0x1d2421b86a68ef7)) (q (w 0x142c27484ac8f0b 0x1e5649987148f1b 0x1e66144828d0c41 0x36a1a1c3410685) (w 0x66a06dc1b90376 0x75449c419b8a0e 0x141e2dd84aa8377 0x1dfc37e87c10ef9))) (q (q (w 0x1ee63dc871e8f3f 0x8140ab82390439 0x55e1e0817905be 0x1c1a0bcc6b50e2d) (w 0x8e638486ff14f6 0x1a5a3e0c9650e11 0xb9410286070cd6 0x1ae407a88488cd7)) (q (w 0x222c11647c7801a 0x1f063e0879a8fb3 0x1a643a9839b03fd 0x17ac47787e5090a) (w 0xaac10189a2900f 0xa1c129858f01c2 0x167c32c87ff083e 0x1e0c2f386470c56))))) (q (q (q (q (w 0x202e2078a7b0eea 0x55e3a9830d02ad 0x1e4c3be87870cce 0xfb418283831016) (w 0x100c2238a770b2a 0xf5c16b83d506ca 0x209622985870782 0x52e124814b11ed)) (q (w 0x20ae2858a790be2 0x52e285814b0fd1 0x1e2441584530efd 0x103c16b88250f36) (w 0xf042c383d507ae 0x1144778692904b 0x1c14357832d01ee 0xd842f287b70eea))) (q (q (w 0xfec22984611016 0x111c53b840f07a2 0x20f42e24705810e 0x2384242852f0a76) (w 0x1abc3bd859f01ee 0x14ee00685e50eea 0x202e3bc84370d65 0xb7e16c830d05bd)) (q (w 0x23cc418823d0fdd 0x1e3425281a30ae2 0x16ac45f850b09d2 0xb7c1f647ef801a) (w 0xb7e04083c108ba 0x1fbc3c280871016 0x21c16b844714ee 0x111c2f2853b0f6e)))) (q (q (q (w 0x1c141e98453010e 0xfdc50947058782 0x1a641cd88d09057 0xf4c20788ef090a) (w 0x3dc415875305be 0x1e4c22383c10bd6 0x1df2419c0870d6e 0x1c1441dc83308a6)) (q (w 0x209453b85950b0e 0x16b449f4705918a 0x2a9c24289d30756 0x222e21b85f101ee) (w 0x142c4458a5f0efd 0x1c143cd87890d72 0x23142238825010e 0x113c32883428e0b))) (q (q (w 0x14244a682530cd2 0x100c319821912e2 0x45c1e083d50d82 0x142621b87388687) (w 0xee1f6803b007d 0x118422e8347000a 0x179408682e30782 0x45c4ab8a770782)) (q (w 0xfe41d85950b0e 0x29dc46283430b2a 0x142448446338b0e 0x43624a85f1021a) (w 0x113c224803b0821 0x1e6c35c810d0efe 0x21c04480810c66 0x1c1408b89570686)))))) (q (q (q (q (q (w 0x29dc1e085950b0e 0xf62086c8c9118a 0x1c5a1a1c34712e2 0x52c0bc87750206) (w 0x20ac0ab880687b3 0x1e4c38f877d0206 0x25dc53b83d90f36 0x103c1b2845305ae)) (q (w 0xf041ea83d70806 0x1fbc3e34157888e 0x1c743bd87950f0a 0x117416f883706ba) (w 0x2242238a7708c2 0x22616b80870ede 0x1e6c1ecc8330ef9 0x2264bb8a770112))) (q (q (w 0x1c82208c7b70a75 0x10441ec453b8f8e 0xf0404483d3081e 0x21c29d844714ee) (w 0x2260ab845312ee 0x55e2f885f30e29 0x19aa044c4630111 0xf541eb821f12e2)) (q (w 0xfc29d421f822e 0xec10f808712ee 0x23140868089022e 0x161c1e08a770b2a) (w 0x116c22f8342807f 0xec10f8005007e 0x434044811712ae 0x29dc1e085950b0e)))) (q (q (q (w 0xb40d2403f918a 0x167c14e89408113 0x54c108856c821b 0x6962fa877e82a7) (w 0x1c7c3be87250d6d 0x1c52108c00d0f36 0x1c8210fc5e90bce 0xcaa0d2c21f034a)) (q (w 0x814303421f8082 0xd0e2938b028657 0x17721ecc461068d 0xf6229dc59f053a) (w 0xca2002ca77000a 0x47a020c30d0082 0x47e1f688b30642 0x22e43a1432185d2))) (q (q (w 0x38423183d98cda 0x18ac32c841f0192 0x114c0aa813914ee 0x6c103823b046e) (w 0x4c00180210032 0x185c30e86350642 0x29dc2ca86470c3e 0xf5c1b284030402)) (q (w 0x11841e0858707aa 0x32630b81708007 0xba41c1837f043d 0xec064863b0c8e) (w 0xd9400180070002 0x161c1ea83d70806 0xe53b83c10b2a 0x1df438a896f0df9))))) (q (q (q (q (w 0xfc00188c48193 0x1b2c23187968007 0x1e4c0b8c00d088e 0x87e3658796840f) (w 0xfc46282070e05 0x2bc03c40038006 0x268c058897e80f3 0x5540ac813b03aa)) (q (w 0x8400c801b0366 0x187407080790c0e 0xd943238347078a 0xc00e8a7708c2) (w 0xf5c46284030b2a 0x6e1e0858707aa 0xfb2057c30d07d9 0x2bc41b40b18706))) (q (q (w 0x1ffa103c0010162 0x82438486f1053a 0x1c1a11bc575034a 0x4e41ec82370412) (w 0x4c010801902aa 0x111c53b80790c0e 0x6c1a383c508c6 0x100c1ea8365040e)) (q (w 0x161c001801d07ae 0xf0453b88c5007e 0x114c46284610b2a 0x103c2aa4003918a) (w 0xfb418880168037 0x105401d804113fe 0x185c31f807f010a 0xf043238629078a)))) (q (q (q (w 0x1794208401d87a2 0x7203cc4f30043 0x29dc03c841d02e2 0x11841fd840f088e) (w 0x19c200dc5950036 0x1c1c3c3820911b2 0x10cc4c984fc803b 0x1c242f38555084a)) (q (w 0x167c0aac00d0dfa 0x81c57141718e12 0x87a11bc45d08c2 0x17941b4421f801a) (w 0x17c43de423b94f6 0x8ec3bf87550faa 0x1e403f823705b2 0x87c00f8a770782))) (q (q (w 0x1e6223807b003a 0x20dc30b861d023d 0x118400f8907040e 0x34365411f88ba) (w 0x24fc1c98548840f 0x17c427483b70cce 0x1dfc3aa84250a16 0xd7416c82070f12)) (q (w 0xf0410f8079023e 0x1ec00e844714ee 0xf4c2ca817105ae 0xf0403d801d0036) (w 0x16ac29d401b8b0e 0xea03cc7090de2 0x15dc252411f821e 0x8de03f841482e3)))))))) (q (q (q (q (q (q (q (w 0x6a11dc9c70075 0xc01f88c508c6 0x1bc42f480788007 0x114c001401b8e12) (w 0x14640984003918a 0xa6600682988263 0x20720c5c00d0315 0x3441e42d9801a)) (q (w 0x996006826485d3 0x213a130c00d04c1 0x3444e430d801a 0xd7600688ec8643) (w 0x238a1b4c00d1069 0x344014383801a 0x3e006800e87b3 0x22da201c00d1251))) (q (q (w 0x340d04411801a 0x7c600681f08343 0x271220ac00d1361 0x34444441f801a) (w 0x13f6006853c89e7 0x1b3a28cc00d1369 0x34368453d801a 0x15d600685d28aab)) (q (w 0x1e822e9c00d1091 0x3455a4617801a 0x18ae00687e08c53 0x1742319c00d10bd) (w 0x3457e45d1801a 0x18fe0068af28c77 0x250a333c00d10b9 0x30406b400d801a)))) (q (q (q (w 0x40c35640c1817a 0x3c33e466b81ea 0xfb40da80168d97 0x1804032810b0182) (w 0x165432587ed0c82 0x30646d863a80cb 0x1b3e3be89650df9 0x183410889650035)) (q (w 0x1ec03f845308c6 0xfc2c383c107aa 0x1e3a108c8c5088e 0x13064b287d90982) (w 0x17bc26080790e0d 0x1bc203cc0c90f82 0x42c0878079152a 0x117432586010076))) (q (q (w 0x114c2238a7708c2 0x84423180798b2a 0xfc46282e505c6 0x161c1ea807b0006) (w 0x161c1e083d30782 0x8463cf87148193 0x273a00dc01b0e0d 0x105c2f0867107ee)) (q (w 0xe0c49744178206 0x130638f8721034a 0x1ec03f808500f1 0x9b420b841d07ae) (w 0xf04108801b0982 0x114c20784470b0e 0xfc00184950192 0x2314231814d118a))))) (q (q (q (q (w 0x1e645286708037 0xfdc35b808581ee 0xfb418285008193 0x1fc303810b0f1e) (w 0x11741fb83470192 0x16543be875308c2 0x21544f48a77118a 0xb8c17282d707aa)) (q (w 0xc2c383c107a6 0x18ec46d83688193 0x167c2d58861044e 0x185a108c77f0412) (w 0x111c2f3820910c2 0x161c1ea807b118a 0x47c300426d8782 0x17fc104807f0452))) (q (q (w 0x1174325821104da 0x111c53b859508c2 0xf5403d89e9118a 0xf041e982e305ca) (w 0x47e06480030b0e 0xaac12a824d00c9 0x1a1435081db00fe 0x121c06e810101ee)) (q (w 0xfdc3ff8287076e 0x167c2f3846108ba 0x47c37e87090dee 0x111c53b803f0192) (w 0x21541ea89e9118a 0x6c1e982e305ca 0x118c00185870782 0xfdc0424065918a)))) (q (q (q (w 0x21614489a280ff 0xfb401e801701ae 0x241c325810b0c82 0x107411b80bf0186) (w 0xf043a9807f0d6e 0x6c0018a770b2a 0x11844f4877d07f6 0x23bc34c4017918a)) (q (w 0x1adc1af80f711a2 0x5c0208237078a 0xc2238a7707a2 0x27a43be83fb081e) (w 0x2ca00bc8c508c2 0xfb4027801b860a 0xb5c2f083f70ce2 0x1df43cd801707ae))) (q (q (w 0x12542ca85870782 0x5e4f480650006 0x2c201ec2070efd 0x1f0c30b407f8b2a) (w 0x8da058c2090bce 0x16541e0807b0476 0x6c1f640b394ee 0x1d0a00dc14d0e62)) (q (w 0x1f543aa801b0126 0x2cc1eb82d705ba 0x82403f80b10bfe 0x161c1e08017007a) (w 0x103c00184950b2a 0x231422389e900ca 0x12342938700802f 0x1ef200dc58706b2)))))) (q (q (q (q (q (w 0x8dc44f403d87ee 0xf437b86030082 0x1184470801b078a 0x1c1c38485e70b3e) (w 0x161c1e080170dfa 0x12542238a77007e 0xfec20789e90006 0x231423188c500ca)) (q (w 0x5e00786788007 0x1c0c4628447043d 0x118c0018793007e 0x4e44e04003918a) (w 0xf628e85508037 0xfe0a384e51559 0xb0c16282710531 0x13bc538406583f2))) (q (q (w 0xc141f6407f80aa 0xfdc02a88c10167 0xb140f58298817f 0x1d8447940c9857e) (w 0x15543f840d78b3e 0x87e007865a823f 0x98c14c862b0585 0x3262f480c904e6)) (q (w 0x47e13785e9023d 0x248211bc26f0fc5 0x1f8c131835d0c56 0x9b61c188008477) (w 0x188a15fc00f0ce1 0x185a172c24b04a2 0xdc11681a90bd6 0x1541048671024a)))) (q (q (q (w 0x1bb416b85e113e6 0xfc3c740378006 0x230201fc3050616 0xf4a0d4c3f700aa) (w 0x161c1e08495006e 0x114c3be879b088e 0x1e1c4f98a9a806f 0xde00186ed006e)) (q (w 0x3dc43a82df0ea5 0xf4c03d80870d6e 0x1df401b870707aa 0xf0422986ed0e7a) (w 0xde00185950b0e 0xd7e275850b0959 0x30203fc3f700fd 0x185a060c5ab0b3e))) (q (q (w 0x1bbc37185e7141e 0x82400185870782 0x8442f3826c87a3 0xf44326874313e6) (w 0x84601b844708a6 0xf4a1e8c5e50fdd 0x12542c383c10c06 0x13062778a0c882f)) (q (w 0x1d8428981ef082e 0xc36a86fd02aa 0x1a9a0aac5e50b3e 0x2fe07b869f017e) (w 0x1ddc3ba815f02d1 0x1541e884ef03de 0x1b8c3a487610a4e 0x16541e082df017e))))) (q (q (q (q (w 0x20c428e87ff14ee 0x21c2cf84470bca 0x10ac56f40bf85ae 0xba428988050b8a) (w 0x179435687610a5a 0xc4400244178546 0x1e1401082e30f62 0xb7c293882b0e9a)) (q (w 0x21c05f841708ba 0x14740aa83d507a6 0xf042f288310ffe 0x167c00185950b0e) (w 0xdc108845314ee 0xb7c3aa4005888e 0x297c3bf80f710ea 0xf4c03d80870d72))) (q (q (w 0x1bbc3a0870907aa 0x161c1e08211000a 0xda2002c0030b2a 0x21d43a940378182) (w 0x5a205fc6ed0efa 0x19ea060c1fb09de 0x9e401b4155824a 0x1b8c0aa877d10b6)) (q (w 0x82422984470006 0x55655f822c806f 0x8c405287610242 0x552108c59f0412) (w 0x1bb20aac121009a 0x184a13cc0030162 0x167c11786490a3a 0x8440a3878f0272)))) (q (q (q (w 0x40c07b86c30782 0x2c413c80a1003a 0x111c002840f006e 0x1d840aa86708423) (w 0x5562cf82090462 0x4e40a385370f1d 0xc00e80bf02aa 0x740498670803b)) (q (w 0xdc13c80b10422 0x14207844708a6 0x179c17487be803b 0x179c2d585dd0546) (w 0x18a205fc59f006f 0x179c0aac5dd0546 0x1bf438382118b56 0x111c00e859f08a6))) (q (q (w 0x62a00ec005081e 0x59413cc1e303de 0x289c53f416589de 0x16ac01085e506b2) (w 0xf1420785870782 0x29dc1fd844708c2 0x86229877d000a 0x80c0c7828d0fd9)) (q (w 0x163c10c82b3055e 0xb7e0708253010e 0x8420e810d0e2a 0x141fd844708c2) (w 0x114c3be8a77003a 0xa140f588508043 0xa743f1853b0586 0x84435b41eb8bde))))))) (q (q (q (q (q (q (w 0x111c07b82858b3e 0xdc3764417881e 0x2fc3a940378b3e 0xc9c05f803e88bb) (w 0x1ec01b887508ba 0xf141b0836507ae 0xc2c383c108c2 0x11c41fd840f088e)) (q (w 0x14010841714ee 0x142078447050a 0x167c0aa40378042 0x1c7c2d585e7007f) (w 0x40c002840f088e 0x118416f41558042 0x55220bca77050b 0x7453b83fb050a))) (q (q (w 0x5560028037083a 0x436376810d0dad 0x167c10881eb0e3d 0x103c2238003021a) (w 0x7405d8021041e 0x105c0aa8005006e 0x141fd8037083a 0x285c3a1401d803a)) (q (w 0x40c11d40218faa 0x114c3bf81a5006f 0x7452f40bb8e42 0x5563268742821b) (w 0x69600e80030dde 0x11840f5c41d05bd 0x1d041fd80f70d72 0x694384810d0efe)))) (q (q (q (w 0xc377879b0176 0xaaa108c005003a 0x1e64072816103a2 0x464023810f042e) (w 0x17ec3c4860b12e2 0x2040a38ab10c02 0x2bc1eb832d0f22 0x841b083651166)) (q (w 0xfec2c386b9078a 0x4c108810d0e82 0xfb41828743009a 0x1e6c05d81a50e12) (w 0x1400e80030dde 0xfec0f583c10b2a 0x2ec0d287090e82 0x7400186ef0f36))) (q (q (w 0x1762002c461000a 0x7618d83910726 0x1ffc432839708d1 0x11e215893c8043) (w 0x2312040c5130f4d 0x14743d84005800a 0x154c0e28368815f 0x14441d88ae10b7e)) (q (w 0x9e4297854e8177 0x16fc1b6826706d2 0x4362d585110b7a 0x1d820d2c00f0021) (w 0x2a6c3ba41c5909a 0xb5c03f41eb8dfa 0x85e326867a8423 0xa161db84ef0aa1))))) (q (q (q (q (w 0x139429381ef0a95 0xb7e14b818a8557 0x23121b0c4511189 0x23240024365888e) (w 0xf16282849a800b 0x51c5524417821e 0x8de2fa8236883b 0x152a16fc29b05bd)) (q (w 0x117637f87ad09d6 0xaca230c0dd1105 0x12341ac453b831e 0x66e331819a86b3) (w 0x17662f883ab0909 0x1c7a2eec5f70ba5 0x5c22f0c5f70be2 0x17a64ec84eb0a16))) (q (q (w 0x58a2fac07f0e1d 0x21fa301c9e3026e 0x3d435a460b8b4a 0x1a9c2f98a328c27) (w 0x62a30bc70f0ea6 0xe9c030463b834e 0xb0628c82c08c83 0x17343c582870839)) (q (w 0x13dc27d85951312 0x2ac43c5441d89f2 0x255c18283110f06 0x118c2e5431187da) (w 0x1427b84fb0b2a 0x1e0c16e84988c93 0x161c4c4878b1562 0x13e427b84f50b2a)))) (q (q (q (w 0x13d600180050dd2 0x190c09f84b90629 0x2c43c9413f8c36 0x5ec03b87a9081e) (w 0xc143bc84f5027e 0xf042b683ed08a6 0xd1427d85950b0e 0xc27c84f702ee)) (q (w 0x1438186490f2e 0x47418840b1888e 0x1c000817b0c2a 0x16542c383c10162) (w 0x1400186e902e6 0x1fc3bc4007918a 0x3f42ee40b188a6 0x1e5c20e874e81fb))) (q (q (w 0x202c07b80bf10ea 0x21c22986b30ef2 0xc374879300f6 0x13e427d856d0402) (w 0xf042c38595000e 0x13d2003c447000a 0x2ce2ca83c10166 0x1c1eb82d70161)) (q (w 0xf042c380030dd2 0x231400280b30e9e 0xc840ef82608007 0x1d82002c0f50fc6) (w 0x167c1188161033e 0xebc1788336800f 0x14e02980c08163 0x28ea059c52b097d)))))) (q (q (q (q (q (w 0xeec24440bf88a6 0x4fe298854e823b 0x5ce1b485bb03c6 0x5de28584eb094d) (w 0x8da0bdc8630315 0xd3423743118206 0xedc23f83030722 0xc562f8807f0352)) (q (w 0x1fc18a84330605 0x2a84465817a8607 0x59c0b581c106d2 0xc564fa80ac82f7) (w 0xd1604782650459 0x1f2a0bdc12702f5 0xce25484a70066 0x8b410581210315))) (q (q (w 0xeac0b9420b844e 0x5dc02682d482e7 0x49c275817b82f6 0x14cc2ce88e0875f) (w 0x143417784ac87db 0x9e4297845c883b 0x1b2a22ec26905d2 0xc6a27ac4250866)) (q (w 0xcec19f84f78712 0x4a417b84ac89f3 0xe5419b44ad89da 0x6a416c807e866f) (w 0xed4244407f876e 0xe561d8855285b3 0x19227dc1190fd9 0xe6c193406581ea)))) (q (q (q (w 0x14ce2738a74864f 0x17764ea857702ed 0x20a413a81df0341 0xba413c8a668343) (w 0x26142f4426984d2 0xb7c15e46158bba 0x170230dc1f90a26 0x21c35c464385d2)) (q (w 0x11e21f80468c93 0x126a21fc3a311a1 0x1ace2468679822e 0x1ffa368c2cd0531) (w 0x1c0e2d585db072e 0x2c32382c2490431 0x1b020e3c231038e 0x262238ec21911ea))) (q (q (w 0x14a423647258b36 0x1ce628982988e63 0x1d0e1ad85130ec1 0x24d23b7c5290aa1) (w 0xd455782ff04e6 0x142c26e84a5094e 0x23c461477b8922 0xbbc575478581ea)) (q (w 0x7042364795894a 0x129409884a88f3f 0x1e860a381688263 0x149c1ad87390a95) (w 0x142c3ca47a98aea 0x4bc25447958922 0x24d417f42f785ee 0x12923dfc12f0f6f))))) (q (q (q (q (w 0x1ca23e0c4a7130a 0x205a3e1c6dd0ef6 0x135c1ae86af0a56 0x1f1e13a84c90d3e) (w 0x1f2e37184d70ee9 0x15442a583b70a16 0x40c0bc47d58992 0x1bac37147d98eea)) (q (w 0x14644d787d909ae 0x40c3ca87ca8fb3 0x1e5626482c51052 0x83c3e183610fb2) (w 0x1f523ecc003079a 0x146429587c7108a 0x1f0c3ec826306ba 0x83c00183c1079a))) (q (q (w 0x51c05281688f87 0x7e43eac2c50f8f 0x152c28581368fb3 0x199c295816313c6) (w 0x1f64139826306ba 0x2a923f0c20f03f2 0x18ac0b447e3841a 0x13243f087c28fdf)) (q (w 0x15dc3e047c38006 0x1dda3e0c50b117e 0x1ac450687e1908a 0x1f0413182750a32) (w 0x132437384c50a16 0x40c3f086b09007 0x200c11d80050fc3 0xc1e087c30e9a)))) (q (q (q (w 0x1a963528788800b 0x1f0e26487c10f52 0x135c2a5850b0f11 0x1ea41ae86ef0a56) (w 0x1f0c13184c90a32 0x1f6626487d88f87 0x1674401c535097d 0x4dc02a84910eaa)) (q (w 0x199c4f1816302d2 0x9cc131835d0c56 0x83c26487c30fb2 0xd7428c87f2900f) (w 0x131428588bf04c6 0x3223f9c5ab0992 0x1fcc37380650fc2 0xf0400288070f22))) (q (q (w 0x135c36a40058006 0x1e543a440658dfe 0x146420786550206 0x100c448892f01ba) (w 0x13243e083cd00ca 0x152a064c0050006 0xd7428585190a56 0x324131826f00ca)) (w 0x32600280030992 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,5192923314529140355006391371956277),(3,77075994671426125643939976),(4,9445746396616023679136),(5,38387748641262869798314016),(6,9408979023550479843517),(7,119860593524869),(8,10470064156),(10,468400752277233669),(11,1035947774888738918),(13,8818295833249102749797),(14,9445881521099734040775),(16,77380661434359819741642942),(17,515044718053547161499015979150),(23,108313439240333),(25,70126147164364328548991125),(27,1153060607928836265),(29,35667148993257142550298631),(30,1153049061915754607),(31,9445881522749269852380),(32,3837314620635906121735),(35,9335047910077265846336),(36,69826371108951),(41,110512261349521),(46,66498963782546637051822213),(48,1144045712428351662),(49,436900846606229533),(50,1026919682362122292),(54,936835043887792261),(56,553999385324347465),(57,1013406682913554568),(60,1135025866843357341),(63,9445746394416194855072),(64,1153061709319733421),(66,14905446628856175140905),(68,98967322140813),(70,972865490979455109),(76,99517413433477),(87,8818075149170713075782),(88,68010047270111171421732997),(89,9076843046387410395302),(93,77380587633865028164722869),(95,53332488675393),(96,905316444975276168),(100,348491185248122198629246561850482139660352),(107,140754602934444),(109,423364206113587226),(126,15101075613),(131,114905475432480),(132,1153061709319610556),(133,463926292795170823),(134,9445881522746249617577),(142,9445746396616224669841),(143,1148557006153883817),(149,56631157776469),(152,626467786025566774630070681732),(158,3726625148993387438100),(159,9445795929614452129967),(160,1324114368627269638),(162,127005338443912),(165,77380587539282838314983444),(169,166077403523372832852725389191122885353510),(170,139650124816510),(171,141304223498304),(173,572010485164728400),(174,810742502202318997),(175,91816603738213),(178,7416428880081804624008),(183,860257355735769179),(184,1130533264413204676),(185,633901772974235568542737408169),(186,122603466055762),(187,1139536614974103716),(188,1139536060788539456),(189,9335097462316812542116),(190,1751958533056086060),(193,1000293939048362536085582250013),(195,2251609936497483573855380341899308),(196,217710617788460),(197,12483674284),(202,4280113054993776877613),(205,960671696435120800623881388044),(208,9445872497404247613597),(210,981897982155915292),(212,123708548628649),(214,8744747577974843482260),(217,88859885123832280323784710),(219,1648378493358686257),(221,292758717542432797),(226,9445881514501724569791),(227,633899657538392573543294845096),(228,13825794191),(238,11215841098488600633360),(245,8264902534729476866100),(248,106115355779217),(251,9445602263832808652945),(255,3837283095438648746001),(259,140204712902837),(261,846776247426293908),(264,123708548390981),(267,123157450399840),(268,32988905898004),(271,981897982156013608),(272,756686656652083240),(277,42540427859497475283016244316735316036),(282,572022030170824763),(283,9335065917328211648672),(284,990890882524545076),(285,1153060605781156000),(291,1126004373065261210),(304,106115557081245),(306,103915996954781),(308,633901773380113477760248520861),(310,1153061709319413908),(316,12483698857),(320,9298023808193998979227),(322,9445804946159153053865),(325,14905541226988472623148),(329,69826907979835),(332,140200686117036),(335,69825297276990),(341,9445881513402145546409),(346,436895898468458528),(347,130857387729065),(351,138553096519884),(352,9445602264933595562144),(355,55529833930793),(358,1148557008569901229),(359,1613956),(360,1630340),(361,1728644),(362,1859716),(364,9445746396616225038496),(367,12953575596),(370,14905446628856040955950),(371,11953868503918762827780),(372,139100905914525),(373,11953940565911115702276),(379,8560320698774204096645),(383,954875284611965060),(384,1026932878649892996),(385,5152358505904476415862814274822276),(388,35667149065323536305479753),(390,77380550686333686760734924),(391,1182071540700742918530658710458490007455080480),(392,1139534413736353961),(393,12027664488512367419431),(394,7969660047360678150236),(396,13826064583),(397,15436726471),(400,1153027619291398301),(403,941309501624598596),(405,15089733919010300411908),(408,114905475375169),(411,65289669037080275546398856),(412,35062686146501874832449572),(417,1153061709118496958),(418,99517480599709),(419,15053020595190753755202),(421,1679492),(423,436884902143926289),(424,1695876),(426,436895897461628957),(427,1794180),(428,35062686155517870314504269),(429,140204712976574),(430,139101174472878),(431,1139536612960837796),(432,69825498636373),(433,633901768398830479986183807017),(434,14965989461),(436,139100905971886),(442,106115020243101),(448,35667591764660558150385714),(449,1153061709319479477),(451,53331616145440),(458,9445795942808457650352),(471,139103590326441),(482,8744279165676485885988),(484,1013427027099844741),(488,9408979014206577254596),(492,140203236073608),(500,6308945990),(502,9408979015306290381007),(503,56631157776457),(513,77380587534764394274947232),(520,1153027620096704657),(522,8412697195593711812805),(523,8744499848655498158178),(526,1044961021390299300),(527,959366238379032733),(543,3837359656632179826705),(549,572010485097168925),(550,53332421550112),(554,12147925076),(555,35667149065323536439697440),(558,5192928284426394943096704589398068),(560,88519209394236),(565,17047486687),(566,1071984270166769830),(574,9482639885313399488648),(583,9445872496856035664072),(585,15436906723),(591,9445746396616225054880),(598,1062975419631083653),(605,69826371084375),(608,9445795938959898312873),(609,1044962122311188649),(610,126459138875433),(623,626468994619173821209320996958),(633,77077322904565522776719508),(634,9335065932723052249140),(635,15436751047),(636,8560325196876273451144),(637,17614319690372888063741565640496234533),(638,1148557009710751934),(639,1139534415548457120),(640,8523409190730717511876),(641,9445872502353056833712),(643,76473007717346079250292900),(644,1153060607928901789),(651,9335097462319832735940),(652,12953534641),(653,1135037413527748780),(657,1648378493358686254),(658,1648386740299874350),(665,1040442026183917704),(667,463926292795432998),(669,292766964148117536),(670,140200686035104),(674,16980025501),(675,105565263495196),(682,1148557006153965749),(684,900801844728102964),(685,69826371108926),(686,1071984270166614182),(687,6308945971),(698,140203236270257),(711,382841706011574301),(715,1139534413736353968),(723,140203236565190),(724,32040297616812779986280454),(732,9482765981703913111733),(744,9335115471767049961629),(745,140750441676957),(748,9335065933273747808416),(750,9335083949321524420772),(751,1153061708313116862),(752,17248821312),(756,9445872502353862099113),(762,8301917644260721098816),(765,1751936540138848260),(766,436900846605959197),(767,1144053405720756252),(768,1787965337157812228),(769,70126110063690805182537894),(770,1823994134176776196),(771,1842008532686258180),(772,3984965149814021595204),(773,69825095983169),(774,105557411659804),(776,1148541614803321039),(777,16980123805),(778,9445872502354197840041),(779,900812839039008796),(780,3252519),(781,9445872506750096605353),(783,14352044320389790793794),(784,1783483730447679532),(785,1819512527466643500),(786,1842030525603495980),(787,3350833),(788,9445872513898734149806),(789,106115355779241),(793,77380587570814084632092829),(795,3252549),(796,3285317),(797,130304611565733),(798,25390246441303524251942918),(799,71939646596761015184359593),(800,9372022476213258363054),(801,9445872513898734010525),(802,3318087),(803,14942340130748496445506),(804,9371648620261259255829),(805,14610298737421724516418),(806,12148088965),(807,3318097),(808,3318109),(809,262470492148165809933201719312),(810,572010485164728352),(813,11275370536),(814,125909182521477),(815,15301902436),(816,13422854216),(818,14228160596),(819,1040433780048076967),(821,106113677393948),(822,12885983296),(823,1783494729120989230),(824,2064516),(827,1081430),(828,35062833733974060490465321),(829,15033466976),(830,12080676916),(832,9335097462319832539309),(836,9664757776),(843,110016086962603933848379412),(846,12839352759550854438940),(850,1144039660952993897),(857,35062833733975160203419689),(858,16980123808),(861,1148557008569802909),(862,1139534415078695060),(863,3984965149812410720297),(864,3984965149811403989012),(865,9408969986663605567636),(866,59380540940324),(867,990897479594311744),(868,990910679572979844),(869,981897982156111924),(870,1153061705090981983),(871,1008912429335969844),(872,1148557008569901247),(873,1139516820744937641),(877,495453140528324678),(885,16980385985),(890,35062686146492527439945764),(897,9445881522749001294014),(898,103907405889556),(902,3837377668281373466665),(910,5192923322689463487414233655967764),(914,4058752127208774099017),(916,125357748199465),(918,8449581680390435315848),(920,1044962121036120230),(922,5839167558),(923,292763116058705949),(924,1148557009106772159),(925,5192923325413826708133835431026844),(927,9445804950009323200717),(929,140204713025767),(936,1153061709319880876),(944,17114325164),(951,9445777927860393730224),(957,5192923326018621677353274218807464),(962,1153060605781254301),(966,1139536613296603300),(972,1783483730917580844),(974,463922444504809545),(975,8781695141206178537647),(976,1044962118955507848),(977,69823350833169),(978,77380587570808037050065044),(979,1153061709319864540),(980,9445881522748061966529),(981,7969952822025367494789),(982,130304208306228),(983,1153060609405583580),(984,4353927054535982620742),(985,1148557007965921468),(986,990910679573217461),(987,77380587462710649601622148),(988,9445881504603434680384),(989,557139516457718226752334266516),(990,9445746397716005191881),(991,5192923325413531524202608375275685),(992,1153060608398893244),(993,77380587548275192284299369),(994,119303454752840),(995,1044962118955507873),(996,1139538264443338948),(997,1026943871617933408),(998,977386677893398592),(999,8707894651363880632489),(1000,65289853518020809763569696),(1001,4686004479957704302662),(1002,77379812785024097825718441),(1003,1153061709319864508),(1004,9445773403368702943337),(1005,1148557008301686972),(1006,1026943867390058592),(1007,81919253839900),(1009,127006345224358),(1010,1153045214430568608),(1011,977366887489404956),(1012,1153060608197492924),(1013,69825297129531),(1014,262470492037476332793191841836),(1015,8560158547195238596744),(1016,1153027620231151785),(1017,77380661434351021567320105),(1018,9445872513898734166197),(1019,1153060609606778941),(1020,47834460618772),(1021,4280113054991763529764),(1022,1153060607123431581),(1023,9445881522749001416894),(1024,12617949332),(1025,77078097843478997297914022),(1026,1153060606586618013),(1028,103912372183069),(1030,810736450055700532),(1031,954851638131720256),(1032,4280113056093489889316),(1033,1153060607593250925),(1034,572022030372397118),(1036,522464290582978580),(1037,9445872513899069612189),(1039,1044930232648499336),(1040,9445872504002324045993),(1041,572022030171037758),(1043,905329639316308104),(1044,1153060605781213341),(1045,1153045214564786336),(1046,69823350833184),(1047,69825498456112),(1048,9445881522749001547998),(1052,572010484829143110),(1055,584377824689863801297129087058),(1056,3837377660034230853670),(1057,4280059003001081602077),(1058,436895898602479645),(1059,3726683695789549985833),(1061,77380034150470326601253037),(1062,1153052362061512877),(1064,140204578291884),(1065,97311141625888),(1067,114905475416096),(1068,2576168112700570624422407651729452),(1069,12617949348),(1072,99517749108884),(1074,9445881522749001547966),(1075,8560320698775009263749),(1076,3726571094801937383432),(1077,1144006670839177256),(1078,1040437078246555688),(1079,436896998315434013),(1080,53332622934045),(1081,53199193175658590463164552),(1083,292766963879641105),(1084,76169411045732989051043988),(1085,990910679572062229),(1086,572024230804963393),(1087,69827176357953),(1088,4280131071041755045924),(1089,69823350931488),(1090,31435871794169839217975337),(1091,1153060604975915181),(1094,454910297112084500),(1095,4353927054535982620710),(1096,1026924081684324520),(1097,21103746035597721608254844369900052517),(1098,35667149065321336745304102),(1099,121502545141792),(1100,972877037261029509),(1101,9445881511201511907504),(1104,9445746397715736682656),(1105,9076834016644946075816),(1106,972888031169323141),(1108,126457260343401),(1109,633901771608996313068376571972),(1110,463926291520200745),(1111,127006345150639),(1112,4280099517803394138117),(1113,56630687973449),(1114,1076430138118160478),(1116,140200686010534),(1117,4462657538734169353754090167615524),(1118,126457259827241),(1119,1153060609606852796),(1122,6308946005),(1123,972894631594852533),(1124,8523538517),(1126,8523538497),(1127,9445795929613512597664),(1130,9445881521095975518376),(1131,9298023808193663434908),(1132,1031423832416747653),(1133,135255970693295),(1134,1153061709319389359),(1135,896281203341713490),(1138,8818115691463970635838),(1139,7859218307238809895077),(1140,8523409190730717511816),(1141,9335065929974743187604),(1144,7969952822021810364549),(1145,9445881518899099844780),(1147,77380587570812985120686244),(1148,125355601207437),(1149,571992890360987677),(1150,15302557813),(1151,157908300264026684373581145366796356141092),(1152,8486403092793753395252),(1153,9445881513402213130416),(1154,119990241451739539671891972),(1157,1044953874295750788),(1159,99517144924293),(1160,1144039663100477545),(1161,1026937276695650388),(1162,9445872504002324045969),(1163,990910679572709508),(1164,15302295669),(1165,138553767559273),(1167,454896551270432809),(1169,990909030103941189),(1170,553998283530739753),(1171,103366241173637),(1174,56826191711672146827321412),(1175,77380587534779238151790760),(1176,9445881521099733065823),(1178,1153060606586691772),(1179,1153060607593251003),(1181,1026932878649893029),(1182,981897982156210240),(1183,1144034165945630846),(1186,990910679573217301),(1187,572022030170726447),(1188,1148557009039663292),(1189,633896634412110201894426558526),(1190,4021795574921199894572),(1191,4021795576570601553969),(1192,4021809092317285990449),(1193,906210496653208160525018054702),(1194,4021732513529488326700),(1195,522476387627212836),(1196,1139542110049312935),(1197,14942227534160608165904),(1198,35667149065325183559393312),(1199,4280131071041889673252),(1201,4353900032388126875727),(1202,139101174407316),(1203,11953868506667541897220),(1204,9445881511203122577584),(1205,4280131071041889673284),(1206,980480551227314684194674253890),(1207,139101174407332),(1209,17247526976),(1210,69826908086366),(1211,17248010304),(1213,1153061707843354814),(1214,9445872500154369015956),(1216,77380587633858430154317856),(1217,3837359659931050491912),(1218,1613989),(1219,1026940575633997924),(1222,1783486482179801134),(1223,522476387627212868),(1224,8375344284202294607908),(1225,9445881522749001441487),(1226,1153061709319471277),(1227,626473226449838276720609345604),(1228,53332622876701),(1229,140204712886460),(1230,1837529677708247086),(1231,76471494859125663271723153),(1232,12064648055249806393410),(1233,14905446628855839596585),(1234,1108013067185963183),(1235,140204712566957),(1236,119860593524822),(1237,1153027620096835759),(1238,35667370430758769629257801),(1239,1153060608197230779),(1241,121502545199136),(1243,436900845800652817),(1245,36558090403796683088152341383712677958),(1246,574473094970082798742581878982),(1247,1148557008368713906),(1249,1153061709319676109),(1252,69825498619933),(1253,1153060607593193645),(1254,15436865735),(1255,972888032578633861),(1257,1139548160517742812),(1258,1139548160047980764),(1259,9335065929974743072916),(1260,1153060609606852828),(1262,995348850271715360),(1263,67627884724311),(1264,64877696311378),(1265,1044931881915957381),(1266,972877036052947077),(1269,9445746397716005167305),(1270,6308946002),(1271,1026937825176912004),(1272,8412530547011919970436),(1276,53332153073729),(1277,1062977070912282788),(1278,74355948470745069173530697),(1280,1153052362329686097),(1281,4021795574921199894565),(1282,3837386685927331012616),(1283,972894628238917765),(1284,117110136447109),(1285,9445872506202488479932),(1290,990910679573217413),(1292,8117526774614171492500),(1293,53332488675357),(1294,1013430876733325493),(1295,8117540287063193264261),(1296,1008923427472842921),(1297,74357719601440902302261449),(1298,70126147096801536703266948),(1299,1153061709118496990),(1300,69825498636355),(1301,69823350775825),(1302,990909029500354708),(1303,119859720757403),(1304,9445872506202152771741),(1306,8449581680390569533588),(1307,9335178530960543547549),(1308,972894631594926228),(1310,292768063391268881),(1311,8302007727800557535380),(1312,53330676531248),(1314,121506840191070),(1315,56631359103049),(1316,9335065933273747882177),(1317,9445795942808658911401),(1318,9445795942808658780335),(1319,1031445275242733749),(1320,8560262142083443753129),(1321,972891882211803305),(1322,9445804952206936891567),(1323,9408852908469007302810),(1324,1153061706366836926),(1325,7969930299079227113605),(1326,9445746397715736690881),(1327,17046446175),(1328,14295728309),(1329,139644487041056),(1330,8707908164913421000905),(1331,9445795942808591663279),(1332,436884902144081949),(1333,69825498456124),(1334,8560262140434176311432),(1335,1062977070777917636),(1336,8560302678878136598664),(1337,531478088182808646),(1338,1044962118485704840),(1339,67),(1340,1139536614907412668),(1341,140204712960220),(1342,6161744002556537618502),(1344,9335065929974743187652),(1345,1148557009039925468),(1346,1148557009039925461),(1347,117110136520868),(1348,2398315442904628437009),(1350,69823350874141),(1351,51682885648454),(1352,139102516682933),(1353,85771571437601),(1356,53330676514864),(1357,125906229469332),(1358,981901280825409620),(1359,69823350833181),(1362,127006345150630),(1364,72241878047170969931948228),(1365,9408911461862038323398),(1366,1148545463832068262),(1368,127008962560169),(1369,123160269398222),(1371,959377232891216020),(1372,53332622778385),(1373,125906229543045),(1376,959366238378991749),(1377,35738289143837),(1378,1022438075987951764),(1379,103912372183072),(1380,53332622811168),(1382,12876304794493026664514),(1383,2150165702038314504837535380291612),(1384,144294679032498808326202026140991415001134),(1385,1182071540700742911102716243291304700766699552),(1387,1026913079789002789),(1388,1135017066924613713),(1389,110016086971624876998492201),(1390,1071984268623061157),(1391,1008926177124515936),(1394,3837359664329499680836),(1395,9445872504003733618864),(1396,77380587552798586946789552),(1397,633901773380077451713015414940),(1398,4280099517803394310164),(1399,1153060608667254963),(1400,17047535735),(1402,572004986935435337),(1403,864795044384989340),(1404,454899300049502253),(1405,572010485097619518),(1407,120960574890117),(1408,66498890031625530464845957),(1409,9445881521099197178046),(1410,69823350931504),(1411,13355434071),(1414,9076834016644946051240),(1415,3837377660034230853640),(1416,15089914069593136472110),(1417,8781690634855623934039),(1421,9408911464061128679632),(1422,71335183677961894102401192),(1425,3394583752918373408805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e400184c90fa9 0x1543f747958192 0x98c13786670dee 0x3243ca87d584e6) (w 0x32600280030992 0x1e5626487c10989 0x1ddc20c80e30ca9 0x1ac43ca86e70622)) (q (w 0x324380878504de 0x1b9a064c0050006 0xc463e187910fe6 0x47e3c8811f0e01) (w 0xc4408f87d50fb1 0xc26480050192 0x129413787be800b 0x1244285877b094e))) (q (q (w 0x32626488a90dca 0x142c09487b70949 0xef208fc49102ee 0x40c07f836d071a) (w 0x1fa416285530a96 0x1f643c081f90a16 0x136c26a80c90992 0xc62188c3cd063a)) (q (w 0x14ac2a8863f0712 0x98c13981f906ba 0x1fbc05282c28c7f 0x142c2a581cb039a) (w 0x18fc3c081f906ba 0x1354064831104c6 0xf34002831d09b6 0x162f980030992)))) (q (q (q (w 0x154a064c7c10dc9 0x142c3f48aeb06da 0x1abc2fe8774839b 0x3740818463039a) (w 0xf340fc8829058a 0x1e22188c0030992 0xaf408181cd053a 0xf340fc8829058a)) (q (w 0xc26480c90622 0xc26984cb0be6 0x72c2a540c9800a 0xd7428583118fde) (w 0x185c357862b00aa 0x18fe13a82630d3e 0x1b743728ae90dc5 0x152c28587748cab))) (q (q (w 0x1543f781cb050a 0x1dec01b87488ef7 0x132428c886f0caa 0x18fc131835d0006) (w 0x132c26984c90192 0xc4201bc0050006 0x1eb402a835d0c56 0x98c01b86f70daa)) (q (w 0x134c26480c904de 0x17cc00280030996 0x103c2bb883e806f 0x32628587e9117e) (w 0x1401b84d10005 0xde27187a8800b 0xb7a188c4e90f81 0xedc281462b8da6))))) (q (q (q (q (w 0x1d2418887748a07 0x195600786608c7f 0x125e3fc84970431 0x1462301c1430c05) (w 0x14a449e46d3935e 0x24d445f854b0b5a 0x2c7425281a3033a 0x1c642858491094e)) (q (w 0x53426b84d30e2e 0x103c069477b8992 0x211407386a308ee 0x17d423182450e2a) (w 0xb40188035154a 0x9e43438137041a 0x29d40b480c103de 0x12542658719028e))) (q (q (w 0x1bc400184c90782 0x11a060c70f00aa 0x140c2a981cd074e 0x26bc28587e904f2) (w 0x13241e680c10e2e 0xc3bd870f0dae 0xc5c39840c1800a 0x1c5c08f871881a7)) (q (w 0x30418e84d509a2 0x1dec36b84c9079a 0x2a92060c0050006 0x47e13c823f047a) (w 0x132402a886d02d2 0x1c3c060877b0dae 0x1400184cb0e32 0x142c256866c8183)))) (q (q (q (w 0x1dec36b80c10e2e 0x306002870f0006 0xdac1b886330e75 0x5dc252812905fe) (w 0x1c5c38c850b0922 0x132418e84d509a2 0x1c820e6c77b0dae 0x1b5c02a80c107b2)) (q (w 0xc0e6870f0ef6 0x11a122c005079a 0x210c351404784d2 0x142c45f840f008e) (w 0x1c6426587170f72 0x13242c383c1048a 0x16ac3bd86d70de2 0xc0e680c10e42))) (q (q (w 0xaaa023c005079a 0x199c40140c18a26 0x145a0e6c59d0316 0x24c336424585de) (w 0x1b5c02a81450416 0x9a61d3876e8417 0xaae1d885110aa5 0x135c265820b0e31)) (q (w 0xc26a870f008e 0xd8438a420b800a 0xda429581e3050a 0x135c36b80470416) (w 0x132c38c84d50e1e 0x1d42105c0050006 0x82c39089a70a4e 0x1400184cb0e32)))))) (q (q (q (q (q (w 0xe9c2a4420b808e 0x16b40c5893d0a56 0xa1628588bf135e 0x15242a5832f0f3d) (w 0xbbc14283690a56 0x1c642488681094a 0x132426d84d30e1e 0xccc0b242858a16)) (q (w 0x1c3c2a5855312b2 0xda413384d103c6 0x15dc24888bf0e32 0x1b5c093835f094e) (w 0x82c38b850b050a 0x11c00280030992 0x25dc1b08156800b 0x14a449f4005800a))) (q (q (w 0x144c0c540478a4e 0x16bc4d285c502cb 0x152a105c5c10aee 0x2692197c513033e) (w 0x16842e185d10aee 0xdae2948a228667 0x1d421b8c1c10a95 0xba413e83d98a5e)) (q (w 0x1746267895e8a2f 0x129a0e5c1cb06e1 0x170a0cecb1d033a 0x62a1b8c5ad0856) (w 0x10ae2bb85af134a 0x1d42253c4dd13f5 0x15dc58e45358a6a 0x80c3f645f58b7a)))) (q (q (q (w 0x1a1e20786288c67 0x1fda398c23d04fd 0x82455d473b8b46 0x1076274841c8edf) (w 0x264a069c4e301a5 0x17c428447858bce 0x140e2f885028a13 0xdaa3cac5a11349)) (q (w 0x64c4aa436b89c6 0x1ea62c688b08f3f 0x22123d6c59b1359 0x179408647b789b2) (w 0x1fe1fb807e821b 0x225228bc5e50a2d 0x17cc30d47bf8b36 0x1f062c5849c8c37))) (q (q (w 0x1aca3e1c4cf15b5 0x179422e44cf899e 0x5ce2f8817288bb 0x1dea301c17f0c05) (w 0x25d442c4285850a 0xc0e1fb83028d67 0x10f411385811431 0x1eb204ec27b013a)) (q (w 0x163426747ad899a 0x117613d845c899f 0x22320efc1df0c05 0x16bc0b2460385ba) (w 0xba40b2c5c10b8a 0x1f6655485488fab 0xadc55883930631 0xb5c0b885c28633))))) (q (q (q (q (w 0x13a43e44171881e 0x152429583688f93 0x4bc17f83b5126a 0x137424884a7094a) (w 0x18ea17fc50b0be2 0xe0c11287d71122 0x2242112c20911ba 0x10142ef463b84ce)) (q (w 0x2ec2a584410386 0x1aec4ec850b09d2 0x16ac45f83690a5e 0x70c2a840bb8bca) (w 0x21c37b44418c52 0x192438446bb8d4e 0x1c0404386b08c93 0x9e40a181688fc3))) (q (q (w 0x9e6400826706d2 0x1b9a3f9c7290db9 0x200e26286e50996 0xf043fc817107a9) (w 0x5c62c380030992 0x201e37184d30eed 0x202e4d3876106b5 0x11b439ac3050e69)) (q (w 0xc26481490a56 0x1fcc26a86e4902f 0x134c3c847298e52 0x136c372481d8dde) (w 0x2a34357482589aa 0x1fcc1b087cb0a12 0x140018065104a 0x21c12984969067)))) (q (q (q (w 0xdc432487f8892f 0x1d541b58245127e 0x129416b86ef09b6 0xc2648b1d0346) (w 0xdc628584a70922 0x20e426f83850d65 0x142ca83c108a2 0x2b7a41ac5c30b46)) (q (w 0x20de248836b048a 0x24fa41dc5a310fd 0x20f62b785ad06d6 0x20fe2858587132d) (w 0x1522422c2910ab5 0x22fc1db83690a5e 0x142c2d585e50176 0x111c46f8aaa9093))) (q (q (w 0x17941b28a26909f 0xd9600188030b56 0x215600183610f95 0x1a7a42cc9150d25) (w 0x142441984d7092e 0x1441287f300ca 0xc1b286a510aa 0x144c443855280cb)) (q (w 0x19431d88170316 0xedc2f888030992 0x1fcc1b286a510aa 0xdc2032c003104a) (w 0xc264819d1206 0xd9603284910a16 0x1a041b4842b107d 0x168428584a505ae))))))) (q (q (q (q (q (q (w 0xd9224bc4910f2a 0x20fa1b2c3710bca 0x2c741b281a30ade 0x129416b84a70782) (w 0x1324032850b0922 0x15bc05943658006 0xda420781cb13b2 0x129416b80c907a6)) (q (w 0x1d22059c50b0922 0x1b8c05d837189b6 0x91441e40bb8efe 0x136c13d8755107e) (w 0x10642f286ef0d72 0xd9405d83d30166 0xf3424884a505ae 0xc26485870782))) (q (q (w 0xf4205dc0650a16 0x103c1e982d702ea 0x2ec454881d14f6 0x161c00185950782) (w 0x20dc1b840bb80ca 0x20d42b785ad0dc6 0x12bc0c681a3107e 0xb5c1e9840f094e)) (q (w 0x1942858491094a 0x2ec1e080030992 0x125c58e42458b0e 0x1942858491048a) (w 0x9161e080030992 0x201c13dc45107d5 0xf0405d8003048a 0x134c10f40bb8b2a)))) (q (q (q (w 0x1094219852d002e 0x20741db8a7b0a92 0x17c428584c91152 0x274c2128046848b) (w 0xedc424883d0a92 0xd9425282ff05de 0x13241e682450922 0x17c4032850b0006)) (q (w 0x68c58e40478176 0x2c12122c491094e 0x914454850303a2 0xbfe124850b0992) (w 0x22a41db8a4d0a05 0x32417f80b306d2 0x142c05d85f1008e 0x13242c383c100ca))) (q (q (w 0x2312023c003000a 0x3043b0406594be 0x1dfa059c5e506b6 0x213c513406580ca) (w 0x1942d585e50a4e 0x165400184c90782 0x17940ba8a268177 0xf0405d857700ca)) (q (w 0x142432440658b2a 0x2ec10887f88177 0x2ee02380031222 0xf9c18281471559) (w 0x2ec2d58a27088e 0x16541e080650be2 0x19602380030992 0x2ee3c484cb0f21))))) (q (q (q (q (w 0x30637f84cb0e01 0xf0426589e10eed 0x1dd2064c0030b2a 0x16541e080c913c2) (w 0x1f743bb40c980ca 0x1d840ba88f28423 0x1d340bac3b71042 0x16541e084d50996)) (q (w 0x179402380030992 0x5d43a542ff8b3e 0x167c17f878109a2 0x11c26485950782) (w 0x19400180bb0bca 0xb3a032c8c90192 0x129402384a70252 0x1324032850b0922))) (q (q (w 0x297c09540c98006 0x2fa0bac0c90f22 0x5d453d82ff881e 0x207a0bac00500ca) (w 0x210c356436580aa 0x29ec3eb8517081e 0xf040ba877f0bca 0x5d6032850b0b0e)) (q (w 0xacc0e888570aa5 0x92435080ef06e3 0x17943eb845d081e 0x5d438482390dfa) (w 0x125400184c9000a 0x5d602380650a16 0xb5c10c810f06bd 0xf040b883d70492)))) (q (q (q (w 0x5c628580470b0e 0x156c11cc4b107cd 0xd843bb829108c6 0x142ca80030782) (w 0x1852002c1750192 0x17c43f08175886e 0x5d62f8817486bf 0x1f9c25680551215)) (q (w 0xd7c26881750d76 0x21c238850b0992 0x194023800302e2 0x6a20b8c0050192) (w 0x152430a84f50726 0x1c0426886f7076e 0x32400285f102e2 0xc26480650a16))) (q (q (w 0x2cc0aa4005808e 0xe5c205801680cb 0x1794103810d0ea2 0x102c4c340c9934e) (w 0x81c0868751072e 0x17944d380c90996 0x19424980bb137e 0x1402380030412)) (q (w 0x1941b0821680cb 0x11c1d78005008e 0x24dc0c540c9800a 0x1354330410d86d2) (w 0x1d320b8c65f0606 0x1e020bac4d50996 0x5d60ba874b09a2 0x1942e3864d02e1)))))) (q (q (q (q (q (w 0x140238003079a 0x3c16a40658192 0x10cc2bb88bf02e6 0x49c2ee8177084a) (w 0x1406485f100ca 0x8340e64005808e 0x51c3b08aa50afe 0x1961828a72808f)) (q (w 0x1a9a064c1170e39 0x5020b8c5c1087a 0x94c0b841418072 0x91453c41718492) (w 0x28c20b9c4dd0a16 0xc41f24177887a 0xc0e1e38838839b 0x2021afc24b1345))) (q (q (w 0x289c3b084471366 0x1dfa1c9c5ab06b6 0x102e2f883d18bca 0x35208ac1150365) (w 0x2a7204dc0590136 0x127222ec4250866 0x277a24bc56905ce 0x4da256c87f08c6)) (q (w 0x4de0b189e3034e 0x6920b1c1c30315 0x70e21e84270872 0x219a258c79f0935) (w 0x11b227ac4910252 0x158c2e5851d160e 0x130a13dc45104f6 0x188a236c2d505a2)))) (q (q (q (w 0x188a126c24d04aa 0x1fea127c24f04ae 0x95608d87a905c2 0x2a92261c56510fd) (w 0x147414384c70afe 0xfa4024829f060a 0x862281c5a107d6 0x2bb229dc2510a76)) (q (w 0x10f432145658b1a 0x168c45a8b128bbb 0x1f4a30ac5990aee 0x2ac415b83050a3a) (w 0x76c0ac42b78b32 0x190e0a485028c77 0xf8a17ec2fd059d 0x1056007841505a6))) (q (q (w 0x9ea326c1490fa9 0x139413dc599028e 0xb241658a8e8cbf 0x24141c2898c8d03) (w 0xe162cc83e90092 0xa7a35dc4e704f5 0xe1402483eb037e 0x1664411471d8b32)) (q (w 0x20429a85dc8f53 0x22a29ac5ab087a 0x22e53b85fb0c1e 0x2b2423c844b12d9) (w 0x183e2b5821a8bf7 0x19ea3e9c0e90725 0x3c23647dd812a 0x122424f848f076a))))) (q (q (q (q (w 0x17c41f9842f00fe 0x92410547e189ca 0x3743e381d10566 0x17c421784e50fc2) (w 0x135406447e78b42 0x261c10f865500f6 0x127c24783b5082a 0xfcc21787e50912)) (q (w 0x2a3434f46558be2 0x92441d85c08fe7 0x1fee06e87f99106 0x1ae43778a890d35) (w 0x37408080f70ff6 0x10bc3f381730caa 0x47c3e346558be2 0x13940a387e10416))) (q (q (w 0x47e2d085f1085e 0x25f416b82490e19 0x1dec064807b13ae 0x47c0b986d70e2e) (w 0x1bac2f883f3085e 0xb3c54041738caa 0x123c1da800f05a6 0x10bc3f28489093e)) (q (w 0x247a24fc5f107e6 0x141408b86559102 0x1f864ec85bd0eea 0x324386807b1245) (w 0x142c33c87748fcf 0x21ec10c46798a0a 0x267240bc1170e1a 0x8bc15e46258c4a)))) (q (q (q (w 0x82c2e286150a82 0x1f1a105c5a10b82 0x18922a0c4e503f2 0xdec3d48049052a) (w 0x82c213843915be 0x1de4257824904ae 0xd7214ac4630526 0x1c7431f46258c86)) (q (w 0x157c33d891f0026 0x150437182950c4a 0x1c5435a866b08c6 0x29dc25784ad02ae) (w 0x16540b9877f052b 0x76c08f86d482e7 0x1a840808685153e 0x127c406849f01ee))) (q (q (w 0x5ce0b987090dfa 0x247a321c3011501 0x23343b244c38986 0x1a8600281730cd7) (w 0x5cc35086b50e21 0x2a3435446a1800a 0x1be4350880f01ee 0x140b987590eca)) (q (w 0x167c14e84fc8d43 0x16ec15c813e89fb 0x144c16f42b986ba 0x28d238ec2bd0aa6) (w 0x142c17984e914de 0x864102863c8f8f 0x109c1e583dc901f 0x207e1c5854e903b)))))))) (q (q (q (q (q (q (q (w 0x1ce64a487390579 0x103c2dd8a0108e9 0x208e50a82ce9043 0x209621383cb103a) (w 0x20c42dd819f103d 0x8429686290ec2 0x16ee2cf85ab127a 0x1d8415185130fae)) (q (w 0x270c23888250042 0x16ea40fc4fd0b3e 0x1544134825884e 0xf2c05a840c9067) (w 0x208c1ee40b58b5a 0x142c26e8244881b 0x24fc2988820848b 0x1d52410c4270872))) (q (q (w 0xe6c1d1871d09de 0x1714207847503f2 0xb1407f869b0c36 0x11d60fc8a5f01c6) (w 0xfac10e83bf1289 0x38c41088238abe 0x98c1ae86b90a32 0x297c2c4824904ea)) (q (w 0x152c28581369043 0x8ea09bc4e50cce 0x159c45d4667814e 0x20943dc4835877e) (w 0x15ac28b891f15ee 0x270c10784710f3a 0x1ee636b824908a6 0x126c482818d0311)))) (q (q (q (w 0x15a416d82e10ec2 0x1c5c48f81170e1a 0x1ee438c835b048a 0x114c38580050f9a) (w 0x83c36b877b0492 0x26fa0c4c5890b2a 0x204249827f047e 0x16ec21383cb14f6)) (q (w 0x270c107851715ee 0x62623881890166 0x24f42ddc52d0ea1 0x1f5c2e08513084e) (w 0x6264e185ab0312 0x9cc14c859f0019 0xa642cf80208e17 0x1ecc4a484270a26))) (q (q (w 0x1ed2385c4710e16 0xa64006477b87ea 0xf2c2c1400d84e6 0x1ece10689be8533) (w 0x124c13f823f0b05 0x109c1e58a7b0102 0x8fe2d5835b0042 0x1ee6289819f0a9d)) (q (w 0x14bc2e085dd047d 0x16ac0108865084e 0xe2e1c587b8847f 0x1dda2eec2fd0bd1) (w 0x1bf43718775099e 0x296415c88ce899f 0x98c56f818b0da2 0x29ec4a48a85084e))))) (q (q (q (q (w 0xb3628589c3059a 0x1f822f4c103093d 0x1afa368c7e70af2 0x15e428283e305ae) (w 0x9242e085c50f73 0x1b46064807b0da2 0x15e42b483c513a5 0x45c21787e7123e)) (q (w 0x282c3dc85c0878b 0x32403d83c50492 0x15e41ee43c5885e 0x86c05e85648f73) (w 0xaf4143855f01b2 0x45c022815903a2 0x122c2d0836a817b 0x1b8c2828679099e))) (q (q (w 0x36648c86fd0f96 0x71c2a7828711c9 0x168c2d7836b0a32 0x16fc2b785770af6) (w 0x2f43a483a701b2 0x1a4423187cb0b32 0x246435a80dd01fe 0x2f637e86e30eea)) (q (w 0x7fa06cc4d70789 0xeb43a486910616 0x14c42a7839b074e 0x7fe213843915be) (w 0x1d24185846307d1 0x142c2fa84e9075b 0x7fc122877704e6 0xd7428c8777100e)))) (q (q (q (w 0x142c3718263048a 0x114502877683ff 0x152c348839b09ba 0x175428e80ff0a9e) (w 0xa1c26d859908c6 0x1b4c2d182bd058a 0x1b8c0ff863f117e 0x52a0ffc50b092a)) (q (w 0x153a0a5c3e300f6 0x122e1d585d9072e 0x576255815d07c5 0x98c1ae8519027d) (w 0x167c3b0823e827f 0x20c2255c08104c7 0x14b42cf87510716 0x90428b827e8717))) (q (q (w 0xf2c21786ef14ae 0x27ac1f9848e8abf 0x157c1e2878908ca 0x289a2afc919085e) (w 0x1a94401856588ca 0x157e28985b70abe 0x3664c380d9043d 0x16742ef84f10881)) (q (w 0x1e14233852d07e2 0x87e1d5842f0c22 0x1e2435283c50ddd 0x157c06c821f0883) (w 0x36648c85b70a22 0x246421787a70881 0x16341e240d981b2 0x2b7c4d385ba843f)))))) (q (q (q (q (q (w 0xe0c4e1899b084e 0x83c04b86ce8883 0x163604b82268abf 0x16de13788bf0af6) (w 0x15e413789230455 0xd4543422b8fea 0x28744eb858113de 0x1756217809707e6)) (q (w 0x14443dd893b0451 0x23ac3d289d70b02 0x15e450e45d9885e 0x1ddc108896a8c7f) (w 0xb5c56f8531026e 0xf9405a85050a22 0x1dd42c286670f4a 0x6140bf81a103f2))) (q (q (w 0x59205ac4fd08d6 0x1f7405a413786ba 0xae205aca21026e 0xb7c3f881cf071e) (w 0x5fc0fc823b0286 0x10e42138adf0a62 0x13bc1d3871c82cb 0x1ddc1d681a183f2)) (q (w 0xb1439c877f0a82 0x2b7c0b2835d03f2 0x12aa0b2c439084e 0xe2c4ca4211842e) (w 0x1dfc15cc2630477 0x8442138adf042e 0x2b7a108c77f1386 0x177410bc4270872)))) (q (q (q (w 0x7e4533835c875b 0x1e94288841488d7 0x90452b4415891e 0x204365827f0796) (w 0x127c07b89c30fb6 0x1052120c42f0e12 0x10bc1f9849f0142 0x6a408f831a8a63)) (q (w 0x25c20a45318a62 0xb4220ac42f07e6 0x208a2a0c1a915fe 0x1c84384844704a6) (w 0x3dc308847f0d72 0x165421783f3093e 0xc02308c9190756 0x25c4eb85811582))) (q (q (w 0x1b2e21783f3143a 0x6a2308c3490c22 0x10bc30889eb0722 0x17042bc840c8723) (w 0x2854321440d95ee 0x18a44fe4611885e 0x18442b985790b02 0x3dc08f8719081a)) (q (w 0x1c3c21783f3093e 0x1c9208fc3490e2e 0x1b6a206c79d0ace 0xb4c54045738d9a) (w 0x18a6030854e8c23 0x1b1416d81951299 0x135408b88ad123e 0x11944794643891a))))) (q (q (q (q (w 0x14440d58a9d0ec2 0x11742d585c113a6 0xfb20d5c59f0f0a 0x272c08643ed88ce) (w 0x6f4184866e8d9b 0x18043d685370f3a 0x15ac03b801f0c7a 0x1de124891f0432)) (q (w 0x126c1b385051292 0x123408b810b115a 0x16542e38005058e 0x110437e41bd8b12) (w 0x1f5c19787508613 0x1eb427885050a3a 0x1c5c08b84af0d8a 0x1d82197c6d70e1e))) (q (q (w 0x62424784690476 0xcbc38c8a2706b6 0x8ee27e85ab0e2a 0x14741cd884d0ea1) (w 0x1b8c36e87ad13f2 0x141403b87d6865f 0x22b416386c506ce 0x171c00281170216)) (q (w 0xcbc03bc48d0b2a 0x2162163c4af1152 0x27e455c87610736 0x167c3ba823f08a6) (w 0x12bc27882c70e96 0xb1e11d820f09fa 0x94c2e0843d0d61 0x11a6373891f0492)))) (q (q (q (w 0x141400b838b0fad 0x15a44df849b0796 0x1b9c23481170402 0x270c2d584931152) (w 0x1f4c37140178b12 0x1f5c28987508403 0xec30244698492 0x80c102801f1346)) (q (w 0x247c38682190ad6 0x165426b811712ae 0xab4100801f8b12 0x111c143868108d2) (w 0x5c513835b0a4e 0x5e11d82c70b56 0xe4c29a80ef0d5d 0xb1c00b87750f02))) (q (q (w 0x89437840178476 0x223a100c01709fa 0xacc0a781d1007a 0x170428282490ba2) (w 0x11dc1cd840f0f4e 0x16ac22980e913f2 0xcbc26585950b0a 0x5c18484af09e2)) (q (w 0x14bc086403d8402 0xd6c27887010aa2 0xabc159828703a2 0x103c04085c10492) (w 0x3a44fc84770736 0xc2401e85ab08a6 0x1bfa01ec201002e 0x5e00b803d044a))))))) (q (q (q (q (q (q (w 0x1a0c01ec0ff0d69 0x297c36e86d71572 0x1ad407f869a829f 0x297c39087551572) (w 0xf1c28f86428403 0x16243ce87ad0ad6 0x32400a82e6844b 0x187c20789510c6a)) (q (w 0x38c225847708ae 0x89438781770d4e 0x255c340848d000a 0x14142ca85890996) (w 0x22b408b86c506ce 0x5652f814f0402 0x32411dc0831209 0x38c23b85fb081e))) (q (q (w 0xf407a867e858f 0x297c55c82c70d6a 0x20d44f6432f8402 0x1a8c21e80910727) (w 0x297c340832f058e 0x80426b811712ae 0x82a163c5950b12 0x3743128477081e)) (q (w 0xb1c3a6870f0d6a 0x53c52f85950402 0xcac3214015802a 0xb840a7c45b068e) (w 0x22b4085822506ce 0x1a841bd8777099e 0x1d2436882170efe 0x1cbc3bc86e30f96)))) (q (q (q (w 0x16241078017002a 0xf455c8692802b 0x1d2c38b878908a2 0x5600b80150eea) (w 0x147428283310a91 0x1d5408b87ad0d8a 0x158c43f42018dde 0x253a105c6dd0f3a)) (q (w 0x27e4417881508ae 0x45c362829101d2 0x114424684cb0416 0x1cda163c5951452) (w 0x3bc195c253003e 0x13c41638200865f 0x26442634201895e 0xf9c4fc8305063e))) (q (q (w 0x20d43ea852b14be 0x1ae4048843d0c9a 0x1d5408b832f0b42 0x1bbc3a086a50f22) (w 0xb1e10085950b12 0x193453586150fed 0x1b9c22887f3087a 0x20bc40a830e8663)) (q (w 0x25d414880e913f2 0x168c0b8430f88a2 0x1fac261887f061e 0x5c62ca8a2908a2) (w 0xcc222dcaf50d65 0x5c10082c702e2 0x7c1564171802a 0x8943d682530b92))))) (q (q (q (q (w 0x1a8421e87770d5a 0x1f2c3a486d10efe 0x5c0b8872f0dc6 0x7e00a8589041e) (w 0x5c622887eb061d 0x1ccc3a586e50f12 0x165400a801f0eea 0x2a443844015802e)) (q (w 0x2914201401f8e42 0x1b5a100c0970456 0x1a12115c6d51522 0xab63788ab9007a) (w 0x17ec163c0131209 0x80430680e313de 0x25d41568a2908a2 0x7c228822b09ae))) (q (q (w 0x165400b80150b0a 0x1bdc100870e855b 0x114411584d7055a 0x5c00a8585003e) (w 0x1bf42af87148457 0x11ea115c22b002a 0x60a156c3a10836 0x1aca0c1c44b0c8e)) (q (w 0xc3e1e385a50f3a 0x1b5437981710e11 0x159c41c43318b2a 0x63c250849b063e) (w 0x1fb412682b30f3e 0x191c4e5810d0362 0x11e423b839d081e 0x1fac077844b055a)))) (q (q (q (w 0x1ba4377886b0d3e 0x63e26a85850db2 0x93415780850565 0x191c4e5810d0362) (w 0x11dc1ce840f0826 0xab43cb8a7708f2 0x63c35c8a5f01de 0x63c53b81710ffa)) (q (w 0x8ac2ca83310ffa 0x60a042c017002a 0x3bc56484790016 0x1ff422887eb0d4e) (w 0x1d3c36e86f70eaa 0x5400b80850e46 0x1632042c5950456 0x43610488830492))) (q (q (w 0x4320b8c0450c75 0xcc6356818f81c2 0x21437e877f0ffa 0x21600a80170456) (w 0xaca115ca910dfd 0x1b344d181b1049a 0x112c1ce840f0c8e 0x1fac564847908ee)) (q (w 0x1abc115871701de 0x1bfc3c487fd08a2 0x1e0c399874b0dca 0x5c00a80850eea) (w 0x1b5c27e86ee802b 0x103c57f865a802f 0x21600b845108ee 0x214201c0dd0d69)))))) (q (q (q (q (q (w 0x141432a40858dae 0x45c2e087a70492 0x149c0e2449b8b56 0x1c62261c4e306b6) (w 0x11cc1cd84c309fa 0x135c03b849b081e 0x1ec1c940778b0a 0x135c23b840f0192)) (q (w 0x100c1c9c1170b0a 0x114c03b87210937 0x7c38586f080ef 0x1de04280770987) (w 0x1c0c2978ab30d99 0x167c10387610ea2 0x1dc107801f134e 0x114424d401f802a))) (q (q (w 0x10f457f866c80ef 0x1dc24dc0e30d46 0x19f203bc4510726 0x11dc207820115fe) (w 0x100c228858509ae 0x27ba100c08500ee 0x131e207840395fe 0x1bc4228851f88ee)) (q (w 0x126c100808500ee 0x7e00a801f0402 0x1de38b84fd0f11 0x4440eb80570335) (w 0x92422587ed0c3e 0xaf43578293073e 0x1ad401e80f50d26 0x11e456487330f06)))) (q (q (q (w 0x4dc0d881e70536 0x16542288477081e 0x15c06e817880af 0x8ac03b87170dca) (w 0x1dda00fc01f0e2e 0x5401b8309037a 0xde3e587750dc6 0xe9c282813f0179)) (q (w 0x10f410b84cf0d5a 0x5410786d1052a 0x1dd42c287cb0dc6 0x1c5401b877f0b2a) (w 0x157c37e4037803e 0x7e00f8715006e 0x114c151868708ed 0x16ac152823f01d2))) (q (q (w 0xe4a01bc6ef0b3e 0xdc229805781d2 0x8201bc01f041e 0x16ac2cf82090532) (w 0xabc143835b0926 0x1704124826301d2 0xbfc2d582a50102 0x1c2426380be8043)) (q (w 0x7c01b80150042 0x21fc21e873a8043 0x114402b87f314d6 0x1b1422b84fa806f) (w 0x3bc28f4057891a 0x114436a87fd0d3e 0x2e2ca800a80ef 0x60c042c60b159d))))) (q (q (q (q (w 0x11e423b8ac90016 0x1fac4ba8a29000a 0x165401b807708a2 0x7c00a802101d2) (w 0xde2cf823e8043 0xabc1438077854a 0x7c1078253017b 0x10f428b85c08223)) (q (w 0x16ac01081110d5e 0x269c1ec86cc8223 0x109c2dd8986827f 0x44437f89a7027e) (w 0x7c01080e91386 0xacc0ed86528223 0x2c04282530896 0x1423b84791592))) (q (q (w 0x1b943998783063a 0x1bfa09fc45101d2 0x11444d9813f0806 0x8407481110f12) (w 0x85a00ac01f002a 0xa9422084ab0572 0x1bf2010c01f002a 0x1b8c368810d821a)) (q (w 0x7c3ba85850f96 0x44600a80210efe 0x43209fc4e304d1 0x44421e86ad0656) (w 0x7c3ba86e30e5e 0x8600a80210efe 0x1ff4086c0e10d59 0x432088c6d10dfa)))) (q (q (q (w 0x16140108111087a 0x5437187750f96 0xbf40ae4015803e 0x15dc2bc827304de) (w 0x142c00fc9d90fd2 0x8420788708043 0x5dc34f801708a2 0x5e00a850b0dae)) (q (w 0x142c24a801f0d8d 0x622010c897003f 0x1ae2086c81f09fa 0x7c21e810d01c6) (w 0x24f2010c4c30042 0x43638587d70716 0x25bc4d5812d0315 0x1c8413789af0da6))) (q (q (w 0x10e4010850b021a 0x52a00fc01f084e 0x864ec857905fa 0x153c37b8901064d) (w 0x57428c84e905ae 0x9bc13982450bea 0x15e42bb87e90a16 0xf8a086c9d90b5e)) (q (w 0x434378809705fa 0x168c2e5851d0042 0x11442ca89d90af2 0x233c1ae4021803e) (w 0x1b4c2a7410d81ba 0x22fc2d185cb0a3a 0x436228850b021a 0x165408680e30d45))))))))) (q (q (q (q (q (q (q (q (w 0x11dc239839b087a 0x1144010840f021b 0x9bc58e4021803e 0x27643f4857704e6) (w 0x114408641118a16 0x13241428111081e 0x5400b801f0042 0x1b9c1f786dc802f)) (q (w 0x544307401f90d6 0xca452f87bf0f3a 0x16243c887550616 0xbcc454801f14d6) (w 0x83c122814b05ae 0x9244ec857914f6 0x88c1f1401f8fd2 0x142c38482fd11ee))) (q (q (w 0x1fa44ec857914f6 0x8441d89d88043 0x5400b82ff003e 0x7fc166877e802f) (w 0x7e00b80150b6e 0x29ec3eb838b042d 0x8600b80150a16 0x1c52086c1e90315)) (q (w 0x843bf801f10fe 0x544ec85a3002e 0x1ab440487148223 0x1dfc00f8111087a) (w 0x22fa088c0170042 0x843bf81111076 0x5400b801f0e2a 0x5e1fa83dc802b)))) (q (q (q (w 0x7e16482cb07cd 0x3c17e82d50a0d 0xb0a010c439084e 0xb7c0f2811181fe) (w 0xd7413982751526 0x52e1df83ea825b 0x170200bc2f3002d 0xc3c1d241518f72)) (q (w 0xa2c005864f0c8e 0x76c15784791592 0x11442ca82b303aa 0x5de1fa8a3482bb) (w 0x1b5a0bcc0e10e6d 0x62623880150be6 0x11c400a85e50ddd 0x4644408af88337))) (q (q (w 0xabc0da879f0516 0x6f62c282530e6e 0x8841048ac7044d 0x76432941d78daa) (w 0xacc15784d50516 0x191c0eb8253037a 0x1fac56484790016 0x140cd84510896)) (q (w 0x3bc37286e90db2 0x2c042419b8312 0x2b240dec47708f2 0x1bbc37486d9000a) (w 0x11c400a85e510d6 0x66e0cd818901d2 0x192c26b823b0d2d 0x11e400586470cd2))))) (q (q (q (q (w 0x165422584511592 0x76616389ee83af 0x192c0cd81d70de2 0x2b244b984790016) (w 0x165438b844b08a2 0x542f9871b12ee 0x20c4b341d788e2 0x1bc20f4c6970e1a)) (q (w 0x75c38781e90806 0x103c0cd84d7000a 0x18dc323866908ee 0x112c23c800b0c96) (w 0x114456489730e36 0x542f9871712ee 0x15844a941d788e2 0x44c0cc81950d8a))) (q (q (w 0x31c34b825902da 0x19a433981d7046a 0x11e400586470c62 0x25cc2258ac908ee) (w 0x16144bb84510e36 0x17cc38b819b09ae 0x38c2ca8471002a 0x5b656684208227)) (q (w 0x183408b883507d5 0x44c351843d0122 0x135c2c2897708a2 0x542f987170336) (w 0xf7a089c59508e2 0x8620a5c3f50296 0x1c320cac0c50186 0x75e08b891f101e)))) (q (q (q (w 0x762005c00b08f1 0x29dc19787090b2a 0xfd457f86c883b3 0x2b2432581d90eaa) (w 0x3bc23b8413081e 0x1e5c53b832f0e12 0x1d541df877a83b3 0x7641be839d07ce)) (q (w 0x11e453b832f0e12 0x16540778477081e 0x1fac005818283b3 0x3bc56489750307) (w 0x17940ec41e98b2a 0x29dc0f48471002a 0x2fa0ecc19b0226 0x29dc089800502da))) (q (q (w 0x36c3cf41e983b2 0x1c3443481590496 0x100438481170d7e 0xc9407480bf0bfe) (w 0x1d5206dc9f9063e 0x24406d814b8296 0x179426b86b9087a 0x182c2ca83c707ce)) (q (w 0x44c238801503d2 0x1e5a06dc1d90336 0x3a456441e992ea 0x7a408980db03ff) (w 0x165423880150bca 0x27e41ce814a81b7 0x52e35c843d0122 0x17940a580e90015)))))) (q (q (q (q (q (w 0x36c0ec8471002a 0x36e22981130b2a 0x60e07784510305 0x1ccc3c181130336) (w 0x11c400a85e50f12 0x140de419b81b6 0x114439987830226 0x11c400a85e50f12)) (q (w 0x44c07480db0336 0x6f6228800a8337 0x1e2422881ff0335 0x44c23880150bca) (w 0x14742a640db81b6 0x1244122819d09be 0xf72089c50b09ba 0xbcc2748aff144a))) (q (q (w 0x1c641f7870f0f9a 0x36c2ca80050226 0x544bb84510be6 0x11441f7419b88e2) (w 0x19b20ecc977033b 0x76438c84a7025e 0x142c0cd8a4f0e1e 0x11dc20785f301b6)) (q (w 0x25dc22884790736 0x148a0cdc471002a 0x158c14f85cb037e 0x80604883e483ff) (w 0x142c3878a650e31 0x85e26984db0be6 0x11c4110c5f30029 0x191c33981fe8447)))) (q (q (q (w 0x25c0ec89bb060e 0x30c20d821d0de2 0x29dc239840f018a 0x155c2b589770e36) (w 0x7640ff40c3878e 0xe841ce86470ce6 0x29dc2ca83c70186 0x16541f589770e36)) (q (w 0x10c18583848187 0x172c0df832d1376 0xf8c16b829f0ac6 0xfbc0ff40c5877e) (w 0x3141d086470ce6 0xf1c1f182d715ca 0x31653b8595077e 0x1684089853f0979))) (q (q (w 0x124426e89770a8e 0x2a3c3ce83050e32 0x1a8c21e8091018a 0x542ca89770186) (w 0x6240cd80db08e2 0x30e22982230e36 0x1bc4351819510e1 0x1f1c08780970122)) (q (w 0x1c3c3e682f30f1a 0x144bb84510be6 0x66c06d8471002a 0x10f410040c38186) (w 0x1d5435c82f307ea 0x88c10b86d6818b 0x11c400a80c30992 0x4ec29240c381b6))))) (q (q (q (q (w 0xc2c3df8567096e 0x6dc2ad413b8f3a 0x1bbc1058291153e 0x6cc08784a68313) (w 0x60c09d80430f22 0x19cc48280010312 0x142c323864b0c3a 0x104c1ce8a7b03d2)) (q (w 0x114c05f89f9081e 0x36c1568a770b2a 0x104c23b413b8186 0x17943aa41898892) (w 0x114c3a78ac90306 0x11c400a813b0dba 0x289209dc0c314ee 0x2bfc00b8a4f09d2))) (q (q (w 0x60e1798477081e 0x36c09d819588a6 0x11c42f280148277 0x35402d83328337) (w 0x91404880f309ba 0x17fc35c869b0f22 0xffc3ce850b10fe 0xe8c1ce8acf078e)) (q (w 0x4ec53b80db000a 0x103c2ca81e91592 0x6ce23c80c308ee 0xa9c25a84b302a5) (w 0x44c2c4815d0e9a 0x12ec2a283e70dee 0x2b3c1e383ff15f6 0x1b7406286a7037a)))) (q (q (q (w 0x7a4207839b0366 0x1423b84791592 0x4ec53b80db0b2a 0x65422980c30336) (w 0xbcc516411381b6 0x30c07481128277 0x124417e84a48227 0x36a0a9c4c91152)) (q (w 0x36c28581530306 0x114c06180e90226 0x11d433388208187 0x20a427e86b90b2a) (w 0x36e06185f303f2 0x1e02089c08304a9 0x44c48241538cbe 0x29dc2fd83ef02a6))) (q (q (w 0xf433f415392ea 0x7e441483a302a6 0x125a0a9c4790be6 0x46410c821b0106) (w 0x1d2c27781de82bb 0x18dc127815c8307 0x112c32586470fda 0x6560a1883282bb)) (q (w 0xa4c0c1815d0c2e 0x103c0a981370362 0x1400584771592 0x17cc48c82a514ee) (w 0x1ea20a9c59512ea 0x54c06e82c3050e 0x17cc2388a2101b6 0x4da06dc0c303f2))))))) (q (q (q (q (q (q (w 0x2ae420786f7032a 0xf43428a9308ee 0x17cc0fc882901b6 0x36e06184711442) (w 0x37409681f71525 0x54e1f78718825b 0x36c06187210166 0x44c482864a82bb)) (q (w 0xa1c01b878903d2 0x16540c48253055e 0x2b242c4820f08e2 0xda089c479073a) (w 0xde23885ab1302 0x1ae402881450fa9 0x30c01b869b0f22 0x36c53b811307de))) (q (q (w 0x11e41d1820f02ba 0x1e8201bc477081e 0x1441f7879109ca 0xdc2f2869b03f6) (w 0x3a423c83a30186 0xe0c131403782ba 0x44e2d580810b82 0x44c0a2c1550e11)) (q (w 0x60e1e383ea8227 0x44e20784710225 0x2fc08985e50289 0x36c061815d006e) (w 0x44e32f8152806f 0x220c41689470499 0x29dc225864712ea 0x2b24005859512ea)))) (q (q (q (w 0x11e423b8ac9010a 0x16544ba8a770016 0x1401b811301d2 0x207a01bc0db0186) (w 0x1439089770f9a 0x154277816a810b 0x15c362874f021e 0x179403b405794ee)) (q (w 0x1e2a03bc4710f12 0xfa20a2c79706b6 0x15c0a28ad106fa 0x30c144879f00ee) (w 0x2b2423c820f14ee 0x1cdc0da81d10312 0x94c15782870b2a 0x15e06d8037010a))) (q (q (w 0x255c4c7811b12cd 0x46e24684570c3e 0x1dc2f280810ec1 0x18e408d40778f12) (w 0x60c34e86570cb2 0x162453b8595000a 0x46e23c8ac908ee 0x2be408c81931101)) (q (w 0x514172817d0566 0x1624143828d0512 0x2b3a08cc6510cae 0x9244cd81e90296) (w 0x1434e8119055e 0x2b2423c8a770b2a 0x11dc20780770236 0x36c0428057041e))))) (q (q (q (q (w 0x3a42ca8183006e 0x15e06d8037010a 0x1de38485e50955 0x25c0aa85e504d9) (w 0x11c423b840f00ee 0x30c042805701d2 0x224a02bc03701b6 0xf9c3d8849d078e)) (q (w 0x1c6418282d7091a 0x13bc35d833d067e 0x1c5c38787cd00aa 0x11e41cd8ac914ee) (w 0xa4457d816c80ef 0x29dc1498077151a 0x11dc005859512ea 0x9e203bc5891592))) (q (q (w 0x1542778085812e 0x2b4208cc70f0de2 0xa444178afb128e 0x46408dc9750526) (w 0x2c23c8ac900ee 0x36c53b80c3000a 0x15e2ca8057006e 0x1c3c55b80950cd9)) (q (w 0x15c06e80e900ef 0xde06d80c3006e 0x1c6202bc5f31495 0x36e24a86c7056e) (w 0xabc10c81b503b9 0x46612987370106 0x24120a2c3190e01 0xfbc06d81450232)))) (q (q (q (w 0x7a41a3864b0c4e 0x103c209805714f6 0x2b241cd839d0746 0x5342ca847908ee) (w 0x142c275831d14ee 0x17cc09640db875e 0x30c07180da8233 0x44c36340db806e)) (q (w 0x7a40c1816c8227 0x2b241ce840f14f6 0x1654002847908ee 0x20a408c412d94ee) (w 0x44a08cc5f303f2 0x125408c86a3087a 0x30c01b80db025a 0x36c01b812d01d2))) (q (q (w 0x1f341798a5081b7 0x13ac28580570e1e 0xcfa089c0050736 0xbcc1fa805509da) (w 0x11cc353839b0233 0x692096c40f087a 0x4641d9881d0752 0x1a9c33f82f307ea)) (q (w 0x52e04a8660828b 0x103c5468a7b0ea9 0x11e41cd811908ee 0x44c0a58a9b0dee) (w 0x36c23c839b0232 0x46a0a5c0c3006e 0x165453d80c50016 0x103c564847914ee)))))) (q (q (q (q (q (w 0x44c0a5800b88ee 0x36c01b80c308f2 0x1a2c02c8660818b 0x24413a813b01aa) (w 0x38c09680e7028a 0x31407480dd00ee 0xde061803701b6 0x1de37b85591535)) (q (w 0x25404880e30021 0xdc2062c0dd156e 0x36e45f840f0492 0xda073c4391279) (w 0x17cc3f8403788a6 0x29ea089c26f0c56 0x36e2d5850b01b6 0x46e38c84cb0e2d))) (q (q (w 0x4b638b84d50e1d 0x15408c84f70675 0x152a08cc2f307ea 0xd7430d81a100c2) (w 0x7e42f984fd0286 0x5d408d8055104e 0x18606180370992 0xe342ee84390779)) (q (w 0x17cc02b803d0a96 0x1c3a02bc50b03f2 0x46402b871909a2 0x1324061847100c2) (w 0x8e425d4061806e 0x7e4096411b878e 0x51c264846d13c6 0x2bfc40e80e6825b)))) (q (q (q (w 0x20cc299866d130a 0x4b41fa805501a6 0x30c0308037028e 0x39e16784a481a7) (w 0x4b6285849109ea 0x1324061806101a6 0x179405e4061806e 0x170429681c2817b)) (q (w 0x2f4124825308d2 0xcfa05ec5ab0bca 0x103c1cd8aff059e 0x2ec228847708f2) (w 0x132423880c1017a 0x31402a83f500c2 0x214061803702ea 0x5d426480c300aa))) (q (q (w 0x68c3984085806e 0x10f411f838b0042 0x167c2f28a7b0fae 0x13443aa40218a16) (w 0x2a3438040bd8f22 0x1fac08d8ad28183 0x1d3c12982b3128e 0x6f406084d100ee)) (q (w 0x114453b859501de 0xc0c5674077817a 0x11dc23c8ac90646 0x1e2c0748451037a) (w 0x18401b800509a2 0x3a400540c194ee 0x114400280770182 0xa940428021017a))))) (q (q (q (q (w 0xdc23880c300c2 0x170c03d87048017 0x2a03bc577158a 0x21401b84c90232) (w 0x49c0bd400b8186 0x132406180850016 0x9ec488400b806e 0x10f408240858992)) (q (w 0x11b404a8aff156e 0x1324238808500a6 0x51c03082a5006e 0x4b4061800b0166) (w 0xdc26480c30016 0x1fbc14b87e28017 0x1b5c1e28716806f 0x55c24f85e9101a))) (q (q (w 0x55c00a80539232 0x25c35e40618016 0xb8422f814e810b 0x1de43978749044a) (w 0x45c2e883670216 0x173205ec8ad0b12 0x168c0be828f0a42 0x1ab43e18a370cc6)) (q (w 0x924129824b04a2 0xd9c05e831d03ae 0x22b408586790ba2 0x1de4002848d022e) (w 0x2f62ca85890016 0x1c643f846300e1 0x55c20580c18e92 0x1f1a061c00b002a)))) (q (q (q (w 0x94c10c807b0f8a 0x43c03b843d0d5a 0xbcc274878d094a 0x1dd428580c3063a) (w 0x1b8c00286fd017a 0x2c00a81570816 0x16e443088e680ef 0x30c1048097150e)) (q (w 0x1ddc00a880700ee 0x2843d240778016 0x127c029807b8a16 0x2c2f8842f07e6) (w 0x1e9205ec8a900ee 0x2a1c4eb85d90946 0x17c4217809707e6 0x1dc05e80c38412))) (q (q (w 0x1bbc06c899a817b 0x10bc36a87f3018b 0x127c07b82a50be2 0x1a1410f869281a7) (w 0x254180411b8be2 0x282c4be81510a22 0x46c0ed82b30492 0xfcc2f8842f01a6)) (q (w 0x1ec24f810101ba 0x17c421783f3093e 0x30c4548077017a 0x200c029407b80ee) (w 0x1f62029c0770016 0x2f628582f309d2 0xedc05e80c300a5 0x1dc2f8807b07e2)))))))) (q (q (q (q (q (q (w 0x17c421780c480a7 0x17c400487fb0daa 0x25f2061c2a5085e 0x76c15982490142) (w 0x3742f881010236 0x10bc2f880090186 0x2f440180530baa 0x17c403d83f1076e)) (q (w 0x254512405380ee 0x55c0b280b480ef 0x14c03dc00b0e2a 0x55c08f85308143) (w 0xd2420a40b58016 0x2c0ab80b50d96 0x2d621785410bd2 0x842050c0a100a6))) (q (q (w 0x2f600582a5119a 0x2c05e84ad0815 0x94c56140bd8b2a 0x14c05e80a08187) (w 0x17c41c88530817b 0x17c421787f8818b 0x34e050849f01ba 0x31208dc5110d95)) (q (w 0x284152805301a6 0x10bc2ee40a1817a 0xeb42358948817b 0x13ac05e87150efe) (w 0x1dfa069c40b0a16 0x34c152820f0042 0x462010c40b017a 0xbf44eb40d389da)))) (q (q (q (w 0xbf4308411987e6 0x4661f98119012a 0x284029800b0041 0x34c27580568043) (w 0x284029800b0e2a 0x2840ab80bc80af 0x15e02b800b00a6 0x14c00580d30181)) (q (w 0x8602b80210142 0x8402bc5f10179 0x7aa010c0530142 0x8424a86fd012e) (w 0x15c00580530142 0x274a010c0530142 0x15c3bb40bd8236 0x8402980a10016))) (q (q (w 0x2c11087148043 0x15e14b824680a7 0x52029c07b00a5 0x1a8203dc00b07a2) (w 0x2c03d80a18b8e 0x151419840c18042 0x1ec029800b0182 0x1ec059877e80f7)) (q (w 0x28403dc0210016 0x1ea050c00b0042 0x14e0508053031e 0x284029809d0d59) (w 0x36412040538016 0x10bc3ed85e70b8e 0x5cc010805307da 0x18415280210016))))) (q (q (q (q (w 0x18405a805280c3 0x14c2e380c480f7 0x84005809d8d42 0x18603d8061054a) (w 0x2f203dc0530baa 0x286217863f085e 0x1b2c4eb82fb0695 0x1ec030805307e6)) (q (w 0x1840428061012e 0x17a404e406180a6 0x1ca402980210016 0x1ca402980a100c2) (w 0xb44474406180c2 0x17c400486bd0156 0x1842178aff07e2 0x160a029c02100a6))) (q (q (w 0x168410485b505a6 0x14c2488a610ede 0x5600a80c10042 0x5427084f50cf5) (w 0x2e01080530016 0x2e005811900a5 0xd140f0887302c1 0x1440798059024a)) (q (w 0x12f4425818a802b 0x15dc2d885b30f2a 0x17b429385751606 0x45c4ab4021853a) (w 0xb743e040538f06 0x1ee078887680c3 0x1de1f2807707b9 0x258c1bf856707cd)))) (q (q (q (w 0x2761db848e810b 0x1daa050c4250f79 0x27543b48a2712d6 0x1dca055c5bd0a0a) (w 0x170412480ab1106 0x1d1c3b484d505ba 0x16b452489d50e26 0x14212848301ba)) (q (w 0x1d92050c0a10b0e 0x1d5c2ca81ab095a 0x11fc524809d0e22 0x1c4a04ec0a1084a) (w 0x1c42050c7110016 0x2741f980ab8dd6 0x2d6022868c8167 0x1d5c059803f0cd5))) (q (q (w 0x27421285ad07e6 0x2ce0758a88807f 0x2f637c80050df5 0x1dca060c2dd12d5) (w 0x1454e40c58b22 0x101c22140d39352 0x28e206cc3e507c2 0xc38940eb8b02)) (q (w 0x1462050c0a101e3 0x24c41f44119841a 0x134236411b8db6 0x1d6208fc14702ce) (w 0x2f2093c0050016 0xc5205ec6fb0016 0x129a096c40f07b6 0xfec547413b8a16)))))) (q (q (q (q (w 0x3943444145878e 0x16ac2f288be8297 0x54607689b6829f 0x54e25c8313096d) (w 0x12620aac43107c9 0x55e2b3840f1026 0x2720aac3f302a9 0x2541f0409d8bce)) (q (w 0x163c043881882bb 0x43c272811e82cb 0x5ee002879a82e7 0x60e2c5833907a5) (w 0x9820c7c0350399 0x11f40c7419b83ca 0x3a013c095004e 0xb620d0c43b0852))) (q (q (w 0x64c15941a3885a 0x102405c41938332 0xa0406a40b981aa 0x2c3cd40d181a2) (w 0x6663b2877301ab 0x5520aec2f502b9 0x39451e41558122 0x6ae2f58968834b)) (q (w 0x110a0d8c5150729 0x28fa0d9c34906a6 0x10d402e41b785f2 0x40408e405d869a) (w 0xea419b806c823b 0x2f4383406d809e 0x6f652c8486817b 0x104208cc1190579)))) (w 0x1b4a0cdc3210336 0xc420dfc1e706ba 0x17020e1c5f306ba 0xe6c5c30a72)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,16979255381),(3,77075994671426125643939976),(4,9445746396616023679136),(5,16980287575),(6,1148557009710751933),(7,119860593524869),(8,10470064156),(10,815244451823886469),(11,1031445275242807497),(13,8818295833249102749797),(14,9445881521099734040775),(15,64877494984771),(16,1148553160480841921),(17,515044718053547161499015979150),(19,9482639882564419231877),(23,108313439240333),(25,70126147164364328548991125),(27,8560329687829369372808),(29,35667148993257142550298631),(30,16980123793),(31,9445872500154973249620),(32,3837314620635906121735),(35,1148545463831855273),(36,69826371108951),(41,8412237773999182356521),(43,1126006022332702874),(46,8301958159064376705157),(48,3837377684775725768740),(49,436900846606229533),(50,896281203543040082),(54,65289632116567778966773893),(56,572013783363952705),(57,1013406682913554568),(59,574473397349129672136303476904),(60,1135025866843357341),(61,436884902009708561),(63,1153045213155238048),(64,1153061709319733421),(66,35667149065317488052002886),(68,98967322140813),(69,3099179116718851145732),(70,972865490979455109),(76,99517413433477),(77,66498779238544706290983045),(78,9408979012007554146520),(80,139101106667584),(85,1139534415010627648),(87,8818075149170713075782),(88,68010047270111171421732997),(89,292763115588919313),(90,7822068051783578886153),(92,56826376431345253609537676),(93,1144040764491153513),(94,1474612),(95,53332488675393),(96,35062833733975160203681865),(97,35738289086493),(98,17046626390),(100,633901772789241148365995319316),(104,5111711971772587458231506138464396),(105,1139530566720929996),(106,139652271947863),(107,140754602934444),(108,623989487615682896509439017108),(109,633902378470212595669413666848),(115,1062977070778040452),(117,972894631259168916),(120,105560096284736),(126,15101075613),(131,114905475432480),(132,1153061709319610556),(133,463926292795170823),(134,102266461061265),(136,1153027620231053457),(137,139101174407337),(138,727940178934488086356751859717),(140,1153027620231151795),(141,633902378359595112902865641542),(142,1153045214430691473),(143,127558852354212),(147,139103254085719),(149,56631157776469),(150,66801121486530832663060574),(152,626467786025566774630070681732),(155,1153060607593291950),(157,139103724937380),(158,3726625148993387438100),(159,1153048512093036720),(160,1324114368627269641),(162,51133398310982),(165,79173696102433),(167,140204712960188),(168,436900845800628241),(169,6612357717889013334045957464637512),(170,123709353918621),(171,5192923313018499665892159938781252),(173,572010485164728400),(174,972894631594893445),(175,91816603738213),(177,105015844151468),(178,4280027468456700321821),(182,262471399174598936929398964252),(183,860257355735769179),(184,3837251565841264443409),(185,15503532069),(186,126459139653737),(187,1031441426750709908),(188,35737685065757),(189,139646433157205),(190,1751958533056086060),(193,31435797966661147733557284),(195,2251609936497483573855380341899308),(196,436899197472735261),(197,12483674284),(199,990910679572848773),(201,59927746158624),(202,110513872036009),(204,17046683732),(205,1153027618217631889),(206,572013784035156041),(208,995412629462950021),(209,9445746394417000456352),(210,35738288988177),(212,123708548628649),(213,9408884439714115485872),(214,8744747577974843482260),(216,9445777913566272553133),(217,1135030266232430748),(219,8449622214436684669076),(221,292758717542432797),(222,633902377437149884405962490016),(223,1153060608197271729),(225,1139536613296578734),(226,9445881514501724569791),(227,633899657538392573543294845096),(228,13825794191),(229,1153051262549614759),(230,1139548160719028412),(235,2109620688057955812204622354128902),(248,106115355779217),(259,140204712902837),(268,32988905898004),(282,572022030170824763),(283,9335065917328211648672),(290,9335092958717722132648),(304,106115557081245),(306,103915996954781),(329,69826907979835),(341,9445872504002122948784),(342,436891499951816733),(346,436895898468458528),(351,138553096519884),(352,9445602264933595562144),(359,1613956),(360,1630340),(361,1728644),(362,1859716),(367,12953575596),(370,14905446628856040955950),(371,11953868503918762827780),(372,139100905914525),(373,11953940565911115702276),(379,8560320698774204096645),(382,15369674949),(390,77380550686333686760734924),(392,1153060608197337276),(396,127008962576553),(397,15436726471),(417,1153061709118496958),(418,99517480599709),(419,15053020595190753755202),(421,1679492),(423,436884902143926289),(424,1695876),(426,436895897461628957),(427,1794180),(428,35062686155517870314504269),(429,140204712976574),(430,139101174472878),(431,122105418783588687511167017),(432,69825498636373),(433,633901768398830479986183807017),(434,1044945626079764644),(436,139100905971886),(437,1108012517094449353),(442,106115020243101),(448,35667591764660558150385714),(449,1153061709319479477),(451,53331616145440),(453,1153061709319626941),(484,1013427027099844741),(500,6308945990),(503,56631157776457),(518,4058752127208505663561),(523,8744499848655498158178),(526,125907840344228),(527,959366238379032733),(533,9335183040059004477612),(543,3837359656632179826705),(550,53332421550112),(554,12147925076),(555,35667149065323536439697440),(557,21103969179241865334269320676608843820),(558,9335065932723455115348),(560,88519209394236),(581,633901773380081959710890524832),(585,15436906723),(591,139103322153120),(595,129757876101284),(600,2353017036080757977688354706538532),(608,9445795938959898312873),(610,126459138875433),(633,77077322904565522776719508),(636,8560325196876273451144),(639,1139534415548457120),(640,8523409190730717511876),(641,8523143429418864328791),(644,139103322054813),(651,140204712632477),(652,12953534641),(653,1135037413527748780),(658,1648386740299874350),(669,292763115857379348),(670,140200686035104),(674,16980025501),(682,1148557006153965749),(686,1071984270166614182),(690,9445881521098727366875),(697,633902376145346312360340152390),(698,140203236270257),(710,117110606307506),(711,382841706011574301),(715,1139534413736353968),(723,140203236565190),(724,32040297616812779986280454),(744,4280131070491999150116),(745,140750441676957),(751,1153061708313116862),(752,17248821312),(765,8032148671856153285989410246230045),(766,436900846605959197),(769,454910297112125460),(771,1842008532686258180),(772,3984965149814021595204),(777,16980123805),(780,3252519),(784,1783483730447679532),(785,1819512527466643500),(788,633902075611559374769184178350),(793,2150158270771006118239079124811820),(795,3252549),(800,9372022476213258363054),(802,3318087),(803,14942340130748496445506),(804,9371756723147742289941),(805,14610298737421724516418),(814,125909182521477),(818,14228160596),(824,2064516),(827,1081430),(829,15033466976),(848,9372085527155850346583),(858,16980123808),(863,3984965149812410720297),(864,3984965149811403989012),(865,9408969986663605567636),(866,59380540940324),(870,1153060607593193646),(877,495453140528324678),(885,16980385985),(890,35062686146492527439945764),(897,9445881522749001294014),(902,3837377668281373466665),(918,8449581680390435315848),(922,13355376725),(923,292763116058705949),(927,9445804950009323200717),(929,140204713025767),(936,1153061709319880876),(944,17114325164),(951,15369412741),(962,1148557009711014095),(970,127558852821167),(972,1783483730917580844),(974,463922444504809545),(975,490934144717955118),(977,69823350833169),(981,7969952822025367494789),(983,1153060609405583580),(985,1148557008368713915),(986,990910679573217461),(987,3800484189480675614761),(994,119303454752840),(996,1139536614974365892),(999,8707894651363880632489),(1000,65289853518020809763569696),(1003,1153061709319864508),(1007,81919253839900),(1010,1153045214430568608),(1012,1153060608197492924),(1014,262470492037476332793191841836),(1016,1153027620231151785),(1019,1153060609606778941),(1023,9445881522749001416894),(1024,12617949332),(1026,1153060606586618013),(1029,140204712976565),(1032,4280113056093489889316),(1034,572022030372397118),(1035,544758907138607916221928480809),(1037,9445872513899069612189),(1044,1153060605781213341),(1045,1153045214564786336),(1046,69823350833184),(1048,9445881522749001547998),(1056,3837377660034230853670),(1058,69826371108929),(1059,3726683695789549985833),(1060,77078356097894928780697781),(1062,1153052362061512877),(1064,140204578291884),(1065,97311141625888),(1067,114905475416096),(1069,12617949348),(1072,99517749108884),(1074,9445881522749001547966),(1075,8560320698775009263749),(1076,3726571094801937383432),(1081,53199193175658590463164552),(1084,76169411045732989051043988),(1086,572024230804963393),(1087,69827176357953),(1089,69823350931488),(1096,1026924081684324520),(1100,972877037261029509),(1101,9445881511201511907504),(1104,9445746397715736682656),(1105,9076834016644946075816),(1106,972888031169323141),(1109,633901771608996313068376571972),(1110,463926291520200745),(1111,127006345150639),(1113,56630687973449),(1116,140200686010534),(1118,126457259827241),(1119,1153060609606852796),(1123,972894631594852533),(1124,8523538517),(1126,8523538497),(1130,9445881521095975518376),(1131,9298023808193663434908),(1132,1031423832416747653),(1133,135255970693295),(1134,1153061709319389359),(1139,7859218307238809895077),(1144,7969952822021810364549),(1148,125355601207437),(1149,571992890360987677),(1150,15302557813),(1151,157908300264026684373581145366796356141092),(1154,119990241451739539671891972),(1157,1044953874295750788),(1159,99517144924293),(1161,1026937276695650388),(1163,990910679572709508),(1165,138553767559273),(1167,454896551270432809),(1170,553998283530739753),(1171,103366241173637),(1174,56826191711672146827321412),(1175,77380587534779238151790760),(1183,1144034165945630846),(1187,572022030170726447),(1189,633896634412110201894426558526),(1190,4021795574921199894572),(1197,14942227534160608165904),(1198,35667149065325183559393312),(1202,139101174407316),(1205,4280131071041889673284),(1207,139101174407332),(1211,17248010304),(1213,1153061707843354814),(1217,3837359659931050491912),(1218,1613989),(1228,53332622876701),(1229,140204712886460),(1231,76471494859125663271723153),(1232,12064648055249806393410),(1235,140204712566957),(1236,119860593524822),(1241,121502545199136),(1246,574473094970082798742581878982),(1249,1153061709319676109),(1252,69825498619933),(1254,15436865735),(1255,972888032578633861),(1258,1139548160047980764),(1260,1153060609606852828),(1262,995348850271715360),(1266,972877036052947077),(1272,8412530547011919970436),(1276,53332153073729),(1278,74355948470745069173530697),(1280,1153052362329686097),(1281,4021795574921199894565),(1283,972894628238917765),(1284,117110136447109),(1293,53332488675357),(1294,1013430876733325493),(1295,8117540287063193264261),(1296,1008923427472842921),(1301,69823350775825),(1303,119859720757403),(1312,53330676531248),(1315,56631359103049),(1319,1031445275242733749),(1321,972891882211803305),(1322,9445804952206936891567),(1325,7969930299079227113605),(1326,9445746397715736690881),(1327,17046446175),(1329,139644487041056),(1332,436884902144081949),(1333,69825498456124),(1334,8560262140434176311432),(1336,8560302678878136598664),(1339,67),(1340,1139536614907412668),(1341,140204712960220),(1342,6161744002556537618502),(1345,1148557009039925468),(1347,117110136520868),(1350,69823350874141),(1352,139102516682933),(1353,85771571437601),(1356,53330676514864),(1358,981901280825409620),(1359,69823350833181),(1362,127006345150630),(1372,53332622778385),(1379,103912372183072),(1380,53332622811168),(1387,1026913079789002789),(1388,1135017066924613713),(1390,1071984268623061157),(1391,1008926177124515936),(1395,9445872504003733618864),(1397,633901773380077451713015414940),(1399,1153060608667254963),(1400,17047535735),(1407,120960574890117),(1408,66498890031625530464845957),(1409,9445881521099197178046),(1414,9076834016644946051240),(1415,3837377660034230853640),(1416,15089914069593136472110),(1417,8781690634855623934039),(1421,9408911464061128679632),(1422,71335183677961894102401192),(1425,3394583752918373408805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fa0ecc4591089 0x13c16941bf8be6 0x77e1248a6a83bb 0xaea04ac09511e1) (w 0x17b44bd41e184c2 0x7a62f289c283cb 0x8c207dc0fb0901 0x7ae2cf85e30af6)) (q (w 0x58a042c37d0109 0x5840b1c23d033e 0x3162ca80c4833f 0x1aa200cc01905cd) (w 0x5f20fbc7590a12 0x23620bec28d0512 0xce09782f70066 0x1244019850b01cd))) (q (q (w 0xce3b786710412 0x39e2548867059d 0x39c097850b0ce1 0x261425280330922) (w 0x1374019849101ce 0x1b7c00286e08067 0x226044837881cf 0xcea097c2dd0c11)) (q (w 0x7fe16882cf09c6 0x1172100c2ed14d9 0x119404e420b885e 0x8362f98310813b) (w 0xe2a09bc5f3026d 0x162c06042118bca 0x862cf80208183 0xd62013c3f3004d)))) (q (q (q (w 0x15bc21542178b16 0x8862748848843f 0x212111c5f10915 0xb740c140858b36) (w 0x7e00f89048307 0x1e3a112c5990a05 0x1e1a115c75309a2 0x6aa11cc78f0996)) (q (w 0xbc06841ab876e 0xc264811e805f 0xfdc02a81fe81a3 0x1072068c0d10252) (w 0x20aa044c50d0112 0x169a094c5f70206 0x7fe49f800f05a2 0x2c6a11dc64907a9))) (q (q (w 0x103c21a823b0a4e 0x7fc177850d0112 0x161c01985a106d6 0xedc00184c90782) (w 0xce46480d10922 0x2262f585b10ac9 0x1446480330f36 0x4a420287e48067)) (q (w 0x294a068c5f70206 0xfdc32e86ed059e 0xc1db878f09a6 0x6a2019c033000a) (w 0x135c37641a98e6a 0x140d481ff8f0e 0x12fa019c0330006 0x16742bb88510382))))) (q (q (q (q (w 0x1a9c26886b08353 0x8ee01983188383 0x8ec3a984db0dd9 0x246c00180050066) (w 0x8ac0198003000a 0xce00180050066 0x1d6a11dc17f11ad 0x8fe3b4823d800a)) (q (w 0x1c4a120c3a10569 0x1d72123c7110066 0x9363b580050016 0x93e376800b0dbd) (w 0xfcc3b180330ee1 0x96626c8b0e84ab 0x1e6c01983610ef9 0x47c1b2822a84c7))) (q (q (w 0x48c338411f8992 0x4ac3c7411f823e 0x1df4229811f008e 0x98c00184c90066) (w 0x1e3c03285a6808f 0x11c37681ff09a6 0xf042ca800304c6 0x19c2023c0330efa)) (q (w 0x16043e84065921e 0x29c22980dd0b1a 0x40c3be80470ec6 0x1d8c3d58670823f) (w 0x138c18d4123808e 0x239c09683e48257 0x9ac09185810452 0x29c22980a5023e)))) (q (q (q (w 0x1df4023876300ca 0x27743da411f8206 0x47c56c83eb077e 0x3fc3be84530b2a) (w 0x1d8c06e8103014e 0x2264338411f808e 0x2262091c11f0412 0x17ea096c0950b02)) (q (w 0x114c071879b003e 0x1ac1c781c91172 0x1cf43c981f100ea 0x1e3a035c0130b2a) (w 0x14f43cd4075948e 0x2b64076847908a2 0x97c016806b0d32 0x1adc10482270452))) (q (q (w 0x1df40548753023e 0xb6338812304aa 0xb41fa89cf0ce1 0xb60238763023e) (w 0x1ae1e584231439 0xf9417d806513e1 0x25c21680eb036e 0x63c33840eb87e6)) (q (w 0x28742c083f3150e 0x9c46a40ed8efa 0x8243388879150e 0x3b421880970d86) (w 0x13cc0de40278efa 0x119c01381030bde 0x3ac15f83f3012e 0x19c2013c77d00d6)))))) (q (q (q (q (q (w 0x1ae04b80ad025a 0x1a62075c77d07e6 0x40c080871f1456 0x1bb4013879b01d6) (w 0x9e04b80650efa 0x1a41b6885300dd 0x41411d80d90e3e 0x63c06681b3005a)) (q (w 0x2a1c4c2824911f2 0x8243b789270ee2 0x11c404b80650ce2 0x1ac05280dd004e) (w 0x8240ef858c80d3 0x1ae3cd80270e3e 0x1ac3b088af00e9 0x1d4c0138375083e))) (q (q (w 0x2184034877107ea 0x1882035c0970412 0x7542298013003e 0xabc1598671051a) (w 0x1c7c376823301de 0x1adc01680650506 0x1634430824900d6 0x1d4c3b885950412)) (q (w 0x25c013806907ea 0x11c3b840138f26 0x4e00980278ec6 0xb62c284cb12d5) (w 0x1ad4032c0dd14c5 0xde0a3803680d3 0x2c32035c3071305 0x7d4086406f91b6)))) (q (q (q (w 0x2561df809480eb 0x82066c39d08f1 0x17cc16040d989ba 0x3b621880fa81d7) (w 0x146207dc9990d55 0x8dc082c1bf1122 0x436081826f0b2e 0x4160fc826f0209)) (q (w 0x4343b380650589 0x9bc08282bd0aaa 0x1fa449740658be6 0x47c2078064823f) (w 0x1d5a032c26f0be6 0x297c0328a210bfa 0xb14355855501ba 0x4143b38829057a))) (q (q (w 0x19613785f3021a 0x61a086c76f0ced 0xa4c56484790322 0x220c0ec8947102a) (w 0x48e14880e90562 0x153a0c3c4671141 0x14b41d585df02c6 0x109421989a908ce)) (q (w 0x16ac4ea850b117e 0x6ce1ad876a8323 0x6de21284331351 0x2f201fc465007d) (w 0x119c4d441bd84de 0x10643b141bf88ca 0x766005823c83ab 0x1d1a0efc2430315))))) (q (q (q (q (w 0x29409641f18016 0x82454340a98152 0x9bc08282c4825b 0x154c320854a83eb) (w 0x46608c81c683ff 0x71e2ca85930ed5 0x2c20f9c1f30361 0xfdc0278a710256)) (q (w 0x29c2058c2f10692 0xf9418d802509c6 0xedc00784231602 0x1402012c2f507e2) (w 0x2734094412b862e 0xfc417a80250256 0xedc1f882f514b6 0x122407e8444804b))) (q (q (w 0xedc2fb80d10206 0xcc3b240d18dd6 0xfdc06840fd8ee6 0x1aa2012c0b1004a) (w 0x2a72058c6ab0066 0x19c2068c9a90066 0x18a2012c0250dd6 0xb7c14d85190a2a)) (q (w 0x1d72094c349052e 0x1d4a095c76b0066 0x1d1a012c6eb004a 0x8ce35384191436) (w 0x8cc07a86b50ea5 0x33a119c0250e92 0x33e13880b98172 0x8cc3a281f10ea5)))) (q (q (q (w 0x44c137811e83e3 0x4c05e411f8be6 0x6c427181288027 0x2baa094c29d0762) (w 0x4cc28981291522 0x249c10682bd0196 0x25940fa8105023e 0x17cc089826f12de)) (q (w 0x9405e82090026 0xfd41f040cb83e2 0xc609a8031006a 0xbd401580a707c1) (w 0xac07f805e8057 0xb7c0948031035e 0x1ad42bc82970a32 0x10f42df829b0386))) (q (q (w 0x17cc16f85130b8a 0xac4148aea8057 0x144c14b85190252 0x83c01285f305be) (w 0xda015c1f10196 0xac27781ff00aa 0x7c416f85190a26 0xd7414d82970be6)) (q (w 0x49c3b3402b8536 0x4dc2048a2e8063 0x46428c856f00ae 0xac3f886b5057a) (w 0x10643ab40358be6 0xc141f480690d56 0x171452f8543137a 0xd34204803115fe))))))) (q (q (q (q (q (q (w 0x2dc05380a51216 0x3d415e851900ae 0x138c2f9820d0d6a 0x154c42b8ade806f) (w 0x144c0f9840f01ba 0x4dc1b5851901d6 0x15dc2d785ad043e 0xd427185a1006e)) (q (w 0x7c42f9802b004a 0x15441dc8066806b 0x14ac0a4813f039e 0x79c15e403789c6) (w 0xd601585f3006a 0xde0f385f3006d 0x1b843b48ad70ba1 0x1b1408b80e680af))) (q (q (w 0x93402b800b03b2 0x15e1ae80370b12 0x17e01881070a9d 0x172a033c1d90ed1) (w 0x1a63b986e1124a 0x2c00280490ec9 0x17c28e806700d2 0x1ad406e803114be)) (q (w 0xdc57880570a0a 0xac2f981f1004a 0xd41ae81e70492 0x15fc03740258196) (w 0x91458e854b0ae2 0x7c401284e90a16 0xac2f980cb041e 0xd41ae81e704e6)))) (q (q (q (w 0x7c401a835d032a 0x20441b38018804b 0x10dc2e240198d8a 0x1aa400286aa8057) (w 0xde14d88ae806b 0x2f2023c005008d 0x3c1694049925a 0x1c44002871280af)) (q (w 0x1a617a84f880bf 0x1be2c884590245 0x1de1fa82f300ed 0x176a052c4e30355) (w 0x33205bc52f14aa 0x23c05e40cb889e 0x14ec319821c811f 0x33615782b3036a))) (q (q (w 0x39e3c9800b0ebd 0x2f2075c2770179 0x8a405e41058242 0x26604c80bc820f) (w 0x2f2089c2270179 0x8b405e4097812e 0x24e04980bc823f 0x2f204fc09f0179)) (q (w 0x82405e4121824a 0x496107827e8247 0x2f2093c2670179 0x99405e412990b6) (w 0x4d646380bc8267 0x2f209bc8ab0179 0xda405e419590c2 0x6be1c180bc8357))))) (q (q (q (q (w 0x2f20d8c2070179 0x200405e41b5934e 0x73e40d80bc8387 0x2f20ecca4f0179) (w 0x2a1c05e41e788aa 0x7ce4f280bc83e3 0x2f20faca090179 0x151405e41ff8ede)) (q (w 0x8261a280bc840f 0x2f2098c20f0261 0x88405e420d9016 0x87e10786a0843b) (w 0x2f2110c6cd0179 0x83c0174015802a 0x43608680bc805f 0x2f2096c12d0179))) (q (q (w 0x2a405e406580ca 0x1de10780768153 0x47a05ec6eb004d 0x23f4408420f8126) (w 0x60406742278eb6 0x70e04b81c2819f 0x94c355802b0ee1 0x58c2a5402b8492)) (q (w 0x384355422990ca 0x8ce072868e845b 0x1dc2032c0650ee1 0x1dc211bc29d06b6) (w 0x8ee389859f001a 0x8ec08cc7f10231 0x17b414e859f046e 0x2440bb42378e26)))) (q (q (q (w 0x7741fa872c82ef 0xdb41d380568477 0x90e1e5823b047b 0x1de12184e900ed) (w 0xcec1b7838900ad 0xfd417984ed0f9e 0x8ec0ee83cb0afa 0x8f40ec407780ee)) (q (w 0x1de1e5823b00ee 0x4c20ecc2d10669 0xb5419d844300aa 0xdb41db82d106ae) (w 0x5c0ae84e903b2 0xfd403b813502ee 0x10bc018401785e6 0x15e1e5805680ef))) (q (q (w 0x1212098c047049d 0x14940a941358be2 0x5de591818282bb 0xf5c0c1c3c31299) (w 0x15b41ff894c83b3 0x76410a818307a6 0x1b820c1c1970b16 0x55c09b41318262)) (q (w 0x245a024c2dd0092 0x25e0968097031e 0x2b72096c19f0461 0x30209bc4e30772) (w 0x18bc12d4157899a 0x65e0ea86b6831f 0x67e3b280050ee5 0x75634680050d1d)))))) (q (q (q (q (q (w 0x128412681730261 0xb740b9c1570d7e 0x1624285876909aa 0xa9411b41d98a0a) (w 0x856563877283bb 0x266c0f482111351 0x17c421783cd007e 0x27642d1887c807f)) (q (w 0x17c40c880c50ee6 0x8b2108c6eb0e26 0x1c4c108822d886e 0x20b2108c4470dd6) (w 0x220c389423b83a2 0x17c40c887730dd6 0x84409a423d8492 0x8ca09ac23d076a))) (q (q (w 0x4d44d4822300ea 0x17c44ec85ad0b5e 0x8f428586eb0e26 0x1bac389823d045a) (w 0x4d406e823c826b 0xa4411d894a826b 0x168c35583ab01c2 0x29e445f8437036e)) (q (w 0x142c3b980c5026a 0x1bac38985f10322 0x1d43d1868e826b 0x7643a3419183a2) (w 0xba40e785090b8a 0x17c454f86ab086e 0x6442d7818503a2 0x9320c2c6eb0e26)))) (q (q (q (w 0x132426585510a52 0x111c08084848323 0x103c0d285cf0d1e 0x126409781310ac2) (w 0x154416e850509ca 0x4fc29487470a9e 0x6140c882910b0a 0x4d43b485f10756)) (q (w 0x8a097c6eb0e26 0x40441585090732 0x13bc09881a50d1e 0x141428980c10e8e) (w 0x6140c882910692 0x1bac38985f10756 0x4d43b4812f049a 0x1a3c080882a8047))) (q (q (w 0x17c40a681a509e2 0x4fe09a86eb0e26 0x55c03082171405 0x536246872b0e8e) (w 0x534260813f0261 0x252c1cb85630b4a 0xa441bd80230a9e 0x17c41d581850322)) (q (w 0x4bc12686eb0e26 0x2682011c1350ed2 0xb42d2815305c6 0x147428285cd0182) (w 0x123401185510aa6 0x6140c8812f049a 0x17c4395876d0522 0x4d43b486eb0e26))))) (q (q (q (q (w 0x1d1a011c3ab06f6 0x15ac56b807f0c06 0x1da4129858f0432 0x17c424f8757010e) (w 0x23ec355402d826a 0x25c06e80f70ee6 0x1dc1f9849f007e 0x924024403f88e2)) (q (w 0x3dc35588fb1106 0x1fe26a858501ba 0x17c426a82150091 0x1da42c2803f0eae) (w 0x1aac0708747026a 0x13433b4049840e 0x43c56b8143025a 0x1ebc57786f505d2))) (q (q (w 0x1da42c2802b0b8a 0x14140b9402b886e 0x12401686ab0056 0x16142f8877300fe) (w 0xfc3ab82dd09aa 0xb609a87690e8e 0x201428981bf01ad 0x59435585170056)) (q (w 0xb7426a85850be2 0x4d43b4803f0eae 0x882015c02d0e8e 0x6dc015812311ba) (w 0x17c4016859f0f0a 0x26a42888a828057 0xac1fb809d036e 0xb42cf8784805b)))) (q (q (q (w 0xac23084fe805b 0x16b43fb802d0ee6 0x17c40db847f08de 0xb401583f7076e) (w 0x1dc47d8096807f 0xfc01180e10eae 0x1aac0168773018a 0x11c401583f70a12)) (q (w 0xae11b87728047 0x44a016c16b0261 0x4c201fc013037a 0x15ec089404983f2) (w 0x1fe229875880ef 0x11da01fc123007d 0x37c3484087832e 0x19204bca930d5a))) (q (q (w 0xfe01f81e7008e 0x4c2032cab90cfd 0x5dc38640c182ce 0xd8c16e813d079e) (w 0x21040a08158818b 0xddc4d440df822e 0x10e44d44113880a 0x50c099412d880a)) (q (w 0x2e2097c1230462 0x2e60c080eb00b6 0x38435480030d55 0x5ac0f882090992) (w 0x48c0bf81ed020a 0x2c435640eb80a2 0x7240394015802a 0x14433d835103f6)))))))) (q (q (q (q (q (q (q (w 0x1440fa801480a3 0x3ac3b0823101c2 0x56074859f0246 0x8bc09780b1012d) (w 0x7d4026820f000e 0x52c2cf81230242 0x1992003c01501c2 0x4600882cf02aa)) (q (w 0x440f980a90d19 0x19da00ac7df015a 0x54019868f03e6 0x2c342f581ca802b) (w 0x1743b0851b0462 0x43433b80b909e2 0x28c2cf81230d1e 0xfcc058820707ee))) (q (q (w 0x37400380e5002a 0x1d844fe405181c2 0x440ff80990eb6 0x48c09580330f8a) (w 0x1441f980b10b3e 0x3a407080e5002a 0x21cc586405181ba 0x12c3b088a30462)) (q (w 0x19ec04780590172 0x48c02886ad0d22 0x1c07080e50b3e 0x52003c0dd01d2) (w 0x38407280b107e6 0x81c009401581ba 0xcc0084015802a 0xc400940118cee)))) (q (q (q (w 0x44a00ac01501d2 0x17940d887d70e06 0x12e2cf87611336 0x2c33b4051836a) (w 0x13bc09840598ce2 0x1ce207899a80bb 0x872047c04701cd 0x3e40cd4097802e)) (q (w 0x28e13e899e8133 0x1da054c5e50451 0x1de2bd819503be 0x4c205cc1ef0261) (w 0x139409840e589d6 0x3ae273813081cf 0x4c207cc1e30261 0x134098405580aa))) (q (q (w 0x4160908130809b 0x4c2086c1470261 0x5a4098411382c2 0xd441ab80d28243) (w 0x16633880590696 0xcea069c0490241 0x782097c05500ba 0x462098c0f505be)) (q (w 0x9640244119853a 0x15ac01d413383a2 0x30209ac21b03ae 0x3e40c540c180aa) (w 0xfd4034413d8172 0x15402e833c80d3 0x50602683c8827f 0x24405680290021))))) (q (q (q (q (w 0x461f9810302aa 0x452014c10d0449 0x186400f80010086 0x7e00587448003) (w 0xaaa021c1a1143d 0x281c02c40ad80ba 0x24c082811e822b 0x47e018877c8127)) (q (w 0x50e08680e70241 0x2da0a3c4910f91 0x4242de81ab06da 0x8aa05bc5ab0a22) (w 0x162084c239002e 0x2e42a9400f801e 0x2e606b80e50a1e 0x1cfa06bc3f30239))) (q (q (w 0x21340d4411d89ba 0x108c23284848297 0xed428a854e829b 0x5861f98a5c82a7) (w 0x120c1d58423001d 0xfcc08181610346 0x5060a0805882c3 0x1c420b2c04d00b1)) (q (w 0x115c0c140f181e2 0x12340ab82dd00c2 0x90428b814f0ed2 0x71c3b58747006a) (w 0x9c1aa800314ee 0x6d40d7804a80c3 0x184009804b8bca 0x2e2030c0e90006)))) (q (q (q (w 0x18c23d84470736 0x53c20785170382 0x8ac0ba85e514f6 0x36a030c06101d2) (w 0x3a05cc5e501ca 0xff41c040b7816e 0xc2c2cf811a81b7 0x13442f285ab0eae)) (q (w 0x1843a2875d0ec6 0x1c6426880f080c3 0x1d9a030c0610e1e 0x1d243bb84d10006) (w 0x9a030c0610eb2 0x55e01980e58046 0x16ac08d416780c2 0x167c3ab830b09a2))) (q (q (w 0x1d143ae87630bd6 0x18208dc06102ce 0x8da030c11b048e 0x184152811b808e) (w 0xc2c03f83e882cf 0x59c3ae87570e8a 0x1da2030c061017a 0x2e409088650036)) (q (w 0x9c0e882870bca 0x167c07482b3055e 0x6e02a800300ba 0x2c44322867502b9) (w 0x12344ae845705ca 0x53c3b480e9017b 0x171c00d8249004e 0x1db43b58061063a)))))) (q (q (q (q (q (w 0x6e00181c70ece 0x1aac0138517029d 0xd54023815d8ed2 0x9c0a7876882cf) (w 0x59a0b4c249008e 0x9343c741678996 0x6c08f816702d7 0x3dc45280588037)) (q (w 0x55c00d416787ee 0x6c02f80268037 0x1d6c07480b88037 0x1cc05f40b98ec6) (w 0x5ce3b186a90a2e 0x2194090851d02bd 0x29a439b828703a2 0x167c0b980ef04a6))) (q (q (w 0x2e402e87630bca 0x18402a87590eba 0x2e600d87110eae 0x74438180ad01a1) (w 0x38406182b3050e 0x167c0b380b104a6 0x2761fb85e7013a 0x69c1b984a30a35)) (q (w 0x1cdc0e88553005a 0x1742f58a7101c2 0xfdc0b380b1076e 0x1c44030809d00aa) (w 0x12a00dc0b90036 0x12e00d80270006 0x1da204ec305015d 0x1412680970996)))) (q (q (q (w 0x12c00d8061004e 0x12e0778188800b 0x44a04bc1050cc9 0x2532056c22f02c6) (w 0x1b14113819306ce 0x1fc04340af8e4e 0x4fa043c7570eb2 0xedc2f583f7003a)) (q (w 0x82403b8127010e 0x3e409e81e70126 0x5404b802d0cca 0x1c4400d80550b3e) (w 0x16030805d000a 0xb44c280a7025d 0xa74161805d00aa 0x226c18d80490bda))) (q (q (w 0x17b4030805d0092 0x2a43eb4005800a 0x149c2ce85e50e86 0x59409e81428037) (w 0x4342ae8aa50542 0x1400ec52701ce 0x17ac3c280b6805b 0xac41af82ae8093)) (q (w 0x1de14e811080c3 0x113412083870c8d 0x5a405e80de810f 0x47c07482b3010e) (w 0xa343118a770b8e 0x1db43cc86190512 0x1dda043c02d008e 0x57204bc77d06b6))))) (q (q (q (q (w 0x134c26b809706aa 0xb40238287010e 0x25e0d98026810f 0x11c14380870b26) (w 0xacc031825c810f 0x6c4223811f01d2 0x5f431680870026 0x21e14480470eda)) (q (w 0x29e1288a99023d 0xacc23b824900e5 0x6c4223811f01d2 0x46c04380a70026) (w 0x52a043c15700e7 0x149c1a180a509c6 0x8da052c3b70bd6 0x1cc04380a78066))) (q (q (w 0x4ac052874680e7 0x21e01684d309b6 0x2960398a41023d 0x1d9a054c29d0e3d) (w 0xc03982371482 0x1cc00180e480e7 0x9a039c003046e 0x29408d40b7841a)) (q (w 0xb4269812a814b 0x71205cc0a500e6 0x2e42938747076e 0x17ac01684db0992) (w 0x2940398033010e 0x80c17184b080e7 0x45c48f870d0ad2 0x18c22381b0810f)))) (q (q (q (w 0xaa405e406386aa 0x1440e980870f6e 0x1aac28b814f047e 0x1cc2e3802700c6) (w 0x161c0168003046e 0x1db43b58767038e 0x179457340518006 0x76c34a83b90f1e)) (q (w 0x134c26288bd0236 0x74401680510992 0x6c013405180e6 0x21e02884dd0037) (w 0x31405181370e8d 0x1d842f28063006a 0x9c05b868f0ed2 0xb40ed8087012e))) (q (q (w 0x149c257807303a2 0x8da031c00300a2 0x18c08f40738006 0x132400d406380e6) (w 0x55c00dc06300a2 0x144053801a80a3 0x184042895a8037 0x27e4206834f1592)) (q (w 0x1fc28e828701d2 0x17940d888310ffe 0x1d5c3ae87590ebe 0x1d8c2cf802d0036) (w 0x84c06d40518036 0x45c06481d7015e 0x29ec3ad810b091a 0x11e4564840f010a))))))) (q (q (q (q (q (q (w 0x1794016859308ee 0x3a42c4801b0ec6 0x167c432851d081a 0x6c3b185e5088e) (w 0x27e403a8a0080c3 0x1d841a785130d1a 0x179414382a10bae 0x1c4d9822080c7)) (q (w 0x18c43280610a5e 0x6c3ae87630bca 0x144223859f005a 0x1e00d87570eb2) (w 0xd6c41880630ead 0x146293859d0bca 0x1d8a030c1170269 0x1d64016805180a2))) (q (q (w 0x1e7a003c01b000e 0x1aa4101817903a6 0x17141248517123e 0x45c2e8850506ce) (w 0x82c53d875b115a 0x17ac00d87630f0a 0x16242cf802d000e 0x6c2031c01b0eba)) (q (w 0x1d8c2cf804908ca 0x126003801b00c6 0x3c0a981630b89 0xd6c3a187510416) (w 0x149c2cf85eb0f0a 0x6c02487630112 0x1443ae4007800e 0x6c016800709a6)))) (q (q (q (w 0x22408e800e8093 0x1d62028c5270bd6 0x169c18b80510092 0x135c3ae87450eb6) (w 0xb400384d309b6 0x343b140078036 0x6c2cf80070e22 0x1c38885ed0232)) (q (w 0x21a2006c01b0b3e 0x4e401f8077016a 0x111c2bb87451626 0x794581875b09c6) (w 0x1d5c14e80d90042 0x17b400685270aea 0xb400d80070e22 0x360fe8076800f))) (q (q (w 0x6e02e80550401 0x86393875f00dd 0x1db4016ca7700dd 0x5242ae80368093) (w 0x266a01bc2610a56 0xb7c15d40518a2e 0x14202dc1fd00b6 0x5c3c34051887a)) (q (w 0x1aaa039c75300c7 0xfba03ac6b70016 0x1c4a03bc30b0ae6 0x2ac3b1407f8dd6) (w 0x1fe03f8770810b 0x14a043c0d501f9 0x1fc3b340538b12 0x226042875880ff))))) (q (q (q (q (w 0x1c4204bc0250e25 0x23c3b640a3804a 0x1d1c0238744811f 0x29e003819e814b) (w 0x1fc019800b0109 0x7c3a340858062 0x2ae0038764803f 0x47c3b8802300fd)) (q (w 0x19dc026808c8047 0x2be4668022811b 0x47c00581410e3d 0x4340b280d2816b) (w 0x2bc05a824701ce 0x662057c023023e 0xcc057801d803a 0x2be0b58023023e))) (q (q (w 0x12400ec3cd0039 0x7205ac4af015e 0x2bc3c98a7700de 0x2d605a800b095e) (w 0x74014c4510051 0x19200ec4af015e 0x19607a80ff08a6 0x39c069804d0ced)) (q (w 0x43405a801d0e26 0x23c037805e803b 0x1d940bd8772816b 0x9a05bc01d000e) (w 0x29dc05b80b5003a 0x2d600e84af015e 0x12bc0578029016d 0x15408680d28053)))) (q (q (q (w 0x3d404640b781d6 0x2dc52f83f901f6 0x11c405a80290eae 0x7400384af015e) (w 0xa6152802a803b 0x1da046c1650229 0x1adc06182870bd6 0x47c1f9808d01ee)) (q (w 0x1c7c3cd8753148e 0x2c00e822b02d6 0xfd4034890a80ef 0x1dc02ac05d00aa) (w 0x29f40f54069803a 0x1b6c22385670a3a 0x2a418583ef1166 0x8ac0b5879b0ea6))) (q (q (w 0xa94005801d038e 0x1a600e805500d2 0x20409284930f65 0x4b40e6805714f6) (w 0xa1c3ff88650e06 0x144355825314d2 0x1c4c2cf81e90bca 0x1dc400e80578b56)) (q (w 0x1a401180690ee6 0x1c4014c0690052 0xc32034c01d02d6 0x17400d813f013a) (w 0x114423c85f90736 0x5ac01485c708e2 0x5c00e81c70212 0xfd404680dd00c6)))))) (q (q (q (q (q (w 0x2c38f80690ea6 0x59c54686b68037 0x1a43a9801b023e 0x6e00580290e3e) (w 0x47c0ce80550ea5 0x2c0b5801b0282 0xa200dc029003a 0x6c011801b0092)) (q (w 0x2ae401e868e80ab 0x1c4c03f805d94be 0xa42e3874700aa 0x25a031c01b0ee2) (w 0x1dc4031831d00aa 0x6e01485c70036 0x6c00280470ec9 0x23c0168029803a))) (q (q (w 0x15600d802700be 0x5ac01480710e89 0x9c02f8047003a 0x2a3405840638036) (w 0x154018806302ce 0xa400d802700be 0x2240ce80248063 0xa94013816b008e)) (q (w 0x6c00280290062 0x1243b94025803a 0x7400d8005004a 0x752014c0250046) (w 0x17c04b803d1572 0x9c00e800514be 0x6c012802900fe 0x22a00dc0b3000b)))) (q (q (q (w 0x15ac10282e10076 0x45c48f870d0432 0x17404b401d800a 0x1dc42e380490e26) (w 0xd6c02b4025823e 0x3bc12982af050e 0xac0ee80510d56 0x1d5c3b880250ee6)) (q (w 0xb408f4029823e 0x5e00b80668057 0xa4011c4710045 0x184c03780f08053) (w 0x47c053876d14ee 0x1dc401483cd006a 0x1dc4053811f1392 0xa60118029079a))) (q (q (w 0xc617a806d0085 0x47c3c9802d0f35 0x5aa016c0290016 0x5143ce83050b4e) (w 0xe841ce816d078e 0x29dc05f89f908a6 0x1cc01680290006 0xa40058793092a)) (q (w 0x18dc00c402d823e 0x6e401c86210b52 0x21040ac82510496 0x76c03d834f02e2) (w 0xa42c487930006 0x19c200cc005022e 0x162018c3f50062 0x3cc05f840f0136))))) (q (q (q (q (w 0xc43a9801d0492 0x1e1c00c86990006 0x165403a811f005a 0x21a00cc0290016) (w 0xa400485eb0f46 0x140ed843101ee 0xc2c253816a8013 0x43c08b83290f0e)) (q (w 0x243a98171008a 0x1434c802f035a 0xa40058091054a 0x55416b843101ee) (w 0x15842b3845a8013 0x205c42388ad04a2 0x111c04382fd0f0e 0x35c07687530bd6))) (q (q (w 0xb5c00483bb0062 0x640aa843107e6 0xa400580050b2a 0x534007400980ea) (w 0x3e2f581870346 0x7f402d80cf0261 0xdc3ca8ab90d32 0x6740b584dd0922)) (q (w 0x1942e9897708a2 0x24005871f00e6 0x47c24a80910052 0x3d41fa80788033) (w 0xa4005871f0ea6 0x5b40b782ba805b 0x1ac099824902b6 0x11400e897705b6)))) (q (q (q (w 0x2b6403285d3087e 0x29dc38f86990f0e 0xa42ca80530006 0x2c016831d000a) (w 0x1c7a017c0290012 0x24018c0290016 0x40c6818e806f 0x92411a82bb05be)) (q (w 0x7f400e8451033a 0x1654001878712ee 0x3cc014800b000a 0xbc04c8009005a) (w 0x6600c811f006e 0xfd408a804f00b1 0x6600c8074803b 0x2400c80110e3d))) (q (q (w 0x2603a80290016 0xd042b4820311fd 0x74c08b8061123e 0x94c077873700e6) (w 0x16540018a770096 0x2400580050b12 0x253436040118052 0xe7c0308257018e)) (q (w 0x11dc23c8ac90826 0x37407f869908a6 0x1c7c0398753003a 0x16242ca800314ee) (w 0xa4004800b000a 0x102008c11f0022 0x80c303891f05d6 0x1fb431b808300fa))))))))) (q (q (q (q (q (w 0x74c1a3864b019a 0x1cdc15681bb0196 0x12c12980ef0f26 0x142c4800314ee) (w 0xa408f80090016 0x7601880198022 0xb608f84530051 0x29dc07180010bf5)) (q (w 0x601480050b2a 0x25dc006402f833a 0x54434c802f0f36 0x47c004800b005a) (w 0x7400c80110052 0x2a34043400d811e 0x1a6408083bb001e 0xfcc004800b0036))) (q (q (w 0xfaa004c029001a 0x4542238671012a 0x1c7c2f0810302c2 0xfcc00585950012) (w 0x1d92004c029001a 0x243af80070056 0x7da006c0290006 0x1c3b2801f151a)) (q (w 0xa4001800908e2 0x87c038812a801f 0x1d8c0038765001e 0x11c401480030012) (w 0x401a400d801a 0x1d7c0518613033a 0x224228876301e2 0x240038765001a)))) (q (q (q (w 0x7a000c0290006 0x426b84db002e 0x136c03983cd000a 0x26002800109ae) (w 0x1400084db0149 0x261409d400d8012 0x340048027028e 0x400284d302d6)) (q (w 0x340338026801b 0x1400084d70012 0xfa002c0130003 0x408340098002) (w 0x3e000809e801b 0x4a2008c0010245 0x40d740138002 0x6600081fe802f))) (q (q (w 0x5200dc0010209 0x40e140158002 0x60008092803b 0x16200fc0070ee5) (w 0x6c00640198032 0x6c332400d801e 0x2e0058004801f 0x843884029804a)) (q (w 0x2401280470052 0x6403387868043 0x86010811e804b 0x105c00940238046) (w 0x158412485f10b7e 0x21fc44180270b46 0x161401080150016 0x12009c023004a))))) (q (q (q (w 0x2600980090142 0x4ac086800f0181 0x84019800b1226 0x2426580190992) (w 0x12004c023004a 0x4a005c471010a 0x26004802509ae 0x26004800b0041)) (q (w 0x19da005c01b0159 0x2400f8011001a 0x440068058801f 0x1c05d8002801b) (w 0x12bc007800d0156 0x1a007c0090032 0x360048791001a 0x164026800b0001))) (q (q (w 0x44006810d154a 0x240cc4001801e 0x142f280168017 0x24055800b003a) (w 0x7a005c3cd000b 0x143c484d70006 0x6400080090016 0xb000e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h60 h62 h64 h75 h76 h81 h91 h92 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1235,(R u37 Z2285 37),Z3321⟩,⟨Z469,Z1548,Z2483,Z3898⟩,⟨(R u76 Z821 76),Z1761,(R u101 (R u85 Z2745 85) 101),Z4043⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R u121 Z2944 121),Z4141⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1314 u28 28) u154 154),(R Z2354 u62 62),Z3521⟩,⟨(R u76 (R u75 Z592 75) 76),(R u91 Z1592 91),(R Z2567 u178 178),Z3944⟩,⟨Z920,Z1822,Z2824,Z4078⟩,⟨(R u85 Z1106 85),Z2022,(R u121 (R u91 Z3040 91) 121),(R u85 Z1106 85)⟩⟩,⟨⟨Z151,(R u85 Z1481 85),Z2377,Z3645⟩,⟨Z683,Z1656,Z2643,Z3990⟩,⟨(R Z962 u27 27),(R u37 Z1873 37),(R u120 Z2898 120),Z4101⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),(R Z3207 u122 122),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1529,(R u15 Z2400 15),Z3773⟩,⟨(R u15 Z780 15),Z1728,Z2677,(R Z4024 u107 107)⟩,⟨(R Z1036 u92 92),(R u37 Z1907 37),(R u57 Z2923 57),Z4119⟩,⟨Z1214,(R Z2167 u122 122),Z3262,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u121 (R u91 Z1265 91) 121),(R u101 Z2311 101),Z3328⟩,⟨Z479,(R u15 Z1556 15),Z2487,Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,(R (R Z2777 u56 56) u62 62),Z4049⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R u60 (R u57 Z2950 57) 60),Z4147⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1338 u92 92) u122 122),Z2362,Z3559⟩,⟨(R u76 (R u75 Z600 75) 76),Z1620,(R Z2591 u122 122),Z3950⟩,⟨Z925,(R (R Z1842 u44 44) u164 164),(R u120 Z2838 120),Z4082⟩,⟨(R u85 Z1110 85),Z2044,(R Z3129 u62 62),(R u85 Z1110 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1500,Z2383,Z3663⟩,⟨(R Z692 u142 142),(R u37 (R u1 Z1672 1) 37),Z2647,Z3999⟩,⟨(R u91 Z980 91),(R u101 Z1889 101),(R u120 Z2906 120),Z4105⟩,⟨(R u85 Z1167 85),(R u57 Z2080 57),Z3231,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1536,(R (R Z2430 u79 79) u107 107),Z3816⟩,⟨(R u15 Z787 15),Z1735,(R u120 Z2685 120),Z4028⟩,⟨(R Z1040 u92 92),(R u37 Z1913 37),(R u57 Z2927 57),(R Z4125 u107 107)⟩,⟨(R u120 Z1218 120),(R (R (R Z2192 u11 11) u44 44) u171 171),Z3294,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z1293,Z2330,Z3415⟩,⟨(R u76 Z498 76),(R u15 Z1563 15),(R u121 Z2516 121),Z3909⟩,⟨Z894,Z1785,(R u120 Z2793 120),Z4068⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u60 (R u57 Z3000 57) 60),Z4153⟩⟩,⟨⟨(R u65 Z69 65),(R (R u91 Z1389 91) u92 92),Z2368,Z3603⟩,⟨(R u15 Z621 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2600,Z3954⟩,⟨(R Z930 u81 81),Z1855,(R u120 Z2842 120),Z4086⟩,⟨Z1129,(R u120 Z2049 120),(R u121 Z3143 121),Z1129⟩⟩,⟨⟨(R u76 Z184 76),Z1511,Z2388,Z3670⟩,⟨Z719,(R u101 (R u65 Z1698 65) 101),(R u60 Z2655 60),(R Z4013 u62 62)⟩,⟨Z992,(R u101 Z1894 101),(R u120 Z2910 120),Z4109⟩,⟨Z1182,Z2135,(R (R Z3235 u64 64) u191 191),Z1182⟩⟩,⟨⟨Z403,Z1540,Z2435,Z3823⟩,⟨Z797,Z1751,(R Z2697 u124 124),Z4035⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R u121 Z2936 121),(R (R Z4131 u62 62) u107 107)⟩,⟨Z1222,Z2260,(R u120 Z3304 120),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1309 u28 28) u154 154),Z2342,Z3501⟩,⟨Z502,Z1583,(R Z2562 u178 178),(R Z3916 u62 62)⟩,⟨Z901,(R (R Z1813 u67 67) u107 107),Z2797,Z4072⟩,⟨(R u21 Z1085 21),(R u101 Z1999 101),(R u57 Z3011 57),Z4161⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1456 21),Z2372,Z3637⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1646,(R Z2616 u179 179),Z3960⟩,⟨Z936,Z1867,(R u120 Z2887 120),Z4092⟩,⟨(R u21 Z1140 21),(R u120 Z2056 120),Z3200,(R u21 Z1140 21)⟩⟩,⟨⟨Z284,(R Z1522 u62 62),(R u15 Z2392 15),Z3746⟩,⟨(R (R u15 (R Z747 u11 11) 15) u143 143),Z1723,Z2663,Z4020⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1901 101),(R u57 Z2918 57),Z4115⟩,⟨Z1196,(R (R Z2143 u44 44) u170 170),Z3258,Z1196⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨Z817,Z1755,(R u37 (R u21 Z2719 21) 37),Z4039⟩,⟨(R u21 Z1053 21),Z1957,(R u121 Z2940 121),Z4135⟩,⟨(R u120 Z1226 120),(R (R Z2270 u107 107) u124 124),(R Z3313 u124 124),(R u120 Z1226 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),(R u37 Z2287 37),Z3322⟩,⟨Z476,Z1550,Z2484,Z3900⟩,⟨(R u76 Z822 76),Z1763,(R u101 (R u85 Z2746 85) 101),Z4044⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122),Z4142⟩⟩,⟨⟨(R u65 Z62 65),Z1331,Z2356,Z3524⟩,⟨(R u76 (R u75 Z595 75) 76),(R u91 Z1597 91),Z2586,Z3946⟩,⟨Z921,Z1824,(R Z2829 u56 56),Z4079⟩,⟨(R u85 Z1107 85),Z2029,Z3105,(R u85 Z1107 85)⟩⟩,⟨⟨Z157,(R u85 Z1482 85),Z2379,Z3647⟩,⟨Z684,(R Z1657 u92 92),Z2644,Z3993⟩,⟨(R u91 Z967 91),(R u37 Z1879 37),(R u120 Z2901 120),Z4102⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),(R Z3209 u122 122),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1530,(R u15 Z2401 15),Z3810⟩,⟨(R u15 Z781 15),Z1729,(R u120 Z2679 120),Z4025⟩,⟨(R Z1037 u92 92),(R u37 Z1908 37),(R u57 Z2924 57),(R Z4122 u62 62)⟩,⟨(R u120 Z1215 120),(R Z2168 u122 122),Z3263,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u121 Z1268 121),(R u101 Z2313 101),Z3351⟩,⟨(R Z481 u12 12),Z1557,Z2488,Z3906⟩,⟨(R u21 (R u1 Z847 1) 21),Z1773,(R u120 Z2790 120),Z4065⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),(R u57 Z2954 57),Z4148⟩⟩,⟨⟨(R u65 Z66 65),(R Z1339 u122 122),Z2365,Z3560⟩,⟨(R u76 Z602 76),(R (R Z1627 u28 28) u160 160),(R Z2592 u122 122),(R Z3951 u107 107)⟩,⟨Z926,(R (R Z1843 u44 44) u164 164),(R u120 Z2839 120),(R Z4083 u107 107)⟩,⟨(R u85 Z1111 85),(R u120 Z2045 120),(R u121 Z3132 121),(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1501,Z2385,Z3665⟩,⟨Z710,(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60),Z4001⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z1890 101),(R u120 Z2907 120),Z4106⟩,⟨(R u85 Z1168 85),(R u121 Z2096 121),(R (R Z3232 u64 64) u191 191),(R u85 Z1168 85)⟩⟩,⟨⟨Z400,Z1537,(R (R Z2431 u79 79) u107 107),Z3817⟩,⟨Z791,Z1737,(R u120 Z2686 120),Z4029⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),(R u57 Z2928 57),(R Z4126 u107 107)⟩,⟨Z1219,(R (R (R Z2193 u11 11) u44 44) u171 171),(R u120 Z3298 120),Z1219⟩⟩⟩,⟨⟨⟨Z35,Z1294,Z2333,Z3420⟩,⟨(R u76 Z499 76),(R u15 Z1569 15),(R Z2537 u81 81),Z3910⟩,⟨Z896,Z1787,(R u120 Z2794 120),(R Z4069 u107 107)⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u60 (R u57 Z3001 57) 60),(R Z4158 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),Z1447,Z2369,Z3613⟩,⟨(R u15 Z622 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2606,Z3955⟩,⟨(R Z932 u81 81),Z1857,Z2849,Z4087⟩,⟨(R u21 Z1130 21),Z2050,(R u121 Z3144 121),(R u21 Z1130 21)⟩⟩,⟨⟨Z186,Z1512,(R u15 Z2389 15),Z3689⟩,⟨Z722,(R u101 (R u65 Z1703 65) 101),(R u60 Z2656 60),Z4015⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2911 120),(R Z4112 u62 62)⟩,⟨Z1187,(R (R Z2138 u44 44) u170 170),(R (R Z3236 u64 64) u191 191),Z1187⟩⟩,⟨⟨Z404,Z1541,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u76 Z814 76),Z1752,Z2700,Z4036⟩,⟨(R u21 Z1048 21),(R u101 Z1937 101),(R u121 Z2937 121),(R Z4132 u107 107)⟩,⟨(R u120 Z1223 120),(R u76 Z2262 76),(R u120 Z3305 120),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1310 u28 28) u154 154),Z2344,Z3503⟩,⟨Z503,(R u91 Z1584 91),(R Z2563 u178 178),Z3917⟩,⟨Z903,(R (R Z1817 u67 67) u107 107),Z2804,Z4073⟩,⟨(R Z1102 u150 150),Z2011,(R u57 Z3013 57),(R Z4167 u62 62)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1464 21),Z2373,Z3639⟩,⟨Z671,(R Z1653 u92 92),(R Z2618 u179 179),Z3981⟩,⟨Z943,Z1868,(R u120 Z2888 120),Z4094⟩,⟨(R u21 Z1141 21),(R u120 Z2057 120),Z3204,(R u21 Z1141 21)⟩⟩,⟨⟨Z287,(R Z1524 u62 62),Z2394,Z3747⟩,⟨(R (R u15 Z748 15) u143 143),Z1724,(R u60 Z2667 60),Z4021⟩,⟨Z1016,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z4116⟩,⟨Z1199,Z2150,Z3259,Z1199⟩⟩,⟨⟨Z459,Z1545,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨Z818,Z1756,(R u37 (R u21 Z2720 21) 37),(R Z4040 u107 107)⟩,⟨(R u21 Z1057 21),Z1958,(R u121 Z2941 121),Z4136⟩,⟨(R u120 Z1227 120),(R u37 Z2278 37),Z3317,(R u120 Z1227 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1245 57),(R u101 Z2304 101),Z3325⟩,⟨Z477,Z1551,Z2485,Z3901⟩,⟨(R Z827 u79 79),Z1765,Z2753,Z4045⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),(R u60 (R u57 Z2948 57) 60),Z4143⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1336 u92 92) u122 122),Z2358,Z3525⟩,⟨(R u76 (R u75 Z596 75) 76),Z1606,(R Z2588 u122 122),Z3948⟩,⟨Z923,Z1825,(R Z2830 u56 56),Z4080⟩,⟨(R u85 Z1108 85),(R Z2034 u56 56),(R u57 Z3117 57),(R u85 Z1108 85)⟩⟩,⟨⟨Z160,(R u85 Z1487 85),Z2380,Z3649⟩,⟨Z687,(R Z1658 u92 92),Z2645,Z3995⟩,⟨Z969,(R u37 Z1880 37),(R u120 Z2903 120),Z4103⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),(R Z3210 u122 122),(R u85 Z1159 85)⟩⟩,⟨⟨(R u15 Z317 15),Z1532,Z2411,Z3811⟩,⟨(R u15 Z785 15),Z1732,(R u120 Z2680 120),Z4026⟩,⟨Z1038,(R u37 Z1910 37),(R u57 Z2925 57),Z4123⟩,⟨Z1216,(R Z2169 u122 122),(R u120 Z3292 120),Z1216⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u91 Z1274 91) 121),Z2325,Z3352⟩,⟨(R u76 Z496 76),(R u15 Z1561 15),(R u57 Z2490 57),Z3907⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,(R u120 Z2791 120),Z4066⟩,⟨Z1076,(R u101 Z1987 101),(R u57 Z2955 57),Z4149⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1340 u92 92) u122 122),Z2366,Z3598⟩,⟨(R (R u76 Z617 76) u92 92),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3952⟩,⟨Z927,(R (R Z1844 u44 44) u164 164),(R u120 Z2840 120),(R Z4084 u107 107)⟩,⟨(R u85 Z1112 85),(R u120 Z2047 120),(R u121 Z3137 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1503,(R u15 Z2386 15),Z3666⟩,⟨Z713,(R u37 (R u1 Z1678 1) 37),Z2650,Z4003⟩,⟨Z989,(R u101 Z1891 101),(R u120 Z2908 120),Z4107⟩,⟨(R u85 Z1170 85),Z2117,(R (R Z3233 u64 64) u191 191),(R u85 Z1170 85)⟩⟩,⟨⟨Z401,Z1538,(R (R Z2433 u79 79) u107 107),Z3818⟩,⟨Z792,Z1749,Z2689,(R Z4032 u62 62)⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R (R u57 Z2929 57) u185 185),(R Z4127 u107 107)⟩,⟨Z1220,(R (R (R Z2194 u11 11) u44 44) u171 171),(R u120 Z3299 120),Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1296,Z2336,Z3493⟩,⟨(R u76 Z500 76),(R u15 Z1573 15),Z2541,Z3911⟩,⟨Z897,Z1788,(R u120 Z2795 120),Z4070⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R u60 (R u57 Z3002 57) 60),(R Z4159 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1449 21),Z2370,Z3632⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1634,Z2613,Z3956⟩,⟨(R Z933 u81 81),Z1865,Z2850,Z4088⟩,⟨(R u21 Z1131 21),(R u120 Z2051 120),Z3188,(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z187 76),Z1514,Z2390,Z3694⟩,⟨Z723,(R u101 (R u65 Z1704 65) 101),(R u60 Z2661 60),Z4017⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1896 101),(R u57 Z2916 57),Z4113⟩,⟨Z1193,(R (R Z2140 u44 44) u170 170),(R Z3237 u191 191),Z1193⟩⟩,⟨⟨Z405,Z1542,(R (R Z2457 u44 44) u176 176),Z3825⟩,⟨(R u76 Z815 76),Z1753,(R u37 (R u21 Z2710 21) 37),Z4037⟩,⟨(R u21 Z1049 21),(R u101 Z1938 101),(R u121 Z2938 121),Z4133⟩,⟨(R u120 Z1224 120),(R u76 Z2264 76),Z3306,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1311 u28 28) u154 154),Z2347,Z3505⟩,⟨Z504,(R u91 Z1586 91),(R Z2565 u178 178),Z3941⟩,⟨Z904,Z1818,Z2806,Z4074⟩,⟨(R u85 Z1103 85),Z2016,(R u121 Z3036 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1475 85),Z2374,Z3641⟩,⟨Z677,(R Z1654 u92 92),Z2641,Z3983⟩,⟨Z946,Z1869,(R u120 Z2889 120),(R Z4099 u62 62)⟩,⟨(R u21 Z1142 21),Z2059,(R Z3205 u122 122),(R u21 Z1142 21)⟩⟩,⟨⟨Z291,(R Z1525 u62 62),(R u15 Z2395 15),Z3749⟩,⟨Z777,Z1726,(R u120 Z2674 120),Z4022⟩,⟨Z1021,Z1905,(R u57 Z2921 57),Z4117⟩,⟨(R Z1205 u56 56),(R Z2164 u122 122),Z3260,(R Z1205 u56 56)⟩⟩,⟨⟨Z465,Z1546,Z2477,Z3871⟩,⟨Z819,Z1758,(R u101 (R u85 Z2736 85) 101),Z4041⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u121 Z2942 121),(R Z4139 u62 62)⟩,⟨(R u120 Z1228 120),(R u37 Z2281 37),Z3318,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1256 u27 27),(R u101 Z2307 101),Z3327⟩,⟨Z478,Z1553,Z2486,Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,(R (R Z2774 u56 56) u62 62),(R Z4048 u62 62)⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),(R u60 (R u57 Z2949 57) 60),(R Z4146 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1337 u92 92) u122 122),Z2361,Z3551⟩,⟨(R u76 (R u75 Z598 75) 76),Z1608,(R Z2589 u122 122),Z3949⟩,⟨Z924,(R (R Z1839 u44 44) u164 164),(R u120 Z2837 120),Z4081⟩,⟨(R u85 Z1109 85),(R u120 Z2043 120),(R u57 Z3118 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1496,Z2382,Z3661⟩,⟨Z690,(R u37 (R u1 Z1666 1) 37),Z2646,(R Z3997 u107 107)⟩,⟨(R u91 Z971 91),(R u37 (R Z1888 u5 5) 37),(R u120 Z2905 120),(R Z4104 u107 107)⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),Z3211,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z1533,Z2416,Z3813⟩,⟨(R u15 Z786 15),Z1734,Z2683,Z4027⟩,⟨(R Z1039 u92 92),(R u37 Z1911 37),(R u57 Z2926 57),(R Z4124 u107 107)⟩,⟨(R u120 Z1217 120),(R (R Z2191 u44 44) u171 171),Z3293,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1288,Z2329,Z3412⟩,⟨(R u76 Z497 76),Z1562,Z2511,(R Z3908 u107 107)⟩,⟨Z883,Z1775,(R u120 Z2792 120),Z4067⟩,⟨(R u21 Z1077 21),(R u101 Z1988 101),(R u57 Z2956 57),(R Z4152 u62 62)⟩⟩,⟨⟨(R u65 Z68 65),(R u91 (R u75 Z1384 75) 91),Z2367,Z3601⟩,⟨(R u15 Z619 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3953⟩,⟨Z929,Z1845,(R u120 Z2841 120),Z4085⟩,⟨Z1128,Z2048,(R u121 Z3138 121),Z1128⟩⟩,⟨⟨(R u76 Z182 76),Z1506,Z2387,Z3668⟩,⟨Z718,(R u101 (R u65 Z1692 65) 101),Z2651,Z4006⟩,⟨Z990,(R u101 Z1892 101),(R u120 Z2909 120),Z4108⟩,⟨Z1180,Z2124,(R (R Z3234 u64 64) u191 191),Z1180⟩⟩,⟨⟨Z402,Z1539,(R (R Z2434 u79 79) u107 107),Z3821⟩,⟨Z793,Z1750,(R u120 Z2692 120),Z4033⟩,⟨(R u21 Z1045 21),(R u101 Z1934 101),(R u121 Z2935 121),(R Z4128 u107 107)⟩,⟨(R u120 Z1221 120),(R (R (R Z2195 u11 11) u44 44) u171 171),Z3300,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1305,Z2340,Z3495⟩,⟨(R u76 Z501 76),(R u91 Z1580 91),Z2557,Z3913⟩,⟨Z898,Z1797,Z2796,Z4071⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R u57 Z3010 57),Z4160⟩⟩,⟨⟨Z87,(R u21 Z1452 21),Z2371,Z3635⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1641,(R Z2615 u179 179),(R Z3959 u62 62)⟩,⟨(R Z934 u81 81),Z1866,Z2858,Z4090⟩,⟨(R u21 Z1133 21),(R u120 Z2054 120),Z3193,(R u21 Z1133 21)⟩⟩,⟨⟨Z261,Z1517,(R u15 Z2391 15),Z3742⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z1712,(R u60 Z2662 60),Z4019⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1898 101),(R u57 Z2917 57),(R Z4114 u107 107)⟩,⟨Z1194,(R (R Z2141 u44 44) u170 170),Z3257,Z1194⟩⟩,⟨⟨(R u1 Z414 1),Z1543,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u76 Z816 76),Z1754,(R u37 (R u21 Z2716 21) 37),Z4038⟩,⟨(R u21 Z1052 21),(R u101 Z1939 101),(R u121 Z2939 121),Z4134⟩,⟨Z1225,(R u76 Z2267 76),(R u120 Z3310 120),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1312 u28 28) u154 154),(R Z2353 u62 62),Z3517⟩,⟨Z505,Z1588,(R Z2566 u178 178),Z3943⟩,⟨Z908,Z1819,Z2823,(R Z4077 u62 62)⟩,⟨(R u85 Z1104 85),Z2020,(R u121 (R u91 Z3038 91) 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1478 85),Z2375,Z3644⟩,⟨Z678,(R Z1655 u92 92),Z2642,Z3987⟩,⟨(R Z957 u27 27),Z1870,(R u120 Z2893 120),(R Z4100 u62 62)⟩,⟨(R u21 Z1144 21),Z2064,(R Z3206 u122 122),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z295 u69 69),Z1527,Z2399,Z3756⟩,⟨(R u15 Z779 15),Z1727,Z2676,Z4023⟩,⟨Z1022,(R u37 Z1906 37),(R u57 Z2922 57),Z4118⟩,⟨Z1213,(R Z2166 u122 122),Z3261,Z1213⟩⟩,⟨⟨Z466,Z1547,Z2482,Z3896⟩,⟨(R u76 Z820 76),Z1760,(R u101 (R u85 Z2742 85) 101),Z4042⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R u121 Z2943 121),Z4140⟩,⟨Z1229,(R u37 Z2284 37),Z3319,Z1229⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
