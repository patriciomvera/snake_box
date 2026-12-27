import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (lf 811043) (lf 4765294601) (lf 132507057627309)) (node (node (lf 95117487743109) (lf 15771828248) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 62128917192781) (lf 140754200363224)) (node (node (lf 117108257235077) (lf 2031784) (lf 117108257235077) (lf 117108257235077)) (lf 11363464594523139899412) (lf 14967070875) (lf 3211543)) (node (node (lf 2214830107) (lf 126458065109076) (lf 2214830107) (lf 2214830107)) (lf 140200686117039) (lf 59930162274341) (lf 3408201))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1925325) (lf 110621361578709332567638062)) (node (node (lf 13892706439) (lf 10469859356) (lf 13892706439) (lf 13892706439)) (lf 7449468943) (lf 5704933395) (lf 1720444884026638398)) (node (node (lf 10256777044238822162438) (lf 105565330604086) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12282282134) (lf 53332690001999) (lf 3178789)) (node (node (lf 14966546583) (lf 15033262176) (lf 14966546583) (lf 14966546583)) (lf 11806208975238779502624) (lf 13208364209916567371814) (lf 3473749))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 92919941079177) (lf 13758931085) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 14227767331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 1540282755446259734) (lf 141303956250849)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (lf 4362575917) (lf 17114603743) (lf 3244337)) (node (node (lf 53328528777241) (lf 16107044971) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 7584161895) (lf 3342687))) (node (node (node (lf 1140924423) (lf 139647641436176) (lf 1140924423) (lf 1140924423)) (lf 1417379) (lf 14027448463) (lf 9445818463007429755056)) (node (node (lf 46731190542357) (lf 2031779) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 136904298930389) (lf 3326211)) (node (node (lf 119307817394313) (lf 15302418532) (lf 119307817394313) (lf 119307817394313)) (lf 69823350956091) (lf 141302345441441) (lf 3391803)) (node (lf 12953329809) (lf 1630279) (lf 893035) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 1477237857751449668) (lf 1080994218401956012)) (node (node (lf 112711552868493) (lf 10469269532) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 62128917192721) (lf 8523833435)) (node (node (lf 7822230218758660702340) (lf 12080144436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103366241058964) (lf 745501) (lf 3408153)) (node (node (lf 103914386186381) (lf 16644735060) (lf 103914386186381) (lf 103914386186381)) (lf 17114325179) (lf 13134568224772871192612) (lf 3539273))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 10847144907794593103878) (lf 1794243) (lf 132507192058031)) (node (node (lf 26939175854089) (lf 139648446742556) (lf 26939175854089) (lf 26939175854089)) (lf 12819226791) (lf 5704933397) (lf 141304358756543)) (node (node (lf 10268893319) (lf 117659958689846) (lf 10268893319) (lf 10268893319)) (lf 94905178124558541550665754) (lf 69825364418639) (lf 3211559)) (node (node (lf 12819030159) (lf 139653010145376) (lf 12819030159) (lf 12819030159)) (lf 141300197728433) (lf 131407277777095) (lf 3408215))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 128104984289417) (lf 5436465223) (lf 13577312605488242360368)) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 122609976533143) (lf 1157564758855909600)) (node (node (lf 13745439023113) (lf 12885778496) (lf 13745439023113) (lf 13745439023113)) (lf 95507501207548606221221916) (lf 14967038159) (lf 3391797)) (node (node (lf 53328528744465) (lf 17046683755) (lf 53328528744465) (lf 53328528744465)) (lf 6778626117) (lf 136904835916005) (lf 3473761))) (node (node (node (lf 1677860873) (lf 11275534360) (lf 1677860873) (lf 1677860873)) (lf 1532079) (lf 16040845519) (lf 811091)) (node (node (lf 46732801187861) (lf 12215189558) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497320592) (lf 1117015867454570708) (lf 3514795)) (node (node (lf 972861642219094152) (lf 1925187) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705591) (lf 1153045214564909216) (lf 3350935)) (node (lf 106113677893785) (lf 5839052807) (lf 1941739) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 1477237857751433224) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 132505178595473) (lf 1007677)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 794653) (lf 3522841)) (node (node (lf 846764701413228684) (lf 126458199326806) (lf 846764701413228684) (lf 846764701413228684)) (lf 17114325167) (lf 61029942616163) (lf 3293515))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 663629) (lf 140203773452463)) (node (node (lf 82208726765350394861289480) (lf 12080930868) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16040583343) (lf 14564368533) (lf 1153061708313116862)) (node (node (lf 118207768879239) (lf 12214689846) (lf 118207768879239) (lf 118207768879239)) (lf 104466222637210) (lf 123710025195735) (lf 3162411)) (node (node (lf 999887088542466190) (lf 131956697071716) (lf 999887088542466190) (lf 999887088542466190)) (lf 9445602264933595480224) (lf 130857454854310) (lf 3539287))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 7449731143) (lf 141303419363505)) (node (node (lf 1220629) (lf 15435874339) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 118761685827734) (lf 1157561459784024256)) (node (node (lf 10330320810210796666888) (lf 139650862661696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138605) (lf 1843297) (lf 3522869)) (node (node (lf 10625756967207516209168) (lf 17047683198) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 55531042086981) (lf 136904835915945) (lf 3195235))) (node (node (node (lf 92919001325703) (lf 10201096216) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 1712209) (lf 2040037)) (node (node (lf 99516071190675) (lf 14228455508) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 1794139) (lf 3211535)) (node (node (lf 1270064574820999186) (lf 16107724912) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 11732696719070832541742) (lf 6913040483) (lf 3473729)) (node (lf 123708011454621) (lf 56630687883271) (lf 62129722662989) (lf 3211625)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 12175328519692063703106) (lf 62129856700463)) (node (node (lf 113809185431687) (lf 117658213859356) (lf 113809185431687) (lf 113809185431687)) (lf 4228243495) (lf 132506252353681) (lf 69826438225983)) (node (node (lf 47832446984211) (lf 15772057652) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 12839366270349736509468) (lf 3326235)) (node (node (lf 12819112087) (lf 16644751446) (lf 12819112087) (lf 12819112087)) (lf 35738356162593) (lf 57731273252903) (lf 3178833))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 6715398561535624495238) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 6493974569610265067656) (lf 12886237248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 52232641372183) (lf 141304358969537)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 4094124085) (lf 140202833862871) (lf 3309867)) (node (node (lf 999903581216882830) (lf 15772467302) (lf 999903581216882830) (lf 999903581216882830)) (lf 565315) (lf 130857387475110) (lf 3211615))) (node (node (node (lf 13356032135) (lf 126453501706256) (lf 13356032135) (lf 13356032135)) (lf 876589) (lf 100949364644900102929432590) (lf 9445818464107210014896)) (node (node (lf 29139004465171) (lf 1925283) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 119311441764505) (lf 3227907)) (node (node (lf 1261025489527668744) (lf 14362894422) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 864795044787683500) (lf 141302345490649) (lf 3473719)) (node (lf 15100813469) (lf 117111747289221) (lf 136905372803241) (lf 3375461))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 62128917192783) (lf 1876149)) (node (node (lf 86321931657349) (lf 15436415078) (lf 86321931657349) (lf 86321931657349)) (lf 33538661720085) (lf 745499) (lf 3490067)) (node (node (lf 14698127515) (lf 17047249022) (lf 14698127515) (lf 14698127515)) (lf 106115691372719) (lf 57731139264549) (lf 3178821)) (node (lf 1335331) (lf 1035945575865442498) (lf 7315693613) (lf 3309933))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 5436399625) (lf 130307497500845)) (node (node (lf 112709673787525) (lf 131951596797976) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 7584096337) (lf 1040507)) (node (node (lf 117110136316053) (lf 17047027838) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 14899962010) (lf 3277079)) (node (node (lf 2214830101) (lf 14227955796) (lf 2214830101) (lf 2214830101)) (lf 17114341567) (lf 13134568226422340206660) (lf 3424585))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 1695939) (lf 110621361574202983892762670)) (node (node (lf 13892968591) (lf 15771861020) (lf 13892968591) (lf 13892968591)) (lf 11879702695) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 10268893331) (lf 12214362166) (lf 10268893331) (lf 10268893331)) (lf 104465886920854) (lf 69825498701911) (lf 3195173)) (node (node (lf 12819062927) (lf 15772418144) (lf 12819062927) (lf 12819062927)) (lf 1441187619047604256) (lf 13208337187768711561254) (lf 3490133))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 97318121824393) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 12617996332616565440534) (lf 141303956250817)) (node (node (lf 7896026202252887867526) (lf 123158187999296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4362575901) (lf 14967070935) (lf 3309873)) (node (node (lf 35736342732817) (lf 16108052592) (lf 35736342732817) (lf 35736342732817)) (lf 1630403) (lf 7584161893) (lf 3375457))) (node (node (node (lf 1677795335) (lf 85772107743256) (lf 1677795335) (lf 1677795335)) (lf 1532077) (lf 14966972615) (lf 1007715)) (node (node (lf 29138736029701) (lf 17046683683) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 123709622493337) (lf 3350935)) (node (node (lf 720660063086346376) (lf 15435874371) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356211759) (lf 141302345375905) (lf 3178813)) (node (lf 15100813457) (lf 5839118407) (lf 909419) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 55528894275589) (lf 1477224662940811272) (lf 1067481769849749676)) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (lf 12684992653) (lf 101553901350691461298487312) (lf 8523833403)) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1499191) (lf 794709) (lf 3424537)) (node (node (lf 6936696433977169445004) (lf 139652204838996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819292335) (lf 13134568226422339960868) (lf 3162443))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 1925339) (lf 140203907735759)) (node (node (lf 26940249612297) (lf 1376291) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 5704818709) (lf 140754603065566)) (node (node (lf 12282175639) (lf 123157516910646) (lf 12282175639) (lf 12282175639)) (lf 12819341499) (lf 12913153249393756520526) (lf 3227943)) (node (node (lf 14966513807) (lf 126459138850916) (lf 14966513807) (lf 14966513807)) (lf 869299194305052832) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 6376005711) (lf 13577312604388730732592)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 122060287959238) (lf 1157564758855909568)) (node (node (lf 18143619768329) (lf 15772155968) (lf 18143619768329) (lf 18143619768329)) (lf 106115557187765) (lf 17114587351) (lf 3424565)) (node (node (lf 53330676293657) (lf 17047576702) (lf 53330676293657) (lf 53330676293657)) (lf 6778691653) (lf 128108608659625) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1925295) (lf 14966972559) (lf 811059)) (node (node (lf 46732801122309) (lf 12886278208) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 1008925627905638552) (lf 3547567)) (node (node (lf 972865490711134344) (lf 1597547) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216672815) (lf 1153045214564843680) (lf 3375425)) (node (lf 123705863938201) (lf 6912794631) (lf 1958123) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 647245) (lf 62129856897071)) (node (node (lf 1216014783430647814) (lf 105563585773596) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719399) (lf 132506252353741) (lf 892989)) (node (node (lf 30238247673863) (lf 125356405981236) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036711974) (lf 696397) (lf 3195163)) (node (node (lf 846764701413179532) (lf 14362173526) (lf 846764701413179532) (lf 846764701413179532)) (lf 9371810785588751548590) (lf 57731273482279) (lf 3342667))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 630853) (lf 131407143362735)) (node (node (lf 82209907429036952849072136) (lf 12214255651) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 118761551593620) (lf 140203706269886)) (node (node (lf 118209782161559) (lf 15772074038) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 140202833862875) (lf 3195179)) (node (node (lf 999903581619568790) (lf 16644866148) (lf 999903581619568790) (lf 999903581619568790)) (lf 1153027620231053472) (lf 1071984270166769830) (lf 3178845))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 5302181903) (lf 141303419314385)) (node (node (lf 15944596496403) (lf 15436374118) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 122060220711062) (lf 3162371)) (node (node (lf 1261025489527685140) (lf 14227767363) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557138589) (lf 6510338129) (lf 3359031)) (node (lf 10805813401) (lf 55531042021381) (lf 136905372803301) (lf 3228003))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 6510223439) (lf 2040021)) (node (node (lf 117108257235091) (lf 14362673238) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 778331) (lf 3244303)) (node (node (lf 1270064576834273307) (lf 2031683) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 106115691405495) (lf 106993846205060452603936802) (lf 3506497)) (node (lf 123705863905425) (lf 127008023109831) (lf 62129722662957) (lf 3228009)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 1695949) (lf 69826438291535)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (lf 7449468967) (lf 1080987069898670284) (lf 1720444884832075870)) (node (node (lf 47832446984199) (lf 131953475846196) (lf 47832446984199) (lf 47832446984199)) (lf 104465886920854) (lf 1826911) (lf 3211553)) (node (node (lf 14966841505) (lf 139652339056726) (lf 14966841505) (lf 14966841505)) (lf 11806208975238779502624) (lf 61029808365607) (lf 3375445))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 8486285992611741450374) (lf 15906513101) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 548899) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 1540282755446358086) (lf 141304358904033)) (node (node (lf 12282159239) (lf 12885450816) (lf 12282159239) (lf 12282159239)) (lf 35738221977645) (lf 15101321431) (lf 3326251)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 581699) (lf 1908841) (lf 3244383))) (node (node (node (lf 7305658333200028598407) (lf 15771762704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876591) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 16107044899) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 136904298930391) (lf 3252619)) (node (node (lf 119307280507029) (lf 15033172035) (lf 119307280507029) (lf 119307280507029)) (lf 851282596235411612) (lf 123710025179297) (lf 3506487)) (node (lf 10805780625) (lf 125907840311429) (lf 1117024664621465828) (lf 3391845))) (node (node (node (lf 756688309476966532) (lf 125354526933016) (lf 756688309476966532) (lf 756688309476966532)) (lf 7315234853) (lf 6510223437) (lf 1745077)) (node (node (lf 99516339658901) (lf 1376363) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125476) (lf 6376087635) (lf 3178773)) (node (node (lf 12550627475) (lf 117661971955796) (lf 12550627475) (lf 12550627475)) (lf 12953575607) (lf 59930162520101) (lf 3227973)) (node (lf 303139) (lf 963883583311200390) (lf 110016382146554406048989228) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 7047012361) (lf 1080994218402152652)) (node (node (lf 95118293082253) (lf 16644243480) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 6510223377) (lf 1007707)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (lf 12685058213) (lf 794715) (lf 3326231)) (node (node (lf 88521223397525) (lf 15772319828) (lf 88521223397525) (lf 88521223397525)) (lf 12819325111) (lf 13134568226422340206628) (lf 3457353))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 1794255) (lf 140203907735783)) (node (node (lf 927837190414786694) (lf 131951865233436) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 5839151123) (lf 141304358887647)) (node (node (lf 100615582834835) (lf 13087719478) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 69825498701903) (lf 3227941)) (node (node (lf 14966546575) (lf 131956428636256) (lf 14966546575) (lf 14966546575)) (lf 1441187618913386528) (lf 13208364209916567142438) (lf 3539285))) (node (node (node (lf 4765048839) (lf 11275468816) (lf 4765048839) (lf 4765048839)) (lf 128104984289447) (lf 1062963875027648652) (lf 13577312605488510992432)) (node (node (lf 1812127763) (lf 14362001443) (lf 1812127763) (lf 1812127763)) (lf 11216124826914795126800) (lf 122610110881991) (lf 141303956119745)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 4094074925) (lf 17114587355) (lf 3326257)) (node (node (lf 53330676293661) (lf 2031723) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 1621357445551800420) (lf 3408225))) (node (node (node (lf 13745036271621) (lf 10200834072) (lf 13745036271621) (lf 13745036271621)) (lf 1925293) (lf 16040714439) (lf 1007699)) (node (node (lf 46730922074117) (lf 17046986878) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607889) (lf 136903762026649) (lf 3416479)) (node (node (lf 7969714099905612644488) (lf 15436636262) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956087) (lf 1153045214564909264) (lf 3211583)) (node (lf 15101075617) (lf 6912860231) (lf 876643) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 10773132750418740527108) (lf 1477237857080344584) (lf 1957999)) (node (node (lf 112710479093893) (lf 11275567132) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 132506252353743) (lf 1007725)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 34638307680295) (lf 6510256157) (lf 3473689)) (node (node (lf 720662262378037388) (lf 123159664394326) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200551833775) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 44532435656713) (lf 1376419) (lf 44532435656713) (lf 44532435656713)) (lf 16040452263) (lf 1531270608053633044) (lf 140754603065534)) (node (node (lf 14429659287) (lf 125356540198966) (lf 14429659287) (lf 14429659287)) (lf 12685107355) (lf 12913288357932669026382) (lf 3309863)) (node (node (lf 14966841487) (lf 15301697636) (lf 14966841487) (lf 14966841487)) (lf 1153027620231151792) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 7449747535) (lf 141303419363561)) (node (node (lf 10403111059) (lf 15301640227) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 999917878962077846) (lf 1157564758855778496)) (node (node (lf 18143619751945) (lf 131954281152576) (lf 18143619751945) (lf 18143619751945)) (lf 106115557187741) (lf 17114587343) (lf 3473717)) (node (node (lf 53330676293649) (lf 16644964464) (lf 53330676293649) (lf 53330676293649)) (lf 5704818693) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 16040714383) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 1376323) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 1117012018962530456) (lf 3383707)) (node (node (lf 972865490711117960) (lf 1925315) (lf 972865490711117960) (lf 972865490711117960)) (lf 11732417495893935570990) (lf 9445746397715736690848) (lf 3408193)) (node (lf 106113677893777) (lf 56630687948871) (lf 1941613) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 745549) (lf 69826572574799)) (node (node (lf 9731956871) (lf 10469531676) (lf 9731956871) (lf 9731956871)) (lf 4228259887) (lf 123709085556881) (lf 208915397443644)) (node (node (lf 47830433718279) (lf 126455917625396) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036711958) (lf 696349) (lf 3244315)) (node (node (lf 10805797015) (lf 15772336214) (lf 10805797015) (lf 10805797015)) (lf 1581121) (lf 61029942616135) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360903) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 82209907429036952849055752) (lf 12215148598) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715618958) (lf 1761367) (lf 141304358969585)) (node (node (lf 12282159251) (lf 131953610063926) (lf 12282159251) (lf 12282159251)) (lf 35738222026805) (lf 15101321435) (lf 3244331)) (node (node (lf 999903581619568782) (lf 139653278580836) (lf 999903581619568782) (lf 999903581619568782)) (lf 1153027620096835744) (lf 127558852591782) (lf 3277149))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 7449862223) (lf 141303419314353)) (node (node (lf 29138736029715) (lf 1925155) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 123709622509781) (lf 3187075)) (node (node (lf 1261021641035644936) (lf 14228676692) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557073053) (lf 6510338081) (lf 3408183)) (node (lf 10805813393) (lf 97926681115943859833552900) (lf 132506789388457) (lf 3309923))) (node (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 7583965263) (lf 2039989)) (node (node (lf 99516339626131) (lf 15033761888) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 745555) (lf 3457297)) (node (node (lf 10537361555) (lf 2031811) (lf 10537361555) (lf 10537361555)) (lf 12953575611) (lf 1876069) (lf 3522881)) (node (lf 123708011454617) (lf 127007486173319) (lf 7584194637) (lf 3178861)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 1679555) (lf 69826438291503)) (node (node (lf 13892722831) (lf 125354795368476) (lf 13892722831) (lf 13892722831)) (lf 4228243471) (lf 1080978823360118928) (lf 1720444884832075838)) (node (node (lf 10256632912558071889926) (lf 16644472884) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12752183462) (lf 53332690034775) (lf 3244321)) (node (node (lf 10403111055) (lf 125359358771296) (lf 10403111055) (lf 10403111055)) (lf 1441187619047702576) (lf 61029808136231) (lf 3391829))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 8486322024707295297670) (lf 14027432077) (lf 62129856946257)) (node (node (lf 7674638256168252850316) (lf 1597475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 1540282755446358038) (lf 141304358904001)) (node (node (lf 14429642887) (lf 13087801408) (lf 14429642887) (lf 14429642887)) (lf 35738221977629) (lf 140202833862863) (lf 3178801)) (node (node (lf 18143888220177) (lf 16644882534) (lf 18143888220177) (lf 18143888220177)) (lf 680003) (lf 62129454243941) (lf 3293535))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 15944596496389) (lf 16107462768) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 123709622509721) (lf 3260675)) (node (node (lf 119307280507017) (lf 15033983072) (lf 119307280507017) (lf 119307280507017)) (lf 1564735) (lf 141302345490641) (lf 3522871)) (node (lf 12953329817) (lf 954875284410613892) (lf 1080992019110461608) (lf 3424613))) (node (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 7583965261) (lf 17249018089)) (node (node (lf 117108525703317) (lf 1925288) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136125460) (lf 8255168603) (lf 3227925)) (node (node (lf 981886983818403986) (lf 123159530176596) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117047) (lf 59930430971973) (lf 3342661)) (node (lf 319523) (lf 1035941177349128326) (lf 132507057823949) (lf 3244399))))) (node (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 5436383241) (lf 1080994218402152620)) (node (node (lf 112710479126669) (lf 139648178307096) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 7583965201) (lf 1007675)) (node (node (lf 117108525670533) (lf 105565196386356) (lf 117108525670533) (lf 117108525670533)) (lf 12148056213) (lf 745557) (lf 3375385)) (node (node (lf 86322065875085) (lf 131955623329876) (lf 86322065875085) (lf 86322065875085)) (lf 140200551866551) (lf 13134550210374361710628) (lf 3490121))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 10846928735012479320070) (lf 1925327) (lf 132507192058063)) (node (node (lf 1187857) (lf 16644276252) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 1744981) (lf 141304358887615)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (lf 4228358203) (lf 69825364451415) (lf 3309861)) (node (node (lf 14966841499) (lf 16644833376) (lf 14966841499) (lf 14966841499)) (lf 141300197744817) (lf 13208364209366475784230) (lf 3359063))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (lf 128104447402121) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 82814444134824463330082835) (lf 14362632278) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 119311441649815) (lf 141303419248833)) (node (node (lf 18143619768341) (lf 126456722931776) (lf 18143619768341) (lf 18143619768341)) (lf 4094074909) (lf 140202699579599) (lf 3375413)) (node (node (lf 35736342700049) (lf 2031851) (lf 35736342700049) (lf 35736342700049)) (lf 5704884293) (lf 132506789404901) (lf 3440993))) (node (node (node (lf 1677795333) (lf 10939990040) (lf 1677795333) (lf 1677795333)) (lf 1433763) (lf 13893165199) (lf 1007667)) (node (node (lf 46732801155093) (lf 12080971828) (lf 46732801155093) (lf 46732801155093)) (lf 8855234388183685070992) (lf 136904298930329) (lf 3449251)) (node (node (lf 972865490711134356) (lf 876611) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823350956079) (lf 1013431976446263456) (lf 3277119)) (node (lf 88521223381137) (lf 6912925767) (lf 1007723) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 10773348923200854310916) (lf 1477237857751449608) (lf 69826572574823)) (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 123709085573265) (lf 8255283261)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 794701) (lf 3490073)) (node (node (lf 846764701413228692) (lf 125358687682646) (lf 846764701413228692) (lf 846764701413228692)) (lf 17114325175) (lf 1892455) (lf 3244363))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (lf 100616656707719) (lf 1679437) (lf 140203773452495)) (node (node (lf 44533509398537) (lf 12080021539) (lf 44533509398537) (lf 44533509398537)) (lf 12819226767) (lf 119311307415701) (lf 140754602934462)) (node (node (lf 100615582834823) (lf 126456051843126) (lf 100615582834823) (lf 100615582834823)) (lf 12819325083) (lf 12913288357382577635406) (lf 3326247)) (node (node (lf 855771900466610318) (lf 15772450916) (lf 855771900466610318) (lf 855771900466610318)) (lf 1153027620231151776) (lf 130857454854342) (lf 3490135))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 6375989319) (lf 141303419363537)) (node (node (lf 84672462880915) (lf 15302156388) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 122060287959190) (lf 1157564758318907584)) (node (node (lf 10330320810210796666888) (lf 16644571200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916399665309) (lf 9371954918371161194702) (lf 3506485)) (node (node (lf 10625756950164750401552) (lf 139654083887216) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 6778560517) (lf 132506789404841) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 1666398938913718322)) (node (node (lf 86321931657363) (lf 1597608) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 1117015867454570648) (lf 3211529)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 11732696719620923932718) (lf 1153045214162190496) (lf 3440961)) (node (lf 123705863938193) (lf 47834057990151) (lf 7584194661) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 745551) (lf 69826572574767)) (node (node (lf 96216999387271) (lf 116558702215196) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 132505178579089) (lf 2089087)) (node (node (lf 47832447000599) (lf 12080472116) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 630813) (lf 3277083)) (node (node (lf 12819112091) (lf 131955757547606) (lf 12819112091) (lf 12819112091)) (lf 35738356260913) (lf 61029942616103) (lf 3457359))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 893005) (lf 9372026984762365821102)) (node (node (lf 97316511015053) (lf 12885426211) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 52232641470535) (lf 141304358969569)) (node (node (lf 14429642899) (lf 16644489270) (lf 14429642899) (lf 14429642899)) (lf 4362575931) (lf 123710025162959) (lf 3260715)) (node (node (lf 999903581619536014) (lf 15435915366) (lf 999903581619536014) (lf 999903581619536014)) (lf 1597507) (lf 1071984270166769830) (lf 3342685))) (node (node (node (lf 13355901063) (lf 125353990062096) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 7449731087) (lf 9445818464107210014928)) (node (node (lf 46730922074131) (lf 1335403) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 136903762043093) (lf 3195139)) (node (node (lf 1261025489527685128) (lf 14362001475) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996946589) (lf 1585320401457250336) (lf 3424567)) (node (lf 12953329821) (lf 125908377247941) (lf 136904835899561) (lf 3342691))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 5436465169) (lf 1876181)) (node (node (lf 117108525670547) (lf 15302197348) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 1007707) (lf 3391763)) (node (node (lf 12550643867) (lf 17046683715) (lf 12550643867) (lf 12550643867)) (lf 140200686117051) (lf 59930430972003) (lf 3547567)) (node (lf 123708011454609) (lf 127008023044231) (lf 7584194605) (lf 3244397)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 11745222791) (lf 126454307012636) (lf 11745222791) (lf 11745222791)) (lf 7449600047) (lf 5839167571) (lf 1720444884831944766)) (node (node (lf 10256777027746147745798) (lf 139650057355316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12752183446) (lf 69825498701915) (lf 3326241)) (node (node (lf 12819062935) (lf 126458870415456) (lf 12819062935) (lf 12819062935)) (lf 1441187619047702560) (lf 13208364209916567371846) (lf 3424597))) (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 97318121824421) (lf 15906480325) (lf 62129856946225)) (node (node (lf 7674638256168252850312) (lf 1335363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 1540278906820018198) (lf 141304358772929)) (node (node (lf 14429905047) (lf 116561118134336) (lf 14429905047) (lf 14429905047)) (lf 4362575925) (lf 15101321423) (lf 3211569)) (node (node (lf 35736342732825) (lf 139653412798566) (lf 35736342732825) (lf 35736342732825)) (lf 811075) (lf 7047274597) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 16644177936) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 29139004497941) (lf 2031651) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 136903762043033) (lf 3293443)) (node (node (lf 119307280490633) (lf 15301640259) (lf 119307280490633) (lf 119307280490633)) (lf 35738356244535) (lf 141302345441489) (lf 3359035)) (node (lf 15100813465) (lf 1026937276495052932) (lf 1925227) (lf 3457381))) (node (node (node (lf 86321394720901) (lf 10201423896) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 5436448785) (lf 17249018073)) (node (node (lf 99516071190661) (lf 16107503728) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 6376087579) (lf 3326229)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 12953575599) (lf 59930430971941) (lf 3375433)) (node (lf 417827) (lf 5436399685) (lf 132507057823917) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea4e9c3e70975 0x1f1a4eac3ed0a42 0xc224ebc70b1036 0x876082821d06ae) (w 0x276608282170611 0x12f24edc6830d3d 0xa1c0c549dd893e 0xe0413749df850a)) (q (w 0x199434f49e186ee 0x1f6e41287da93c7 0x1e9c26049e5900a 0x55c4f3c7070dda) (w 0x27ae07382fc93d3 0x151c26549ed85d6 0x27be41887a68a8f 0x27ce26089f18efe))) (q (q (w 0x1c1c4fac8310ea5 0xbac0a9831513ef 0x208a4fdc0e713f3 0x1c8410749fd904a) (w 0x27fe00186d30daa 0x292500c2430755 0x45c0a94a038566 0x281e307869c940b)) (q (w 0x12f4504c9ef0e0d 0x1a7c33383149417 0x1b9c37488350eb6 0x12f2506c7ab0f5e) (w 0xbac18a4a0f8cda 0x284e09684ce9423 0x208450ac831105d 0x48c0948016942f)))) (q (q (q (w 0x201250dc07f1433 0x37c17e4a1d93fa 0x2886336833d143f 0x9ba511c1df02d5) (w 0x5aa512c37506fe 0x15c42cf4a2783ba 0x1e9c418879a9453 0x269c0f2894e9457)) (q (w 0x1bb4408866e945b 0x28be412876c9023 0x1f0a518c81f0f19 0x155c4178a339062) (w 0x28ae51584ac946b 0x1d2a51bc39104dd 0x1f0c2ab4a399036 0x1ba43e585569477))) (q (q (w 0x289c4a14a3d8ee6 0x1aba51fc16b03be 0x290e2a58a418706 0x29163f5880b0f59) (w 0xc6a523c9f50e8d 0xe3c18f4a49871e 0x2936412879c9497 0x23ac4a785d71289)) (q (w 0x28ce51987a6949f 0x1d223e5c7cd0f95 0x1a0c34d4a51945e 0x1e7e40d879e94a7) (w 0x1e8c374874f05fd 0x295e29d84ce94ab 0x12ec52cc6650d35 0x2976341869c94b7))))) (q (q (q (q (w 0x1a7a51eca3d0749 0x29863418a5f86ca 0x1daa531c23300b5 0x207c3894a659062) (w 0x1bb43b583a28e27 0x20c44104a67905e 0x476380811c94d3 0x6ba380c9f50ed5)) (q (w 0xb4c1374a6b83a6 0x29be17083b494db 0xbfa538c1d30361 0x20c44014a7385d6) (w 0x262253bc7e514eb 0x201253cc91d0206 0x27943254a7b904a 0x1ce43df879094fb))) (q (q (w 0xc8253fc25d0832 0x115c52d4a81845e 0x844184445388a6 0x296e1ae831e88af) (w 0x2a0e0ee83830765 0x1cee12e86e30e75 0xc6a542c9e30975 0x2a261bd8a87845e)) (q (w 0x16a545c383036d 0x152c5094a8d845e 0x2a3e30786a09427 0x1c120cdc19b099d) (w 0x9fc13747058dc6 0x2a4e41287489523 0x25d64708975002d 0x1e8c54ac7cd0e9d)))) (q (q (q (w 0x295652a84ac952f 0x202c3d04a9985d6 0x161c2568a9b8fbe 0x2a7e0ba80ce953b) (w 0x8ac18d4aa181ee 0xe1e1c3826e9547 0x1a82532ca65105d 0x29441d24aa594ce)) (q (w 0x2aa63e687a2954f 0xc7a555ca970959 0x7d449f4aad86f6 0x7a44a14aaf92fa) (w 0x8141284ab183d6 0x7ac0b24ab38406 0x2ade41887e4956b 0x19b42564ab98fb2))) (q (q (w 0x1ce639c825c9577 0x2af60ef85410ad9 0x1a7453aca75105d 0x2b0617083b2957f) (w 0x2a2e0f285411515 0x12f2533ca67140d 0x49c00b4ac393c6 0x256450c4ac58262)) (q (w 0x22d2563c12d118e 0x5a564c2050642 0x25e449c812f024a 0x2b36380839e9597) (w 0x2b3e3768753062d 0x209a51cca39104d 0x294417e4ad19036 0x2b56402864a95a7)))))) (q (q (q (q (q (w 0xc4a56bc9f51041 0x1dac1cf4ad986ca 0x1b0c2f7898695b7 0x1a54285893f12fe) (w 0xaa415183aa95bb 0x3e4077801695bf 0x24fc35c898a95c3 0xd94566831295c7)) (q (w 0x28be517882295cb 0x2b9e42882c10749 0xd1c56f81e9112d 0x28e417d4adf8666) (w 0x3e40b64ae995ba 0x2bb611888f095d7 0x6bc23185010a9d 0x1bac4164501836e))) (q (q (w 0xcf40e28ae48a9f 0x106451887fa95df 0x1ebc5424af18c3e 0x1d6c37386e9106a) (w 0xd9429183130eae 0x2a161a183a48dd3 0x20d43d5c81b0f55 0x297c57ac4bb15e7)) (q (w 0x148c37486670cda 0x2bde40d87828dd3 0x2be62ab840f0f8e 0x153e3ae854f0d29) (w 0x20d43abc81b0ead 0x2bf634f831315f7 0xc39a88190db1 0x2c0617582fa95ff)))) (q (q (q (w 0x1612581c8190f1d 0x148c25d4b058cc6 0x1e744128780960f 0xe8a585c4091613) (w 0xbac1894b0d86ca 0x6c41978392961f 0x1b8c3704393836e 0x1b8e33485828dc3)) (q (w 0x19cc588c50b10e9 0x1ebe3e687ae9627 0xd945874b158eb6 0x2c662418556962f) (w 0x251258dc373075d 0xd745874b1d8796 0x2c861e183fa963f 0x2c8e02c854b08c6))) (q (q (w 0x24d2592c3330761 0x12ea593c92d0bde 0x29441cf4b29893e 0x1aaa596c2fd1657) (w 0x195a591c5ad1646 0x1aaa597c65f0506 0x249a262c681098a 0x2cbc3054aed95da)) (q (w 0x118c1fd4b2f8cae 0x13aa599c6ab1663 0x1a5259ac6810ce6 0xcfc1d28b37945e) (w 0x72c19f8ae49673 0x2c5418b4b3b85d6 0x45c17584c1167b 0x1a525a0c523167f))))) (q (q (q (q (w 0x1f343c34b438bee 0x2d1631f86948f0f 0x2b92388c6eb0e21 0x23c4118892705d6) (w 0x2d1e11081cb067e 0xed41d983551449 0xd341d74b4983ae 0x2d2e169826f144a)) (q (w 0x225c5a6c1d71692 0x2614102822d0a22 0x2d462448556969f 0x2d1c49f8b4f11e1) (w 0x262c3398675121a 0x2d1e5918b130ce6 0x223a5a5c1d71695 0x19c44894b4f81c2))) (q (q (w 0x2d560eb83ae96a7 0x1b6636d86d90005 0x23da32bc4710cad 0x142c5a346db8ce2) (w 0x197c21d860a968f 0x5dc0d94b578cb2 0x2d6e1e5891296b3 0x24b25aec73b1001)) (q (w 0x1bac3ae4b5f8796 0x2d86116826e8ebb 0x29ca5b1c1770321 0x1bac3a84a7381ce) (w 0x2bfe57f825c96cb 0x10325b3c7810811 0x120c2044b698296 0x1cd639a825c96d7)))) (q (q (q (w 0x10625b6c6630b05 0xd2c137478f8f1e 0xd5c1a7826e96df 0x20264058808869f) (w 0x146c35947c98f92 0x170c2044b7186ba 0x19d448f4b738796 0x2dde0bc850296eb)) (q (w 0x20943844b798a8a 0x1f6c3c04b7b8e92 0x192c375880e96fb 0x39c17f46eb8eea) (w 0x1e16405878496ff 0x39c5a74b818e1a 0x2c2658484ac969f 0x297a5c1c1a50171))) (q (q (w 0x1d4c4178ad90cce 0x5dc1984ad98dda 0x2e1e0348844970b 0x224a5c4c3c50959) (w 0x1c225c5c1cb0382 0x2e3e2568b8d949a 0x1b4e36a86d30005 0x1d1a36ac1750365)) (q (w 0x282425f4b9193de 0x2e4e24f8117140a 0xbac5cacb3d097d 0xdf43564b97822e) (w 0x2e6e08684c09733 0x2dfe0fd81ff16fd 0xeaa5cec671131d 0x8c44754b9f83c2))))))) (q (q (q (q (q (q (w 0x2e8e11889029743 0x1dbc385c81b0e15 0x22a25d3c153174b 0x2c1a5d4c8910dd2) (w 0xd845ae4bab893e 0x1a6c34f829f0c3e 0x2eb6033815896bb 0x2ebe25f866d062d)) (q (w 0x2eba5d8c66d097d 0x55a5d7c7530f4e 0x25fa5d9c3a5174a 0x1a542f78bb58ce2) (w 0x1ad419f8821130e 0x2ebc4c58ae30dda 0x2e5c08b8b410cca 0x2ede1c786b29683))) (q (q (w 0x2bb25dcc0e302b1 0x2c4c11083e11682 0x142c5a38675121a 0x24fc59d898a9683) (w 0xeaa5ddc6c30d6a 0xccc44b835d03ae 0x1b3c56e85110626 0x154434b8b3b0d06)) (q (w 0x8c44938bbb05d6 0x2dc41cf4bbd8442 0x2b8c0e5833f0aae 0x192c15b8bbd1316) (w 0x208c3b787c7100e 0x1bb437286e70ea6 0x17bc3bf87810f06 0x249c5dd898712fe)))) (q (q (q (w 0x2c3a372c2210462 0x1acc1ae86e7959a 0x2b8c19f81cb0a96 0x642376c97b1316) (w 0x289404280b90346 0x81c57483330756 0xb7c44b81d704aa 0x2cec34186cf0a22)) (q (w 0x1a442886ed0d2e 0x170c372840f00ba 0x261c241867112fe 0x8c449382eb1776) (w 0x24345a38b4111e2 0x8142a883e1130a 0x2c4c2d685ab0442 0x1402372c6750a16))) (q (q (w 0xc4c18b835d021a 0x1bb60ba818e8a03 0x2f2574c46707f5 0xcfc3734b13810a) (w 0x1c3c54a82fc8dcf 0x28cc2ab4a9582a6 0x55a59dc4c11467 0xb7405e4b419702)) (q (w 0x2dc61c486b2968f 0x1b925d0cba11241 0x120c59d46e58ce6 0x2ef6418877e9777) (w 0x24d45d584831465 0x162a519c523124e 0x2ea5d5c7cd0fc2 0x1ba449a4bbf80e6))))) (q (q (q (q (w 0x286c05d4bc1932e 0x212450dc39300f2 0x6ec0e281cd1752 0x81411086e91466) (w 0xe5434b83c307c2 0x226450d88529467 0x286e1ca81c5039a 0xb044298079017d)) (q (w 0x286e50d83a3056e 0xb0444c81e710a5 0x6ec57283a3067a 0x1d4c418876b1436) (w 0x24a41758365162e 0x116c23182051466 0x1641e183fb08ce 0x8841f08bc10d2e))) (q (q (w 0x286e1758aee8ea7 0x2b84519c1d302cd 0x23ca5d4c8a915df 0x2ba42804bc180ee) (w 0x88441188250eaa 0x14060ee80590786 0x8e4570824302d9 0xd1c56f83ab112e)) (q (w 0x7742808add0666 0x1ba457e893f06ba 0xf0c1f082050442 0x19fc338855100b2) (w 0x262c291868305d6 0x1b94285867312f6 0x170c241840e8a03 0x20944c3805d0f02)))) (q (q (q (w 0x24fc41186c3144e 0x225c1a38a1b15ba 0x25fc341812d15de 0xf8410282211316) (w 0x19cc33880590786 0x1b94280850b0cfe 0x1ba628589268a03 0x23c2280c6730a02)) (q (w 0x2b763398a1b8a16 0x2b7256fcb2b05f5 0x14062808aef8462 0x13261e184c91661) (w 0x2cae2fb83450d29 0x28c620c8a310f71 0x1fc5df452f8a5e 0xcb61968358977f))) (q (q (w 0x58c0ba8077002d 0x2f1615580a49787 0x5c50c81750361 0x118c22d8467177e) (w 0xb041d04a198786 0x2f1e33889b0977f 0x12fa5e4c3471125 0x2b845e14bcb962a)) (q (w 0x2f0e339893e95c3 0x2f3628585010d72 0x2ba602c83c315d1 0x73444b8a1910a1) (w 0x225a5e7c1bb038a 0x2f4e0e98bd18a22 0x20c450c876b15cd 0x4340918baf02fa)))))) (q (q (q (q (q (w 0xd745e981b7036a 0xfec2128bcf0dce 0x8141108673130e 0xcfc02c83c307c2) (w 0x1b942d68ae916e2 0x2f3428585010d6a 0x28643398aec9433 0x19cc4bd4a198a16)) (q (w 0x2cc42858a1915cf 0x284a50cc0590786 0x1b942808a1909be 0x2866339890c8a03) (w 0x140433a8ae98a16 0x29c40e98ae08a03 0x2bb61a88b6e95c3 0x243449f87531315))) (q (q (w 0x16410282390a16 0x2cc62858bd08ea7 0xd545984b6f869a 0x2dbe2138b6f04de) (w 0x2cc40f48b4b0769 0x1aac597875316de 0x109c20d846308b6 0x1a0433884df07f6)) (q (w 0x81411c86750ce6 0x16b42d580590786 0x1912280c5010dca 0x23c2372c69b14ea) (w 0x8b456e47538ce6 0x1a02280caef0a02 0x2d2e4d48aef89ce 0x2d2c1e184c51665)))) (q (q (q (w 0x127c5cb44c580b2 0x2d2e52382fc9667 0x1c061d187010631 0x262a5b7c5410d55) (w 0x136c270899b1666 0x24e45ba83e10d02 0x2c8c11088871352 0x16ac2d68501098a)) (q (w 0x12b2262cb231746 0x209c3d186950cca 0x1d2c3a7881b0f9a 0x17bc07389ed0796) (w 0x19c433989b51316 0x273c48182311272 0x1b144a8833f0d82 0x16ae26285011352))) (q (q (w 0x145418b810d1751 0x8843a488250eaa 0xbac02c83c3040a 0x266c24f8b948e97) (w 0x59c03b810d158a 0x3a445481eb02da 0xbac3a582fd01a2 0x262c48182311272)) (q (w 0x16ac44384e70ce6 0xf841028221067e 0x26a436289510786 0x12ca2d5c4c50a02) (w 0x198c2c1874b878a 0x2c8e22d8566958b 0xe922d5c5ab16e9 0x6fc1d24b33974e))))) (q (q (q (q (w 0x145444d4b758686 0x2e540868ae1172f 0x127c102822105d6 0x2e8e41887d895c3) (w 0xfec231846715c1 0xf0c1f08a13131a 0x23d4118892b00b2 0x2444339897d0cfe)) (q (w 0x13142d586b70cea 0x152c4c643fb8a02 0xc5c1ae81170d66 0x1d244128755161e) (w 0xbac1fd887913da 0x19d44be8911067e 0x23d4118892b0ce6 0x16ac35b86b91286))) (q (q (w 0x14042d68221098a 0x1316095831e87f7 0xbfc2d5c66b0b09 0x1ddc40d87510fba) (w 0x19623a4c82d104e 0x13aa3a8c65f0876 0x2afc3224ae187e6 0x167c33186a2957f)) (q (w 0x2e9e334859e8d47 0x121c2074ba9897e 0x2f3605181b4975f 0x1a6a5e7c09b017d) (w 0x2e8c4174bd18c1e 0x1a6c53a8648905f 0x2f5640d883497a7 0x64a5ebc5c90b69)))) (q (q (q (w 0xc744824bd9810a 0xa041734bdb8cea 0xb9e1d983af054e 0x1f725eec7810821) (w 0x162c568c69515a2 0x2f8629b84ca97bf 0x2f8e1d981f106b5 0x9ba5f2c5310995)) (q (w 0x1aba5f3c34d06aa 0x2c742564be98a82 0x1a5453487e497d7 0x29a62b885ef0b42) (w 0x2fb62d28a45097d 0x1f9a5f7c1f10769 0x1641904bf1904a 0x81c1844bf380ae))) (q (q (w 0x2fde232863697eb 0x29fa5fccb7d0819 0x168a5fdc61b0c3a 0x27c42064bfd8cd2) (w 0x300640d880697ff 0x300e2d087e90c8a 0x29a2602c04b02d5 0x300a534c6830c1e)) (q (w 0x300e2b8860f0bde 0x2f9a603cab90b09 0x30261d983b506f2 0xb3c1378be71635) (w 0x1f7258dcc0905b6 0x2a6c2c147dd9036 0x2f565ea87e89817 0x28925e9c68317a5)))))))) (q (q (q (q (q (q (q (w 0x30361d783b505b6 0x1e723f5c80b0fd5 0x2d6c256479d97e2 0x4cc5644bf1893e) (w 0x123429b856c981f 0x304e29885689823 0x2f7a60ac5ef0d29 0x162a5efc3cb0bde)) (q (w 0x2eac3d14c17880e 0x43419047a38bde 0x1f7a60cc2211757 0x9c0b347df9016) (w 0x17343404c1b82d6 0x1e0a60fc6c1183b 0xb6451247839802 0xc7a600c3af076a))) (q (q (w 0x16d2610c35d021a 0x30961108c2387c2 0x9ba5fecbfd097d 0xdf418e4c2786e6) (w 0x30ae26a84ce9853 0x30b601380290611 0x26025fac0d117e9 0x265a617c9870c1e)) (q (w 0x2e8c3d34c3187ce 0xf9c1e584bf0b0e 0xa9454847a78ae2 0x2e8e02685b49523) (w 0x1ab2619c4870821 0x30d64f083b3054e 0xeba370c6e10005 0xc8261bc33306ba)))) (q (q (q (w 0x26c0db4237846e 0xe1e1c683869873 0xc8261dc2ad0639 0x103a61ec31f0552) (w 0x183c3248c3f8f06 0x15c42d04c41890e 0x311629c84ce9887 0xc6a584cb090819)) (q (w 0x31261108c4786ba 0x208e4118a7b0c89 0x1dd253dc60d0d65 0xaac0db47758eee) (w 0xc6a155c38b0636 0x121c32547778546 0x31361c3831e9897 0x64a627c4990181))) (q (q (w 0x15c42d1402f805e 0xf9c5f64c5187ce 0x14405c4c538c1e 0x28941d94c558096) (w 0x2ef42064c5783ca 0x1f9662883cb0fca 0x12b25dec0550639 0x206c3f447a38f46)) (q (w 0x206e1858c0e8fd3 0xd6e12f826906b5 0x1dde1bc87770765 0xc6a62cc9f1081d) (w 0x1a0c5ef4c5b86f6 0x317e1a1889098bb 0x1aba630c343113d 0x2c0c3bd4c6386ba))))) (q (q (q (q (w 0x4ac5254b038832 0x2dc451b86ae98cb 0xb6c1da4a378c4a 0xe243574c6786a2) (w 0x11b45014c6984de 0x2f160288bc49407 0x18d231cc5eb0c71 0xf0c1fc46358bd6)) (q (w 0xff61e183fc87f3 0xf7a1eec3c107b9 0x81411c43c18782 0x8f6102823c8473) (w 0x18da11dc2050475 0x17a430243df8bd6 0x18262f486088c0b 0x182a303c5e90c0d))) (q (q (w 0x80c10f460b8bd2 0x18de1018a90843f 0x17ea548c5eb17ed 0x7f411345fb8bc2) (w 0x8a60fe8228844f 0x8321eac3b907a9 0x178c310420d83f6 0x188e2f186228c43)) (q (w 0x15ca30fc5e30c3d 0x7ec10745738bca 0x2a2609d8a88841f 0x3142565c8e51595) (w 0x7846004bf78b7e 0x300e2de8c029803 0x3172534c5bd14d1 0x14a42294c518b86)))) (q (q (q (w 0x2f7e2e18bde88a7 0x2fea629c5c118a5 0x17046204bfb8bc6 0x27fe0fd89fe9883) (w 0xa36fc6df0005 0x1b7400146d78dae 0x1b7637b80c68007 0x972063c6f9018d)) (q (w 0x1ccc12e46f78e62 0x97639b825c8df3 0xca2398c75f0651 0x1e2c20c43298ec2) (w 0x1cde3c684188e67 0x10623afc7910831 0x1e5422c44198f26 0x11663cb84588ec3))) (q (q (w 0x15ca3c5c7d30ae5 0x1f442b9478d8fae 0x15ce3ea85728f23 0x19ba3c9c8130cdd) (w 0x20543374795902e 0x1cc641887308cdf 0x1b723b0c8310ec1 0x209419446dd904a)) (q (w 0x1e4e41287928653 0x116237ac80b0de9 0x1f3438744599016 0x31e3e680c68e1f) (w 0x1cca37bc81d0ded 0x207c3914733903a 0x1b5e40f86d68e47 0x1cda37cc81f0df1)))))) (q (q (q (q (q (w 0x207c3c84737903e 0x1bf640c86fc8f23 0x1caa392c8190e49 0x20643bd472b9032) (w 0x1e5e40c87f28ef7 0xa3c5c8190f15 0x1ffc12e40038ffe 0x1ef63df87bc84bb)) (q (w 0x1d7a36fc7bf0dbd 0x1da438c475f8f7e 0x1cbe3b4872e8e33 0x1c7a37fc7690dfd) (w 0x1da43a2471f8ed2 0x1da64b680168e8b 0x5a211c423002d 0x25ac00b47bf917a))) (q (q (w 0xede1db80168f9b 0x5a1e1c3c3002d 0x10a400b441d883a 0x1f4647780168853) (w 0x5a3e9c961002d 0x24f400b47d592aa 0x1fce4bc80168faf 0x5a3ffc971002d)) (q (w 0x249400b480b92b2 0x20564b280169027 0x5a40bc873002d 0x242c00b481992ba) (w 0x5e4278016903b 0x10b200ac0150859 0x44216400b8016 0x10b646c87688023)))) (q (q (q (w 0x1f323b4c1f90f7d 0x22fc1db47bf91ae 0x1e36100878c876f 0x1e422b9c2010ae5) (w 0x8043c547918402 0x1f3645687d08f17 0x1f523e8c8cf0fa5 0x22e43eb47d39186)) (q (w 0x1f5e47287f28fab 0x202a3f9c8dd0ffd 0x22d440947ff918e 0x204e46988149017) (w 0x206240ac867102d 0x22c440e48179196 0x5e42180169033 0x2bfa3d3c5bf0f4d))) (q (q (w 0x25d240ec2ef05da 0x271c0058011002a 0x4bc0928974903f 0x20c611885b4904b) (w 0x210e41d875d0629 0x213e16085ef1895 0x1b62439c3e71229 0x12f426084a507d2)) (q (w 0x246c30789149173 0x23661e589b4917b 0x1f6c4fe8ac51829 0x23be42785ef100a) (w 0x242e09781250f99 0x16c2492ca0d13b9 0x2a9c17d493d8462 0xb3416c8c2692ab))))) (q (q (q (q (w 0x10424acc3b5075e 0x2aec17e495d8906 0xc7a4b0ca93149a 0xb341374965827e) (w 0x43c36c496b85b2 0x11e4240841892db 0x316062817088f3 0x1206306851b0d55)) (q (w 0x25c632486990aad 0x33a4bcc711101d 0x3d4553c175026e 0x271c4b5885e9577) (w 0x203c4b84ac591c2 0xbcc18a49718f9e 0x2ab2613c10f15ff 0x317649b8c4b827e))) (q (q (w 0x1042635c54b0995 0x150c40f4c6d8f06 0x34c36f4c6f8a92 0x15c4307859e98e3) (w 0x31d6333831298e7 0x272c00580110fad 0x31e61c183b098ef 0x25463dc0850171)) (q (w 0x8042c288cc98fb 0x11543214c7f83f6 0x25b6089896c9903 0x257c641c5ef0b05) (w 0x1a52642c3b9077e 0x3052643c5e10bce 0x322e4bf8c898d06 0x1d9a1a4c7630691)))) (q (q (q (w 0xdbe193836f04ba 0x1d8e09b813d12e9 0x323614a82970d39 0x3232647c1d718f1) (w 0x31d614a829318ea 0x1cf263cc6bd18f1 0x1ccc3cc4c918dee 0x324e1c786ae8f33)) (q (w 0xc62382c7050831 0x31e264ac2950526 0x10c2d14c7983ae 0xa5c1498c428087) (w 0x113c22a859e992f 0x10e02080429933 0xc523a0c6d90e81 0x189432f4c9b8cd6))) (q (q (w 0x327e2b88582993b 0x32862f385e30d35 0x1a52651c4370b05 0xe7a652c5f904ea) (w 0x2db434a4ca786c2 0x32a6239840e96db 0x32962fc8b051949 0x2c00a80110fa1)) (q (w 0x1acc31286d09957 0x4fc1914cad8d5e 0x1ff63fe861e995f 0x32c62f085e50b05) (w 0x2902659c68b0d39 0x1fe42fd4cb58d7a 0x200430f47f98ebe 0x329e19b8ca6996f))))))) (q (q (q (q (q (q (w 0x5400580110ffd 0x1d9c1b84cb9932a 0x1c2c3b7839e8ecf 0x2e965d281589977) (w 0x32f638687850821 0x1af416d89e10d59 0x33061e7840c997f 0x1aaa661ca150d3d)) (q (w 0x331e35a8cc58c4a 0x1aba664c75d0fdd 0x2cdc1cf4ccb8722 0x149428f875e966f) (w 0x149428f878e999b 0x272c00a8c76999f 0x33462a5898a98ef 0x292a669c54b12ed))) (q (q (w 0x17bc3254cd5827e 0xb6c167826e99af 0x33661f084d285b7 0x2f266dc7db0b05) (w 0x27d418a4cdd85a2 0xab411c4cdf8ed6 0x1a7211cc5b50b5e 0xac431a4ce1942a)) (q (w 0x299a671c6af0d56 0xe243564a678d06 0x339616e82d104de 0x64a673c62b165d) (w 0x26c05e4ce9810e 0xe443564ceb85a2 0x25405c4ced8c5a 0x33c63f4876e99df)))) (q (q (q (w 0xf7a672cce50cbd 0x113c2ab4cf388be 0x55a67ac4730812 0xf246514cf780c6) (w 0x324664882c499f3 0xc4a67dc23d049d 0xc5a67ec3630446 0x1cd436f896d044a)) (q (w 0x11242cf4cff8e72 0x1d43ea4d01889a 0x1fec3104d0380de 0x2fc01280bc8c43) (w 0x1fee21c881e804b 0xc72682c2bd0749 0xfec2d84d078456 0x1a52684c6970b5e))) (q (q (w 0x11941fe4d0b867e 0x13222d4c5a91a1b 0x12142ab44c980ae 0x43418d4d0f8392) (w 0x6c415780a49a23 0x109429a8d138366 0x345e3c988329a2b 0x1b9630786830dc9)) (q (w 0x20cc68cc9fd1829 0x17bc3418abe9a37 0x1eb44048642957f 0x121c636884e9a3b) (w 0x347e2f78b6c98db 0x34863d788390d39 0x310265fc625197d 0x1341fe4d2387ce))))) (q (q (q (q (w 0x13740968a569a4b 0x34a62f6858c9a4f 0x12f25d1c04b1745 0x12c0b44d2b93de) (w 0xcfc68f4d2d8642 0x34be33284bc9a3f 0x6ba698c07302d9 0x27bc4ee4d338136)) (q (w 0x34de09984d09a6b 0x192a69cc6b50d01 0x30d45f34d3b8912 0x118c1fe4c3586aa) (w 0x5aa69ec4d1099e 0x1b40ed8d3f8252 0x18441f2859e9a83 0x59c024816c9a87))) (q (q (w 0x274c240859e9a8b 0x1af45414d4787ce 0x352628d86ae9507 0x1f326a5c3550755) (w 0x16c26a6c0ef01f2 0x58a280c5af0a02 0x30ea6a7c0f900e6 0x4ec3e64c3b8562)) (q (w 0x2ef418f4d51826a 0x354e2348634977b 0x2d226aac3e70981 0x19126abc34d12d6) (w 0x1b826acc60d056e 0x106445c8111022a 0x114c3b04d5b8f1e 0x28544f7861507c6)))) (q (q (q (w 0x1d86522859e88a7 0x29142d14d5d8982 0x29d653a86429abf 0x30026b0c60f17a2) (w 0xa9c5f34d579aae 0x75c1c183af0d62 0xe1c3574d639692 0x2a761e58a9c9acb)) (q (w 0x1aba6b3c5710b7e 0x1a46194d698d72 0x27bc55b8ba89ad7 0x34d669a87069753) (w 0x2ea46b6c77f081d 0x104457b88349adf 0x35ce5ea869c9ae3 0xf2c605cc0b0959))) (q (q (w 0x1b8e37184ac9aeb 0x35de2b885bd0b09 0x21326bcc117097d 0x6ec0f7815700d2) (w 0xebc19786369af7 0xbac17e4637876a 0x35fe1b289769afb 0x22526c0c6c50ad1)) (q (w 0x19cc4a981790a2a 0x36160fa8d809b07 0x256a6c3c07715d5 0xe0c6b44d898a16) (w 0x363606f81529b17 0x254a6c7c1cb02a5 0x24ea6c8c50b0ce6 0x15a46c086b71afe)))))) (q (q (q (q (q (w 0x148c1b28a0c9aff 0x364e2ec88ec9b03 0x10242418d9592de 0x1e141dc83bb0b76) (w 0xe745a2869c9b2f 0x1db44198821168b 0xbac19f87931022 0xd9434183bf077a)) (q (w 0x366e6c8895a9b33 0xeec6bc4d9d89ce 0x139c6c24d9f877a 0x368654b82fc9b0b) (w 0x6da6d1c62d0d61 0xeda6d2c6b10566 0x35e44ab4da781fe 0x36ae24c856a9b53))) (q (q (w 0x1a0c1b2881115b5 0x15940dd86bb12ee 0xbac1df83bd0ace 0x360c4b94dad867e) (w 0x28e05181b69b07 0x2c8a6d7c4d91425 0xeec25f4b238a6e 0x14f43584db1877a)) (q (w 0xeda6dac62b1b67 0x12346dbc0150016 0x2af635d8abc9b73 0xbf26ddc05d0819) (w 0x7740b34dbd81d2 0x36e62498db89b7f 0xc226d3c0cb1b4d 0xb1c62b46378c6e)))) (q (q (q (w 0x22fc31b835115da 0x14fc051463792d2 0x37062a086b08147 0x370e315854d0d61) (w 0x15b26e2cb6505f9 0x2d943f14dc7891e 0x282650481529b93 0x13426e5c1dd075d)) (q (w 0x59a231c4cf08c6 0x133a6e6c4e703ea 0x282425f4dcf89ae 0x20443a382fc9413) (w 0x20be41785829ba3 0x58a52bc4db14ad 0x37560ed8dd380f2 0x6560b4819502d9))) (q (q (w 0x20426ebc67312e5 0x19d44844dd985d6 0x37766c489529bb7 0x337c1cf4dd79bae) (w 0x257a6f0c33f1bbf 0x18342cf4de38ce2 0x36e64b48db89bcb 0x1adc27381df0ad1)) (q (w 0x306c1db4de78a82 0x298449d8dcd0196 0x255c25d87af1072 0x146c29d81df0342) (w 0x32e27383bd0776 0x36644b78db91b59 0x36b63c2840c8343 0x1744ab8bff1b61))))) (q (q (q (q (w 0x59c0ca810d025a 0x369c1dc83bb03be 0x32c27381a11212 0x6546c2893a832b) (w 0x6566f389770196 0x361627381a11bb5 0x139c6d3c6c50d01 0x25dc35b86809b63)) (q (w 0x36c449d84e71b0a 0x15044bb4d858b76 0x32e0ca8d850196 0x6563418d1714c1) (w 0xef428d854112ee 0x1a026c2c2eb077e 0x37643ec4de99b26 0x19d43388c851212))) (q (q (w 0x248a6ecc3bf077a 0x375c4b98d830196 0x23b431b893a8197 0x12b4530890901a2) (w 0x1e4c526883905d6 0x254c25d87a90f5e 0x136c270855b12ae 0xef41dd8d930d02)) (q (w 0x1b0434183bf0772 0x35ec2b546378a36 0x1ec43888515112a 0x255c4a981171af2) (w 0xef41dd84db09c2 0x36e431b86c11bd2 0x6ec23885668c6f 0x1dd440283a30c96)))) (q (q (q (w 0x17bc64287e30fb6 0x45c2614d9392be 0x36a626d8da89bd3 0x360c31b8dd912dd) (w 0x32c4388dd712e6 0x36a231bc6831246 0x37a26d4c3bd0776 0x255a6f4c3bd0776)) (q (w 0x19bc3d78de90a76 0x1a0c1df83bd05d6 0x37b66ed8deb8a36 0x19ba6f7c1f10ad5) (w 0x1a0c1df83bd05d6 0x37ce3d78ddb1be3 0x24ea6fac67512e5 0x37d448481a11b4e))) (q (q (w 0x16ec6f68df31b52 0x25cc6c189230c6e 0x68606588711bae 0x311429c819f0d5d) (w 0x255c5158d9e8c6f 0x19cc4a980e70c6e 0x21c449183b9077a 0x6844bb86b70196)) (q (w 0x28aa0d0c9731bae 0x255c4a98d9f01ce 0xee41de84db09c2 0x21c449189090342) (w 0x19d44b98dd70196 0x78c2b640cb92e6 0x132c02b84ce8343 0x311626b854b0c6f))))))))) (q (q (q (q (q (q (q (q (w 0x136c35b85390ad9 0x22540a4895b1af6 0x12b4206850b08e2 0x31144a98b730a2a) (w 0x1e1c5548c7312ee 0x1f643f08711156e 0x258c4b78c850fc6 0x175c2e885d912be)) (q (w 0xee41de83bb11da 0x256a2b6c5bb0196 0x1334026850b1446 0x13364a984df0262) (w 0x13344a9853b1b11 0x32c2b688710ce6 0x15b626b8636899b 0x3622622c33f13d9))) (q (q (w 0x1ae449d4d7b89b6 0x37c44f68977067e 0x12b43d28aa916ca 0x360e1dc83bd01ce) (w 0x15b44a98d7b0c6d 0xbac0ca8cd28adb 0x376c28d83bf077a 0x13426841958ada)) (q (w 0x4c426f81dd02d6 0x254c6c189088adb 0x334e34086730cea 0x334c26d84d71bb9) (w 0x65449d856d10e2 0x32e26680cb1246 0x134a0cac3f70b69 0x136c26844cd827a)))) (q (q (q (w 0x334e1fb85b500aa 0x15a26bdc5c31909 0x65c2b44d8383b2 0x65e2a086b70d5e) (w 0x27962c189e50c85 0x376a0cbc1971b35 0x1b144b7893b1b32 0x25dc6c8895b0d82)) (q (w 0x16ec3418dd89b13 0x146c6c14da78d02 0x145459488951b53 0x142c6f8895b0f5e) (w 0x19d4339890912a6 0xeec0cb89771b12 0x65e06589571246 0xee41de80e70959))) (q (q (w 0x256c6cb8b349b13 0x29346c4895309c2 0x21c46bc87a90f5a 0xeec33a89091b3a) (w 0x32126cbc957077a 0x257c2e1840916fa 0x365a6cec3b90776 0x248c06581970cfe)) (q (w 0x29346c48dda8197 0x55a0cbcd9f0f52 0x148c5304d9780d2 0x375e03882529b3f) (w 0xeaa5a8c1c916a1 0xbac3c94dd9944a 0x37b609481629bbb 0x63a065c0cb12e5))))) (q (q (q (q (w 0x15aa6f8c1f106a6 0x37c444a4df38a82 0x362406880e11212 0x254c1dc83bd095a) (w 0xef45c781529be3 0x446dc4b8f8772 0x36de0088db69b73 0x37d612682a90765)) (q (w 0x36e624689691b71 0x18226dbc9691b6d 0x36842564609851e 0x37de5c882fc9b43) (w 0x37e622e845f0d61 0x24ea6fdc1df0add 0x1b144bb896f1b32 0x37ec6fec6b70d82))) (q (q (w 0x37c26fdc6751212 0x37a43d48a4d0ce6 0x37ac4bb853912ae 0x248c4b980cb0a36) (w 0x37f42b28d851276 0x248c4b98dfb10e2 0x2d0e1a08b429b0b 0x376a6f4c1d90acd)) (q (w 0xc526c2c9731b0a 0x37c61758deb86ca 0x15040d04dfb822e 0xb0424386488343) (w 0x376e6fe8dda9bff 0x32e29a80cb0a05 0x376c6d386ab12ed 0x36e422e845f12de)))) (q (q (q (w 0x25cc49180cb1b6e 0x176434040cb9b0a 0x1a042eb8d9c9b4f 0x124c4b7847112e6) (w 0x36764768d850196 0x364a6dbcaf70edd 0xb04338895f0b86 0x158c2ae893b1afe)) (q (w 0x25bc4268d9d0d8a 0x36140658493092a 0x255a065c9731246 0x21c449184db032e) (w 0x32c270895309ce 0xcfc17d40cb92e6 0x81c54982fa832f 0x158e51a86a08abb))) (q (q (w 0x302065c0cb1b35 0x35fe24b8923810e 0x1ea26c2cb8d02a9 0x22ec6484cdb99b6) (w 0x4b40b248bb92ce 0x32461fe84ca92cf 0x25ca6c9c23304a1 0x150c26740cb8196)) (q (w 0x367611882509b37 0x34b26dcc67112e5 0x7ac0b34d2d825e 0x146c238856a9bb7) (w 0x380611883209bfb 0x25ca701c2f70f25 0xef42564d919b22 0x32146ca4e058772)))))) (q (q (q (q (q (w 0x7ac44a4c858b76 0x381406880e902ce 0x36ec0b64d9589ce 0x3e41dc83bb03d6) (w 0x4941db8515112a 0x1e1c5548d95025e 0x139c2dd8c850fc2 0x36e40658d9112b6)) (q (w 0x19cc4a986751212 0x209c3ee8d7a990b 0x25dc19f8683182a 0x1b0435b893b12de) (w 0x242464286811b62 0x36e44af84e70cea 0x32164b98d9112b6 0x34da6bdc1df02cd))) (q (q (w 0x7ac0b14d37809a 0x365629c86aa9b23 0xe7a0bdc17b0661 0x39c5024db9867e) (w 0x106c2468ce69c0b 0x283c18b4ce78d76 0x38261c48b849c0f 0x382e07880ff0fa5)) (q (w 0x298e1fb809514c5 0x383607780f90fa5 0x2bf2707c0870319 0xd943418ae50aaa) (w 0x384e15383de9c23 0x94a536c2c714d9 0x106270ac22d0596 0x16da70bc43709e6)))) (q (q (q (w 0xdac53f45b78c4a 0xa6c1134e1986d2 0x102270dc59f0b46 0x350a70ec47d0866) (w 0x3ac3704d438b82 0x5440a4e1f81b6 0x3886440800b0022 0x1ab2197c32f02f9)) (q (w 0x283c18a4e23870e 0x38964f789f5022e 0x92a195c32b04dd 0xbf2013c033004e) (w 0xcbc0d8481d903a 0x389e2748166865f 0x1d410982d5049d 0x38ae2e588309c53))) (q (q (w 0xace159846d0c69 0xdf435f8c35075d 0xd942918ac29c5b 0x7ec0ff81969c5f) (w 0xa945a688aa832f 0x7e419983b5075e 0xa96074888911aa 0x2d36272850b1181)) (q (w 0x48c3b480771155 0x7740b687698092 0x1b144648b4d1b7e 0x74c28888889c63) (w 0x38ce0688b4d02ce 0x38cc46484e71af5 0xb045424e3381a2 0x76c0e988411112))))) (q (q (q (q (w 0x236c5a6816d0376 0x22dc71788e30d6a 0x1dac3ad87af1c62 0xc5c3ae883b13ea) (w 0x5b2420c1ff03fa 0x23242738a8583be 0x4b445988c51082 0x38cc3b4810d0256)) (q (w 0x127c3d3476981a2 0x2fdc52284c08f4f 0x8c418e484187ce 0x32ee65d8152969b) (w 0x8040fe83e70b45 0x38ce1e585869c63 0x38ca0a0c1411501 0x237a71ac20103f6))) (q (q (w 0x7cc05f4e378cea 0x296425e4e398932 0x2cf659e84bc94b3 0x298a71dc6250d59) (w 0x2bec34e4a6380de 0x22aa71fc3651c7b 0x146c5e84e418bb2 0x1e4c3d48d789c87)) (q (w 0x17bc6038e309c8b 0x174446d88cd11a2 0x16ec45585d90bae 0x1a6a603c20103f6) (w 0x3762718c6830a46 0x6f40ac4dd983ba 0x16c42328b209c8f 0x4bc03881629c93)))) (q (q (q (w 0x230433988de9c97 0x31fc2f788da9c9b 0x16ec2eb85d9119a 0x38dc0cb88ae98ff) (w 0x394627086809c9f 0x36c4729c50b1191 0x233272bce4d1cab 0x1adc5f44e598ce2)) (q (w 0x238c1ae850b1192 0x22bc0fe8b17161e 0x22da72dce4d1c6e 0x342272bce5b1cae) (w 0x142c7264e5b8c4a 0x397e1ae8be89cbb 0x23445fb8ab91c69 0x7f42e985cd119a))) (q (q (w 0x301c72b45d38b76 0x7a41524e5791be 0x3a43b488b71112 0x7fc17f82fb032e) (w 0x393471b88af03f6 0x237c72b87551526 0x236c62888cc854b 0x38b42e985d711c6)) (q (w 0x7e428588c91b62 0xa9445981fb11aa 0x145444481dd11be 0x1f6463f42a59c9a) (w 0x1a4446488111b62 0xa9410081ff0a16 0x22ac46f8e4d093e 0x174e6038680854b))))))) (q (q (q (q (q (q (w 0x174c2738e5d1191 0x314446d45d391be 0x232435b86c111c6 0x237c72681fb0a16) (w 0x22bc15288b7067e 0x237c72c85d31c6e 0xc043478588854b 0x1e845b288110fbe)) (q (w 0x7fc25687a50f36 0x38dc457820103f6 0x127c33888cd0796 0x219471b88af01ce) (w 0x80646f8e4d054a 0x8c471585cb1c91 0xbfc3b48864854b 0x22bc0fd81ff16fe))) (q (q (w 0x11742b745d39c6e 0x1a3e2e68e5a88bb 0x2324348c4db0d01 0x230410088c50a16) (w 0x394a3b4ce410ce6 0x19cc46087690d82 0x236c2e18e348ed3 0x233433988c10ed2)) (q (w 0x22ce3a687df0ce2 0x22cc33985d31181 0x38dc5bf88ae8ba7 0x232645986731182) (w 0xed2603c8b31c9d 0x238c0b68c350492 0x7fc1808c5101a2 0x22240f488d503f2)))) (q (q (q (w 0x174c33888cd0a2a 0x7ec459876911b6 0x22bc10088c509be 0x22dc33988c11c6e) (w 0xddc47141fb980e 0xebc15b8a6d1806 0x7a40fd8333076a 0x174446885151112)) (q (w 0x230446a81f903fa 0x174c33888cd0ce6 0x301c45b876911b6 0x2dfc43241f99156) (w 0x22bc33988c103f2 0x21920fcc8b31c6e 0x19cc46088c91caa 0x65c45b41f983f2))) (q (q (w 0x38dc45788b303f2 0x7e60968a32832f 0x237a0fdc07702d9 0x32144384197832e) (w 0x7fe1df857283fb 0x1e32100c3bf0f15 0xefc3c84249877e 0x15ce221860886ef)) (q (w 0x382a2e9cd8903f9 0x4f453146098206 0x1e2e2e78e148ed3 0x385a3c6c1ef1c1d) (w 0x16f463947918bc2 0x213e2e1884e90cb 0x339a438c00d1a79 0xb1c6fa4889884e))))) (q (q (q (q (w 0x22be5c781fc9157 0x31b2459c2731949 0x14a422948b78b86 0x374638445388ea) (w 0x380c25640dd832e 0x1f9c3d48d469183 0x232610582fe918b 0xc0a466c6bb1b55)) (q (w 0x1e745fb48d1952e 0x27d44f78e068f3b 0x129408884be91ab 0x161a46fc3e711b7) (w 0x15a2471c2ff1b92 0x34d40a94a3389da 0xb1445d874094c7 0xf9c2cf4741832e))) (q (q (w 0x32aa5bfc5711177 0x1042d24b8f935e 0x7fc1f4860f097e 0x114c20c875f0dc2) (w 0x65c55b89ef0cd2 0x30d601d8226980f 0x942636c1110979 0x42a638c071045e)) (q (w 0x14b2085c00d000a 0x12fa639c7370f72 0x17c42c14c7f87ce 0x5f2642c6690792) (w 0x5f60db81b903a6 0x329608c82f3062d 0xf8c594844b081d 0x339e07f8d309957)))) (q (q (q (w 0x34c609380f102cd 0x5b2420c10d1081 0x207a69ac4e303ea 0x1aca69ec54d0a8a) (w 0x48c40b4d478c62 0xcfc7084d898252 0x5400b4dab85d6 0x216e42d80110016)) (q (w 0x134a22ec45d0ad1 0x124c2b54df58a72 0x382e1c18be89c0f 0x3412707ca3517a1) (w 0xe445e64d05838e 0xbac66f839c979b 0xa2c1954cdf86ca 0x29c40c6818f055e))) (q (q (w 0x10408f42af8366 0x1a6a08fc3150626 0x29fa189c6890a4e 0xcae0cb85270a52) (w 0x20b4708c7750739 0x27ae17689ea9c2b 0x385e24a848f0015 0x2d72716c4310aad)) (q (w 0x65c5fd4b5d832e 0x1b4e0cb86d297f7 0x1b5a001c1970005 0x65c37046d7832e) (w 0x1b660cb86d88dc3 0x1ce236fc1970dbd 0x65c39d4739832e 0x1cd60cb87348e77)))))) (q (q (q (q (q (w 0x1be237bc1970ded 0x65c12e46f9832e 0x22e60cb88b884bb 0xdba53fc19714fd) (w 0x65c4b6436f832e 0x33fe0cb8cfe92db 0x38626adc1971ab5 0x65c40e4e19832e)) (q (w 0x65e0cb8e1e903b 0x266270fc47314fd 0x21da71ac88509b2 0x38d671a84d709ca) (w 0x26aa71bc0ef12e9 0x160a720c5d10bae 0x21d2726ca7f0792 0x25d2727c97b09be))) (q (q (w 0x8a2729c0ef01f2 0x1ce272ac6df0e5a 0x1c841074e578dbe 0x393e71a8e4e9cb3) (w 0x16c272dc0e71659 0x92a72ec2310b96 0x18e432d4e6180f2 0x20ec3ba839e9cc7)) (q (w 0x399e03c816a9ccb 0x89e39a872b044d 0x5aa734c4830c91 0x361c412897500e2) (w 0x2a762b88a9c904b 0x540058011102d 0x1b8420c4e6b9346 0x39be1f184089cdb)))) (q (q (q (w 0x2c3a5f7cbe717dd 0x88c30e836b1c7a 0x94c014824c9c7b 0x39ce06f88969ce3) (w 0xa340c94e7581ce 0x8145b04e77851e 0x2fe42c14b618b66 0x1ccc3d9851897f3)) (q (w 0xbf401089fe8f67 0x1b5c08e49ff85f6 0x6561198194823b 0x39e6290851d0f1d) (w 0x1aca73dc2970c3d 0xcf46de4e7d870e 0x39fe1e38e6c9b7b 0xc52740c5d111f9))) (q (q (w 0x24ca741c2eb022e 0x1e943ae8e8306f6 0x19c44d74e8586ba 0x3a1425683cb1d0f) (w 0x10842738e2101ce 0x3a2624f842b084e 0x3a2e2f58e810a01 0x268c26d8e891329)) (q (w 0x19cc4c24e899d16 0x19d448c8e891d17 0x3a2474086809d13 0xb8447e4e89874e) (w 0xe0c4e54e8d9386 0x3a4619c8a7e9d1f 0x2c82749c1331c01 0x16344d74e95809a))))) (q (q (q (q (w 0x3a662e385b09d2f 0x17ac2d880590b5d 0x13361fb84cc9d37 0x5b2744ce89138d) (w 0x281a74ec16b0192 0x183c55f4e9f8d06 0xd7415b8e8f1d43 0x3a3e7468e891372)) (q (w 0x26e474785bd1d19 0x3a264e38e871d12 0x22ea746c5f714fd 0x1ab44e54e8f8cd6) (w 0x3a9635c86ac9d47 0x34d2753c12702cd 0x3a944e34d358202 0x5b2744c5eb1d12))) (q (q (w 0x13cc53f4ea58202 0xa642c28279064e 0x17bc67c8c151a86 0x25a42ef85711806) (w 0x1022193c5c10d06 0xc9c5c745df87ce 0x2adc50a869d0ce2 0x201440187db13fa)) (q (w 0x17042438bd30c92 0x183c21584270842 0x216c15b89c70d06 0x1084215842705be) (w 0x272c47e82e11386 0x3a044dc43279d12 0x1b143484421864e 0x3a6c2808b211346)))) (q (q (q (w 0x109c2f584210b5e 0x2352193c3271372 0x45c2604421822e 0xc8c1f08b9a8857) (w 0xc9e19389c690b7 0x2e6e18b866d1af1 0x58a744c4a50f25 0x46425e4ea981f2)) (q (w 0x15c029817c9d57 0x154602417d801a 0xcfc68c8754980b 0x270c3418919161e) (w 0xe4a756c9af0cea 0x3a5a1c9c05700a6 0x3a5e2f483c50796 0x3abe2f58501138d))) (q (q (w 0x3abc758c5d1138d 0x23f2757c9a311fa 0x17ac49e4eb39d62 0xd9435989ca927b) (w 0x2c8275ac5eb06ba 0x19c47564eb789b6 0x272c1108eb7183e 0x34242d88e9b0b5e)) (q (w 0x17ac75a89c70ba2 0x23f4193894b084e 0x3ac449e44279d5e 0x23f42138e9b9266) (w 0x1a0c1758afc884f 0xfec1b286751232 0x3acc2d88221138e 0x146c193894b0bd6)))))))) (q (q (q (q (q (q (q (w 0x109e47e8e9b084e 0x3a6e2f58eb30b65 0x17ac74d82450b5d 0x22ea213c42711fa) (w 0x9f42c24e9b8cc6 0x17ac6ca427d84f2 0x69e0d3818e9d5b 0x19cc757c50b1309)) (q (w 0x2dba759c9c71d63 0x17ac75989a30d6e 0x25843f34b6f938e 0x28544f189d29d67) (w 0xb40c74eb593de 0x10b44518eb98322 0x4ec0cc819f0a2a 0xc841ac8985026a))) (q (q (w 0x99433a8673063a 0x29441ce4ebb84da 0x246419f89ed1d7b 0xc9c4a582b70cea) (w 0x3a862de8ea09d7f 0x24cc1b28ebf1d15 0x2dbc4e5894b1d76 0x1e42745c327138e)) (q (w 0x1a54112861b032e 0x2c3c34e8a5f05fa 0x27d450a8a9313fa 0xbac1ce876b0eda) (w 0x3aee19f868306ca 0x246275fc12b0641 0xadc4b486751d76 0x109c4dc83271296)))) (q (q (q (w 0x1dc10b825092d3 0x3afc4b489329d83 0x3a2c4408673130a 0x25a65b789cb138e) (w 0xd741b2831d1265 0x3a2e31b8c9096df 0x2ff2688c35d1a21 0x37525fec3f10236)) (q (w 0x29c275fc0ef0246 0x58c0c381af0d52 0x1aa604a81290176 0x24ca538c38f17d1) (w 0x3b0e1ae8365195e 0x592762c13f09a5 0x31fa692c4d11a4a 0x90c11d4ec793de))) (q (q (w 0x1cec4004ec98096 0x3b3602c83fc9d97 0x271a309c61314fd 0xcfc1d24ecf8cea) (w 0x3b46193894b056e 0x74c769c67f1809 0x8f44c28dbd1146 0x1db4549830b04d6)) (q (w 0x24644b482eb084e 0x271c193894b1d9e 0x3b4a76ac9c70ce6 0x8f476a8ed10376) (w 0x271c213826b0616 0x3b46767891912d2 0x228a769c67f138d 0x3a7421680f90a2a))))) (q (q (q (q (w 0x109c7648ed302da 0x19cc4c2822f04d6 0x271c4b48ed11266 0x66c18f442d8376) (w 0x3b2409984df02d6 0x24cc4b4826b084e 0x2fda0cdc9c71da2 0xc7c1ae83a119e2)) (q (w 0x10b411089b9056e 0x26bc213819b132a 0x24cc4b4833f0ce2 0x3b3c48c89c71da2) (w 0x24cc09583271296 0x3abc4d1419b9da2 0x139c216c4e504d7 0x271c0cd8cf18d02))) (q (q (w 0x2fda0cdc969048a 0x109c4dc8e971d66 0x25a411f82450442 0x252c19f8671135e) (w 0x19cc4c280e7064e 0x22047678919138e 0x136c135419b8336 0x1a040cd89950ce6)) (q (w 0x66e4b48245138e 0x270a122c671138d 0x1adc36089cb1806 0x19cc4c2850b1346) (w 0xadc0cd8245135e 0x25a411084271372 0x3a0a0cdc8fd138e 0xd947514245959a)))) (q (q (q (w 0x10b2135c5eb06ba 0xeca193c6811b62 0x228c25681f11d0a 0x26bc28a80e70796) (w 0x127c33a86711232 0x138426d8985132a 0xc9c4408eb11346 0x1d52193c6810336)) (q (w 0x39c74183cb12c2 0x19c448c89af067e 0x136c4c289950cea 0x220475889a309c2) (w 0x252c135868119e2 0x127c605426b864e 0x22044ca80e70796 0x142c4d184e709b6))) (q (q (w 0x24f44dc85bd0ae2 0x19d448c868111fa 0x26bc2f78673130a 0x66c32c89c30ce2) (w 0x9ac49985e90bd6 0x1b1475889a284d7 0x30c4ff432784d6 0x89417582fd062a)) (q (w 0xcfc58b8b43182a 0x20ec5b2875d0d06 0xd9474f883313fa 0x24cc1108b16884f) (w 0x10b62f5893d0b62 0x29a474f822116dd 0x20b43ae842d1372 0x1a0c60a8821142a)))))) (q (q (q (q (q (w 0x246419f86b71396 0x270c193894b0cea 0x9ac75889a30d82 0x1cb2135ce8711fa) (w 0x9aa193ce1b0dbe 0x81c181442d9d02 0x26bc2eb88fc8bd3 0x270c2ec88fc8bd7)) (q (w 0xd7474f488184d6 0x231443289ca9147 0x24662b8849f07ce 0x26547568e9f1395) (w 0x2adc3ed835d1232 0xf2c2c187d9142a 0xeb248cc5710bde 0x66c136826517c6))) (q (q (w 0x10b44dc88811232 0x1b1433989850cea 0x9ac2dd8eb11346 0x22ea0cdc26b0bd6) (w 0x1eac3f489d30cd2 0x9962918e31106a 0x183c3418d1b0d39 0x265424f88c484db)) (q (w 0x1f6c75889a31d5a 0x19cc4c283cb0b06 0x17444dc85710b76 0x270c2eb89af0bde) (w 0x281a216c26b0bb2 0x20dc60a8645072e 0x2adc3f589fd1006 0x1a0c30785ef0fce)))) (q (q (q (w 0x17ae0738960872f 0x261474f83cb105d 0x265411086731d86 0x183c1cb8b7f1886) (w 0x16ec2f7842d1396 0x17644e1819b1296 0x26e42eb89af0ae2 0x10220cdc26b0ba2)) (q (w 0x29fa216c58316fa 0x19f40cd482f8d0a 0x29fa0cdc26b11fa 0xe92135c5f30be2) (w 0x283c42145f3974a 0x45c530867d941a 0x2bd45e8484386ca 0x19a43f488ba9103))) (q (q (w 0x183c5e88881106a 0x385460a47e987ce 0x299c3ba897091fb 0x24660e58483074a) (w 0x24ce74f8a650739 0x12b249ec05307f9 0x19c4b6494b8796 0x25c606a8cfe92d3)) (q (w 0x10aa4c2c37b0765 0x43c0a9442b8a46 0x268e17682fa932b 0x26be292861b0d35) (w 0x26e607383cb12c1 0x270e29d84d50acd 0x272e01080c31cad 0x122a506c6f70fe9))))) (q (q (q (q (w 0x4d4550448b8f32 0x299e14d873a8f33 0x11e62ab850508f1 0x2a8608881150dc1) (w 0x2b3634383390d29 0x2f4257ac0571641 0xafc1ce4b6f8d06 0x9dc3214b7d8682)) (q (w 0x72c6dc4be38c92 0x33c615d87389807 0x346e70c896d0629 0x45c01e803b1735) (w 0x2e6e37c8728807b 0x3856225844f0811 0x8a2740c13f1855 0xd8439c4b9b9736))) (q (q (w 0x198c2d04e8586ce 0x3aa25e8c60f17a2 0xd7c53f4e8780ee 0x3a8e14f86489d2f) (w 0x2ff2754c11b0db1 0xa7c2d04bfd844a 0xc3814ead8532 0x14c0d84003823e)) (q (w 0x1c0e07586d8823f 0x19220cdc19b138d 0x12fa4e3c4550896 0x3abe55086e107e2) (w 0x294a1e8c3d11945 0x328e29484bb08a2 0xb12758c5411199 0x127c4a547458e8a)))) (q (q (q (w 0xe3c35d86b09d67 0x1062761c6250a82 0x1a52764c6e10a0e 0xfa47644ecf8bf2) (w 0x3b4e11085b49da3 0x270276ac6870d29 0xd9434e4ed78c86 0x12fc20081549db3)) (q (w 0x3b6e0bb81ae8803 0x127c200c4010959 0x3b7e160864a9dbb 0x3b8620c83e90dc1) (w 0x1062771ca4b123d 0x3b9629385290a26 0x3b9e19d82090605 0x3b52767c3411d9d))) (q (q (w 0xf8c7364ee9866e 0x17944084e6d879a 0x11443214eeb8bce 0x1a2420c44498892) (w 0x16e04a805a9ddb 0x171c777c6250b5d 0x144c283878e9de3 0x268e19c89a29de7)) (q (w 0x39b214ec29d0125 0xc7277ac3c707d2 0x4640634ef7840a 0x3be608c84be818f) (w 0x1aba74cc6251d31 0x46457f4efb86fa 0x27860cd89e095ff 0x2892137c19b04dd))))))) (q (q (q (q (q (q (w 0x66c5a44a258336 0x2d5e0cd8b569693 0x2bb21a7c19b069d 0x66c5f34aed8336) (w 0x2cbe0cd8b2e97cf 0x3032604c19b1811 0x66c51b4c0d8336 0xe1e0cd8386946f)) (q (w 0x315a600c19b1801 0x66c6344c578336 0x31360cd8c4c98d3 0x2562005c19b0015) (w 0x66c4b549598336 0x460cd801092d7 0xb6a00ac19b0029 0x66c67242db8336))) (q (q (w 0x32fe0cd8cbe99cb 0x359258dc19b1635 0x66c6ab4d658336 0x358e0cd8d629aaf) (w 0x29b2711c19b1c45 0x66c70b4a6d8336 0xabe0cd82ae9c2f 0x2fba6ecc19b1bb1)) (q (w 0x66c73e4bef8336 0x66e0cd8b609cfb 0x4760fe80c30239 0x2d860ee81e510f1) (w 0x3bf60f481f51135 0x2ab277fc00b1031 0x4ec18d4f018256 0x3c161b187389e07)))) (q (q (q (w 0xd22201c4030c95 0x386463943498dee 0x3c261b5832a9e0f 0x29ba785c60d0cbd) (w 0x16da537c35303e2 0xf8425f45b78b9e 0xb846338c569e1b 0xd444f04f0f8d8e)) (q (w 0xeba788c3b3076a 0xb1c1698aed13c2 0x79444d4f119e22 0x4477f4f1383ae) (w 0xb4c4f04eff802a 0x103a78ac3af076a 0x17fc2c6406180c2 0x31ca78bc5d5042a))) (q (q (w 0x198c27e8f199932 0x104c20a852c89fb 0x105653683aa8827 0x543e64f1b944a) (w 0x29b41d94f1d8016 0xdcc5364f1f93c2 0x31a2790c3b5075e 0xe446d14f2399da)) (q (w 0x88410d82509b47 0x3c9e1c8826e9e4b 0x4a4050832f036d 0x2414073886c865f) (w 0x3cae0218e1a9e53 0xe72796c66705f5 0x3cbe17d89ff04e6 0x3cc619a833b0e71))))) (q (q (q (q (w 0x3cce43c80e71221 0x3cd608d83e9097d 0x6da79bc5710b0d 0xe446d24f398566) (w 0x220c073891a9b4b 0x218c074886a9e77 0x39c43d4f3d969e 0xe446a34f3f9226)) (q (w 0x3d066d28c689a8f 0x3d0e0e981df1135 0x3d160e981db107d 0x218a7a3c07902d9) (w 0x3c427a4c8911af2 0x162a788c6bf03e2 0xd3c22b4f4b8bde 0x292a1c3c38d070e))) (q (q (w 0x144c6394f4d821a 0x3cf27a7c4f30a16 0xd5478f4f5183b2 0x3c7e35f8f15069a) (w 0xaca7a9c09b0171 0x17c0ab4f558462 0x2a1e0978a8680bf 0x3d5e07780f9102d)) (q (w 0x3d6616582d704dd 0x1aca7adc17704dd 0x3d5652481b71eaa 0x224a78fc1d91e3d) (w 0x3bea7aec1f503d6 0xe141374f5f8d7e 0x5dc20a4f618716 0x2c2e58584ac882b)))) (q (q (q (w 0x4726a5c2d31a95 0x5d41574f6381d6 0xcec10482fa9ecb 0x189416b86589ecf) (w 0x4478e4f698b9e 0xdce1b9826e9e3b 0x3dae3ec89ef13a5 0x2bfc7b6c2990451)) (q (w 0xf342064f6f994a 0x3dce20a818e9ee3 0x35c0728f350dc1 0x6d402781b29eeb) (w 0x3c6e0bb8f1a809f 0x13e78d8a25009d 0x29ba7bbcf1b031d 0x1c46f64a6f8d8e))) (q (q (w 0x3d960918f649bdb 0xed47bcc2d31449 0x29b462b4dcb9b96 0xdce1bc83729ef7) (w 0x39fa1bcc5ed17f1 0x3d846834e7f879a 0x341e4ec821d069e 0x3df609a813b102d)) (q (w 0x3dfe06b80e50dc1 0x10227c0c3b91cfd 0x185c34e4f838862 0x3e1e0098f649f0b) (w 0x39727c4c0390819 0x58a7c5ce2b1522 0x3e3606880e91e86 0xe727c7c27b05f5)))))) (q (q (q (q (q (w 0x2cac742869d0c7e 0x3e46341833f0d2a 0x2c6a7c9c48d0ad5 0x2d641374b1b8d8e) (w 0x1b1c5604f959ec2 0x2f9c20a4f9786f6 0x3e66646839c882b 0x3e6e36382e11691)) (q (w 0x224a7cec6170c89 0x1b647794f9f83b2 0x12b47d0c0db01d6 0xf9c5ff84ba9f47) (w 0x3e9e12487929f4b 0x3ea6738821f0499 0x39fa13cc279041d 0xb1c5f34fab8a52))) (q (q (w 0x3c867908c091f5b 0x3ebe03b8a9f12e9 0x4ac0b3816309ce 0x229a725c1eb1c96) (w 0x3ece2738fb18a2a 0x3ecc6bdc12b1af5 0x22c433a88e09f6b 0x392e7258fb49f6f)) (q (w 0x3ee64d386751221 0x4d44ba4e4b9c96 0x3d8418f4fbb8276 0xd3c18482111f7b) (w 0x341c33a8fbb0556 0x67c045818c9f7f 0x4d440c831d1ec2 0x29145fb408b8276)))) (q (q (q (w 0x19c44898fc198fe 0x8c47e2c9151f87 0x127c086808b0442 0x22e48e81d91f6e) (w 0x127c7e28aa11dc9 0x8840728909123a 0x21ac0458e010642 0x7647df85231c96)) (q (w 0x3f160688fb70a36 0x1744724ce490b69 0x3f2654885b09f8f 0x22127e5c7810819) (w 0x19d47e6c8a701c2 0x148c7258fc51e7a 0x392e2918fb901a2 0x247448f86b71925))) (q (q (w 0x3f167db81d91f7e 0x25d413780cd0661 0xd3c18489d90422 0xc7c18e822b045e) (w 0x31fa198c9d1070e 0x24544398a29148a 0x3f1c5f985b4870f 0x12d41c38a458ba2)) (q (w 0x15c466d8c7e870f 0x139c0b34cdb8bde 0x19d41984fcf83d6 0x247424f8fc28663) (w 0x15cc01a4fc3922a 0x8c47e14fd18b1a 0xc747e1c10d0442 0xcc448f838f1dc6))))) (q (q (q (q (w 0x31947e64ee39f6e 0x3cf27e9c67513a2 0x3b8c7e9891f18ca 0x3efa725c0d11c96) (w 0xd3c0d34ee383b2 0x3b8c7dd8c3d063e 0x69e7db81d91a0e 0x69c683c50b134d)) (q (w 0x5a2771c0d1034f 0xf2c7d2805d1f66 0x127c0958e01137a 0x269a7d9c6791366) (w 0x229c7e68fb30a1a 0x19d40688e4b1dc6 0x4541f18ec89dc7 0x144c3d589dd0976))) (q (q (w 0x39452d89db106a 0x22c7e7886b01ae 0x242472580d1093e 0x2442725cee3123a) (w 0x3b8c7258fb38a16 0x3cf40688fb49c97 0x3ed428689109f6b 0x392e7718e4b111e)) (q (w 0xcc606883311fa5 0x247c06885411f89 0x2454347891a9dc7 0xcc47718fb29f6b) (w 0x223a771cfb71c96 0xcc47718fbf8a2a 0x3c82198cfb71c96 0xc82725c1d70d8a)))) (q (q (q (w 0x4144ba822f1f76 0x69e7d881a701ea 0x3b8e1e58069116d 0x183c74f8bd50b49) (w 0x69e33a81a697ab 0x6d2045c08b1f65 0x69c0454fb38566 0x3f1c45e83868117)) (q (w 0xe1408480271eb2 0x2f6c489812b0276 0x22c418584b50ce2 0x127c25380c9021a) (w 0x22e04581a7123a 0x2474185838f17b5 0x3f0c0d3808b123e 0x2fc2045c321034e))) (q (q (w 0x247433889130f3a 0x8c41108331122a 0x324a045c1a70116 0x22c7df43318a36) (w 0x287460a408b834e 0x217c4e6884f034f 0x26f21c3c2c90596 0x92c110822d1f82)) (q (w 0x1dc199834f070e 0x4a44ba821713b2 0x1e7608688e10246 0x194e36586530acd) (w 0x15a245ec06910bd 0x210c28d8bdb8ca6 0x7643ce888509da 0x1a5c24f84b5094e)))))))))) (q (q (q (q (q (q (w 0x932649c3950d06 0xccc182834f070e 0x1240a1430591c2 0x3f0e18482510192) (w 0x16d42d8862715e9 0x3f0c10387a7137a 0xc1608684b5060a 0x3b943d78f750959)) (q (w 0x127c3aa875b149a 0x3dd6365856895eb 0x2bd418c8221060a 0x221427688430a36) (w 0x229c0ec879d1926 0x127c25383cb0a2a 0x1a0c34b84b50196 0x24dc1b28395021a))) (q (q (w 0x1e760948974860b 0x35642dc4c938246 0x12402b88090496 0x32425681430f42) (w 0x127c25a830901a2 0x8441838f769ab3 0x35642ed430786a6 0x3240a180551f86)) (q (w 0x276464983070612 0x273447084b506a6 0x17bc2ba83cb1f62 0x253c5168f0f139a) (w 0xc164708551060a 0xc1e1a984571eed 0x22c2858305134d 0x115e31485b0860b)))) (q (q (q (w 0x3ec6f68faf02c5 0x27bc78685b29ab3 0x161c4de87d90c52 0x194c12682070f4e) (w 0x3dd41e5849f0ad2 0x2384199834f070e 0xe1e1ca86830d2e 0x34402e8d850959)) (q (w 0x3c32329c30904a2 0x26f43ec85b513de 0x194c10387a70b0e 0xe1c5ed83cb093e) (w 0xc5418c866b0442 0x45c421851b15ea 0xf2c6ac888509da 0xe5434b84b5094e))) (q (q (w 0x24dc06581d906ca 0x3ec4182808b1a0e 0x97c67985b8860b 0x26f402785670466) (w 0x277463f83e10a36 0x12b43cd89ef097e 0x12d425384ed0796 0x25d407d80d1093e)) (q (w 0x23840eb830701ea 0x269c537835313b2 0x3ec44281170a16 0x1a5c47081d7060e) (w 0xc144a7808b126e 0xb2c2ed43059f62 0x3f041108ec10496 0x1dc1a78d47137a))))) (q (q (q (q (w 0x2384649821713b2 0x15a2183c10d0aea 0x125440f43878d76 0x159c0bc85db891e) (w 0xd3c1c8809b036a 0x194e0ec854111c2 0x1e1c4ee8e1518e5 0x1f84289850713de)) (q (w 0x29be1e58f4b0fb2 0x5546bc82b70805 0x1c444f788090496 0x1e6c3d080550092) (w 0x32425681430f4a 0x29bc103830901a2 0x17bc771885f0ca6 0x22142768387139a))) (q (q (w 0x129c0ec8541060e 0x12d449b80cb093e 0xf2c086855113a2 0xc1e3c28dba8093) (w 0x100e427807910bd 0x200a5edce0904dd 0x22c0244dbb9752 0xc144e88f11129e)) (q (w 0x7ac6ac404991c2 0x160c1ae8c9a9ab3 0x2543ae87df036e 0x12b44ba87a50f42) (w 0x276418480d101ea 0x29bc42f82070ca6 0xe1c4e685ef1dc6 0x154424f81d90a82)))) (q (q (q (w 0x129c25a84ed0796 0x253c6ac8885022e 0xe1e47089d11e22 0x127c2568b8d1409) (w 0x115468e8d788ca7 0x2766639844f0896 0x24dc0658049070d 0x35e2024c3050116)) (q (w 0x3d454f43059abe 0x3ec40248d06870f 0x2e3624c856e8093 0x217a64dc53f103d) (w 0x3444a54d1d8392 0x357e3d78edc9ab3 0x1d543ad8a4d0e1e 0x58c03b89749c13))) (q (q (w 0x1bc63e4ec19bda 0x114c1f18d6c98fb 0x12433c89b29adb 0x3c360f683aa8093) (w 0x288a787c1231015 0x1a02788c0710252 0x34227bac5d90d82 0x2f6a7bbc5d10c62)) (q (w 0x142c5cb4bdb869e 0x3f0e09187d09f5f 0x3f164108a151d3d 0x3f366f68fc302cd) (w 0x3f4e07d834f0611 0x3f1a024c6750091 0x1dd44074fd580e2 0x3f664018dfe9faf)))))) (q (q (q (q (w 0x391644186831c89 0x21943f386830f25 0x942722c5711c8a 0x397c18a4fdb8442) (w 0x102430686569fbb 0x3e7232bc3e716fe 0x2bcc5034fdf991a 0x6fc3294fe198fe)) (q (w 0x1740aa40e181c2 0xbc468b8cb28ca7 0xb5463e4fe38d16 0xf601e815698fb) (w 0x211a746c5f51d19 0x344243816d03e6 0x2fe4605842d00ba 0x127c48a88730ae2))) (q (q (w 0x24742738b5b1226 0x37b409188189fcb 0x3f9e2738d871f9e 0x206410380711b25) (w 0x3f9c06880ef0f46 0x14544478f431b0e 0x246c2f78fe50ba2 0x127c48884e71eea)) (q (w 0x142c5ad8913123a 0x24526c9c04910d6 0x17642e8891b19b6 0x210c57a831899b7) (w 0x3efa7f2c11706ca 0x29b451283af069a 0x241c36281e505a6 0x94412a82211fca)))) (q (w 0xa9c1c94fe79162 0x3f1c2da85b104a6 0x223c110851b03b2 0xe540708fe51086) (w 0x241448f80cb096a 0x54f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920247373133037572),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(18,7674638256168252850309),(19,792726454291046533),(23,6936718953624775065733),(30,6937351691901245574968838457573383),(33,13208337187768711176199),(36,54710128814497624928985140),(39,4503172833691694953948736350560391),(45,7305658333200229924999),(47,10330320810210796642311),(48,12101532530699875262471),(69,55314591724304939516338228),(81,8301967182757513920662),(98,1270064574820999191),(99,1062178850868946647605405974547),(101,1491011),(110,14942159953224739758086),(112,26297272829391227653955609),(133,954862087519248519),(142,1992356458997481521156),(143,8191250673024153862279),(160,118209782292615),(189,104466222637203),(190,67103426665348848495566983),(202,1044962121572753543),(203,15089819494550180372486),(205,71939646596761015184359593),(208,9445881507353825247377),(211,1661895340293136444),(252,972895727549358228),(253,7969754636150751002757),(254,548888),(255,222108194734179),(256,218259904036963),(262,1315079681447600132),(263,1315106069726666756),(270,99517413433477),(271,1026919682631049348),(275,32038674285319895036256262),(276,1324114368627269638),(283,127005875159175),(284,8560329690579020873862),(285,1035923583082487942),(286,1035927981531652230),(290,215421214167891416914290016281),(292,224307217989731),(302,1806001728584532012),(306,4685968447862754517079),(309,2292182188181463838263381710028846),(310,4685981958111746310204),(311,102266259734690),(316,1315106070867517444),(318,13134550210374361653293),(334,1216014784571498502),(338,8523427204028507168902),(339,12756597265488551165101776477256600494134519054214752402571289),(341,999899734335553686),(343,549694344842068487938004664468),(345,131957436235919),(365,1085473625552068770),(371,633897844481704544924962390160),(386,2109625644049759195788039638269977),(387,1914105165158858820),(393,1720444884026613847),(403,59485062437019034444379789088444694532),(404,126035017979635242799349786),(405,2576128491667288936085707345477676),(406,864795044384964763),(407,549711271537550547573542109319),(408,140754602614879),(420,262462633392378466706752110620),(423,851279847053607069),(429,103915929854108),(439,38085074315869460290191404),(441,869299743725289634),(443,216060880781411),(444,71632692189851553320435720),(451,99516339634323),(459,108505778292371630066540609),(475,80273342496835),(480,125358554259588),(481,896305396087570564),(488,13134550210374361849933),(490,11953940565911115702276),(494,116561924366468),(495,1144046262788145326),(508,126458200178887),(509,1121523314164293758),(510,126457663250566),(512,6937425968303602832920809016836116),(513,911198828550544612315533975617),(521,1576329145255452749),(522,477902285560816616055990624411),(524,15053020595190753755202),(526,923326993851793540),(528,15237433991081509568537),(529,932334193106534532),(531,38387564200832184520990773),(532,986377388634980484),(533,103367843486942513972305945),(534,32644834507279763107266628),(548,13577312604388730724423),(553,1860056472676393039),(555,1085495069048692902),(556,128452427041132916653998094),(558,1153045214162182304),(561,118761685901462),(572,1010265461698437987236542169120),(576,140754602025055),(581,2271892347914856037619194541916176),(610,12752183449),(612,14966907031),(614,127008492937351),(638,59485508699550335458728809475661725762),(640,1121527164670107745),(663,311992929939422362203222278210),(675,1148536666665377990),(679,170982246285372),(686,1878091758349754418),(689,38387453493361538668937248),(694,1121514517668503687),(697,16108069005),(724,131407277514886),(725,13134568226422339821604),(731,9408924972108949561510),(745,186922681524277),(749,1117016417277452433),(751,12101532543345400348740),(756,1387199398966370324),(757,15384967400829514850329),(761,19647258394216945212882952),(765,13429734148748914294828),(770,131957302001868),(771,131957302001836),(772,815235655193903188),(773,130307430383788),(777,18777597050402363529304283675741339692),(783,13503521126143398363182),(784,14462814868921438027822),(785,13503584176538181550126),(794,1080995317645164718),(795,122060287959175),(796,1144045712428351662),(809,1261083213888143380),(811,487338852971504678199287790699076693712964),(823,1927607717301207090),(830,115759333124481663594061846),(839,140204444623079),(840,1153058409375604951),(849,7748766872050519959116362566647870),(852,5213210680428561128108210143690887),(873,1751936540138848260),(874,8191210140627708854419),(875,1769950938648330244),(876,1787965337157812228),(877,16711483492),(878,126033542186047456325828627),(879,1823994134176776196),(880,1842008532686258180),(881,881516070650823149021578166292),(882,38387564223371075929227312),(883,2398355982999265525792),(884,116560447152182),(885,11843318661460032880688),(886,846764701413179539),(890,3481873),(891,1751958533056086060),(892,1769972931565568044),(894,3252501),(895,3350805),(896,19647332212727234408218646),(897,119989023840511190087385094),(898,10293760624173689438274),(901,3449113),(903,3514649),(904,3547417),(905,3219739),(908,3350811),(911,3350817),(913,3219749),(914,3252517),(917,3252519),(919,3350823),(920,124826092160020613624643610),(921,14352044320389790793794),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(925,1842030525603495980),(928,2271773491464582780496249394085892),(930,15089941082393800966160),(932,115154169283443240294711316),(933,118761551200325),(936,9445818464106941358256),(937,16711483476),(939,3449143),(942,3547447),(943,14942340130748496445506),(944,12654961887705280823366),(945,136353871487108),(947,14757962747159199006766),(948,1040449722765156487),(954,3547457),(955,9445602261084432236694),(957,3252549),(961,3023177),(962,3481929),(963,3514697),(965,1085494515534733448),(966,8301958157414907936913),(967,14610298737421724516418),(968,1837528577726857282),(969,1878068121400131634),(970,1945622115810689074),(971,3252585),(972,117110270566547),(974,1116976830362042500),(975,3449173),(977,279805884676431076427940790292),(979,3800484190580992409622),(981,3449175),(983,3514711),(985,262472305868963647901279993884),(990,3318111),(991,80273342496875),(996,3023201),(997,3514721),(998,92368775725188),(1000,1026900988382969956),(1001,954843394345042004),(1002,864771401797632064),(1003,1143994578694602878),(1005,3416421),(1006,3449189),(1007,3481957),(1010,257522661737848336671119294472),(1012,38387896287282400838008919),(1013,3481959),(1017,1080944183911415920),(1020,2271899778577775274351287710793772),(1021,1117012568382750917),(1022,14610325770565971460142),(1023,963850593599782998),(1028,3481969),(1029,819735405523927094),(1032,1860053722890649650),(1033,1035908187637710950),(1034,684627416702812184),(1035,1008886589873487968),(1036,810728206269186100),(1037,118209782243481),(1038,51177427936563469212387987540404125700),(1039,136354073264332),(1041,14056927951404959334448),(1042,614083548232077333611588821138),(1047,304565289076457720656460890156),(1048,1044962120432017577),(1056,5571380636553549897766),(1057,4685896380920317272089),(1063,1657386792057839633),(1069,103370500236976676494098519),(1074,13208440776058035019846),(1080,1035946675980648595),(1081,1035926876180766772),(1088,314473646385412919117069566022),(1092,9408924972660719100111),(1105,1720480069539733607),(1109,77379812613877415105822880),(1111,382842804113686548),(1113,14021128834667986165805),(1115,4169419061608480645128),(1116,119998505593084561080893444),(1117,13208364209916567371863),(1118,136349105725449),(1120,8458606640825314068308624958464037),(1122,1030043493346199633567796617298),(1124,11363649242107861958661),(1126,9408924968812025217169),(1128,1535760461839237140),(1130,15237433991081509568534),(1132,1144039658134085701),(1133,1540278906014343187),(1135,1540287703248216083),(1137,257522057164172478927826354196),(1143,4381527881579921141901542073794577),(1150,36876406917306148840767536),(1157,824251101054427268),(1164,2576145825548512415927872835158041),(1169,62871706577752443885592712),(1170,38386863152510234679238678),(1177,38387564200831634563891248),(1182,126457663250575),(1189,1531279404348096532),(1194,19647258416744840498020384),(1196,77378373745326065200660625),(1198,12101573076292473487368),(1200,15384967400829514850324),(1202,14429962423),(1203,7969961801733610045576),(1204,14647012062339038109705),(1205,869296994543485073),(1206,14647012062339038109700),(1208,28317776302989068642130713966038496449290116964356),(1210,136349240836228),(1212,3023129),(1218,1153027619761291424),(1226,10330424396850718212115),(1233,169328750534692),(1239,14093884496543895789647),(1244,15385039467769401614361),(1249,1013428127954239648),(1251,13577312602189103489072),(1253,2150098843603384418180325745795078),(1257,1540287703718486098),(1258,12618036870511105556559),(1259,2892057),(1260,94294716687189396287155348765429579846010319090933785),(1261,210015244501054),(1262,1540282755446382614),(1263,6383316631413488566420),(1264,1148524020670759074),(1265,1720444882952806462),(1266,279807698323500494243930701892),(1267,1265563178176659478),(1268,28412966809682178847457288),(1269,11363577188362718978073),(1270,11363577188362450542617),(1271,3383639),(1272,2810185),(1273,1481735960290443286),(1274,3383607),(1275,2547993),(1276,18740379584583234373206036),(1277,25691961310803128658108438),(1278,3416445),(1279,6247229765882061438279230744051718),(1280,58337681405923517195878537),(1281,131401304367238),(1282,10330568524683647590420),(1283,14093884496544566927422),(1284,26297162157915840696205332),(1285,1265563178176757782),(1286,1643872141999194156),(1287,1540282755446104086),(1288,1396149973036736534),(1289,140202229817497),(1290,3383679),(1291,3137917),(1292,136901277941812),(1293,14228455521),(1294,3121521),(1295,11363464594523139842073),(1296,11363568183911840456729),(1297,1013428673683046536),(1298,106115691282594),(1299,972883632652992648),(1300,13208364209916567396422),(1301,1544781406935744532),(1302,136350247157824),(1303,3121473),(1304,12950091770787864870978),(1305,633900261816965557705730424984),(1306,1724931989905735712),(1307,77380661380308377741394082),(1308,3121461),(1309,1855536379099480096),(1310,29319919473864323226796064),(1311,7969682573058013659200),(1312,140754602934465),(1313,140754602877121),(1314,9187518997881305768102),(1315,2548021),(1316,140200014823574),(1317,17114259606),(1318,3416405),(1319,128105990357056),(1320,2629941),(1321,210015244632158),(1322,25692699239112873404039188),(1323,136904298913942),(1324,115465033918161135642271766),(1325,12282150975),(1326,210015244632126),(1327,14093884496543291547703),(1328,1720444882952658999),(1329,28412966877236173258014740),(1330,3137857),(1331,15089936610131060293671),(1332,4685981958111746293798),(1333,7010469897823791005838),(1334,869296994543542434),(1335,171521090423786387566413104447365442732054),(1336,140754602959031),(1337,11363577185613537116185),(1338,14130714927699797540944),(1339,3023207),(1340,1116976830227316788),(1341,140202632265839),(1342,13171484234767120597040),(1343,262470492037476332793191841836),(1344,100616656568455),(1345,1148550409084076185),(1346,1013428673683030152),(1347,855784545856987271),(1348,106115154387079),(1349,1148541612990840974),(1350,59848580340445931772117127),(1351,14093884491596093440062),(1352,1144046262788087982),(1353,3416373),(1354,18135842874288826065534996),(1355,2793781),(1356,25692699239113973116993556),(1357,2924885),(1358,31435871794169839821815828),(1359,86321730322579),(1360,15089828501747556081668),(1361,855784546259771542),(1362,38387453479834795660148768),(1363,118208037290131),(1364,3514709),(1365,1391659019605147668),(1366,12953510038),(1367,7822144650911939199040),(1368,725165861937872960),(1369,127554691555464),(1370,68010047053911997807755400),(1371,3383655),(1372,2941285),(1373,118209647976595),(1374,9408924968811622957209),(1375,38387564232378275049488432),(1376,9445818439365110866080),(1377,115465033918152339079282710),(1378,1116998822943662096),(1379,84122774044758),(1380,10939973686),(1381,9371635123209427206198),(1382,208914457518133),(1383,1860016886029533206),(1384,196271013724220),(1385,1445688469291941908),(1386,15348200035464847687728),(1387,3121463),(1388,15237582613718174720038),(1389,1855518784765788192),(1390,16711483489),(1391,19647332235247982129479712),(1392,69823731201487537983512728),(1393,9482747966750613733440),(1394,38385793119740276106379296),(1395,136903559659604),(1396,136901278048308),(1397,7969714102104837128325),(1398,869298644079460514),(1399,1153058409375604889),(1400,2271904730338006202848682145497134),(1401,3137879),(1402,51676314464630271848112118672438779929),(1403,3449161),(1404,31435650401713008331194376),(1405,3137847),(1406,38387896201690914952200230),(1407,1396163717401862163),(1408,1387141674270367780),(1409,11990861078954968186946),(1410,13134635782615975370788),(1411,12618144956902162448454),(1412,31435207625806546081054728),(1413,31435207625812043773804564),(1414,11806488200064608370720),(1415,1396149973036736550),(1416,116558433886232),(1417,62870636653085369849487502),(1418,2810167),(1419,11437553318590417379366),(1420,1585329197751713824),(1421,72846082535909921343668381),(1422,1026926273861558336),(1423,1396220891536728102),(1424,117661570228358),(1425,8302007728900203405472),(1426,9445602264932790042685),(1427,1080989267109191734),(1428,1540282755446382662),(1429,1711434936193818669),(1430,19647332235247982129446932),(1431,77380144857964065150599372),(1432,14228357217),(1433,19647258394216945212899348),(1434,9445854489604888641688),(1435,4501491978483175751712),(1436,4501491978482571673632),(1437,29319919505397767626555414),(1438,28412966863738020437475350),(1439,28412966809694825110355993),(1440,1481701871268839432),(1441,1711434936193916973),(1442,7748821399743546582623110837026876),(1443,72845455256526777146785932),(1444,1153027619291414685),(1445,1400652473018236948),(1446,127006345191593),(1447,810733700538114069),(1448,12987016787982039588881),(1449,136901278072884),(1450,1153027620231151773),(1451,77380144857964065150337196),(1452,8191210155471317213334),(1453,1026919676791791668),(1454,63473212966840620113051787592276123692),(1455,1026920776303419446),(1456,106113677393944),(1457,846779545021554828),(1458,3547445),(1459,1873554624960053316),(1460,99135754446456283438718999),(1461,12101573076292473503812),(1462,114861087431616193937047612),(1463,1720444884228038750),(1464,140203706269883),(1465,12101573074642400837702),(1466,1441187618107924505),(1467,14899962013),(1468,17114554525),(1469,2531609),(1470,1441214007528112173),(1471,13208364209916567396439),(1472,2695449),(1473,67404108418090684514402440),(1474,104466222637213),(1475,92368640614409),(1476,1531332180906229780),(1477,864776896871931929),(1478,9445818456959041667217),(1479,1026940575633997924),(1480,2810165),(1481,26297272838392927807021076),(1482,26297162157928486757777430),(1483,123155772080213),(1484,1153061708312879287),(1485,32040297616812779986280454),(1486,136903559774294),(1487,869299194305052817),(1488,1040437078246555702),(1489,127558852092039),(1490,1445673074249859080),(1491,13208364209916567248966),(1492,124825649627337670324174870),(1493,12282282007),(1494,1261025489527668741),(1495,12101573076290661130248),(1496,1540278906014556182),(1497,19647258394216945212899336),(1498,136903425556564),(1499,140203706269879),(1500,10330415389651463372805),(1501,34155733495849772264980502),(1502,12752183431),(1503,96718234826099057001496593),(1504,963854442091814998),(1505,136902083248192),(1506,113260906021007),(1507,136905304703076),(1508,864776894657568821),(1509,1400667318371532822),(1510,9408839390520346411162),(1511,7674638264415596716168),(1512,945894393560867997995703713830),(1513,38387564232378274579873840),(1514,38387564205356125449076774),(1515,1121523316177813670),(1516,6936754982421794029713),(1517,9408654724793481052317),(1518,1873554624960036872),(1519,4501514516274065408036),(1520,1013428677844263110),(1521,13577312605488242360365),(1522,1013430327178879174),(1523,869298643609600157),(1524,140754602959038),(1525,102767107247278954608328724),(1526,272378244514514778272773226518),(1527,77379554359460933263442077),(1528,102767107193236858792738836),(1529,13356163207),(1530,103366240018453),(1531,1612345298226176038),(1532,32644834507279762436161544),(1533,314470321470415540720478142508),(1534,108211478896886720403791879),(1535,1544791851490902024),(1536,1153027620096721041),(1537,11806353092076257058841),(1538,972869339471618183),(1539,37726427264749282499528654595226308014319538946052),(1540,77378373722804218773110941),(1541,267426484283635822124312592404),(1542,9445818439364976591008),(1543,968374536138596406),(1544,77380144799408473029337248),(1545,9445746396066469306528),(1546,1711434936194211900),(1547,107598382910851809831845897),(1548,12281241623),(1549,972865490711134341),(1550,1153058409979633880),(1551,1121528813870391512),(1552,12281438231),(1553,127558852329543),(1554,127558851551271),(1555,1396149973036507155),(1556,140200686051494),(1557,1013431976379195542),(1558,103366240837765),(1559,8855473099851636269140),(1560,1080981565830127687),(1561,12101573076290526912520),(1562,1324087980348203017),(1563,1153027618216861757),(1564,8191210148874247389329),(1565,16040517807),(1566,12282355862),(1567,1661885442473639944),(1568,38387564200834382403084296),(1569,13208364209916567396390),(1570,11363577191111229612057),(1571,100616455241791),(1572,100615380787239),(1573,14429986999),(1574,1148518521837469846),(1575,72846082459336082153635976),(1576,4685981957011160924196),(1577,38387564200843730533793814),(1578,6494006103054195196039),(1579,9445746381770133438626),(1580,1544791852162007048),(1581,106115154362518),(1582,136353871831094),(1583,819740898450972726),(1584,1035913683047817277),(1585,140754602934335),(1586,17114259609),(1587,9445818439364506919072),(1588,9445881505701738938530),(1589,140202229817542),(1590,12617996332616565071891),(1591,136354408882380),(1592,8560113501852780404871),(1593,311992929976338370547801489474),(1594,14094708658021262041135),(1595,1144034165945630846),(1596,9408924951217557602461),(1597,53199119357155448965939336),(1598,6383334645811997974663),(1599,1540287703248683030),(1600,111225344855152483168288847),(1601,13134590744420477059140),(1602,13134590744420476936269),(1603,25502244924),(1604,1711437684973281340),(1605,114856365533520330727522364),(1606,1720444884831576111),(1607,9445881489759759892637),(1608,8486502191785355886726),(1609,136349710737540),(1610,1396146124343336982),(1611,13208337187768912715823),(1612,13208337187768711766095),(1613,1117016417613070540),(1614,77380661380308928101482672),(1615,13134568226422474448964),(1616,210015244607582),(1617,14094852773211485651023),(1618,1396163716931960851),(1619,1441221704109482016),(1620,12101532540046328512520),(1621,103375259109585343610478600),(1622,77078171625947843949756606),(1623,118210252169382),(1624,1603340298196131908),(1625,1720444884026376251),(1626,140203907596481),(1627,15053047628335000698926),(1628,981902380337037398),(1629,19647332235236435579551764),(1630,1265568675265019912),(1631,9408924972108614082722),(1632,12101532542244747280389),(1633,1860056473280430142),(1634,1153061708514517214),(1635,1148554810352263390),(1636,2941239),(1637,140754602934447),(1638,122408425186410819356295234),(1639,119688342092277903713206338),(1640,1004420928631717972),(1641,9187523510829600923783),(1642,17114521783),(1643,13577312602189506150448),(1644,122060220317767),(1645,338959954869884129110696511367592932704278),(1646,72845455265533976401526924),(1647,38385793119740276307787798),(1648,1860056473280561214),(1649,9445881515601102094542),(1650,633902378027517761154865971345),(1651,7969808679346279424133),(1652,7564011834922329342097),(1653,8892267488468502978700),(1654,140754603090095),(1655,6493974569610130817159),(1656,122105677222655503525879852),(1657,1144046262788169902),(1658,106397573658627413702639648),(1659,1261025489527685127),(1660,1603338648727339085),(1661,4706088535477877643381044008779910),(1662,11437445232199360462895),(1663,3456759802610970293228846808983953707041439748),(1664,13208337187768711651407),(1665,7084310912915574169664),(1666,11806208974138261053457),(1667,16644833365),(1668,1148554810150944999),(1669,1711434935858372661),(1670,131407076188294),(1671,1585320401456799761),(1672,100616454529047),(1673,67102983767830900373586054),(1674,68010157747887788702957702),(1675,1724945734069534770),(1676,1878068122406920252),(1677,36266966164659857396906763469619957039424327589892),(1678,1116971878934913049),(1679,940942028424267301469389594677),(1680,1544804499364626494),(1681,38387564200843728251920392),(1682,569517707998561897618575900820),(1683,15101255833),(1684,1044961020786016365),(1685,1860038328989663254),(1686,972878135094837383),(1687,1540298698834763798),(1688,7969961813278951940243),(1689,7010550965915685666961),(1690,8301994206003068993669),(1691,7969961814377993674887),(1692,1148554810352271576),(1693,111225344855152483302244369),(1694,140204377366732),(1695,972865490711019655),(1696,118757524643975),(1697,1612350795918622799),(1698,972865490711117959),(1699,140203236507823),(1700,140754602672223),(1701,7121298991500185829533),(1702,756691059329900678),(1703,5903665252851260727429),(1704,100616589467780),(1705,1080995317645303982),(1706,1540287703718486038),(1707,1153027618351849617),(1708,1531305793700929618),(1709,56826646987983072070380302455355416580),(1710,272378244514564324466885181462),(1711,1062255322732092060519150829588),(1712,314473646385435442613838397520),(1713,9445881505703013925021),(1714,9445881505702342918306),(1715,3800484189481279455252),(1716,1148554809076883646),(1717,12101573076290526978065),(1718,38387564205347330027282440),(1719,272378244514514777173261467656),(1720,1724935837256810504),(1721,1616862093402554430),(1722,32644834507279763442909204),(1723,13134590746619634556964),(1724,12617964804669589348377),(1725,1013428675696337044),(1726,1387141674270367764),(1727,72845344589573134576918664),(1728,103670074941846170930438166),(1729,1153045214564909213),(1730,1535741218305245192),(1731,7969754636151019479173),(1732,1008890439305035872),(1733,140204444467393),(1734,10330415389651731947542),(1735,10330613566177009647636),(1736,8301741982433502462088),(1737,564551738941190289258763943960),(1738,1153061708313141463),(1739,1261025489527685137),(1740,4685981938318121033781),(1741,120411020517526),(1742,8560329682331811217544),(1743,14093884482798926438455),(1744,25692699239116721896177684),(1745,1153061708514443439),(1746,9445881505701805949078),(1747,1153058409979510953),(1748,1153045214161772639),(1749,4685909879623900373030),(1750,1914087020935282696),(1751,140202162692249),(1752,1121523865665151129),(1753,9445881514501254799550),(1754,9445881516150522241214),(1755,2695489),(1756,1441187619047645216),(1757,111527465611576749402406934),(1758,11363577191111095369757),(1759,972883632652992660),(1760,1153061708313141438),(1761,1153061708514320574),(1762,1950091627557437460),(1763,77379554490087314904318097),(1764,2924853),(1765,77378373745318368619266201),(1766,9187491964736656031892),(1767,1121518367436087446),(1768,36875853429412795251048468),(1769,6235720156976914792593),(1770,761192459732680849),(1771,8560081976655523029127),(1772,7121289985950399873177),(1773,8302007697010741919892),(1774,15385134050509878386741),(1775,19647332235249081641074710),(1776,19647332212729983992594454),(1777,16710926403),(1778,13208945174268498165830),(1779,140204444491929),(1780,1013431976446263453),(1781,11437553318590417354774),(1782,761196308224704647),(1783,9445746397715199697053),(1784,11437553318590417379350),(1785,1153061707440586912),(1786,1148541614467629206),(1787,1544767661094092820),(1788,1153061706366836926),(1789,93696436884977388666396697),(1790,1153045210403168337),(1791,13577312605488242237457),(1792,127005875314838),(1793,126035018141776923609833493),(1794,84628017489329076144701465),(1795,9445818456959444689056),(1796,11474266673745844420628),(1797,140754602959041),(1798,7822126636516986896468),(1799,314473646385412920766806753312),(1800,1950094376940568624),(1801,1144046262788145329),(1802,1477237858758156356),(1803,1013429776952729733),(1804,2576128490155799620174094440783916),(1805,886453928013460644046087569414),(1806,1477242807164444742),(1807,2150175605558518084890695901233196),(1808,981897982155882520),(1809,9445881514498435940514),(1810,15237433991081979469849),(1811,614085967227608350223638904980),(1812,8560068465856640852101),(1813,1040457421293019305),(1814,1585320401457225760),(1815,945889557857517472536567668758),(1816,1720444884026662999),(1817,13134550210374361849892),(1818,119311306506264),(1819,9150292209824074612868),(1820,72846082459332233862955144),(1821,1153061708514517182),(1822,4686022490505305563183),(1823,11474446838077608960055),(1824,1121524411662123108),(1825,14094316844858177626215),(1826,39879923114275134785994479457817518130),(1827,10330307299411780313096),(1828,1044962121505620102),(1829,75263934175139180162859165),(1830,3969679664935341329451999059053977205614166060),(1831,1121515609998917656),(1832,1153058409375604949),(1833,1116979029519540358),(1834,30830043577577798159613956),(1835,262463237744553761983627837444),(1836,1747451633954234372),(1837,210469454010749894714980565017),(1838,1071983720276615337),(1839,140754602958911),(1840,6494015113553259995281),(1841,5152328797761643523430703074508974),(1842,1724914395572043808),(1843,7969754636150751019153),(1844,13577312605488242499632),(1845,1008926177124515936),(1846,17614096576441723279861470218716069894),(1847,12101532534548837556292),(1848,1044931881915957381),(1849,7822122094977765023765),(1850,954848886466486293),(1851,1067448230181314708),(1852,119687567288493311217205314),(1853,13503521126143398363185),(1854,9408911456361258516642),(1855,262470492295739758674184388614),(1856,1013431976379195575),(1857,11437373172956055117849),(1858,14905541226988472623148),(1859,6235720159176139391109),(1860,15385134050510213890067),(1861,1035949974583173326),(1862,279807396018195551250484248622),(1863,13208364209916567281715),(1864,2150158270771006118243477305540652),(1865,1040449723704877209),(1866,117661570228361),(1867,17614096554156082120668585983660638252),(1868,1148550411634647206),(1869,13208422760010325221463),(1870,972865490711109768),(1871,1720444884228038718),(1872,4685981958111746310192),(1873,111225344837124888371527727),(1874,7969952794534355206277),(1875,7969961801733610045587),(1876,119989097627488584571437060),(1877,12617996332616565317651),(1878,13208337187768711503919),(1879,8296352310013454361379438493581316),(1880,1148550411231428753),(1881,1531279404482338836),(1882,15237582618667923464254),(1883,9187491977934352736390),(1884,846764701413228677),(1885,314467902954585432369475788848),(1886,1391648023146627120),(1887,761194658957254801),(1888,74959636536263985746575506),(1889,1148550411634614455),(1890,122060220711095),(1891,1860043276791988246),(1892,262468980880201814504038776836),(1893,1652879341253935148),(1894,126457663250599),(1895,1711434935388610605),(1896,2150150845246464422305218508767236),(1897,127558852591655),(1898,208914457526331),(1899,111230030337156604477898832),(1900,14093884496544365289527),(1901,7010605009111415439502),(1902,846853755896435892686703214612),(1903,111225344855152482161532945),(1904,2150158273491163044394182490865668),(1905,4169419070954329546769),(1906,123315119551120691188899906),(1907,11363649248705133256724),(1908,208914457567291),(1909,227056332455986),(1910,123315119627687931564097602),(1911,1148550411701772486),(1912,1148550411634647238),(1913,1783483732259881026),(1914,262470492369558261266127536146),(1915,12752183459),(1916,12617964804669589348371),(1917,1153061707239137463),(1918,869283249036984348),(1919,981897982156111924),(1920,12953510041),(1921,104465886920839),(1922,122105418783589787358388268),(1923,17614218290707897049534109230584750124),(1924,21103644603738430964414117323737587756),(1925,9445818460806795624559),(1926,7121298999746992775313),(1927,6715303976595386040374),(1928,1013428674756812935),(1929,106113677393948),(1930,77380661164111952570761376),(1931,1085493417432424617),(1932,487305286921910432753254946152024539496514),(1933,477901681024119832446565064859),(1934,119860593524904),(1935,9408852893622244491421),(1936,77378373722800370482413725),(1937,9445881516150320627874),(1938,8560320667433760235559),(1939,1148522920823586978),(1940,6715425574331791884309),(1941,886453928013460644046087569431),(1942,1387176309222187044),(1943,435612606965043340591911241923478046261254),(1944,14905446628856040955950),(1945,8264952076524132671509),(1946,1540278906819895303),(1947,13134550211474074664996),(1948,72544367756494956485935254),(1949,8855247886883912065045),(1950,810733705034899477),(1951,8412526029114077519893),(1952,77380661294707545201705110),(1953,88520954478620),(1954,88520953921552),(1955,7969754636150751002769),(1956,846805998752061319633449828380),(1957,13134590744420476813348),(1958,17114259479),(1959,4649056940367815491650),(1960,8301845569623112196117),(1961,6494042131851214160008),(1962,631421963775930971221933686934),(1963,8264848494286016135264),(1964,1085469776657326242),(1965,783720904035377307),(1966,1013398437112578076),(1967,1148541614937350327),(1968,105015642783906),(1969,25691666153874806527926278),(1970,67101360454354063401844883),(1971,11363649248705133297709),(1972,77380661380311127124451497),(1973,1607841698129043538),(1974,1324114369768120326),(1975,93702598165064096694820870),(1976,12101532533448654258181),(1977,477902286077325450119858069652),(1978,1121528813467664553),(1979,1148554809680715945),(1980,869299743322611874),(1981,77379554359466430687420578),(1982,1008906931979452512),(1983,15089819494548301324294),(1984,32039855016569794759639046),(1985,1477237857550123076),(1986,14093884496544566591535),(1987,8191075030989351846035),(1988,12101532525202182955015),(1989,76775645023141753464930473),(1990,46246947236024010383204373),(1991,11363685274753373192237),(1992,8195039380925048233420940357673013),(1993,9445818456959444705440),(1994,549700692219197857197966205078),(1995,8892344059559316627616),(1996,945882908765622169971961856047),(1997,8892344059558377046173),(1998,111225861386506744799559727),(1999,1013415480079679516),(2000,32039670517597262129045510),(2001,6896281734222595728917461140414470),(2002,31435871762645741942112264),(2003,126045569787484474801012786),(2004,70126110063690805182537894),(2005,21103644603739338064692769609220243462),(2006,7121294490099581730973),(2007,15033663573),(2008,16644276309),(2009,72544367756494956485935258),(2010,9408960972862650105908),(2011,1335348),(2012,15033172020),(2013,136351724003460),(2014,100616857993366),(2015,98966516178996),(2016,3800484190580791099414),(2017,8412404431376664789092),(2018,1715941284600668222),(2019,9187518997880366219398),(2020,76775645027646453677670566),(2021,1873554624288948232),(2022,564565946144112752306215223396),(2023,9187491944945446731924),(2024,594281345004011761899538546821),(2025,6678505071188846551193),(2026,75264155630635960069464201),(2027,3023169),(2028,15200626083974682779665),(2029,1044928033289469991),(2030,93701196901641104059154454),(2031,945897415875457571913424764975),(2032,314473646385412915268443160598),(2033,38387453497858540018556983),(2034,21103644583930785577790321530721583129),(2035,12505408981133624024997655019954999095701522903445470229987353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79462b82850769 0x3f1c002821e8727 0xe4c11f827f84fe 0x245415389070d8a) (w 0x12d47f382070f4e 0x2d6c48988b10196 0x8fe482891f022e 0x2fe428985f90655)) (q (w 0xa9e48a88730446 0xbc41538ba31f8d 0x88457a83150cd6 0x12d41b28fe51086) (w 0x241408b8cdb0196 0x17424f891d0116 0x21cc5ff8c7e854f 0x90c5a44af5922a))) (q (q (w 0x2bd47df8ba31f8e 0x17415389070d8a 0x22c425a891f047e 0x24146c9811719b6) (w 0x24744898b5b0116 0x3f6a11fc49f0092 0x1e9c7e08243840e 0x141c4ec42a7893e)) (q (w 0x127c401851311aa 0x29ba4ecc5ef022e 0x191415b8255040e 0x17bc08b822113b2) (w 0x94413f825294df 0x336c0658a6e84ff 0x24740458905022e 0x183413f8049093e)))) (q (q (q (w 0x24543478d091236 0x45c66d84b5054e 0x2d6c04589051b26 0x8fc34b849f1226) (w 0xa9e024891d1222 0x190c0f784711be5 0x3b8c4ec888f108e 0x22c48280cb01c2)) (q (w 0x247448886b70d2e 0x241a070c5ef0092 0x3f1c11080e11c16 0x34245d1891b0c1a) (w 0xa9c02e8af50d1e 0x336c25a823f0d6e 0x22c4828d93022e 0x127c48e891316b6))) (q (q (w 0x19c428580491222 0xe8a024c049123a 0x746c2408b9fae 0x15c08f40e1895a) (w 0x207c2d981791642 0x764246864f0926 0x8fe14d869c823f 0xa9e0aa801f0959)) (q (w 0x193e79a83e917fd 0x31624ecccbd02ad 0x332c6344a6f80c6 0x1fac41c86a295eb) (w 0x186c25d87ad0f5e 0x3dd2351c3ed0a52 0x7c47904bff89ce 0x32f666289bc98b3))))) (q (q (q (q (w 0x2f9c1aa862d16ad 0x1fac74783149997 0x31fc3d887ad0eba 0x1ea452688c099b7) (w 0xf2c24f8c7f0f4e 0xbdc2c348c18ae2 0x29343ed8793095a 0x81c0cb8a9c8b0f)) (q (w 0x8841258d858832 0x2fdc021805d1a02 0x1e043f3840d0812 0x144c28388c10b0e) (w 0x26f41e583e70ae2 0x12424f85cf0caa 0x3614128465592e6 0x10c02e8d010442))) (q (q (w 0x1f9c206840917ee 0x23041f385870f02 0xf2c024849f0ae2 0x364e0958e009b0b) (w 0x277428d811f0acd 0x221427685eb0f52 0x12d425382311b26 0x3cd47d1411f83b2)) (q (w 0x14a452687af1b27 0xc5449287550eb6 0x24dc7e0c2eb06ca 0xcfc4b9849f023e) (w 0x1aec4e88515114e 0x65c1058a98823f 0x144c77984190db2 0x2bcc5944a998a0e)))) (q (q (q (w 0x3f6e29483e314c2 0x3f9608c811b1532 0x47c0868e01126e 0x144c2838d85137a) (w 0x19544b9849f0796 0x12435d89d10d06 0x127c7e0411f9366 0xf2c24f8fe48cab)) (q (w 0x3e661b38f989f83 0xc0c773820b103a 0x1db441987a516ca 0x3b227f2c4ad12c2) (w 0x12b422483e901b6 0x27bc3cf8809097e 0x82c41088271052 0x144c1e58bdf182a))) (q (q (w 0x3b42764c49f0bde 0x27bc40284bf0892 0x36c07587d90fb6 0x3b243318c0b0b06) (w 0x17bc24f83cb0a26 0x25cc768c33f1d93 0x11247a74fe78092 0x27bc40484bf13ba)) (q (w 0x3fa617e87470e9a 0x12b442f80d11ba5 0x127c0f583cb109e 0x20a440488270f3e) (w 0x45c7a689369ba7 0x3fae0868dd3110a 0x344402840302c5 0xf2c2c18c0b0fb6)))))) (q (q (q (q (q (w 0x100e2f7849f03d6 0xe3c2a081d91ea9 0x100c4428117126e 0x4347f58d0b0cc6) (w 0x12428a88a71fce 0x31ca201c9cd0bde 0x202425f89dd0892 0x1e1c5b94f5593de)) (q (w 0x2a643f0847507c6 0x17bc24f83cb0b06 0x20847aa88289fcf 0x199c7f44f55893e) (w 0xcfc24f8f551a16 0x124283851301ce 0x106430c86449fd3 0x82440e8aa10576))) (q (q (w 0x1d245b288090416 0x186608a882d1052 0x26cc08f84030d95 0x48c3f9411f872a) (w 0x3fae2738fcf1a8a 0x3bc3f980711a7d 0x3d0c4528d871fd6 0x34fe27385510a2a)) (q (w 0x3d0c0b3810d1d91 0x7f427385510092 0x12419f8515028a 0x3e7615d8f9c9fd7) (w 0xcac53f83ef0975 0xbf41768f9d103a 0x1e7c6ac8fea87df 0x127c69f8c15104e)))) (q (q (q (w 0x302a69fc049067e 0x2b2c1e5816701a2 0x46c7f34acb9b0e 0x7ac5658ed10232) (w 0x273c2f785151152 0x7f469f86630d06 0x12424f814509ce 0x34fe03181549597)) (q (w 0x3f943848d59822a 0x3e7624f83cb1372 0x273c4418fe58d06 0x1adc17a8f3b12de) (w 0x3cee024833f0d82 0x3f047b183e91f11 0x174c57b83cb1d92 0x305407388270f3e))) (q (q (w 0x39c4438f89867e 0x18647aa4feb8092 0x141c1e983ef110e 0x3fac28984ad1dce) (w 0x27bc3cf88090ba6 0x2084413882916ca 0xcfc24f8c15105a 0x302a1e9c0490bde)) (q (w 0x1a0c44380e711b2 0x3cec2f783d30cc6 0x1adc2a8849f1596 0x3a0a2e9c0490d82) (w 0x291e1b289ed148e 0x3cee02486831f11 0x3b9c283820b07dd 0x202479d85130e92))))) (q (q (q (q (w 0x20844148b6513de 0x127c3418c15105a 0x17bc0658049067e 0x3cee7ea827e87df) (w 0x21927aac60d0b65 0xfb46ae4f8987ce 0x174c08f4fd58a52 0x288c03887d08ba7)) (q (w 0x361c7e6812b01de 0x145444e84e703d6 0x3fae09d8fc69f9b 0x342a522c2311489) (w 0xd8429489fd1d1a 0x3f843f487a906ce 0x26aa7f0c68318fe 0x257c25a8fe1148a))) (q (q (w 0x2d944f54fe1936a 0x9c415d883b14fe 0x3d844998e9f0d46 0x144c19f849f06ba) (w 0x3f844d846a38a0e 0x12435b85070d82 0x1a8c18f4933893e 0x26ac02488cf12be)) (q (w 0x21ec499810d1c02 0x26d436089b11f9a 0x361c7e146a38d6e 0x3cfc7e78ded09ce) (w 0x342a499c1d901a2 0x1a741ce89eb8c7e 0x2d9450a876d105a 0x24cc17e87471526)))) (q (q (q (w 0xbac1b28515113a 0x26c417a86a3125a 0x1a0c024833f0d82 0x3a0a351c6b7136a) (w 0x1a8a499c1171c12 0x3b0208fc11f0ba6 0x3d822e9c8e11eca 0x25d45438c71042a)) (q (w 0x4ac2e980ef01f2 0x1a8e0f5855911c2 0x1a8c41280ef1af5 0x175428a88a703d6) (w 0x342c1e28d288d47 0x209619f89fd0bd6 0x31fc02e8d9d1379 0x209438487a902aa))) (q (q (w 0x127c0868fbb0436 0x17a44124c7181ce 0xcfc3d887a916ca 0x17ac5b345e981ce) (w 0x14a42b38e7f08e2 0x237c25d81150a36 0x26f41f385e918fe 0x129c2768c711c02)) (q (w 0x1a0c19f8973096a 0x229c0ec85070baa 0x127c44280490a2a 0x20960e3885e8bd3) (w 0x1a5c36586a30bd1 0x2fb22f4c11f072a 0x11d431e8fa30076 0x342c2558409081a))))))) (q (q (q (q (q (q (w 0x1ea44fe8a4d07ce 0x127c63f87ad0f0a 0x1a8e6a18e7e8c7b 0xbf4031866b05de) (w 0x2d942f587eb02aa 0x1ec43d487ad0e22 0x25cc24f89bd18fe 0x18bc5904b6781ce)) (q (w 0x38ac72e805717db 0x31c625a810d16ce 0x34a60db82b30d65 0x2d9e4e68f4d16cd) (w 0x8c472e86a70635 0x1aec4e68c7116ce 0x274463288850a0e 0x12419f811f0bd2))) (q (q (w 0x283e50782fc8bd3 0x1ebc3c78c7f0401 0xf1c29485270f26 0x195449287550eb6) (w 0x1a0c175849f062a 0x15647b243c786ca 0x76447081671d82 0x29847d584ac8cab)) (q (w 0x1d1c3a78a151552 0x195406882fd0a0e 0x45c08d8119110a 0x25cc24f83c7021a) (w 0xbac28a88a7067e 0x1fac6a18fa296cf 0x1eb43318225149a 0x31fc31e8b950f52)))) (q (q (q (w 0x31c6175849f07ce 0x8845ca83e31dc1 0x31c44de85cb04a2 0x127c28985070956) (w 0x12406d82eb12e6 0x8943f586a29c57 0x2e543d686630d0a 0xf9c63f863d18e2)) (q (w 0x18f606d82eb093e 0x12fc4ee83e318e5 0x141c3a389ef0d47 0x31c624f82fd0a26) (w 0x324c03b821b1c55 0x31c407380eb110a 0x124175833f12e6 0x19544424e2b821a))) (q (q (w 0x1aa72ec0d101ce 0x32ac22a86ef1bfe 0x39b473f86d71652 0x202455484ad079a) (w 0x464655c9ef0f0a 0x1d343a781170236 0x31c428985070e8e 0x27347158e5d05fa)) (q (w 0x127c5b389d10d76 0xbac28a88a70aa2 0x1242ba8973067e 0x39b624f86a296cf) (w 0xf8c29686d90f75 0x127c25f89dd1e6a 0x1dd45b28f2e9d83 0x3e8c2838e7e9e7f))))) (q (q (q (q (w 0x4647ed8f3f0f4a 0x127c1b283c70236 0x2fb21e3c2eb067e 0xd742d885b502fa) (w 0x1d7418b83150442 0x3b040bb81790f62 0x172c25a8507055e 0x34406d80eb137a)) (q (w 0x229c4708c710c7a 0x274419f82eb0a2a 0x1242ba8973078e 0x2ca415f89c682fb) (w 0x2d944f7880d13fe 0x10243c4877f0f0e 0x12ac20c847507c6 0x18f602482eb032e))) (q (q (w 0x1d1c3a68cab0e9d 0x144c283863d05fa 0x124175833f093e 0x2d9e5b389368c7b) (w 0xbf40ff8bfd032d 0x144c3f587af0ebe 0x149c5498ee50f26 0x1d543ac875b0a52)) (q (w 0x1a0c1b28315124a 0x7fe175833f093e 0x27bc3878aa91db9 0x27b4492c7470e9e) (w 0x47c2f48b669957 0x2d9e1188fc68bd3 0x552760c5151121 0x19c7e54edd8e12)))) (q (q (q (w 0x3bcc73f86d90bd6 0xcfc1f387e90a52 0x1e52772c5070d06 0x46c79f81970492) (w 0x3ca41758365084e 0xcfc17a849f01b6 0x2d127b2c6830196 0x2a4c416883b0eda)) (q (w 0x46c08c82fd1e7e 0x1a0c19f82eb06ca 0x32ae08b8caa968b 0x19c408f4f3f81ce) (w 0x4a4787411f8bd2 0x3c3e08f8d068bd3 0xadc3aa855d04a9 0xd9403b8cdf062a))) (q (q (w 0x24ac4d4881705d6 0x4ac09481230a16 0x12419f85d90d6a 0x3b444d2455d821a) (w 0x15742858fab933a 0x124787811f021a 0x36122aec14503fa 0x7f47f6c5130a0e)) (q (w 0x3804341899f028a 0x1764285899d1352 0xbec2bd86949fdf 0x3fc654989fd0f26) (w 0x3fc43aa8fc10629 0x26a4175868306ca 0xcfc24f892b133a 0x142c7f9c14503fa)))))) (q (q (q (q (q (w 0xe5402486cf1fde 0x3fbe2ae8f0f023e 0x11d41f1878116e5 0xf2c3318a991fe2) (w 0xbac19f849f1fce 0x3eac08c8a998236 0x124495899d134a 0x142c7d5c14503fa)) (q (w 0x15747f786b51496 0x26a22aecf0f023e 0x47c4ad833f1fca 0x17bc7f44fe78092) (w 0x3f9c34b86b5134a 0x43408f895b1e1e 0x35ce6b98c429fcf 0xd747b0827117f6))) (q (q (w 0xbb4190831f0442 0x1a0c4cf85711ba2 0x256c19f89a91c02 0x198c6ba4bfb9196) (w 0x17bc7f48619182a 0x2fec34b86b5134a 0x144c4ad849f1fce 0x47c787833f0a0e)) (q (w 0x113c7a746198092 0x27746bc836517f7 0x1d1c4fa89ef1d06 0x1864495811713da) (w 0x3ccc4ad899d10f2 0xcfc08f82f5093e 0x47e285855d0092 0x12b425f80431ec5)))) (q (q (q (w 0x1dfc52689ef156e 0x120c1f38b730f02 0x10e2b8849f0796 0xfa4327803b1729) (w 0x120c1f38b0a8abb 0x3e3230cc49f0796 0x19c408f464f80ba 0x46431e411f9e1e)) (q (w 0x35d6151823c9617 0x361a787c25504a2 0x19527a7c89b1e86 0x7d47438a891c6e) (w 0x253c0958515114e 0x3bc4494a89934e 0x1c471bc5150faa 0x77c5118d7b1836))) (q (q (w 0x3d8e36284e71447 0xb4c1d58be7172d 0xdec0ee8fbd1546 0x4ac7b189431196) (w 0x386434e4a899512 0x208428988391656 0x2ea43d785290a4e 0x183c63f87e907ce)) (q (w 0x63a7b1c683093e 0x3dce7b98fe7833e 0x8b44d9821b0495 0xccc1d48be71d92) (w 0x3e47b189bd1ee6 0x7f40248515114e 0x27340fa88e1028a 0x324c03b810d0d8e))))) (q (q (q (q (w 0x3fa64d386bf13a2 0x28542d283110d39 0x39fc256879b156e 0x3d8c29485270232) (w 0x127c30787e907ce 0xea40274fef8d06 0xf2c3d1404f85a6 0x375c10385cb1366)) (q (w 0x26f4119804f0496 0x1c451385591fde 0x19540778975006e 0x14544538e871cba) (w 0x7d44e689d11fd2 0x253c49b86c70d7e 0x12424f88e1134e 0x13e544814503fa))) (q (q (w 0x361c32ac5151125 0x77c09481230faa 0x3dca3d1c6c509ce 0x4340248ec90666) (w 0x145433f8f4e9513 0x1e8c0948123102e 0x59a3d1c11f009e 0x77c03b80711c6e)) (q (w 0x375e36284e7147e 0x3e8c7c683070f41 0x46408d8e7f1fde 0xf9c7b185290a4e) (w 0x5140fe849f0fd2 0x19fc02743078d06 0x1c47ab4e37823e 0x226c71b8a271b7e)))) (q (q (q (w 0x1e8c6eb89430a2a 0x92a027c11f009e 0x314c1108f730752 0x36723d1c10d093e) (w 0x86c3d189bd0b96 0x23844b98a891366 0x1e8e7dd8515114e 0x9c23882b70c91)) (q (w 0x146c11088030ace 0x1fa41f38c531752 0x26f2013c49f0c1e 0x35ba013c027169a) (w 0x26f26b7c60f07ce 0x217c2438d6f054a 0x1e8c4d9805d00ea 0xdec7dd80271512))) (q (q (w 0x25cc08684b50276 0x7c436389cd11c2 0x27443418515114e 0x90c53940278d7e) (w 0x382449285cb062e 0x90e17580e71366 0x3240a180050211 0x1cec7d387088193)) (q (w 0xa961b5834502aa 0x3a0c4f6805d06d2 0x2a2470489250486 0xbac7b189bd0192) (w 0xbd424f8027126e 0x39c4708973021a 0x13b436389cd110a 0x229c0f884a7096a)))))))) (q (q (q (q (q (q (q (w 0x1afc4e886830a2a 0x13c08f894f0092 0x314c7928944804f 0x251a3d1c49f1182) (w 0x1a0c25a87a316ce 0x293c46089468f47 0x2e847e34d9d8ba2 0x212c2438d6f128e)) (q (w 0x1f543d1805d1a06 0x12d4185813b026a 0x1e8e08686831b3a 0x1d742298e191d05) (w 0x1e943cd85130a0e 0x3b245f5884b868a 0x39c49d849f0aea 0x2e8433889449743))) (q (q (w 0x25443d189211743 0x21bc360894d0d6e 0x1b1408f8049021a 0x144c2838a7e8f47) (w 0x13c3d180269a07 0x3b2442584ac804f 0x1e8e073849f0796 0x92402e87931db9)) (q (w 0xd14103873b049e 0x29cc1b4836b0442 0x172c741831713da 0x1e8c4d98e09124a) (w 0x39c24f8f63137a 0x124175868312e6 0x23045b3899e8493 0x2672425c9a7096a)))) (q (q (q (w 0x4ec4258d9d8ce2 0x3672425c9a7021a 0x3c4c42580c91512 0x12d425385151136) (w 0x1a0c4d382f51196 0x26a44d2804912b6 0x269c4a186b90d86 0x9e027811f004e)) (q (w 0x26f40d9851b0fd1 0x316c5518231082a 0x145445388e106f6 0xf7c2d840c98d06) (w 0x172c0d98a010a7e 0x26f44d98f1b0486 0xb4c16383a9074e 0x45c1248f630f46))) (q (q (w 0x229c0f880c9126e 0x23844b980490a2a 0x1afc4e886c7139a 0x83c01180e08193) (w 0x2212070c6f70e42 0xc6a064c94f0192 0x1ebc11088391146 0x301a121cc7f18a6)) (q (w 0x167c2068e1d00ce 0x1e8455b878510ca 0x45473f84ad0f36 0x90c29485270222) (w 0x251c30787e907ce 0x253449d849f1c02 0x1a0c02480e70d82 0x90e36286b712a2))))) (q (q (q (q (w 0x253435b8ba112a1 0x12408f86c50d82 0x21bc1218921022e 0x32608f80c90d8a) (w 0x90e1bd8d4b1f79 0x256c4d387a31b39 0x90c4958879022e 0x269428a889b1e26)) (q (w 0x250c35c86c31352 0x9c06489a71196 0x9e08f8049009e 0xc5c027c29906dd) (w 0x142c01340c99d06 0x47e50685fa804f 0x26d2121c5151149 0x198c3b0436f8ce2))) (q (q (w 0x1c863f483e713a6 0x81c4d98a9d1379 0x94c12585d50b9e 0x2a1c11783851eb2) (w 0x58c7c680ef12ea 0x269c0f58e8711c2 0x25d40778a9e870b 0x7ac743838500e2)) (q (w 0x374c60a4385934e 0x4ac28a88a7067e 0x20246ff47618d06 0x281c16a883710be) (w 0x8544de824b0c1e 0xd747b0838b1f16 0x3bc4ba8a87045e 0x3a1c34b88e102c6)))) (q (q (q (w 0x348c4de484b939a 0x1e442f82c11c02 0x1d844d9884b00ba 0x229c0f58385139a) (w 0x269c24f812b0a2a 0x1d521c2c0490d06 0x127c0ff83151fe2 0xd941758683067e)) (q (w 0x1d867e083c683ff 0xe1449b884b83fe 0x160a1c2c04912e6 0x15c41e588c10d1a) (w 0x127c63f87a90fb6 0xe1463289d09147 0x32f2460c94f110a 0xb5c51b4a019146))) (q (q (w 0x175410d8f0f04aa 0x4a403b8a011366 0x43447085411926 0x100c71589b29403) (w 0x9c0248a01139a 0x253c1c289d1134e 0x280644288c1126e 0x174a506c38916b1)) (q (w 0x26cc1e58da101a2 0x129c74383dd1e2e 0x269c0f58e07093e 0x2a1e246881e8ba7) (w 0x369450685d304dd 0x23844d381eb0a82 0x46408d863c8ba7 0x7ac20189b302fa)))))) (q (q (q (q (q (w 0x15044428515114e 0x27344e889a712e6 0x274419f80270ba6 0x145445382eb070a) (w 0x1244a788c1126e 0x15a20beca01110a 0x142c0be43858a82 0x1a416085f282fb)) (q (w 0x273442f8403838e 0x14d440f8493092a 0x13b42b7856908ba 0x145445381d9028a) (w 0x9c25a84a7134e 0x253c0be80e7067e 0x229a0bec50b0092 0x174e47085151692))) (q (q (w 0x29b4453834d1b95 0x7d447085d30a2a 0x341c013817d110a 0x18f6249856e8ba7) (w 0x15a429a853f103e 0x51425a84ed03ca 0x5f40138d07094e 0x1a415248c18ba6)) (q (w 0xc9442f89ed062a 0x29b416f89251c12 0x127c12487a31ec6 0x1a0c07388e112e6) (w 0x24dc08b804905d6 0x274428a88a718b2 0x5f40138e0b11c2 0x341c46089cd0ba6)))) (q (q (q (w 0x9261188fea82fb 0x141c6c28a4510f9 0x21ec44386830a26 0x215a152c4b503fa) (w 0xc96073884d1f3a 0x132461d88310c71 0xb8c2b5865f0a7e 0xaf419544c98932)) (q (w 0x2ccc531836106ce 0xc940e388af1976 0x36144a345d381ce 0x174a426c93b128a) (w 0x13245b3884d067e 0x12425a810d0276 0x19c47ba84e7054a 0x1a0c0be85d9004e))) (q (q (w 0xe7a264c5070a26 0x174e0e38069174a 0x15ac0d6c1ad0179 0x174c1928499010a) (w 0x3ef442682d7067e 0x139c15280e71c02 0x1242ec86711eea 0xd7428385130d06)) (q (w 0x5f401384c9063e 0xc962648321040a 0x17b432b8a45137d 0x1e043f3866b1816) (w 0x236419f85eb1b42 0x127c25a8951136a 0x132607386710bb2 0x225444e833f1f39))))) (q (q (q (q (w 0x1a0c07385151126 0x9c0be84c90ce2 0x132419285d38092 0x19c47ba84e7054a) (w 0x5f42ec80270092 0x21b4425886e854b 0x24b2192c0cb0092 0x3e741e384c98ce2)) (q (w 0x39c34180cb067e 0x3a0c78489dc878f 0x1d744f78339068a 0x2c743d2879b1b42) (w 0xbac073849f17d6 0x1240be8671022e 0x5f41e389210a26 0x2ffc19280490196))) (q (q (w 0x7fa192c2a502fa 0xcfc65543c7822e 0x254449c884b81ce 0x1241528325110e) (w 0x632152c17d17fe 0x3c8c068818f0516 0x38841e581791b42 0x381c433888910f6)) (q (w 0x39bc20c428b8a82 0x11c43d681970f0a 0x12ac2b58e6d0aba 0x154424f85130a0e) (w 0xf84777432585d6 0x157663f84bf10fa 0x33ea192c6970649 0xf747b480050056)))) (q (q (q (w 0x3d6478b82150bfe 0xae6d28a0d18d2 0x4342ae83251bed 0x1764253828b0056) (w 0xcfc17588670196 0x21b428a88631c0e 0x2ffc24f804914e2 0x21bc2a0802702fa)) (q (w 0xae152817d17fe 0x195c4978f69146d 0x1f9c3358c0b0bda 0x2d7c4dc8da10f02) (w 0x22d4073849f125a 0xc963f388ba8517 0x15042ec86710515 0x9c0be8cab14e2))) (q (q (w 0x2772145c04901ce 0x1d1c4f78d7917f6 0x12419f828a8abb 0xd1470480c88517) (w 0x248417581171e7e 0x29c401580e70516 0xa9434b80270092 0xa2e28a88628057)) (q (w 0xac0be8bff03b2 0xac0ec85d3054b 0x14541e388a88ba7 0xa942e980cb1d82) (w 0x195401581d90092 0x3b022e9c02b03b2 0x76432a833f1e7e 0xac2e982a514e2))))))) (q (q (q (q (q (q (w 0x302a015c0270092 0xa962b886570bda 0x220c443868307a5 0x21ea2e9c5511596) (w 0x288a2e9c5d31f9a 0x174c43784e70256 0x19562e886808ba7 0x5f4338802b0ba5)) (q (w 0x26ec2b888c48ba7 0x2aa43ef882b1a3e 0xf2c25687a1149a 0x91c1904657893e) (w 0x174c0138a70848f 0x24b42138e408ba7 0x175c56589b1136a 0x9c02484e70d02))) (q (q (w 0xfbc7b2484d82fa 0x220c443886d03fe 0x2132457c1fd0092 0xfbc5a2484d83fa) (w 0x221c43688af03fe 0x7f4024884d1106 0x14547a1838483ff 0x15440be802709ce)) (q (w 0x7f454c8ed0870b 0x2136338887a87df 0x220c0be80db07de 0x3cd458543ef8092) (w 0x1d1c4f783cb18e2 0xbac1f78da105fa 0x1a5c1c2888310da 0x12424f833f03fe)))) (q (q (q (w 0x2fe20ffc1fd0aa2 0x4341c2cc0b0c9e 0x17bc1f388a30ae2 0x175c5278947163a) (w 0x253427386810ba2 0x127c2e981ff10de 0x15440be80270092 0x3f944d841ff8056)) (q (w 0xcfc073896f139e 0xf4c3318c0a87df 0xf4e24f85ef0796 0x4547008ee51355) (w 0x26d47f0810d0222 0x141c1f783d312be 0x39c0a28551093e 0x43445143d38092))) (q (q (w 0x19ac6d045d39496 0x193e2f783cb1816 0x19c40158a7107a5 0xf4e0ff802702fa) (w 0x8c45b38ba304fd 0x15c44a3827f8ba2 0x251458e85ef1816 0x12d433883d3129a)) (q (w 0xac0be82f5093e 0xf4e02481ff01ce 0x127c3278f3f1269 0x15046c148af81ce) (w 0x12419f88ae9183 0x23160bc818c915f 0xcfc0be8f3f0991 0x35e2264c8af0092))))) (q (q (q (q (w 0x1d744f78317184a 0x251c3d2879b0ba2 0x39c24f88a317d6 0x22be2ba811705d6) (w 0x157608b849f0ab9 0x132449088af02f9 0x1241e9802b03fe 0xc5c14c80e0915f)) (q (w 0xce41a28a731d06 0x22bc79f89251c12 0x132449082eb022e 0x39c015849f07a6) (w 0x2dfa015c04903fe 0x19c413f40e18c1e 0x142c7f6899e83ff 0x26a213fc1fd0d06))) (q (q (w 0x319413f83d38a16 0xbd425a8b3503fe 0x5f401385d90092 0x1326285899c84ff) (w 0x9fe0be867104fe 0x267c4d2839701c1 0x10c4df40e18a16 0x10e07089a9139e)) (q (w 0x122070c50b133d 0x12402180e10ba6 0xbd425a81ff0616 0x132413f817d0092) (w 0x250a021c17d0ce2 0xac02180e18a16 0x176432b83ee8087 0x12d432781ff166a)))) (q (q (q (w 0x5f433882f5093e 0xcfc0738145004e 0x19c4285899d0092 0x17644a6427f82fa) (w 0x250c25a8619166a 0xfbe3388945028a 0x9fc1f781ff128d 0xbd425a804301ce)) (q (w 0xac0be80270092 0x161c55b84fc8087 0x3e943c0877f0826 0x3e343e0805d081a) (w 0x1d8408d8da1032e 0xf9c1758571021a 0x24ac4cf83cb1146 0xcfc065849f10f2))) (q (q (w 0x3eaa0cbc50b0092 0x12443c8ff30d1e 0x5f40cb850b0aea 0x65c2858d9c832f) (w 0x15744f6419782fa 0x65c285892b078e 0x32c0158049067e 0xac07040438086)) (q (w 0xd14027402b8086 0x392c28a889e8087 0x5aa027c99f11a6 0x36c427381f5048e) (w 0x219c725828a832f 0x65e451810d032e 0x232c77e8f211135 0x65e0cb88790a2a)))))) (q (q (q (q (q (w 0x12d40cb81ff009d 0x3eb45a4404f85ea 0x227c123cdcb032f 0x21f40fa88d30a2a) (w 0xd345c2427f933e 0x2d241698a6d144a 0x36c4433828b078f 0xac45ab43ef8ba2)) (q (w 0xed41aa8be70993 0x2e5c1ca8ab10766 0x13f6465857505c2 0x3ebc123c1dd048d) (w 0x2f9c78a455d9196 0xfbc2ae88788b0f 0x174584427f84fe 0x7d46e6816b01a2))) (q (q (w 0x3c7c79e43ef89ce 0x39142f788871816 0xf2c2b8849f1106 0xa2a2aec86707ce) (w 0x21b4175855d1f36 0xbd424f83ef10ce 0x4341f383cb009e 0xe12027c27f1146)) (q (w 0x176427e43858796 0x21e41c285ef134a 0xf9c451810d009e 0x12413f8571093e) (w 0x13e0be802b004e 0x9fe497868f1271 0xe160f48be70769 0x13a1f7c1e90b0d)))) (q (q (q (w 0x1cac73c404f8a16 0xe0416383b289fb 0x8ac6a943ef87de 0x15766148efb1732) (w 0x7fc4698e4b113d 0x132612f84c883ff 0x161e0f88bef0766 0xf842e9ced3062d)) (q (w 0x227c7a482eb022e 0x1e943ae81451122 0x93230cc79b13de 0x1862327c203040a) (w 0x12b417a851503fe 0x13ac073849f0796 0x129c25a85d90d02 0x193c2c382a5028a))) (q (q (w 0x1764170868109d6 0x5142ba84b5094e 0x1e843c2879b156e 0x39c24f83cb095a) (w 0x45c3d189be854b 0x7fc44f892f1e3e 0x26ec46989630a2a 0xa9417a84b5133e)) (q (w 0x124013802b009e 0x2c9a2c3c17d0ba2 0x35e4086822118b6 0xf9c4518bf71816) (w 0x2adc4f785750ae2 0x127c1e584ad0f36 0x14540ff465781ce 0x12d434084eb05ea))))) (q (q (q (q (w 0xeba0ffc145094e 0x87a1a6c34d06ea 0xaa4455821f9ce2 0x29b45f783b304be) (w 0xd3617a81f1069a 0x127c1a685150c31 0x8147e388d2869b 0x13ac0ff834d001e)) (q (w 0xa9432b85870d02 0x12d425383cb095a 0x5f40158027093e 0x13c07381450aea) (w 0x123431c404f8092 0x7fe32c86611876 0x13a152c1bb0769 0x2ffc43d404f8a16))) (q (q (w 0x5f42858671133a 0x145444e434d809e 0x26742c3c8cf1c96 0x43418346198ce2) (w 0x24b443d89b11ec6 0x7f402485d71c82 0x26746d8887a860f 0xc1c32cc6710caf)) (q (w 0xac0278619069a 0x382c4da430782fa 0xc1c32c85d7133a 0x13c0be802b004e) (w 0x3c4c1d743078a16 0xc54199834706ba 0xbac08b8e091e7e 0x39c4ce8587125a)))) (q (q (q (w 0x5f401580270ce2 0x142c0248307009e 0xae0f483ee804f 0xe72027c3e11ea9) (w 0x1e0c321417d8dd6 0xd360e683a4860f 0xfbe11283f11729 0x3c122c3c2c11a75)) (q (w 0x3d84191461986be 0x36f45bd8e048647 0x28ca32cc2eb037e 0xd7459246eb894e) (w 0x48c09487d48ec3 0x1e8e40186428f07 0x1c823e0c75d1be1 0x1f242ab47218c1e))) (q (q (w 0x3de41d747c98c86 0x22ae0eb8b491147 0x228e0f288a30769 0x141ee48af8666) (w 0xfbe08d83ee924b 0x251a4afca250365 0x2dec0aa4a018b82 0x28de04f826e9447)) (q (w 0x293e4d985c31399 0x2f4202ac0550b69 0x26ca531cab7142a 0x3f242da4a898b1a) (w 0x29cc13c89ec9533 0x2a766ee891684f3 0x26f2551cb7b0605 0xb445e74ab18b82))))))))) (q (q (q (q (q (q (q (q (w 0x2b2e0df889a85a3 0x3c9a027c221009d 0x285452f4b098712 0x2c967b081b69617) (w 0x29fa593c12b02d5 0x3d842624b4585da 0x2d9e15d8f3096b3 0x2eda309c6110c25)) (q (w 0x2e661c7812b1e72 0xbf251ec1cd1479 0x2e8617583651d7a 0x17a25d1c0fd1c19) (w 0x15345e645e98256 0x2f362e18c84974b 0x3ac25e7c6bf1c15 0x7644e14bd183c6))) (q (q (w 0xe5e2de83969387 0x2c6a063c2f3018d 0x80c1c94b1b83e2 0x2fee1dd8ef48727) (w 0x3a32197c00d065d 0x17841354c078bc2 0x184e2f1861284d7 0x1fa2157c1d3055d)) (q (w 0x75c20a47e98b82 0x302e0008f6e882b 0x35b2390c5c10e41 0xda47f14c3b88ea) (w 0x1aa60ea86a898b3 0x2d7262dc6bd1995 0x16fc5bf4b5d9942 0x31e25280c696ff)))) (q (q (q (w 0xcba638c1d518f9 0x3bc7c3432f884a 0x1aa603686a898fb 0x163248cc5c11231) (w 0x170c0134c8587ba 0x71c03481589943 0x326e29a8c9a9957 0x30e67b08c391f29)) (q (w 0x54a65eccc90b45 0x2b3c3834ccb837e 0x188e765862299f7 0x29fa683c1790365) (w 0x72c43146898d12 0x19ac5ca4d1f838a 0x15aa182c117060a 0x326c2b54d23891e))) (q (q (w 0x1c2c01e4d3b83b2 0x1dac3b789f513de 0x179468b869c807b 0x244a68bc5e70bc6) (w 0x16fc0244d4b8b7e 0x35b62e180489aa7 0x360e15f82bb0e75 0x2c1e4f78c23160d)) (q (w 0x18a43c58e950335 0x7ac085419b84d2 0x9a60868df08217 0x54a3c5c6731201) (w 0x282e25281111416 0x20724f3c9e702a5 0x308e77383030416 0x159a6c2ce85073d))))) (q (q (q (q (w 0x8141904da1891e 0xe7c5b383a29b4b 0x36947de4b679d0a 0x1fc08381929b7b) (w 0x67470b80ba9b97 0x2740db4dcd82f2 0x1d9e12e87669ba7 0x16ca6ebc47d0c85)) (q (w 0xafc7424df79642 0x183442d85b29c0b 0x19944f1869b06ba 0x28544f78523160e) (w 0x2c1e1e1883090b7 0x373603f81d91b99 0x38161cf8e050749 0xc4c20c85f11bad))) (q (q (w 0x128c5e6878e8be3 0x3cc26ebc4bd1172 0x2d9e5b38e0504ae 0x16e2704c2ed05f9) (w 0x130452c83e10c1a 0x3952706c9ef142a 0x13c52c4e17894a 0x10ae21588d51c3b)) (q (w 0x385a376c0f70dd9 0x389446a84bd06d6 0x45c18580cb13de 0xc0c13983a49c2f) (w 0x2854215433b8676 0x10ae291811713de 0x38ae3ae883b0d3d 0x3b8271bc0450981)))) (q (q (q (w 0x1046208840f0792 0xeee1dd83bd0975 0x296445c84510ff9 0xfa44f443bd8982) (w 0x278a228c11500c6 0xef452c84bd053e 0x1ff608b8e2e877b 0x45c46a8e371c2d)) (q (w 0x2bec56149e393de 0x148c1b28df11b02 0x27bc50a83bc9587 0x36060e38d96877b) (w 0x2eda70bcfc71159 0x9ac3224e2f8c1a 0xd9c1b083990d32 0x186243806084d7))) (q (q (w 0x7f436986fb01d9 0x1b4e2528eaa8d33 0x1a6408e84a50979 0x1bee2348566823b) (w 0x1e7607981010f39 0x35f265bc73b196d 0x2a5271bc15316f6 0xbac08b81c101be)) (q (w 0x2a4c4f78a0e9c83 0x283e0a987090e0e 0xc7418f82211081 0x2a8e55181589083) (w 0x32f25a0cb41081d 0x32f65ca83170cd2 0x32f2722c68f11a5 0x3312182c3050cda)))))) (q (q (q (q (q (w 0x30645fb4cbd8a66 0xf9c4f78ab70982 0x392e1c18dc29833 0x395a72ec1171c6d) (w 0x45c1824e5785e2 0x2d2e5a58e82860b 0x2532736ce190629 0x19b463f4a019402)) (q (w 0x39fe17182529cdf 0x1a62029c053036d 0x19943904e8d8da6 0xafc30c47218fd2) (w 0x28a23f4c3a5073e 0x187a74ac61107da 0xeca30fc69b053e 0x11ec20c469b8376))) (q (q (w 0x3aae010869888f7 0x375a758c12b1ba9 0x3ac441f4dd787c6 0x398400b4eb19122) (w 0x240078203040a 0x4647544e618026 0x178c5bf89b69d53 0x17842f18ed69d7b)) (q (w 0x1cdc14d86209d93 0xa6e75e8b7f17ee 0x103c204801f07a9 0x1b5c2528ef88c43) (w 0x174a035c06b0dde 0x1aa377c3e10972 0x2ff4204840f003e 0x1fa2035c1fd07ce)))) (q (q (q (w 0x36325fec75f1e62 0x3543704d8d822e 0x12dc2cf4ebd81c6 0x78c2b544b78cd2) (w 0x33060338cc09d97 0x3b4608a83f10981 0xc9a636c4a518d9 0x1692193c3e711be)) (q (w 0x1a72769cba90622 0x2adc7694e9b9d36 0x2adc50a8e9a9da7 0x3745d64e9b8c1e) (w 0x3b5e394872d0dae 0x13025cfc2df173d 0x2eb436f4dd79bae 0x30c34c40dd81ba))) (q (q (w 0x3b7628d8d68975b 0xc9e4f78ab7064d 0x155c03180670f86 0x2b6a770c3e715f2) (w 0x2b6e4208c1906ba 0x19b425b8cc90629 0x7140e6883e896f 0x1a2c1b4869e9993)) (q (w 0x1be419a82fa9dcb 0x8a472a87290416 0x2bfc18a811b1ece 0xbac3ae8b65161e) (w 0xdf435e8e3a8453 0x3b9e0f7856a9c77 0x3b264e084831d91 0xf2c4a58a9b193d))))) (q (q (q (q (w 0x3bd626a84ca9ddf 0x3be648b8d0b1291 0x37ba658c3cb1961 0x136c2674def8d8e) (w 0x4fc2674f05827e 0x264c78289c49e13 0xff42694f059262 0x264c29d8f049e2f)) (q (w 0x25961ae89649e0b 0x2714339850b1305 0x1a62782cf051342 0x1b643c78ef30a12) (w 0x27ac34e469983fa 0x1d1c5b28a15105a 0x1a0c17582fd1742 0x3c6e0208e5493d7))) (q (q (w 0x17ea6d0c53f1b41 0x14444be4435886a 0xb044c38bff1e43 0xcf40e1876b0742) (w 0x225c304890d1d6a 0x74c540893f10a2 0x2c9c0b48a2703b6 0x148c0958e011302)) (q (w 0x24fc0e6855682d3 0x121475a8aad0f86 0x148c0b4807910a2 0x5a60958e011302) (w 0x1dc03888710fa5 0x13442a483fc8c13 0x3c8679088969503 0x25ec3048b2703a6)))) (q (q (q (w 0x4ac700897d02d2 0x3c8e632898a82d3 0x29a44c38bff02d1 0x19c4486897f067e) (w 0x262c1ae82210cea 0x292c2628321127e 0x4ac7008981155a 0x3c962ec8d3882d3)) (q (w 0x35dc5bf82090c25 0x1ea43d687db0fd6 0x3b543328685097e 0x33e41f385ef0d2a) (w 0x2c82793c8210fb2 0xc8431384c717e6 0x35ca5f9c5b10b6a 0x232a6b9c36b0446))) (q (q (w 0x11c0524f318a16 0x5740d98a6b08d6 0xb6e1a582da814b 0x29ae6338c0d18ae) (w 0x319e3878aa91abd 0x191a6afc5411ac5 0xe40ac4f399fae 0x3d2654b894a9e7f)) (q (w 0x3d3e5ad86e31225 0x2142519c1e31465 0x1f6c64f4f5580d2 0x3d8e1e58c9e9eb3) (w 0x6440c7802d0121 0x24624a8f1c805b 0x177a0c7c5371b8d 0xd1c72045df8b82))))))) (q (q (q (q (q (q (w 0x18bc1f985ae9b8f 0x17dc2f789fe9c83 0x55c00d81529ecb 0x8941f883048037) (w 0xd0419b832a87e3 0x127c7b58f629ed3 0x3bc402c8e989ed7 0x476746811c9d33)) (q (w 0x1f5a746c3c30995 0x3dbe30686250d3a 0x23f27b9c4db183d 0x159247ec3650d06) (w 0x1adc631817d08e2 0x17bc47e87d70a72 0xe5c7c44f7989b6 0x3e2e29187209f0f))) (q (q (w 0x23c2661ccc30ed5 0x2f9c44b4f9d9c02 0x3e760958f9c9f47 0x23c27d2c4e7183d) (w 0x121457c416982d2 0x3eae2918f229f4f 0x260457c85bf1769 0x76c0604fad9f3a)) (q (w 0x214403c8255050e 0x25fa0edc471090a 0x17460c8255042a 0xf9c2ab8fad0f86) (w 0x76c7d58f9d1302 0x21420edc8f10bb2 0x7140e688971d7e 0x30664618fbc850f)))) (q (q (q (w 0xa1c44b8e870fa5 0x76a143c1bb038a 0x8bc60c828705ae 0x76e478812b0642) (w 0x4ac0ed8aad127d 0x34b40858c0483b7 0xc7c19082a90476 0x25f2085c4e717fe)) (q (w 0x3e74095810b03b6 0x393c0b441db8cea 0x3c8a0edc14503b6 0x3e744c08e4f1f16) (w 0x25f40ed8987028a 0x2eea0b4c16909ce 0x12045bf41db87ce 0xf9c4f78ab70986))) (q (q (w 0x16fc2b88f268477 0x120633a890c850f 0xa6a261c6b714e1 0x2adc67c8c7f09f6) (w 0x1c1c22587db13de 0x27a40ab8b410e12 0xf9c2df85710b1e 0x13ee5f383ae8537)) (q (w 0x29144784bbb83e2 0x386a60cc4b51302 0x2d041438063156e 0xf9c2df8571067e) (w 0x10643958aa10902 0xf24290851d1cf2 0x120c2168ee1079e 0x2b8c4c381cb0bde))))) (q (q (q (q (w 0xc2c4c189530d6a 0x15c434b816910ea 0x3b82240c3e70b7e 0x24fc24181cb0662) (w 0x23c4792855d130e 0x25f443a830b12a6 0x163c0b484b509d6 0x30642b885bf0902)) (q (w 0x12064bf84c312fa 0x21d40e5833f15b5 0x21022aec52302d2 0x24342ae893f06f6) (w 0x262c291897f0cea 0xd14748455d8902 0x15762ae8c1895b7 0x3066306851b14a5))) (q (q (w 0x1b147c48397127d 0x24fa696c6c1130e 0x2ea41cb8287115e 0x254c4c38c2f1f12) (w 0x26041f385bf1186 0x22be0f28f96850f 0x149c2948a210f65 0x1ebc67c84c118fe)) (q (w 0x1f9c3f68b650fb6 0xf9c2df85710fde 0x39c416b8f609c37 0x386c5fb8221063a) (w 0x34b414388af127e 0x21d4461898312a6 0xa1e4c0897d02d2 0x9ae503826b02ad)))) (q (q (q (w 0x24fc36282df1309 0x121c42881e304d6 0x1b84031826b9ade 0x31fc3328bcd0832) (w 0x200c3d7883711be 0x1fac29387070fb2 0x35747ea8ba90fda 0x17644c38c2f1f12)) (q (w 0x260c4a98019050e 0x4344be816910ea 0x26041f385bf0ae2 0x34b409d87d29a5b) (w 0x1574240898b12fe 0x291433a890d11e2 0x9aa696c8f1096a 0x20dc29385bf12a6))) (q (q (w 0x1ebc63f86650fd6 0x5a443a8f890fda 0x19c03186e084d7 0x31fc5e6841904d6) (w 0x1f6440187af11be 0x2ea43f685270e0e 0x30bc7c48d5d1faa 0x21d44c18953130e)) (q (w 0xf9c2df857102d2 0xa1c3e9426b9302 0x9ac2ec8321045e 0x14a43c8428792fa) (w 0x1b846b7cd0b13b6 0x1fac00c89fd106e 0x8bc5fb87d30fce 0xc84341835d0442)))))) (q (q (q (q (q (w 0x254c457893f063e 0x1b8429485f09d0f 0x200c41b8cc10e42 0x1fb455b87eb0f0e) (w 0x3a1c4c38c2f1f12 0xf9c1438111022a 0x34b470089810b7e 0x21d44bf898312a6)) (q (w 0x25f4240898b02d2 0x19d448688f10aba 0x20dc3418d6e850f 0x2fdc3f387eb13fa) (w 0xc8449f835d0442 0x254c09a8aad063e 0x2434240898b12fe 0x38022f8c2870cea))) (q (q (w 0x1e1c6604d2d826a 0x3e2455087ed8fda 0x21d44a9898704d6 0x26041f385bf02d2) (w 0x1fb63f68f2a84d7 0xf9c2df85711542 0x22bc49f4cc18e5e 0x25f44c189531c36)) (q (w 0x88409a8320915f 0x9ac66088af17ee 0xa1c69689810be2 0x25f44788675121a) (w 0x254c240898b0aba 0x25fc0b488750616 0xa1e26d8f7484d7 0x120620d84391cc5)))) (q (q (q (w 0x31fa2aec2eb1695 0x1c1c54989ef1442 0x17c606f8ccb0e12 0x193a457c5d90c9d) (w 0x1e4174464f85c2 0x3c130824d1e1e 0x98613382050406 0x203c46587750699)) (q (w 0x4c1608dff1ef2 0x170c19f800f0012 0x6ec563816a85d3 0x19144078775074a) (w 0x5c7308079056e 0x12d42e185ef05d2 0x2440d880b09be 0x5e19f8013001e))) (q (q (w 0x5c174c671119d 0x4c00780090f9a 0xd3679287cc802f 0x3c00480170fe6) (w 0xd3200bc4df0026 0xd3600780090026 0x1f6c6d78f631185 0x232c241864b100a)) (q (w 0x3c00480131ef2 0x2d2e2f785c1067e 0x330615b82c11cc1 0x2d2c13085d7119d) (w 0x23744568cc10b1e 0x206440d880b069a 0x4c3ea84df0cea 0x16c21a6c00f0012))))) (q (q (q (q (w 0x22b41a688d30ba2 0x19d440c80170c1a 0x3c00487d5040a 0x8472a40178026) (w 0xbf414980410186 0x2d941ce8df11602 0x3dbc41d87750eba 0x4c1b282eb1b56)) (q (w 0x1a0c45f800f0012 0x3dcc46588d3067e 0x234c2da85b11522 0x30e4728267040a) (w 0x22bc30482b71d75 0x1fcc4568ab30ce6 0x2b24061858f084e 0x22fc33a8819025a))) (q (q (w 0x3c00480130faa 0x30e00b88e509be 0x240098c0f1015 0x17643e6434d801e) (w 0x2400984270fe6 0x1f32304c8bf001e 0x1824469881b8ba2 0x182600780090026)) (q (w 0x30c30486751161 0x3c00480130faa 0x5e1a6801711ca 0x4c40585e91b49) (w 0x1f32061c00f0012 0x230c2df834d804e 0x2400788d70ce6 0x182600b88c70026)))) (q (q (q (w 0x16d42d886271641 0x81430488d30b9a 0xba400788e1002e 0x109c061460991c2) (w 0x19d440c88bf0faa 0x4c004800f11c2 0xe72061c60911ba 0x199468c4627867e)) (q (w 0x120c32584bf100a 0x1adc6e048af8bde 0xc4430688af1196 0x27bc55b8bf716fe) (w 0x184a188c35d07ce 0x3d9c67c86450d0a 0x1d1c3ec88030d2a 0xcfc2f783111042))) (q (q (w 0xbac46e88bf06be 0x3b5441743118ae2 0x11d467e8f670d2a 0x27d454989fd08fa) (w 0x17bc3b5876d02fa 0x235c45f833f0c4e 0x19cc3e9482f85d6 0x1f44188882e915f)) (q (w 0x330413085bb0bae 0x231c3ea830b115a 0x237433a8819002e 0x30c3eb858f0c12) (w 0x24007801310ce 0x3194405426191c2 0x3c06187d704c2 0x30e43380130012)))))))) (q (q (q (q (q (q (w 0x1f34102800f1f8d 0x238400b80c311a6 0x3c004801310ce 0x2400987cc802f) (w 0x12546f440c3801e 0x8140078e4884c3 0x18262198f828623 0x1022295ca310a55)) (q (w 0x22c2417cd0107ca 0x3ac00148cf8cf6 0x1c0a001c2eb01b6 0x295c465470381b6) (w 0x3c00987ff0a16 0x25d44338009158e 0x28c60048013001e 0x373a559c4df12e9))) (q (q (w 0x163c4ba84d91502 0x3c009800910ce 0x1ffc5638a310fa6 0x219c00780090026) (w 0x28c633988e089b3 0x3cc2540c67312e9 0x2d2e00b88671b62 0x235c5a585bb004d)) (q (w 0x28c446184d90186 0x116c1fe40c391c2 0x3a7c6888ba889b3 0x39a25a5ca150c1e) (w 0x320453f408b8116 0x25a64b48158981f 0xb0a640c3e30981 0x32ca660c6f90e7e)))) (q (q (q (w 0x142c4614d0186d2 0x16ac4644a319462 0x16ae1058a930fb6 0x204a5c8cb911af1) (w 0x1247e380e71dde 0x235c10284b5093e 0x3446009800f0012 0x146c29c8b6f11c9)) (q (w 0x222c50a81f10ad2 0x204c7b185150fb2 0x1ffc26d86810ba2 0x230c2f785c31a22) (w 0x28c446586c50ce6 0x222e009800f0012 0x30c6d885d111a5 0x232c456888b10ce))) (q (q (w 0x2400987d11462 0x14e46154867801e 0x219e33888669117 0x1abc26781990ad1) (w 0x2a44615c6b70a72 0x81431d85b10b6a 0x28c446584db04ce 0x3c00480131036)) (q (w 0x81600782051c2e 0x183c34181a70c89 0x32ca0d3c5ef0b7a 0x3bdc1138a1506ba) (w 0xa4c15f80451042 0x69c5148c151016 0x183c341842714d2 0x16f446b88bf072e))))) (q (q (q (q (w 0x1f5419f82051026 0x3c004801310ce 0x1d343ef8f6284cf 0x4c409833f13da) (w 0x202a40dc00f0012 0x19cc461881b14e2 0x206413388e50d6e 0x232c2de85ef0cea)) (q (w 0x81440980171462 0x2400988670faa 0xc82102c2e9001e 0x71c1d24267827e) (w 0x7946f942e98582 0x8144ba481b8d7e 0x8160098009001e 0x30e2433c2f91e95))) (q (q (w 0x136c26548bf827e 0x8842dc881291af 0x28c646b897491cb 0x344610283c30a76) (w 0x8141e18ab309a1 0x39ac0e58e21158e 0x107421184291a22 0x3882563c4b5040a)) (q (w 0x152c2694ab39566 0xf0c29c8a309a23 0xbac6f04a31840a 0x34b628587d29a33) (w 0xf0c6354d6f89ae 0x35bc4ba4c6b840a 0x108c5188e6b18d6 0x28c61028429083a)))) (q (q (q (w 0x160a635c5d1160d 0x31245314d6f87fe 0x31ac4098a8f0b82 0x1f0c3e68a15040a) (w 0x146c73584830aae 0x10a409f84d314ae 0x81420e84230786 0x298e51887d7158e)) (q (w 0x2b64547860d11c9 0x285410283c3154a 0x23961b283a30ed6 0x309c18a80631cad) (w 0x1c2c3ab81570036 0x27ec33a88188037 0x3a3408684d70fa6 0x8141e1851b09a6))) (q (q (w 0x28c43eb8365158e 0x16ba3abca631016 0x2a3c30688130ba2 0x206610283c30d42) (w 0x39aa00dc10d0035 0x6c26884db1632 0x206441a88390f96 0x1d5c47282bf0576)) (q (w 0x298c40583650f9a 0xf0c21483b70f7e 0x2b1c102841d0846 0x6e4ba8a310fae) (w 0x10a4211841d1566 0x4b42684757840a 0x107400d8e210786 0x1d5c10284290846)))))) (q (q (q (q (w 0x1d5e6a18a7e8037 0x1f3606b80e50dbd 0x16d42d782ad07bd 0x1f5e3398d2c855b) (w 0x10742118429103e 0x14ec46b4819840a 0x108c40c8e6b0786 0x25d41028429083a)) (q (w 0x239604d8be69033 0x3cb24fdc54b1b15 0x28c659583450412 0xd32531c671171d) (w 0xd3640c8cb90f7e 0x252c2c582f916d9 0xf2c52687db13fa 0x1074211834c8b17))) (q (q (w 0x298c2e182050852 0x814214841d0846 0x183c45d434d915e 0x128c27984ba8f7f) (w 0x22ee27184b29033 0xcba1a6c34d12e9 0x18da197c53f03be 0x1aec66245318a62)) (q (w 0x2a3e33284be94c7 0x1ffa552c6731315 0x3642559c125025e 0x35436b4ac781f6) (w 0x230635b88c095b3 0x2c6624f8b9113d9 0x2e3e247849518ed 0x13f660584fd0da5)))) (q (q (q (w 0xc9a5c8c51714fd 0x2742193c06700c6 0x118405c4c49954a 0x2dec0ab44618182) (w 0x2f9a635c1171602 0xcfc56f4c77859a 0x32e615e861895bf 0x331629084731675)) (q (w 0x18c1128cfb02ad 0x34b65b28b0099f7 0xbec6c8c6671829 0x1f8c3ef8b651052) (w 0x132a3f1c5ef1aee 0x55a6bbc5af08d2 0x8e26d2c0630082 0xfcc5f0405580aa))) (q (q (w 0x37c1a383028473 0x45402f82c497c3 0x1ce437c86df0e7e 0x17e1d2839f052a) (w 0x64a63ec1d318f9 0xe92196c18d065a 0x15926e7c3430386 0x22ea6f0c48d0d82)) (w 0x9cc18148bb81fa 0x37c596427584ea 0x6f4c2eb037e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509329334361160360861263421866418182),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,12886237208),(13,7932757550916841644097),(18,7674638256168252850309),(19,761166618121920597),(21,77380661164101506740494489),(22,61662153550824910076723344),(23,6936718953624775065733),(30,97019507005258390101475335),(33,38085074315869460290248743),(36,6235476935654773530676),(39,1044962114592628775),(41,8191250689517230932103),(42,8560329690579020873879),(45,7305658333200229924999),(47,239478005787934450217542915456459301486157282133819396),(48,12101573076290661130247),(53,59489890207579535826670932935758250000),(69,279807698175894996663237214240),(72,8302016732800855900305),(81,8301967182757513920662),(82,4401753353801517744990785513848969),(97,10939588632),(98,1270064574820999191),(99,15827698258648691277843),(100,3456787025699210412184038061023333265229160470),(101,1491011),(110,1002816059063645395572853194758),(112,123158187909184),(133,5050916747929738106393452189261974),(142,6936816843473492692218193844944900),(143,277331515939669825596911108140),(160,118209782292615),(180,1121512867729973332),(189,104466222637203),(190,279807093712908628154984661040),(199,77379554463065167384281233),(202,1044962121572753543),(203,9445602264382564483229),(205,596757225156450586629024088233),(208,9445881507353825247377),(211,4685981958111746293808),(214,67405289149334536252956812),(237,34155954870293305093259286),(252,972895727549358228),(253,7969754636150751002757),(254,548888),(255,5192925804921273141655916256878768),(256,218259904036963),(258,1335409),(262,1315079681447600132),(263,1315106069726666756),(270,99517413433477),(271,574473093641755076055350427813),(275,32038674285319895036256262),(276,589386673847065438610858665177499052711982),(283,127005875159175),(284,1040455223477985487),(285,1022615853110482847218524635158),(286,1035927981531652230),(287,14093884496541143916583),(289,131951865233493),(290,215421214167891416914290016281),(291,9445602253386978402457),(292,9187518997881305768087),(302,1806001728584532012),(304,8302034751047588880529),(306,4685968447862754517079),(307,14429905062),(308,11437661439067005837365),(309,9187505485982911357012),(310,4685981958111746310204),(311,102266259734690),(314,1387137825576951828),(316,762659319474357768217977626628),(318,13134550210374361653293),(319,9187564016281567674422),(323,1121528813467656361),(325,85772108210200),(333,20937612818534210665086773302172762120),(334,1216014784571498502),(338,1153027620096835617),(339,841883854657747412419073966085),(341,999899734335553686),(342,9372026980913873797318),(343,67101360440841615252308116),(345,131957436235919),(360,8892267488468502978696),(365,8892199942172083364002),(371,633897844481704544924962390160),(372,11806425149670160539665),(386,31435871731111196889497625),(387,12138466567739165966416),(392,127558852722851),(393,1720444884026613847),(401,824253300950188182),(402,15348186522466875359319),(403,8376892688969767052951997208797193),(404,126035017979635242799349786),(405,2576128491667288936085707345477676),(406,58035080944075843199729804),(407,1013423726082072711),(408,140754602614879),(413,96725429056282854917668884),(420,262462633392378466706752110620),(422,80273342496881),(423,851279847053607069),(429,103915929854108),(439,139654687866980),(441,869299743725289634),(443,216060880781411),(444,71632692189851553320435720),(450,77378373691277921869865113),(451,99516339634323),(457,1153045212618424485),(459,13245334264205454123073),(475,80273342496835),(477,188022797295683),(478,8376949636931804880066890956980228),(480,125358554259588),(481,896305396087570564),(483,1153027618821652637),(488,13134550210374361849933),(489,139653010145365),(490,11953940565911115702276),(494,116561924366468),(495,1144046262788145326),(503,3800421137435417001991),(504,3837386685925652897799),(508,126458200178887),(509,1121523314164293758),(510,126457663250566),(512,6937425968303602832920809016836116),(513,4169256927621164466193),(520,3657466509564609364549745593785629328673931268),(521,1576329145255452749),(522,58337681342873122077122715),(524,15053020595190753755202),(526,923326993851793540),(528,15237433991081509568537),(529,932334193106534532),(531,38387564200832184520990773),(532,986377388634980484),(533,1022608598670229528097451335705),(534,32644834507279763107266628),(538,13429734148748914237484),(548,13577312604388730724423),(552,423386195876323335),(553,1860056472676393039),(555,1085495069048692902),(556,128452427041132916653998094),(558,1153045214162182304),(560,7637744768020833730696),(561,118761685901462),(572,1010265461698437987236542169120),(573,123314344747334449559617602),(576,5152328797761643523429053203087534),(581,2271892347914856037619194541916176),(603,2231322579063200234040884197777430),(609,140204444491959),(610,12752183449),(612,77380144830940265879830703),(614,127008492937351),(620,126457864577158),(637,77378373754328316653076637),(638,56830784629256405100430172050558476307),(640,1121527164670107745),(661,262472306053458114634320543810),(663,311992929939422362203222278210),(664,1013430327178879111),(675,1148536666665377990),(679,170982246285372),(686,26296424243129542303227924),(689,38387453493361538668937248),(694,1121514517668503687),(697,16108069005),(707,111225344855152483302383633),(709,126034501659974905014927413),(724,131407277514886),(725,126034501659974902866935813),(731,9408924972108949561510),(745,93700311349824331536810006),(749,1117016417277452433),(751,12101573075742046683204),(756,84122774044726),(757,15384967400829514850329),(760,31133049881308641494245398),(761,19647258394216945212882952),(765,13429734148748914294828),(770,131957302001868),(771,131957302001836),(772,180326886907974),(773,130307430383788),(777,279808000370424893023302664236),(780,14905446628856175190060),(783,7748786679091591283086777245089855),(784,812186592599971418776158175302),(785,311994441502579288907440308268),(787,1441187619047645232),(794,1080995317645164718),(795,122060287959175),(796,1144045712428351662),(798,9445818456959042035872),(807,1085495066498506915),(809,1261083213888143380),(810,1153058409308422313),(811,75264192587187691981635608),(812,26297272815874931079487513),(823,1927607717301207090),(830,115759333124481663594061846),(836,2576170584952838601561957374214188),(839,140204444623079),(840,1153058409375604951),(844,262466865185996300688509943812),(845,1153027620231053345),(849,465527215438950560121555613528082893783062),(852,77682892686552560770883719),(873,1540282755446136851),(874,8191210140627708854419),(875,1769950938648330244),(876,1787965337157812228),(877,16711483492),(878,126033542186047456325828627),(879,1823994134176776196),(880,1842008532686258180),(881,881516070650823149021578166292),(882,38387564223371075929227312),(883,2398355982999265525792),(884,116560447152182),(885,633900261816965557702240698453),(886,959370085461631123),(887,767592950577297070781524009010),(890,3481873),(891,1751958533056086060),(892,1769972931565568044),(893,8818557095910540173472),(894,3252501),(895,3350805),(896,19647332212727234408218646),(897,14647097636781151133702),(898,10293760624173689438274),(901,3449113),(903,3514649),(904,3547417),(905,3219739),(908,3350811),(911,3350817),(912,572019281996005463),(913,3219749),(914,3252517),(917,3252519),(919,3350823),(920,124826092160020613624643610),(921,14352044320389790793794),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(925,1842030525603495980),(928,2271773491464582780496249394085892),(930,15089941082393800966160),(932,115154169283443240294711316),(933,118761551200325),(936,9445818464106941358256),(937,16711483476),(939,487303126926414804873430394193598350737452),(942,3547447),(943,14942340130748496445506),(944,9445602257235134111805),(945,136353871487108),(947,38085074311363111413989420),(948,1040449722765156487),(954,3547457),(955,9445602261084432236694),(957,3252549),(961,864775251229179968),(962,3481929),(963,3514697),(965,1745064),(966,8301958157414907936913),(967,14610298737421724516418),(968,1837528577726857282),(969,1878068121400131634),(970,1945622115810689074),(971,3252585),(972,117110270566547),(974,1117009815845134485),(975,3449173),(977,15200626083974951534672),(979,3800484190580992409622),(981,3449175),(983,3514711),(985,262472305868963647901279993884),(990,3318111),(991,108203546837467972772839511),(992,15975452360722967076886),(996,279807698323500492044639010848),(997,3514721),(998,14942245541958624911366),(1000,1026900988382969956),(1001,954843394345042004),(1002,864771401797632064),(1003,1121476580557750369),(1005,3416421),(1006,3449189),(1007,3481957),(1009,4169428086949341995044),(1010,257522661737848336671119294472),(1012,1000352269977598010409483690016),(1013,3481959),(1014,48851238470740615188549726104797241349),(1017,1080944183911415920),(1020,2271899778577775274351287710793772),(1021,1117012568382750917),(1022,945889557857517472536567668761),(1023,963850593599782998),(1028,3481969),(1029,819735405523927094),(1032,1860053722890649650),(1033,1035908187637710950),(1034,684627416702812184),(1035,1008886589873487968),(1036,188022595969094),(1037,140202833739969),(1038,51177427936563469212387987540404125700),(1039,136354073264332),(1041,14056927951404959334448),(1042,1116971876787429401),(1047,108210962388052657274740804),(1048,1044962120432017577),(1056,7010586963373066010711),(1057,4685896380920317272089),(1061,3210116310531607797785),(1062,136899399024664),(1063,1657386792057839633),(1069,1022608598670481767612419940439),(1074,13208440776058035019846),(1075,881447463962972537283802472469),(1080,1035946675980648595),(1081,1035926876180766772),(1088,314473646385412919117069566022),(1092,9408924972660719100111),(1093,1148541614467752086),(1105,9445746381770938720418),(1109,9445602263832808669341),(1111,1121476580557750356),(1113,14021128834667986165805),(1115,4169419061608480645128),(1116,119998505593084561080893444),(1117,1013427027301343385),(1118,136349105725449),(1119,549710363957796167558135783569),(1120,1148554809278398621),(1122,986376289861664908),(1124,11363649242107861958661),(1126,9408924968812025217169),(1127,14295523380),(1128,1535760461839237140),(1130,15237433991081509568534),(1131,1121520017173307590),(1132,1144039658134085701),(1133,1540278906014343187),(1135,1540287703248216083),(1137,257522057164172478927826354196),(1138,7121294481852439077007),(1143,4381527881579921141901542073794577),(1150,38387564191824435174891568),(1157,824251101054427268),(1164,314470925933356867184740401177),(1169,62871706577752443885592712),(1170,116561924366471),(1177,26297272802364132197343252),(1182,126457663250575),(1189,1531279404348096532),(1194,19647258416744840498020384),(1196,77378373745326065200660625),(1198,12101573076292473487368),(1199,67102504206532578171371670),(1200,15384967400829514850324),(1202,14429904959),(1203,7969961801733610045576),(1204,983009018435182895615164211220),(1205,869296994543485073),(1206,14647012062339038109700),(1208,28317776302989068642130713966038496449290116964356),(1210,136349240836228),(1212,3023129),(1218,1153027619761291424),(1226,10330424396850718212115),(1233,169328750534692),(1239,14093884496543895789647),(1244,15385039467769401614361),(1249,1013428127954239645),(1251,13577312602189103489072),(1253,2150098843603384418180325745795078),(1257,1540287703718486098),(1258,12618036870511105556559),(1259,2892057),(1260,31435023095294520595759112),(1261,210015244501054),(1262,1540282755446382614),(1263,6383316631413488566420),(1264,1148524020670759074),(1265,1022576859608056048777141886980),(1266,279807698323500494243930701892),(1267,28412966809682178847457300),(1268,28412966809682178847457288),(1269,314470924531246688846741938196),(1270,11363577188362450542617),(1271,3383639),(1272,2810185),(1273,1481735960290443286),(1274,3383607),(1275,2547993),(1276,18740379584583234373206036),(1277,140204444410049),(1278,3416445),(1279,6247229765882061438279230744051718),(1280,1080990367291875392),(1281,131401304367238),(1282,10330568524683647590420),(1283,14093884496544566927422),(1284,26297162157915840696205332),(1285,3468379716618840866835),(1286,9408839379524223475862),(1287,232759023736076107084845989908),(1288,1396149973036736534),(1289,140202229817497),(1290,3383679),(1291,3137917),(1292,136901277941812),(1293,14228455521),(1294,3121521),(1295,11363464594523139842073),(1296,11363568183911840456729),(1297,1391626030229389320),(1298,106115691282594),(1299,972883632652992648),(1300,13208364209916567396422),(1301,1544781406935744532),(1302,136350247157824),(1303,3121473),(1304,14020912666833674739757),(1305,633900261816965557705730359441),(1306,1724931989905735712),(1307,837764099563708551),(1308,3121461),(1309,1855536379099480096),(1310,29319919473864323226796049),(1311,7969682573058013659200),(1312,140754602934465),(1313,140754602877121),(1314,1121523315171057833),(1315,314463067251302467504370524185),(1316,140200014823574),(1317,17114259606),(1318,3416405),(1319,136355549839465),(1320,2629941),(1321,210015244632158),(1322,25692699239112873404039188),(1323,136904298913942),(1324,115465033918161135642271766),(1325,12282150975),(1326,210015244632126),(1327,14093884496543291547703),(1328,1720444882952658999),(1329,1148550411634614494),(1330,3137857),(1331,15089936610131060293671),(1332,4685981958111746293798),(1333,77380144799395826363547808),(1334,869296994543542434),(1335,12654934852911161876487),(1336,140754602959031),(1337,11363577185613537116185),(1338,14130714927699797540944),(1339,3023207),(1340,1116976830227316788),(1341,140202632265839),(1342,13171484234767120597040),(1343,262470492037476332793191841836),(1344,117107787350148),(1345,1148550409084076185),(1346,1013428673683030152),(1347,9150670551779823460556),(1348,9150648037628500541540),(1349,1148541612990840974),(1350,59848580340445931772117127),(1351,1540298698364862486),(1352,1144046262788087982),(1353,3416373),(1354,18135842874288826065534996),(1355,2793781),(1356,9372026980913873535142),(1357,2924885),(1358,126037158072189611890327607),(1359,86321730322579),(1360,15089828501747556081668),(1361,18135842811238431282331656),(1362,139654687866964),(1363,118208037290131),(1364,3514709),(1365,1391659019605147668),(1366,12953510038),(1367,7822144650911939199040),(1368,136354877808745),(1369,7896030706402270937174),(1370,68010047053911997807755400),(1371,3383655),(1372,2941285),(1373,118209647976595),(1374,9408924968811622957209),(1375,38387564232378275049488432),(1376,9445818439365110866080),(1377,38386973832963681350492182),(1378,1116998822943662096),(1379,8301850071023783952520),(1380,10939973686),(1381,8264843959344669401113),(1382,208914457518133),(1383,1860016886029533206),(1384,196271013724220),(1385,1445688469291941908),(1386,15348200035464847687728),(1387,3121463),(1388,118779396986059571631013892),(1389,262470492037476332793393225774),(1390,16711483489),(1391,2398355981899552555040),(1392,69823731201487537983512728),(1393,9482747966750613733440),(1394,38385793119740276106379296),(1395,136903559659604),(1396,136901278048308),(1397,7969714102104837128325),(1398,869298644079460514),(1399,1153058409375604889),(1400,2271904730338006202848682145497134),(1401,3137879),(1402,1153061707238965410),(1403,3449161),(1404,31435650401713008331194376),(1405,3137847),(1406,38387896201690914952200230),(1407,1396163717401862163),(1408,1387141674270367780),(1409,11990861078954968186946),(1410,13134635782615975370788),(1411,574474000446768720772995268740),(1412,140200551743650),(1413,15237582629113283747895),(1414,11806488200064608370720),(1415,1396149973036736550),(1416,116558433886232),(1417,62870636653085369849487502),(1418,2810167),(1419,11437553318590417379366),(1420,26297272838395678129823769),(1421,8892344059559316570269),(1422,1026926273861558336),(1423,1396220891536728102),(1424,117661570228358),(1425,8302007728900203405472),(1426,67102135271651103980306574),(1427,972878135564640392),(1428,1540282755446382662),(1429,1711434936193818669),(1430,19647332235247982129446932),(1431,77380144857964065150599372),(1432,14228357217),(1433,19647258394216945212899348),(1434,9445854489604888641688),(1435,4501491978483175751712),(1436,4501491978482571673632),(1437,29319919505397767626555414),(1438,28412966863738020437475350),(1439,28412966809694825110355993),(1440,31435023104301719850500104),(1441,1711434936193916973),(1442,2150158270771006118239079124811820),(1443,72845455256526777146785932),(1444,1153027619291414685),(1445,8377088302537625830236600247443526),(1446,127006345191593),(1447,810733700538114069),(1448,12987016787982039588881),(1449,136901278072884),(1450,1153027620231151773),(1451,77380144857964065150337196),(1452,100616857993369),(1453,1026919676791791668),(1454,7748194942241286616875219410231340),(1455,1026920776303419446),(1456,106113677393944),(1457,846779545021554828),(1458,3547445),(1459,1000352270494138392211066626080),(1460,99135754446456283438718999),(1461,12101573076292473503812),(1462,114861087431616193937047612),(1463,1720444884228038750),(1464,140203706269883),(1465,12101573074642400837702),(1466,1441187618107924505),(1467,14899962013),(1468,17114554525),(1469,2531609),(1470,1441214007528112173),(1471,1612349146651205719),(1472,2695449),(1473,67404108418090684514402440),(1474,104466222637213),(1475,92368640614409),(1476,1531332180906229780),(1477,864776896871931929),(1478,9445818456959041667217),(1479,9371959419221404950654),(1480,262470492037431292398066303005),(1481,26297272838392927807021076),(1482,26297162157928486757777430),(1483,123155772080213),(1484,77077876473537962840424601),(1485,32040297616812779986280454),(1486,136903559774294),(1487,869299194304995473),(1488,38385793119740276307787796),(1489,707149264137011284),(1490,1148531716178313370),(1491,13208364209916567248966),(1492,124825649627337670324174870),(1493,12282282007),(1494,25388475337674377253666820),(1495,12101573076290661130248),(1496,1540278906014556182),(1497,19647258394216945212899336),(1498,136903425556564),(1499,140203706269879),(1500,10330415389651463372805),(1501,77379554359468629844836509),(1502,12752183431),(1503,96718234826099057001496593),(1504,963854442091814998),(1505,136902083248192),(1506,113260906021007),(1507,136905304703076),(1508,864776894657568821),(1509,1400667318371532822),(1510,1603343596529541197),(1511,17114603713),(1512,140203907621009),(1513,38387564232378274579873840),(1514,38387564205356125449076774),(1515,1121523316177813670),(1516,6936754982421794029713),(1517,9408654724793481052317),(1518,1873554624960036872),(1519,4501514516274065408036),(1520,1387137824704405529),(1521,13577312605488242360365),(1522,1013430327178879174),(1523,869298643609600157),(1524,140754602959038),(1525,102767107247278954608328724),(1526,9408915964910768808070),(1527,77379554359460933263442077),(1528,102767107193236858792738836),(1529,8892375605649710964902),(1530,103366240018453),(1531,1612345298226176038),(1532,32644834507279762436161544),(1533,32039855025580842439712786),(1534,3568273057008844520987282489614878585668354080),(1535,1121528813467279513),(1536,1153027620096721041),(1537,11806353092076257058841),(1538,972869339471618183),(1539,34156176199688194714189870),(1540,77378373722804218773110941),(1541,11438305440071300866067),(1542,9445818439364976591008),(1543,33615797797734080989287648863071428972138501357612),(1544,77380144799408473029337248),(1545,9445746396066469306528),(1546,1711434936194211900),(1547,107598382910851809831845897),(1548,210022761750655),(1549,972865490711134341),(1550,1153058409979633880),(1551,1121528813870391512),(1552,12281438231),(1553,51177428023221085793878941840464576518),(1554,127558851551271),(1555,1396149973036507155),(1556,140200686051494),(1557,1148554809278398679),(1558,103366240837765),(1559,8855473099851636269140),(1560,1080981565830127687),(1561,12101573076290526912520),(1562,1324087980348203017),(1563,1153027618216861757),(1564,549700692145365843807141281937),(1565,4685981958660562739208),(1566,12282355862),(1567,1661885442473639944),(1568,38387564200834382403084296),(1569,13208364209916567396390),(1570,11363577191111229612057),(1571,100616455241791),(1572,17046683732),(1573,14429986999),(1574,1148518521837469846),(1575,72846082459336082153635976),(1576,4685981957011160924196),(1577,38387564200843730533793814),(1578,6494006103054195196039),(1579,9445746381770133438626),(1580,4685968444562810036279),(1581,5172611206156221633643797888123037),(1582,136353871831094),(1583,819740898450972726),(1584,1035913683047817277),(1585,140754602934335),(1586,17114259609),(1587,15827698275141298602004),(1588,9445881505701738938530),(1589,215419702752330945951726510088),(1590,1540282755445891091),(1591,136354408882380),(1592,779215654804922503),(1593,311992929976338370547801489474),(1594,14094708658021262041135),(1595,7121294490099111927953),(1596,9408924951217557602461),(1597,53199119357155448965939336),(1598,122056328028307),(1599,1540287703248683030),(1600,1540282755446333462),(1601,13134590744420477059140),(1602,71335183677954199131553924),(1603,25502244924),(1604,1711437684973281340),(1605,114856365533520330727522364),(1606,1720444884831576111),(1607,9445881489759759892637),(1608,8486502191785355886726),(1609,136349710737540),(1610,1396146124343336982),(1611,13208337187768912715823),(1612,13208337187768711766095),(1613,136354543165644),(1614,77380661380308928101482672),(1615,13134568226422474448964),(1616,6235508461952616292437),(1617,14094852773211485651023),(1618,1396163716931960851),(1619,1441221704109482016),(1620,12101532540046328512520),(1621,1261043631469527057),(1622,77078171625947843949756606),(1623,118210252169382),(1624,1603340298196131925),(1625,1720444884026376251),(1626,140203907596481),(1627,277332120402588641210264829996),(1628,122105418783589787157012497),(1629,19647332235236435579551764),(1630,9445881516150925041883),(1631,9408924972108614082722),(1632,32038895664264827462058000),(1633,1445725307562344510),(1634,3579060206902641426454),(1635,1148554810352263390),(1636,702640713217089569),(1637,10330469431197724491796),(1638,122408425186410819356295234),(1639,119688342092277903713206338),(1640,1004420928631717972),(1641,9187523510829600923783),(1642,17114521783),(1643,13577312602189506150448),(1644,122060220317767),(1645,272378244514514778272236494870),(1646,72845455265533976401526924),(1647,38385793119740276307787798),(1648,1860056473280561214),(1649,9445881515601102094542),(1650,633902378027517761154865971345),(1651,7969808679346279424133),(1652,7564011834922329342097),(1653,8892267488468502978700),(1654,140754603090095),(1655,6493974569610130817159),(1656,122105677222655503525879852),(1657,1144046262788169902),(1658,106397573658627413702639648),(1659,1261025489527685127),(1660,1603338648727339085),(1661,31131869222122384531832839),(1662,11437445232199360462895),(1663,3456759802610970293228846808983953707041439748),(1664,1720444884026351671),(1665,32039670517597262464794668),(1666,11806208974138261053457),(1667,8191340761509778399382),(1668,1148554810150944999),(1669,1711434935858372661),(1670,131407076188294),(1671,1585320401456799761),(1672,140202162569366),(1673,67102983767830900373586054),(1674,68010157747887788702957702),(1675,572015982051573810),(1676,2398355982999265476630),(1677,36266966164659857396906763469619957039424327589892),(1678,1116971878934913049),(1679,702645111263600673),(1680,1544804499364626494),(1681,9445746397715132317841),(1682,569517707998561897618575900820),(1683,15101255833),(1684,77077876473537963310186646),(1685,1860038328989663254),(1686,1950091627691679780),(1687,1540298698834763798),(1688,7969961813278951940243),(1689,7010550965915685666961),(1690,8301994206003068993669),(1691,7969961814377993674887),(1692,1148554810352271576),(1693,9445849982155896750237),(1694,140204377366732),(1695,1261021641035644935),(1696,118757524643975),(1697,1612350795918622799),(1698,972865490711117959),(1699,140203236507823),(1700,140754602672223),(1701,1026919678134247476),(1702,756691059329900678),(1703,5903665252851260727429),(1704,100616589467780),(1705,51081027052388001851809844),(1706,1540287703718486038),(1707,1153027618351849617),(1708,1261055726097432583),(1709,56826646987983072070380302455355416580),(1710,272378244514564324466885181462),(1711,9445881507352281366685),(1712,314473646385435442613838397520),(1713,9445881505703013925021),(1714,9445881505702342918306),(1715,3800484189481279455252),(1716,1148554809076883646),(1717,12101573076290526978065),(1718,51081285320315832667643956),(1719,107598382910851810973065287),(1720,1724935837256810504),(1721,314473646274736963223181254703),(1722,1035927981732978822),(1723,8560329700476840435910),(1724,12617964804669589348377),(1725,1013428675696337044),(1726,1387141674270367764),(1727,72845344589573134576918664),(1728,1261043631469543441),(1729,15089945617330784911409),(1730,1000352270494106844473351045152),(1731,7969754636151019479173),(1732,1008890439305035872),(1733,140204444467393),(1734,84628017354219986402648089),(1735,10330613566177009647636),(1736,1711429987586244659),(1737,465562772287815522189106880030079000698933),(1738,1153061708313141463),(1739,1261025489527685137),(1740,4685981938318121033781),(1741,120411020517526),(1742,136904230862944),(1743,14093884482798926438455),(1744,1013428677307007121),(1745,1153061708514443439),(1746,1261029338288168967),(1747,1153058409979510953),(1748,1153045214161772639),(1749,4685909879623900373030),(1750,1914087020935282696),(1751,140202162692249),(1752,1121523865665151129),(1753,9445881514501254799550),(1754,9445881516150522241214),(1755,2695489),(1756,1441187619047645216),(1757,111527465611576749402406934),(1758,12282331286),(1759,972883632652992660),(1760,1153061708313141438),(1761,1153061708514320574),(1762,1950091627557437460),(1763,3579060193707361017881),(1764,2924853),(1765,7859159740101682143365),(1766,68007870329103000978653317),(1767,1441187618107924497),(1768,36875853429412795251048468),(1769,8191286718314249896081),(1770,761192459732680849),(1771,59157582676319694354885823030234365956),(1772,7121289985950399873177),(1773,8302007697010741919892),(1774,15385134050509878386741),(1775,19647332235249081641074710),(1776,9187564039927511056591),(1777,16710926403),(1778,13208945174268498165830),(1779,140204444491929),(1780,19647332235249081842376729),(1781,11437553318590417354774),(1782,761196308224704647),(1783,8892344075503913148573),(1784,11437553318590417379350),(1785,1153061707440586912),(1786,1148541614467629206),(1787,71939646596769812619509894),(1788,1153061706366836926),(1789,93696436884977388666396697),(1790,1153045210403168337),(1791,13577312605488242237457),(1792,127005875314838),(1793,126035018141776923609833493),(1794,1000352270494138392211066683424),(1795,9445818456959444689056),(1796,1387141674538803220),(1797,140754602959041),(1798,124830114018639879542071318),(1799,314473646385412920766806753312),(1800,1950094376940568624),(1801,1144046262788145329),(1802,1477237858758156356),(1804,2576128490155799620174094440783916),(1806,63477573957288180182837350397078986774),(1807,2150175605558518084890695901233196),(1809,9445881514498435940514),(1810,15237433991081979469849),(1811,614085967227608350223638904980),(1812,8560068465856640852101),(1813,1400689311288639550),(1814,1585320401457225760),(1815,140202632208495),(1816,1720444884026662999),(1817,13134550210374361849892),(1818,119311306506264),(1819,18135916674775919785852948),(1820,72846082459332233862955144),(1821,1148550411634352311),(1822,4686022490505305563183),(1823,11474446838077608960055),(1824,1148545463832207567),(1825,14094316844858177626215),(1826,1148554810351706214),(1827,10330307299411780313096),(1829,1153061708514320577),(1830,3969679664935341329451999059053977205614166060),(1831,1121515609998917656),(1832,1153058409375604949),(1833,1116979029519540358),(1834,30830043577577798159613956),(1836,1747451633954234372),(1837,210469454010749894714980565017),(1838,26296350433634148407255060),(1839,140754602958911),(1842,1724914395572043808),(1843,7969754636150751019153),(1844,13577312605488242499632),(1846,421971238626555051005072979392653101989910),(1847,1540287703248429078),(1848,1044931881915957381),(1849,7822122094977765023765),(1850,954848886466486293),(1851,1067448230181314708),(1852,119687567288493311217205314),(1853,13503521126143398363185),(1854,9408911456361258516642),(1855,8892375571561427640456),(1856,1013431976379195575),(1857,11437373172956055117849),(1858,14905541226988472623148),(1860,15385134050510213890067),(1861,1035949974583173326),(1862,67103352950414751847989380),(1863,13208364209916567281715),(1865,1040449723704877209),(1866,108203030288100962368938063),(1867,17614096554156082120668585983660638252),(1868,1148550411634647175),(1869,124826276857169123924959294),(1870,972865490711109768),(1871,1720444884228038718),(1872,4685981958111746310192),(1873,111225344837124888371527727),(1874,7969952794534355206277),(1875,7969961801733610045587),(1876,14647106643980540108804),(1877,25388807397082652290990086),(1878,13208337187768711503919),(1879,8296352310013454361379438493581316),(1880,51082871952001190483689488),(1881,1531279404482338836),(1882,15237582618667923464254),(1883,9187491977934352736390),(1884,846764701413228677),(1885,314467902954585432369475788848),(1886,15089733919008555704326),(1888,100066027806774),(1889,1148550411634614455),(1890,122060220711095),(1891,1860043276791988246),(1892,1657456611449176161),(1893,1153045214564843665),(1894,126457663250599),(1895,1711434935388610605),(1896,12618036868861837647879),(1897,1022571721747150195295640870967),(1899,730469250420861735095045865478),(1900,14093884496544365289527),(1901,7010605009111415439502),(1902,1148554807130701919),(1903,111225344855152482161532945),(1904,141574580437472461531079393264546506604569),(1905,4169419070954329546769),(1906,1720444882952609847),(1907,9445746397715199402129),(1908,208914457567291),(1909,227056332455986),(1910,123315119627687931564097602),(1912,1148550411634647238),(1913,1783483732259881026),(1914,1013431976379195590),(1916,14020390286111949029483),(1917,1153061707239137463),(1918,869283249036984348),(1919,981897982156111924),(1920,12953510041),(1921,104465886920839),(1922,7181353014),(1923,17614218290707897049534109230584750124),(1924,122060287959223),(1925,9445818460806795624559),(1926,7121298999746992775313),(1928,1013428674756812935),(1929,106113677393948),(1930,77380661164111952570761376),(1931,8486502191234995634310),(1932,487305286921910432753254946152024539496514),(1933,30830043577577798495256580),(1934,119860593524904),(1935,9408852893622244491421),(1936,123159530668116),(1940,6715425574331791884309),(1941,886453928013460644046087569431),(1943,435612606965043340591911241923478046261254),(1945,8264952076524132671509),(1946,1540278906819895303),(1947,13134550211474074664996),(1948,11843318662559812943920),(1949,5050894465311373113922152805220505),(1950,810733705034899477),(1951,10330320810210863775751),(1952,77380661294707545201705110),(1953,88520954478620),(1954,88520953921552),(1955,7969754636150751002769),(1956,1391667815899611156),(1957,13134590744420476813348),(1958,17114259479),(1959,7221379687042121761858491324465172),(1960,8301845569623112196117),(1961,6494042131851214160008),(1962,954842291477094409),(1963,8264848494286016135264),(1964,15385071003415039746116),(1965,783720904035377307),(1966,1013398437112578076),(1967,1148541614937350327),(1968,105015642783906),(1969,13134568226422474448981),(1970,6247261965319256811479373325680646),(1971,11363649248705133297709),(1972,2576128491667288936085707815362606),(1973,32644834516288612569112661),(1974,1324114369768120326),(1976,12101532533448654258181),(1979,1148554809680715945),(1981,77379554359466430687420578),(1982,1008906931979452512),(1983,15089819494548301324294),(1984,32039855016569794759639046),(1986,14093884496544566591535),(1987,4685981958111746515009),(1988,13208440776058035019863),(1989,572019281996030039),(1990,46246947236024010383204373),(1991,11363685274753373192237),(1992,8195039380925048233420940357673013),(1993,9445818456959444705440),(1994,549700692219197857197966205078),(1996,115464222261428487545389103),(1997,8892344059558377046173),(1999,1013415480079679516),(2000,32039670517597262129045510),(2001,64080189734063796103315484),(2002,1121528813870391449),(2003,31435650401707508222795784),(2004,70126110063690805182537894),(2008,16644276309),(2009,72544367756494956485935258),(2010,9408960972862650105908),(2011,1335348),(2012,15033172020),(2013,136351724003460),(2014,100616857993366),(2015,98966516178996),(2017,8412404431376664789092),(2018,1715941284600668222),(2019,9187518997880366219398),(2021,1873554624288948232),(2023,9187491944945446731924),(2024,594281345004011761899538546821),(2025,6678505071188846551193),(2027,3023169),(2028,15200626083974682779665),(2029,4685864854624353656887),(2030,93701196901641104059154454),(2031,945897415875457571913424764975),(2035,7047503000858461921428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6453084550d39 0x8406c8041142a 0x2cb46ef85170ed6 0xbac572839f15be) (w 0xd0c1b28de90d06 0x37a635d8c9c81b3 0x27bc2108c250981 0x30dc7504c25822e)) (q (w 0x3f1434a4e17834e 0xed41d9833306ba 0x1a0c2f78e17056e 0x386e5ff88e69c2f) (w 0x3bfa710c04911cd 0x3702724c495091e 0x245c6b64e578c1a 0x35b4693890e9adb))) (q (q (w 0x2434338891311ce 0x386c48d4d6d8ce6 0xb9c3564d6d9ada 0x386e30a8d0285cf) (w 0x3f3a730c39710c9 0x4fc7004e6381de 0x4f409b8e8c9cd7 0x1b146ca4e87899e)) (q (w 0x3a3632a88e69b2b 0x18dc6864e918d6e 0x365429c8e910996 0xa1c4734d0d89b6) (w 0x385c0f88fbe9b2b 0x1b1448a8d951236 0x19cc48686711226 0x243448b8d529d23)))) (q (q (q (w 0x239c33889130ce6 0x354e748890f122a 0x2d2a748c1e51c2d 0x28a25a5c5a50442) (w 0x209c55b87dd1ade 0x2d4a6b7c5711042 0x33843cd4b538b86 0x17bc2de8c9e99c3)) (q (w 0x1ae41c18b54993f 0xb1c4734b55923a 0x22c45aa8be71692 0x32d25aac91d0d72) (w 0x14444884ebf8a96 0x24745aa888f1a1a 0x2d4c2df8fb496ab 0x245c33880491226))) (q (q (w 0x243c486891d11ce 0x2d4e48e867316aa 0x30725aac4830c85 0x97c7d44c1d8d86) (w 0x2ba6574891c9a1b 0x24726d3c6c31b4d 0x352c48a4ed58ce6 0x2d5a6a5ca450ce2)) (q (w 0x3bbe5f383550c52 0x6d233ec67d13b5 0xb3c5f34ef782f2 0x2d240eb8eff981a) (w 0x148c08b867c9e1f 0x3c963068a529e47 0x31de6048c7712b1 0x354c36284db1d19))))) (q (q (q (q (w 0x2d4c48f8ae91222 0x170c7104b53923a 0x19cc338890d1226 0x243c48e8d53922e) (w 0x3efa5a9c91b16a6 0x243445888e71f36 0x244448e8b530ce6 0x18c36c4b5395d2)) (q (w 0x75c0d94e2180ce 0x23940da4e8d827e 0x3a645904f278756 0x3ecc3594e999de2) (w 0x151e22d85469e5b 0x6d25f9c23117e5 0x275453f4f3183aa 0x399e0f98e6693ab))) (q (q (w 0x19a426583e10b3d 0x89e02282269edf 0x1a7a7b9c08d0889 0x75445f461f8c3e) (w 0x22fe1fb84d08d3f 0x20127bac1390641 0x213c2f78f599eb2 0x29dc3214f798b7e)) (q (w 0x2ad607e8ab49f07 0xc8a7cbc96d0f1d 0x38a611885cf1c52 0x2f26cbc1c91b2d) (w 0x2f9c5b14f9d812a 0x303a166c2cd12d6 0x7bc2b34b638576 0x3ea6710878e981f)))) (q (q (q (w 0x2db27d5c43d0acd 0x20147d6c7db13fa 0x3ebe2f785c30c86 0x1912158c2b107bd) (w 0xf7e30785bd1eb2 0xf727acc1dd1c4d 0x3d3a1eec0310882 0x1f6c52689130bde)) (q (w 0xf2c2f786e28883 0x1d7a371c7db149a 0x1a542948e85086e 0x20b41898a530d3a) (w 0x1a0c3a38b65142a 0x2b660718ad88627 0x3b6a7a7c12d144d 0x3b6e0ea896b06ea))) (q (q (w 0x39fa7d9cb8702a9 0x19d479d4e7f80f2 0x3caa79dc5d109be 0x27bc26084bb0cd2) (w 0x20c2224fb5956e 0x19a4471408387b2 0x1fce1a687f291c7 0x2402102c20511b9)) (q (w 0x1d9a2e4c5cb0b92 0x22322e5c2bb057e 0x3efe47888dd8a2a 0x26227e0c243130d) (w 0x2bcc52f4fc59f62 0x37c7234af39652 0x3b9e24c8ee69c8f 0x387a466c1ef1199)))))) (q (q (q (q (q (w 0x387e71685570a0a 0x38b618a8f6d062d 0x1a526f2cde50d65 0x3db61a0839d04ee) (w 0x3f264ed829f14a5 0x2c9e0ef84e7164d 0xc62468c8d10959 0x2f2e24f81171796)) (q (w 0x8127e6c1770369 0x1af47254e459c8a 0x193e32782049c97 0x3a02559c1331565) (w 0x7746f64e818a76 0x3f5635c8efa9bdb 0x39fa55ac4e31569 0x36642134e7f8bb2))) (q (q (w 0x35de1f98d76884f 0x3a323dfc5c10f7d 0x178c65b4d9986f6 0x3a361028f40996f) (w 0x3a6a61cc1d51871 0x1b1c5354e9b8b82 0x10fe21f848094d7 0x38a2240c3e31989)) (q (w 0x7b41664cc58012 0x22e61dd88b8859b 0x35ba0cdc25f0335 0x118c6924d6f8b7e) (w 0x33ee0898cfa9a4b 0xa1ddc3bb1bad 0x2a74498400383fa 0xcb254ec5e70bca)))) (q (q (q (w 0x3be22b9c5731cee 0x1aec65e4dd78bc2 0x34161a08d04997b 0x1fca714c54114c5) (w 0x5e40ba8e778016 0x1064293861e9df3 0x2e32776ceed1002 0x44c7bf4b8d8d82)) (q (w 0x26527a0c15902ae 0x19c03186e11efe 0x180422249959e82 0xa1401a4f41811e) (w 0xa1621c832d0326 0x3600681391e2d 0x287a7f0c14516c1 0x4c440b4a1f868e))) (q (q (w 0x13844604fe3824e 0x3fa604281909fcb 0x3fae1bf8a2517ce 0x18da085cfa50215) (w 0x399476c46378a72 0x3c1a732c1bf06ca 0x35e474184bd089e 0x3c1e08b89f513de)) (q (w 0x16642cb8d211af1 0x348629d85688b33 0x169266ec49919b9 0x341a2d2c299053e) (w 0xbf2683c54503a6 0x30de1758315186e 0x5527f6c5350ad1 0x2e060348d6b1702))))) (q (q (q (q (w 0x28ae24f8a2b18fd 0x336a52bc10d14ad 0x3d1a25bc365096e 0x4b40b54cdb83e6) (w 0x71c1608b0c9e8f 0x3fc60868aac9fdf 0x3cb2606c6c31819 0xdf41734f2d82f2)) (q (w 0x3fce312850085cf 0x32727fac5450d5d 0x1e046194c9d8d7a 0x141c289848a9fef) (w 0x3fee28784189ff3 0x11e623c85210a3a 0xa3e14784430c15 0x373a221c5231f91))) (q (q (w 0xcac529460b8582 0x11f453e8cf89b9f 0xf8c6544a7d8bde 0x18343418ed89953) (w 0x16dc2d98cf9923e 0x1ea441984bf07c2 0x38427e4cb53120e 0x12fc2c487b10d26)) (q (w 0x38b41f1820d0cd6 0x106412b8363192a 0x144c72a87270e5a 0x35c07287cd1efe) (w 0x245c5ad8bf10a0e 0x45c5a989071212 0x2414106ca191226 0x95e3d8875d0b1e)))) (q (q (q (w 0x1b0432f8de919f1 0x211c488849905c6 0x95c6d281c70396 0x1ec43d787111072) (w 0x1f6c5268b53120e 0x241408b82211f92 0x20ec3ae820c84af 0x247c30686831db2)) (q (w 0x3cd41f085b70b66 0x2d4c4838257097e 0x3f243ed8a4d0b1e 0x83648281170442) (w 0x377a12bc5231085 0xf22c4c33705e2 0x163c439403d822e 0x27bc5d883148b67))) (q (q (w 0xf6425945b793ea 0x165441d8ed88e4f 0x166418c8bcb0eba 0x16661b28117093e) (w 0x3bb41f48f7f18cd 0x1d6c3ae85131076 0x8845eb820c90e7 0x24241f088730632)) (q (w 0x45c24f891b0bb2 0x2454421852906ca 0x12448286830b32 0x8365a98907122e) (w 0x3bb476c82f114cd 0x144c41c8f6d062a 0x1ebc3b588210eba 0x12fc2db8bcb0f62))))))) (q (q (q (q (q (q (w 0xd942948599041a 0x354c48486831086 0x19cc4868049093e 0x45c5a98907122e) (w 0x8364828d6d10d6 0x247c6a98e291235 0x1f341534599841a 0x3db439a87390db2)) (q (w 0x1e4c17982f1061a 0x293411282230b26 0x395c2d342a793fa 0xc6418b835d0cd6) (w 0xa9c3338fdc85e7 0x1fac2cc891505e6 0x1eb43ba875d0e22 0x24246bc87b10f52))) (q (q (w 0x127c6a9891b0d82 0x245c339890d0092 0x21ac08b8b53120e 0x83448f89051ada) (w 0x16cc3478914854f 0x247c1538d531236 0x24340248d4b041a 0x83625a89170ce6)) (q (w 0x239a153c1d90add 0x3654487420d841a 0x14ec2b242f3841a 0x164e3e68738861b) (w 0x6343c080d10881 0x3a1c1f0807f16e6 0x11c47248be502f2 0x22c429d81e30ace)))) (q (q (q (w 0x145444789130b86 0x19c44898ee3108e 0x35b44358b53120e 0x2434179891b09b6) (w 0x836106890f1daa 0x2442179c43b0b19 0x1d7a106c20d15d2 0x2145a3443b8a1e)) (q (w 0x166623a8c728883 0xb9a2d3c6310569 0xb9e35f8f1f18ee 0x8f22d9c3630ded) (w 0x44c69f47cd8096 0x21ae2128ce2908f 0x190c32482771981 0x836106891c90e7))) (q (q (w 0xeca233c4671279 0xb6e36183af05b6 0x83229ec53d1f25 0x19e4106488f95da) (w 0xbc41b483288cf3 0x27bc1dd468b8d16 0x7341cf48b18fb6 0x241628a897e91cf)) (q (w 0x241e5f382cd1ea5 0x7540c48d3317cd 0x115431f87f89213 0x276c34e839d1a16) (w 0x2d9450a876d105a 0x2f9a486c7471526 0x28947e6437f86fe 0x22fa487c96b05b2))))) (q (q (q (q (w 0x3bfc5a448bf8262 0x244e09187f29223 0x1fca48ac117186d 0x333a48bc10701ee) (w 0xaa411e491b92da 0x247629a8b768553 0x244a48fc1f10ad1 0xc2410b8f591bda)) (q (w 0x6cc23581ae9227 0x11ae1778e88835f 0x24f61068b4f1ce5 0x8324b5cacd14fd) (w 0x25c15a467b8cf6 0x39c4c04097846a 0x189c5178d0a846b 0x28be79c83a49433))) (q (q (w 0x27fa533c16910e9 0x261a574c2fd01aa 0x117c24d4aed8a16 0x2d1e1ed800a88bf) (w 0x3ada5a7c6671a15 0x14cc3574b5388ca 0x2dce51c8d0a96b7 0x1a025d8c1d90659)) (q (w 0x92415884c70d4e 0x20c42d88e0108ca 0x1a9e11885d1063a 0x25344a08ca11289) (w 0x1bb41a648319292 0x19cc4934bd79b96 0x24ac67cc50b17e3 0x257269fc6a71a67)))) (q (q (q (w 0xf3c07185ab0f02 0x22422d5c5c300ce 0x24a24aec51517de 0x138426d89271942) (w 0x19c449689311a7e 0x34ca6a5c6a7126a 0x352c35386550d8a 0x3ca45af84ac9a67)) (q (w 0x35666ac8c229aa7 0xd3428a8d871121 0x7cc1288e9d0466 0x19a44248d5300f2) (w 0x1f744048583109e 0x81c41388290f3e 0xcfc6288b5f1912 0x83449385ef1272))) (q (q (w 0x1a0433a86730d6e 0x19c449685c30ba2 0x352c69989211a7e 0x15ba2c1c6a7126a) (w 0x29d47184669892a 0x1f762c188e88d4f 0x2aa43ef882b16d9 0x1e7c7594b6d8f42)) (q (w 0x3aca628cc89104e 0x16ec699c3cb16da 0x314448186b70d02 0x17bc2c18d2711e6) (w 0xf2c45b4d3f867e 0x242c02e8073108a 0x22340f58fcf02da 0x21a469f80d101d2)))))) (q (q (q (q (q (w 0x1f743398a670b06 0x242e33a820c916f 0x3c0447548b7916e 0x21a43ee88b70b06) (w 0x160c33888f70b06 0x34fe2738868916f 0x34ca45bc583116e 0x17bc26d88f30b86)) (q (w 0x19945b982fc9a67 0x252a6a5c33f0cda 0x17bc2e183cb16da 0x2d3e5a782fc96db) (w 0x1e945548b651056 0x352c5b64d6d867e 0x2db62f7833f01ce 0x2b526cac8f70ea6))) (q (q (w 0x21142e184870dc6 0x7c46048959056e 0x81419988eb0d8a 0x1f7447b85ef1b2a) (w 0x22dc07386710b06 0xf2c5c38ff695ab 0x31dc2dd88451372 0x34cc36281f10d02)) (q (w 0x36541028ad511d6 0x19c42c187dd11ee 0xb9a3eec8b701ce 0x1f743a942e783e2) (w 0x3efa3eec90b0b06 0x160c3ee88b78ce6 0x1e3a3eec58311fe 0x3540a48e210902)))) (q (q (q (w 0x34ce370847895ab 0xd326cac58315b9 0x5b46a2812500e6 0xdec781434d82ce) (w 0x1f746ca88f49c23 0x331458345838b06 0x32ac42a8769027e 0x21e479989b90e12)) (q (w 0x25f474982f51196 0x8c42e686731eea 0x19c44ce8a45067e 0x1da62c1892b11ea) (w 0x1da44a18bf31839 0x24ac2c185cd11ea 0x123459747699216 0x16bc3eeceb70836))) (q (q (w 0x307c36085cd0ce2 0x9ac4bd45af8b06 0x1b045a987dc84d7 0x126428d856a8fbb) (w 0x54c7d989dd0376 0x1e943cd871113de 0x21a447980e71d66 0x136c522826b11ee)) (q (w 0x19d41068fa5183e 0x43436086730ce2 0xa1c0a14a458b06 0x160c52288e917fe) (w 0x1f72003c005000e 0x15fc46847dd80ae 0x3ca419f8d6d004e 0x2d7c6a98055041a))))) (q (q (q (q (w 0x248460f87dd0cea 0x127c338892d1262 0x160c2e68673124e 0x7944888ec080ab) (w 0x249c45a892900aa 0x1da42c186c10ce6 0x334c09b880a80ab 0x160c2e6800700aa)) (q (w 0x1da42c18fa50ed2 0x136c1248d5080ab 0x160c0038055183e 0x338475940078ed2) (w 0x23cc43488f701ce 0x16bc1ae86830c1a 0x380411b831f1206 0x307c34784db04d6))) (q (q (w 0x19cc003810b0ce2 0x160c3b48675041a 0xcfc7cc8d58800f 0x83449880cb1242) (w 0x66c4ae40558d06 0x66e17088b5091a 0x22d432f862912b9 0x285402a82e10336)) (q (w 0x1e6c3ba871116ca 0xa1c4948eb30f4a 0x163c79488e904fe 0x249c0a28671125a) (w 0x17343608673000e 0x15633a87690b06 0x1544368bff11d1 0x1e2c18769000e)))) (q (q (q (w 0x142c003405599f2 0x9aa0cdc753000f 0x154124c6710ce6 0x66c00380551cd6) (w 0x300c53289da800f 0x1b140f8891480ab 0x1d3c4f6833f12a2 0x145463388a90eb6)) (q (w 0x139c443811701ce 0x19d4003820d07a6 0x1b1432a419b9336 0x1c24202815484ff) (w 0x26e408b80e71632 0x19c457789b5110e 0x272401380070ba2 0x26a413f8951067e))) (q (q (w 0x170c1b742878a16 0x9c14386c1139e 0x8344e4850b1352 0x240c33a819b1336) (w 0xdba143cd270337 0x2544143888716da 0x240c0cd84db04fe 0x136c13f428787a6)) (q (w 0x2e340f788a887a7 0x1c2465588610a2a 0x2544073833f1372 0x136c1e989b5110e) (w 0x142c4d4867117fe 0x66c4818287139e 0x9320cdcaa51216 0x332a143c22d058e)))))))) (q (q (q (q (q (q (q (w 0x13f42084405822e 0xf244fa89ef0f0a 0x55c4ec87070e1a 0xc2c06584810a0a) (w 0x18343d14411822e 0x13f60038501184a 0x160e40288b11005 0x33022d7cc811ab5)) (q (w 0x1f6c4fe88b3159a 0x190c14b85af0f52 0x170c2d585830c96 0x27dc71645838bde) (w 0x1d7c56a872d02a6 0x1204175830b0196 0x2f0a2d5c063022e 0x10c17e47698a16))) (q (q (w 0x1d6c3a78e83062e 0x2a021c2eb022e 0x11e402f47a38e4e 0x321c1d282730e76) (w 0x1c3c3e5876b05f6 0x1d6c4fa8a9313fa 0x38c06a81cb0eaa 0x1e44685405f867e)) (q (w 0x27bc6438a8f0e76 0x1c1c139852113fa 0x31ac5d989e90e12 0x395401d804502ae) (w 0xd8c1af805f062e 0xc2c065833f048a 0x35417581cb022e 0x163c003876901c6)))) (q (q (q (w 0x17e19f8d7c8077 0xec6c787091526 0xee3b48007022e 0x162223cc673130d) (w 0xec485458986be 0x363438780428077 0x2f9c45547dd81be 0x260c3ee88971163)) (q (w 0x3c523eec3950a16 0x1f740dd81c11f46 0x19cc1068f770a16 0x391401d86b90cea) (w 0xee003858f0336 0x25fc2f785c316a9 0x22ce0158b308fbb 0x163c722850b10ea))) (q (q (w 0x28f245ac6b90ce6 0xfa426048d18582 0x1a1c39849158236 0x302c076495d82e2) (w 0x1fa40e2872f0dfe 0x1474287875f0832 0x1dd418580cb0a42 0xbf417d80210eba)) (q (w 0x276619f82eb16ca 0x21424fbc67310e9 0x23f406882c119b6 0xe5423c86cf13d6) (w 0x25fc00383650d2e 0xcfc4fb86730ce2 0x2cc45d181f8947b 0x65451e86c112fa))))) (q (q (q (q (w 0x27dc339897b1c9e 0x239c42841f98ba2 0x88441d8e7f0eea 0x1b044be8dab1b3e) (w 0x28f2473c365067e 0x7e447386cf09ce 0x27dc3398395000e 0x8846d541f98d2e)) (q (w 0x1a045778f3b12fa 0x19cc00381f90ce2 0x4720fcc5d113ee 0x27644f782fd122a) (w 0xf3c407880316ca 0x18347d787dd023b 0x25f468485110906 0x1a04577897f1c9e))) (q (q (w 0x1c175858f0ce2 0x66c34784791306 0xcfc4fb867303f2 0x8436f46cf8ba2) (w 0x3d9c30c811b0fbb 0xc5c65282fb05fa 0x32c3ae8b65161e 0x1b3a473c2eb0616)) (q (w 0x474321467f8cfe 0x120c2e185111f5e 0x163c2f7833f05d6 0x25f4280860d1306) (w 0x19c44bf86cf0d6e 0x66c34784790ce6 0x47600385d103f2 0x19fc08e8a1312f5)))) (q (q (q (w 0x27dc33981f90336 0x2cac4b5411d9216 0x1a9c306850083f3 0x19fe2f784830b86) (w 0x1b0c23c867112fe 0x22d40cd88c3048e 0x17446d8897d12f6 0x91e08e893f10ea)) (q (w 0x6543e98ba31d4d 0x91c2e884df1b0e 0x47449f887503d2 0x24fc6d8897d1662) (w 0x19cc08e85d110ea 0x2632123c50b023b 0x2e5a367c8771b62 0xb8433883b51dde))) (q (q (w 0x36c47f089a50d86 0x22d608e85d10c9e 0xa2c0f88eef0769 0x220c36282e10ce2) (w 0x193c08e88b510f2 0x65c14548b58ba2 0x47443c86c51146 0x32820cbc5d10c9e)) (q (w 0x22d408e86571342 0x19c42e881971b62 0x65e2e882470d9e 0xa2e43b8fa5132d) (w 0x3c443f981231cc5 0x3e9445281eb1b0e 0x3e64114465789ce 0x37743ca876d1066)))))) (q (q (q (q (q (w 0x127c175830b0196 0x1b3e1b28683067e 0x15e42bb8b731601 0x15de19f86830d9e) (w 0x3774294883314c1 0x1fc43cb83771de6 0x1a0c1bbc5770b8a 0x220c0138e290336)) (q (w 0x145432b887f10de 0x83418580cb0b1e 0x47424f80070cea 0x9a145c1970516) (w 0xc2c065858f06ee 0x1a0c24f80071342 0x242c4d2868f0336 0x474145898d1286))) (q (q (w 0x32844ce428b832e 0x26344d0811d0ce2 0x21fc65043778516 0x4742e886b715de) (w 0x345c2bb80268af3 0x127c2bc819b06ca 0x1c175811d0b1e 0x336c4294577841a)) (q (w 0x23f44f582c101a2 0x139c35b819b06ca 0x1c2e8887715de 0xa2c1bb8577067e) (w 0x19c444e4577841a 0x361c6a28fc28af3 0x3440f58fcf0ce2 0x8340748579109a)))) (q (q (q (w 0x139c42640e9823a 0xd944f540e981d2 0x1c0cd80e90b8b 0x2132074c20d067e) (w 0x15dc07486b715de 0x19d414583770ba2 0x3a4338883081d3 0x65c08e828b0c76)) (q (w 0x10400140e9848e 0x2d946f88b1705fe 0xe17583650eba 0x4343508afb1be1) (w 0xd9426584d10a36 0xe001883a832f 0x36c07582931e35 0x25841ce8df1162e))) (q (q (w 0x20ec41987750eba 0x16c43068ed90796 0xd9418580cb0b1e 0x322436088828517) (w 0x6ec28d89fd0ad2 0x2c5c5728afd0eaa 0x19c443d828b0442 0x136c19f868306ca)) (q (w 0x91c43c85d101d2 0x19d410682eb023a 0x23040cd428b800e 0x1454431828b0527) (w 0x474123887909b6 0x434269428b81d2 0x6ec19f895486ef 0xadc103803302da))))) (q (q (q (q (w 0x1fcc03b8e7104a2 0x132c26783fb024e 0x66c3478d090d4a 0x137c340800705d6) (w 0x3432019c5d1032a 0xfee5488e130b5a 0x3b6431f845515e1 0x321c685839d1f32)) (q (w 0x1d744fe876b1076 0x2c5c57e875513ea 0x141c1fd85b10442 0xab419f86830a26) (w 0xbac18580cb0b1e 0x1a5c2e88671041a 0x133a268c00706ca 0x6ec28d8d871fc6))) (q (q (w 0x1a0c5728afd1136 0x16c4110833f0a2a 0x137c2e882eb0a02 0x15de003803306ca) (w 0x133c28d80030d41 0x39c410383c3024e 0x19440cb85ad049a 0x134436085770c1a)) (q (w 0x6546bb803306ca 0x83414584df0d02 0x4742e880070cea 0xe5400b80e9096a) (w 0xf4c12388788007 0xce074800310de 0x162a0cbc3fb0559 0x170c2f786e30952)))) (q (q (q (w 0xc69389428517 0xe0748033048e 0x3d5c6c38fe302cd 0xf4c28a889b1dfa) (w 0x137c0ca82470006 0x174408e80e90066 0xc69388f48007 0x23d2019c00310d2)) (q (w 0x30cc42240e98006 0xccc51f8c0100ba 0x2d9461b82fd021a 0x1b8c3d287550f02) (w 0x18ec10283951d66 0x1e0208ec3cb05d6 0x355c4228c330516 0xf2c31d82050d8a))) (q (q (w 0x474068816d00ba 0x7d44798515111a 0x19d410686810b76 0xcc43480070d8a) (w 0x23fa019c00301d2 0x3a40198003183e 0xce00180e91a7e 0x32c6ee82011de5)) (q (w 0xc36d411d8616 0xc3a940338066 0xc43440338066 0x66c1b288ea832b) (w 0x139c2b44247800e 0xfee3178db28787 0x13463058fd7109d 0xc1238de711e9))))))) (q (q (q (q (q (q (w 0x3eb2123c1950066 0x39322bbc5ef0796 0x13fc398427d84fa 0x13fe22a8cb715e2) (w 0x6540748fa511fd 0x9a40b3460b8006 0x2cdc41681bb0eba 0x34434185ef182a)) (q (w 0x83447b833f13d6 0x182c27386710cea 0x65412380e9000e 0x14e42b442698006) (w 0xaec0dd822911e6 0x305450c8b37105a 0x23ec19f830b0196 0x1044e542298bde))) (q (q (w 0xc5417d82fd0576 0x2d941ce8b7d161e 0xc2c06587750eba 0x24232bc33f05d6) (w 0x15a42b7845d0a66 0x213c422409183e6 0x1a1c32b880f0122 0x163c47d88f70452)) (q (w 0x1adc33a820d0ce2 0x9a40cd800709ce 0x3a400182470c16 0xc01988eb032a) (w 0xc33988f10a16 0x17bc3a58fac8007 0x2465828d0a8067 0x66a074c6190629)))) (q (q (q (w 0x351400d41958d1e 0x137c69880fb19ce 0x8a61e588f08037 0x6d200dc01b0419) (w 0x1aaa123c09b0722 0x4473b42698a9a 0x7bc334460b802a 0x304c0c7860a8caf)) (q (w 0x1022334c1ef0cae 0x20143c084750892 0x63403f849c8ceb 0x2fd2352c0051df2) (w 0x15dc3718f4b0666 0x1b3e2e183cb0fb6 0x65600383650329 0x14841f189f31951))) (q (q (w 0xae615c87348e63 0x19c5dc8b7b1191 0x1e5e4718a548e97 0x1e963ad870f02a9) (w 0xc5458781131ca9 0x1d3c554894b0942 0xd7c4dc89ed0eaa 0xbac18580cb066a)) (q (w 0x38c3a5433581ce 0x146c3328b0a8943 0x23247438a550e8e 0x1d2e17580190416) (w 0x37c23f8c50b12f5 0x3092418c6831c7e 0x27b43a389f50dde 0x332a377c2eb1632))))) (q (q (q (q (w 0x23c41e9893f14ae 0x37c28a897d12f6 0x144450f874f0e1e 0xc003890b05d6) (w 0x9fe13f88f0909b 0x213245ac6151c31 0x35dc0cb484d8ce6 0x75c36189109193)) (q (w 0x1f7c416809091c7 0xcfc17d874d16ca 0x1c4467b8e2c8123 0x190c407875d0fbf) (w 0x1cac4b686b30c1a 0x17bc04882090e6a 0x3fcc4c384830b86 0xd941b1819b19a2))) (q (q (w 0x32c2c7835d06be 0xbac0e584a10616 0x1c001890b1306 0x2b342828b629223) (w 0x17bc287817d0aae 0x27f419f81cb0906 0x1f2c3b888090eda 0x331a0becc030ee6)) (q (w 0x2556341819b19a2 0x1b844b68da50631 0x141467a84190f1e 0x255459b850f0b02) (w 0xc2c065817d15da 0x2b7c10484a11306 0x72c19f8b2d01aa 0x1dac4fa800705d6)))) (q (q (q (w 0x1f2c3b7870b15ee 0x242c0018c030ee6 0x2bb44aa8b3682fb 0x2b7c0be85c30afe) (w 0xc0e5800705d6 0x24420bec90b067e 0x25fc478817d0ba2 0x142c3b486710ce6)) (q (w 0x140435c88c882fb 0x2b742e88655183a 0x6d22bfc90b05ea 0x142c44b841503ae) (w 0x1d7441d869d06ba 0xddc18b44158d06 0x18cc2da8221082a 0x65c570846908da))) (q (q (w 0x154417582f5028a 0xa1a0cbc60d0c9e 0x65c003421f843e 0x15fc339890b0006) (w 0x87a0cbc5d10336 0x87e12f822d058e 0xccc5f3893d1af9 0x65c280441585ea)) (q (w 0xccc15241978ba2 0xb845a48b30854b 0x174432781970d86 0x22b447141978ce6) (w 0x19cc0cb8a1a88d3 0x1ae478a419793f6 0x5f4338819688db 0x7c4690417d909a)))))) (q (q (q (q (q (w 0x23d444686c509b6 0x82c68d878e832f 0x141c3aa86750412 0x17bc14587970a26) (w 0x1b0c0cd89a50b86 0xbac18580cb0d72 0xc48580e7000e 0x2f9c45583cb1342)) (q (w 0x193c10f889b133a 0xbd40cb85d107a6 0x25f20cbc6711216 0x14060cb83d38ce6) (w 0x140433984db04fd 0x13fc76c4197832e 0x29842898f991d9e 0x6540cd868304ff))) (q (q (w 0x1db4419868f105a 0x26e4452874716ca 0x19cc44b8b6d13da 0x224c450889d067e) (w 0xbac18580cb0b1e 0x13fe4858003000e 0xd9468c81bb0ad1 0x14047cf85688a03)) (q (w 0x1b0429d84cf021a 0x133e26d890b000e 0x35ac38d81d11329 0x144c28387370832) (w 0x140633a87090f02 0x2c742e185ef0516 0x25244a2893f129a 0x1d022bfc30b0196)))) (q (q (q (w 0x3b3c3a58113066a 0xf2c6f88c2718ea 0x26c44fa8a15105a 0x27ac3a38b65038e) (w 0x39c4f68e5b1742 0x81434182eb0b1e 0x1f0219ac365067e 0x322c59b882d028e)) (q (w 0x25fc4c385ef13d6 0x15fc19f8365066a 0xc0038683099e 0xa4c26d81971216) (w 0x51e0cb84ff09b6 0x51a149c33f0b89 0x2db41e941478ce6 0x250c001890b134a))) (q (q (w 0x20cc416827e866b 0x26e43a38b650eda 0x18ec339897d13da 0x66c3418365066a) (w 0xbac18580cb0b1e 0x26744d08003000e 0x9fe4858943067e 0xc5b6868f1349)) (q (w 0x9fc1e9890b133a 0x19c40cb81471286 0x1db44168f6c828f 0x141c5498b65121a) (w 0xc2c06589ed0a26 0x65e1b28683067e 0x51e426817d028d 0x23cc2e8821f1161))))) (q (q (q (q (w 0x213444c88c705ea 0x19c40a3890b0d8a 0x183434e819a82fb 0x12640ca865f1bd2) (w 0x19942e886c105c6 0x2db44a588f3132e 0x32ac4298671131e 0x1d3c50a870f1552)) (q (w 0x25ec07389ed0e8e 0x250419f8003000e 0x19cc0a3890b02fa 0x26342858ae682fb) (w 0x51e0a3817d032b 0x5f634a8a391af9 0xdac30b8a751f09 0x1c1c0228ace84ff))) (q (q (w 0x44c03181571682 0x192c14b8738866b 0x20245188acd0c86 0x1d543ac8a9313fa) (w 0x1ae46ab44cf8bde 0x15fe710815689ff 0xbac25085ab0821 0x1a9c01d44118a0a)) (q (w 0x51c00185e311f6 0x242c003858f0822 0x120c2e185ef028e 0x228a208c0030a1e) (w 0xcfc4a485818d8a 0x39522d5c90b0666 0x1d7438883171b4a 0x321c0be882d01aa)))) (q (q (q (w 0x96c4d088fb0b56 0xc2c065858f0bce 0x242c003811705d6 0x3eb212dc003028e) (w 0x38b43aa84cf080e 0x18c56c86df0e52 0xc2c065815702a6 0xbac25085c30bde)) (q (w 0x17163428f06880f 0x28c460a83c90cca 0x1c1c54989fd1f5a 0x17bc18580cb0e12) (w 0x354203464f8b86 0x101e08b864f02a6 0x27d418b82991735 0x3544fc81530e0e))) (q (q (w 0x7e2000c2eb0002 0xcd45478bcd08ea 0x13cc72a83e91e6a 0x3a0c18b83bb0532) (w 0x1f6c4fe89f513de 0xc2c06587090e0e 0x12842e185ef022e 0x1f6c60b433585d6)) (q (w 0x1ca47168755099e 0x18c17c8ad90dbe 0x419a815702a6 0x96c20383450672) (w 0x163c2e184a10822 0x45c175830b0196 0x8140038003028e 0x96e2f7890b0c76))))))))) (q (q (q (q (q (q (q (q (w 0xec21585231475 0x51c00180070ba2 0xbe612d84830db6 0x38dc073867312fd) (w 0xc0a381171216 0x16044a24335800e 0x267419a8333067e 0x81417c86db0ce2)) (q (w 0x96e12d890b0c76 0xbe606f8a23143d 0x3c8c5f3835d173d 0x215c2e8803b043e) (w 0x19c447b889d128a 0xbd40e081cb0392 0x18ec10280071216 0xcd6001814704b6))) (q (q (w 0x87c3628be71145 0xeee2e8890b05ea 0x37ec418863f0a9d 0x1a0c08b833f19be) (w 0x1046482889c880f 0x101c4a283bb0ce6 0x51c00180071216 0x25122a7c63b040a)) (q (w 0x27b4199833f08da 0x25fc0738c670e9e 0x26742a7819b0ce6 0x814003811711ee) (w 0xc0a381bb1216 0x19c419a863b04b6 0x5f42e28746866b 0xc2c0658d4b1afa)))) (q (q (q (w 0xc33f803a88db 0x9c4be454f828e 0x170c0a389a10ce6 0x1d3c61b4581866a) (w 0x127c2c58c670eaa 0x2a622c5c11701ce 0xbac18b8221179e 0x15d410f863b022e)) (q (w 0x105445145c585ea 0x87c2e287551526 0x1c48582f50d8a 0xc0a3863b040a) (w 0x87e2c083350aea 0x144c28383451e0d 0x127c4a586ef0f36 0x105618580cb01ce))) (q (q (w 0x88432188e7101d 0x31c42b58fc708e2 0x3ddc35b8c690c1a 0x21440cd85411a12) (w 0x6fc0e38407112e 0x87c20a893f067e 0x51c25a8003000e 0x6ec485863b040a)) (q (w 0xcd42e185ef04b6 0x1bbc4c1421f8b02 0x242c003821f0b56 0xc0a3863b040a) (w 0xcd42a786730b02 0x154420a8752843f 0x51c4858003000e 0x105610f88fb066a))))) (q (q (q (q (w 0x23d4241855509f9 0x51c001821f082a 0xcd42e185ef04b6 0x10562878582843f) (w 0x66a27ec34702f9 0x23d444688f11fca 0x72c0df8b6d080e 0x51c00180071216)) (q (w 0x87c2e8833504b6 0x13842c588f0880f 0x51c4858003000e 0x23aa2a7c6c50ba2) (w 0x87c2e88407179e 0x13f606f84fc8b03 0x117425984390c15 0x39c4788fed0ade))) (q (q (w 0xf3c4f1458381a2 0x21147d98b810e0e 0x117428d860b092a 0x45c48f8fed0ade) (w 0x22342c185c30c76 0x16040cd868309fa 0x242c2c786c50a9e 0x96c0dd863b000e)) (q (w 0x170c2f78003028e 0x174420388eb066a 0x148c20a454f843e 0x66a20ac4830a0a) (w 0x2234422841509fe 0x153c47a81c10392 0x174447d840711d6 0x45c18580cb043e)))) (q (q (q (w 0x242c31d8205000e 0xcd4001814704b6 0x5142e88b34843f 0x96e0a384b50006) (w 0x87c2e685d111fd 0xbec1038286866b 0x21745cf833317ce 0x253445288ff1b2e)) (q (w 0x87c003811705d6 0xc4400185111216 0xa1e0a384b5066a 0x38b212dc6c304b5) (w 0x19c03188b9162a 0x111c6fb4407822e 0x3bb411084158c1a 0xfa441c8b3f1c62))) (q (q (w 0x22e436c87af006e 0x32c2c7873b0e6a 0xda408b84b50616 0x148c2878f2306d6) (w 0x1a5227fc0e301aa 0x5522a7c3451f1e 0x45c2c784ff080e 0x1ca439a87070a46)) (q (w 0x20843a3854f0df2 0xdac17586830856 0x2524203cf2306d2 0x23ec20344ff84ae) (w 0x1d1c14384ff04b6 0xd7419a842b0e0e 0x242c2a882571e46 0x87c0a38003000e)))))) (q (q (q (q (q (w 0x1ea45548400850f 0x1e543c9866f0e22 0x19cc4c180e7093e 0x1c08b82eb0bca) (w 0x100600181471216 0x19840608671051d 0x23c47aa82e30932 0x17436086730006)) (q (w 0xdac1a28b9a851f 0x3a0c18b89ed06d2 0xa3c633875b0e9e 0x5540a980630376) (w 0x1c08b82eb0b1e 0x100400181471216 0x39c14744078d06 0xbd4001893d03b2))) (q (q (w 0x3c2a147c6731216 0x214441882b70932 0x10ae19f81c719be 0x13fe49f8f9b11e1) (w 0x24f414781570856 0x242c17a840701ce 0x66c0018007022e 0x19cc0a384b50622)) (q (w 0x13fc44b428f8d82 0x2774294811c880f 0x101c073849f1296 0x27d44f78a1f1bf6) (w 0x1c243838a93149a 0xbac2c78673051e 0xc00381171216 0xc440cd86830802)))) (q (q (q (w 0x342a08ec147096a 0xa5c4fe8af1086e 0x20c43aa85270a52 0xcfc66f8dfb1086) (w 0x45c18580cb1286 0x96c47a428f8d06 0x242c2c7811d051e 0x1004001821f000e)) (q (w 0x51c0cd8683050e 0x19cc1dd8fc0823b 0x12d4188821f0ce2 0x153c3a2425b828e) (w 0x71c54989fd1002 0x1d5429482971cf6 0x37ec42188311a32 0x253419f8cdf06ca))) (q (q (w 0x4744d288ff04b6 0x45c48582eb0b1e 0xa1c341821f000e 0xcd400181470336) (w 0x1a5c01d88fe823b 0x87c0a38003023a 0x47201dc11d0d1e 0x3c7c4a6419b8d1e)) (q (w 0x23fc3a789ed067e 0x261c7e080e718ce 0xec0cd89a50ce6 0x1c0018147022e) (w 0x474722890b043e 0x285c64440038b1e 0x12ac17e400796de 0x28a201dca931f5a))))) (q (q (q (q (w 0x144c68186130892 0x16f42f78ee90a0e 0x192c2188612823b 0x1a0c59c41478c8a) (w 0x1b140fa8e168337 0x27f46c8803a843f 0xd9468c403b8bde 0xbac1b28b2c84b7)) (q (w 0x1a0433885dc850f 0xd7c2d9428f8006 0x7ac2a083c28623 0x3b4c08685b6866b) (w 0x192402e8803147e 0x2114243860f1882 0x355c2dd88ff056e 0x23ac34088e31692))) (q (q (w 0xc47c83e7115a 0x2bcc28d83c28777 0xcd448186830776 0x23e41f3855109ce) (w 0x3d8a19ac1eb0006 0xbdc3ed87930d1a 0x28ac25f87a70f52 0x16ec2b88229021a)) (q (w 0xa3c34088f70216 0x139c19a88e90ce2 0x23e41f3849f094e 0xc82085c2f50006) (w 0x398c60d87f3180a 0x23fc21388e90256 0x1adc36088eb1206 0x23e4273810b0d8a)))) (q (q (q (w 0x42e48581eb0006 0x3c7217bc4e7051d 0x136c0c78c130cae 0xcd61a9820c831f) (w 0x3c721ddc469116d 0x310448143c39822 0x357c4228b87056e 0x23e44568d571692)) (q (w 0x1b141dd88ff0006 0xeec17b886911ba 0xc47c83e70d8a 0x136c14742f78ea6) (w 0xbdc47986c50776 0xc299886a851f 0x17bc2fa862085ef 0xa3c28588f48777))) (q (q (w 0xd4c1ba8b84851f 0xa3e147875286a7 0x248a1bac12d1b7d 0x1b52200c1ed05ca) (w 0x75c1c1854b026e 0x10ae64a8ea2880f 0x1aca224c54d1ba5 0x38c0aa445f88be)) (q (w 0x88c18c446980ce 0x88c11285928957 0x2fc012807a89ff 0x2e402684d880f7) (w 0x119e23380851626 0x136647c80031201 0x63a2c0c3e71f69 0x14dc6f0418f83de))))))) (q (q (q (q (q (q (w 0x160e2a58af48a6f 0x27522c5c8df1f51 0xe9433682ed052a 0xbf419d85051806) (w 0x1c3c54989ef0ee6 0x72c19f87090e0e 0x3ee07d820c8b27 0x6160dc8185036d)) (q (w 0x5620dcc50f0b25 0xbf22c9c1cb0b26 0xe9414a833b168a 0x1ad46e145ab873e) (w 0x138c08087268b67 0x17361c78ff48b8b 0x174630b8c8d0c91 0x17760df80df0675))) (q (q (w 0xb6458981a31fd5 0xd5c10641a3944a 0x846108820c86af 0x83210ec21d0419) (w 0xd44106434b8696 0x40e081820c86a3 0x422184c3090419 0x414106410985ea)) (q (w 0x3d607a820c820b 0x832078c0f10419 0x85c10640ff81fe 0x86610c820c842f) (w 0x8321acc2f506b1 0x30b4106434f869e 0xd6e17a835a8c27 0x83231fcabb0419)))) (q (q (q (w 0x339c106464f9a62 0x19be17a8f328cab 0x83233fc2f51e79 0xe1c106468f97b6) (w 0x1a9e7e9820c870f 0x83236aca6b0419 0xbd419646db958e 0x1bbe17a8dd6865b)) (q (w 0x3d4238dc2f51539 0xbd4142472785ea 0x15ce17a8572850b 0x8323a0c9130419) (w 0xbd45d842db85b6 0x1b3e367820c85eb 0x302106c3530419 0xc4c04353892e))) (q (q (w 0x3f7c0fc47459312 0x1d4e22a852a8e97 0x1da6341869d13b6 0x391a27dc77709f5) (w 0x10e42c6477780d2 0xc5a3cac5fd0cc2 0x2f6434747978f4a 0x28e408e47a5869e)) (q (w 0x1f8c104866705fa 0x16f401d88050fce 0x5d420e411d867e 0x6dc0d9881f012a) (w 0xe3c7dd8f2d0892 0x8243f14449840a 0x14cc46647a7868a 0x34e0698a0a8f83))))) (q (q (q (q (w 0x213654989fd169d 0x39c2236c46d1331 0x1d8c2d483fd0b5a 0x222c26a86370996) (w 0x1d9c53f844708da 0x1aec4e68901057e 0xadc1ae8be90d66 0x1db41cf8b75052a)) (q (w 0x179c0df80df109a 0x25cc28b86870d0a 0x27442a085151312 0xcf428889a70d06) (w 0x11b60ec8e06852b 0x27bc46a8e1d0981 0x2c7464145a9942a 0x7cc32a45ad928a))) (q (q (w 0x217c5628c7a8cab 0x126403d426384c6 0x342c21b85fa80f7 0xf2c019897a8bf7) (w 0x214c4278f79100a 0x25ea3b3c5c119b6 0x40444c886b8a2a 0x2f042738a8501f2)) (q (w 0x213c7338852911b 0x1d9c068884d100a 0x2644559833f0bde 0x265c44684e70006) (w 0x33f408e488d97fe 0x19cc3aa8dd112f6 0x1d9c068884d1a96 0x255c4c9833f0bde)))) (q (q (q (w 0x2ffc4cb857109ce 0x24a417580031322 0x26644c788f3111a 0x281c6598688823b) (w 0xafc23a847d142a 0xf7c4f287d90576 0x16fc2b883cb1ec6 0x474485447d8c1e)) (q (w 0x884190411d9332 0x1a2630783971886 0x23cc5ff821f132d 0x25044c780031322) (w 0x226210fc999023a 0x231c78f87678a2a 0x266c339897b11e6 0x266408e8941043e))) (q (q (w 0x26640ca89990ce2 0x6561888e58823b 0x87e16081cd0115 0x7a41c284c91581) (w 0x3ec0b6431185c2 0x13260f286d4870b 0x1b564f78a1514b1 0x27bc55b8ba70975)) (q (w 0x2236290861107da 0x23d4451cadd1201 0x22b635d8db49157 0xa1604380730509) (w 0x1efa458c4830ac5 0x20b459547bf8fce 0xc4e3418b650626 0x3532463c6b71205)))))) (q (q (q (q (q (w 0x4cc1a6816b1a6e 0x6e00d842711d2 0x22c21a6c6711201 0x126476548b18396) (w 0x23560738caa9193 0x190a139c2731601 0x4c40b148dd88ea 0x14c41fe406d80da)) (q (w 0x14c626d83fd97ca 0x37fa482cc35081d 0x1094298490d92f2 0x3ab43ab45318006) (w 0x4e609c84d28eaf 0x183c3328e431edd 0x244e48589009223 0x7ac0c7801b118d))) (q (q (w 0x2db47bc8869108a 0x1e2c11488f109b6 0xd3400188f911ee 0x244c480828f11d6) (w 0x6c56e88f48037 0x16fc26c401b9202 0xf0a0c7c34d11ee 0x1b0429d81d908da)) (q (w 0x136c298801b11fe 0x6e48088a311ea 0x2b605680af0749 0x20bc06b8e211de5) (w 0x1e143f58eb3081a 0x15c43d487ad149a 0x1fb475740af87ce 0x14a428984190e5e)))) (q (q (q (w 0x23a426189030a4e 0x35e425d8c7f11b6 0x42c1f38869015e 0x23b447d8229031e) (w 0xc47c8571093e 0x23cc3c588f11202 0x22ac1a688f70036 0xb1c00dc901116e)) (q (w 0x35e29f8d22815f 0x21d2085cd551331 0x26b20c7ce750cfe 0x36ec32142299962) (w 0xb1e10b8308851f 0x1c821a6c11713cd 0xf0e08b860f096e 0x6a25bcc7d12e9))) (q (q (w 0x14fe42f84d99baa 0x27d450a823f161d 0x1bc4ba423f86d6 0x1272397c01b00ea) (w 0x6a20fc425083e 0x85400d4425969a 0xa423c5c291042b 0x175400d42918c0a)) (q (w 0xee19f803a8bab 0x16842cf82bb044d 0x8c6118801a8b3f 0x3d8a2d0c53914c5) (w 0x142c3a246058b7e 0x2fb42da47ed8b1e 0x7d40fd48458b62 0x1e400d486989ba))))) (q (q (q (q (w 0x1a641f7820080f3 0x342c283878f0af6 0x27f42898ddd1602 0x127c19f86831526) (w 0x15ee06d80eb05d6 0x73c23f80ab0815 0x12e438e878f1f02 0x3cd452f8ea90a4e)) (q (w 0x20cc1cf839d1be2 0x1db43aa87810f52 0xcfc07580db0af6 0x142c3418515093e) (w 0x3db421a40eb9fb6 0x1fd44a584ad1a16 0x1ccc554876d105a 0x144c3a78a9316ca))) (q (q (w 0x3ac6be89eb0a0e 0x127c19f86831fb6 0x10d653a869c81d7 0x6a23fc4871dbd) (w 0x3fc1ba44b98b9e 0x85e10b801a86eb 0x6a12ac2550035 0x137c4d3457b858e)) (q (w 0x6a1bac11d06ea 0x47407f837510d2 0x173e485897486eb 0x193e26e81f50c9e) (w 0x3ee234cc2110035 0xdd608e83750c9e 0x5ac327c0710035 0x6a3fac1310d3b)))) (q (q (q (w 0x7743fa48698bae 0x8ce119801a8feb 0x269a10cc2190035 0x15b61ba811d0ada) (w 0x15b40fa84dd0d39 0xdd608e83750262 0x39a2061c0c311a5 0x15b64c58987185e)) (q (w 0x1c660d80710fe5 0x228e093813112e9 0x6a125c24b0035 0x3fc2bd422d845a) (w 0x22ae28589888af7 0xdd61ba890b0cf6 0xcd445bc511114d 0x1d041708dd8918f))) (q (q (w 0xdd425a867b0422 0x1d0600d83090406 0x37643f9817b14d9 0x8441638ded144a) (w 0x5ee00d83090406 0xc241018c0d0e81 0x25f2108c1dd02f6 0x132410842c78cf6)) (q (w 0x5ee184820302f6 0x27140248679149d 0x1b1c362867b1312 0x3dea101c01b06ea) (w 0x242c1a5835111c2 0x80e0bd801b0406 0x6a108c8cf1185 0x19ec598474194da)))))))) (q (q (q (q (q (q (q (w 0x233e16388c3866a 0x2d8451287410765 0x8141a58351028a 0x233c285817b0c76) (w 0x269a102c17b0406 0x142c4d2434b918e 0xc0618a2505b6 0x5ec1a881450696)) (q (w 0xb6e0ee82050406 0xb3c4c386730695 0x8444478a250766 0x5ec1a881dd05b6) (w 0x1d12102c2050406 0x5ea108cc2f04ca 0x12400d417b9186 0x267c4d285c1058e))) (q (q (w 0x8141ba80030d86 0x269c101817b1342 0x2d2a0bdc20302f6 0x2ffc00d4203956e) (w 0x9966d3801a840b 0x5ec53c80fb1f61 0xac00d417b9216 0x30c28a889f058f)) (q (w 0xb3e00186b9028a 0x30c338802b1139 0xb6e35c81450006 0x2292163c2c71135) (w 0xb6c5ff83cb193e 0x30c163801b0056 0x1f6c35c81450006 0x362c28d89d30f52)))) (q (q (q (w 0x127c167850b0a2a 0x22a470b889c8057 0xf1c1218515113e 0xac0a280030186) (w 0x2ffc362850b1fc2 0x2692015cdb10bae 0x267c47180270b82 0xac5cb89a10006)) (q (w 0x142c0a280030186 0x137c13240278036 0x26a2015c027023a 0x1c2121c6c50d72) (w 0x7740968f4f10e2 0x21c2038c4df0006 0xb1e26f8003024e 0x9c08e80710035))) (q (q (w 0xc4479040278056 0xc06185d917fe 0x9c4c386c3028a 0x9c5da85750036) (w 0x385c705898a8057 0xac1ca8aaf12fa 0x9c3a2867112fe 0x3e2c459898a859f)) (q (w 0x51400180c3059e 0x9c3a2802b0036 0x1c6038811c8187 0xac00d863b0186) (w 0xc10880708187 0xac00d85bd0c76 0x25f43a2867112fe 0x9c0618ae30d8a))))) (q (q (q (q (w 0x6a013c673072a 0x94400d402b83f6 0x32fc22d865e80e3 0x1af477886251d32) (w 0x1b44ba40c38b8e 0x4b46a780fb0c7e 0x72c538898c80db 0x2cac3ab8e9e83f7)) (q (w 0x27f455b8a15159a 0x143c28288051006 0x1a0c2f785710c86 0x8462e0860f0906) (w 0x2842128c0211759 0xc4c842cf9c56 0xc4650a876885b7 0x10921a5c90b1109))) (q (q (w 0x10e401a4351871e 0x347c565887886eb 0x12e0258320878f 0x2a3400d44258256) (w 0x229c0e1885f012a 0x349c1fc8425164e 0x8de095832f046e 0x108c214890b103d)) (q (w 0x5c07f80f1083a 0x70c29f40f1828a 0x3c46bd84e7114e 0x3c61ca812b046e) (w 0x12c4ba821d1f79 0x4ac7e786db153e 0x3ec1ca8145002e 0x70c44d40f181e2)))) (q (q (q (w 0x30f43538cc910aa 0x3fc0b180730052 0xe540a280170376 0x205a00bc12b01e2) (w 0x3ec0b1804b153e 0x70c26c88548097 0x4ac00b804b1136 0x25f2039c0f10376)) (q (w 0x50400d40ff8a2a 0x1cc08180fe8283 0x3c40dd804b1136 0x2cc200bc0170256) (w 0x6a025c0fb0206 0x7340e2830b1d62 0x389a039c0170096 0x1cc33d885f00da))) (q (q (w 0x5c0e6804b1216 0x5e09580f10376 0x12e7b08c710035 0x1fc3098dcd0315) (w 0x20f40e5885480db 0x71c0e6887880e7 0x3ee40e5834a81e3 0x125435240ff802e)) (q (w 0x9466e848f0317 0x71604d810500fe 0xa8c0e2807b0fe5 0x26c09a813b0456) (w 0x1b203dc38b063a 0x242c7dd406d820a 0x1ec7db834f00da 0x1b607f80170376)))))) (q (q (q (q (q (w 0x217a03dc0170695 0x1ee03d81c71216 0x8bc00d406d80da 0x8741c3897481ff) (w 0x71618f88e11ec2 0x23840e2804b063d 0x12e036807b1216 0x1b645381bf1109)) (q (w 0x1b203dc0ff0641 0x5e00b804b1216 0x6a025c24f0035 0x1adc17b41c58bb2) (w 0x1ce0788072845f 0x1bba078c5bd1d29 0x1aec29e42378bce 0xa8e09a8a9e849f))) (q (q (w 0x368217bc1070f45 0x125c200432f83c6 0x35e0f180d68697 0x3daa1fcc00319c5) (w 0x1afc6af44018b7e 0x108e0f68c76883b 0x47a212c5e30c45 0xc656411f8bc2)) (q (w 0x10e630e8d728853 0x1fe226cc5e315e1 0x170c53e453d8bc2 0x171e0ea8bd68a7f) (w 0x24222ebc1d7121d 0x170c2bb45d986fe 0x179e19f884c8aef 0x292309c33f13d5)))) (q (q (q (w 0x142c7fc40a582c2 0x18763418f9882c3 0x2342311c1e1120d 0x7543d244898912) (w 0x7860f08f268ddf 0x1a223a0c0e71265 0x1a3470146898b7a 0x1242b8868d8c0a)) (q (w 0x28ac2ba82290036 0x31fc3d487db1e6e 0x1261e585bf093e 0x6a114c2d30035) (w 0xb5c00d42d385aa 0x84e109801a85ab 0x6a16bc2df0035 0xb8c00d42df85c2))) (q (q (w 0xb2e165801a85c3 0x6a164c2c90035 0x1d400d407780ee 0x1be037801a80eb) (w 0x6a115c22b0035 0x90400d421b8436 0x936126801a8483 0x200dc2530035)) (q (w 0x8c42da4001821e 0x2fdc55c8e3284a7 0x1f5c40b42e38ae2 0x1d5e4ba87f3040a) (w 0x1f6c30286931371 0x1a4636086908f47 0x1fcc0e2850b102e 0xc6a3d2c8af12ea))))) (q (q (q (q (w 0x8ac5f347d78462 0xdec564831b0756 0x25d23fcc30b027e 0xb7c1d9484d8f4a) (w 0x3612447c37b10e3 0x2cd2457c1c71a0a 0x1b847fd48b3838a 0x38c06a8cfb0902)) (q (w 0x1f447f880488dc3 0x1f4c42687ff0ce2 0x230e00188131502 0x202c5c982a51631) (w 0xb7c36183e71186 0x1f4c073884d0ffe 0x1fcc3ab88151502 0x2c62152c0031026))) (q (q (w 0x1ffc001881307ce 0x2a043e9833f109a 0x3f2a405c757102a 0xf9c461c79b064e) (w 0x3acc2b883cb0f46 0x202c33887d10b7e 0xc40982a50faa 0x2a043e980e7076e)) (q (w 0x1d5c40a884d0ffe 0x71434042a592ea 0xa942e743b78d82 0xb840f78c4e8b9f) (w 0x11a472a468180fe 0xbfa022c04507ce 0xbfe0718155003a 0x1f4611884b90095)))) (q (q (q (w 0x1f4e16a82150095 0xa60148f750b9d 0x3023eaced71e55 0x1ffe04082d300ea) (w 0x2922405c0ff0b9d 0xb841a948138462 0x1b406f8e3686a7 0x205619f8885114e)) (q (w 0x26da426c5d50cb5 0x3cc2463c9c50006 0x174453f48cf8136 0x1a0c28785250aa6) (w 0x21f401389468ba3 0xb2c13748d18006 0x152c69448d385aa 0x1fa246dc1d3025a))) (q (q (w 0x8c461448e195a6 0x14de26d853691d3 0xc7a475c53b12f5 0x94c1b98b2100ae) (w 0x1b1c2ea866080af 0x22f45d7425385be 0x17f412948ed90be 0xb347ce42538926)) (q (w 0x23b46db82e891e3 0x10143ea48f390be 0x2adc38588df02a6 0xf9c3b5876f13de) (w 0x1f5630888dc880b 0x15861d585610759 0x26ca46ec53b12bd 0x23de64488f58cee))))))) (q (w 0x173a47cc0771a69 0x23ee74e816b025e 0x383247fc64f0b9d 0x83a480c2311756) (w 0x268c17e89038042 0x1c8c37c833905da 0xe47 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2150187975286545047489690795712531),(1,2040039),(3,4685981958111746572348),(5,119860593524869),(6,8486502191234995904659),(8,119860593524871),(10,119860593524883),(11,100609676443681),(13,127555161342088),(18,7674638256168252850309),(19,16711688345),(20,7932924201697455186054),(21,972865490711117957),(22,61662153550824910076723344),(23,6936718953624775065733),(25,1032507282617245909515810676796),(29,126034686127415642110304309),(30,11843201538727830822919),(33,8681183303292559098795812999864340),(34,46524744597915008057069829775958392850),(36,463926292795531286),(37,1044931881714614408),(39,1044962114592628775),(41,8191250689517230932103),(42,38386973864488879211847705),(43,574474001590633503574113747106),(45,7305658333200229924999),(47,1387144423049437204),(48,12101573076290661130247),(53,59489890207579535826670932935758250000),(54,1116978479695929377),(55,9731907719),(56,127554490237064),(57,1008889889078911009),(58,9731907717),(59,10268778629),(60,10268844169),(61,12282151047),(65,8707822583874506072197),(69,279807698175894996663237214240),(72,32644834507261619353305124),(75,71938096854073946101915783),(81,8301967182757513920662),(82,537323407446460821657103761545),(86,11806281034482084618249),(87,12953460911),(97,77077913371533560258240674),(98,1270064574820999191),(99,15827698258648691277843),(100,3456787025699210412184038061023333265229160470),(101,1491011),(105,3468379716619109343251),(107,140752589545617),(108,38387305775272318627741725),(110,1002816059063645395572853194758),(112,123158187909184),(116,1000349247404609903721661693974),(117,21103644583930785503998839986988687384),(120,13208377720165559361615),(122,86321663205428),(125,86321931657268),(127,12282290311),(129,117108257234996),(130,86321663090740),(132,7822104116319625445429),(133,12618689956779578343446),(142,14362550358),(143,33853944789819433645621292),(156,999917328065290387),(160,14429905031),(163,61146779985817827149719789987451764780),(176,33853834041803747099164688),(180,1121512867729973332),(189,12953264180),(190,4501491975733926862868),(194,8191210138977971642510),(197,4868335441068054176956049603567749),(199,954848893110493205),(202,262473513872351470606270898180),(203,314468810202438033945563406361),(205,4685959419219667189792),(208,9445881507353825247377),(209,62871263923449768979964049),(211,4685981958111746293808),(214,67405289149334536252956812),(215,932349587209011350),(220,46691283542408124866755894926242947092),(226,16712081641),(237,34155954870293305093259286),(240,549703715124060718527916753041),(252,517249470738941896732370571442872218198062),(253,633902377031145802921098354713),(254,548888),(255,5192925804921273141655916256878768),(256,218259904036963),(257,8377088290750082566649103044501574),(258,136905372737689),(262,106115422724148),(263,1315106069726666756),(264,314470926044064373018454409269),(265,11611185285),(266,15369347237),(267,11074052148),(268,15369281588),(269,15369281669),(270,95118292983860),(271,34156213156237182209867793),(275,32039153918684608174850087),(276,12953460909),(277,12282355879),(278,15503581351),(279,1148554810285105371),(280,15503646887),(281,15503515783),(282,8486457093106046279701),(283,208920095055925),(284,1040455223477985487),(285,1022615853110482847218524635158),(286,1035927981531652230),(287,15237582629110666403887),(288,11208532105),(289,1157562006384918624),(290,215421214167891416914290016281),(291,9408839372927153684625),(292,136903560454228),(293,96768164659336),(294,127555161342116),(295,1148550411231813792),(296,25388807397082652425232390),(297,1085493419378843841),(298,127555161325704),(299,4685909891719199383577),(301,4685765758938131988502),(302,1806001728584532012),(304,8302034751047588880529),(305,614076596539639133972722679824),(306,136905372664001),(307,14429905062),(308,140754603065551),(309,9187505487084369928276),(310,4685981958111746310204),(311,102266259734690),(313,11363464595622852960301),(314,1387137825576951828),(316,762659319474357768217977626628),(318,3969679664935341329451999059053977205815590958),(319,314473646385435442612294574127),(322,34730239759267013683386250625968807989),(323,38385793119740276307656724),(325,1878063173799157813),(327,2292184664666116057847432250703894),(328,594280135155818921386615013516),(329,4685981937217938300948),(330,74957939201573638822404121),(333,20937612818534210665086773302172762120),(334,1216014784571498502),(337,100615851245715),(338,80273342496821),(339,1153045214162190493),(340,1035932929870848134),(341,999899734335553686),(342,9372026980913873797318),(343,67101360440841615252308116),(344,1144046262788145343),(345,131957436235919),(348,119687567144357779625836561),(355,136903627317395),(356,11879702673),(357,16174686383),(358,7121240438656910631052),(359,38387896201690914952224790),(360,8892267488468502978696),(361,11879686289),(362,16174686381),(363,12953460881),(365,136903559790678),(367,16174817457),(368,16174686353),(369,31435871794170939534786596),(371,77077876451004021784985757),(372,11806425149670160539665),(377,8560320689428623818916),(378,68009161677752653048807477),(379,8043753310768690602117),(380,1955580067739177500680),(383,93097618525725993520513029),(386,31435871731111196889497625),(387,12138466567739165966416),(388,103365100077108),(390,1153045214162247888),(392,8376949635118194771701115086454846),(393,51344007483019737602690326516000587829),(401,824253300950188182),(402,15348186522466875359319),(403,8376892688969767052951997208797193),(404,126035017979635242799349786),(405,2576128491667288936085707345477676),(406,58034785742125818446970933),(407,123709555335313),(408,140754602614879),(410,106115556941876),(413,96725429056282854917668884),(420,262462633392378466706752110620),(421,8892253987565024190600),(422,28412966809694823700963348),(423,851275997957562420),(424,17114652855),(425,8892253969422276984968),(427,103915459944500),(428,864795044787617845),(429,103915594154037),(439,139654687866980),(441,869299743725289634),(442,63173937978606307440132229),(443,122060220710935),(444,71632692189851553320435720),(447,869299744127860893),(450,7969714102104837128244),(451,86321730314292),(457,1153045212618424485),(459,13245334264205454123073),(475,136905372737752),(477,812186592932053355494961184838),(478,8376949636931804880066890956980228),(480,125358554259588),(481,314470925970277389024887234585),(483,1008892088639037473),(488,13134550210374361849933),(489,136904230830164),(490,11953940565911115702276),(494,14228693133),(495,38387564223370526038982704),(503,3800421137435417001991),(504,3837386685925652897799),(508,9445881520549575508174),(509,9445881510652964102334),(510,8486515704233572622542),(512,3984960646214528458837),(513,4169256927621164466193),(514,3579411178944602461910749783835486297765609478),(515,1148536115432759443),(520,125358553923684),(521,1576329145255452749),(522,70126220897272134661693519),(524,15053020595190753755202),(526,1148541612990939293),(527,131956093886608),(528,15237433991081509568537),(529,9445602261083559796881),(530,38085258954455229361668140),(531,4685981958109330333749),(532,9408879932265995960510),(533,7464694291124163338986240199745558),(534,32644834507279763107266628),(538,314473646385444452012183388222),(540,38387896246749454301323311),(541,14942340134597592465474),(543,628946386297930151885222052014),(544,72845455256526777952116878),(545,1720444883154165807),(548,42374172997506639345862977524197367940),(552,423386195876323335),(553,1860056472676393039),(555,1085495069048692902),(556,128452427041132916653998094),(558,1153045214162182304),(559,77077876446516366821392574),(560,7637744768020833730696),(561,118761685901462),(563,69520577224711166858862737),(564,1261037034399776773),(565,15385134050510213914643),(566,9445818456959444689053),(572,136905304703060),(573,123314344747334449559617602),(574,21103786612797840941451959652892287038),(575,13577312604388730609681),(576,436896997912608790),(580,4169401061503622676497),(581,2271892347914856037619194541916176),(592,3726481021159518445573),(597,11437445230550092996630),(603,9150584945999145386116),(604,16175145191),(609,140204444491959),(610,12752183449),(612,1085491218207752244),(614,127008492937351),(615,1000349549894503898937069010997),(616,508962287592382481),(620,277332120254960645426268094510),(637,633883637795498102418650144918),(638,4501491972985013379097),(639,17614360242809067532637432951517421589),(640,38000302709726789743901177729698807378504612806681),(661,262472306053458114634320543810),(663,311992929939422362203222278210),(664,136904298946775),(667,1121528813467656399),(670,277331515718263861816842534956),(671,508962289807368240),(675,1148536666665394383),(679,14020912671778255814701),(686,26296424243129542303227924),(688,8302012220404061929648),(689,38387453493361538668937248),(694,7464555680227807323164196221911088),(697,72544293798347788732497973),(699,1878063173799157820),(700,136899667460124),(701,103364361756724),(703,119996218070688392208891922),(704,124832438029156795909070902),(705,1153061706769203362),(707,111225344855152483302383633),(708,292766415063351318),(709,56826647010265992777517147403539652617),(713,144296839352532795393407993016485148786696),(716,2555863416549065391900754287624258),(719,3991987216445864941503620972687679548872335404),(720,1148550411634614487),(722,13208337187766832455727),(723,77077544251975361669415054),(724,1022608598670229526448183894038),(725,3568538477255042852988783921808678113652244500),(726,881482223826967477834677395520),(727,56826646987983072070371289755791048708),(729,1148554810352066750),(731,15237402456538739040278),(738,1013427027905290373),(739,7859159738451609305201),(740,15638257893),(741,311995045965322454789477810225),(742,140754602909879),(743,9798992004),(744,4259943249667243249297016377510660115658129452),(745,93700311349824331536810006),(746,16175145189),(747,67102504229050576106823822),(748,58337644395335181254402189),(749,1117016417277452433),(750,96725429056282854917644313),(751,12101573075742046683204),(755,1878060422603907092),(756,84122774044726),(757,15384967400829514850329),(760,31133049881308641494245398),(761,19647258394216945212882952),(765,940944446607983952301572661292),(770,1603340847884836949),(771,131957302001836),(772,180326886907974),(773,131956026753228),(777,38387564029693198986551316),(780,14905446628856175190060),(782,14094753694018206924847),(783,945896811412547764048678862926),(784,812186592599971418776158175302),(785,58337644395335180918816904),(787,1441187619047645232),(794,1080995317645164718),(795,1148541614534877319),(796,1144045712428351662),(798,9445818456959042035872),(799,118208037281844),(807,10268778631),(809,1261083213888143380),(810,8302007694811181654068),(811,9445746394416463192209),(812,26297272815874931079487513),(820,77380107905920325609824401),(823,8264825944947502260245),(826,15348200035464847679556),(828,1876020),(829,1744948),(830,4685896380920115945494),(831,702645110458195989),(832,8892344039765556920453),(836,55313890842610679604355137),(837,15385156547615750807578),(838,69293230073153816955460163753384124437),(839,9408623198495906701364),(840,1121528813937500375),(844,11611185204),(845,1153027620231053345),(846,972865490711134343),(847,67103315912816914985099409),(849,465527215438950560121555613528082893783062),(850,594274392832034776989744398469),(851,6420205617060791918644),(852,77682892686552560770883719),(871,1878063173799157812),(873,1540282755446136851),(874,15237582622516214161430),(875,1769950938648330244),(876,1787965337157812228),(877,8301741982433502363700),(878,126033542186047456325828627),(879,1823994134176776196),(880,9683596967739470105200965461162528759029474443285),(881,15385093521413042249748),(882,38387564223371075929227312),(883,2398355982999265525792),(884,116560447152182),(885,633900261816965557702240698453),(886,959370085461631123),(887,77075441197039722041581620),(890,3481873),(891,1751958533056086060),(892,1769972931565568044),(893,8818557095910540173472),(894,3252501),(895,3350805),(896,19647332212727234408218646),(897,14647097636781151133702),(898,10293760624173689438274),(901,3449113),(903,3514649),(904,3547417),(905,3219739),(908,3350811),(909,1878101107352944693),(911,3350817),(912,572019281996005463),(913,118788325448923261138485292),(914,3252517),(915,8301759996277893275669),(917,3252519),(919,136349240926345),(920,3837359664329499262984),(921,14352044320389790793794),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(925,1842030525603495980),(928,3210116308882340356121),(930,14227914836),(932,115154169283443240294711316),(933,285881051003123925543306442051038624037001538350628917),(936,9445818464106941358256),(937,274854728797776962301364633666),(939,84122438516868),(942,3547447),(943,14942340130748496445506),(944,9445602257235134111805),(945,136353871487108),(947,117658213859413),(948,7748194937404992988558750296588350),(954,3547457),(955,1261037034668236817),(957,3252549),(961,864775251229179968),(962,3481929),(963,3514697),(965,8707894630471481794700),(966,8301958157414907936913),(967,14610298737421724516418),(968,1837528577726857282),(969,1878068121400131634),(970,77380144830940816575168676),(971,16624574865259053319356424),(972,117110270566547),(974,1117009815845134485),(975,3449173),(977,15385048483766427099161),(978,1121514514514231428),(979,508963389520125997),(981,3449175),(983,3514711),(985,262472305868963647901279993884),(990,3318111),(991,15348263088608342982743),(992,9408924968811823866001),(996,279807698323500492044639010848),(997,3514721),(998,1035927981531652233),(1000,8892371075659052908680),(1001,8892375604547246407816),(1002,13577312604388730921039),(1003,127006345191574),(1005,3416421),(1006,14942159957622517809158),(1007,8783050970065341354531347797057558),(1009,4169428086949341995044),(1010,257522661737848336671119294472),(1012,1000352269977598010409483690016),(1013,3481959),(1014,15503884385),(1016,117661972045910),(1017,131951194325124),(1018,972895729965277319),(1020,7932969247040316113053),(1021,1117012568382750917),(1022,945889557857517472536567668761),(1023,936843840987472005),(1028,3481969),(1029,100616522317956),(1032,1860053722890649650),(1033,140203236188310),(1034,74959156884840887391526934),(1035,1008886589873487968),(1036,188022595969094),(1037,140202833739969),(1038,51177427936563469212387987540404125700),(1039,136354073264332),(1041,14056927951404959334448),(1042,1116971876787429401),(1047,108210962388052657274740804),(1048,4685968426419056189462),(1056,7010586963373066010711),(1057,4685896380920317272089),(1058,9408884439713376944262),(1059,1261038133911388167),(1061,3210116310531607797785),(1062,8892402629997059768496),(1063,1657386792057839633),(1069,1022608598670481767612419940439),(1074,13208440776058035019846),(1075,881447463962972537283802472469),(1076,16712016101),(1077,117661971955741),(1080,1153054008711561376),(1081,61146779990770191806619569453269368848),(1088,314473646385412919117069566022),(1092,9408924972660719100111),(1093,1148541614467752086),(1094,124825760307802113252712527),(1095,1153054008711504032),(1105,1117010915356762244),(1109,16644735073),(1110,1148550411231813822),(1111,1000352270494106844473350889489),(1112,314470926191611300159928385561),(1113,9445854494552690966680),(1114,21103786620225480697436294949592555564),(1115,16644276321),(1116,14648255077280829849604),(1117,1013427027301343385),(1118,136349105725449),(1119,1040450275608043655),(1120,1148554809278398621),(1121,566286519009387579291897013286152090075161),(1122,986376289861664908),(1123,876646),(1124,1153054010859307153),(1126,9408924968812025192593),(1127,8191210148874046095505),(1128,136896043286552),(1129,132503634845858),(1130,10330559522983360274449),(1131,1121520017173307590),(1132,1144039658134085701),(1133,77077876473534115019464857),(1134,557138004562443330681721536662),(1135,1540287703248216083),(1136,67128305961886399807326534551321444372),(1137,1121528811319738525),(1138,7121294481852439077007),(1139,8782545832198088765692615363829798),(1140,140203236270263),(1141,1013432525932642388),(1142,99141067442040627991724057),(1143,4381527881579921141901542073794577),(1144,515041392990980342359383965831),(1145,614061784984487316507129774105),(1146,16644743268),(1147,14020642505833359220796),(1148,1013427027099984005),(1149,7969817686545534091396),(1150,38387564191824435174891568),(1151,84122438541444),(1152,15238051037011849756759),(1153,1315106069726666773),(1154,812177525656234229366473998375),(1157,2039860),(1158,10367579136662780256273),(1160,7748766898952993365385630368718931),(1162,1540282755446136839),(1163,1080981019094589574),(1164,314470925933356867184740401177),(1165,21103644608692608973194863281422131204),(1166,15101288605),(1170,116561924366471),(1189,1531279404348096532),(1196,77378373745326065200660625),(1198,8377333391693415447407970893398034),(1200,15384967400829514850324),(1202,14429904959),(1203,7969961801733610045576),(1204,983009018435182895615164211220),(1206,14647012062339038109700),(1208,28317776302989068642130713966038496449290116964356),(1210,136349240836228),(1218,1153027619761291424),(1233,169328750534692),(1239,14093884496543895789647),(1244,15385039467769401614361),(1249,1013428127954239645),(1251,13577312602189103489072),(1257,1540287703718486098),(1259,2892057),(1261,210015244501054),(1262,1540282755446382614),(1263,6383316631413488566420),(1264,1148524020670759074),(1265,1022576859608056048777141886980),(1266,279807698323500494243930701892),(1268,28412966809682178847457288),(1270,11363577188362450542617),(1271,3383639),(1272,2810185),(1274,3383607),(1276,18740379584583234373206036),(1278,3416445),(1279,6247229765882061438279230744051718),(1280,1080990367291875392),(1281,131401304367238),(1282,10330568524683647590420),(1284,26297162157915840696205332),(1286,9408839379524223475862),(1287,232759023736076107084845989908),(1288,1396149973036736534),(1290,3383679),(1294,3121521),(1295,1387137825643929625),(1296,11363568183911840456729),(1297,1391626030229389320),(1298,106115691282594),(1299,972883632652992648),(1301,3800421139085556629524),(1302,136350247157824),(1303,279807698323392388059114111008),(1304,14020912666833674739757),(1305,633900261816965557705730359441),(1306,1724931989905735712),(1307,837764099563708551),(1311,7969682573058013659200),(1312,140754602934465),(1313,140754602877121),(1315,314463067251302467504370524185),(1317,17114259606),(1319,136355549839465),(1320,2629941),(1321,210015244632158),(1325,12282150975),(1326,210015244632126),(1331,1121512867729408024),(1332,4685981958111746293798),(1335,12654934852911161876487),(1337,11363577185613537116185),(1339,3023207),(1341,140202632265839),(1343,262470492037476332793191841836),(1345,1148550409084076185),(1347,9150670551779823460556),(1348,9150648037628500541540),(1349,1148541612990840974),(1353,3416373),(1354,18135842874288826065534996),(1355,2793781),(1356,9372026980913873535142),(1357,2924885),(1359,86321730322579),(1360,15089828501747556081668),(1361,18135842811238431282331656),(1363,118208037290131),(1364,3514709),(1365,1391659019605147668),(1366,12953510038),(1368,136354877808745),(1370,8301994186211859808392),(1371,3383655),(1372,2941285),(1374,9408924968811622957209),(1375,38387564232378275049488432),(1377,38386973832963681350492182),(1382,208914457518133),(1384,196271013724220),(1387,3121463),(1388,14499438108649850052614),(1389,262470492037476332793393225774),(1391,2398355981899552555040),(1393,9482747966750613733440),(1395,136903559659604),(1396,6247229765882061438279230744109062),(1397,7969714102104837128325),(1398,131955623329889),(1403,3449161),(1404,31435650401713008331194376),(1405,3137847),(1407,1396163717401862163),(1408,1387141674270367780),(1409,11990861078954968186946),(1412,140200551743650),(1414,11806488200064608370720),(1415,1396149973036736550),(1416,116558433886232),(1417,62870636653085369849487502),(1420,26297272838395678129823769),(1421,8892344059559316570269),(1422,1026926273861558336),(1423,1396220891536728102),(1425,8302007728900203405472),(1426,67102135271651103980306574),(1428,1540282755446382662),(1429,1711434936193818669),(1430,19647332235247982129446932),(1432,14228357217),(1433,19647258394216945212899348),(1435,4501491978483175751712),(1436,4501491978482571673632),(1437,29319919505397767626555414),(1438,28412966863738020437475350),(1439,28412966809694825110355993),(1440,31435023104301719850500104),(1441,1711434936193916973),(1443,1031444175261311109),(1444,1153027619291414685),(1448,12987016787982039588881),(1451,77380144857964065150337196),(1452,100616857993369),(1453,1153061707440677054),(1454,7748194942241286616875219410231340),(1458,3547445),(1459,1000352270494138392211066626080),(1460,99135754446456283438718999),(1461,12101573076292473503812),(1462,4169419070954329776153),(1463,1720444884228038750),(1464,140203706269883),(1467,14899962013),(1468,17114554525),(1469,2531609),(1471,1612349146651205719),(1472,34155991633139125805285393),(1473,67404108418090684514402440),(1474,104466222637213),(1476,1531332180906229780),(1477,864776896871931929),(1479,9371959419221404950654),(1480,262470492037431292398066303005),(1481,26297272838392927807021076),(1482,26297162157928486757777430),(1483,123155772080213),(1484,77077876473537962840424601),(1485,32040297616812779986280454),(1486,136903559774294),(1490,1148531716178313370),(1492,124825649627337670324174870),(1493,12282282007),(1497,19647258394216945212899336),(1498,136903425556564),(1499,140203706269879),(1500,10330415389651463372805),(1501,77379554359468629844836509),(1502,12752183431),(1503,96718234826099057001496593),(1505,136902083248192),(1506,113260906021007),(1507,136905304703076),(1508,864776894657568821),(1509,26297272838396777641328665),(1511,17114603713),(1512,140203907621009),(1513,38387564232378274579873840),(1514,38387564205356125449076774),(1518,1873554624960036872),(1519,4501514516274065408036),(1520,1387137824704405529),(1521,13577312605488242360365),(1523,869298643609600157),(1525,102767107247278954608328724),(1527,77379554359460933263442077),(1528,136901412159542),(1531,1612345298226176038),(1532,32644834507279762436161544),(1533,32039855025580842439712786),(1534,3568273057008844520987282489614878585668354080),(1537,11806353092076257058841),(1539,34156176199688194714189870),(1540,77378373722804218773110941),(1541,11438305440071300866067),(1543,8302034751047790207121),(1546,1711434936194211900),(1548,210022761750655),(1549,972865490711134341),(1552,12281438231),(1553,51177428023221085793878941840464576518),(1555,1396149973036507155),(1557,1148554809278398679),(1560,1080981565830127687),(1561,12101573076290526912520),(1564,67102135271651103778979985),(1565,4685981958660562739208),(1566,12282355862),(1567,1661885442473639944),(1569,13208364209916567396390),(1570,11363577191111229612057),(1571,100616455241791),(1572,17046683732),(1573,14429986999),(1574,1148518521837469846),(1576,38387564191836531480559636),(1577,38387564200843730533793814),(1578,6494006103054195196039),(1579,9445746381770133438626),(1580,4685968444562810036279),(1581,5172611206156221633643797888123037),(1582,136353871831094),(1583,819740898450972726),(1584,1035913683047817277),(1585,140754602934335),(1586,17114259609),(1587,15827698275141298602004),(1588,9445881505701738938530),(1590,1540282755445891091),(1591,136354408882380),(1593,311992929976338370547801489474),(1596,9408924951217557602461),(1598,122056328028307),(1599,1540287703248683030),(1602,71335183677954199131553924),(1604,1711437684973281340),(1606,1720444884831576111),(1607,9445881489759759892637),(1608,8486502191785355886726),(1609,136349710737540),(1610,1396146124343336982),(1611,13208337187768912715823),(1612,13208337187768711766095),(1613,136354543165644),(1614,77077913376038258994585776),(1615,1603343596663906372),(1617,14094852773211485651023),(1619,1441221704109482016),(1621,1261043631469527057),(1623,118210252169382),(1626,140203907596481),(1628,122105418783589787157012497),(1629,19647332235236435579551764),(1630,1148550411634614491),(1631,9408924972108614082722),(1633,1445725307562344510),(1636,702640713217089569),(1638,122408425186410819356295234),(1639,119688342092277903713206338),(1640,1004420928631717972),(1642,17114521783),(1643,13577312602189506150448),(1644,122060220317767),(1647,38385793119740276307787798),(1650,633902378027517761154865971345),(1652,7564011834922329342097),(1653,8892267488468502978700),(1654,140754603090095),(1655,6493974569610130817159),(1656,122105677222655503525879852),(1657,1144046262788169902),(1661,3800277004653611393031),(1662,11437445232199360462895),(1663,3456759802610970293228846808983953707041439748),(1664,1720444884026351671),(1665,32039670517597262464794668),(1666,1441187617906565137),(1667,9408825870374407446678),(1669,1711434935858372661),(1671,1585320401456799761),(1672,140202162569366),(1673,67102983767830900373586054),(1674,68010157747887788702957702),(1676,2398355982999265476630),(1678,1116971878934913049),(1680,1153045214162247840),(1682,69521204589642911155667092),(1683,15101255833),(1684,77077876473537963310186646),(1685,1860038328989663254),(1686,1950091627691679780),(1687,1540298698834763798),(1689,58488323989294119036182413722093928452),(1691,7969961814377993674887),(1692,1148554810352271576),(1693,9445849982155896750237),(1694,140204377366732),(1696,118757524643975),(1697,1612350795918622799),(1698,972865490711117959),(1699,140203236507823),(1700,140754602672223),(1701,486434393851076628),(1710,272378244514564324466885181462),(1712,314473646385435442613838397520),(1713,9445881505703013925021),(1714,9445881505702342918306),(1715,3800484189481279455252),(1716,1148554809076883646),(1717,12101573076290526978065),(1719,14056914439506230026321),(1720,1724935837256810504),(1722,1035927981732978822),(1724,12617964804669589348377),(1725,1013428675696337044),(1726,1387141674270367764),(1727,72845344589573134576918664),(1728,1261043631469543441),(1729,15089945617330784911409),(1732,1008890439305035872),(1737,465562772287815522189106880030079000698933),(1739,1261061223655587857),(1740,8191322748762079862938),(1741,120411020517526),(1742,136904230862944),(1743,14093884482798926438455),(1745,1153061708514443439),(1746,1261029338288168967),(1748,1153045214161772639),(1750,1914087020935282696),(1751,140202162692249),(1756,1441187619047645216),(1758,12282331286),(1760,1153061708313141438),(1762,1950091627557437460),(1763,3579060193707361017881),(1764,2924853),(1765,7859159740101682143365),(1766,68007870329103000978653317),(1767,63473212937128245080379855265155366956),(1773,8302007697010741919892),(1774,15385134050509878386741),(1775,19647332235249081641074710),(1777,16710926403),(1778,886442145340542819275419435078),(1779,140204444491929),(1781,11437553318590417354774),(1783,8892344075503913148573),(1785,1153061707440586912),(1786,1148541614467629206),(1788,1153061706366836926),(1789,93696436884977388666396697),(1790,1153045210403168337),(1791,13577312605488242237457),(1794,1000352270494138392211066683424),(1795,9445818456959444689056),(1796,1387141674538803220),(1799,314473646385412920766806753312),(1800,106115154362503),(1802,1477237858758156356),(1804,2576128490155799620174094440783916),(1805,2576145827664243226675270241337388),(1807,7139670653093635900657790280368160),(1808,1787965337627672585),(1809,9445881514498435940514),(1810,15237433991081979469849),(1812,140203907670241),(1814,93702598165046504173256710),(1815,140202632208495),(1817,13134550210374361849892),(1818,119311306506264),(1819,18135916674775919785852948),(1820,72846082459332233862955144),(1821,1148550411634352311),(1822,4686022490505305563183),(1824,1148545463832207567),(1829,140203907473601),(1831,1121515609998917656),(1832,1153058409375604949),(1833,1116979029519540358),(1835,1153061707440439407),(1838,26296350433634148407255060),(1839,140754602958911),(1840,4685981958111746375745),(1842,314473646274561299195126587417),(1846,421971238626555051005072979392653101989910),(1847,1540287703248429078),(1850,954848886466486293),(1852,119687567288493311217205314),(1854,9408911456361258516642),(1856,123709488275639),(1857,11437373172956055117849),(1858,14905541226988472623148),(1859,999917878961782916),(1861,1035949974583173326),(1862,77380661375799826956157078),(1863,13208364209916567281715),(1864,77379554359433991134437477),(1867,17614096554156082120668585983660638252),(1869,15237582624166085582910),(1870,972865490711109768),(1871,1720444884228038718),(1872,4685981958111746310192),(1874,7969952794534355206277),(1876,14647106643980540108804),(1877,25388807397082652290990086),(1879,8296352310013454361379438493581316),(1881,1531279404482338836),(1882,15237582618667923464254),(1884,846764701413228677),(1885,314467902954585432369475788848),(1886,15089733919008555704326),(1887,140203907539137),(1889,1148550411634614455),(1890,122060220711095),(1891,1860043276791988246),(1892,1657456611449176161),(1894,126457663250599),(1895,1711434935388610605),(1896,12618036868861837647879),(1897,1022571721747150195295640870967),(1900,14093884496544365289527),(1901,58337201673477412225163406),(1902,1148554807130701919),(1904,141574580437472461531079393264546506604569),(1905,4169419070954329546769),(1906,1720444882952609847),(1907,9445818456959444295825),(1908,208914457567291),(1909,227056332455986),(1913,1783483732259881026),(1914,1013431976379195590),(1915,8191340761509778399374),(1916,8855365009064546492550),(1917,1153061707239137463),(1922,7181353014),(1924,122060287959223),(1926,7121298999746992775313),(1927,1153054008711331997),(1929,106113677393948),(1931,8486502191234995634310),(1932,487305286921910432753254946152024539496514),(1936,123159530668116),(1937,4685909891718998056985),(1938,210022760964190),(1943,435612606965043340591911241923478046261254),(1946,1540278906819895303),(1951,10330320810210863775751),(1952,8892267504963593543837),(1953,88520954478620),(1954,88520953921552),(1955,972895727750684808),(1956,1391667815899611156),(1958,17114259479),(1961,6494042131851214160008),(1963,8264848494286016135264),(1965,783720904035377307),(1966,1013398437112578076),(1967,1148541614937350327),(1968,105015642783906),(1970,6247261965319256811479373325680646),(1972,2576128491667288936085707815362606),(1976,12101532533448654258181),(1977,8707800064226497896581),(1980,4169428086949878964241),(1982,1008906931979452512),(1983,15089819494548301324294),(1984,32039855016569794759639046),(1985,13245271212161739063376),(1987,4685981958111746515009),(1988,13208440776058035019863),(1989,572019281996030039),(1990,46246947236024010383204373),(1992,8195039380925048233420940357673013),(1994,549700692219197857197966205078),(1995,2150158270771006118240176891420676),(1998,7674638256168252833927),(2000,32039670517597262129045510),(2003,31435650401707508222795784),(2005,8302034751047588905101),(2006,15385071003414905258044),(2007,4169459612148075888700),(2008,16644276309),(2013,136351724003460),(2016,131955623690352),(2017,8412404431376664789092),(2018,16644735132),(2022,8191210155471317213326),(2024,594281345004011761899538546821),(2026,1148554809076883639),(2028,15200626083974682779665),(2029,4685864854624353656887),(2031,945897415875457571913424764975),(2035,7047503000858461921428),(2036,6936754982421794078865),(2038,1153045214363582624),(2039,96718751551107551914565649),(2042,140754602909886),(2045,15053020599039849775170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5aa483c0ef0b9d 0x34dc483490980f2 0x306c099816b02ce 0x243e07985ce920f) (w 0x173a489c37d0765 0x173a097c12f024a 0x12ca48fc1290246 0xadc12543d787ae)) (q (w 0x285448888109247 0x193c51f4911956e 0x23ee75288fa9267 0x19cc11087e512f9) (w 0x1dc40b81250642 0x16fc1f3805d0c9e 0x3d5a3f2c003133e 0x24f60b3816b0c9e))) (q (q (w 0x4a46c48f570055 0x145444d8f43127a 0x1c2015c67312fa 0x86c4aac2551aea) (w 0x4ac0948d8912af 0x574024899d10d2 0x25f4001899f021a 0x9520aec02b09ca)) (q (w 0x17a4afc1c505aa 0x2ae464f496b9556 0x19c44ce83cb17ee 0x8f4327895f134a) (w 0x25f4001899f0442 0x25e612f802b09ca 0x26560e282d50499 0x2ca44e3850718e5)))) (q (q (q (w 0x1e1c4f7880d0a26 0xb04243840f0efe 0x256c02e807910aa 0x267c2e083e71342) (w 0x25f401389430006 0x3de24d6c02b09ca 0x267442a89c78796 0x1c4125886905a6)) (q (w 0x25e44ca89a5135a 0xc4cf86971496 0x13944be80271286 0x2e5a4e5c15d0056) (w 0x26544d284270d4e 0x267c465892b12f2 0x97c01389430006 0x13944be89cb1352))) (q (q (w 0x17045ea46a78056 0x257c3f28d9c92f3 0x13141ae8979134a 0x26a435383210442) (w 0xc4cf83e71396 0xd9407544c582ba 0xcfc47387ee8d4f 0x19c44ce890b17ee)) (q (w 0x24ac001899f1342 0x250c465822116b2 0x26723f2c4c5004e 0x3e34434805f1e92) (w 0x239e013894300e2 0xc4cf84271359 0x26a24cac0271286 0xb2c75d80a51612))))) (q (q (q (q (w 0x26940e2824d056e 0x1e440b8175132a 0x145444d88e70c9e 0xc4cf88cb12b6) (w 0x25f424f80271286 0x13140ae802b09ca 0x24aa052c90b0fca 0x13143f280a50646)) (q (w 0x24aa052c15d1196 0x372471944c58642 0x267417d85710b7e 0x1a6410a833f05d6) (w 0x28dc2e747e5840e 0x6cc0db817502ee 0x2c2407589a8902f 0x2ca428d881706ba))) (q (q (w 0x226c7a1874713de 0xcfc175851505f6 0x5144d088cb12b6 0x267c1f380271286) (w 0x10c463940eb8006 0x1a0c3428409105e 0x2adc40887871652 0x1f643f0830f13de)) (q (w 0x1241e58e3305c6 0x8644ce85710b7e 0x26844ad87e501d6 0x267c1f380271286) (w 0x13944be849f0006 0x294103815d0056 0x3e346b3899c81d7 0x2d6434c82150433)))) (q (q (q (w 0x3ac49584c50482 0x267c46580a5040e 0x13944be849f0006 0x862052c15d0056) (w 0x267c10382170436 0x13944be849f0006 0x29403b815d0056 0x144c283859881d7)) (q (w 0x39842f78401085a 0x15c41f389a112b6 0x2d620aec3cb0b7e 0x5746ce421992be) (w 0x267c4658219134a 0x25f401389430006 0x29403b802b09ca 0x5744ce421981d6))) (q (q (w 0x25540e28869134a 0x1403b80eb0432 0xac272897d014a 0x9c4a18003133e) (w 0x29630783128057 0x269a075c21b00e1 0x12e400d402b8056 0xce4704415d8462)) (q (w 0x12fc22784bc8433 0x47e21b811e8483 0x214187c06f19dd 0x1e6461c85cf05a6) (w 0x288c181440983aa 0x166646f8e20898b 0x2b442fc82090b09 0x92a2c2c3450bf2)))))) (q (q (q (q (q (w 0x8b422b4787840e 0x542e744578972 0x1982005c00b0022 0x462ea85ff05aa) (w 0x5629c86371921 0x523f0c2150495 0x135477a86b108ca 0xb5c1d940158a72)) (q (w 0x31b402284c088cb 0xfec5ad860a808b 0x1d44246800a87f7 0x32f425c82df193a) (w 0xd6c31c48118c4a 0x348231cc3b10cba 0x261232ec4d503ca 0x135469041f783ee))) (q (q (w 0x193c03b82a4905f 0xa0c14482549197 0xc84109880a8507 0xae015898c8513) (w 0x236a405cd830831 0x1d405d48db86ba 0x19242e7847100fe 0x34a430682b3027a)) (q (w 0x6ec1ae83990d66 0x1c943fb40bb8a96 0x15045cc420f841e 0x21c04c860a8fef) (w 0x182a04ccf9d017e 0x26604c8495091e 0x3a5a305c5391a51 0xe742fb829f0c22)))) (q (q (q (w 0xa7e160847f1bfe 0x17ea23fc1df0fed 0x3fd4005420f841e 0x2a2fdc6bb115a) (w 0xbc419447f7813a 0x1c4c37c81710d0e 0x173a0b8c2c50e7e 0x260098009001e)) (q (w 0x3e1ae8e571da5 0x2baa009c5ff1909 0x3d943ea432983d2 0x305434281468d0f) (w 0xd7c19f81950bde 0x141c3498146832b 0xe160f58384828f 0x2eea37cc2d71e19))) (q (q (w 0x1c4e0f883b3015e 0x21e2456c2211245 0x8c4133402b8056 0x239e0f483aa91bf) (w 0x248e0b681231195 0x75404282d30181 0xb2c116801a92ab 0x4f402d495f8972)) (q (w 0x16e1fb823300de 0x1b62030c3e900c1 0xad24c2c72b1816 0x8b41c8809b0592) (w 0x79c67443918c62 0x1bc03a87f28c63 0x6340ba82a4932b 0x35fc043806f00ea))))) (q (q (q (q (w 0x388420642a585c2 0x244e35e8912935b 0x524e5c62b1d99 0x1aec417888b0332) (w 0x119c76240158b42 0x20be34f81d50333 0x1d5a318c0fd0c61 0xcfc5e441018202)) (q (w 0x35fc3fb80be8eaf 0x1e417080bf83aa 0x2fc248800a8fef 0x58a05fc2e11afe) (w 0x13c439b49d59196 0x11042a48b2493b3 0x75409f8491013a 0x2c2440b45498012))) (q (q (w 0x279e004807f010a 0x232c4f5c1d31e8d 0x1e44f549f3858e 0x1dd45b2833a93d7) (w 0x27ee0ea80be93ef 0x32ac0ac885f00ba 0x11cc30d8562940f 0x1c2c79f461b8a4a)) (q (w 0x32ec177876f0242 0x217a090cb2d073e 0x1fde23884850fee 0x3c1430d87050241) (w 0x1c1633889aa8243 0x146c15b882f10bd 0x72c458808b043e 0x22e00489bd0c1e)))) (q (q (q (w 0x214443a8e4f13d5 0x87e25a81cd0396 0xbb4710880b0be5 0x5aa2f9c78f05de) (w 0x36bc442482f9e8a 0x2dec50348b19312 0x7541a949eb80be 0x4345a0805d117a)) (q (w 0x152c002808d1e2e 0x2b7c469878686a7 0xe26004835d0712 0x1acc32686510035) (w 0x16402683890d5e 0xd4c3b18d111e2e 0x111c23983e5103e 0x16fc25086d90f1e))) (q (q (w 0x25cc4e286771366 0x27ac06a854b19f6 0x24dc17589bd16f2 0x2624282850f0396) (w 0x142c28888b1114e 0x2edc4e582668037 0x27442a58ec50a96 0x1b9a00dc9d10036)) (q (w 0x2b7c103824d0442 0x10a202cc1cb05d6 0xe5449b805906ba 0x234c46f84b90aa2) (w 0x6c312854b16e2 0x2428589d11162 0x4b40e98d248037 0x12d44428e3501fa))))))) (q (q (q (q (q (q (w 0x186c0718f9680b3 0xcfc1b2828704b6 0x296c02a42678396 0x4fc02c851b06a7) (w 0x16fc6d285a28713 0x2adc38586d90ae2 0x1dac3b7878f0a7a 0x2cdc13880e301aa)) (q (w 0x3d840908c030c36 0x72c341833f06ba 0xf8418f800904ce 0x24dc09f838909a6) (w 0x12d44de805904ce 0x16631d8973138a 0x366c17b8aa70b9d 0x3f409688bf08c6))) (q (q (w 0x99e25a88851c6a 0x96c02a80e31235 0x72c19f8365050e 0x11c46238562850f) (w 0x18043a886610c1a 0xe2609f851b18de 0x2bdc205857d081d 0xd746018b370ede)) (q (w 0x1d442f8485195e 0x173c10987d100ba 0xe2426984cd07c2 0xc8c33b82d51366) (w 0x24dc1188799027e 0x12e413381cb050e 0xcfc4b989c500b2 0x1a5c36680090d06)))) (q (q (q (w 0x143c2a883950036 0x262428888a70a0a 0x79c4b3401b8a16 0x20142c3885f00f2) (w 0x26cc52785ef0066 0x221471a80fd0cee 0x1664e6833f096a 0x155c32184551015)) (q (w 0x1f2c2f78acd19ae 0x26cc52789fd1012 0x19dc3b687710ee6 0x2714357835d1b72) (w 0x72c4e6848312e6 0x32ba0f3c54b00b2 0x17bc47a42678462 0x99c1ae8b370713))) (q (q (w 0xd84292880a84cf 0x2ac404589191c1e 0xa1c49b8267137a 0x72c0f389d10d06) (w 0x25cc4e2848300b2 0x1b444e68989067e 0x143c28288a70036 0x15441ca850b0a22)) (q (w 0xafc01089708037 0x33f4580805f06be 0x1d745b28c03074a 0x166175833f0eea) (w 0x14bc64c85711769 0x260c3e787ef0aae 0x22e2e0848312a6 0x1641cf88db10e9))))) (q (q (q (q (w 0x3354374808b0eea 0xcfc00184b51316 0x260c3a285050a1e 0x142c4c3821f12a6) (w 0x22e00d86731662 0x1d1404582111769 0x142c4c389531306 0x2572045c01b0ce6)) (q (w 0x27d44b68cff0e2a 0x1dac08780210446 0x346456f86e7165a 0x318c19f82eb1b72) (w 0x1ba4668858304e2 0x254c4c1850519aa 0x262c35a8b31043e 0x2428585110ce6))) (q (q (w 0x43c7278d38821f 0x12d433987451316 0x142c00d808b038a 0x102c2df83d48117) (w 0x1b6457b83eb081e 0x38c06a876f1c42 0x1dec52d81211806 0x4fc1a98553199e)) (q (w 0xcfc25a8287124e 0x254c4c185050a1e 0x393c4f9410f8a16 0x1d1410f810f10ea) (w 0x12d404586731662 0x173a00dc50b0036 0x137c483408b82ea 0x124c153410f8266)))) (q (q (q (w 0x14dc36085310016 0x19cc4be812189b6 0x249c4758f088267 0x79e26d84b5084e) (w 0x14e42b2854707f1 0x79c4c5821f8d6e 0x1d144c3897d09b6 0x4ce00d81330ce6)) (q (w 0xcb20f3c90d11a9 0x10fc1ed82dd0212 0x125c0438ceb088a 0x15240ea800b0bfa) (w 0x21c0d6831e8213 0x424005800d092e 0x15240ea813f0006 0x150c0cc869e8213))) (q (q (w 0x36f20ccc00903aa 0x125c03a83c11e82 0x66400580bf0212 0xc17081d50a92) (w 0x83a084c13f038a 0x1dcc19d8199879a 0x27f43d18961035b 0x2a8c384870f1526)) (q (w 0x2154039806911aa 0xcfc25383950212 0x21e43378003133e 0x4263418697134a) (w 0xd94107c3110e8d 0x12d4084892b00be 0x141c337895b1342 0xddc0aa41098a26)))))) (q (q (q (q (q (w 0x119c3f2804b00ba 0x1c3c43c8003133e 0x8f4337805f0e9e 0x7540428267861e) (w 0x24ac16a81c50006 0xa1c46a8854850f 0x24ac02f874f0e1e 0x152c2c18da319aa)) (q (w 0x2435a88790cde 0x4264d281091352 0x1b945e98475180d 0x1a246ce42878c1e) (w 0x267c213892b027e 0x26c0c242a78006 0x2834196826f1612 0x99a16ec00903aa))) (q (q (w 0x97c0ea892b0006 0xe544f382dd05a6 0x1e92133c1d50a96 0x4dc09e899512ae) (w 0x2db44ce886904ce 0x1db417488550006 0x3354495805f1526 0x19bc31d82a71352)) (q (w 0x4cc084833f10f2 0x4b449e41098036 0x6c08484df03a6 0x4b6661839e8213) (w 0x99e24784950015 0xa9e26d853b1e11 0x83e1b2820f13d9 0xcfc4e08883126a)))) (q (q (q (w 0x79c42443538196 0x21b429882670b82 0x12d41a9860f084e 0x136c29d85670242) (w 0xa4a0f3c1d9054e 0x21f44dd892f01ce 0x48400182a703ce 0x21842988b8e83cf)) (q (w 0x27b4549876d05d2 0x221c15385671272 0x230429d81d9139e 0x48609084db067e) (w 0x48210fc4db043d 0x12a402f412183ce 0x20ec4198b651bba 0xa4e74e85ce83cf))) (q (q (w 0x5b409880f90f49 0x7ac16388cb02d6 0x144c08484db0242 0x42600d81330a0e) (w 0x25fa090c4db076d 0x249c09f86710d12 0x261c10f898b01b2 0x225c43a81bf0242)) (q (w 0x19cc3a2898312fa 0x4ce26d8c2a8263 0x4fc33886891139 0x48445284271122) (w 0x4cc28a889f1152 0xc00d8131172e 0x81423c41318212 0x249c213898a843f))))) (q (q (q (q (w 0x87c339874502d2 0x14aa10fc3d30266 0x15c41cb80071a86 0x228445488a5113a) (w 0x14542838513113e 0x4cc1028671067e 0x5140fe821f172e 0x12d400181090262)) (q (w 0xff440f40078036 0x163c4e18493091a 0x6c4d3898909aa 0x2ddc17b4109800e) (w 0x26f411c853b1d0e 0x269c4c484d50212 0x42600480070036 0x71c16083890335))) (q (q (w 0x2734365866910be 0x22141ca86970212 0x6c4d3898909aa 0x2de42ed4109800e) (w 0xba442f8c0f0263 0x26cc52780330eda 0x5448b89cd0cee 0x4244e885390c6e)) (q (w 0x269c4c484d5067e 0xce00388850036 0x255423381391329 0x426004869f05a6) (w 0x118404c807f0b9d 0x2a04cc99503de 0x176c04c80c1010e 0x173a04cc99503de)))) (q (q (q (w 0x25543ff813980de 0x242a4869f001a 0x15c40f38768801b 0x144c283819706ca) (w 0x126400641978d06 0x6b2006c1d90a76 0x2a4c4fe85eb1372 0x235455187090e1e)) (q (w 0x39c42f88bd038e 0x65c49b419b867e 0x271425a89bd001a 0x6c4d3819b12e6) (w 0x221401986830c76 0x112c0b0400d800e 0x1e04419840b0d42 0x2a220cbc33f0bd6))) (q (q (w 0x18340cb83c50796 0x6441ae828d0cb6 0x173c1f08175195e 0x214269802900ba) (w 0x1a7c11889550ffe 0x14ec4b989c5027e 0x12e41708499014e 0x7640cd800d00b6)) (q (w 0x1a0c31d801b134e 0x2400388850066 0x341078936801b 0x25cc4e2801b096a) (w 0x144c283833f110a 0x176a006c0070066 0x100c014c85f123a 0x269c29d81d90ad6)))))))) (q (q (q (q (q (q (q (w 0x221401980e70036 0x3436589cd067e 0x3634b8395000e 0x93c35d846d0015) (w 0x2ec71b419783b2 0xd74305810d026e 0x176c08489371562 0x217c0ec8539123a)) (q (w 0x2ee19f89cd0806 0x279c16e84671be9 0xc541ce810d056e 0x27d4404876d0176) (w 0x31143a3874d1526 0x176c084893705d6 0x39c1ca840310be 0xcfc4e681d9110a))) (q (q (w 0x2ee29c891d032e 0x42608684c70ba5 0x5d41108b1f0365 0xb4c10a8099049a) (w 0x1d1c4fa810905ba 0x237c49b82eb188a 0x39042b3800b010e 0x100c42f85c90bb6)) (q (w 0xcfc07383950176 0x27340ec8b6d1366 0x221429c891d032e 0x269c00689d10066) (w 0x269c693801b000e 0x24da006c01b000e 0x3644c480339d02 0x271400d89a70a2a)))) (q (q (q (w 0x1b4003800d114e 0x274405dc007001a 0x229c28a8989002a 0x1c00d89a7001a) (w 0x74031881c802b 0xafc15d814f16ca 0x2ce4384882d0e92 0x17bc14a85e70d2a)) (q (w 0x43433b89b3149e 0x274428a89891116 0x37c00a89cd0176 0x6c4d3888500da) (w 0x229c19e8973138a 0x2422006c007001a 0x349c006401583e6 0x1e00d8007134e))) (q (q (w 0x19cc44b88e3127d 0x3c82006c009000e 0x36006817f0ce6 0x1c006826501c1) (w 0x6e070893e801b 0x7600488e31661 0x25f428a88e31135 0x3426b801b003a)) (q (w 0x1c22006c009000e 0x3d4a00ec1590f46 0x183c21a40bb8592 0x6e339801a8213) (w 0x75c27d4137800e 0x66e004837b027e 0x1fe20d6c50b1301 0x15b442882b703da))))) (q (q (q (q (w 0x1a5c0018b510b82 0x20dc41c88090f96 0x6b4598850b16de 0x79e5888aed0006) (w 0x1fe415582291f29 0x79c28d813f03ae 0xaa20f3c0091662 0x1be4126825500de)) (q (w 0x27b45398333040e 0xb0c2b641f385ae 0x1c8c39f8b510b82 0x260c34b80030aea) (w 0x20dc404883b16ca 0x27f459588390f96 0x83e3418b6f1066 0x260c107821112fd))) (q (q (w 0x2bb4341850b1c7a 0x1ba40658003035a 0xd1453f420f9622 0x174210fcd7d0432) (w 0x28544048d0117c6 0x3af410f87470e9a 0xbac30785c119f6 0x1a0c71e85550aa6)) (q (w 0x149428f850f0832 0x83c2858983051b 0x2c440f380cb0dd2 0x79e0018aed035a) (w 0x116416180a9081d 0x29fc39e847507ca 0x20dc30782870dee 0x17045b7883515ee)))) (q (q (q (w 0x2cac13a88228153 0x864054420f8bee 0x2dbc41d8b65041e 0x2a62e086830c1e) (w 0x21543ea8069187d 0x226c4f681f30d26 0x11d42e0892b0a2a 0x21ca0f9c99f07ca)) (q (w 0x2024680840f00d2 0x1d1c3a68a150f0a 0x14ac23a83e503e6 0x12d443485c10152) (w 0x141c307895b1342 0xc4cf8e3d0a26 0x2a20f9c6831256 0x2192054c6831c7a))) (q (q (w 0x2a4227844b1f06 0x16140be833914fe 0x26742b885bd0bde 0x312c4958e3d03e6) (w 0x183c34185070a26 0x267c4be866f134a 0x79c4d0895b10f2 0x1c00681370ce6)) (q (w 0x142c4c5400d8006 0x246688d62826f 0x1ae428581371662 0x1c00d8673026e) (w 0x90c521401b801a 0x3400d89431352 0x8c1ea400d800e 0x25b43ef882c8037)))))) (q (q (q (q (q (w 0x133c250827f03f2 0x19dc4d98a4f0bde 0x1a0c28282eb051a 0x14942aa8553139a) (w 0x143c666872d199e 0x142c4c489c512e6 0x4de0cd89368047 0x229c003894f0046)) (q (w 0x22d44ed40238a22 0x27f450a8b2b14a6 0x66e34187c50f86 0x79e28586771311) (w 0x208415a8a151e49 0xdfc644809b045a 0x16c2e3833317ce 0x26f20f9c00905ae))) (q (q (w 0x79c4d981f30422 0x253c0cd8b5110be 0x143c4b989c5000e 0x229c28589890a0a) (w 0x8c09b89cd0a22 0x14444538007129e 0x344d388850d92 0x2478740238d2e)) (q (w 0x27e41a28e18826f 0x153c73641e79c6e 0x1c1c54989fd13ea 0x35471081570e12) (w 0x1a0c250896d03ce 0x19dc4d981f385d6 0x333c0eb87f9126e 0x1c4a785550a4a)))) (q (q (q (w 0x14142878973138a 0x1444453850b1312 0x11cc51a89ae841f 0x1c3c4b481e68423) (w 0x1e3c75e821f0e9e 0x33ec71e82110832 0x1e3a10fc2eb0d06 0x25b40ab41f383e6)) (q (w 0x439a82439c42 0x285411f854f1dca 0x1f0c3888b6513fa 0x11cc2ab87cf0f8a) (w 0x1a0c250821f03e6 0x1d4311421f85d6 0x240eb8dcb00fe 0x1bb42ec818c84eb))) (q (q (w 0x240eb80f702ea 0x28946378ef6850f 0x1bc131834b017e 0x1d8c14385cf012a) (w 0x87c0e4885f04ea 0x27140eb86771366 0x1fe210fc00912e6 0x22f47d3428783ae)) (q (w 0x7b47f4428d90be 0xa1c49b429586aa 0xb7c4d38989043e 0x1c4a782df041e) (w 0x144445385050a1e 0x23c2107c9a70a16 0x240eb8497010e 0x22141078022843f))))) (q (q (q (q (w 0xc1c4764023801a 0x14bc22a844f149e 0x25cc4e284b504ea 0x1f22107c677139a) (w 0x83c42f81c914f6 0x27442a5838304ea 0x19dc52789cd0906 0x143c4428007129e)) (q (w 0x26cc2f780230a0a 0x14444538677139a 0x344d3850b1312 0x173c02984d2841f) (w 0xe0c20381d70ec6 0x8c4e8820f0a96 0x253c4d38511114e 0x22f2029c00d000e))) (q (q (w 0x14a107c05d0696 0x253c01189d11d7e 0xca006c00d000e 0x19dc4d985ef09fa) (w 0x14544c48683110a 0x8e4e6800d114e 0x27f45188acd04b9 0x190c407880516ca)) (q (w 0x1ecc28c86150f6a 0xbdc74340338bde 0x13cc6b089bd0472 0x14e00484d509e2) (w 0x41c3528b230995 0x10bc74384d50ace 0x24dc13f80530066 0x25cc4e285511d02)))) (q (q (q (w 0x11c4253817f0d06 0x17bc0f884d50ace 0x244e68007129e 0x14ec33b89b3149e) (w 0x1d343c288ec8067 0xdfc4f688cf00a7 0x2475c833317ce 0x2d9439282788473)) (q (w 0xce41a2880f0e6a 0x39c341817d0c86 0x27b42ed805284f3 0x9e42f686931ee6) (w 0x8e40bc8ef9168e 0x2a4295844707ca 0x27142a8860f1c7a 0x7c44e6868312e6))) (q (q (w 0x253c289850701ce 0x14e00c80050aea 0x79c0e880690f2d 0x16d44b6871f0442) (w 0x111c1f98ef30832 0xbac289850701ce 0xd1470d8278854f 0x17b40be827f0672)) (q (w 0x8e40bc8b470b1a 0x172415382ad07c2 0x6410d8053137a 0x25cc4e28551096a) (w 0x7c40bf89cd0d06 0x26240738007129e 0x14e4e880330aea 0x201c1e68af71c29))))))) (q (q (q (q (q (q (w 0x21ca11cc64304f2 0x202468088ed014e 0x1d1c3a68a150f0a 0xf9411c869313da) (w 0x183c71e80a90a56 0x39c3418973138a 0x134a053c5130a0e 0xa54689423987e6)) (q (w 0x173c0ba827991ba 0x8e611c82ad07ee 0x1d8c05389bd0b92 0x27342a884b500a6) (w 0x2624003894f03e2 0x244e880330aea 0x6cc00c808a80a7 0x79c02d810d12da))) (q (q (w 0x1c7c05481d1137a 0x3bcc20c852b0346 0x11c4243847510be 0x27142a884b500a6) (w 0x7c40bf89cd12e6 0x2624289850701ce 0x1c4a789d10066 0x8a47ad40538012)) (q (w 0xa1c09f8d990556 0x253c0f88053126e 0xbca029c009000e 0x22e20f849d168e) (w 0x1d40bc86230321 0x7c404585db00fe 0xeaa045c0090436 0x28941378333015e)))) (q (q (q (w 0x3dcc2f6860302fa 0x5dc0bc8ef9168e 0x131c13c8009000a 0xa9c156808b0ace) (w 0x1a0c4b989c50aa2 0xcc4c480e702fe 0x7c455885bb13a2 0x14c4e68007129e)) (q (w 0x22e0048019000a 0x24dc04587630471 0x7c44e68ab11896 0x14c2dd8007129e) (w 0x3444289d10046 0x7cc49b40538012 0x1c7c16b81d1050e 0x19d46b5841910be))) (q (q (w 0x293c1e5828b0f02 0x5fc4b989c5129e 0x27344d985ef1312 0x262428985070aa2) (w 0x8c0198053000e 0x14ec006888513a2 0x241734023801a 0x253c5e780228067)) (q (w 0x2f2011c00d000e 0x159c0d1856111ca 0x14e00482cd03e2 0x2622045c6171c35) (w 0x1b1c45385150cba 0x8c003894f001a 0x2a60048b1a814f 0xf2c2df87a317b9))))) (q (q (q (q (w 0x1b1c5a480a68323 0x1c4a782df001a 0x3a2a011c0090046 0xc46b856508b6) (w 0x8a41b940a789b6 0x29a0d9c0091812 0x3401186c50a76 0x325c6b781f8814f)) (q (w 0xf7c33a89e50fce 0x2c742b885ef0516 0x25245008671128a 0x251c4a6860f1276) (w 0x4cc4a886830006 0x19cc49f85130a0e 0x340118007014e 0x2c249830c814f))) (q (q (w 0x29c29b86c10a62 0x36006802309b6 0x5b40b381271195 0x3f40f48023801a) (w 0x14444c488a71c6a 0x51425a89a70a16 0x29e003894f001a 0x13743fa88f9121d)) (q (w 0x394c451869c824f 0x262428a88a701f2 0x7d426e8023024e 0x1c4a7800d014e) (w 0x250c2868bc28047 0x1c0068023004e 0x29c4f98892814f 0x8c013800709be)))) (q (q (q (w 0x24443ec40a7801a 0x43c49085ad05d6 0x145434188931eba 0x251449f85bd0ae2) (w 0x8143388673129a 0x25440a288d109be 0x8c05380270266 0xb2003c007001a)) (q (w 0x1cd2006c0091eb6 0xb32011c339068a 0xb60048edb016e 0x2782053c6bf1481) (w 0x2413740b78012 0x49e0048a24821f 0xd3a099c0091691 0x245f341e78012))) (q (q (w 0x7e60048c5683e7 0x256211cc00918d1 0x24672426f8012 0xa1e0048cbe84f3) (w 0x2fba14ac009055d 0x2473e42a78012 0xab60048f608553 0x3e52157c0090d1d)) (q (w 0x2419142c38012 0xb360048c5a858f 0x107216ec0091871 0x2421142e78012) (w 0x78600481e085e7 0x3592186c0091611 0x2431143238012 0xd3e00485d68697)))))) (q (q (q (q (q (w 0xdfa1a9c0090bb1 0x240d143558012 0xdce00488e28347 0x1bba1bbc0090991) (w 0x24711437f8012 0x30e00480c28713 0x15a1dbc009102d 0x2420440578012)) (q (w 0xf4e00487128783 0x31321edc00911a5 0x1b1c0fb40098012 0xf7e07988ca83ef) (w 0x8f21f0c2310641 0xfae12682550c9e 0x232a1d7c127075d 0x3be0b5816701de))) (q (q (w 0x5ae1db822911cd 0x118424d8285096d 0x394c16989e712aa 0x75c11483ae850b) (w 0x20245f143af8266 0xfde339898087e7 0x6cc1e943f98006 0x5a449341b383e2)) (q (w 0x184c11a887c82d3 0x95211ac365084e 0x23da126c24d0f9a 0xad430686d51042) (w 0xccc0f9822d0136 0x75c42f82d70762 0x19f40cd835d16a2 0x148c4e28973022e)))) (q (q (q (w 0x3e2c4de850b1312 0x26e4e680071332 0x240442f87c316a1 0x229c04d893705e6) (w 0x1b24282850f0a22 0x15447c58523137a 0x1c4cc89d1139a 0x18243d9409b910a)) (q (w 0x14a43a3877f143e 0xf9c3908ba909e6 0x25cc4de8ab10c1e 0x266408b82eb138a) (w 0x114c70c419b800e 0x13f42ae87470bee 0x37c2848517143e 0xad61a382eb0d06))) (q (q (w 0xbce1d7835507a5 0x278a1fec91d103d 0x32240be882101c6 0x19f41ae83b10666) (w 0x5f62f781170d06 0x1e043ed88671f59 0x217c45e8c331702 0x17bc0038999022e)) (q (w 0x153c0308b9a880f 0xda441087470efe 0x13d433e89e3167a 0xf3c13f87b30a4e) (w 0x217c20384870866 0xad408b82eb0d06 0x25cc4e280071332 0x30ec2f7819b0b1e))))) (q (q (q (q (w 0x1860038999117a 0x146c2b5849507f9 0x27344cc80d702fa 0x3bda0bec2d7000e) (w 0x1bb42e38099012a 0x6240f0427f939a 0x157c0d1827f00a6 0x18416b817d0ab2)) (q (w 0x163c33b89b3149e 0x229c27684a70336 0x274404d89a7056a 0x1c4cc8885139a) (w 0x373a029c973138a 0x20e43a7854f0116 0xdac1b48c671056 0x26243a080e70a26))) (q (q (w 0x27344e289730cee 0x45c17589d10d06 0x1e320bec0071332 0x26440f80f702ea) (w 0xb5c197891d01ef 0xad445384a700c2 0x1c4cc89cd134e 0x293c4d98973138a)) (q (w 0x20cc415874a80c3 0xa2c6338675100a 0x39c1e585130a0e 0x293c2f780611312) (w 0x28b4029817d1366 0x26644e28973022e 0x1a0c4e68885000e 0x14e4e8894f0136)))) (q (q (q (w 0x1861f3860f0405 0x2f84177801b1359 0x145c3c7877b143e 0x97c31980568037) (w 0x17241188a990b62 0x99c0bc81e080af 0xb5c28a8567114e 0x23b41bd898909da)) (q (w 0x18428d877f0cee 0x26f455883e70e42 0x2214003899900ae 0x27344e8809b134e) (w 0x2b347ef827c80af 0x1f644018837182a 0x13cc29487eb1042 0x1c847c4857100c2))) (q (q (w 0xc720bec5ef0d06 0x5420cdc23106f6 0x54642f88bd037a 0x293c0be819b1379) (w 0x24dc51680571366 0x27144b9809b00a6 0x253c4cc89d1139a 0xc1c3044053800e)) (q (w 0x3ae202bc4370862 0xb0c0878fbb02ee 0xdec0f983ab0452 0xfb429488808137) (w 0x68e0bb810e8337 0x6fc06f85f3143d 0x76437541e1867e 0x13cc0f088a70f66))))))))) (q (q (q (q (q (q (q (q (w 0x1c844d380570a36 0x183c0528f8b07ce 0x27144b989bd1562 0x22140038999067e) (w 0x7845288b6680af 0x7863af87b3037e 0x34ec3ba82e90051 0x145c68588a7105a)) (q (w 0x269c0f0842f086e 0x27144b984f30a46 0xe543658683139a 0x1c4cc89d1067e) (w 0x322448088208053 0x24dc4e686771366 0x262401489d11086 0x22140038999067e))) (q (q (w 0x14c1ca86cb00ae 0x326a014c9cd13a2 0x229c42f8a330cae 0x14542768403134e) (w 0xa425380e70a16 0x1c19f83950d96 0xa64e68053110a 0x12ec01f866d15d1)) (q (w 0xf8c23a84590982 0x3054003899912e6 0x20dc4fe87ab1686 0xc4c5298833106a) (w 0x1a0c01486150a52 0x27144b98053067e 0x26644e889cd110a 0xfa45a04029800e)))) (q (q (q (w 0x106406a8ebd1c42 0x15542408e791cba 0x1aba01fc1170906 0xdc42240538d7e) (w 0x397420c85bb1d7a 0x25cc2aa8481007e 0x266408b89cd138a 0x14c4d34057800e)) (q (w 0x3a0c110835d00ae 0x45c17589bd062e 0x146c0038999126e 0x15e05389a680a7) (w 0x15fc73c40a78a36 0x35405381e18aaa 0x1d6c549870f1afa 0x27144b980530eaa))) (q (q (w 0x1c4cc8937022e 0x14c287805680a7 0x10ac02240538a36 0x27bc21088090e1e) (w 0x1d1c3a6874f13ea 0x11608b8d7d0aba 0xfa448a89f116d5 0x12040a6873080af)) (q (w 0xf1402b8ebd0832 0x45c02280d10966 0x19dc52740578906 0x154427780570407) (w 0x24dc4e689c512e6 0x15e0038999110a 0x37c02284711035 0x1c4cc893712e6))))) (q (q (q (q (w 0x1145378ebc84fb 0xf8c23a87b70982 0x25cc13e87b30a32 0x266449b8117138a) (w 0x80c022c9a7000e 0x129c01489cd00ae 0x34ba02bc94f110a 0x20843ad86950f5e)) (q (w 0xfec1ae8e251d06 0x10dc28789a70d7e 0xa40298057085e 0x24dc08b89bd129e) (w 0x14e0038999110a 0x15e08b82eb0191 0x1d6c387800103c1 0x45c287855500ae))) (q (q (w 0x253a000c3450672 0x27144b98001014e 0x221401486971332 0x60298007126e) (w 0x1c3c3d782ff0b5d 0x29e3aa875b1526 0xbac287805780ae 0x15a064c345022e)) (q (w 0xfea02bc11705d6 0x1afc02b842f0706 0xd1400080c9134e 0x27144b9893700a6) (w 0x253c01486971332 0x64de8885000e 0x44a788e90051 0x305447a4001937a)))) (q (q (q (w 0xadc2e1864480a7 0x8c1d884250402 0x14c19983390d26 0x3a0c595835d0532) (w 0x1d744fe87931012 0x12f43d887a90f5a 0x24dc1758117167a 0x27340038999138a)) (q (w 0xcc0f886bf0d2e 0x13cc27a89a7114e 0x105c28285090d0a 0xa4442894f0002) (w 0x8e5e789a68003 0x26f44a780010fda 0x18bc35940018052 0x14e08688128067))) (q (q (w 0x14742878adb007d 0x27144b9803f8a42 0x26641f383050446 0xd6a02bc5c1000e) (w 0xec4476830f0312 0x2bc3bf80cd0286 0x18d45d48a8b036a 0x37046fc860d0566)) (q (w 0x163c51683831036 0x45c4e685c107ce 0x26640008885126e 0xa44d386bf000e) (w 0x24dc02b851b129e 0x15e44289cd0002 0x76c207814d0085 0x45c2e083e70906)))))) (q (q (q (q (q (w 0x182427b80448087 0x35f406a8f650d2a 0x269c35f83b10666 0x229c16b81ed0086) (w 0x3a0c50f88ed06ba 0x1d745b289fd0f0a 0x1ec43d487ad0f5e 0x27144b980570216)) (q (w 0xf9c4a780290d2e 0x26641f8811705d6 0x17044428937000e 0x10e25389cd0002) (w 0xd1434987d51a05 0x319c58c880d0672 0x88c021898901ce 0x25cc49b8117060a))) (q (q (w 0x26641f38885138a 0x273400085c1000e 0x22f413a84488087 0x38bc5d4404583ae) (w 0x163c022840f0efe 0x273424185c107ce 0x117c01240458a36 0xbdc20d809d069e)) (q (w 0x2de40eb837d0892 0x434155809a80af 0x269c28d81d7008a 0xd2a022c0071332) (w 0x265469e86f9010e 0x76c0e4885f00ae 0x26644d3837d0b1e 0xa32064c799139a)))) (q (q (q (w 0xc82066c85f0392 0xbdc04387f318aa 0x4342a68d3d005a 0x1e645bc80c900ae) (w 0x7b4277858f0052 0x27342e089a7019a 0x2214003899907ce 0x269c28888a7008a)) (q (w 0x253a016c029110a 0xa4000802d1ebe 0xb42a08043129e 0x253c01480430002) (w 0x262428580228003 0x64a780290002 0x8e04786030889 0x202c3c78e211765))) (q (q (w 0x45c0e5850f0902 0x16242828e3701aa 0x27344e28973067e 0x24dc08b80010396) (w 0xb60038999110a 0x120420c8ebd141d 0xcc45d5804388a2 0x27144b985050462)) (q (w 0xcfc28780071332 0x1b4401680290396 0x22140008551072a 0x6e40a94045937a) (w 0x10640318ebd00af 0x72c28284811682 0x3af42c9408f87ce 0x148473c84191c42))))) (q (q (q (q (w 0x19ac6e240c98a0a 0x2be477087cf0292 0x45408880c90aae 0xf9c19f850f011e) (w 0x26644e289730906 0x2ac418581cb000e 0xb4022858f139a 0x2062016c001110a)) (q (w 0x1c1c23a87b313de 0x38841f481571682 0x82430c87350dbe 0x25cc47a85ef0122) (w 0x38c2c484a7138a 0xbac19f8a9501aa 0x266408b8d1906c6 0x1fa2022c937000e))) (q (q (w 0x1ee43de8ad9007a 0x23d42e18044807b 0x45c54a803d0826 0x266449b833f05d6) (w 0xf64b989c5000e 0x1fa43b589f51c59 0xf422886df0e5a 0x25cc54a80e301aa)) (q (w 0x24dc08b82eb138a 0x11619f80071332 0xbd430384af0889 0x21c33b80f705a6) (w 0x2c4a07bc267103e 0xfd42e383590502 0x18bc04e8b7108de 0x217c1338c0f01ee)))) (q (q (q (w 0x1a5c4e68045038e 0x7640bf8541137a 0x20541ca8b79134e 0x221408b802d0052) (w 0x1c4cc8001126e 0x1ec43ba87e8808b 0x38c06a810b0dbe 0x27144b98a95007a)) (q (w 0xfc419f811705d6 0x2ac449b80071332 0x1e04304403d8b1e 0x1ee42fa8ad90bce) (w 0xfc4279852d18e6 0x18241ea414387ce 0x3af43d3840d0efa 0x2c041cc8195029a))) (q (q (w 0x3a0c0a4c4691afa 0x2d944fe87851012 0x1ea43d6875d0e22 0x111c0a1810b0f62) (w 0x217c133856701ee 0x25cc1f3803d038e 0xfc408b84a7138a 0x5fc4e6858f1562)) (q (w 0x24dc1ca833f03b2 0x2de44d380071332 0x150408b8697102a 0x449b8885008a) (w 0x269c01480071332 0xbb42e5403d805a 0x11654a8cbb1666 0x28bc45e82b70131))))))) (q (q (q (q (q (q (w 0xf8c23a84551682 0x26442f40f7939a 0x6264e682b70582 0x198c342853f18e5) (w 0x17bc07b81891672 0x2de433b89b3149e 0x11406f88a70f32 0x27344cc89c512e6)) (q (w 0xc2c4d380070d2e 0x20c40f40f7867e 0xaa416e862f1f76 0x19dc04c82d30c0e) (w 0x1e645bc885f04ce 0x4442806d038e 0x269c0148541007a 0x34ac3b54083805a))) (q (q (w 0x62459c83a50cca 0x2de433b89b30bde 0x3dc06f88a70f32 0x26644e28083008a) (w 0x22140148697139a 0xc2c01689a7000e 0x26f4000833f007a 0x26f401e802900a6)) (q (w 0x1fc3ff832c808b 0x2de42248267020e 0x3792029c1e30a82 0x229c06f85e70fce) (w 0x26cc2b885ef00a6 0x22141f388f30cee 0x2664000833f072a 0x1142c78ab1000e)))) (q (q (q (w 0x150401e838f139a 0xf601689a70052 0x116383866d1d8d 0x100c2b3813110bd) (w 0xcfc07389cd09da 0x229c0ec80290a82 0x262400088850a2a 0xb44d38007007a)) (q (w 0x27bc63989dc8003 0x311458c874707da 0x11ac67f4029867e 0x3b942a782ff0b36) (w 0x27f434182eb062e 0x27643b2402d94a6 0x86402e836d017e 0x25c0d1403d82aa))) (q (q (w 0x947dd8975035e 0x96248809d0882 0x207c7dd83531189 0x9415282750756) (w 0x24dc3cc803d01a2 0x18341ae82e5005a 0x294c4ed89af10be 0x75c2878d0f0886)) (q (w 0x1c445b287c31072 0x27bc3d788a70eba 0x42c28887b10f52 0x44e289730a46) (w 0x26f43418885129e 0x18e2012c0071332 0x22f41ae849901ae 0x13f417c855d0bda))))) (q (q (q (q (w 0x1a0c45380df068e 0xb7c17586c713a2 0x40038999110a 0x16dc3b08d7c805b) (w 0x55438487071526 0x106c2468d3a807b 0x1d742c28cfe80a7 0x1ec41b485710b7e)) (q (w 0x94c08582cf1366 0x25cc6f78d3b0a36 0xbac00086c7138a 0x38c00386831c7a) (w 0xff2041c88501aa 0x22f401e80830926 0x266444282df07ce 0x43638053000e))) (q (q (w 0x20c107803c80a7 0xb402984991a76 0x26f41f3888505be 0x1b1c4e880071332) (w 0x11417c402d8002 0x1c4cc88bd02a2 0xb940fb404581be 0x14e4428001008a)) (q (w 0x24dc02980a9114d 0x944d38a2d005a 0x27444de894f0002 0x83c64d8ee6804b) (w 0x2f444d3402d917a 0xd1c0228e5d0382 0x1c000899901be 0xa9468e4045910a)))) (q (q (q (w 0x146c06889a713d2 0x18b46d1803d1b82 0x31e440f81f3041e 0x11445381d716f2) (w 0x26641f3888505be 0x472586bd000e 0x124c40d40458706 0x27a410f8d1c80a7)) (q (w 0x83c17b851b12ea 0x14444538799196a 0x207c02989a709de 0x392c02289370b9a) (w 0x26f41f380250d7a 0x1c4a780011332 0x275c6874025910a 0x128c05340459b2e))) (q (q (w 0x153c5cd8317167a 0x1c1c3a3850f108e 0x163c25c85a91042 0xdac291868305d6) (w 0x1052029cf2306d2 0x187c52982210972 0xdc1f48839167e 0x22e436c88010f5e)) (q (w 0x1d1c2a787350e76 0x38c06a83bd1042 0x3c8c1b5836900a6 0x163c31d86830a46) (w 0x12e4166405385d6 0x1af40618287191e 0x371c453805313a2 0x44e28973126e)))))) (q (q (q (q (q (w 0x14e0038999110a 0x57470880750b9d 0x11442f82e50462 0x148c28888a70f32) (w 0x2664442800113a2 0x253c0128053000e 0x253c00080531c76 0x12643304045804a)) (q (w 0xbe427e88bd0bda 0x14e44282eb0002 0x8fc10c854f1735 0x1c243838a9313fa) (w 0xf43cb815507d2 0x271402988a7005a 0xbac00386c71332 0xb7c3418885126e))) (q (q (w 0x42c784b90002 0x37c09b88a6805b 0xf600086c7110a 0xf4408802d13a1) (w 0x1b1c44780010d8e 0x9402289a7145a 0x1d82012c94f0002 0x3a0c4f686c705be)) (q (w 0x1d6c3a789a7145a 0x449b8c670a16 0x266444280e7129e 0x1b1c438402d800e) (w 0x142c01ec9a7145a 0x944c4802d06f6 0xeaa012c94f0002 0x22dc016c1d703e6)))) (q (q (q (w 0x416f831b0456 0x45c49b837b021a 0x26644a78885004a 0xdec000803d000e) (w 0x22140128117126e 0x964a780071332 0x2ee201ec35d1e45 0x2a8475e80670372)) (q (w 0x114428784190086 0x72c34185230422 0x45c3704045867e 0x2de400082eb13d6) (w 0x72c282804513a2 0x25cc4e280071332 0x14444538885004a 0x72c02b4053937a))) (q (q (w 0x207c3158bb680af 0x25e5bc83d70107 0x26602e89fb1179 0x3444d9851b012d) (w 0x25cc02b829b13d2 0xf9c0e5863b138a 0x27445bc80991332 0x1c277850b1312)) (q (w 0x269c28888a7004a 0x20a02bc8850002 0x25cc28d80c9085e 0x1c0008999138a) (w 0x229c442802516f2 0x6e450340838a22 0x44cc89c512e6 0x229c44281cb000e))))) (q (q (q (q (w 0x25a04cc0250a22 0x27ea04bc3d71a7a 0x16fc066809d8e5e 0x26406880971366) (w 0x15c08a81110106 0x2de402989370f32 0x2624282804513a2 0x25cc28888a70a16)) (q (w 0x269c2778001138a 0x26f41f38885004a 0x387a029c0071332 0x4343e182c704e2) (w 0x143c118804310b6 0xd9c1b089370a0a 0x25cc12b852300aa 0x12e444281cb138a))) (q (q (w 0x1c4cc833f0002 0x10ec30c4055804a 0x25cc49b81171a32 0x72c0038999138a) (w 0x16c202bc025110a 0x9c402b80838462 0x148422b8b71021e 0x266425c851b0a3a)) (q (w 0x15e0008625000e 0x24dc08b850f0085 0x14144cc89c512e6 0x1c012833f0396) (w 0x189402b8083110a 0x425c805513a2 0x12ea029c9a700a6 0x1c1c54989ef1442)))) (q (q (q (w 0x1b406f81590e12 0x940038999114e 0x17745c84055910a 0xcfc29385290c3a) (w 0x1c3c3b98707142a 0x1c2454980df0432 0x445bf89b280af 0x17ec35884930c1a)) (q (w 0x1aec191838f137a 0x2adc02b89d11c52 0x44e289730e0e 0x397449b851b00a6) (w 0x1b44cc88a701be 0x9419f8885000e 0x14a428b878e8023 0x2242fd40838a4e))) (q (q (w 0x274435d8323071e 0xb8471080c10106 0x44402e81e30932 0x1ddc0a9815910be) (w 0x44e289730022 0x397449b851b00a6 0x1b44cc88a701be 0x9419f8885000e)) (q (w 0x27445bc81968023 0x266449b811704b6 0x14c44280070002 0x9dc39d4083804a) (w 0x28a044c3a50f22 0x1e4459b40978716 0x25c16182711d0a 0x10642178b77103e)))))))) (q (q (q (w 0x43408a8aa10dbe 0x5640ab8bb901aa 0xcfc44289c512e6 0x146c041805303b2) (w 0x14a429380250d06 0x22204bc0071332 0x1dcc34a8ca70c3a 0x1c1c38789fd142a)) (q (w 0x1a0c29480970e12 0x1c4cc89c512e6 0x17ea044c025067e 0x25e35d838f08da) (w 0x25541688fbb0585 0x22f434084990133 0x25c4e8808900ba 0x146c00088850106))) (q (q (w 0x226029801103b2 0x27f406a854f02e1 0x1d542ae82971526 0x37ec1b28cdf1062) (w 0x1a0c19f82eb022e 0x27bc73782fc814f 0x55438487071526 0x1e645bb809c8153)) (w 0x444280e71312 0x13b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136355549216821),(1,2040039),(3,1761333),(4,140200014872726),(5,14631420108),(6,61662153559838706602582160),(7,68626588210672242716571518999592427575),(8,1116978479696175157),(9,596757225082654602035285229700),(10,1013428673683046545),(11,100609676443681),(13,29964218024341089106026262948675002908651590754329),(14,255046176605918806920619261960),(17,8449545647194564305053),(18,136349642915893),(19,16711688345),(20,94294077224457587399793680187868992274712629069684758),(21,123159664394264),(22,869299193499730077),(23,6936718953624775065733),(25,1148544913472348350),(29,126034686127415642110304309),(30,7047228246641877639193),(31,153825244228819123483354632450636404604953),(33,1182071540700742933386845876225243530068697110),(34,21103644623548494424132649600839753753),(36,463926292795531286),(37,1044931881714614408),(39,1044962114592628775),(41,136354475474997),(42,74959156884856831316762632),(43,46691709480436837324637272153327378457),(44,589387837002696343609325828258289911332889),(45,127008022601863),(47,1387144423049437204),(48,124828342955560722047492183),(53,59489890207579535826670932935758250000),(54,1116978479695929377),(55,9731907719),(56,127554490237064),(57,1008889889078911009),(58,9731907717),(59,10268778629),(60,10268844169),(61,12282151047),(65,74961591990217189917892640),(68,1116976276847370272),(69,314470926228545315756258574380),(71,1182081070102540191790288064205526492762021910),(72,32644834507261619353305124),(75,9408924968812025405597),(76,41210956479755120450147986168016339076),(77,74961592039771080947400861),(78,614085361620752707960969797653),(81,8301967182757513920662),(82,51344007483018528566190247444568571957),(83,172882053737936001752298288336957889257488),(84,255041944443212948184538185736),(86,11806281034482084618249),(87,12953460911),(91,140200686117036),(93,788217905451991176),(98,1270064574820999191),(99,15827698258648691277843),(100,1182079707976110946377330707929387274034364422),(101,1491011),(105,3468379716619109343251),(107,140752589545617),(108,38387305775272318627741725),(110,1002816059063645395572853194758),(112,123158187909184),(116,1000349247404609903721661693974),(117,1044961018772521093),(119,7969714102104837242933),(120,13208377720165559361615),(122,86321663205428),(125,86321931657268),(127,12282290311),(128,959350843269857414),(129,117108257234996),(130,86321663090740),(132,314473646385435442613838282814),(133,12618689956779578343446),(135,12483674284),(142,14362550358),(143,4132561619849797025836),(144,136905372737751),(147,12953575596),(150,38387896201692564689485856),(151,100615582834820),(153,140750441808029),(156,80274080735364),(160,14429905031),(161,94294716664885928663535858642164643985358680161165337),(163,61146779975914003939790968337585274924),(164,704099137183151069317671431553945131503297795202136909782112759648691648783892486),(176,33853834041803747099164688),(180,1121512865716142134),(181,4503172834296748119031263748341892),(189,12953264180),(190,30408666549406103604920851229540106293),(194,8191210138977971642510),(196,614090803336742198309974188081),(197,4868335441068054176956049603567749),(199,954848893110493205),(200,31133566480229542926688264),(203,9408924968812025692317),(204,63140804531083944548395380877342113829),(205,38387896287281850008354895),(208,9445881507353825247377),(211,4685981958111746293808),(214,126458065109089),(217,1153045212618481821),(226,16712081641),(237,34155954870293305093259286),(243,103915527053364),(249,106115557081245),(251,8892344059559316684945),(252,1153045212618424492),(253,633902377031145802921098354713),(254,548888),(255,5192925804921273141655916256878768),(258,136905372737689),(262,106115422724148),(265,11611185285),(266,15369347237),(267,11074052148),(268,169328750534676),(269,15369281669),(270,95118292983860),(275,32039153918684608174850087),(276,12953460909),(277,12282355879),(278,15503581351),(279,1148554810285105371),(280,15503646887),(281,15503515783),(282,569516496748096719487005810741),(283,208920095055925),(284,1153061707238981804),(285,1022615853110482847218524635158),(286,1035927981531652230),(288,1540278906820091926),(289,983009018435182895615164170244),(290,215421214167891416914290016281),(291,9408839372927153684625),(292,136903560454228),(293,96768164659336),(294,8560325178182897877156),(295,1148550411231813792),(296,25388807397082652425232390),(298,127555161325704),(301,4685765758938131988502),(302,1806001728584532012),(304,8302034751047588880529),(305,614076596539639133972722679824),(306,136905372664001),(307,123709689569425),(308,140754603065551),(309,9187505487084369928276),(310,4685981958111746310204),(311,9445602263833748177041),(313,11363464595622852960301),(314,959372834039275653),(316,77380661380312226703474833),(321,130307698565256),(322,1563331049240130909882881808571002077955046627762657869877),(324,824253850638794898),(325,1878063173799157813),(327,2292184664666116057847432250703894),(328,594280135155818921386615013516),(329,7969714099904673005700),(330,8191061518541202309268),(334,1216014784571498502),(335,33618105931667776247221374119661087321452548907025),(337,100615851245715),(338,72845344517513890667569205),(339,9445746381770133455005),(342,12819292332),(343,1148513574035103796),(344,1144046262788145343),(345,131957436235919),(346,2576145826152384890307742240317465),(348,119687567144357779625836561),(355,100616858026134),(356,11879702673),(357,16174686383),(361,11879686289),(362,16174686381),(363,12953460881),(365,136903559790678),(366,8191178622027387027601),(367,16174817457),(368,16174686353),(369,31435871794170939534786596),(371,140202833617053),(372,11806425149670160539665),(377,140752589430941),(378,68009161677752653048807477),(386,31435871731111196889497625),(388,103365100077108),(390,17114325164),(391,792721505079361671),(392,8376949635118194771701115086454846),(393,51344007483019737602690326516000587829),(402,15348186522466875359319),(403,8376892688969767052951997208797193),(404,7969862720892540354693),(405,2576128491667288936085707345477676),(406,58034785742125818446970933),(410,106115556941876),(413,96725429056282854917668884),(420,262462633392378466706752110620),(422,28412966809694823700963348),(424,17114652855),(426,106115691421853),(427,103915459944500),(429,103915594154037),(439,139654687866980),(441,136905372475549),(442,63173937978606307440132229),(443,132506252222516),(444,71632692189851553320435720),(447,9408623190248629870644),(450,8302007697010741805108),(451,86321730314292),(452,1153061708312797356),(456,140203236122769),(457,1153045212618424485),(459,13245334264205454123073),(471,140750441906333),(475,67102393526067036201074820),(477,812186592932053355494961184838),(480,67103242125832373004279940),(481,314470925970277389024887234585),(483,1008892088639037473),(488,13134550210374361849933),(489,1153045212618539165),(493,16174760113),(494,14228693133),(495,959350843269783605),(496,15503646870),(501,70126183859674299409662105),(503,3800421137435417001991),(504,3837386685925652897799),(505,15680241429891131244589),(507,136904633532500),(508,16710942804),(512,3984960646214528458837),(513,4169256927621164466193),(514,3579411178944602461910749783835486297765609478),(520,125358553923684),(524,15053020595190753755202),(531,4685981958109330333749),(532,9408879932265995960510),(534,32644834507279763107266628),(540,38387896246749454301323311),(552,423386195876323335),(558,1153045214162182304),(560,7637744768020833730696),(562,1153027620230922385),(565,15385134050510213914643),(566,9445818456959444689053),(573,123314344747334449559617602),(574,21103786612797840941451959652892287038),(575,9408920467961378431129),(576,436896997912608790),(580,4169401061503622676497),(581,2271892347914856037619194541916176),(597,11437445230550092996630),(604,16175145191),(609,140204444491959),(610,18135842811234582790307848),(615,1000349549894503898937069010997),(616,508962287592382481),(620,277332120254960645426268094510),(639,17614360242809067532637432951517421589),(640,38000302709726789743901177729698807378504612806681),(686,26296424243129542303227924),(697,72544293798347788732497973),(699,1878063173799157820),(700,136899667460124),(701,103364361756724),(704,124832438029156795909070902),(708,292766415063351318),(709,56826647010265992777517147403539652617),(716,119998505633616957727252489),(719,3991987216445864941503620972687679548872335404),(720,1148550411634614487),(722,13208337187766832455727),(723,77077544251975361669415054),(725,3568538477255042852988783921808678113652244500),(729,1148554810352066750),(731,15237402456538739040278),(738,1013427027905290373),(740,15638257893),(743,9798992004),(746,16175145189),(749,1117016417277452433),(751,12101573075742046683204),(755,1878060422603907092),(756,84122774044726),(757,15384967400829514850329),(760,31133049881308641494245398),(770,1603340847884836949),(772,180326886907974),(773,631421964071236519981839810710),(777,38387564029693198986551316),(780,14905446628856175190060),(782,14094753694018206924847),(784,812186592599971418776158175302),(787,1441187619047645232),(792,7859236316688510296209),(794,1080995317645164718),(798,9445818456959042035872),(799,118208037281844),(807,10268778631),(809,1261083213888143380),(810,8302007694811181654068),(812,26297272815874931079487513),(826,15348200035464847679556),(828,1876020),(829,1744948),(831,702645110458195989),(832,8892344039765556920453),(835,4103756363183136320329802331140208099267330054),(837,15385156547615750807578),(838,69293230073153816955460163753384124437),(840,1121528813937500375),(844,11611185204),(845,1153027620231053345),(849,465527215438950560121555613528082893783062),(850,594274392832034776989744398469),(851,2576128489249363464843607927070744),(852,77682892686552560770883719),(871,1878063173799157812),(873,1540282755446136851),(875,1769950938648330244),(877,8301741982433502363700),(878,126033542186047456325828627),(879,1823994134176776196),(881,15385093521413042249748),(883,2398355982999265525792),(890,3481873),(891,1751958533056086060),(893,8818557095910540173472),(894,3252501),(895,3350805),(896,19647332212727234408218646),(897,14647097636781151133702),(898,136904633532516),(901,3449113),(903,3514649),(904,3547417),(908,3350811),(909,1878101107352944693),(911,3350817),(912,572019281996005463),(914,3252517),(915,8301759996277893275669),(917,3252519),(919,136349240926345),(921,14352044320389790793794),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(925,1842030525603495980),(928,3210116308882340356121),(930,14227914836),(937,274854728797776962301364633666),(939,105563585749045),(942,3547447),(943,14942340130748496445506),(945,136353871487108),(947,117658213859413),(948,7748194937404992988558750296588350),(954,3547457),(957,3252549),(961,864775251229179968),(962,3481929),(965,8707894630471481794700),(967,14610298737421724516418),(968,1837528577726857282),(970,77380144830940816575168676),(972,117110270566547),(974,1117009815845134485),(975,3449173),(977,15385048483766427099161),(979,508963389520125997),(983,3514711),(991,15348263088608342982743),(992,9408924968811823866001),(997,3514721),(1001,8892375604547246407816),(1002,13577312604388730921039),(1003,127006345191574),(1005,3416421),(1006,14942159957622517809158),(1008,1031421083302281352),(1009,4169428086949341995044),(1012,1000352269977598010409483690016),(1013,3481959),(1014,15503884385),(1016,117661972045910),(1019,74962293128621577533661265),(1021,1117012568382750917),(1022,945889557857517472536567668761),(1023,936843840987472005),(1028,3481969),(1029,2292174755704676234238833057022001),(1033,140203236188310),(1039,136354073264332),(1042,1116971876787429401),(1047,7969682573058013102096),(1056,7010586963373066010711),(1057,4685896380920317272089),(1061,3210116310531607797785),(1062,8892402629997059768496),(1063,1657386792057839633),(1076,16712016101),(1077,117661971955741),(1092,9408924972660719100111),(1094,124825760307802113252712527),(1109,16644735073),(1110,90169080684583),(1111,1000352270494106844473350889489),(1113,9445854494552690966680),(1116,14648255077280829849604),(1117,1013427027301343385),(1118,136349105725449),(1121,566286519009387579291897013286152090075161),(1122,986376289861664908),(1123,876646),(1124,1153054010859307153),(1125,84122438541365),(1126,9408924968812025192593),(1128,136896043286552),(1130,10330559522983360274449),(1132,1144039658134085701),(1136,67128305961886399807326534551321444372),(1142,99141067442040627991724057),(1143,4381527881579921141901542073794577),(1148,1013427027099984005),(1149,7969952807179208827016),(1150,38387564191824435174891568),(1151,84122438541444),(1153,1315106069726666773),(1154,812177525656234229366473998375),(1157,2039860),(1161,9408924951217222058144),(1162,1540282755446136839),(1166,15101288605),(1167,10268893316),(1169,7969714099905679753269),(1170,116561924366471),(1177,7969682573057946550336),(1189,1531279404348096532),(1194,936843840786145416),(1199,132506654728328),(1200,15384967400829514850324),(1202,14429904959),(1205,25692699239119470809489428),(1206,14647012062339038109700),(1210,136349240836228),(1212,4685981958109665935398),(1218,983018086707139712522848878596),(1226,131951194415241),(1233,169328750534692),(1239,14093884496543895789647),(1244,15385039467769401614361),(1251,4169428086951019814929),(1257,1540287703718486098),(1258,5903647236803349594165),(1261,210015244501054),(1263,6383316631413488566420),(1267,77077212075463599038013581),(1268,28412966809682178847457288),(1271,3383639),(1274,3383607),(1275,15975173130948329078804),(1277,1085487367500996744),(1278,3416445),(1279,6247229765882061438279230744051718),(1280,1080990367291875392),(1281,131401304367238),(1282,10330568524683647590420),(1284,26297162157915840696205332),(1286,9408839379524223475862),(1287,232759023736076107084845989908),(1288,1396149973036736534),(1290,3383679),(1294,3121521),(1295,1387137825643929625),(1296,11363568183911840456729),(1299,972883632652992648),(1301,3800421139085556629524),(1315,314463067251302467504370524185),(1317,17114259606),(1319,136355549839465),(1321,210015244632158),(1326,210015244632126),(1331,1121512867729408024),(1332,4685981958111746293798),(1339,3023207),(1341,140202632265839),(1343,262470492037476332793191841836),(1345,1148550409084076185),(1347,9150670551779823460556),(1353,3416373),(1355,2793781),(1357,2924885),(1359,86321730322579),(1360,15089828501747556081668),(1361,18135842811238431282331656),(1364,3514709),(1366,12953510038),(1368,136354877808745),(1370,8301994186211859808392),(1371,3383655),(1374,9408924968811622957209),(1375,38387564232378275049488432),(1377,38386973832963681350492182),(1387,3121463),(1388,14499438108649850052614),(1391,2398355981899552555040),(1393,9482747966750613733440),(1395,136903559659604),(1396,6247229765882061438279230744109062),(1397,7969714102104837128325),(1398,131955623329889),(1403,3449161),(1404,31435650401713008331194376),(1405,3137847),(1407,1396163717401862163),(1408,1387141674270367780),(1409,11990861078954968186946),(1414,11806488200064608370720),(1415,1396149973036736550),(1420,26297272838395678129823769),(1422,1026926273861558336),(1429,1711434936193818669),(1430,19647332235247982129446932),(1432,14228357217),(1435,4501491978483175751712),(1437,29319919505397767626555414),(1441,1711434936193916973),(1443,1031444175261311109),(1451,77380144857964065150337196),(1454,7748194942241286616875219410231340),(1458,3547445),(1460,99135754446456283438718999),(1462,4169419070954329776153),(1468,17114554525),(1471,1612349146651205719),(1473,67404108418090684514402440),(1474,104466222637213),(1476,1531332180906229780),(1477,864776896871931929),(1481,26297272838392927807021076),(1482,26297162157928486757777430),(1486,136903559774294),(1490,1148531716178313370),(1492,124825649627337670324174870),(1497,19647258394216945212899336),(1502,12752183431),(1503,96718234826099057001496593),(1506,113260906021007),(1507,136905304703076),(1509,26297272838396777641328665),(1511,17114603713),(1512,140203907621009),(1519,4501514516274065408036),(1525,102767107247278954608328724),(1528,136901412159542),(1531,1612345298226176038),(1532,32644834507279762436161544),(1533,32039855025580842439712786),(1534,3568273057008844520987282489614878585668354080),(1541,11438305440071300866067),(1548,210022761750655),(1552,12281438231),(1553,51177428023221085793878941840464576518),(1555,1396149973036507155),(1560,1080981565830127687),(1566,12282355862),(1569,13208364209916567396390),(1570,11363577191111229612057),(1572,17046683732),(1576,38387564191836531480559636),(1577,38387564200843730533793814),(1580,4685968444562810036279),(1582,136353871831094),(1583,819740898450972726),(1584,1035913683047817277),(1585,140754602934335),(1586,17114259609),(1587,15827698275141298602004),(1593,311992929976338370547801489474),(1598,122056328028307),(1599,1540287703248683030),(1604,1711437684973281340),(1606,1720444884831576111),(1609,136349710737540),(1610,1396146124343336982),(1613,136354543165644),(1615,1603343596663906372),(1617,14094852773211485651023),(1619,1441221704109482016),(1628,122105418783589787157012497),(1636,702640713217089569),(1644,122060220317767),(1654,140754603090095),(1656,122105677222655503525879852),(1657,1144046262788169902),(1661,3800277004653611393031),(1665,32039670517597262464794668),(1666,1441187617906565137),(1667,9408825870374407446678),(1669,1711434935858372661),(1673,67102983767830900373586054),(1674,68010157747887788702957702),(1676,2398355982999265476630),(1683,15101255833),(1686,1950091627691679780),(1689,58488323989294119036182413722093928452),(1692,1148554810352271576),(1694,140204377366732),(1696,118757524643975),(1698,972865490711117959),(1699,140203236507823),(1700,140754602672223),(1701,486434393851076628),(1710,272378244514564324466885181462),(1715,3800484189481279455252),(1716,1148554809076883646),(1720,1724935837256810504),(1724,12617964804669589348377),(1725,1013428675696337044),(1726,1387141674270367764),(1727,72845344589573134576918664),(1728,1261043631469543441),(1737,465562772287815522189106880030079000698933),(1742,136904230862944),(1743,14093884482798926438455),(1745,1153061708514443439),(1748,1153045214161772639),(1750,1914087020935282696),(1756,1441187619047645216),(1758,12282331286),(1763,3579060193707361017881),(1766,68007870329103000978653317),(1773,8302007697010741919892),(1775,19647332235249081641074710),(1777,16710926403),(1779,140204444491929),(1781,11437553318590417354774),(1785,1153061707440586912),(1788,1153061706366836926),(1789,93696436884977388666396697),(1790,1153045210403168337),(1791,13577312605488242237457),(1794,1000352270494138392211066683424),(1795,9445818456959444689056),(1804,2576128490155799620174094440783916),(1812,140203907670241),(1819,18135916674775919785852948),(1820,72846082459332233862955144),(1832,1153058409375604949),(1833,1116979029519540358),(1838,26296350433634148407255060),(1839,140754602958911),(1840,4685981958111746375745),(1842,314473646274561299195126587417),(1850,954848886466486293),(1852,119687567288493311217205314),(1856,123709488275639),(1857,11437373172956055117849),(1858,14905541226988472623148),(1862,77380661375799826956157078),(1863,13208364209916567281715),(1864,77379554359433991134437477),(1869,15237582624166085582910),(1871,1720444884228038718),(1872,4685981958111746310192),(1876,14647106643980540108804),(1877,25388807397082652290990086),(1879,8296352310013454361379438493581316),(1881,1531279404482338836),(1882,15237582618667923464254),(1884,846764701413228677),(1886,15089733919008555704326),(1889,1148550411634614455),(1892,1657456611449176161),(1895,1711434935388610605),(1896,12618036868861837647879),(1897,1022571721747150195295640870967),(1900,14093884496544365289527),(1902,1148554807130701919),(1904,141574580437472461531079393264546506604569),(1905,4169419070954329546769),(1907,9445818456959444295825),(1908,208914457567291),(1909,227056332455986),(1913,1783483732259881026),(1916,8855365009064546492550),(1917,1153061707239137463),(1929,106113677393948),(1932,487305286921910432753254946152024539496514),(1943,435612606965043340591911241923478046261254),(1946,1540278906819895303),(1953,88520954478620),(1954,88520953921552),(1958,17114259479),(1972,2576128491667288936085707815362606),(1976,12101532533448654258181),(1977,8707800064226497896581),(1980,4169428086949878964241),(1982,1008906931979452512),(1983,15089819494548301324294),(1984,32039855016569794759639046),(1987,4685981958111746515009),(1988,13208440776058035019863),(1989,572019281996030039),(1990,46246947236024010383204373),(1992,8195039380925048233420940357673013),(2000,32039670517597262129045510),(2005,8302034751047588905101),(2007,4169459612148075888700),(2008,16644276309),(2013,136351724003460),(2016,131955623690352),(2017,8412404431376664789092),(2018,16644735132),(2022,8191210155471317213326),(2024,594281345004011761899538546821),(2026,1148554809076883639),(2028,15200626083974682779665),(2029,4685864854624353656887),(2031,945897415875457571913424764975),(2035,7047503000858461921428),(2038,1153045214363582624),(2039,96718751551107551914565649),(2045,15053020599039849775170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4413d861d0e75 0x179c50a87730432 0x1c24383870f1526 0x2fe19f8155098a) (w 0x1ffc1e084ed0acd 0x2fc08680c185ba 0x14a40538937013a 0x26644e289730a4e)) (q (w 0x5fc28d80070c76 0x14c24c801103b2 0x221404481c710be 0x26205fc001004a) (w 0x29c02e89370d02 0x23344e88527017e 0x2240e3885f0932 0x1c4cc89c503b2))) (q (q (w 0x94000863b110a 0x440bf851b00a6 0x233441280828023 0x9c45ae4083812e) (w 0x3b0c1f182c713a2 0x199c4de80550462 0x28545108a1f13a6 0x1c243838a9313de)) (q (w 0x283c0ac8937021a 0x229c03680df1cba 0x1c000863b1332 0x9419f8053110a) (w 0x308c08f40558022 0x2a4c2f387730676 0xcfc0ac87090e1e 0x2d4226829c8113)))) (q (q (q (w 0x285437a8a530162 0x22bc15e876b0ee2 0x4b41b083670e72 0xa9464d40978d06) (w 0x1f404b885f013a 0x1bc439c8271065a 0x38c06a8ad90dbe 0xd9c1b0808901a2)) (q (w 0x27144b98451025a 0xcfc1ca80010c76 0x1a0c029805503b2 0x22140088843126e) (w 0x1f60038999004a 0x4d47dd872f0d01 0x25e0ec80c08113 0x26e4181827b0331))) (q (q (w 0x2a4c4fe85e712c2 0x13645294099867e 0x20cc30e89d31946 0x26204ec76d0f52) (w 0x127c283809d01a2 0x6943cc818d1312 0x21c6bf80bd0e5e 0x22404b8c9b085e)) (q (w 0x71c42f849905c2 0x1a0c421893700fa 0x431d899912e6 0x9419f8885000e) (w 0x14c02a81d90022 0x27442a0808280fb 0x94000888500fa 0x213202ac05500a6))))) (q (q (q (q (w 0x294c2f689b30c1a 0x20b441d86951d9e 0x4b436f8e8513ee 0x229c03680df01a6) (w 0x4419f89c512e6 0x14c24c806700c6 0x15400088bd05c2 0x1a0c0038999110a)) (q (w 0x14d416e4063804a 0x18c4fd89550112 0x1c4cc8843126e 0x126402e8011004a) (w 0x14c4428055117a 0x2f4445e40118002 0x444e8888500aa 0x155a000c0530002))) (q (q (w 0x2a4c3e5876d015a 0x13e40b940118e9e 0x1b7c25286dd0302 0x9612e87390e2e) (w 0x774513879d02d9 0xebc05781f280a7 0x144445380558266 0x154434b80638d92)) (q (w 0x18342f7828e80fb 0xf9c33b86b31366 0x273424189bd1562 0x20e00389990a36) (w 0x226057822d0b4d 0xb404bc229021d 0xe0c0ce81770112 0x6dc50186b2805b)))) (q (q (q (w 0x232c32780790246 0x7cc75c40898002 0x58c4538c93005a 0x14c2588d470a22) (w 0x77428d80830112 0x403e89d10706 0x2c0a029c8ab129e 0x192c32483bb0c22)) (q (w 0x22613a8c928107 0x58c04180ab10be 0x143c28888a701fa 0x1e14404840f00ba) (w 0xf9c08581bb0f5a 0x25cc4de8ab103b6 0x120c2828001138a 0x129c0038999139a))) (q (q (w 0x2345d2881e8157 0x324c75c818d03e6 0x232a016c1dd005a 0x2c60b180ad953e) (w 0x3f40ee8b79005a 0x2ac28888a70002 0x14c455807d13a2 0x1644235402d929e)) (q (w 0x1dec18080ed0c42 0x1e3c2fc827b0dfe 0x294c4d78e190832 0x1e1441c869513b6) (w 0x1eb43d78b6513fa 0xf9c08587b10f52 0x40a289c512e6 0x1a0c00389990a46)))))) (q (q (q (q (q (w 0x7cc017405385d6 0x26f425c895f04aa 0x22442f848500a6 0x129c4e885050a1e) (w 0x4ac49b8c930032 0x144445380fd02c6 0x40ee82df1506 0x232c0918a9e805f)) (q (w 0x144445380fd005e 0x253c01688ab0002 0xbe2a88062805b 0x262445380fd0161) (w 0x40ee850b0a22 0x253c016810d00a7 0xbe017894e805b 0x229c07e8fe700a5))) (q (q (w 0x7741d58989068e 0xccc4a782df0002 0xbe285802f005a 0x2bc1148b85021d) (w 0xbc19983830756 0xb41a388a703d2 0x942016c001129e 0x2b0c02f82fb0236)) (q (w 0x144441d850b16ca 0x514175833f1b3e 0x26644e8802d0002 0x3cc080402f800e) (w 0x2752031c09500a7 0x3f409581d30f32 0xbc49b850b1312 0xbe28888a70002)))) (q (q (q (w 0x118401a83d90935 0xb4c3ff80810426 0x1dac2878bfc806b 0x4346ef8ba906c6) (w 0x2ac415983e7036e 0xbac4e28973137a 0x229c4e6893703a6 0x147428d80010a22)) (q (w 0xcfc00389990a42 0x1ac4214860d005a 0x1544368851b005e 0x94203ec02d072a) (w 0x346459680410a16 0x1f41ae86e715be 0x14440008145067e 0x106016893705d6))) (q (q (w 0xd403f80bb021d 0x74c7e681b71926 0xaca01ac0fd00f2 0x1b4435880350852) (w 0x2e40d48284806b 0xc3404282d3061e 0x1062aa804080fb 0x17c58087dd0fd1)) (q (w 0x27bc3698915067e 0x1f3c3e1877516ca 0x26644e289730aae 0x24dc4e68483000e) (w 0x22aa020c041005a 0x73442f8395006a 0xbc28888a70082 0x1f40008551005a))))) (q (q (q (q (w 0x217c03c81d3072a 0x14444538041039a 0x42a8802d005e 0xcb41408b82806b) (w 0x74c07e8631031a 0xd469e88ab010e 0x1040e6885f00f2 0xb401783950002)) (q (w 0x46328511114e 0x32e41d24035805e 0x302a020c33f1b72 0x3aa407684a518fe) (w 0x2a4c02f8b010042 0x1dac3b689f513de 0x1d7c37e872b0082 0x148428e833f1cf2))) (q (q (w 0x10603c89fa8043 0x1f636989151d55 0x2d944f7805f1602 0x842ab87cf0f86) (w 0x1fdc287804110be 0x27144b984a716f2 0x229c0178001028a 0x266419f80350a22)) (q (w 0x24dc455802d000e 0x45bc80408103 0xd428888a7005e 0xb404081cd10be) (w 0xbc6328000805b 0x14c0b6402d805a 0x14c0b3402f9a82 0x138c0fa8c931266)))) (q (q (q (w 0xd64a789a711f2 0x2622040c02d0002 0x229c04080878a2a 0xe9c0c3878a8103) (w 0x6140d88355024e 0x49c1d387e08113 0x14404f81f302d6 0x172408489bc80a3)) (q (w 0x98c14184870b76 0x2241ae81270bda 0x394c0ad8051030a 0x314c4de405181f2) (w 0x95412585c90442 0x234114800c8113 0xb5c05783a90326 0x434649821b0112))) (q (q (w 0x364a006c05102c6 0x19d441387a90f3e 0xf2c2f78c890aee 0x27144b989b3149e) (w 0x1c4cc849f139a 0x31f4465800c80a3 0x7d400389990ab2 0xb9c4e8868305e6)) (q (w 0xb44d3894f0002 0x324c03b8328801b 0x44a781f501de 0x340a044c02d134e) (w 0x19d440288331fbe 0x17bc1458339068a 0x26cc52780510796 0x24dc4e28973001a))))))) (q (q (q (q (q (q (w 0xd44c4849f139a 0x274434180071332 0x269c4a7800105ce 0x360408089005a) (w 0x3436380550101 0x3601689a7129e 0x271406c81830c25 0x27441b288a7139a)) (q (w 0x33c201ac937001a 0x20b432586df1dd2 0x1d3c5b28805018e 0x14c02f85e7006e) (w 0x29ec7d7405181a2 0x12cc0b383c5033e 0x99c281816f00a2 0x15040ef856708e2))) (q (q (w 0x244105820909c6 0x134442f82eb0bde 0x27144b989b3149e 0x2624000833d139a) (w 0x3445389990a2a 0x269c01a8937000e 0x1dc6494035805a 0xd2029c16700a3)) (q (w 0x229c28a89890cee 0x15bc22e87fa806b 0x341ca86cb1fda 0xd445d84e303d6) (w 0x206000802d134e 0x217c4d98a4f11dd 0x159c2ed833f0cee 0x7ac4e68b790a82)))) (q (q (q (w 0x3f401689a709c6 0xd400680810002 0x1cd475482408103 0x127c1b1835f1a06) (w 0x2c3c45686268113 0x1db425683cd0112 0x8544fa89ef1552 0x1d1c3a78a9304e2)) (q (w 0x3440ad805f1d1a 0x3cd44ff4089893e 0x27d44f78a9315fe 0xbac313876b0eda) (w 0x624631808d867e 0x3a3414a827102f2 0x27442a08c7d093e 0x27144b981450d4e))) (q (q (w 0x24dc00680071332 0xd40f580811312 0x15d4000802d134e 0x3cd406d8f2e813f) (w 0x2a4c3d7876b05fa 0xc543aa875b13ea 0x2ae19f849f05d6 0x37e4352843d06e9)) (q (w 0x324c10d80ab06ba 0x15d4044809f021a 0x31f446581eb0ad6 0x51435389d10a82) (w 0x271401689a712e6 0x24dc00680071332 0x401a80811312 0x3bcc10589848113))))) (q (q (q (q (w 0x19d404885df1e6a 0x17bc3aa87810f52 0x26cc52783cb0aee 0xbac2b584710112) (w 0x127c01a81eb139a 0x51435389d10a82 0xb44d389730002 0x1c4cc833f138a)) (q (w 0x2044c48937001a 0x1db416086268113 0x17c3548a9310be 0x157c00080d11ca6) (w 0x3be204fc02d134e 0xedc0518f73000a 0xbd4186810f07ba 0x5e40c4808d04e2))) (q (q (w 0x283404f8573052a 0xe544e680ab021a 0x31f42af849f03d6 0x1a9c4e885410112) (w 0x269c4b98001028a 0x1c4cc89c5005a 0x2044c48937001a 0x2e24011408d806a)) (q (w 0x2843a7881f1552 0x61402f83b71a0e 0x34407c8e5302b6 0x266424f800103d6) (w 0xb44d38541000e 0x43c1388d02813f 0xd8c1ae84470146 0x8c1db40a186be)))) (q (q (q (w 0x1c0c4b540239ee6 0x25d413880370e6a 0xf141ee8b47065a 0x341c050881f0046) (w 0x150463e849f141a 0x27c2b9835f06c6 0x157c2ba808d06ba 0x25cc0a286a713a2)) (q (w 0x24dc4c48999138a 0x269c044800103d6 0x1c0408035005a 0x22e2011c00d072a) (w 0x141c77989ef18e6 0x28602f87470a26 0x127c17583ef1f41 0x28c01989bc8147))) (q (q (w 0x27442a084470142 0x25cc00081450d4e 0x26644e2802d134e 0x262449b800d000e) (w 0x27bc12040338102 0x127c02f80a10e8e 0x3f4448e8b468143 0x1cd2058c21b0b92)) (q (w 0x1eb423a861107e6 0xfbc63f80a30e06 0x28405889bd1562 0x43464980190066) (w 0xd8c1af809f0046 0xbac2ba808d06ba 0x232c2af849f139a 0x27442a0808918fa)))))) (q (q (q (q (q (w 0x269c4b981450d4e 0x1c4cc89c5005a 0x2044c48937001a 0x282011c001006a) (w 0x3cd410587031d52 0x1ea433a80911de6 0x293c1e585770bde 0x2734175802d1366)) (q (w 0x514353833f093e 0x271400389990002 0x17dc30c408992e6 0x115416086470c4e) (w 0x1c7447084bb039e 0x3aa436f8f8117f6 0x12b41e680a10232 0x27bc4048aa90eda))) (q (q (w 0x1d343a78a930a0e 0x394c02f80370e8e 0x5fc175802d01a2 0x514353833f093e) (w 0x271400389990002 0x3eac1ba403792e6 0x86c1ae80330d4a 0x43464980ab0032)) (q (w 0x232c238803702ca 0x7ac4e68c7d0ace 0x1a9c4e88541006a 0x269c4b98001028a) (w 0x15d44cc89c5005a 0x2044c480890046 0x6649b8007001a 0x8e6448ad71bd5)))) (q (q (q (w 0x1ea428985070d45 0x59a019c49f0bce 0xb8403c8e3900c6 0x2a1a01ac1df09c6) (w 0x1aec55e863d1fda 0x159a01bc1df09c6 0x1e471c80350356 0x70c42f849905c2)) (q (w 0x77c01b89d101b2 0x640068937138a 0x401689a709c6 0x23145438566806b) (w 0x138c2e280311936 0xc607e88bb03d6 0xc464980ad1569 0x407e802d134e))) (q (q (w 0xc600c8035114e 0x17fc11e89250b19 0xd62ea87d3042a 0xde02f8a971d65) (w 0x15040cb81790529 0xd44d9803701a2 0x38a47a18a0d021e 0x1aec2a0846d1b46)) (q (w 0x40a286a713a2 0x269c00c89c512e6 0x3428a88a7005a 0x26640188989126e) (w 0x17540754035800e 0x4a4024823d1366 0x26f401a810d1926 0x1aec2a08da31c52))))) (q (q (q (q (w 0x40a286a713a2 0x271401689a712e6 0x24dc00680071332 0x6600c80311312) (w 0x229c00c8c7d1195 0x1a9c4e885410a2a 0x27144b98001028a 0xc44c48937001a)) (q (w 0x1c4cc802d134e 0x35ec1ef88fa801b 0x262400cc4e303be 0x401689a7001a) (w 0x146c04d88a68063 0x26f411587210a2a 0x2f3c3eb831b13a2 0x269c0fa837b0256))) (q (q (w 0x2734000800d005a 0xd600389990062 0x3f62031c5150061 0x26f442f860f1d36) (w 0x92c2dd85c905a6 0x26ca038c21500e2 0xd74156807118a2 0x3e3472980ff0636)) (q (w 0x1c4cc833f02c6 0x4ac01689a703d6 0xa8a038c00d0002 0x3bc03888cb02be) (w 0x269c0f5800d0256 0x1c64e88001005a 0x1c4095881308fd 0xd44a78063114e)))) (q (q (q (w 0x3401689a70062 0x269a018c9cd0002 0x4006802d0032 0x8546b389b28033) (w 0xab416a824b040e 0x58c72980ff0636 0x14547a18f8d114e 0x644c4849f005a)) (q (w 0x3401883e1137a 0x4ac00389990002 0x33a016c001001a 0x145445381751ca6) (w 0x49432780191312 0x4006802d1196 0x363ca80128003 0x15a42b7853304cd))) (q (q (w 0x144c283875e8027 0x1dc441488371f22 0x227c7c588a88033 0x144444c402d914a) (w 0xd608b85f08063 0xb2031c5c10785 0xc00380310a22 0x322400d402d8002)) (q (w 0x18441087470efe 0x14a428a82b51256 0x1c841f383470a4e 0x26844c6889b0b82) (w 0x26944d4899f12b6 0xc003802d0056 0x371c43e401b8002 0x1e4272802e805b)))))))) (q (q (q (q (q (q (q (w 0xc628d8fd4805f 0x228444a803f03b5 0xf9c1828223022e 0xfe001889f0b82) (w 0x1ae441f838308c9 0xfc0dd8b8b0392 0x15c476e8ee0807f 0x120c44a8671113a)) (q (w 0xdf4001889f0b82 0x23a038c03f1122 0x1c4449850f1e9a 0x170424188a1112a) (w 0xfc4488003113e 0x1c600080071132 0x153416c86350711 0x9bc6b483b306b6))) (q (q (w 0x72435c837d107e 0x224403881bb1716 0x22640008003007e 0x20fa01fc8a5000e) (w 0x142c0108f45005e 0x228444a8b310a1e 0x8643180271126 0x1224086805d105d)) (q (w 0x8427281db15f2 0x17041f384831662 0x224c3ab8003113e 0x2cc2010c863004e) (w 0x840dd8cc9005e 0x8643180271126 0x218c0108c651121 0x144444c88a5007e)))) (q (q (q (w 0x8600d8001000e 0x250c42a86b908c9 0x17c40dd81bd06ba 0x267c08b8e5d0aba) (w 0xbe1a380df0006 0x250c01fcf4d0be1 0x24ac001899f0062 0xac4c6889b005e)) (q (w 0x84000801b000e 0x36741be88408063 0x24ac001899f1286 0xc4cf803f005e) (w 0x226c018802f1256 0x6c003802b131a 0x24fa00dc0210002 0x2010c875004e))) (q (q (w 0x1c435802f8ce6 0x128c308852c8063 0x3b4c15a84c10f76 0xf9c054859918fe) (w 0x45c50089471292 0x35f43a389ef0aba 0x262a01fc34701be 0xf9c2e082b5001e)) (q (w 0x1b1433989811306 0x15743a38515007e 0x37c2a880031afa 0x1454493403f868e) (w 0x32c01f867300e3 0xecc16b885c807f 0x39741ae81bb037a 0x24d44a6855d0d8a))))) (q (q (q (q (w 0x37c0008347007e 0x9aa018c01b0062 0x1c33986710a2a 0x145449f403f8002) (w 0x99c0d04081805e 0x23635b822f0113 0x21da018c03f0061 0x145443a408f823a)) (q (w 0xc40008027005e 0x145453340318102 0x138404440818ce6 0x1454174897b10a6) (w 0x266c3b686b7045e 0x24a46be84271526 0x400180071322 0x24ba044c0df067a))) (q (q (w 0x101470240919cba 0x287c02b866b01ba 0x37c19e80a50e42 0x45408885c1037e) (w 0x23449c40578be2 0x249c42484e100ae 0x145472e84031262 0x32c0df80df067a)) (q (w 0xc04480910002 0x37c19e801b0002 0x24d202bc031037e 0x15c4dd8997006a) (w 0xc40008003000e 0x15e338826a806b 0xfda01ac03f0069 0x1c201fc0030a2a)))) (q (q (q (w 0x379c4c54071884e 0x19cc038851510ea 0xc400d8001007e 0x2040004031806a) (w 0x3f02018c0350062 0xc601880010ce6 0x88c40687d514fd 0x141c3498339068a)) (q (w 0x2c645ca8c670a26 0xf9c24f82eb022e 0x1f9c78c40358b82 0x1004289850702fa) (w 0x22742b885ef0dc6 0x170401a88910ce2 0x227c45088950aa2 0x63c01388630006))) (q (q (w 0x22640138673112e 0x1d1a013c001000e 0xfe6be855d001e 0x1c644b8b6d0af1) (w 0x4347bc8015107d 0x19c444e80490796 0x227c038886309ce 0x226401788970006)) (q (w 0x9c4498001000e 0x5601888a50036 0x1b5a00dc2671be5 0x1ca42ef84a5003e) (w 0x27bc2c08af713a6 0x155c01c87c30f8e 0x120c2e083e715f2 0x74c49180ee803f)))))) (q (q (q (q (q (w 0xc635c8054804f 0x3b2200fc01f03b5 0x7a01cc237143a 0x34ca00fc1db022e) (w 0x1f3c07180d51da2 0xcfc02c8e5d0f62 0x29dc3ea40598396 0x103a038c5c101e2)) (q (w 0x1d1c3bf805f029a 0x50c23a86111752 0x17041f38427022e 0x20240a48a108103) (w 0x1c445b289fd0f0a 0x1ec43d487ad0eba 0xcfc08b83f10982 0x11ea044c5c107ce))) (q (q (w 0x33ec2408b3b1d7a 0x2361758117069a 0x33ec06a850f0191 0x72c19f82eb1cba) (w 0xafc48189a28123 0x1fa42d585a506e2 0x2d9455b839f074a 0x18843c4877f0eea)) (q (w 0x1d943af833f07ce 0x39e4392877b0e6e 0x148c290851d0a1e 0x1f417e409b8906) (w 0x1dfc5b289ef1602 0x1cca03ec2eb0f12 0x20c3bc8803111a 0x20e1f384830c42)))) (q (q (q (w 0x250404fc6c505e5 0x1b141e940a1800e 0x8dc5d48820814b 0x71c05340a98bc6) (w 0x45c421825b0a4e 0x2ae3f8898c814f 0x1c12056c02f000e 0x3e2c6ce40b18006)) (q (w 0xc44a240b18162 0x4058867106de 0x267a018c0ad002a 0xa2c3f340b1835a) (w 0x183c7c58b7f12fa 0x2b8c02a40b58162 0x2e608b8049127e 0x252a05ec057124d))) (q (q (w 0x127c07386051536 0x5400380b9017a 0xc405880b50bde 0x4001802f015a) (w 0xac28580208063 0xbc00080070062 0x254c04d801e8063 0xe5428581cb0072)) (q (w 0xc0588d9d0b82 0x2f40488058803f 0x2db44c1895312fa 0x400180b1003e) (w 0x1c01780310156 0x400180b0803f 0x155404d4059805e 0x268a04dc5c103fa))))) (q (q (q (q (w 0x1bdc103888d0e8e 0xafc3bc82550e66 0x20c31082b70576 0x1414207850f00ba) (w 0x21a4493809b00fa 0x7f419f897f14ce 0x142c24183e70b82 0x41ca85c10072)) (q (w 0xc4017801502fe 0x1c00f808f0056 0x1e9c074407d80b2 0x1d7c1758ea9099e) (w 0xf3c1e489270f1e 0x1c4216850504d6 0x1c1f384830a16 0x17bc2ba802f0002))) (q (q (w 0xe542de80390ae2 0x7f4018805900fa 0x1c00f808f0056 0x292c09a85ce803f) (w 0x3abc07884188063 0x1ea43f3820b0222 0x16f401d87e30066 0x144c24f833f0bde)) (q (w 0x34401340338a0e 0x292c09d80308073 0xbc57689a48063 0x8a4153401f803e) (w 0x5201dc0b70702 0x7c00086c500aa 0x202ac02f127e 0x16600f80150142)))) (q (q (q (w 0x6cc1ae8741125d 0x23444a386c5014a 0x1c6c01a407d8006 0xc2c6bc80cb0f52) (w 0xd607383e7093e 0x1f401a809f1241 0x1640008015003e 0x1a40e8408380aa)) (q (w 0x1c7c550815302aa 0x66c03084190e0e 0x6ca04dc5c10d06 0x19c7b840a18d8a) (w 0x127c030809b0efe 0x141c28983e70b82 0x15440bf84c312a2 0x2524050893b01ce))) (q (q (w 0x16403e80830142 0x400a801f00aa 0x9c07c878280ab 0x27c43784e701de) (w 0x400a801f03b2 0x2db45ce405580aa 0x47443b80550002 0x166003802f12f6)) (q (w 0x1daa033c0810111 0x19c12287e9001e 0xfc07180d50dbe 0x8d41f8898b0d6e) (w 0x260c0a2833f0aa2 0x26041f385c112a6 0x400380bd0006 0x16402a801f005e))))))) (q (q (q (q (q (q (w 0xc5b68704801f 0xbf43f58e8e807f 0x6618980190b82 0x1a0c307819b1262) (w 0x32c24f833f084e 0x76400d884880cf 0x24e420186b7045e 0x39c19f8067006a)) (q (w 0x39c19f80188037 0x127c341819b0c1e 0xefc2f587be8033 0x179c3df40358772) (w 0xd400c85e10bca 0xdba00cc0e7067e 0x130c07385510066 0x378a00cc03f0032))) (q (q (w 0x1704192403396da 0x17842f185e50bce 0xfc00d80330032 0x54000800f01ce) (w 0x3e02c8055003e 0x17c6a5823b0e8d 0x19c44bf85ef0072 0x109c086898b0d6e)) (q (w 0x249c27381eb01de 0xc4c08a6710ea 0x7c01780150002 0x66007805900aa) (w 0x7f4353812b125d 0x216200dc87d136e 0x15dc402884f0026 0x26fc35b86711356)))) (q (q (q (w 0x139c0f580ef0036 0x4e19f800310fa 0x3bc01380f90bd1 0x6e43684e703d6) (w 0xe8415d86411209 0x1cac3af8e8512f2 0x73c11b85c11de6 0x18246ff87910e3e)) (q (w 0x1dfc4018d0b1656 0x6c030876b1042 0xf9c390819b0a4e 0xe542a8817f0b82) (w 0x109c24f81fd067e 0x64009860f0d06 0x7c02a8059001e 0x1aa00dc001002a))) (q (q (w 0x20243b68471053e 0x15ac4f78ab70f0a 0x141c3a3874d1526 0x7f419f805f0a26) (w 0x1c477940278b82 0x1c0c338887b0bde 0x7642a086b7004e 0xbac1f781fd110e)) (q (w 0x1a1c0514027893e 0x2d94404805f01b6 0x43425f87b10f5a 0x9c27381eb01de) (w 0x7f419f82eb07de 0x9e1f385c1093e 0x19c408680491259 0x21b427381eb01de))))) (q (q (q (q (w 0x3bac41082368067 0x127c1ca82eb004e 0x19c44e3887a804f 0xd60f581ef107a) (w 0x3bc1b7810d0091 0x10b201cc88709ce 0x15c41e584011bfa 0xfe1f385c10bde)) (q (w 0x49409788cb15d5 0xfc43d84e701de 0xd401c86b70ce2 0x6400980270066) (w 0x7c02a8059001e 0x3e00d8001002a 0x32c3a38eeb0051 0xc2c1758c45022e))) (q (q (w 0x4e2838513093e 0x253200cc16910e9 0xec052401b813e 0x230c75940278d8a) (w 0x15c41e587a30b7e 0x30c458c86711362 0x39c4b780031376 0xbc4c3801b067e)) (q (w 0x3c00a8007132e 0x2f1a00dc01f0002 0x43400189bb0092 0x220c0f584e701de) (w 0x3c4cb89870036 0x1c00a802f003e 0x23144fd400f8002 0x2b9a00ac07500fe)))) (q (q (q (w 0x93200dc001000e 0x7e1c981f904be 0x71400180298616 0x51427582df0d86) (w 0x4007894104ca 0x24a400d84a7000e 0x2843b34033800e 0x250413284eb0066)) (q (w 0x6c2538007028a 0x197a019c001001e 0x12641708ee71832 0x1c2441988d510a6) (w 0x1a0c28a80991132 0x1b040e280e70c76 0x1c25380330156 0xd600d800f0002))) (q (q (w 0x1c3c46a8bd110a5 0xcc0558c450e9e 0x266c00d800f094e 0x198201cc035000e) (w 0x126417080090506 0x1a40a98853021a 0x1e8c00e870900ba 0x24a4338898f03f6)) (q (w 0x264401a899b0072 0x1b040e280e70006 0x6c25380330156 0x260078001000e) (w 0x40a288b3001d 0x13ac132401b800e 0x3c0a28673127e 0x1a6a019c0070002)))))) (q (q (q (q (q (w 0xd62ae8e5d06ba 0xed41d6803d1e25 0x3fea01cc333068e 0xee08b84810a0a) (w 0xb8412a82891b79 0xf403a8138807b 0xd41b98e74807b 0x3c00482df0072)) (q (w 0xd1c01a40398002 0x262c0138e75112e 0x138402b89270072 0x24003826505be) (w 0x9e00780010d82 0x1b040138e51127d 0x400781c50066 0x7e001801e804f))) (q (q (w 0x51413284eb038a 0xb7c0008007094e 0x1a45fc4033801e 0xf9c2b883cb0b7e) (w 0x145444f889d107e 0x19c40fb81ff0bda 0xc34b80330366 0x13ac16f8009038a)) (q (w 0x1c253814504ca 0x244a019c001001e 0xd616f8efb0ab6 0x15c42df806906f1) (w 0x236443081ff07ce 0x7dc01a89bf136a 0x13ac019801f0ce2 0xc003826505be)))) (q (q (q (w 0x400781c5028a 0x9200fc009094e 0xf3419c83450446 0x2c645c98b950f52) (w 0x39c1f38c7f1456 0x127c17583ef022e 0x400189471276 0x7c00489211292)) (q (w 0xc9c6d64025804e 0x16fc3cd87a107ce 0x251458e8beb0ae2 0x251c012830b0ce2) (w 0x4001801f1276 0x2401380e7093e 0x1b0436180e0803f 0x3c0008027003e))) (q (q (w 0x1ff4017897c803f 0x1d6c3ae87af1076 0x96004801f1bf6 0x2440e585050119) (w 0x26fc4e489a907ce 0x194c4fd40278196 0xf1c039870f16f2 0x51402f8e5d0e9e)) (q (w 0x10a019c33f022e 0x16cc005842f1a92 0xc4db889f16f2 0xd60048001001e) (w 0x20b42df8b6515d1 0xec12c82370152 0xd41f38cfb1d7a 0x72c2828d1906ba))))) (q (q (q (q (w 0x45c17580cb072a 0x37c00f833f0012 0x2fdc11182c4806b 0x1fac1cd8d8113fe) (w 0x1d643b587070e8e 0x45c30c8e830b6e 0xe61758cfb07ce 0x17403489fb10a9)) (q (w 0xc34357851b13d2 0x1cfc01c827116f2 0x18ec67d8ad90dbe 0x354071811705d6) (w 0xf9c06f889b1342 0x18ac248865e8077 0x2de417082a50016 0x226c01d81bb00e6))) (q (q (w 0x34406f8035133e 0x7140a280270066 0xc00480cb001e 0x9400f833f0002) (w 0x945f88000804b 0x1d1c139839a804b 0xe472f85b70ed6 0x35456c86df0e7e)) (q (w 0x18ec67d8e3701c6 0x260c19f811705d6 0x18ac005403387ce 0xb843e0865f006b) (w 0x21442a0846d0932 0x225c4c58033038e 0x26044c185f1014e 0x3c0e2863b005e)))) (q (q (q (w 0x400180cb003e 0x2fc40048117004a 0x400382490002 0x19640538012804b) (w 0x18ec49580b11342 0x7c28584a7001e 0x4e00080030012 0x162a019c33f148d)) (q (w 0x1ea441981591946 0x39c24f80990e12 0xe628385130d06 0x71c28d88c91091) (w 0x24c404c8039013a 0x144c2838033125e 0x18ec00080030d06 0xcfc073849f001e))) (q (q (w 0x4c065801f0012 0x81c0064033804a 0x6445518005125a 0x5e423880691a26) (w 0x65c127856b1092 0x150407384a717a2 0xb5428a889103b2 0xcfc2a08da30472)) (q (w 0x7141f38a09021a 0x4c073849f001e 0xc4258939125e 0xcc004801f004a) (w 0x381c01a400d8002 0x150424c87c104f2 0x6fc0e388911092 0x212c49c800d0376))))))))) (q (q (q (q (q (q (q (w 0x71400480130066 0x9400f8001001e 0xe7c6108152801b 0x4e04c876d0e12) (w 0xcfc073863b0d06 0x34007801f004a 0x74193879a8067 0x26d42b88eb30b7e)) (q (w 0x130c0738977137e 0xcc00d830b0006 0x343388009004a 0x146c773401b8002) (w 0x258c44f8859013a 0x232442b401d8c76 0x146c190822117ee 0x7463f89d3021a))) (q (q (w 0xc04c87a90fce 0xcfc073849f0c76 0x1a0c0e381bf0ce2 0x2401285070a26) (w 0x7c006801b1166 0x1c000800f028a 0x16fc3c08b68803b 0x23641f387a30092)) (q (w 0xc26189bf136a 0x19c400d801d1166 0x5140038025001a 0x36000800f0012) (w 0x267c497802d014d 0xc0a2863b136e 0x7c007800d0d82 0x96a00dc0010012)))) (q (q (q (w 0x1414022401d822e 0x32c00e89311256 0x24007800d0d82 0x6e00d801f0002) (w 0x6fc4d080a71255 0x7c31d801b0396 0x24007800d0d82 0x9c49c401b8002)) (q (w 0x1ad400f80030036 0x3c000800d0d82 0x39c009401b8012 0x18ec003802f017a) (w 0x400d830b001e 0x4e341801f067e 0xf47be81070029 0x58420540158f32))) (q (q (w 0x31fc65183cb0296 0x1e043d48833133a 0x127c07380990ce2 0x2431d83e7017a) (w 0x267c0e386830616 0x544d0895b0006 0x6ec0a283c700e6 0x72c00381c50036)) (q (w 0x400686c10026 0x3122004c01f001e 0x1b0400489a90a16 0x3c000800d0d6a) (w 0x361fc80008013 0x4009c6730041 0x3aac58040158012 0x1d1c00dc2eb05fa))))) (q (q (q (q (w 0x2b0c75a81190236 0x148c288833f06ca 0x640038009011e 0x3400a802f1316) (w 0x34e2006c0010012 0xc43e898109ca 0xd743564015838a 0x1ec4306875d062a)) (q (w 0x3c35a84c11aba 0x2404783e70002 0x762b882eb000e 0x2dfc1038d2d0fdd) (w 0x1aac16a860d07d6 0x2404780030472 0x1ad467681c5000e 0x2be200fc00f0002))) (q (q (w 0x6c0e684850022 0x10408c811b10a2 0x15142888897003a 0x23c1f3801f0a36) (w 0x25fc2df801914ce 0x21d419f80150ce2 0x34009802f000e 0x36000800f0012)) (q (w 0xac017820510e9 0x240078001001a 0x19c4000400d800e 0x4e285800c8023) (w 0x4340148aad10d9 0xb7c008887b0092 0x1b04006808f10de 0xac102887d038a)))) (q (q (q (w 0xc00780070026 0x12a00ac0090002 0x34544ef8bc5008e 0xf6c0bc87c10362) (w 0x368c506800b0472 0x19fc2a088891c0e 0xdc44380d10e4e 0x71436081fd0d4e)) (q (w 0x124086801510fe 0x21f4047801110f6 0x1c009802b040a 0x240008003001e) (w 0x1a344b04019801a 0xb8c5fb87e70fb6 0x6443683210442 0x15c402485bf021a))) (q (q (w 0xcfc008887b0796 0xc102887d002a 0xac047800d093e 0x400380090026) (w 0x8ac18e4001801e 0x260578096800f 0x19e2006c6c705e5 0x433d400f8002)) (q (w 0x4e000890a8023 0x83200ac00106ed 0x18ac13440198002 0x7600083568037) (w 0xc2200fc0010439 0x40f340218002 0x9e000863e804b 0xe1a014c001055d)))))) (q (q (q (q (q (w 0x41a4402b8002 0xbe00086da805b 0x3ea019c00101e9 0x408140358002) (w 0xe60008334806f 0x41201dc0010d9d 0x41bf403d8002 0x1060008654807f)) (q (w 0x85a021c00102f5 0x400b40458002 0x11e0008698802f 0xe12025c0010af5) (w 0x4c4e640018002 0xf601e85ce80ab 0x37aa02bc0750d01 0xcdc3458719018a))) (q (q (w 0x16653f841905e2 0x103202fc0131311 0x2662030c3cd19b2 0x1b2c6d4406785b6) (w 0x18ec1ca8fb11086 0x26240a284ed0d2e 0x1940a740699332 0x2d0c39c84ff0dbe)) (q (w 0x1c2c18a8c270cce 0x88c11289f513fa 0x1c043b5876d0ede 0x71c2c482c10746) (w 0x255405d802880cb 0x7644ca826713ce 0xa84379809280d7 0x2cc6ff896d07ca)))) (q (q (q (w 0x1bd4404806111da 0xe8c3b7877115ee 0x22f442f81c7090e 0x14e4086811300d6) (w 0x18ec013891d0312 0xa46e6824680c3 0x99c03589550ec6 0x7640138539132a)) (q (w 0x184032406b923a 0x2ac44de806b10be 0x51a030c63b138a 0x2ecc38683411012) (w 0xd7c305810d02ae 0x217c0e3806106ba 0x24740c4806b117a 0x2ac44de802703b2))) (q (q (w 0xb2412540618c76 0x70c5df406580f2 0x6c40bc89fa80e3 0x75409e809500de) (w 0x1ce008898880df 0x1d628385130ed1 0x1ca03ec7ed1379 0x2064d3807f8a16)) (q (w 0x173c041c01f0559 0x50409f8027063e 0x75c09383aa8113 0x11c125408d8072) (w 0xcc01e40918452 0xf600980808067 0x2212049c00f1365 0x11c01040958086))))) (q (q (q (q (w 0x25e01c8033011a 0x5b404cc077123d 0x138c0ef809b82ce 0x26ca04ec037007a) (w 0xf204fc00f0026 0xd46ed40a19a4e 0x220c09088848147 0x29601e808f0142)) (q (w 0x173a053c0150079 0x1c1a02bc05700de 0x1be28385130622 0x32c01e855102b2) (w 0x35c2054c3650616 0x144c779876908ee 0x32c01e85510a0e 0x3944b683650616))) (q (q (w 0x32c42f88bd0152 0x26241e589c50616 0x9c29d80568157 0x2ac0378d8080af) (w 0x262402b885f038e 0x32c01e85510022 0x1be1b289c50616 0x2940378fb100e5)) (q (w 0x20ec03a406f813e 0xf42a8875d00eb 0x253a055c30b0196 0xf4090806f014e) (w 0x3ec4044893680df 0xf449b8e811312 0x1be01e806f0242 0x2c3468282430571)))) (q (q (q (w 0x71c3ba8711194e 0x2a461380e500ea 0x22f41b280ab038e 0x22402b893710be) (w 0x444c4800d129e 0x2714052803d0aa2 0x14243a9400d92e6 0xd94732812d0a2e)) (q (w 0xf42a8806d0686 0x25cc4e28683028a 0x21a02bc937114e 0x544a780571d02) (w 0x29401e800d114e 0xf403785bb0d22 0x340098998801b 0xdc04d400d80aa))) (q (q (w 0x221201bc1df09c6 0x1440514055813a 0x141c02c40518002 0x1e243c085f90eba) (w 0xbc02e840d17f2 0x10e41f38049021a 0xf2c0bf803d0ae2 0x3f6c04f86830a26)) (q (w 0xac47f4059801a 0xae0258c93005e 0x1564025cc7d0b9d 0x257c5ab80770c9e) (w 0x3c16584b90c52 0x43461e893680bb 0x1744de804900b2 0x1440158025003a))))))) (q (q (q (q (q (q (w 0x27140fe809f007a 0x26244428043129e 0x26247d8800d00aa 0x7402e404380aa) (w 0x3ec4028802b004a 0x262402185bf137a 0x27c01e888500aa 0xc640278a5c8087)) (q (w 0x13e4fa8a150b6e 0x16dc18c859d14b9 0xb12028c9f5142a 0x1d7c1ce8743115e) (w 0x1f6476783d11ed2 0x10e4028876b1042 0xd9408b809f0ae2 0x210c29385290d06))) (q (q (w 0x16545e54055801a 0x1d7425540598b2e 0x3b6462c883b0656 0x2084767851300b2) (w 0xd9408b857100a2 0x210c24f809f0d06 0xfa42054051801a 0x36040a68f7f0916)) (q (w 0x14402a40599d66 0x323457d8c9480a3 0xe7445782c500ab 0xd9400681170d06) (w 0xf2c02c405d8e86 0x1747b48055161a 0x144c767875f0832 0x2084383877f0f36)))) (q (q (q (w 0x26f425c804f0ed6 0x210c294852700a2 0xf42a8811706ca 0x1a0c4b989c5013e) (w 0x10c00680111312 0xc7c0228fba801b 0x10e5de80330042 0x10e02180070049)) (q (w 0x847dd807b0065 0xab4023801d003e 0x3ec400689370086 0x253a006c0111312) (w 0x4c01e800d002a 0x56029816c801b 0x273200ec095129d 0x23a006c013001a))) (q (q (w 0x327a00fc8850142 0x42441983ff0fb6 0x7a021ce611d3e 0x3c208404f8026) (w 0x14e02b804e80a3 0x15ac019818b0b9d 0x14ec02d802701ae 0x217c0f7847d137a)) (q (w 0xe5431d86cb1fde 0x26cc2f789c50d2e 0x444c48365001a 0x22a013c00f007a) (w 0x27f452e8b431dd2 0x1a0c3b5876d142a 0x9c02ac00d0bde 0xd9402980111312))))) (q (q (q (q (w 0x32c4d989c5126e 0x229a013c00f009e 0x259459b83430112 0x26cc2f78683002e) (w 0x4c013800f001a 0x10a029c999004f 0x14c00189910b7a 0x263c00686830bde)) (q (w 0x24a40078365004e 0xd042cf4043804e 0xd7459b8ea1066e 0xe5c6218221063a) (w 0x19c30785bd0ae2 0x263c00686830bde 0x5c18580271326 0x19200bc00f0086))) (q (q (w 0x4c4a74027840e 0x145401d85008087 0x293c008805f0796 0x13c00989c5126e) (w 0x17bc065863b0aa2 0x3401e8017013e 0x4c62e404f801e 0x13c00b830b0086)) (q (w 0x263c3628e908087 0x25044cc8067001a 0x3c021803d002e 0x5c7c3800c802f) (w 0x8b4013885e8087 0xccc012884f17be 0xec01589bd100a 0x1a0c065803d08fa)))) (q (q (q (w 0xd944c48885138a 0x344d985ef126e 0x26247d8800f0022 0x1dc7e140278022) (w 0x7ac00080a31a8a 0xf443d84e7006a 0x264051402b801e 0x601e84e70002)) (q (w 0xac000804310f9 0xa4a000c0270006 0x77c03c80411a82 0x1c442c887d09ce) (w 0x260444f8c6100aa 0xf41b28043118e 0x89a015c003001a 0x29a41b38361057e))) (q (q (w 0x317c730826d034e 0x1440158931125e 0x3401380030002 0x24da000c0110196) (w 0x5c25a803d00d2 0x9e0008011001a 0xc00680631355 0x2afa015c00f002e)) (q (w 0x3da440586170b86 0x231c1b2800d066e 0x210c29385290086 0xbc44054041802e) (w 0x149c02088fd0046 0x260442185130a52 0x45c0158043118e 0x8e001800d002e)))))) (q (q (q (q (q (w 0x8c4968f87125d 0x40658017001a 0x3c00880270006 0xd74016826c8003) (w 0x3404683ab04e2 0xe01c803d03ca 0xc00483a71709 0x16f42b8843918b2)) (q (w 0xebc00686830c1e 0x33cc37d40038072 0x13427685b90562 0xeac12f82330122) (w 0x18ec34b808d012e 0x79400b800d096a 0x22011c039007a 0xc4de80230032))) (q (q (w 0x262424f8515114e 0x24dc4d981450022 0x5c00e894f138a 0x6009800f0002) (w 0xc8418e80831f75 0x229c7c489bd0462 0x262401d85150fce 0x26cc00080170022)) (q (w 0x6009800f001a 0x2a001cd27134d 0x14e448e846d0036 0x24dc03089cd0d76) (w 0x262400f858f1332 0x269c4e880cb0022 0x447e2800100fe 0x5400884e88013)))) (q (q (q (w 0x2425a855103a6 0x12a005c885006a 0xbc03b864f0a82 0x444c48049021a) (w 0x24049800b134e 0x2e000888513a2 0x14444d380371109 0x229c043800b114e)) (q (w 0x124039400b8016 0x24dc00581170126 0xe3400340098012 0xcc0128020800f) (w 0x2401889d08017 0x2c7d8400d8002 0x26240068005008a 0x244e880070022))) (q (q (w 0xe4401f40058002 0x269c00887ec800f 0x26f44e889990b42 0x1f2004c001000a) (w 0xc005c011000a 0x217a001c999110a 0x2c4d38ee300d6 0x27444d980110e8a)) (q (w 0x27340018999000a 0xe000800f0012 0x229c00885150e89 0x26f2001c0050006) (w 0x269c4e880051c52 0x217a004c0010016 0x229c4278035000e 0x26f401d8515100a))))) (q (q (q (w 0x244e6888513a2 0x1400887451366 0x1c22006c00f0002 0x1a00aca050dc6) (w 0x3b8c00a885f01a2 0x229c4de89d1149e 0x1d1449b800d0a2a 0xc4d980050022)) (q (w 0x40078009139a 0xb4c0428290800f 0xa40128261008e 0x71c42f839109da) (w 0x27440048541000e 0x12d400589a7137a 0x3428a88a7028a 0xc00280110e8a))) (q (q (w 0x26f2001c001001e 0x1400189d106a2 0x2742001c0130002 0xb9c7d840018002) (w 0x40398081129e 0x130006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h46 h58 h59 h62 h64 h79 h92 h100 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z849 1) 21),(R u36 Z1822 36),Z2795⟩,⟨⟨Z285,Z3935,Z285,Z285⟩,(R u85 Z1104 85),Z2025,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z500,(R (R Z4031 u20 20) u60 60),Z500,Z500⟩,(R Z1313 u58 58),(R u101 Z2317 101),Z3424⟩,⟨⟨(R u46 Z675 46),Z4117,(R u46 Z675 46),(R u46 Z675 46)⟩,Z1588,Z2560,Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R u101 Z1892 101),Z2830⟩,⟨⟨(R u79 Z344 79),Z3955,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1145 21),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4050,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2387,Z3488⟩,⟨⟨(R u79 Z763 79),Z4135,(R u79 Z763 79),(R u79 Z763 79)⟩,(R Z1630 u64 64),(R Z2616 u59 59),Z3712⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1018,(R u101 Z1938 101),Z2875⟩,⟨⟨Z405,Z3995,Z405,Z405⟩,Z1202,(R (R Z2195 u44 44) u59 59),Z3307⟩,⟨⟨Z558,Z4069,Z558,Z558⟩,(R u62 Z1515 62),(R u79 Z2418 79),Z3547⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,(R u101 (R u65 Z1692 65) 101),(R u36 Z2653 36),Z3757⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3917,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1061 85),(R u101 Z1988 101),Z2911⟩,⟨⟨Z472,(R Z4012 u60 60),Z472,Z472⟩,Z1226,Z2261,Z3327⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1557,Z2480,Z3591⟩,⟨(R u79 Z811 79),Z1765,(R u37 (R u21 Z2710 21) 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,Z901,(R (R u36 Z1839 36) u44 44),(R Z2803 u126 126)⟩,⟨⟨Z289,Z3941,Z289,Z289⟩,(R u85 Z1109 85),Z2031,(R u57 Z3117 57)⟩,⟨⟨Z509,Z4036,Z509,Z509⟩,(R (R Z1335 u89 89) u92 92),(R u62 (R u46 Z2339 46) 62),Z3433⟩,⟨⟨Z705,(R Z4121 u60 60),Z705,Z705⟩,(R u79 Z1595 79),(R Z2566 u58 58),Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z959 u20 20),(R u101 Z1898 101),Z2839⟩,⟨⟨Z359,Z3960,Z359,Z359⟩,(R u85 Z1166 85),(R u46 Z2124 46),Z3247⟩,⟨⟨(R u79 Z543 79),Z4055,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1470,Z2399,Z3500⟩,⟨⟨(R u79 Z767 79),Z4140,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1647,Z2626,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1034,(R u37 Z1959 37),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z434 65),Z3999,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2214,(R Z3311 u126 126)⟩,⟨⟨Z567,Z4073,Z567,Z567⟩,Z1521,(R u79 Z2426 79),Z3564⟩,⟨⟨Z795,Z4160,Z795,Z795⟩,(R u36 Z1724 36),Z2675,Z3761⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3922 u20 20),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨Z478,(R Z4018 u20 20),Z478,Z478⟩,Z1232,(R Z2270 u100 100),Z3337⟩,⟨⟨(R Z615 u92 92),Z4092,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1566,(R Z2484 u110 110),Z3613⟩,⟨Z815,(R u36 Z1774 36),(R u101 (R u85 Z2736 85) 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,(R (R u36 Z1844 36) u44 44),Z2812⟩,⟨⟨(R Z296 u69 69),Z3945,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z2047,(R u62 (R u46 Z3168 46) 62)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,Z1358,(R u62 (R u46 Z2345 46) 62),Z3439⟩,⟨⟨(R Z721 u110 110),Z4126,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u79 Z1599 79),Z2595,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R u46 (R u37 Z1907 37) 46),Z2850⟩,⟨⟨Z374,Z3984,Z374,Z374⟩,(R u85 Z1170 85),(R u122 Z2159 122),(R Z3261 u125 125)⟩,⟨⟨Z547,Z4059,Z547,Z547⟩,(R (R Z1496 u89 89) u125 125),Z2409,Z3517⟩,⟨⟨(R u79 Z772 79),Z4144,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1656,(R (R Z2642 u113 113) u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3907,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R u37 Z1970 37),Z2894⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,Z1218,(R (R Z2220 u105 105) u123 123),(R Z3316 u126 126)⟩,⟨⟨(R Z587 u44 44),Z4078,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1537,Z2435,Z3570⟩,⟨⟨(R Z801 u15 15),(R Z4166 u60 60),(R Z801 u15 15),(R Z801 u15 15)⟩,Z1729,Z2682,Z3767⟩⟩,⟨⟨⟨Z175,Z3926,Z175,Z175⟩,Z1076,Z2011,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z488,(R Z4023 u20 20),Z488,Z488⟩,(R u57 Z1248 57),Z2276,Z3384⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4096,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R Z1579 u15 15),(R u57 Z2490 57),Z3617⟩,⟨Z819,Z1785,Z2765,Z3794⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z924,(R u37 (R Z1888 u5 5) 37),Z2816⟩,⟨⟨Z333,Z3951,Z333,Z333⟩,(R u21 Z1140 21),Z2057,Z3231⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,(R (R Z1366 u28 28) u59 59),(R u46 Z2351 46),Z3449⟩,⟨⟨(R u79 Z756 79),(R Z4130 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1614,Z2604,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,Z983,(R u101 Z1932 101),Z2858⟩,⟨⟨Z400,Z3988,Z400,Z400⟩,Z1190,Z2188,Z3297⟩,⟨⟨Z554,Z4064,Z554,Z554⟩,(R u62 Z1507 62),Z2414,Z3524⟩,⟨⟨(R u79 Z776 79),Z4149,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2646 u113 113) u123 123),Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1048 21),Z1983,Z2907⟩,⟨⟨Z465,Z4008,Z465,Z465⟩,Z1222,Z2253,Z3321⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4084,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1548 u126 126),Z2467,Z3577⟩,⟨(R u79 Z807 79),Z1756,Z2691,Z3775⟩⟩,⟨⟨⟨Z184,Z3931,Z184,Z184⟩,(R u21 Z1081 21),Z2019,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z496,(R Z4027 u20 20),Z496,Z496⟩,Z1305,(R u46 (R u37 Z2285 37) 46),Z3408⟩,⟨⟨(R u79 Z648 79),Z4102,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1584,Z2545,Z3632⟩,⟨Z830,(R Z1812 u100 100),(R u62 Z2771 62),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1825 36),Z2798⟩,⟨⟨Z286,Z3936,Z286,Z286⟩,(R u85 Z1106 85),(R u36 Z2028 36),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z501,(R Z4033 u20 20),Z501,Z501⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3427⟩,⟨⟨(R u46 Z684 46),Z4118,(R u46 Z684 46),(R u46 Z684 46)⟩,(R u79 Z1589 79),(R Z2562 u58 58),Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u101 Z1894 101),Z2832⟩,⟨⟨(R u79 Z346 79),Z3956,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z539 79),Z4051,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1393 u89 89) u123 123),Z2388,Z3489⟩,⟨⟨(R u79 Z764 79),Z4136,(R u79 Z764 79),(R u79 Z764 79)⟩,(R (R Z1631 u28 28) u64 64),(R Z2618 u59 59),Z3713⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1203 u20 20),(R Z2196 u59 59),Z3308⟩,⟨⟨Z562,Z4070,Z562,Z562⟩,(R u62 Z1516 62),(R u79 Z2421 79),Z3550⟩,⟨⟨Z791,Z4155,Z791,Z791⟩,(R u101 (R u65 Z1698 65) 101),(R u36 Z2659 36),Z3758⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3918,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨Z473,Z4015,Z473,Z473⟩,Z1227,Z2262,Z3328⟩,⟨⟨(R Z612 u92 92),Z4089,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1558,Z2481,Z3598⟩,⟨(R u79 Z812 79),(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,(R (R u36 Z1840 36) u44 44),(R Z2804 u126 126)⟩,⟨⟨Z290,Z3942,Z290,Z290⟩,(R u85 Z1110 85),Z2035,(R u57 Z3118 57)⟩,⟨⟨Z510,Z4037,Z510,Z510⟩,Z1341,(R u62 (R u46 Z2341 46) 62),Z3434⟩,⟨⟨Z718,Z4123,Z718,Z718⟩,(R u79 Z1596 79),(R Z2567 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,(R u101 Z1901 101),Z2840⟩,⟨⟨Z370,(R Z3981 u20 20),Z370,Z370⟩,(R u85 Z1167 85),(R u46 Z2135 46),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u79 Z544 79),Z4056,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u85 Z1475 85),(R Z2404 u15 15),Z3501⟩,⟨⟨(R u79 Z768 79),Z4141,(R u79 Z768 79),(R u79 Z768 79)⟩,(R Z1653 u92 92),Z2630,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),(R u37 Z1960 37),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,(R (R Z2217 u105 105) u123 123),(R Z3312 u126 126)⟩,⟨⟨Z570,Z4074,Z570,Z570⟩,Z1527,(R u79 Z2427 79),Z3566⟩,⟨⟨Z796,Z4161,Z796,Z796⟩,(R u36 Z1726 36),Z2677,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1068 85),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨⟨Z479,(R Z4019 u20 20),Z479,Z479⟩,(R u57 Z1239 57),(R Z2271 u100 100),Z3339⟩,⟨⟨(R Z616 u92 92),Z4093,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1571,(R Z2485 u110 110),Z3614⟩,⟨Z816,(R u36 Z1775 36),(R u101 (R u85 Z2742 85) 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R u37 Z1873 37),Z2813⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3946,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1130 21),Z2051,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R (R Z1363 u28 28) u59 59),(R u62 (R u46 Z2346 46) 62),Z3443⟩,⟨⟨(R Z723 u110 110),Z4127,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1601,Z2598,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R u46 (R u37 Z1910 37) 46),Z2851⟩,⟨⟨Z378,Z3985,Z378,Z378⟩,(R u85 Z1171 85),(R (R Z2165 u105 105) u110 110),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z548,Z4060,Z548,Z548⟩,Z1500,Z2411,Z3519⟩,⟨⟨(R u79 Z773 79),(R Z4145 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,(R Z1657 u92 92),(R Z2643 u113 113),Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3908,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),(R u37 Z1971 37),Z2902⟩,⟨⟨Z460,Z4004,Z460,Z460⟩,Z1219,(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4081,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1538,(R u46 Z2437 46),Z3572⟩,⟨(R u79 Z804 79),Z1732,Z2684,Z3769⟩⟩,⟨⟨⟨Z178,Z3927,Z178,Z178⟩,(R u21 Z1077 21),(R u36 Z2016 36),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z489,(R Z4024 u20 20),Z489,Z489⟩,(R u57 Z1251 57),(R u46 (R u37 Z2278 37) 46),Z3385⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4097 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1580,Z2511,Z3618⟩,⟨Z821,Z1808,Z2766,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R u101 Z1889 101),Z2823⟩,⟨⟨(R u79 Z334 79),Z3952,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1142 21),(R Z2058 u100 100),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,(R (R Z1388 u89 89) u92 92),Z2382,Z3470⟩,⟨⟨(R u79 Z760 79),Z4132,(R u79 Z760 79),(R u79 Z760 79)⟩,(R Z1627 u28 28),Z2607,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,Z985,(R u101 Z1934 101),Z2859⟩,⟨⟨Z401,Z3989,Z401,Z401⟩,Z1191,(R (R Z2191 u44 44) u59 59),Z3298⟩,⟨⟨(R u79 Z555 79),Z4065,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1511,(R u79 Z2415 79),Z3525⟩,⟨⟨Z777,Z4150,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2647,Z3753⟩⟩,⟨⟨⟨Z139,Z3913,Z139,Z139⟩,(R u21 Z1052 21),(R u101 Z1985 101),Z2908⟩,⟨⟨Z469,Z4009,Z469,Z469⟩,Z1223,Z2255,Z3322⟩,⟨⟨Z595,Z4085,Z595,Z595⟩,(R Z1551 u126 126),Z2468,Z3578⟩,⟨(R u79 Z808 79),Z1757,(R Z2694 u100 100),Z3776⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3932,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1083 21),(R u36 Z2022 36),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z497,(R Z4028 u20 20),Z497,Z497⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),Z3412⟩,⟨⟨(R u79 Z656 79),Z4114,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u79 Z1585 79),Z2548,Z3635⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),Z2776,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),(R u36 Z1828 36),(R Z2800 u126 126)⟩,⟨⟨Z287,(R Z3937 u60 60),Z287,Z287⟩,(R u85 Z1107 85),(R u36 Z2029 36),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z502,Z4034,Z502,Z502⟩,(R u122 Z1332 122),(R u62 (R u46 Z2332 46) 62),Z3430⟩,⟨⟨Z698,Z4119,Z698,Z698⟩,(R u79 Z1591 79),(R Z2563 u58 58),Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,(R u101 Z1895 101),Z2837⟩,⟨⟨(R Z349 u69 69),Z3957,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3245⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,Z1447,Z2390,Z3491⟩,⟨⟨(R u79 Z765 79),Z4137,(R u79 Z765 79),(R u79 Z765 79)⟩,(R (R Z1632 u28 28) u64 64),(R Z2619 u59 59),Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3900 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1022,(R Z1957 u110 110),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z417 1),Z3997,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1205 u20 20),Z2201,Z3309⟩,⟨⟨Z565,Z4071,Z565,Z565⟩,(R u62 Z1518 62),(R u79 Z2424 79),Z3551⟩,⟨⟨Z793,(R Z4156 u60 60),Z793,Z793⟩,Z1712,(R (R Z2669 u20 20) u60 60),Z3759⟩⟩,⟨⟨⟨Z152,Z3920,Z152,Z152⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨Z474,Z4016,Z474,Z474⟩,Z1228,Z2265,Z3331⟩,⟨⟨Z613,Z4090,Z613,Z613⟩,Z1560,(R Z2482 u110 110),Z3608⟩,⟨(R u79 Z813 79),(R u36 Z1771 36),(R u37 (R u21 Z2719 21) 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z904 u20 20),(R (R u36 Z1842 36) u44 44),Z2806⟩,⟨⟨Z291,(R Z3943 u20 20),Z291,Z291⟩,(R u85 Z1111 85),Z2045,(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,Z1352,(R u46 Z2342 46),Z3436⟩,⟨⟨(R Z719 u110 110),Z4124,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1597,(R Z2590 u113 113),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨Z371,(R Z3982 u20 20),Z371,Z371⟩,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u79 Z545 79),Z4057,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u85 Z1481 85),(R Z2406 u15 15),Z3505⟩,⟨⟨(R u79 Z770 79),Z4142,(R u79 Z770 79),(R u79 Z770 79)⟩,(R Z1654 u92 92),Z2639,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3904,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),(R u37 Z1961 37),Z2890⟩,⟨⟨(R u65 Z443 65),Z4001,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R Z2218 u105 105),(R Z3313 u126 126)⟩,⟨⟨Z576,Z4075,Z576,Z576⟩,Z1529,(R u79 Z2428 79),Z3568⟩,⟨⟨Z797,(R Z4162 u60 60),Z797,Z797⟩,(R u36 Z1727 36),Z2678,Z3763⟩⟩,⟨⟨⟨Z172,Z3924,Z172,Z172⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨Z481,(R Z4020 u20 20),Z481,Z481⟩,(R u57 Z1242 57),(R Z2273 u100 100),Z3341⟩,⟨⟨(R Z617 u92 92),Z4094,(R Z617 u92 92),(R Z617 u92 92)⟩,(R Z1574 u15 15),Z2486,Z3615⟩,⟨Z817,Z1782,Z2753,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,(R u37 Z1875 37),Z2814⟩,⟨⟨(R u79 Z331 79),Z3947,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1131 21),Z2052,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z521,Z4043,Z521,Z521⟩,(R (R Z1364 u28 28) u59 59),(R u62 (R u46 Z2348 46) 62),Z3445⟩,⟨⟨(R u79 Z751 79),Z4128,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1606,Z2600,Z3680⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,Z979,(R u37 Z1911 37),Z2855⟩,⟨⟨Z379,Z3986,Z379,Z379⟩,Z1180,Z2170,Z3295⟩,⟨⟨(R u79 Z550 79),Z4061,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1501,(R u79 Z2412 79),Z3521⟩,⟨⟨(R u79 Z774 79),Z4147,(R u79 Z774 79),(R u79 Z774 79)⟩,(R Z1658 u92 92),(R (R Z2644 u113 113) u123 123),Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3909,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),(R u37 Z1972 37),Z2903⟩,⟨⟨Z462,Z4006,Z462,Z462⟩,Z1220,Z2250,Z3318⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4082,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1540,(R u46 Z2439 46),Z3574⟩,⟨(R u79 Z805 79),Z1737,Z2686,Z3773⟩⟩,⟨⟨⟨Z179,Z3929,Z179,Z179⟩,(R u21 Z1078 21),(R u36 Z2017 36),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z491,(R Z4025 u20 20),Z491,Z491⟩,Z1288,(R u46 (R u37 Z2281 37) 46),Z3395⟩,⟨⟨(R u79 Z645 79),(R Z4098 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u79 Z1582 79),Z2541,Z3619⟩,⟨Z822,Z1810,(R u62 Z2767 62),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u101 Z1890 101),Z2824⟩,⟨⟨(R u79 Z335 79),Z3953,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1143 21),(R Z2060 u100 100),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z533 u15 15),(R Z4047 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2383,Z3471⟩,⟨⟨(R u79 Z761 79),Z4133,(R u79 Z761 79),(R u79 Z761 79)⟩,(R (R Z1628 u28 28) u64 64),Z2613,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z988,(R u101 Z1935 101),Z2862⟩,⟨⟨Z403,Z3990,Z403,Z403⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z3299⟩,⟨⟨(R u79 Z556 79),Z4066,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1512,Z2416,Z3545⟩,⟨⟨Z788,(R Z4151 u60 60),Z788,Z788⟩,(R u37 (R u1 Z1677 1) 37),Z2648,Z3755⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z2909⟩,⟨⟨Z470,Z4010,Z470,Z470⟩,Z1224,Z2256,Z3323⟩,⟨⟨Z600,Z4086,Z600,Z600⟩,Z1553,Z2469,Z3579⟩,⟨(R u79 Z809 79),(R Z1760 u100 100),(R Z2696 u100 100),Z3778⟩⟩,⟨⟨⟨Z247,Z3933,Z247,Z247⟩,(R u21 Z1085 21),(R u36 Z2023 36),(R u122 Z3089 122)⟩,⟨⟨Z498,(R Z4029 u20 20),Z498,Z498⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2290 37),Z3415⟩,⟨⟨(R Z669 u69 69),Z4115,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1586,Z2553,Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),Z2791,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u36 Z1831 36),(R Z2801 u126 126)⟩,⟨⟨Z288,Z3939,Z288,Z288⟩,(R u85 Z1108 85),(R u36 Z2030 36),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,(R u122 Z1334 122),(R u62 (R u46 Z2335 46) 62),Z3432⟩,⟨⟨Z702,Z4120,Z702,Z702⟩,Z1592,(R Z2565 u58 58),Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z957 u20 20),(R u101 Z1896 101),Z2838⟩,⟨⟨Z353,(R Z3958 u60 60),Z353,Z353⟩,(R u85 Z1159 85),Z2117,Z3246⟩,⟨⟨Z542,Z4054,Z542,Z542⟩,(R u21 Z1449 21),Z2394,Z3495⟩,⟨⟨(R u79 Z766 79),(R Z4138 u60 60),(R u79 Z766 79),(R u79 Z766 79)⟩,Z1641,(R Z2620 u59 59),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,Z1958,(R Z2883 u64 64)⟩,⟨⟨Z429,Z3998,Z429,Z429⟩,Z1213,Z2205,Z3310⟩,⟨⟨Z566,Z4072,Z566,Z566⟩,(R u62 Z1519 62),Z2425,Z3563⟩,⟨⟨Z794,(R Z4157 u60 60),Z794,Z794⟩,(R u36 Z1723 36),Z2674,Z3760⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3921,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1065 85),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z475,(R Z4017 u20 20),Z475,Z475⟩,Z1231,Z2268,Z3333⟩,⟨⟨(R Z614 u92 92),Z4091,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1562,(R Z2483 u110 110),Z3610⟩,⟨Z814,(R u36 Z1773 36),(R u37 (R u21 Z2720 21) 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z906 u20 20),(R (R u36 Z1843 36) u44 44),Z2811⟩,⟨⟨Z293,Z3944,Z293,Z293⟩,(R u85 Z1112 85),Z2046,(R u62 Z3167 62)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,Z1355,(R u62 (R u46 Z2343 46) 62),Z3437⟩,⟨⟨(R Z720 u110 110),Z4125,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u79 Z1598 79),Z2594,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1905,Z2849⟩,⟨⟨Z372,Z3983,Z372,Z372⟩,(R u85 Z1169 85),Z2158,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z546,Z4058,Z546,Z546⟩,(R u85 Z1487 85),(R Z2408 u15 15),Z3506⟩,⟨⟨(R u79 Z771 79),Z4143,(R u79 Z771 79),(R u79 Z771 79)⟩,(R Z1655 u92 92),(R (R Z2641 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u37 Z1969 37),Z2893⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4002,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1217,(R (R Z2219 u105 105) u123 123),(R Z3314 u126 126)⟩,⟨⟨(R Z586 u28 28),(R Z4076 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1532,Z2429,Z3569⟩,⟨⟨(R Z799 u15 15),Z4164,(R Z799 u15 15),(R Z799 u15 15)⟩,(R u36 Z1728 36),Z2680,Z3764⟩⟩,⟨⟨⟨Z173,Z3925,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),Z2009,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z486,(R Z4021 u20 20),Z486,Z486⟩,(R u57 Z1245 57),(R Z2274 u100 100),Z3352⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,(R Z1577 u15 15),(R Z2487 u110 110),Z3616⟩,⟨Z818,Z1783,(R u62 Z2764 62),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z923,(R u37 Z1879 37),Z2815⟩,⟨⟨Z332,Z3950,Z332,Z332⟩,(R u21 Z1133 21),Z2053,Z3211⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,(R (R Z1365 u28 28) u59 59),(R u62 (R u46 Z2349 46) 62),Z3446⟩,⟨⟨(R u79 Z753 79),Z4129,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1608,Z2601,Z3684⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,Z982,(R u46 (R u37 Z1913 37) 46),Z2856⟩,⟨⟨Z382,Z3987,Z382,Z382⟩,Z1182,Z2181,Z3296⟩,⟨⟨(R u79 Z551 79),(R Z4062 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u62 Z1504 62),Z2413,Z3522⟩,⟨⟨(R u79 Z775 79),Z4148,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1659,(R Z2645 u123 123),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3910,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u37 Z1974 37),Z2906⟩,⟨⟨Z463,Z4007,Z463,Z463⟩,Z1221,Z2252,Z3319⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4083,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1543,(R (R Z2460 u44 44) u64 64),Z3575⟩,⟨(R u79 Z806 79),Z1755,Z2688,Z3774⟩⟩,⟨⟨⟨Z181,Z3930,Z181,Z181⟩,(R u21 Z1080 21),(R u36 Z2018 36),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z492,(R Z4026 u20 20),Z492,Z492⟩,Z1296,(R u46 (R u37 Z2284 37) 46),Z3403⟩,⟨⟨(R u79 Z647 79),Z4101,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1583,Z2542,Z3620⟩,⟨Z823,Z1811,(R u62 Z2768 62),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,(R u101 Z1891 101),Z2829⟩,⟨⟨(R u79 Z343 79),Z3954,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4049,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2385,Z3475⟩,⟨⟨(R u79 Z762 79),Z4134,(R u79 Z762 79),(R u79 Z762 79)⟩,(R (R Z1629 u28 28) u64 64),(R Z2615 u59 59),Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1016,(R u101 Z1937 101),Z2863⟩,⟨⟨Z404,Z3991,Z404,Z404⟩,Z1197,(R (R Z2194 u44 44) u59 59),Z3300⟩,⟨⟨(R u79 Z557 79),Z4068,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u62 Z1513 62),(R u79 Z2417 79),Z3546⟩,⟨⟨Z789,Z4153,Z789,Z789⟩,(R u37 (R u1 Z1678 1) 37),(R u36 Z2650 36),Z3756⟩⟩,⟨⟨⟨Z146,(R Z3915 u60 60),Z146,Z146⟩,(R u85 Z1060 85),(R u101 Z1987 101),Z2910⟩,⟨⟨Z471,(R Z4011 u60 60),Z471,Z471⟩,Z1225,Z2259,Z3325⟩,⟨⟨Z606,Z4087,Z606,Z606⟩,Z1554,Z2478,Z3589⟩,⟨(R u79 Z810 79),(R Z1762 u100 100),Z2700,Z3780⟩⟩,⟨⟨⟨Z284,Z3934,Z284,Z284⟩,(R u85 Z1103 85),(R u36 Z2024 36),(R u122 Z3090 122)⟩,⟨⟨Z499,(R Z4030 u20 20),Z499,Z499⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),Z3420⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,(R u79 Z1587 79),Z2554,Z3652⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1819 36),Z2792,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
