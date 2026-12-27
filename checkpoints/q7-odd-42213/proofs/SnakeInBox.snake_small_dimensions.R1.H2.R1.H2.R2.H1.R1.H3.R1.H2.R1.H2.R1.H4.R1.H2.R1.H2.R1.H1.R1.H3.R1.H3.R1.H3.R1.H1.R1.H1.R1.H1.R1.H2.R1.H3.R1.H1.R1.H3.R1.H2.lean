import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2722615 : Store4 := (node (node (node (node (node (lf 155655) (lf 11745419407) (lf 136903762043081) (lf 3547567)) (node (lf 7674638256168252850312) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3359063)) (node (lf 17044376608787) (lf 11953940561512800755716) (lf 66527500738633) (lf 138548129792016)) (node (lf 123705863938201) (lf 14966989007) (lf 141303956185305) (lf 139651399532616))) (node (node (lf 13221601413) (lf 12953460881) (lf 9150593986187708924056) (lf 3522847)) (node (lf 46732801187861) (lf 139100905906333) (lf 140202699612375) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 117661167575174) (lf 139104127590573) (lf 98966515908636)) (node (lf 11611185285) (lf 6510223377) (lf 17114816699) (lf 138553498501216))) (node (node (lf 9731907719) (lf 1098981675319574692) (lf 68725718605853) (lf 3309885)) (node (lf 117110136348821) (lf 17114341567) (lf 123710025179297) (lf 3252619)) (node (lf 8191210140627843104910) (lf 8560262142083443753096) (lf 1657385142991847472) (lf 123155906297886)) (node (lf 127555161342088) (lf 14430150867) (lf 9335178535360133824700) (lf 127555161342088))) (node (node (lf 112710479126669) (lf 12685107355) (lf 121510733455517) (lf 3424585)) (node (lf 1302663) (lf 106115691323553) (lf 13134568226422340206660) (lf 3539325)) (node (lf 53330676293661) (lf 14832738501) (lf 1859795) (lf 109964048269376)) (node (lf 15906250925) (lf 9003002017000365523092) (lf 141304358969537) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 123709622493337) (lf 3326223)) (node (lf 10403094675) (lf 103916399665309) (lf 53332689936415) (lf 3490135)) (node (lf 10404369013426366930962) (lf 117111478853765) (lf 15638241481) (lf 98966247473176)) (node (lf 106113677861009) (lf 13893165199) (lf 136905574121688) (lf 1736788))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 104576584825608357357961242) (lf 3326245)) (node (lf 117108257235091) (lf 1564735) (lf 9371954918371161129118) (lf 3391845)) (node (lf 8117288054694580748428) (lf 40136939708425) (lf 8523735119) (lf 117658213859356)) (node (lf 99517413499013) (lf 123709085556937) (lf 1711436586065690716) (lf 138553766936676))) (node (node (lf 9731907717) (lf 1564851) (lf 68725987057741) (lf 3375425)) (node (lf 7822230220957683957892) (lf 12819325087) (lf 9445746397716005191888) (lf 3449251)) (node (lf 35736342749213) (lf 1794255) (lf 1007667) (lf 138549069316126)) (node (lf 1532077) (lf 981902380739747986) (lf 1720444884832075838) (lf 1532077))) (node (node (lf 918828892453707908) (lf 35738222026805) (lf 123709890863261) (lf 3195211)) (node (lf 963857191877623942) (lf 869299194305052832) (lf 130307497681061) (lf 3506559)) (node (lf 53330676293649) (lf 14832738445) (lf 16980582645) (lf 125357211287616)) (node (lf 12684992653) (lf 188022797295698) (lf 141304224555201) (lf 12684992653)))) (node (node (node (lf 2483134469) (lf 4362477613) (lf 136904298930377) (lf 3490073)) (node (lf 46730922074131) (lf 106115557138589) (lf 69825364418639) (lf 3277149)) (node (lf 102814874558611) (lf 125908377182341) (lf 8389501029) (lf 117657945423896)) (node (lf 7084274890716363292816) (lf 1712209) (lf 8389615707) (lf 123159664394326))) (node (node (lf 11208351879) (lf 1482805) (lf 14698569883) (lf 3309867)) (node (lf 86321931657349) (lf 69823216705567) (lf 53332689952801) (lf 3285391)) (node (lf 1302559) (lf 114912455614661) (lf 16040706222) (lf 136349911810076)) (node (lf 1026919682631049348) (lf 941365585509941392) (lf 1711436585126035516) (lf 2080894))) (node (node (lf 13490004101) (lf 8120705077) (lf 68725718556701) (lf 3522881)) (node (lf 10671562887) (lf 17114325167) (lf 9445746397715736690848) (lf 3187075)) (node (lf 35736342749201) (lf 7315529805) (lf 1666398938913718322) (lf 116560312827956)) (node (lf 4094042157) (lf 1531274456545771540) (lf 1153061709118554302) (lf 4094042157))) (node (node (lf 927837190414786694) (lf 35738221977645) (lf 139103053717661) (lf 3342667)) (node (lf 2214797321) (lf 1153027620096835744) (lf 9003074085041039229092) (lf 98965710602256)) (node (lf 123705863954589) (lf 7449747535) (lf 16980549861) (lf 139650862661696)) (node (lf 1433647) (lf 14564384967) (lf 1157563659344150720) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 106114751783057) (lf 9150593986187843240136) (lf 3326235)) (node (lf 46731190542357) (lf 139101174472861) (lf 123710025195735) (lf 3408225)) (node (lf 1286173) (lf 47833655336967) (lf 8389500973) (lf 136349643374616)) (node (lf 55528894341157) (lf 6510223437) (lf 17114833147) (lf 139652339056726))) (node (node (lf 1122313) (lf 33538661720085) (lf 68725987057755) (lf 3506485)) (node (lf 117108257235077) (lf 106115691405471) (lf 12986944728738600452128) (lf 3457393)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 7449944145) (lf 105563719991326)) (node (lf 15637717129) (lf 5839167571) (lf 9445872513900345131228) (lf 15637717129))) (node (node (lf 7379382255801213173892) (lf 4094124083) (lf 105181121517887267174711324) (lf 3227975)) (node (lf 14429659271) (lf 11806208975238779502624) (lf 1876069) (lf 3416479)) (node (lf 35736342732825) (lf 7315496973) (lf 2007219) (lf 1474612)) (node (lf 7315365933) (lf 9003002018649834406084) (lf 141304359002361) (lf 7315365933))) (node (node (lf 6493974569610265067656) (lf 68723839311901) (lf 1826911) (lf 3424597)) (node (lf 10805780617) (lf 55531042054213) (lf 9003074085041038983332) (lf 117657408552976)) (node (lf 123705863954577) (lf 7449862223) (lf 16443547829) (lf 125357748158536)) (node (lf 7449468943) (lf 119311441764505) (lf 3350935) (lf 7449468943))))) (node (node (node (node (lf 141838207991812) (lf 16040452263) (lf 136903762043033) (lf 3383707)) (node (lf 7674638256168252833928) (lf 106115557187765) (lf 69825498701911) (lf 3408215)) (node (lf 32437673631771) (lf 117111747322053) (lf 8121032777) (lf 139647641436176)) (node (lf 106113677893777) (lf 16040730831) (lf 1153058410180968664) (lf 117661971955796))) (node (node (lf 11074183301) (lf 864788446912544912) (lf 6376104027) (lf 3326241)) (node (lf 46732801122309) (lf 7084401006900703232156) (lf 140202699579599) (lf 3539297)) (node (lf 88521223397525) (lf 117661570228358) (lf 130307430383788) (lf 105563585773596)) (node (lf 12148056197) (lf 123709085573321) (lf 2072701) (lf 139653010145376))) (node (node (lf 10268778631) (lf 1098981675319574676) (lf 53332555767885) (lf 3211583)) (node (lf 117110136283269) (lf 106115691307167) (lf 141302345490593) (lf 3375481)) (node (lf 1318945) (lf 181425459019852) (lf 1657384043480219696) (lf 125354929586206)) (node (lf 127555161325704) (lf 14698586323) (lf 9445872510601273245884) (lf 127555161325704))) (node (node (lf 95118293049477) (lf 16845873339) (lf 139103322218709) (lf 3457353)) (node (lf 14429708423) (lf 106115557105825) (lf 13134568226422340206628) (lf 3359103)) (node (lf 35736342700049) (lf 15906480325) (lf 1859763) (lf 116561118134336)) (node (lf 12684992677) (lf 9003002018649834291348) (lf 141304358772929) (lf 12684992677)))) (node (node (node (lf 9798992004) (lf 1450033) (lf 136903762026697) (lf 3326229)) (node (lf 1269907) (lf 139100906021045) (lf 69825498701855) (lf 3539287)) (node (lf 87421711769747) (lf 125907571875973) (lf 16712016073) (lf 105563317338136)) (node (lf 123705863905425) (lf 16040845519) (lf 140754200363224) (lf 136353669906516))) (node (node (lf 1105927) (lf 12148170899) (lf 14967087323) (lf 3162411)) (node (lf 99516339626131) (lf 69823350956091) (lf 9371950412022486253726) (lf 3424613)) (node (lf 8117414157133615939732) (lf 12101532530700077023300) (lf 8523735087) (lf 123155772080156)) (node (lf 125906229502117) (lf 114912724066449) (lf 1711436586065690684) (lf 139653278580836))) (node (node (lf 110510650499205) (lf 1564839) (lf 68725987057693) (lf 3408193)) (node (lf 10671562899) (lf 17114325179) (lf 8302034753247350751392) (lf 3473785)) (node (lf 53328528793629) (lf 14631420108) (lf 811091) (lf 139648580960286)) (node (lf 12483674284) (lf 1744981) (lf 1720444884831944766) (lf 12483674284))) (node (node (lf 9961593105863934074886) (lf 68723839311931) (lf 139103322218653) (lf 3244363)) (node (lf 1253401) (lf 1153027620231151792) (lf 130307766132901) (lf 83572547584016)) (node (lf 87045020344130017658339344) (lf 15906480269) (lf 16712114405) (lf 1572928)) (node (lf 15906349229) (lf 188022327492678) (lf 141303956119745) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 4362477585) (lf 123709622395033) (lf 3522841)) (node (lf 46731190509587) (lf 139101174472885) (lf 52232641437727) (lf 3211615)) (node (lf 837756402579759250) (lf 1026932878649892996) (lf 7315693645) (lf 123155503644696)) (node (lf 8264866511433774596240) (lf 53331750412361) (lf 8389615675) (lf 1753174))) (node (node (lf 13355835527) (lf 4094074917) (lf 9224371956933029675162) (lf 3326251)) (node (lf 99516339658901) (lf 69823216607263) (lf 1585320401457348688) (lf 3342703)) (node (lf 52231030431771) (lf 114912455614601) (lf 7449976937) (lf 138548935098396)) (node (lf 1433767) (lf 1008921229322158224) (lf 139105067180253) (lf 138555109113976))) (node (node (lf 10268844169) (lf 8120606745) (lf 68725718491165) (lf 3547567)) (node (lf 1302681) (lf 17114325151) (lf 9445746396616225063072) (lf 3219847)) (node (lf 53328528793617) (lf 6241755205) (lf 2056437) (lf 117659824472116)) (node (lf 7315267629) (lf 1531270608053633044) (lf 1153061709118423230) (lf 7315267629))) (node (node (lf 927837191354310790) (lf 35738221977629) (lf 9298167940976811344076) (lf 3359055)) (node (lf 1261025489527668744) (lf 1613893) (lf 8707908163813707907236) (lf 105562780467216)) (node (lf 106113677910169) (lf 6375989319) (lf 16980549845) (lf 116561655005256)) (node (lf 4228259887) (lf 999917878962176198) (lf 3227907) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 12953460909) (lf 8265118743802991411352) (lf 3522845)) (node (lf 46730922074117) (lf 103915996946589) (lf 140202833862875) (lf 3440993)) (node (lf 51129237069845) (lf 1468216364308684806) (lf 68726792429645) (lf 138548666662936)) (node (lf 55528894275589) (lf 6510223433) (lf 16980599003) (lf 125359358771296))) (node (node (lf 13745036271623) (lf 11363464594523139899412) (lf 53332555816989) (lf 3522869)) (node (lf 117110136316053) (lf 140200686117051) (lf 1585320401457250336) (lf 3482023)) (node (lf 10805829775) (lf 8560226109437932765320) (lf 7449747505) (lf 109961766567966)) (node (lf 96768164659336) (lf 6107603027) (lf 9445872513900345131196) (lf 96768164659336))) (node (node (lf 9887797121270329483268) (lf 8254890043) (lf 139103322218715) (lf 3342663)) (node (lf 1761433) (lf 106115691421873) (lf 59930162520133) (lf 3441021)) (node (lf 53328528777241) (lf 14027432133) (lf 2056419) (lf 136351522422836)) (node (lf 7315234829) (lf 8117540287063797563540) (lf 141304359002337) (lf 7315234829))) (node (node (lf 7674566190327676371080) (lf 68723570810925) (lf 53332690034775) (lf 3473749)) (node (lf 14563877001) (lf 46734143692805) (lf 1908841) (lf 123154966773776)) (node (lf 123708011454623) (lf 7449731087) (lf 16443416757) (lf 1638472)) (node (lf 11879702695) (lf 123709622509769) (lf 3416479) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 123709622493385) (lf 3178765)) (node (lf 1204243) (lf 106115557187741) (lf 53332690001951) (lf 3424599)) (node (lf 50029859676187) (lf 125907840344261) (lf 136904835899593) (lf 85772107743256)) (node (lf 123705863938193) (lf 14027448463) (lf 140754200461544) (lf 123159530176596))) (node (node (lf 13221666949) (lf 3959857203) (lf 6241869851) (lf 3227941)) (node (lf 83417800140907063963435012) (lf 9298023808194401632412) (lf 140202699579551) (lf 3342691)) (node (lf 103914654638235) (lf 1646665) (lf 138554371571884) (lf 109961632350236)) (node (lf 15369412773) (lf 114912858284177) (lf 68727732019293) (lf 1867876))) (node (node (lf 13490004103) (lf 1098977826827436180) (lf 68725987057749) (lf 3309887)) (node (lf 6641530511650192507012) (lf 140200686117039) (lf 141302345474265) (lf 3408249)) (node (lf 18144022470681) (lf 1695949) (lf 1007715) (lf 1294366)) (node (lf 163831125229612) (lf 14295916691) (lf 2089087) (lf 163831125229612))) (node (node (lf 918828891648401540) (lf 9224227824150620029082) (lf 123709890928797) (lf 3490121)) (node (lf 1761439) (lf 141300197728433) (lf 13134550210374361710628) (lf 3383707)) (node (lf 53328528744465) (lf 13758931085) (lf 1728691) (lf 117660629778496)) (node (lf 11611185293) (lf 1761367) (lf 141304224751841) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 4362477615) (lf 119311307448473) (lf 3408153)) (node (lf 1728659) (lf 139100906021021) (lf 69825364451415) (lf 3391835)) (node (lf 102815008792731) (lf 125908377247941) (lf 136355080077512) (lf 109961363914776)) (node (lf 123708011454617) (lf 16040714383) (lf 2056315) (lf 138552693194836))) (node (node (lf 4764803079) (lf 1532083) (lf 14832853147) (lf 3195179)) (node (lf 117108525670547) (lf 69823350956079) (lf 1843297) (lf 3457381)) (node (lf 8117414157133615939724) (lf 12101532530700077023240) (lf 1648386740299874350) (lf 125354795368476)) (node (lf 125905692565637) (lf 123709085556881) (lf 1711436586065559612) (lf 2031736))) (node (node (lf 10268778629) (lf 12752142502) (lf 68725718556749) (lf 3473729)) (node (lf 1253523) (lf 140200551866527) (lf 9445746397716005191840) (lf 3506553)) (node (lf 35736342749209) (lf 5436448837) (lf 811059) (lf 105565196386356)) (node (lf 1417261) (lf 51132995510293) (lf 1720444884026638398) (lf 1417261))) (node (node (lf 96217938927759) (lf 68723570860085) (lf 139103053717709) (lf 3260747)) (node (lf 18143619751945) (lf 1153027620231151776) (lf 130307497435301) (lf 85771570872336)) (node (lf 88521357631641) (lf 5436465223) (lf 16712114389) (lf 136352327729216)) (node (lf 15906218125) (lf 188022797295686) (lf 1157564759124410592) (lf 15906218125)))) (node (node (node (lf 4630814725) (lf 12953460911) (lf 136904298930329) (lf 3277083)) (node (lf 46732801122323) (lf 106115557073053) (lf 69825364418591) (lf 3318163)) (node (lf 981871590655615122) (lf 1630279) (lf 7315693613) (lf 125354526933016)) (node (lf 8265006124671490523280) (lf 5436465225) (lf 8523833435) (lf 136353804124246))) (node (node (lf 1368199) (lf 4094074901) (lf 1810525) (lf 3391797)) (node (lf 117108525703317) (lf 11732417495893935505438) (lf 12986944728738600452128) (lf 3408241)) (node (lf 10551960982613844549658) (lf 119310502109321) (lf 7449976913) (lf 139648446742556)) (node (lf 1368199) (lf 1008921229187940496) (lf 141304224653501) (lf 139654620758136))) (node (node (lf 13490069641) (lf 8120705049) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 14429708441) (lf 1581121) (lf 23757357155) (lf 3375485)) (node (lf 53330676293663) (lf 7315497029) (lf 2007267) (lf 123157382692916)) (node (lf 4094009381) (lf 12544200348022960848916) (lf 1153061708313116862) (lf 4094009381))) (node (node (lf 1187857) (lf 68723839311925) (lf 9298167940976811278492) (lf 3375445)) (node (lf 10805780629) (lf 46734412161093) (lf 9003056068993060733092) (lf 109960827043856)) (node (lf 123705863954585) (lf 7449731143) (lf 16980549813) (lf 117661166649416)) (node (lf 7449485359) (lf 123709622509781) (lf 3252619) (lf 7449485359)))) (node (node (node (lf 13221568645) (lf 11879686289) (lf 9150593986187843240088) (lf 3359007)) (node (lf 46732801155093) (lf 139100905971885) (lf 123710025162959) (lf 3473761)) (node (lf 33537319477269) (lf 118211393167559) (lf 68726792429613) (lf 139648178307096)) (node (lf 1315079681447600132) (lf 53331750363153) (lf 16980598971) (lf 1835104))) (node (node (lf 40133315338247) (lf 103915996881045) (lf 68725718605909) (lf 3522875)) (node (lf 99516339626117) (lf 12953575599) (lf 1585320401323032608) (lf 3359091)) (node (lf 14966595743) (lf 8560262138234951729288) (lf 1657385143260479568) (lf 116558836432926)) (node (lf 127555161342116) (lf 6107619411) (lf 9445872513900345000124) (lf 127555161342116))) (node (node (lf 86321394720901) (lf 94905178124558541550665754) (lf 123709890977949) (lf 3375433)) (node (lf 1302675) (lf 106115691421857) (lf 59930162520101) (lf 3473789)) (node (lf 35736342732817) (lf 14832771277) (lf 2056403) (lf 138550545711156)) (node (lf 11879686309) (lf 9003002018649834406036) (lf 141304359002305) (lf 11879686309))) (node (node (lf 7674638247921714299016) (lf 68723570810909) (lf 69825498701915) (lf 3490133)) (node (lf 119307280490633) (lf 55531042086981) (lf 8121032805) (lf 1179664)) (node (lf 88521223381137) (lf 100949364644900102929432590) (lf 2039929) (lf 136352864600136)) (node (lf 12819243183) (lf 136904298930391) (lf 3449251) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 16040452239) (lf 136904298930389) (lf 3326221)) (node (lf 1220755) (lf 139101174472891) (lf 69825498701903) (lf 3473751)) (node (lf 10404368998033204142098) (lf 125908377215173) (lf 16712016101) (lf 86871619387416)) (node (lf 123708011454621) (lf 16040714439) (lf 140754200461528) (lf 125358553464916))) (node (node (lf 13221798021) (lf 1482931) (lf 8255168603) (lf 3309861)) (node (lf 99516071190675) (lf 9298010295745849426076) (lf 8265145767599913156766) (lf 3375461)) (node (lf 6936696433977169445004) (lf 57729259987013) (lf 1957999) (lf 116558702215196)) (node (lf 15369281669) (lf 123709085573265) (lf 68726792364093) (lf 136354743648356))) (node (node (lf 84122371432581) (lf 1098981675319459988) (lf 53332555767837) (lf 3350935)) (node (lf 7822122132367603810436) (lf 140200686117023) (lf 123709890961569) (lf 3424633)) (node (lf 18144022470673) (lf 1794253) (lf 1007699) (lf 136350046027806)) (node (lf 1433773) (lf 14698602707) (lf 1720444884832075870) (lf 1433773))) (node (node (lf 918828892453732493) (lf 1548349) (lf 139103322218701) (lf 3162443)) (node (lf 1761415) (lf 141300197630113) (lf 13134568226422339960868) (lf 3441023)) (node (lf 53330676293657) (lf 15906611405) (lf 1126034062429536434) (lf 123158187999296)) (node (lf 15906218149) (lf 1540282755446358086) (lf 141304224751809) (lf 15906218149)))) (node (node (node (lf 4630585349) (lf 3288719377) (lf 136903762026649) (lf 3473689)) (node (lf 1220629) (lf 106115557138605) (lf 52232909938719) (lf 3178845)) (node (lf 120407194837147) (lf 117111747289221) (lf 1941613) (lf 116558433779736)) (node (lf 123708011454609) (lf 8781650092566125265038) (lf 8523849851) (lf 139652204838996))) (node (node (lf 1122439) (lf 1466515) (lf 14967070875) (lf 3244331)) (node (lf 117110136283283) (lf 69823350956063) (lf 53332690051153) (lf 3506533)) (node (lf 8117414157133615890572) (lf 12101532530700077006856) (lf 17047609550) (lf 1277980)) (node (lf 125906229436549) (lf 123709085524113) (lf 14020088513050138345532) (lf 2064508))) (node (node (lf 110511187370117) (lf 4362510361) (lf 51132995575837) (lf 3506497)) (node (lf 14429659283) (lf 12819226783) (lf 9445746397716005126304) (lf 3539321)) (node (lf 53328528793625) (lf 6241787981) (lf 679987) (lf 109963242962996)) (node (lf 3288703013) (lf 1531274456545771588) (lf 1153061709118554334) (lf 3288703013))) (node (node (lf 927828394321764486) (lf 68723570860061) (lf 121510330736797) (lf 3293515)) (node (lf 2214797333) (lf 1153027620231053472) (lf 9003074085041039229124) (lf 86871082516496)) (node (lf 106113677910173) (lf 6376005711) (lf 16712114357) (lf 138551351017536)) (node (lf 8707709976289488437388) (lf 14967054551) (lf 1157564759124213952) (lf 8707709976289488437388)))) (node (node (node (lf 9463472261) (lf 11879702673) (lf 136903761928345) (lf 3293467)) (node (lf 29139004497941) (lf 139101174472877) (lf 105785658228184424664121374) (lf 3375457)) (node (lf 981886983952621714) (lf 47834058006599) (lf 8389501005) (lf 1245208)) (node (lf 1351717) (lf 6510223439) (lf 8523833403) (lf 138552827412566))) (node (node (lf 1630343) (lf 3557072917) (lf 53332555817045) (lf 3424565)) (node (lf 99516071190661) (lf 12953575611) (lf 1585320401457348640) (lf 3441009)) (node (lf 10551960982613844549646) (lf 8560262142083443769540) (lf 7449976881) (lf 98966650126366)) (node (lf 15637733541) (lf 1728595) (lf 139104127525053) (lf 139654889193596))) (node (node (lf 13490135177) (lf 4228358203) (lf 105181121531399715726917660) (lf 3227973)) (node (lf 1253511) (lf 4362592305) (lf 1868003) (lf 3391869)) (node (lf 18143888220177) (lf 7315628109) (lf 2007251) (lf 125356405981236)) (node (lf 3020201997) (lf 1531274456545656852) (lf 1148555359906676926) (lf 3020201997))) (node (node (lf 44531361898505) (lf 68723839311917) (lf 9298154428528259072156) (lf 3391829)) (node (lf 14563877013) (lf 55530505183301) (lf 9003074083391570215076) (lf 116557896908816)) (node (lf 106113677910161) (lf 5302181903) (lf 16443547861) (lf 123158724870216)) (node (lf 7449600047) (lf 136903762043093) (lf 3326211) (lf 7449600047)))) (node (node (node (lf 11074117765) (lf 106114751766673) (lf 9150562459341049888920) (lf 3440927)) (node (lf 46731190509573) (lf 139100905971869) (lf 140202833862871) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 113263121064070) (lf 139104127590605) (lf 86871887822876)) (node (lf 12148121765) (lf 5436416017) (lf 17114816731) (lf 136354475212896))) (node (node (lf 40133852274697) (lf 846776247694688404) (lf 51133398294557) (lf 3178813)) (node (lf 117108525670533) (lf 12953575583) (lf 123710025212065) (lf 3391859)) (node (lf 10671579279) (lf 8560262142083443769480) (lf 1657385143260479536) (lf 117658348077086)) (node (lf 127554490237064) (lf 5839151123) (lf 9445872513899808129212) (lf 127554490237064))) (node (node (lf 95118293082253) (lf 12819341499) (lf 139103053766869) (lf 3408201)) (node (lf 1761427) (lf 141300197744829) (lf 59930162274341) (lf 3506557)) (node (lf 53328528777233) (lf 15906513101) (lf 2056371) (lf 139650057355316)) (node (lf 12685025453) (lf 9002984002601856041108) (lf 141304358969569) (lf 12685025453))) (node (node (lf 7674638256168252850316) (lf 68723570745373) (lf 53332690034719) (lf 3539285)) (node (lf 972865490711117960) (lf 55531042021381) (lf 7047258185) (lf 136349106503696)) (node (lf 106113677893785) (lf 14027448519) (lf 25233924200) (lf 138551887888456)) (node (lf 16040468655) (lf 123709622509721) (lf 3514795) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fe11f8559048d 0x6a605e81a90536 0x1ee605e81a3047d 0xfa23ddc58f0b95) (w 0x151c1e747bd8772 0xb140e547bf8b52 0x151c2e542bb8576 0x1f0e2f184d28f83)) (q (w 0x16fa3e2c6d90d51 0x1a022dfc5c30aa6 0x1f1e32e85c38dca 0x1a6436bc6d90dad) (w 0x12dc3e5c5a90f93 0x13cc2aa84f88f9b 0x1c6103807089e7 0x44a27cc55d0b9d))) (q (q (w 0xf6a091c1230112 0x16e21edc3e30aae 0x1f3e2b983e38b32 0x1b8a3e8c3b907a1) (w 0x1f5636a87d38dca 0x163c24a85ad0b96 0x1f66068800a8faf 0x1b5c35a47db8196)) (q (w 0x15a42ec83e28fbb 0x15bc2ba87b287c7 0x1dbc0bd87488fbf 0xb0c0e547e18f42) (w 0x105c3b942b98572 0x10343c547e3881e 0x1c3a3f1c7e30efa 0x1f8c38c870d0816)))) (q (q (q (w 0x105c20a87768fcb 0x1e7c209877c8fcf 0x104438947e78fce 0x1fa63f387190e1a) (w 0x1fae37186e50d85 0x1fb62cc85dd0b79 0x19d23f7c0bb07b9 0x15423f8c6810dca)) (q (w 0x1dba35ec6030d7a 0x1dc23f9c5e10bb2 0x1fce3f987b70bce 0x1fd60c681730e81) (w 0x1fde14985750fd9 0x1b8c3fcc6e50d2d 0x13323fec4bb0ff7 0xa742de47ff8bc6))) (q (q (w 0x12ea400c5db0b32 0x1a7c25d48038d2e 0x174a402c64f0bfe 0x1db2403c4a5058e) (w 0x1fcc3d987b50bba 0x202e285858a9013 0x1a64406c6d90ced 0x1d842848768901f)) (q (w 0x1d8420687629023 0x1fe63fc86809027 0x17ec40ac6990979 0x1a8434f48178cee) (w 0x201640282d88d3f 0x161a40cc58f0b8d 0x1b2433c481b8ad2 0x20762a385c68cf3))))) (q (q (q (q (w 0x1ff42e5481f87ce 0xc0e18183d89043 0x208e3c084130f45 0x1fba412c5990b75) (w 0x167413247ef8af6 0x20a60bf871e904f 0x1c9a415c19f0395 0x72a416c7210176)) (q (w 0x105c3ad482f8436 0xdac2e048318e9e 0x15bc2b4875c9067 0x20de2858588906b) (w 0x15cc3c54839906a 0x15cc3a8483b8ad2 0x1a54337483d8aea 0x20fe0e283430c62))) (q (q (w 0x2bc420c22b0485 0xddc1bd881e9087 0x207e0cf823e86ef 0x15d4422c2930b79) (w 0x7142fc8632908f 0xa7c2ba85bc8c67 0x212e2ce81ca9093 0x20b405980b50ea1)) (q (w 0x11c42b983dc905b 0x213e1138242909b 0x18d2428c1dd0395 0x1aec33d46358db2) (w 0x13f438a48538d5a 0x215e14f824290ab 0xf5a165c2cb0395 0x1a8433e4859902e)))) (q (q (q (w 0x21762ec858490b7 0x1d3242fc4450e35 0x1d8a430c755031a 0x1d92431c785031a) (w 0x1d9a432c791031a 0x16f2433c18102fe 0x5b43a044c38986 0x1b2436348698302)) (q (w 0x21b640686c490d7 0x10ca437c5950b95 0x18c40e248718b36 0x21ce2ac85b88c63) (w 0x174a43ac86d0afd 0x1f041f448778aa6 0x180e30186810dc6 0x15d442b46818d2e))) (q (q (w 0x33400546e3844e 0x1b6a43cc0d710af 0x112c2d6487b8d92 0x21fe2b6858890fb) (w 0x1e3a440c7d50b55 0x3fa441c7630bc2 0x102c2c448858162 0x55438348878ada)) (q (w 0x1a1636486849113 0x1b2433046e78dce 0x12ec19686618d36 0x22362cc85ce9117) (w 0x223e0f081e70385 0xa740e548918a4a 0x1f2c25948938516 0x22563e485ac8f97)))))) (q (q (q (q (q (w 0x20ac1224897897a 0x226e360866a9133 0x91244ec54509c5 0x120c1f3489f844e) (w 0x13be28f84ee9143 0xa3614682a10395 0x2082451c7fb0b95 0x17da410c2af0916)) (q (w 0x1b4433345f78bf2 0x13822fcc3430c0a 0x1aa41e786058a96 0x1a222fdc5fb0cee) (w 0x2ac42046778d42 0x1aa605586e28d13 0x16a2420c0bd0dc5 0x2841e848a58b1e))) (q (q (w 0x15bc2c248a7888e 0x22ae2c785ac9153 0x12f2456c39b0975 0x203c25b48af8f92) (w 0x22ce1cd84bc9163 0x72a44ac895096d 0x1a8433248b58b42 0x184e30086128ccb)) (q (w 0xbc417782950571 0xe8425d48b782de 0x22ee17c83ce9173 0x1b6a45ec0990e41) (w 0x151c1e848bf8cf2 0x1b6c33e88c18b5a 0x18dc31c85fd0bfe 0x17d42f980028bfb)))) (q (q (q (w 0x17d62b585848be7 0x1d5a31bc5110ef1 0x16a2461c74f05f2 0x89c12048c586aa) (w 0x4b6086812c918f 0x231a300c6010c75 0x93c3b041ab8356 0x18be31781c48c77)) (q (w 0x16a4464c8bf07a1 0x23362a385a89197 0xd0a467c54509c1 0xa0c0e5466b8cd6) (w 0xa6c14481ca91a3 0x2262469c7230513 0x16b244cc55f04c6 0x1aec35c48d58a8e))) (q (q (w 0x90a46bc69d0d73 0x78c12148d98046 0x15a42f3858491b7 0x198e35d866291bb) (w 0x1bd245ec09d1179 0x4ba46fc39b0742 0x148427848e180ba 0x23962a485ca91c7)) (q (w 0xba2473c80d0c19 0x2342b348e9857e 0x23b622384b691d7 0xf42477c2c10ba1) (w 0x16642e848f191ce 0x23d61dc88a091e7 0x175a2ffc5ff0dbd 0x42c09548f785a6))))) (q (q (q (q (w 0xfb43fc84ba8217 0xf14117856691f3 0x23f61fb858891f7 0x23fe35086af09cd) (w 0x21fa480c04700f5 0x11c41ee487f881e 0x111c40b88a69207 0x14442d449058772)) (q (w 0x146413d85aa920f 0x24262b5858884f7 0x2402485c20100f1 0x15c07f490180ba) (w 0x1622487c417121b 0x1b7c48349118ade 0x234614788d09227 0x1f2a0f1c1e30549))) (q (q (w 0x244248ac58f0896 0x22fc1e74911882a 0x172a48bc2f90b62 0x23f248cc495055e) (w 0x80403948fd8ada 0x80622887d080e7 0x15bc2c3491b8132 0x247e04380c6923b)) (q (w 0x902490c3fd0b0d 0x7842dd855f03ba 0x249622883d09247 0x161a473c8e701e5) (w 0x17ac493c56d080e 0x1c00280e89253 0x24b62ac824c9257 0x51404c88e707a5)))) (q (q (q (w 0x24be2f5892091cf 0x21ec35549318ade 0x24d627385ab1267 0x89c46cc8d9118d) (w 0x24e606f800a926f 0x77617881dd047d 0x24ee160849f0ba5 0x1fc63de87f107a1)) (q (w 0xa1614282950395 0x16b2478c8f101e5 0x24f622888c99192 0x250604c893f8b1e) (w 0x1ada4a1c197047d 0x6c12246b78d92 0xa124a2c0b701fe 0x251e17782f1057a))) (q (q (w 0xf544a4c8bf0b5d 0x253617e851b1297 0x1382355c6c90d55 0x13c44246c990a6) (w 0x253e28885aa90a7 0x24d617c85111269 0x1e5c3db84950e91 0x144447f867c92a3)) (q (w 0x1ab635d86ac91ff 0x914121825f03c5 0x1aee0fd82ee83c7 0xbb4178821f0571) (w 0x16b443d86c692a7 0x25562c7887b8afe 0x1b0a260c4c105dd 0x11444aa49578b86))))))) (q (q (q (q (q (q (w 0x1fae3f5857e92b3 0x255e2bf895707d1 0xadc0e5495b8772 0x257e086826492bb) (w 0x9324b0c6e70f79 0x1fac3dd49638582 0x6400d823e92cb 0x25a6047894292cf)) (q (w 0xf4249dc5e31275 0x2592436c57f10da 0xee43c9496b892a 0x7f4428496d8f12) (w 0x90c123822910a3 0x1f742a1424785e2 0x250c27347dd8b52 0x15542b1824092df))) (q (q (w 0x25ce1cf832e92e3 0x25d62aa85630489 0xaec17781ff0ba1 0x1a61b5806892ef) (w 0x1f72001c5f70005 0x1aec12645f78b1e 0x154c47746bb857a 0x25444ad87968fbb)) (q (w 0x1f5a477c0d301b6 0xb4416547d7855e 0x25e622885ac8597 0x25ee2bc81af0489) (w 0x93208dc11b0269 0xb442e882038406 0x21d4492497d8b32 0x9124c0c3b912ff)))) (q (q (q (w 0x1adc36348db91b6 0x1b1e13389428d6f 0x250e13c84510fad 0xb62328c6530ca1) (w 0xaa41264983855e 0x261e1cf8542930b 0x2464373c6e707d1 0x224a4c4c58f092a)) (q (w 0x161a4c5c22712fa 0x25024c6c56f0bd6 0xd4126498f8772 0x23fe47f83d29323) (w 0x22d24c9c46307b9 0xa1c0e5499583fe 0x2844924997852e 0x265c0ff88f29333))) (q (q (w 0x1fc61dc87f09337 0x16c24cec01d07bd 0x18822ffc67d0bfe 0x22043dd46218ca6) (w 0x22062c789188cfb 0x267e3d782790e5d 0xc041a1889b0cad 0x268628885171137)) (q (w 0x91e149824705d9 0x268e3bf82f90f51 0x1c24d2c4950f75 0xc40394071871a) (w 0x1ce2b788c68063 0x200244fc56f113d 0x15c447148018aea 0x24060be890091c7))))) (q (q (q (q (w 0x2262491c29d1245 0x5dc4a948998aa6 0x2536226894c92a7 0x24d21bbc49106ed) (w 0xb944cd493589fe 0x18ae31581c49337 0x9720e2c62d0389 0x199c1a1425d8c7a)) (q (w 0x18f633483428c5b 0xd0a333c66d0685 0x19c41a146698cde 0xdf6339837c8687) (w 0x1352214c68d0851 0x1afc2a844d58d4a 0x1876372861c8aa3 0x10a21bec6e506f9))) (q (q (w 0x1b642a844298db2 0x184635086108aa3 0x97230dc6530c35 0x1b44315425d8ca6) (w 0x18b6368862c8c57 0x18f20e2c6d30389 0x1b04312463d8da6 0x194e36086568c4b)) (q (w 0x199a32bc6c10cb1 0x1a5430b46598d62 0x199e34a86688c2f 0x18a2304c6470c11) (w 0x191c30c46298c8e 0x182e323860a8c33 0x188a303c6470c0d 0x15bc49b46238c8e)))) (q (q (q (w 0x19a62ba89228c8f 0x266a336c1551041 0x143c27b42db85b6 0x78c126466f8b62) (w 0x148c0f585bc8ce3 0x236c15282428ce7 0x912346c55f0b42 0x261a34ac1a50456)) (q (w 0x20fa350c2130a22 0x138c27281d306aa 0xefc18c85f28d4b 0x199a1dfc3e907da) (w 0x2a358c493091e 0x68c12246bf81ae 0x15d4368c2270d83 0x1e1c28087728da7))) (q (q (w 0x1a362a9868c8a03 0x2a339c6730b71 0x1b963f786d9878a 0xe7c2bf86b70a85) (w 0x77c4ca439f8a06 0xbb42e985d50d6f 0x1294163882185de 0xb6c16282ee9247)) (q (w 0x87c4ae42db932e 0x24de17882ed0432 0x8644c3c2bd05dd 0xbb24cac937132e) (w 0x15142d442db85b6 0x266e3e286d709c6 0x21624d3c09907ad 0x148a4d4c4470132)))))) (q (q (q (q (q (w 0x78442549ab83ce 0x161a425c5bf0b7a 0x174a4d6c56d07ee 0x8640e549af8b32) (w 0x11f4437421f843e 0xe5c1cc834288fb 0x11fe23f84b690df 0x12da4d8c22912bd)) (q (w 0x3943a349b38ff6 0xafc160874a936b 0x26e621b847e936f 0xf424ddc3670a45) (w 0x1a5c40687d30f82 0x16f24dec4b70d32 0x3041ee49bf8b3a 0x270e1b385bc9383))) (q (q (w 0x20a181c46d0605 0x12c04149c580ba 0x17744d7404b80ba 0x2726287853c938f) (w 0x172a4e5c3990979 0xde429e49cd8562 0x27460728738939f 0x253a4e9c4450979)) (q (w 0x18fc14049d58b1e 0x96e12d862b8c56 0xbc417482c10bd9 0x1444222899a8c7f) (w 0x16c412d85a893af 0xd94010831284b7 0xd962c985ac8043 0x17224ecc0e71271)))) (q (q (q (w 0x20920f9c1f303ea 0xb4c4d749db8bba 0x96612c855093bb 0x17ea2a8c1d10b61) (w 0xd924efc51b05fa 0xa4439949e184d6 0xa4c42749e38526 0xa4c46349e58aea)) (q (w 0x15ec3c649e78aea 0x426084813493d3 0x121c25d83710b8d 0x14740e885aa93d7) (w 0x169426e86bc93db 0x169646785aa89bb 0x1af628e889d13d9 0x27a20e9c1d30aa1))) (q (q (w 0x30c00545518aea 0xd341a885fa919f 0xd341a887be93d3 0x27b615e82ea8f7f) (w 0x198625d8661065d 0xf3a2adc55b0bad 0x16742e049ef8776 0xa44060884e93e3)) (q (w 0x13e41f949f38af6 0xf7c1b0831289f3 0x1c05789f587ba 0x26ce4d987ba800f) (w 0x26f622380991379 0x12963c784a50e79 0x27de1e083f707b9 0x17ea412c5d91049))))) (q (q (q (q (w 0x20942de850f086a 0x111425b49f98b32 0x27f62af824493f7 0x27fe22285110bf5) (w 0x2a500c86f0979 0x16442d44a03815e 0x233e05788ce940b 0xcde19f801d066d)) (q (w 0x12dc19fc80f07a1 0x28261028530940f 0x171a4e1c9c31049 0x90a3fdc4b70ff6) (w 0x672505c0c10512 0x2644924a0d8c52 0x104024800a941f 0x20400b807e9423))) (q (q (w 0x20624484ba80ff 0xfca244c1b30499 0x26c1eb4a138942 0x151c43d4a1585fe) (w 0x1a6c435857e90f7 0x285e1c3831e90d7 0x12ca50cc08d0791 0x2cc3714a1b8736)) (q (w 0x56c22587cc943b 0x23b60b088ec943f 0x161a40dc5e51035 0xee44364a218bbe) (w 0x13c05b80fe9447 0xaec14781dc944b 0x15d412341dd8bc6 0x130a513c5e9048f)))) (q (q (q (w 0x105440d44c3897e 0x28ae23183da9453 0x169216dc2c105b5 0x152c4a54a2d8a22) (w 0x216c1ea494b8a8a 0x16bc27085470d5e 0xb0417643d59296 0x10542b58a208b5f)) (q (w 0xdfc1c184f89297 0x28be2f0858689f3 0x1a5c518c5c307d1 0x28b613a8a2c9467) (w 0x12da51ac54707d1 0x21ac25d4a379466 0x9f42a388949473 0x12dc34c880d1332))) (q (q (w 0x177416d4a3b888a 0x28f62ee88f285b7 0x28fe281839b1471 0x161a520c04701fd) (w 0x1ef2521c5690bce 0xa12522c6750b86 0x16a14ac29512ee 0xbe442c46078c0e)) (q (w 0x291e43584bc92ef 0x28da524c02f01fd 0x16c2525c8950a8e 0x165c41f48af915e) (w 0x17342e583750a56 0x29362e187d307ce 0x2412527c3bf0cd5 0x121425d4a5182c2)))))))) (q (q (q (q (q (q (q (w 0x7ec03c4a5382aa 0x8141014a5580da 0x295e11389908407 0x19b434b85471461) (w 0xe2c298466d8976 0x1f6017807c9463 0x21aa4d3c2f9134d 0x11c43f64a5989fa)) (q (w 0x228c25b47ed8532 0x296e2f389ac9147 0x3ca52ec5290b8d 0xddc1be4a5f812e) (w 0x1f4c2e18529062e 0xdf6200858886ef 0x7fc1424a618a0a 0x5bc16382ed0baa))) (q (q (w 0x80c45a4a63916e 0x299616585d50ba6 0xf62533c5e10ba5 0x16fa202c405060e) (w 0xdc1f94a6988c6 0x29b636483d294d7 0x6aa4cac18f1329 0x22fc1ea41ab8536)) (q (w 0x25ea1eac451124a 0x18141e94a6f817a 0x29ce17c83d694e3 0x11ec53ac3bd146d) (w 0x941ee4a778872 0x29ee2b68a7987b2 0xf5a442c04d1109 0x23b21ebc099088e)))) (q (q (q (w 0x54c45c48ed8906 0x1fbe20487ee94fb 0x29fe05f830907b5 0xf7a540c1a5047d) (w 0x11c42e043df860e 0x15cc4c94a838ae6 0x2a160bd82ec9327 0x23621ebc80d07ad)) (q (w 0x55425b4a878ade 0x2a2e0a784b69513 0x148a546c56f0485 0xfdc5354a8f86c6) (w 0x28242e94a918782 0x142c4434a098b9e 0x2a4e20b8836910f 0xc0a1efc57707bd))) (q (q (w 0x2d448143038ae6 0xf041fc89038ae6 0x17a40c684cc952b 0x2a661488a80952f) (w 0xf7a54dc1ed0a49 0x126443843df878a 0x21162f488448933 0x2a3f6c5730fd9)) (q (w 0x15742dc487194d6 0xd6c1af83d9153b 0x5d4255435b8ae6 0x2a7e1e38a6a8957) (w 0x161a550c45b0ce5 0x1ff42e64aa38802 0x2a9624284b68ffb 0xf3a553c31f07e5))))) (q (q (q (q (w 0x2aae2228aa990ea 0x1a52556c5991275 0xf7a34ac579014e 0x17642c343df8152) (w 0x103c2c34aaf8ad2 0x15cc1ec4ab18ada 0x176c3e74ab388c6 0x15ec12247cf88c6)) (q (w 0xd1c2544ab58176 0x89c2bc82448953 0x4441324ab7834a 0xb3616689b08223) (w 0x26c605380b70015 0x90255cc0b10015 0x20ba55dc1a50452 0x15a42c4482f842a))) (q (q (w 0x229c0a588b0957b 0x163c3e648b1888e 0xa7c3914abf888a 0x89c06082449583) (w 0x5543774ac38ada 0x59c4444ac582d2 0x72c14689f09113 0x2540518002851b)) (q (w 0x116c1e3849893e3 0x7ac12f81ca8933 0x6ea563c5bd0b72 0x6ea00bc01f002e) (w 0x284a00fc0230032 0x9f443e4a13878e 0x103407f487d8b1e 0x54c25d4ac980ae)))) (q (q (q (w 0xe34298439d873a 0x157c35d4207840e 0x178c1768285052a 0x19dc3de42958582) (w 0x112c13c8894871b 0x2b3605b897a9597 0x7a567c4111441 0xaf42444ad183be)) (q (w 0x288620a8a2095a7 0x1b062bd80c30d81 0x6f256ac0b70da5 0x22c0744ad783fa) (w 0x11e44ab4ad9836a 0x20741f449578bae 0x2b6e2b28244903b 0x2b7623385230b75))) (q (q (w 0x8fa56fc17305d9 0x177c2c24ae1816e 0x163c24185c695c7 0x1f4622287d095cb) (w 0x2b9e2bc82831575 0x2a92574c5270a79 0x10442c54aa5829e 0xdac0f6852295d7)) (q (w 0x2436209890c95db 0x134a4e5c4431395 0xd3c22c4aef8702 0xdb42a388a088b3) (w 0x8b44af48a193d6 0x27ae1608a3c92bf 0x3fa578c3150679 0xdac54d4af3809a)))))) (q (q (q (q (q (w 0x20962b4882486d7 0xf7a4fbc56d13ed 0x15e40d543df881a 0x10162bb84048357) (w 0x21121adc35d06b5 0x15e455d48458aea 0x1a8627f86a09537 0x1a346c5990d19)) (q (w 0x16644e140078af6 0x282e2bd8a0a9387 0xa524cac5e91329 0x56c4d44abb82fe) (w 0x1af60e786bc9353 0x26f21bbc49106ed 0x120c33649bd82b6 0x27e62ec89f88cdb))) (q (q (w 0xece1da83450765 0x270a003c3c5000d 0x11344ef43b58bb2 0x277e1a789e89387) (w 0xdda3dfc44d0f7d 0x15a44fc4377872a 0x27e6022800a93d3 0xd0a57ac19f13cd)) (q (w 0x4ba57bc4370886 0x2be62df8aed95da 0x1c8a57dc5db1119 0x135c2b34afd88d6) (w 0x2c061b185be95ff 0x22ec1e989f115ed 0x2c1605b88789607 0x2c1e1cd8511115d)))) (q (q (q (w 0x1d22584c0430015 0x2c3638d8b0b81a6 0x2c3e02181b5037d 0x1444459899b0d31) (w 0x2400280c89623 0x18f434984968013 0xbdc28984e0892f 0x23141e7463d8a96)) (q (w 0x1a4e36b880d089a 0x3fa462c0b71481 0x1b02520c409031a 0x12143cc4b13844e) (w 0x120c3a54b158916 0x28fa58acb150e7e 0x152c1f44b17890a 0x227644e894e9633))) (q (q (w 0x2c6e377815f0e3d 0x2c6c0a581530dd9 0x2bbe57784cc9637 0x111425987f90f79) (w 0x29762a38a5c8ff3 0x16b258ec3f51565 0x145441f4b1f84ee 0x2c8627284e306aa)) (q (w 0x20fa591c48f07d1 0xd2a592c48d0922 0x16e2593c3ad074e 0xf82594c6730a42) (w 0x12da2aac5550ac2 0x1c62595c4bb069e 0xfe43ca4b2d81b6 0x103c38843f98e32))))) (q (q (q (q (w 0x12ea1fcc3f907ee 0x2bdc25c4b2f8a76 0x84429d85290c66 0x141c3d244b983ea) (w 0x16242b487ae9663 0x192c59782d89667 0x55431c86350d3e 0x18d6157848b0b9a)) (q (w 0x1dec41f82f709c1 0x11f429485371662 0x7d42e585970a8a 0x13ec24582af0b9a) (w 0x14c37e42f78a16 0x14de12782130e2e 0x100e3c184030e1d 0x14de10585370385))) (q (q (w 0x2cac34c87c505ed 0x73c29b8529107e 0x165c23e85cd03ea 0x55431a823b032e) (w 0xabc24585cb11ca 0x20fc2898542839f 0x2cc43bd81990736 0x13ec28585290a56)) (q (w 0x8ec2cb847d0b9a 0x122c2e588e50c6a 0x73c16c864d0d72 0x201229bc155055e) (w 0x14dc59987e50736 0x122c12782510f76 0x14de0e782af02aa 0x5432981990601)))) (q (q (q (w 0xf4c1cd866b107e 0x14ac29488051656 0x165c23e85cd0f82 0x1a7c325880d0b96) (w 0x73c29b82d90c9e 0x23940aa86350476 0x9443d682af0916 0xfa406d8794802b)) (q (w 0x116404a8108839f 0x18b430c868f0236 0x12ec59583710686 0x192430e811b896e) (w 0x1c621b8c64f0d3e 0x1f043428251039e 0x73e157848b049e 0x73c30f869b0235))) (q (q (w 0x11f43dd85cd02aa 0xabc24585cb0b2e 0xbdc599411b802a 0x73e157848b0f76) (w 0x18c431086170211 0x25425c82110d46 0x165c23e81550142 0xabc2e681f50b96)) (q (w 0xfe420141098916 0x170c0e783e90afa 0x12ec34c86970f8a 0x1f040aa853b0422) (w 0x42424582af0b9a 0x554127837105b2 0x165c23e87bb0b9a 0x54157848b0b96))))))) (q (q (q (q (q (q (w 0xe6c3ba40158236 0x1a7c24588ac8213 0x1dec0aa80150dd2 0x93c38b411b8a16) (w 0x162c2b485ee839f 0x1dea17bc4171526 0x1a7c25d82f70736 0x46c0e7848b0dd2)) (q (w 0x17142568155002a 0x5612887ad05aa 0x206a08dc50b06f9 0x141c48442f787fa) (w 0x11ec21b8a0686e3 0x116644288788807 0xcaa23ec0030685 0xd2a25cc393062e))) (q (q (w 0x28f44d7842b0716 0x276c3fb83670bba 0x226a1b3c2930aea 0xb041b3442b8736) (w 0xd861b08b0086cf 0x143c28884f70e29 0x6f229bc5630ab2 0x21ca2b1c1c10036)) (q (w 0x25c39346178abe 0x6b42794619813a 0x171c1b7853c835b 0x1ae436187d30a52) (w 0x11ec335461d8d96 0xb2c2eb461f8902 0x24c17a847c8c6b 0xee410083cf013e)))) (q (q (q (w 0xf6a049c319062e 0xc2405c809f881a 0x19ac32b831a8403 0x192604380fe8c73) (w 0x2a9a326c56b14c1 0x20fa327ca910782 0x141457545198a32 0x194e2f085d08a0b)) (q (w 0x3fa32bc0b91481 0x89c55a46858172 0x1f061e08b1c8d37 0x118c2b983c114f1) (w 0x2016113824c8fcb 0x21ce0ea81d909c5 0x1aca42ec56910b9 0x163c2d546b38c66))) (q (q (w 0x239624184b2915b 0x144c41f49098736 0x22fc45d45158a2a 0xcc18f49db8b52) (w 0x28f617c83d28067 0x27ba313c6270339 0x150a4f7c2f9087a 0x16a2289c51313be)) (q (w 0x16aa4efc5910846 0x150a520c59304da 0xaac318434f869e 0xafc17742ab855a) (w 0x18c61dc8692855b 0x150a349c3910671 0xdbc2a04a6183b2 0x18e41f5437986f2))))) (q (q (q (q (w 0x25e613c89788a83 0x1efe3df85170a85 0x12441f383751031 0x1964348845687cf) (w 0xd0c4f7831a88af 0x16aa18dc0030cb6 0xa4c560465b8a3a 0x16644e485c08d23)) (q (w 0x31a4e4c5750ee2 0x27be4f289e70046 0x2992553c5e305d9 0xa3c39587350bc6) (w 0x2b06113823f0522 0x61c2f4846b15f1 0xbc42f4874088d7 0x1d02575c29311d2))) (q (q (w 0x175a580c16f030e 0xb045534ae995d2 0x11ae14c846a954f 0x12442c786310685) (w 0x9dc32d4b1d891a 0x2cbe06987408cb7 0x11f2599c0d30e75 0xbc217dc2fb062e)) (q (w 0x1cd259ac2930bd2 0x1a444e44b37943a 0xd9c38e49c98ede 0x1c721b3c7090e36) (w 0xdd429e4b37966e 0x165c4e6436d86da 0xc18d84d486eb 0x13564f287088007)))) (q (q (q (w 0x165e2cb82570b95 0xbea4e6cafd0ecd 0xfac17ac2f50632 0x2bf604a83b905f7) (w 0x5d438f4b39891e 0x2cf61aa85429677 0xde459c889b069a 0xd3a59fc48f0146)) (q (w 0xde4211845706ae 0x21bc59e8342869f 0xde616089c686af 0x17a43d149c78ed2) (w 0x1e8455d8732967b 0x2aee3db876f0e36 0x2d062ee85db0ecd 0x2cf65a08b3d0ee1))) (q (q (w 0x16642ee88f70e71 0x2d064ee873891ef 0xfaa5a1c2c10ba5 0x279c3aa437386e6) (w 0x1c4a5a2c7a10ece 0x34c39c4b47965e 0x6340ee82ec9693 0x2d360698b149697)) (q (w 0x234411f4b4f8e3a 0xbbc0ff88d096a3 0x2d2e2f1818d1696 0x1fd4389817b0e0d) (w 0x5fc0c6872a96a7 0x7745a585d496ab 0x2d2e2228a2283bb 0x1c7a5abc5e314c5)))))) (q (q (q (q (q (w 0x18c441f4b5981a6 0x278636b89e1163e 0x1b1e4cd86c70b61 0x224a5adc2030c69) (w 0x236c12186350406 0x2d7e113859916bb 0x174a477c8ef0e35 0x16644008b618596)) (q (w 0x68c5a848018bb6 0x3740d9800b16a3 0x384113824d011e 0x1c6c38382bf1696) (w 0x15419c4b638e16 0xe441d0877b0dfa 0x672077c0ef097a 0x14444eb85b103aa))) (q (q (w 0xc540774b658dae 0x22ec1e782f307d6 0x20342e1869f07a2 0x15fc36286c30d9a) (w 0x12b420e8b630772 0x3be1e5857d07ca 0x89c35d88d105d9 0x2d1c5a985e3058e)) (q (w 0xc56385871d0e0e 0xbf41b9c373092d 0x1b0c40685c3079e 0x10761dc857f0d8a) (w 0x1b1436b89070f5d 0x3bc20e84270afe 0xa3c2a988c681df 0x89c5328b43033e)))) (q (q (q (w 0x1b5c363441d8bc6 0x1c2c20e87128d77 0x2d1e20e879c8d8f 0x16c435881d50c4d) (w 0x26c36b89c31336 0x14442bf8a230d8a 0x11e43638b470ede 0x75607784850462)) (q (w 0x2644cd81971581 0x15fc51186c5011e 0x1c743db87710a22 0x11e4077848503aa) (w 0x75611c85b081df 0x1b1436b89d70a22 0x1c6c3848b4b0afe 0x2d2c129875c8c4f))) (q (q (w 0x187c3128b648d63 0x2aac2bf82fd0d8a 0x1ac404e809b0eba 0x189e07783b90c4e) (w 0x1c4c5a985e31041 0x1cdc5ab87548d63 0x1ac4511809d117a 0x3bc23c86b1936e)) (q (w 0x94c38546278c4e 0x94c38e46c78e9a 0x85414248218ebe 0x2b0617782ed1387) (w 0x1d545a3c1870529 0x288c5a5c09d117a 0x208431384850e2e 0x1b12077c0ef0d8e))))) (q (q (q (q (w 0x189e288857f0d76 0x2d9235dc08f1445 0x1b5c28889d703aa 0xbf430f86251616) (w 0x1b1440683cf05fe 0x288c07783b90afe 0x125c1b789ce85ff 0x1dfa1b7c51113be)) (q (w 0xbf41b787a1121a 0x1b5c35c88bb079e 0x15fc36286cb101a 0x3ac17f8b530772) (w 0xbf6511808f01de 0xbfe39c80d301dd 0xbfa1b7c8751175 0xf945a742fd85fa))) (q (q (w 0x1e0224bc0eb05ff 0xee4047890d06de 0x23c313436f9446 0x178c0c681dc8c4b) (w 0x23c31287a103bb 0xbc414782ba939f 0xaec176428f85de 0xa3c10a821b11a2)) (q (w 0x273e4e78a22851f 0x21845aa80a11301 0x7544cd49df890a 0x14442bf86c50dae) (w 0x230a0eac7551446 0x266c2fd85b10472 0x14442bf86c50dae 0x75426c808f121a)))) (q (q (q (w 0x75624289df1446 0xa9e2d0821b054d 0x2d0c08c82ef05da 0x178c0c68abb0582) (w 0x273c07581d50f42 0x3bc17e848508f2 0x1e8c0c6836e83ab 0xbf424280ef03aa)) (q (w 0x272c21540ef8ed6 0x15fc366869f148e 0x7d408e825a83ab 0x1efc2d8853d03a6) (w 0x476009889b1342 0x24407682f50659 0x91429b85b081db 0x2a040d2857904ce))) (q (q (w 0x474076825b8e2a 0x120411881d50962 0x4c179808f08f6 0x1b5c40683b91556) (w 0x1ae436686650d8a 0x278a17ec57f0d96 0x1ea438d8a810132 0x21b404782fd06df)) (q (w 0x1c7a17ec0ef0772 0x10ae580872b02f6 0x14de3cd8a990e55 0x14dc2d0c5e3051d) (w 0x23c18a80990856 0x7d42c9862a862b 0x18c42d8853d03a6 0x226c4d0834d0f7e))))))))) (q (q (q (q (q (q (q (q (w 0x26404883eb05ea 0xf3c179801304b6 0x203436b85c30d72 0x15fc36286c30d96) (w 0x123c04782310772 0x1cd212dc3150926 0x1eac04c8a810522 0xdba18ac08f0e3a)) (q (w 0x3bc047831504b6 0x6cc468425b85fa 0x96e12d8a2285fb 0x86c41788b512bd) (w 0x5bc163863f042a 0x164c1aa8518862b 0xa142d685b103e2 0x15f418a434d84ce))) (q (q (w 0xd340508705095a 0x15fc38286c50dae 0x1c243838aab0142 0x47218ac3b90e36) (w 0x1ae40ea84b101da 0x1b2c40686d70cca 0x2aac2bf86c50d9a 0xc5404d809d0eba)) (q (w 0xee4242848108f6 0xc56358882081db 0x2cfc1a6820b05e1 0xf3c18a8493091e) (w 0x203436b85c30d72 0x15fc36286c30d96 0x178c0508705030e 0x11e438d87130e12)))) (q (q (q (w 0x96c1dc882101da 0x3bc0768b4b01de 0x3b6511825b1042 0xbd40b5803d0659) (w 0xd5c44d862313e2 0x25405080130f7e 0x1064442872c807b 0x34419280930016)) (q (w 0x1ea43a1811d0196 0x1b5c2be83e50796 0x20341e786cb0d72 0x170c1f581430d8a) (w 0x24e1dc857f0d86 0xb7c2af850f15d1 0x2a044ba824509ee 0xa3c04981a50af2))) (q (q (w 0x4c0ea81430962 0x203435c83cf05e6 0x11ec2bf86c50d96 0xee425684850902) (w 0x24e047823108f2 0xf3c36b82f30cdd 0x99c2bf88750d8a 0x6942bc8a8112ea)) (q (w 0xee4049879b0f42 0x24e23c808f03ba 0x504068807112ad 0x86c41788b5021a) (w 0x5fc17482150442 0x2845aa4071858e 0x134005414190c2 0x3fc52480cb03bb))))) (q (q (q (q (w 0x1cdc08e83250832 0x50c04783cb0eba 0x1ccc105803c823b 0xee4163807105d2) (w 0x1b1436b880d01d6 0x1b2c35c86cd0cca 0x96e05081430afe 0x82c147c9b705d1)) (q (w 0x3ac12d8749007a 0x1ae436686650dae 0x4c0ea81430d96 0x15fc362880d079e) (w 0x83c0b5425b8772 0xd541a1883f0c46 0x16b42d881d30b26 0x1b3433286d7007a))) (q (q (w 0x4c0ea86cb0d72 0x15fc362880d079e 0x99c58580a10772 0x12c408e80eb04b6) (w 0x1ae41e7801303aa 0x1b14365880d0dae 0x1214240847b0afe 0x15f41dc83e5095a)) (q (w 0x3bc076809308f2 0x16b42c68b42823b 0x16bc36282670dae 0x1d743aa85e30afe) (w 0x1c4395416b88f2 0x1c62d785e30e82 0x16c4213835506e5 0x1b5c2e183cf0b5a)))) (q (q (q (w 0x15fc36286c3101a 0xee423c807104ce 0x1d245ab873280e3 0x1c623c80710f42) (w 0x2bf44d082350b61 0x203436b85c3079e 0xee42bf86c50d86 0x2aec24784930146)) (q (w 0x5ac05080eb00e2 0x3bc049811d0282 0xb0c177407181da 0x2b9c54088d1105e) (w 0x1cd410588b68127 0x24c3af80a1007a 0x17b40ea81730962 0x1214240847b162a))) (q (q (w 0x3ac2be83e5095a 0x199436b87ab011e 0x4c36586b90d9a 0x15fc362880d079e) (w 0x1c407780ed0f6e 0x99c33740138772 0x6942bc8a8112ea 0xae426282ec807b)) (q (w 0x49c2348065110a 0x86c417810d0256 0x1d2c0c6828f0442 0x16b421382fa8127) (w 0x2ce439a809304ce 0xf43af80a1012a 0x1e8c0c6890d0f02 0x170c1e782f30026)))))) (q (q (q (q (q (w 0x1b14361880d0dae 0x1c43db87ab0afe 0x3b407783b9011e 0x23c55b40139446) (w 0x3bc00987690d8e 0x12145a440719446 0x1d8459c8b488127 0x1b0c2e18767121a)) (q (w 0x1d34050872310ce 0x20341e782f3007a 0x15fc36286d70772 0x24c3b78769011e) (w 0x288c03880ef0026 0xf623c83788027 0x20bc17440718026 0x8a40b780ed8572))) (q (q (w 0x8fc1218735033e 0x2c54511808f0132 0x11ac39a40ef87ca 0x288c38e808f0132) (w 0x15d414980ef0f46 0x1364038871d1042 0x6944f340ef8026 0x1c43d58821023b)) (q (w 0x20ba077c01301de 0x5cc4144141850e 0x2b720e9c2db02d7 0x20bc4258ae70b3a) (w 0xa4c59a82150cd2 0xadc41741d58aea 0x261a107c2f105da 0x83c1438997105e)))) (q (q (q (w 0x2cf43d1818d04b7 0x4c0778071092e 0x264371872280e3 0x288c363870b011e) (w 0x24a077c01300e2 0x213a049c0ef00e2 0x23c147c5751316 0x16f42b88af8856f)) (q (w 0xa845b042c38b32 0x1c8c4e688670586 0x23c15b874d0142 0x14c215bc59908f2) (w 0x288a161c4cf0706 0x2cf40778771056e 0x4e03880930026 0x994126813915b1))) (q (q (w 0x1cda038c1cb045a 0x17c2049c707013a 0x3be256857d05aa 0x4a15bc05d0051) (w 0x34c39b40ef81de 0x16c217ac25105bf 0x21dc46d42fb84ea 0x89c3838a6505a6)) (q (w 0x23c242847904aa 0xc5607780131446 0x2adc58686270e85 0x121418a80eb01a6) (w 0x16b218aca23011e 0x9543ac871b04ea 0x24c16985d30b1a 0x288c2bf86c50dae))))) (q (q (q (q (w 0x121423c831505ea 0xf945a780ef0026 0x4a049c01304aa 0x189451140ef84aa) (w 0x288c0478ab70f4a 0xc560c0890c85eb 0xcb612a82510e11 0x1d621a6c2550e11)) (q (w 0xbd6009825105ea 0x6cc00582890f71 0x93407080dd06ab 0xdbe113835785a6) (w 0x19c10183450a61 0xa411f81e90c6a 0x334346800b0346 0x243406b818b0302))) (q (q (w 0x268c35d8057044e 0x1c6c55482d505e6 0x11e41dc84d901de 0xbd43d087b70026) (w 0x1aec55b40678126 0x19e17a80670f52 0x24343a48b390efd 0x1c6c399818101a6)) (q (w 0xf3c047809d0142 0x1b0c40685c307a2 0x19c2bf875d0d8a 0xee404982f50f42) (w 0x288c0478b5c80cf 0x89c2ba871d0b32 0x19c009847904aa 0x3be2cc8b5a8127)))) (q (q (q (w 0x19c0498ad510f1 0x1c14050870880cf 0x27438a4093917a 0x18429141e98eae) (w 0x18609785c100be 0x1caa17acaf107d5 0x3fa1b9c8691676 0x19c3ac438380a6)) (q (w 0x1cca009c01304a2 0x2d7a033c74906de 0x149c47b436f8aea 0x109e3fb89c91682) (w 0xb2c24bc9910015 0x1aa442088c7033e 0x12c62ba8227053e 0x109c25882550e09))) (q (q (w 0x121421a847900ce 0x1ae42578447088a 0x19e009857f0d96 0x3ac5ac8a1d1619) (w 0x1214222844700ce 0x144427340678026 0x12be033879c884f 0x1ce2258c1a310f1)) (q (w 0x1c8a262c70704aa 0x13de38284cf84aa 0x114421584c502e2 0xa4455345378026) (w 0x164c1ab84c48b27 0x133a1abc2270a6e 0x14dc1ab87050b42 0x1c21abc01308a2))))))) (q (q (q (q (q (q (w 0x154c0cf82cb16b6 0x1316113884f047e 0x234c267c2cb0911 0xa2229bc2270536) (w 0x89c262829b099e 0x12bc0c3876a898b 0x1bac1cf86388b27 0x82c16c82550b4e)) (q (w 0xaa4165819f0376 0xac0da802f049a 0x1b3c328822701d2 0x170c1f5839f8afe) (w 0x2ac2c9857f0d86 0x108c1dc8185098a 0x124c23c8013089a 0x19c25783570262))) (q (q (w 0x125a262c14307ca 0x8fc0f282cb0116 0x1ee4113812f0256 0x1da417c863883cb) (w 0x6d412682cb0356 0x2ac1e9800b0056 0x170c1f581e5011e 0x15fc36286c3101a)) (q (w 0x89c1dc85370f72 0x124c20e84f7098a 0x1144226806706ae 0x4c21a84af0846) (w 0xa2440f41ab88f2 0x4aa0f2c2d10596 0x6cc07482890116 0x89c0f2824d036a)))) (q (q (q (w 0xe7c0a886ea892f 0xfac0cf81bb043a 0x6d4126802f0596 0x2ac05e82550016) (w 0x15fc36185c3092e 0x107427b84c50356 0xf941ab81310926 0x89c03384230772)) (q (w 0x10d42578451089a 0xd52033c4790026 0x89c0f2824d019a 0x19c39780d70166) (w 0x1eba033c01308a2 0x10d425780671002 0x1e2033c4790026 0x9543a6413180da))) (q (q (w 0x19e03387588357 0x174c16882c315f5 0x1c4a161c5db0b32 0x11143ce435584a6) (w 0x9443b343578026 0x1774128870a873f 0x94c38d870713ba 0xd54033848508f2)) (q (w 0x1ce21aac35700ce 0x2d220b5c16b02da 0x5ae0b58b0b05b6 0x1d2420ec0e10015) (w 0x1ccc0e987228847 0x4c223825102d6 0x19c1ab8355090a 0x11e41bc839e82d7))))) (q (q (q (q (w 0xd5c0b587a100ce 0x5c40c3873882d7 0x1c145a3870a83a7 0xd5e129806686ab) (w 0x19c1ab825106a9 0xde4385435582d6 0x114412982510e36 0x19c009847906aa)) (q (w 0x6340c0872286ab 0xd5c14a876a86af 0x2d0c15382ee852b 0xa9e2f182c1041e) (w 0x8c42d182950e46 0xd541ab847900ce 0xb0c55d429582d6 0x10d423c8357052a))) (q (q (w 0x3ac0b584ad0026 0xa56033825106aa 0xd540b5818d0ed5 0x1dba161c06704a2) (w 0xde43b542a7854e 0x5ac1188479054e 0xa5422880670232 0x19c12882c30026)) (q (w 0x19e26e85a48027 0x5ae2bc81a5118d 0x72a009c0130f61 0x116214ac2cf0592) (w 0x21c4f742a79046 0xab60a082ac8587 0x8fc2af81a500c1 0x1862ba829f0486)))) (q (q (q (w 0x256a164c3670e15 0x86c03840138026 0x1c616082eb042a 0x26bc479838b094d) (w 0x12ec1d086f286ab 0x231a1abc14302fa 0x5a445c439f833e 0x2ac05e800a8927)) (q (w 0x10a2253c705092f 0x8bc00544298b22 0x1cec45d8742895f 0x137601781ba898b) (w 0x23c04c86e30e69 0x1c2c26a871a89ef 0x4c241895a89ab 0x1942af88328b27))) (q (q (w 0x4bc1218061033e 0x1863dc8575047e 0x241c13383cd12dd 0x2adc38a8511129e) (w 0x96414045a1811e 0x2554180851d09b6 0x20342c783cf114a 0x9662bf86c50dae)) (q (w 0x1ee4095808b0015 0x96421a872f0522 0x19542f9802b0632 0x199c316866b0c82) (w 0x18c4248848d0772 0x10ac04d8091011e 0x1f1436b85a11236 0x15fc362880d0b1e)))))) (q (q (q (q (q (w 0xfac00984950b26 0x15fc36185c30772 0x20bc47440918ed6 0x18e204dc291021a) (w 0x1d0c00582f90056 0x1ee4095808b0136 0x123424a82911502 0x15fc36286310922)) (q (w 0x1cbc1f580130b1e 0xf4421a86c30b86 0x1b1440683b907a6 0x260424a842b0afe) (w 0xac2a0409b8026 0x10743a1800b05f2 0xa4405580bd02d6 0x124436185c30772))) (q (q (w 0x163c2bf86c50c62 0x1cbc0098495091a 0x20341dc83d30136 0x26042c9857f0d8a) (w 0x43407640918122 0x246048876a8137 0x1d62076c09b0255 0x21c00540918122)) (q (w 0xda41108064821b 0xae4076812705d2 0x11ac4a840658136 0x1cca032c0650e82) (w 0x68c032872b144e 0x10ac540823f033e 0x2d4c513406593c6 0x19404c87130e36)))) (q (q (q (w 0x74c0304065811e 0x26434889cd0e46 0x1943b3870b0ede 0x27943f04061811e) (w 0x3b62f481d480cb 0x1e820e9c7130e36 0x37421141d593ca 0x8fc0d18a270e92)) (q (w 0xaf40d9880484b3 0x75412c828191a2 0xb0a032c06503ab 0x9663f08b010796) (w 0x2c4178089104d 0x89c57582930346 0x1e845a280e1057e 0xec31c42c38e82))) (q (q (w 0xbe40ab80f307d6 0x1ae41e98513069e 0x1c04309880d0b86 0x1b3c36286c30d96) (w 0x15fc511820b0442 0x3b43a487a911d2 0x124424684950772 0xee0b581d30026)) (q (w 0x6cc00f80870845 0xec14188d1105e 0x19412c82c301da 0x2441f285c500c2) (w 0x7e2c98013092a 0x38401dc0dd0015 0x1daa032c6d300c3 0xab4107401f803e))))) (q (q (q (q (w 0x74e2f4817b02af 0x1d543a6875d0e6e 0x4c24a8593003e 0x215a00fc95b0122) (w 0x1cb2048c23f0346 0xa444ac85ab0a22 0x35c55b809104ce 0x15fc36286d70b1e)) (q (w 0x23c0ea80918026 0x4c24184950fea 0x2c070871e84b3 0x24405980a7016e) (w 0x96400984951302 0x12543fa81d48123 0x75604880130906 0x2dc16180ed0845))) (q (q (w 0x1fd404881d5014e 0x4c24a8483003e 0x4c24a8b488123 0xb7a048c01f0122) (w 0x4c00f81d5892a 0x86c15c401f8122 0x2572048cadf05e2 0x7c4ad4259857a)) (q (w 0xa2414a8488803f 0x89c3dc81a90507 0x1c1c032871a857b 0xb7e12a87168587) (w 0x14ac2e44301803e 0x2c7c4f082ab069f 0x199c3e986d7079a 0x2a155c58f0c62)))) (q (q (q (w 0x2143978745057a 0x1d14065800a810b 0x35c04280a5001a 0xf3c228849501d6) (w 0x203436183b90556 0x2c743058491091a 0x7c2bf86c50602 0x34c3a140858026)) (q (w 0x1cea052c2f9156e 0x2940698741121a 0x2141e9898106e6 0x15fc362880d0772) (w 0xc0400984950906 0x23bc3698878810b 0x3ac00985c5010a 0x256c1808b050602))) (q (q (w 0x2140ea8012810b 0x256c042801f069a 0x2160698744803f 0x1eba009c013092a) (w 0x7a052c76b03a6 0x14fa00fc71704a6 0x4c00f42ab8a56 0x2cc18a401392b6)) (q (w 0x83c4e18946803f 0x252218ac17f0603 0xd364cc845104fa 0x244444f81b901fd) (w 0x34c3a38737082a 0x89c33841b98302 0x244444f81b706d3 0x34c3a387370ade)))))))) (q (q (q (q (q (q (q (w 0x2cbc0dc85a305aa 0x90c46d82828373 0x182141c2270ade 0x108e3ac82bd857a) (w 0x11ae28584110b11 0x123639880990e31 0x227c26dc1a300c1 0x1d142118093091a)) (q (w 0x23c24184950372 0x1b8c3a441b98026 0x1943d045138e6e 0x108e21185128a7f) (w 0x1f7c11384db0489 0x28a43ae44db811e 0xb0a2a0c75b0126 0x1d2438f8a290132))) (q (q (w 0x23c2a084db0e8e 0x1d5429f874089b7 0x12540dc842309b6 0x6e604780130906) (w 0x2c0e5808b04c9 0x8fc3dc8553033e 0x6cc0da8289109e 0x89c3da81e5049a)) (q (w 0x93416887b08847 0x15bc12182890366 0x136e00982270846 0x14fe0c0841508b1) (w 0x1d622a0c4111015 0xd24298459389b6 0xf262b385d70792 0xdae279836b0051)))) (q (q (q (w 0x9340dd81df0595 0x169e00987ac8b43 0x135c2b3808d0015 0xa9452b82630b93) (w 0x236c1218ab703c6 0x227c0d182270ade 0xa9627b871c84c7 0x169c1318a2906de)) (q (w 0x1d1a1b7c2d5011e 0x1e7c24680d3090a 0x1cd404c871c89ef 0x23ac1e445d790f2) (w 0xb2c31a820309ae 0x236c0d185d70d1a 0xdbc27b856f113e 0xf941e58227156e))) (q (q (w 0x11e416a808f0026 0x23c0dc85930eb2 0xdbe1dc89888373 0x4c04786e30f66) (w 0xf2415e87468793 0x26243d943c98026 0x34c43c874715aa 0x4c1dc83c9091a)) (q (w 0x1c6c55287a08793 0xf344d18a9308d6 0x144c3d4854509ca 0x93415487bb0b96) (w 0x1b8c14182890366 0x89c2b78243156e 0x13de047889f032e 0x78c3a28a570075))))) (q (q (q (q (w 0x68c1dc85a31312 0xb542b78227113e 0x1ea44d184e48077 0x28641a38aa083c7) (w 0x78c2f284d70ace 0x89c1e5858d0a8a 0x37438f41e38ade 0xaa404c8a570016)) (q (w 0x78c48c85cb0586 0xf94235803b10f2 0x227c0d18197156e 0x1a5c33b86e909ee) (w 0x1ef434187c50b86 0x1caa01dc08f0ade 0x78e4558451088a 0xb0e39988ed0f41))) (q (q (w 0x139638f88ed0e81 0x164e39580990e25 0x2224529853b05b1 0x173427288790b26) (w 0x6cc12682a9059e 0xec0f182c31126 0x1b5c34b86e909ee 0x170c33b86510f8a)) (q (w 0x99c3de868b0d06 0x15bc44f82430346 0x6e404782270792 0x98c3d6403b8eb2) (w 0x78e04780130b46 0xa3a161c8790919 0xb0c13185d70bca 0x78c3ef82450346)))) (q (q (q (w 0x89c16a808f0026 0x111c0b08a3683c7 0x98e1dc87310f3e 0x1a341658a570b91) (w 0x227c46d81a30bae 0x136c0f182630ade 0x23c0098227156e 0x55451b41e385aa)) (q (w 0xec0f1875884c7 0x34c246403b8372 0x1ce20dcc747057a 0x15bc12182830522) (w 0x26341b441e3844e 0x28a44888415036e 0x1d020dbc89f0ade 0x264383428f80c2))) (q (q (w 0xa3c0db80610e3e 0x6e444f81a303c6 0x6de0478483092a 0x6d40e5811101d1) (w 0x1eec154824d0366 0x1843de86770dd2 0x1ee42a9819f10f2 0xf94148884f047e)) (q (w 0x4464f287b3044e 0x1df445d88bf120d 0x2adc3d3818d121a 0x1d1a0dcc9e50f66) (w 0x1e7c0698a370296 0x1cc424684510372 0x27943d9858f0222 0x6dc04783b90eda)))))) (q (q (q (q (q (w 0x19dc37485ca8373 0x163c12687bd0552 0xa44144876f0366 0xa3e11382430dc6) (w 0x93215ec4b1113d 0x1144154872305fa 0x89c2c785ad0f76 0x278c39142c384ce)) (q (w 0xaf416184d50132 0x1a0c33b86d70dd2 0x15bc121828f0f7a 0x23c11381b70372) (w 0x17ac15f8ac0836f 0x12543aa87371602 0xc42b141b98906 0x251c04183850b02))) (q (q (w 0x1bc4110805d00f2 0x1cdc2e18697073a 0x34c3de804d110a 0x14fc3aa817f10f2) (w 0x6e40bf890f0e9e 0x61c2f583008063 0x7dc0ec862a8587 0x20642d685a904ae)) (q (w 0x7662c784450f76 0x106c28588350b09 0x7643ae85e71486 0x1d541c686df0dd2) (w 0x4640dc80310586 0x1d3404783e50796 0x63457988788063 0x52c39b41b9882a)))) (q (q (q (w 0x1d5422380d3146e 0x1c8404981d50372 0x6dc3ad874d0062 0x2d42018c08f0772) (w 0x12344b188790366 0x23c3da84230eda 0x14dc3b841b7844e 0x1c2a0dcc1190522)) (q (w 0x756391809910f2 0x6e40ea8ad311a1 0x15bc44f82430346 0x1d640478227036e) (w 0xc6009803b0062 0xb3c14a8289073d 0x23b4223833e8077 0x151435241b78772))) (q (q (w 0x9e449e41d586f6 0x2cc15e41d98b1e 0xbf64c4874484af 0x10940ea433f8772) (w 0x4dc48c83750b9a 0x1f1437482d9026a 0x1a0c33b86510c42 0x1fc43de814d0d16)) (q (w 0x1c6c3d489510a26 0x6cc12682a9067e 0x65c133828903e2 0x1b8c44f82430506) (w 0x15bc11383e5156e 0x3a20eac5c504ae 0x93401d81fd09ba 0x15bc11382890366))))) (q (q (q (q (w 0x2ac1f2803b847a 0x262420e874483e3 0x14a459042838772 0x17342a285950a56) (w 0x1f14374891906ea 0x12543de86830cee 0x1aa1b4c7150e0e 0x115c304866d00ee)) (q (w 0x7e41bd83530686 0x4dc1e985cd084a 0x203437480f3026a 0x1a0c33b86130c42) (w 0x5343f887bd0d16 0x1d14035c3b9092a 0xac52b82a906d2 0x65c141841d01d2))) (q (q (w 0x2f40f8807302d6 0xc41f281d50156 0x1de2d382570232 0x1ec201dc0ab0075) (w 0x7c652b81d58596 0x1cc0cf841d01d2 0x2f405583e50076 0x169c12b807709b6)) (q (w 0x12544b0891880ef 0x135c2b3858d0e8a 0x234113856f156e 0x11f2046c3e501d2) (w 0x1734007810106f6 0x3cc09a813707a6 0x184c310880d0dd2 0x10fc34586830cee)))) (q (q (q (w 0x1ac3f887bd089e 0xac3a28495029a 0xa5419f8369011a 0x236c55b83b90552) (w 0x227c0cb856f044e 0x3e01885a7057a 0x1ae0d988990b91 0x68c0078a57049a)) (q (w 0x89c55b889f0486 0xa52007c5a70ade 0x1cba046c24b15a2 0x224c3d783b903b2) (w 0x24ac046824d0366 0x21c58280c70c8e 0xc41f283cb001e 0x3e03b85a7044e))) (q (q (w 0x89c46d81d50499 0x90c55b806b0ade 0x227c0d182270ade 0x15bc11388db03e2) (w 0x31c04680e880d7 0x2a046c0871362 0x93404681018c8e 0x17e2046c087044e)) (q (w 0x76c1f5805b062e 0x16b42d883590b22 0x186c2e186df0242 0x19fc33a885b007e) (w 0x564228892511e2 0xee438b872f0ef6 0x21bc0ed860680b7 0x4844e584bd0b62))))))) (q (q (q (q (q (q (w 0x216c30d86990dbe 0x2494201867f101a 0x1cbc3ce815908a2 0x88c03a83b90e2e) (w 0x142c23581c303be 0x1ebc13382d500b6 0x2c00680b70032 0x21c2b7823d1126)) (q (w 0xc4035808d0366 0xf942d38077001e 0x1ac04381010796 0x31a018c5a7001e) (w 0x16e043800501ae 0x169c1e5806b0062 0x106a007c00f00ee 0x13cc2c481c3066a))) (q (q (w 0x108c24a81108063 0x93415489a480d7 0x93203ac2270fbe 0x9040cf807784b2) (w 0x1ef433b86e900ea 0x6d44b187b5092a 0x1d1c03580ab0016 0xa443dc822700c2)) (q (w 0x1ae009876d0026 0x78c0dc8495051d 0x1d62b782270486 0x96452b841d01d1) (w 0x1cc0cf83e50ed6 0x2ac05983e50076 0x3c0358075017a 0x234412c84888077)))) (q (q (q (w 0x15bc1138a8d11b6 0x16c140810080d7 0xf2c3b5806b010e 0x3e007803b0b4e) (w 0xee24184450fe1 0xcea007c00f0eb1 0x22d4166406b8646 0x121413140758396)) (q (w 0x205a063c747011b 0x1bfa080c8bb0736 0x238c0e5411182ca 0x3b60c680ec826b) (w 0x224c54d89710269 0x4d60df81c303f6 0x6e60d280570a12 0x34400580cb0e85))) (q (q (w 0xa2411f41d58e86 0x58408041db8166 0x1cbc3b581e3888e 0x134c25584c883e3) (w 0x16e41a2834706be 0x7c43ce423d8ce6 0x25d42da84f083e3 0x69409a4257847e)) (q (w 0x7ce0f982aa826b 0x20aa131c5d91151 0xa0e121823f0452 0xa3e3b585e10f61) (w 0x146215ec14f146d 0x17942a042cd8a2e 0x1174234834a867f 0xda636483ce86b3))))) (q (q (q (q (w 0xda442d85451225 0x299a1bdc511079e 0x121415e42c7858e 0xddc32e84b8857b) (w 0xe360c3830086ef 0x106a1cfc5071151 0xbe41b443c98a16 0xf3e20b880a86d3)) (q (w 0x1c62211c03f11cd 0x2540014425849e 0xf4c270836d0632 0x19e435586b907d6) (w 0x1b5436d86dd0b86 0xbe449a894f0336 0xee42888917089a 0xdb418c831a8007))) (q (q (w 0x170c42d86b507d6 0x28c35386af0f8a 0x151453684e1012a 0xbe448b844d0006) (w 0x1162001c5110772 0x12b43f3831b8302 0x1b7c17d443f884a 0x113e4cc845110b6)) (q (w 0x1cc413a8003087d 0xee40078511089e 0x4c3d987a70026 0x243c06984c4887f) (w 0xa9a22bc4ad06e6 0x2464153c7350302 0x24d421383cd08ae 0x113c256808f046e)))) (q (q (q (w 0x1b543e983b90a22 0x253c36d86ab0cf2 0x4083423784ea 0x2c9431c822504ba) (w 0x150c108820d05ae 0x196426586150722 0xfac3de836d08f2 0x12b444083730772)) (q (w 0xee4007844f04ea 0x10d421e82f9054e 0x8dc4a688cb07a6 0x14442278415095a) (w 0x1f4c2e186e10772 0x1ae436d86790daa 0x3c13a894f0dba 0x41e10682aa8003))) (q (q (w 0x1444227831b0e69 0xee420a80010b1e 0x73c0074001801e 0x177c00081ce844b) (w 0xdfc1914001801e 0x1c6a11bc33d0682 0x43d7425d849e 0x292442b4001887e)) (q (w 0x1cb420a8181110a 0x8c404780a103d2 0x60444281d483d3 0x76439684151312) (w 0x93c38a41d58772 0x177c3d581e903aa 0x93c00741d5801e 0x40ea87a883d3)))))) (q (q (q (q (q (w 0xc2c2794001887e 0x8920eac509034e 0x15ac2838589082a 0xaae127871c854f) (w 0x62d382a70001 0x11141dc80d3018d 0x3c3d9824f0e32 0x31e00980010f3e)) (q (w 0x142c20b85c305e9 0xbec179873b0daa 0x14441bd8003009a 0xee404687430016) (w 0xe222800f04ea 0x1e72153c50b0ef5 0x34c06b80cd0006 0x2a22001c0c70002))) (q (q (w 0x5f448742d7890a 0xdce127871285eb 0x20fa001c0030449 0xbd438041f983f2) (w 0x12ec1cd83a10efe 0x1ccc2e180b10d2e 0x12140aa88b10f7a 0x34c06687490d7e)) (q (w 0x43d0800f0772 0xbd60638003044b 0x187c25c87c70f79 0x28c4f885f315ee) (w 0x1c6a04ac443012a 0xe00182f503d2 0x212051c0010f39 0xbd61dc8445011a)))) (q (q (q (w 0x22441a2835f00d5 0x2c028830b03aa 0x106c38380dd01c2 0x16241f283cb05ea) (w 0x234127856b0a0e 0xc05183b9088a 0x60078001018e 0x3c12e80c7044a)) (q (w 0x14a441f40018002 0x26942e383750566 0x10f436b86e904f6 0x1fc43418677089a) (w 0x163c04e84950f7a 0x1ae1c483388007 0x1daa051c51114d9 0x17ac3b540c78002))) (q (q (w 0x158a112c0010b4e 0x97617282850366 0x2502112c2250f39 0x88402542e584fa) (w 0xbd617c837a8097 0x1baa19cc2211389 0xe6c1d0870d0096 0x1fe404981430722)) (q (w 0x1c7424187f1146e 0x38406980dd0016 0xce2025c4450772 0x1c9400586f5009a) (w 0xce606b80cd121e 0x163c57285350b51 0x1b5c37483390e3a 0x50c1c8839b0742))))) (q (q (w 0x23c05086830cee 0x1fc43de8a370ff2 0xee41f2804b162a 0x178400784450462) (w 0x12e11285a7018e 0xe7421a88e10e01 0x105c12e877f1212 0x1d2444280b10b02)) (q (w 0x120c06680d30d7e 0x1a5c453873302fe 0x1ef434185c3101a 0x169c063800f0772) (w 0x12c40484830e36 0x611280130002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9482761418173250707480),(1,38388006850642804067262489),(3,8412688192242479177875),(4,954862087519248519),(7,57180443811892),(9,66527433515093),(10,4685909879624235917343),(11,96768164470917),(15,1013420429224943769),(16,125357748953229),(24,338961783694349289402935589785906619646104),(25,113263121064079),(29,4686035998007800537108),(30,140204712665183),(45,116558702747783),(48,1302660),(50,139100368920724),(51,4605621171847474876342859935495687360074891301),(52,1067447680156934276),(53,65289669037080275546398856),(56,633902378359451046648762081432),(57,136901815607460),(58,77075957791451526288629917),(59,106114818867366),(62,7674638247921714299015),(63,7674638256168252850309),(64,12986944721041146249247),(66,1253406),(70,3579082729299630366751),(72,9445602263832204664985),(73,810733705034899477),(74,17281931569218605139713256673180295174),(77,58337607546884679980523675),(79,8117526769666905809044),(81,309516445619338751470882816020),(82,123705729450048),(99,9482761466552903196757),(118,1139534413736353945),(119,9408979010355333554348),(128,30528956027997586780135456),(131,13577375654783513796655),(132,963880277930328145),(133,66497856775239681491239059),(134,10000318596),(136,9150233644883486449689),(141,136905573982409),(142,139103590424757),(145,837758051981418645),(150,66497856896837421320347788),(152,53199193144132843315757192),(154,1139538264442970248),(160,139101174472881),(171,1153060605781082271),(181,15369470133),(212,99517413433477),(213,864790092622233625),(214,8707908163811694452869),(219,38386973832974677137661972),(220,1139536613296480409),(226,216057927548972),(231,10201079861),(233,139103321989279),(234,129757741654149),(236,38388006841633956350369812),(237,815247201072816281),(238,84122438541446),(241,30528955996470739517055005),(242,1148522920487919764),(244,468422195707125785),(248,67706930150760611163291721),(249,115465993148859566548385839),(252,33551012259561783586816015),(256,990909029500002437),(257,16040476847),(259,1958031),(263,140750441906336),(271,106115355779217),(274,9482761418173854703701),(283,70125667494969168989585542),(286,348491351847975831161863326501266834243737),(287,103366241058964),(291,9445872482560035258516),(299,636377653753832155583490588820),(300,12953575596),(301,140754468479136),(305,1148557009912398005),(317,1711436586065240109),(320,12953559221),(321,1098981675319541908),(322,106115557081245),(324,103915996954781),(326,76473561164703735578198173),(327,141303955308608),(330,12819202207),(338,76776124413265353521143829),(339,16712015944),(341,1143997876692066357),(342,9445872482560572129439),(347,59243416400319521383055493),(348,106115691282591),(349,140200686117036),(350,3579082729299630088217),(353,136904298733725),(355,9408965514402811355295),(356,5608377720134768689176),(357,17114325164),(358,4612176960270029504558),(363,12986944727638753157151),(365,140204712665248),(367,10201538625),(370,38388006841633955545063449),(378,37782769240638638900527177),(379,139104932864215),(381,14020088505352482988085),(382,5829743153170210242625),(383,9371513496330190905368),(384,140750441676957),(385,9335025395928628043977),(394,140750441652377),(397,123709554925721),(406,98966248038465),(411,8560262142083443769477),(415,139104932864201),(417,224306412503116),(422,37783433354946641343717405),(423,1720444884831682607),(426,633902378470176560832933511326),(427,871567822036807956724491993152),(428,123709890871453),(429,9445872495206566863053),(432,1153060606586691772),(434,1711436584052031547),(435,7121127828872801714200),(436,267426484283635825972804730953),(437,623991905946860888497117528197),(438,1657384043480211527),(439,4686035992510108016671),(440,16711983320),(441,1008889885857685557),(442,1720444882952609823),(443,38387232132428805796601924),(444,140204712902849),(446,1121530463204860105),(449,972865490711117969),(454,140752589430941),(463,140754200338613),(473,123159329702032),(474,9408979025203169960124),(479,14648255077280830267396),(484,75264229462674642682151064),(487,140754200109209),(490,20771378191898561579147963273188712468),(491,15385021453371428806681),(493,990910679573102740),(495,1031441426146336915),(497,1148557009912430812),(499,115465033918169381509677135),(508,977398225181523992),(513,29319808824936074953621524),(514,8449622216635707965641),(526,10671505540),(529,210474592351347643211564916753),(530,1116976278525190197),(531,13134644787616005259300),(532,126035128804232467466305562),(533,869283245211238428),(551,37782916742528135638458397),(556,118757994504345),(575,12986944727639021322271),(580,12752142511),(585,1585320401457127441),(587,99516339626118),(588,1139534415481462938),(594,8228216247351033626654),(595,6678405983748827086872),(596,9371954918370355814558),(599,12013584516),(608,77379554494591463348224176),(609,76473782561664169179316385),(615,140199679353004),(626,7139962825381313670526424177975326),(631,76473561146694288360972484),(633,1062977070777794724),(636,77380661294731738014687439),(640,8412670170691841892436),(642,1153058409174278345),(650,4021845121114304888878),(672,140754200305865),(680,134702322122836),(682,1022438075987951764),(685,1148548762098712766),(689,127555161342085),(713,8264843990133075779605),(715,1720444882952626235),(720,9408690755789120635016),(722,940942028867007175288410374204),(723,136346421878869),(727,1153061705292939424),(735,1153060608667254972),(737,3383639),(747,9371648623562545864725),(762,140754200363237),(763,38388006945228844220153904),(766,11400650838089163833364),(767,1535796199658586172),(768,3547445),(769,1860056471401324606),(770,13134568226422340083780),(771,15089778950056423038980),(776,3514649),(777,3547417),(779,1153060608667254963),(780,954848886466486293),(781,3547421),(782,13909417055807135875151),(784,3547423),(787,54709354136824269037674588),(788,3350821),(790,213861052039244),(791,217707194990636),(793,224854020571180),(794,1148555359906676908),(795,1026930674592751688),(796,3320765255824928464902),(797,900825483422638105),(798,13134550210373355151433),(804,972865490711109768),(806,136904567349449),(807,75263823598275124474265800),(808,3547457),(809,9408965514403885097150),(811,8301994206003068993669),(813,14020088513049668362285),(816,257520848090832965900827885576),(817,3481929),(819,222657145061452),(821,217709342736460),(822,38386973832971928358617119),(825,77380587633871626778149068),(827,3514711),(828,3449173),(830,38388007008281438160666684),(832,1589840493759094846),(834,7969952794534355206277),(836,1098981675319402643),(838,9408969986663605567636),(840,1139514621720789020),(841,7969898772232433369169),(842,125906229338259),(845,117110136406169),(847,3514721),(848,13577366643733887983633),(852,139100368904339),(853,3449189),(854,3481957),(857,201764276387884),(859,1148555909729329329),(860,3481969),(862,114861087508177387602190381),(863,10268852356),(864,117110136520837),(872,134152566505605),(875,3416445),(876,117112149426308),(881,139100368904340),(882,66498890031610683836121220),(883,210562785665106),(988,103366241001605),(989,1720444885033271358),(990,188022797295701),(992,1139534415213011140),(993,77077323026176458423279776),(994,3416421),(996,3121505),(997,37783433354953239219109968),(998,37783433354953239219109920),(999,1148557009039925461),(1000,12544348973408069525524),(1001,3383679),(1002,3137917),(1003,38388006873161902521286687),(1004,87421443260548),(1005,10671562884),(1006,1153061708783009985),(1007,134702322122872),(1009,977365239832674376),(1010,9335065929974877429893),(1012,977347096280104984),(1013,25703686248),(1014,1148557007496159389),(1015,8302025742199402438809),(1016,423388948346871828),(1017,1157562001888608320),(1021,38387896273767753061204000),(1022,38387453493361538668937248),(1023,77077323035185857238147232),(1025,1855536379099480096),(1027,9445881521097653362847),(1029,140754200232137),(1030,3416405),(1031,2892117),(1032,1049444273005068352),(1033,8006751703236677795904),(1034,1873550777474744352),(1036,1720444885033402462),(1037,139104932864216),(1038,14094852773213029253207),(1042,1148557009912430780),(1046,689132662241525788),(1047,12953534641),(1048,8006697660043565269044),(1051,136905573990601),(1052,1121515067960950836),(1053,139104663568468),(1054,139104663273524),(1055,3320765255823988736044),(1056,139100368904325),(1057,1098995419684708499),(1058,9335178524913699397813),(1059,9445872513898734166197),(1060,9445872513898734067869),(1061,77380587606836832189685934),(1062,9335025395928627650708),(1063,134153036538004),(1064,105015844151461),(1065,7969898751339095335045),(1066,1026904286045216792),(1067,10268754052),(1068,29319845709414273399390228),(1069,3514709),(1070,140204713124072),(1071,9297843613625530097688),(1073,7822144650911939199040),(1074,7895931627206777421888),(1077,23690420328),(1079,224306882363473),(1080,8191327264458146988164),(1081,13134550210374361653293),(1082,22885113960),(1084,1253508),(1085,4612231011163079073852),(1086,14020097521897922011165),(1087,136904768659609),(1088,14093884498192089227295),(1089,9482747966750613733440),(1091,16711852233),(1092,711652310518341665),(1093,257520848090832965900962103304),(1094,1153061709319880926),(1095,130307698565256),(1096,1135037413796184200),(1097,139100905971886),(1098,37783433305411993916112928),(1099,37783433305410893599178784),(1101,30226466255621554296102916),(1102,940942028867007175288410308644),(1103,136901345706132),(1104,7748752081750438496603893685411872),(1105,38387896215219308503482400),(1106,1711437685778645084),(1107,12544222866021097578525),(1108,140754200363189),(1109,1711437685778513980),(1110,1711437685778645052),(1111,37782916796576829731733536),(1112,29319919496391666742583325),(1113,1585320401322975264),(1114,140204578291884),(1115,1153027619291390109),(1116,1585320401456857105),(1118,810733700538114069),(1119,3121493),(1120,114860497212360430753120276),(1121,8412616116498780954676),(1122,7969808679346279424133),(1123,134153036538020),(1124,37783433282889047305846804),(1125,37783433354950489835978772),(1126,1711436585126035539),(1127,117110136283270),(1128,106115557138606),(1130,1711436584052219964),(1131,3023201),(1132,1098981675319574661),(1133,1098977826827509908),(1134,139104932921537),(1135,109960827248721),(1138,12987079838376689066064),(1142,106390158035979087915786269),(1144,27808430166941764950327304),(1145,1153061709319880894),(1146,12618144956902162473030),(1148,3579091736498750930976),(1149,1126034062429560979),(1150,136904768676053),(1151,309516445619280203025519771668),(1152,7674552683927042113669),(1153,9335025395928627650713),(1154,29319661241973535297241117),(1155,1711436586065633372),(1156,12987079838376689066057),(1157,53199193175658590463164552),(1159,1121506818872516756),(1162,38388006945224996063674397),(1165,12544348967910376710169),(1166,140754200232117),(1167,954848893111279748),(1168,1153058410180911319),(1169,9445881501854723211423),(1170,12544348966810663755796),(1171,140754200305877),(1172,136904298897601),(1173,117658348617861),(1174,16443228326),(1175,1121530462735098049),(1176,1121520016703365301),(1177,3121509),(1178,37783433323421443348201508),(1179,1153027620096704657),(1180,14429503620),(1181,1148555359034204353),(1183,38388006841633956014825492),(1185,38388006850642804872568861),(1186,73752444805181622010978437),(1187,1153027619291398301),(1189,1148554809546907801),(1191,1711436586065633340),(1193,1153027620096696465),(1201,140200686010534),(1202,4686036011203080994878),(1203,103366240837765),(1204,103366240018453),(1205,38388007003775639040278559),(1206,14363033683),(1208,124807187701924),(1209,12101532526851450347528),(1210,124806717800596),(1211,250093207781356229803358027796),(1212,14020088513048594620445),(1213,1031423832416747653),(1214,1153061709319389359),(1215,37783396443444095414935572),(1217,96718751334932020552007711),(1218,11946737727),(1220,4686035992509906690079),(1221,1153061709319479477),(1223,38388006850642804537008153),(1225,9335065929974743187604),(1226,139103321989265),(1227,139101174472878),(1230,73752444949314401467441285),(1231,138548934615101),(1233,9298185943824139460677),(1234,14093884498192089202719),(1235,102762421323924269040902169),(1236,3579051200253008257049),(1237,130307430383781),(1238,140754200223957),(1239,1153061709319749822),(1241,38388006895683750760792096),(1242,136353871233054),(1243,106115690905630),(1244,12986944727088862855199),(1245,130307430523052),(1246,38386973864499874327928857),(1247,9445872510600199241915),(1248,73752592536779443454517405),(1249,106115557105821),(1251,9408979013656820613184),(1253,1585320400853245984),(1256,118210385412126),(1257,12987070831176964505632),(1258,1711437685778587708),(1259,126035128849273411945013284),(1260,1761412),(1261,309521886043794948981476966473),(1266,139101174407316),(1267,139101174407332),(1268,8458396230616527526634116325482564),(1269,140204713033921),(1270,1153027620096835759),(1271,76472380379406792505098386),(1273,117110941851805),(1274,604183655912936430039030988932),(1275,1121517267924459668),(1276,110510717608068),(1277,12987070831177568526368),(1278,1130537659036631188),(1279,126035128849273411945013316),(1280,15054128484548317233184),(1281,959366236432547972),(1282,1711436585126035547),(1283,29319919527918515347783700),(1284,1153061709118423246),(1285,959366238379032733),(1286,1842000837849948164),(1287,12544348966810663755801),(1288,9799082121),(1289,1148538315999994054),(1290,12544240884268098854917),(1291,131405062922374),(1292,119861130461395),(1293,1585320401457348681),(1294,139100368904345),(1295,37783433354953239218593817),(1296,1148554810553540761),(1298,7969898762884168753285),(1300,139104932864153),(1301,9335065929974743072916),(1302,940942028866989159238418833461),(1303,1148554810553467073),(1304,16040845486),(1305,194070111248466),(1306,188024743510103),(1307,3579091739247999860768),(1308,4464580493531580858400),(1309,37782510954692559136620573),(1310,12544240880419607224340),(1311,544988887534608416),(1312,1711436585125765173),(1313,139104932790465),(1314,187473041481813),(1315,4464580493531446640672),(1316,972865490711117959),(1317,37782510954696409709248544),(1318,8376949631491195938415345142317100),(1319,846779399948766841137961443332),(1320,29319661241973536102719517),(1321,12986944724889504325663),(1322,52896666541324006669254792),(1323,12752167047),(1324,23690420325),(1325,1139547609352544449),(1326,1720444882952806479),(1327,10330415389651731947528),(1328,13577272056596035665965),(1329,9445881505703013900445),(1330,1153061707239014572),(1331,9408965514402811355326),(1332,9445872506202488479932),(1333,999917878962176135),(1334,267426484283635822124312592404),(1335,1031423832416821381),(1336,881516070650823149021578166292),(1337,12544240884268099248148),(1338,3579091739248268337184),(1339,563003285842878496),(1340,9003002018649834406021),(1341,9187469459386929922181),(1342,1585320401456848913),(1343,8117540287063193264261),(1345,9335178530960543547549),(1346,9445746381771073093791),(1347,1121499673456427141),(1349,12986944728738600050713),(1350,1121499673456427156),(1351,130307430326444),(1352,1121518367436087431),(1353,136905573867673),(1354,1139528917520195737),(1355,76472860125378542650794137),(1358,9445872510601273245907),(1359,999919528296767623),(1361,1153058410180829385),(1362,12986944727638752878617),(1366,1148557008301646017),(1367,140204713124056),(1368,140754200207513),(1369,9335065929974743187652),(1370,959366238378950809),(1371,15369412756),(1372,707149264137109638),(1374,139104932921560),(1375,38388006945224996063715360),(1377,1121513417351659677),(1378,711647912471830561),(1379,77380587633871626241040558),(1380,959377232287178900),(1381,37783433305411992103944221),(1382,1031423832416788613),(1383,1148554810553540809),(1385,12953469103),(1387,1044940128655818916),(1389,1098994319703179412),(1392,846776246755074181),(1393,1148554810553598177),(1394,14093884498193632993367),(1398,71637267518359673010102420),(1399,9445746396616225054880),(1402,139101174407341),(1407,1126034062563754162),(1409,56494238584414953737772551930726752262),(1411,37782658542159797328248864),(1412,84122438541444),(1415,127554355929223),(1416,309516445619334251718941900832),(1417,14295670917),(1418,1144031963700273247),(1419,4464548962835221446687),(1420,188023132897367),(1421,711654512695975969),(1425,1540281106178916383),(1427,123709689569425),(1428,77380587633871626241147053),(1429,1585320401457225760),(1430,136353871233048),(1432,16712015972),(1433,109961431023646),(1435,9372085499664435216408),(1441,1153061709118423233),(1443,140202833617053),(1446,1144031963364728927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722615,get4 s2722615 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722615 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e0b283a10979 0x141c2b581970061 0x14442a487ab0476 0x99c2d885ad0a1e) (w 0x8840bb89b705d2 0xec3a5804b0e06 0x180434c86df154a 0xf4433f880d10b6)) (q (w 0xee41f283cb088a 0xc604e80eb095a 0x31c2f080010f5e 0x6112800f0b4e) (w 0x23622283b90119 0x2c61e8880f0965 0x1c5a063c5070be9 0x3340ee422581a6))) (q (q (w 0x604397425d81fe 0x3c050808f04ba 0x169c38b841501ae 0x1ab436f8a2c84bb) (w 0xbe41e9867b10b6 0x10542c58b310772 0x113c18d87248673 0xee420a83390c6e)) (q (w 0x19a18dc0c70a82 0x216c2a686ad0dbe 0x23fc53686750cf6 0xbd428882f907a6) (w 0x97418d870d0e2a 0x9d406385410772 0x19e00085a7001e 0xa9c59882f90145)))) (q (q (q (w 0x1ebc033876a8147 0x19e3b5800f049e 0x1e7412ec44505e9 0x23459942f58772) (w 0x23617a87770e1a 0x404683cf0e2d 0x169c06387a50b4e 0x19e033876b0002)) (q (w 0x1daa046c58f120d 0x19e3d7806703d2 0xbe428880a107a9 0x83c3bd872f04ce) (w 0x1c5c0c685410586 0x16ba0f4c3b90f3a 0x1144382420f850a 0x40f4800e85eb))) (q (q (w 0x83a0f4c5a700ce 0x9740f4420f82fe 0xf3c3bd41e98772 0xbba18dc71704bb) (w 0x83e10782c5042a 0x2d0c3ee81b31461 0xb162ac855312c6 0xaec3298a3114cd)) (q (w 0x161215dc21b042a 0x7a418d4339858a 0x1cba0f4c5a70002 0x15141a6837b8586) (w 0xee43ce80a30a22 0x3c03381e9013a 0xb943d840a38b4e 0xee42c282c506f6))))) (q (q (q (q (w 0xf2c1f2858b0836 0x419280a301d6 0x3c0f485a700ce 0xaec2608a2e8147) (w 0x16341628b430582 0x1c94172834d0f02 0x1ddc31b83b90586 0x169c0338001001e)) (q (w 0x28e05181e909b2 0xc395842b0601 0x1e8a001c3b905ca 0x15042c28003058a) (w 0x19c00080a30a16 0xe00781e90b4e 0x106c01882c5145d 0x19c00083e50796))) (q (q (w 0xc25680eb0b4e 0xc2051c00f03d2 0xc051850b0672 0x19c000800f03d2) (w 0x31c3d240038b4e 0x1ebc00085a70006 0xe0bf820e8003 0xcaa018c17f08b1)) (q (w 0xb604a832f005a 0x242033c2350029 0xd52048c173055a 0xe8425a40958596) (w 0x28e40684850d32 0x1c612d859900e1 0x169c00085e50f39 0x120c2ec82fe82e7)))) (q (q (q (w 0x120c3f9800f049e 0x5cc00085a30b4e 0x83e112874483d3 0x3c0b98235002a) (w 0xab618c832a844b 0xe6c48483cd0059 0x1c8c1ab890f0ec2 0x198c34b82250e16)) (q (w 0x179c3de86870b86 0x7a40b980010b4e 0xb600780a1011e 0x4dc2e6839703f1) (w 0xabc336837504e2 0x110c1078155002a 0x18840b987f1086e 0x1ef433b86e90d16))) (q (q (w 0x1dac016800f03d2 0x1ec400085a70bce 0x93c2d380010bb2 0x179c3b5402d801e) (w 0xb6000802d0b4e 0x4de38b8a290f39 0x203433182ad1605 0xbe41dc86830d0e)) (q (w 0x1e9417c83770f7a 0x16120b9c00f018e 0x93c09b41e98a16 0x7e600780010b4e) (w 0x120c01681730b4d 0x16120b9c1f90736 0x169c2b48225854e 0x5cc153c02d0002)))))) (q (q (q (q (q (w 0xa841a3809482e7 0x1a6421a89e90ce6 0x1d140aa8a530202 0xbe41cd859901a6) (w 0x1e9438b87b10e5e 0x15a41dc83e5018e 0x4640f84095895a 0xee406380950f4a)) (q (w 0x161a04ac4ad05aa 0x25407581018836 0xc942b483e50796 0x169c0fc8095895a) (w 0xa9c0b9802d0002 0x14f446b84ba8003 0x1cbc0a1890482e7 0x1dac18a825b0736))) (q (q (w 0xf941e583250202 0xb409b84ad0ad2 0x28c37a4101801e 0x62439d8447114e) (w 0x96c04887250286 0x142c20d8761062a 0x12b408085850b0e 0xee41f283cb026e)) (q (w 0x3e016800f0ad2 0x28e2c283c90b0d 0x2cc437e82f90845 0xdec2c289950e8a) (w 0xee43b58225014a 0x15a407580a30b46 0xb400783cb07ca 0xb60fe884a801f)))) (q (q (q (w 0x16642e8838b135d 0xbbc143821e814b 0x40615f8177126e 0x1dac00784fb11b9) (w 0x5fc0598246801f 0x7c6295883e8313 0x13d20fcc00f0b4d 0x1eb20d7c30b035e)) (q (w 0x854175400f801e 0x1cbc458879c844b 0x125412d8315031a 0x1c5c1dc80910e8a) (w 0x1e7424288b0848f 0x244397818d0e8a 0x91c3d8800305b6 0x28da123c3b90e2e))) (q (q (w 0x111c0a583b90906 0x3b4048879d0e8a 0x1c5c3ac81890e5e 0x13f43d24091848e) (w 0x1dec3ac81b901db 0x168c12380910592 0x7e4281800f03f2 0x54c4014091801e)) (q (w 0x1d1437e85c30742 0x70c06982210f7a 0x35c066800b034e 0x1ec402b87a50906) (w 0x1c5c3bd84fd0f3a 0x17a400781f909f6 0x12ca048c0910bba 0x140c04841898d32))))) (q (q (q (q (w 0x962048c1f9001e 0xbc02c41f995ea 0x91e129875880b3 0x13f4123816b0f49) (w 0x246048800f0026 0x70401784af0499 0x13ec12c81b30ac6 0xa5c4cb882f0026)) (q (w 0x3e0078091050e 0x1daa048c30509dd 0x564395400f801e 0xa8629888f2850f) (w 0x19ca153c85310f1 0x29415042ad86be 0xab615685b88543 0x2b3215dc5690769))) (q (q (w 0xfd43f242c5844e 0xb6e27f863c8593 0x2c8a0d7c579035d 0xfdc32742e5877a) (w 0x1d6144807485ff 0x3ba180c1550cd9 0xef420140ef838e 0x26e0b7809a838f)) (q (w 0x2c42038c5dd00e1 0x79c547431989fe 0x17042b283e109da 0x15d423882430abe) (w 0xce614f80c1047e 0x189a1aac5e5124d 0x6dc392435789fa 0x1dec19f879c86ef)))) (q (q (q (w 0x1e740db872e86f7 0xe2e2ec87b0836f 0xaac3af425d84ba 0xf2c12e80a30bb2) (w 0x28e007856907ca 0x16141cec4fb0001 0x3c2b480a30bca 0xed6127800e8147)) (q (w 0x15a41e4c5e50b09 0xed61da8758879b 0xf3e2b48a930e2d 0x294c29c86e70b99) (w 0x281c2218a4d0d2e 0x5541578271038e 0x4069873b002a 0xed41dc83cf0e1a))) (q (q (w 0x16221eac00f0906 0x20c441c43eb8fd2 0xfac1ea87090e9e 0xe742b485a3076a) (w 0x1ec2051c0a3001e 0xed6007839d04c6 0x159c29183471431 0x7f421a859d051a)) (q (w 0x295c0e08a0710a2 0xf2c0058045036a 0x210411383b907ca 0x15a4463819f0d52) (w 0x120c14f816b09ae 0x13ca146c00f02ce 0xa340db429f866a 0x106c2c441b7801e))))))) (q (q (q (q (q (q (w 0xa340db837a851b 0xf941e580eb076a 0x3c1ce83cd0ad2 0x1e04549871c836f) (w 0x1c3450e8376866b 0x6dc1f58335079e 0x3c1ce82630ad2 0x13fc00040a38146)) (q (w 0x1ec41ce885c836f 0x179420d4335801e 0xf2c2c4858506ef 0x3ac192856907ca) (w 0x2121bdc00f073a 0x23d42e1869714a6 0xe6c52283d3064e 0x4dc00783b90906))) (q (q (w 0xf941ce8abd0836 0x3c1e5832506f6 0x3c1ce85690792 0x28c19a800f0002) (w 0x162407e83768003 0x4d40d2839f04ae 0x116c11e40a38ad2 0x43d640fd8b36)) (q (w 0x8f6359852c8003 0x95e0b081670e09 0x175c0f182c50f55 0x28740758781166e) (w 0x294c1cd8724864f 0x170c34b88ed09ca 0xf9458a832707d2 0x3c0698a1d0772)))) (q (q (q (w 0x1c5c04e8758864f 0x25409b43358002 0x15a42c2825d09f6 0xcd41c5800f01d6) (w 0x4de0428334812b 0x3c09b80670f39 0x28a43ac80950002 0x15437e4067866a)) (q (w 0x7f434b81c10926 0x120c1f4824d0b86 0x1b8c44985930366 0x15a41dc884f044e) (w 0x19c0078001011e 0xf2c1f2828d054a 0xe7413185690002 0x20e204ac067001e))) (q (q (w 0x4de11885a3082e 0x98c09b83270eed 0x3c0338001073a 0x6dc3d24001812a) (w 0xf9419280a3001e 0xe7403380010796 0xe742b483c9001e 0x8343194001801e)) (q (w 0x224c14140678422 0x600087ac812b 0x72a04ac5750129 0x28e2ba8893137e) (w 0x409bc0ed0025 0x3c1288758836f 0x2b5c126420d8002 0x16d42db80a30366))))) (q (q (q (q (w 0xa7411381a509e6 0x15c38b421182d6 0x3c09a82550ef6 0x140c10681b709f6) (w 0x2132000c0010026 0x292007c0ad078a 0x8c1ed40a58582 0x4d645084ba8047)) (q (w 0x6de02e80bf025d 0x43c09f8b2700f5 0xbb401682f080f7 0x158c0f381b0805b) (w 0x11b41a5413f837a 0x7f40e5420d88be 0x976127876683fb 0x1ee02e817100f5))) (q (q (w 0xefc1de82db0cd5 0x2b4005417187d2 0x2b6056810a84c7 0x96a085c30d0695) (w 0x9443a842838bd2 0xa961288862851b 0x15cc22f83c307b1 0xbc60cf824085b7)) (q (w 0xc3637f803f0ef9 0x6aa193c51f0695 0x1b0418941ab84a6 0x1fbc05d8a2b0aca) (w 0xc0a19ac4630812 0x6343e14303881a 0x126c1a543778812 0x147c2318409152e)))) (q (q (q (w 0xd6c1a5437b8f9e 0x10240c684d301fa 0x2bba07ec4630ae6 0xab21c5c409031a) (w 0x118c2b9837706f6 0x140c3bd43778b32 0xe7e1d184c886f7 0x3f21dac0870189)) (q (w 0x29a207ec4630716 0x157c14982f10a46 0xf162b984630ce6 0x2aca1e4c9950761) (w 0x15cc0858327153a 0x56c38b410b88c6 0x2cac31c43278e5e 0x1c140af86ea879b))) (q (q (w 0xf7c10086be82bf 0xfa21e7c73b0e0e 0x103401043d3876e 0x2a0c2ae890307c2) (w 0x2d40bf8aed025e 0x8614c84710ae6 0xf4e20683d307b9 0x1b0c3e985c30269)) (q (w 0xf4a09ac6cd0d3e 0xc1c04f43d3816a 0xf560a58084813f 0x35c32480b90015) (w 0x204c1f0c0571592 0xf4c38f43eb8ec2 0x80443c43d38e76 0x108e06b86e48807)))))) (q (q (q (q (q (w 0xba20b8c31702e1 0x1bf4110805f04b2 0xd02174c14302a6 0xc1c20680570a12) (w 0xf7c10087d88857 0x18c00543df8e4a 0x4bc09580ad0136 0xf7c05a829901a2)) (q (w 0x10aa031c57307a6 0x11c425987250722 0xe941a5409b886a 0x103421583ab05b6) (w 0x2b639286ed060e 0x34607580d3079d 0x12cc1c8842b1665 0x3460a580d1086a))) (q (q (w 0x4bc37a805d10f1 0x2b405a8299013e 0x34404d806302a6 0x18e0a1800107d6) (w 0x1dac14c82e9025d 0x52c3978471016a 0x21451f814302aa 0x26c201877a8137)) (q (w 0x1b3434f84b7086a 0xf54392409f8afe 0x10341f040218042 0x55459940ad8286) (w 0x8434f806281a3 0x15fc36186cd0b86 0x50c05680d107d6 0x86000809b013e)))) (q (q (q (w 0x18e39b80bb0129 0x3ba04ac3790e71 0x94439b8063044e 0x842428479012a) (w 0x1584048406381a6 0x840318b4c8123 0x18e38b802187ca 0x89c14e84cf1125)) (q (w 0x27e0708a028137 0x2b63ac825300c5 0x196589809f00c9 0x19458a4095812a) (w 0x121412a8479012a 0x26c038876a80cb 0xfb417283cc80e3 0x1b3409a85c30d3e))) (q (q (w 0x15fc51f87450d86 0x2bc005802b01c2 0x2c4c3b587b113ca 0xf9401080ad00e2) (w 0xf94032806304aa 0x233a010c0ad00c6 0xce4427871f01c2 0x56c0a780ad0d22)) (q (w 0x15cc031802102ce 0xae15486808043 0xdfc1a580910605 0x15c21582db067a) (w 0x18e1838573081a 0x13ec076837b0e2e 0x1c604480c480cb 0x1941838211048d))))) (q (q (q (q (w 0x8427d80ed06f6 0x134c1ad83c88043 0x118c0c6838b0812 0x265c16e848880cb) (w 0xddc07e40898aca 0x24623185e90716 0x17a4032850900c5 0x1e741f2876b0122)) (q (w 0x18e12887170042 0x1c515830f0d7d 0x18c3ac80bb066a 0x1e7438b8409064a) (w 0x108c3ac40658042 0x1943bd820100c6 0x1e7438b840908c6 0x159455a40658042))) (q (q (w 0x18c3ac81a50fde 0x1e74231871700ca 0x27b40e540638042 0x157c2ce82f1105e) (w 0x94c3ac8293108a 0x1e7423185730bd2 0x1daa010c0630042 0x86031802104aa)) (q (w 0x1c62031c17107d9 0xbe44ff406586aa 0x242c0dd409189fe 0x1740d181db042e) (w 0x25ea029c05302fa 0x13ac4d540958186 0x262c03988250576 0xfd41f9409b9152)))) (q (q (q (w 0x155c1f9409f8782 0x112c13e8894815b 0x3be2258b0681a3 0x22c13081250225) (w 0x48c01440fd8272 0x2c0e481ed03ce 0x29ac29183310666 0x16f42df857107e6)) (q (w 0xa6045813901fa 0x4961a383490761 0x166c09284050559 0xa424c412b88b6) (w 0xf0c0954135878e 0x5c63c5883b0257 0x43ca81390931 0x13340bc84c902e2))) (q (q (w 0x1414156417d88b6 0x116c09281db8ad2 0x5e4264817d0b36 0x1d8a0bcc45b099a) (w 0x4010870f04aa 0x4ae2b9812a82fb 0x8463b282550e21 0x4e622d81390999)) (q (w 0x5f409c84990421 0x13340bd817502f2 0x2124196413988b6 0x13241d781910b36) (w 0x4e422d84cd05aa 0x166c1a3813482f3 0x5f622d84cd0992 0x159c15184e912e9)))))))) (q (q (q (q (q (q (q (w 0x16f42dc82ad1652 0x1d4a10bc59b068e 0x42ba824784a2 0x44c11582168577) (w 0x2ca413082a30246 0x10c42cd83470b7a 0x60416a845b0576 0x41458246842f)) (q (w 0x91c0dc82a2848f 0x155c2de82ad1652 0x6040be82170866 0x166c1a382d502f2) (w 0x116c2648139099a 0x12b40be886482f3 0x1d4a0bec45b099a 0x1c44423821784a6))) (q (q (w 0x422d859b0eca 0x132401484cc848f 0x5f412383c70932 0x42cd834702f2) (w 0x29ac18f402988b6 0xd240c583b082f3 0x116c26684c9068e 0xfca123c02902fb)) (q (w 0x5e61a483c702f2 0x148a108c0010421 0x16f42df81c90ae2 0x44e04580fd0226) (w 0x63c0c282110932 0xd2401482470762 0x1334264859b068e 0x148a014c13908b6)))) (q (q (q (w 0x16f42dc81eb018e 0xd1c0bc87950ad2 0xa4000845b0b36 0x76c09a87948423) (w 0x13342cd83470422 0xa4000845b0992 0x1d8c01087648053 0x10cc1458122826b)) (q (w 0x841e189930ea6 0x1c3a0edc45b0b36 0x20f42de81db04aa 0x4940c781350b36) (w 0x1334264813902fa 0x5e6014817908b6 0x10ca0edc2530e1d 0xf0c4c98a7900e2))) (q (q (w 0x5e411881db0ae6 0x166c0be8125030a 0xa422d84cd0992 0x10cc130812280e3) (w 0x116c2cd83c31326 0x160c28382ac8247 0x16f4091878b0992 0x13342cd80711076)) (q (w 0x1c6014813908b6 0x211c091c2530ea1 0x6aa092c70f0322 0x1c3c09281871092) (w 0x218c0dc828c824b 0xab42828171024a 0x4e426684ad0b36 0x132403883af0256))))) (q (q (q (q (w 0x4920b8c02908b6 0x4e426684ad054a 0x5c441d859b107a 0x132403883af0256) (w 0x1d5a014c02908b6 0x44a038c8c314e2 0x1264141817b030e 0x116c2cd83470bd2)) (q (w 0x15a42b9841e8227 0x10bc01480fd0b7a 0x44c22d859b0bd2 0x2242de4029831a) (w 0x43a940fd8aae 0x94c3ca41258ea2 0x76c3c5412b8e22 0x15cc092812b0002))) (q (q (w 0x211c2618569024b 0x3f4219818d0226 0xa422d859b0bd2 0x6ec27581b08053) (w 0x16e402c80fd8382 0x265c0d9892b125a 0xa414b82dd05c6 0x17a42cd845b108e)) (q (w 0x6340c7817b0226 0x3f402280e88053 0x6cc126892b045e 0xa5c16e82e3132e) (w 0x49442385bd0b72 0x116c4238029067e 0x5ec08985e90b36 0x126c5a14029831a)))) (q (q (q (w 0xa60148282808b 0xd5402cc0210f59 0x44e41782ea81fb 0x27ba07ec0fd0f11) (w 0x3144c9412581be 0x3161e083f50592 0x276209cc49d073d 0x21c20b8c7950592)) (q (w 0xb24085849d01be 0x85a085c3c107ea 0x5c40858711023a 0xd5407e80290bd2) (w 0xd5407e812a8217 0x28a08ec0fd0ea6 0xa4c57a81f9044a 0x28e23185e9023a))) (q (q (w 0x17a414983610789 0xe3406f80c4823b 0x42c05187c1023a 0x48c3c540a38bd2) (w 0x1c3c1c6812505ee 0x17a407e80a30f06 0x8b412481128147 0xbac132882e818b)) (q (w 0x2bfc1db88f081fb 0x14840f381bb0072 0x3f412c82e10496 0x50c2dd85bd086a) (w 0x74c1c6811504b6 0x42e2f480c50052 0x2c0d0801703dd 0x25ca089c5b3002f)))))) (q (q (q (q (q (w 0x1e9c37f877d05f2 0x1f14331807104a6 0x3cc306860f101a 0x13ec01c800b00a2) (w 0xe60f3813f0376 0x44c2df850f0a42 0x20bc17582590496 0x265417b810b0b3a)) (q (w 0xe3445e825b0286 0xe2038c0e70bd2 0x50c4ca82f70a1e 0x17a41c688bd04b6) (w 0xb8412580170ae2 0x1c42a980fd04b2 0x37c08a825b018a 0xa40e985e9071a))) (q (q (w 0xe1c104401781ce 0x131c1f9834b0712 0xd2a01cc467097e 0xfcc264837f06be) (w 0x31612986f080e3 0x31401f82530e9d 0x14bc10440c5861a 0xe4038849d00de)) (q (w 0x13ec2b1800a80df 0x1b342bf87ac80e3 0x1c406280f30c22 0xe430b806f07f6) (w 0x265c04481b3049a 0x39c00b82dd05c6 0x50c09288bd01be 0xe340e9825b132a)))) (q (q (q (w 0x28c1e580290bd2 0x5e38b82f7155a 0x28c014c0010f25 0xcdc0054017802e) (w 0xe8c18e80e701be 0xacc1a7403987f6 0x5c0c6828280df 0x1c61f88320802f)) (q (w 0x4d4044c0130ec9 0x9e441682428147 0x52062c23104ce 0x93c38740fd84e6) (w 0x44e04380e88217 0xd2a08ec24f0ec5 0xa82091c4a30942 0xffc26841258bb2))) (q (q (w 0xf6c21a85b08257 0xf4209ac2f309be 0x1fac40c413f90f6 0x178c24f812a82e3) (w 0x5e621c8a048257 0xf6a0bdc5eb0a81 0x21ec4bf417d88ca 0x26e4500418588a2)) (q (w 0x64628b85a8831f 0x68611388d11519 0x5aa0d5c4450965 0x17844d641b18502) (w 0x7062a389068373 0x17840e9c4011015 0xbbc35b82ec83cf 0x7cc41f41ef8baa))))) (q (q (q (q (w 0x114c220826f04fe 0x5f6204817c83e7 0x6ea0fcc18d0ffd 0xeac19d4211836a) (w 0x8962948818842f 0x18cc166827f0b55 0x151c2a28368845b 0x89c01a8962848f)) (q (w 0x18740f9894e806b 0x1b5c288858f114a 0x1ae436187d30d8a 0x91c2d441f38d96) (w 0x15242a788c88493 0x8a11dc5fd0476 0xe1403c4023804e 0xa12013c1830106))) (q (q (w 0xe4c47c40798432 0x141c47e40838902 0x1184013834a84b3 0x11841a5402788de) (w 0x22c093425b88de 0x10b408b4261810e 0x9be18882b6822f 0x22420bec0b502f9)) (q (w 0xc2c0ea83410752 0xf7400e86d883ab 0x11940be8a4901fe 0xd2423a401d8302) (w 0x17942c1417d868a 0xa2e12389da8507 0x13c1d2806b1201 0x1ae1f78aae809f)))) (q (q (q (w 0x12d2146ca6b142d 0x197c34c832f01e2 0x2b414685ce81e3 0x281a056c5530aae) (w 0x22ca146c4450772 0x24604882a18d32 0x1e64a38079126d 0xa8e5098a9f063d)) (q (w 0xfca0eac1d510f1 0xdfc23983f70782 0x4fa152c35d0692 0x53c25d413f90ea) (w 0xd1425442ad8916 0x2e605c899c856f 0x432131c0bf04c5 0x122c54542bb9522))) (q (q (w 0x20fc13b82b48593 0x172c40c81f70b2e 0xb6e33386450b1e 0x15fa131c0e704c5) (w 0xa1409642dd83e6 0x2822096c219043e 0x29ec4ec42198b3e 0x87e1e0843507ee)) (q (w 0x174c56382051119 0xaec4fb42058b32 0xb861e083f714f6 0x1692068c58f01a1) (w 0x28f2172c7c50dae 0x203417c85110c0a 0x77c0fe42e98f8a 0x97e0dd81fd84be))))))) (q (q (q (q (q (q (w 0x1c9a178c1611595 0x1c7a181c76304f2 0x43884307829a 0x5443a0430d8e1e) (w 0x177c48e430f8df6 0x1eec0fb8818863f 0x2962ee80a48643 0x210a01bc03700e1)) (q (w 0x63409540718af6 0x1162cf80448257 0x13e209cc3fb0271 0x176404d432d8946) (w 0xcbe27e857e8137 0xa92137c0bf04dd 0xc5c04142a58702 0x4b60c1812c8107))) (q (q (w 0x2a0f9c4fd03e5 0xb1434a81a5161e 0x94427d81370eb2 0x3b2198c2df0026) (w 0xcc4009876b0362 0xcc612987168363 0x7520d8c1b10eb2 0x3b41bd80570826)) (q (w 0x4c27d80010362 0x43e087834a8363 0xb3411684551149 0x18b434783430b1e) (w 0x46e2b7811a83ab 0x8b640c85350965 0xcce00080210f11 0x13d20c8c3530321)))) (q (q (q (w 0x121451c43358aaa 0x1c6a19bc3a102a6 0x36c11b433981b6 0xee451e433b804a) (w 0x3de07b8236867b 0x251210bc305042d 0x18ba05cc0b90aca 0x154c4fe4305877e)) (q (w 0xd062ab8ada867f 0x22b21a3c0b501fd 0x1b5c3e2851d10e6 0xe840a984bc869f) (w 0xd4e0b389d282a7 0xd6e28d844d13b5 0xabc0aa848b1145 0xd862b6883686bf))) (q (q (w 0x3be0b0827901dd 0xc5e1c983171115 0x1121b4c4951631 0xabc4b540458bc6) (w 0x12cc1a885a886ef 0x7b403443518892 0x7b61a4821880d3 0x1d62019c3890065)) (q (w 0xa4c3ac421991a2 0xde6223878c8527 0x4b6142812d0261 0x232c40685350311) (w 0x1d62098c44507a2 0x3e405c41898d1a 0x7b205cc57b01f6 0x11141e840f98942))))) (q (q (q (q (w 0xa162c7867c83db 0x2a146c4830519 0x22d4132437f81b2 0x11da1c0c1cb0582) (w 0xc7424e8139013e 0x1e3a04fc3450692 0x1c9a09cc7990362 0x1e2218ec7290362)) (q (w 0x4fa1c2c7930362 0x122c116413f84fa 0x1b3434f86c30fa6 0x15fc36286d7114a) (w 0x27cc3ac4387888a 0xe2e07287068713 0x1f4c34f822d1149 0x1b1436186cd0dae))) (q (q (w 0x1c9a116c44b0afe 0x1e121c9c4450896 0x1e4a1cfc7910026 0x190c15a43338666) (w 0x2743e841c5838a 0xe8e3e98ae4856b 0xa2a124c8bf0491 0xee4145c51109fe)) (q (w 0x9dc31943a5888a 0x114412489a684ef 0x11c44fb42498a22 0x24622280908753) (w 0x27433a81310745 0x163c24183b9056a 0x1f1436b889c8263 0x45c09343a38a22)))) (q (q (q (w 0xeae4548758822f 0x1eba1dbc4970e4d 0xf621dfc0010fa2 0xf0e2b683c107ee) (w 0x144422882470699 0xbe4172424789fe 0x152c145434d8a22 0xf1636d86ab09c2)) (q (w 0x144417281350745 0x176410241358dae 0x114404c88ca840b 0xf1e13c898e85cb) (w 0xf1628883c50119 0x197c1ca836d0655 0x1741d8432b8d6a 0x1ff2087c10f0252))) (q (q (w 0x99c4b441298a52 0x1f141a682e9084e 0xf12174c4ff05f2 0x1a621b6c2f909fe) (w 0x10ec53a43958746 0x13fc12443a388f6 0xb3629482cc8493 0xec62ef85410ef5)) (q (w 0x20da1e2c49f0159 0x93c1e4c7590ade 0x7c3bd43cd8822 0x5ec3b5401f8eb2) (w 0x1dec2088360879f 0xa0e2b4828286c3 0x1d140ba8a250fb5 0x46c39787931286)))))) (q (q (q (q (q (w 0x1dec2088759003e 0x10440c082a6803f 0x2419d80c88237 0x15c285890f0c92) (w 0x84c4c140098462 0x62c0ba86fd0e8a 0x1b8432880090286 0x46c39784511156)) (q (w 0x1c5c3c4801f04ea 0x10441b082830f5e 0x1dea004c77b0a16 0xec43d88009079e) (w 0x241e683ce8013 0x3943a2401f8ef6 0x46e06d87928193 0xc2411b41758e2e))) (q (q (w 0x6b60f081ac8317 0x1fea0f0c2910eb1 0x23643ac42138a8e 0x3060608758846f) (w 0x22ba059c0b30eb1 0xa8a141c3990a2e 0x1d62148c3490942 0x178c196422b8456)) (q (w 0x1b8446042a38256 0x186c09042a78cfe 0x1d62090c451054e 0x67c3ac429b8536) (w 0x9061208758833f 0x1d62122c2450eb1 0x90c3ac41a98352 0x2ee05d87588487)))) (q (q (q (w 0x1d6211fc23f0eb1 0x2f43ac432d8f72 0x2ae0558758817b 0x1d62053c0a70eb1) (w 0x2dc3ac40af815e 0x30e0618758816f 0x1d6219dc56f0eb1 0x15ec3ac43498aea)) (q (w 0xec62bc875886c3 0x1d620d1c1a30eb1 0x8a43ac4227844e 0x6960d287588453) (w 0x1d6214ec29d0eb1 0x231c3ac43cd8fbe 0x1ce0398758879f 0x1d621e9c8410eb1))) (q (q (w 0x227c3ac42898512 0xf664b3875887ab 0x1d621eec8db0eb1 0x262c3ac43df9126) (w 0xfae4a2875887c3 0x1d621f6c9710eb1 0x27943ac43f18aa2 0xfee4f3875887eb)) (q (w 0x1d62201c84f0eb1 0x282c3ac4007800e 0x107e4678758880b 0x1d62211ca570eb1) (w 0x29bc3ac442b950e 0x10be55b8758885b 0x1d62218cac30eb1 0x2c4c3ac4433918a))))) (q (q (q (q (w 0xb1616287588877 0x1d6221fca1d0eb1 0xa043ac435786ae 0x24e11880928503) (w 0x1d62226c4a70eb1 0x5ac3ac407580ea 0x7960f2875882d7 0x1d62227c6890eb1)) (q (w 0x6bc3ac44558d52 0x14e0298758835f 0x1d62062c0c50eb1 0x24743ac409b8136) (w 0x8c611883b488af 0x1d621dac9310eb1 0x1c43ac41a18342 0xd601a875880e3))) (q (q (w 0x1d6218fc31f0eb1 0x2543ac4459892e 0xcfe19f8758812b 0x1d621a0c3410eb1) (w 0x1b443ac445b95c2 0x117e34d875888bb 0x1d6205cc0b90eb1 0xba43ac43b7876e)) (q (w 0x11864e0875885d3 0x1e2209fc451027d 0x206c3d740298052 0xc9400f44638822) (w 0x119e1018530803f 0x9da00ec4090039 0x1124141426b84d6 0xa0e00087ae84ef)))) (q (q (q (w 0x4ba18ec31d0e61 0xd740fc4117822e 0x21e2095c49f0256 0xb1443c412f816e) (w 0x4260848a4683f3 0x9121aec48b1369 0x233415e40af815e 0x2cac3e484490a2e)) (q (w 0x120c40e42bd890a 0x8b2224c7d30b86 0x122c1ba422d8906 0x6ae1cd81aa86eb) (w 0x24e30c80930e1d 0xc32234c1a3047d 0x8c43c406580ca 0x26ec2de402388be))) (q (q (w 0x1214058430d8b76 0x932058c3b9088a 0x2202235c22703ca 0x24e2236c9d50faa) (w 0xe1a237c0e714f2 0xde4399438790aa 0x43cc43798726 0xdbc3c544738f1e)) (q (w 0xdbe1ff84090f2a 0x5ca109c213140d 0x44a23ac3e30a1e 0x44e211800b01ba) (w 0x91208ac1150701 0x1bfa1c0c0a70456 0x8a413244338866 0x154c2af82428453))))))))) (q (q (q (q (q (q (q (q (w 0x4de09b878684cb 0x11de37e81530e89 0x1bea234c46910f1 0x2c6c3a0872b028e) (w 0x11a45698218828f 0x105418f4469844e 0x4be0978468863f 0x163423c82c70e89)) (q (w 0xe6c2d681ab0162 0x203434c845104fa 0xee4492885b0dbe 0x1e92058c12f0142) (w 0x1e744a581ab848e 0x2c61dc812f0162 0x178405880030e5d 0xe2f080eb0636))) (q (q (w 0x2c62f081ef14cd 0x1cba0f7c3150e5d 0x105c1c1431582fe 0xe841cd86fd0ef6) (w 0xc6c51988e48637 0xee4241803b011e 0xc5416a828f088a 0x17ac3ce431583de)) (q (w 0x24fa0f7c1ef062a 0x28413e83158772 0xc3d8812f03de 0xa0c08d40038236) (w 0x179c55840038006 0x7be00187890f5e 0x7ba001c0030f11 0x1e743bd839b122a)))) (q (q (q (w 0x1cba18dc0031252 0x2cc4288831b0062 0xc43f840f03de 0x7be241811a8063) (w 0x1e740f7850b0061 0xc6001887f1252 0x16c200ec0b50039 0x1ec20f7c27d0896)) (q (w 0x15b42078a2f0062 0xffc15140038006 0x112c0ad88968063 0x1ebc0c2844c8547) (w 0x6cc1444185811e 0x1d218dc227049a 0x37400581a90366 0xb4c113824d01c2))) (q (q (w 0x214444825700eb 0xe74571438382aa 0x6c438c839d8676 0x11a421d870e88d3) (w 0x38406e87110016 0x11a61c1871301ca 0xa6c02f8261022d 0x22c114405f8392)) (q (w 0xcb413281cb0016 0x11ac18d81b300be 0x17e382844d03ca 0xb2c10e819f0421) (w 0x17c0da8041049a 0x1c1c0a481510dd6 0x1060a1822708d2 0x2a02fc149041d))))) (q (q (q (q (w 0xc72045c71f00a6 0x14c0d1872b07aa 0x2c05b80538876 0xe0c06d80cd00be) (w 0x51a02fc04101ae 0x36c125831b063a 0x13422d83d50b42 0x89c05b81a30876)) (q (w 0x45e06b885701a6 0x45c0ae81490ddd 0x10602080d300be 0x1cfc39e81b10e8d) (w 0x45e219800a80bf 0x51e39580750e81 0x1040a680750e89 0x1c9c1ce831c80eb))) (q (q (w 0x374005843b0e52 0x1d438f80e501c2 0x59c0a68159028e 0x52438340418082) (w 0xc1c382407582b2 0x534389407580ea 0x1c4a0a3c8890e82 0x2a0e4c257050e)) (q (w 0x1cfa053c0b7014e 0x17a0e5c73d0362 0x10541ff831d0292 0x11c377405f8812) (w 0x57638f800b02ba 0x54400580470dd9 0x3fc066815d0292 0x29a0aec1431492)))) (q (q (q (w 0x17c0ae80bb00b6 0x1bfc0d886f680b7 0xee40ec405f8df2 0x16e069805a814f) (w 0x50c3a38151022d 0xcec1f5800a8177 0x5440e54117844e 0x21e402380b900be)) (q (w 0x33407d81170176 0x34c0a180db01ae 0x1cf42808376808f 0x10409c87930362) (w 0x36c069843f0f5e 0x3fc209840903f2 0x16c0598143008e 0x1d1c1b787b480bf))) (q (q (w 0x11c07f841500be 0x10fc05987af01a6 0x11e020814300b6 0x14a02dcac5061d) (w 0x2dc06d814902aa 0x35c066800b00b6 0x22a029c04701a6 0x16c029874102c2)) (q (w 0x11c06980d7019a 0xf6403d8126808f 0x11c16f405380ba 0x1bac0b386fa80b7) (w 0x58c0b4871280bf 0x6c52a824c80f7 0x91402e82950512 0xcec045c3dd0486)))))) (q (q (q (q (q (w 0x89c38c844d0016 0x2f404540b38232 0x59c3cf80610676 0x17c07080dd0166) (w 0x50c113814700f6 0x43a02fc05b008e 0xe9c1d683af06b2 0x2c03680bd00fe)) (q (w 0x93406e80e103f6 0x14a036c227059e 0x384144800b017a 0x1d12029c06d01ba) (w 0x50c02f8053029a 0x2a029c0470e2e 0x38406e844d08ba 0x1bac19d81510e0e))) (q (q (w 0x16c08c80470e32 0x58c37e405f80a6 0x1c62029c05300be 0x1d202fc73102b2) (w 0x1b6023805301c2 0xc5203dc19f079d 0x11743d78789011e 0x99c38880650876)) (q (w 0x2c113833b046e 0x1c7438280e501ba 0x1b40e480750082 0x11c029805b00be) (w 0x1040ac872e8083 0x4bc1b3404180a6 0x14e20f83b6808f 0xa0a02dc91b0505)))) (q (q (q (w 0xa34141405f856a 0x1b61b0846080cb 0x4aa03ac5690409 0x263c141408b87fe) (w 0x1e60c180788167 0xa0a05bc1310505 0x9d406240b9878e 0x9e02e80268177)) (q (w 0xd32062c481062d 0x14ac16640e189fe 0x43e0bb812c81f7 0x11fa08bc14f0579) (w 0x152c27141278872 0x4ae40687c507a2 0x4b638b80030ed5 0x4c60d3830b06d5))) (q (q (w 0x16002840d0315 0x15dc00d80190669 0x13602686568037 0x2c2409cc6490d7d) (w 0x136066804d028f 0xaea0a4c25b14fd 0x1443c414d817e 0x5460d1845e800b)) (q (w 0x2a09cc6850271 0x5661d4800f017e 0x108a0aec1a508bd 0x68c0cf800b0596) (w 0x9340fe81bc82c7 0x60e00b876282d3 0xc407c808b0695 0x10240c6804c8063))))) (q (q (q (q (w 0x17542af8466809b 0x22e24f82c11276 0x28a021c04303b9 0x17c41bd80db04a2) (w 0xfac0a340a38afa 0x68c1224147844e 0x51c06b80f50016 0x89c06d8419019a)) (q (w 0x15f42f880a30692 0x3d60a78a468147 0x1ea051c0a30661 0x90a03dc349053a) (w 0xf7c0da8237021a 0x1ec165824d0366 0x17c405182270692 0x2243b140a38afa))) (q (q (w 0x36c1bd82510113 0x1ec0b5830c828f 0x62e2cc834907c2 0x4220c6c1470146) (w 0x1cf2084c013088a 0x4243b98783162e 0x22406980410f3a 0x51c0c687af01b6)) (q (w 0x636198814786f6 0x3d2033c0670685 0x1c2c39c84450736 0xb7c3b787630ec2) (w 0x1e74072818b06f6 0x3d60518147031a 0xe7c1bd81090f11 0x3d43d780890082)))) (q (q (q (w 0xdec051818d0316 0x28e0e88a608113 0x1e4c07ac0db05bd 0x1d0a044c0890362) (w 0x2243b5410982d6 0x14c11f40898f12 0x4fe050813e80a7 0x70c22c821b0229)) (q (w 0xf640d9850d047e 0x258c0b580df0346 0x15f4113828113b2 0x394198811581ce) (w 0x36c21082910112 0x5c38d41478afa 0x62e2f1803104a6 0x4fc1298b470e09))) (q (q (w 0x178c018837b0316 0x61c0f085ae8063 0x39408a413f8bc6 0x178c01880f9022b) (w 0x76a018c089028e 0x452018c03101b6 0x2240a38031008a 0x11600987928063)) (q (w 0xc63c4803106f6 0xcc2040c3970101 0x1a0c1f4408981b6 0x8d41df40f98772) (w 0x51e128876a822b 0x93411b81b307bd 0x89c03d82cb13b2 0x28540ce41878692))))))) (q (q (q (q (q (q (w 0x8740e1881113ae 0x18a453281cd033e 0x1544fd818f08f2 0x17c422281530de6) (w 0xc942be81870ede 0x1ce40a7880d044e 0x36c385876701ca 0x15fc36286cd0d3e)) (q (w 0x1e4c0a3803101ea 0x14c42ad40558026 0x127c28481af0072 0xe6113824d0366) (w 0x5ac01c81fd0385 0x2c0d180510a12 0xa2201cc0e701be 0xcfc11f86350406))) (q (q (w 0x54e11384590352 0x1b5c50784510381 0x54c3628723101a 0x2c3b481a30afe) (w 0x39c06f80390e16 0x3d43b7849f01b6 0xc402a8147030e 0x7b201cc0130f26)) (q (w 0x111440686d711aa 0x3b40fc82de80ab 0x1e243b58039028e 0x37e125825e8073) (w 0x51e0b2814f0ddd 0x4c20a9c0890089 0x35c005830b01ee 0xccc1988057019a)))) (q (q (q (w 0xc40a984fb01da 0x283409540898112 0x52c0c7827f0d8a 0x614435832f0a22) (w 0x11c38a87050e0e 0x11e1bc808f025e 0x272c44d83d70d89 0x51404089b90afe)) (q (w 0x7b2040c1090e5a 0x1b1440686d70382 0x1ebc43580810afe 0xc942e28379008e) (w 0x1e7404780390062 0x68c076823f017a 0x61c4ec816b001a 0x22401a828101ca))) (q (q (w 0x27c04540478072 0x11c2f1813f030e 0xc601c80890062 0xe4044828102d5) (w 0xe407680448073 0x29f2018c7890062 0x4bc38a4039890a 0x11e1368364808b)) (q (w 0x9ba022c0450ed1 0x69c0e14081834e 0x1c52044c0510a12 0x1c4c386871b160e) (w 0x27e06d871c8117 0x1cf205ec0db0715 0x36c38640f781ca 0xdd4112883e8213))))) (q (q (q (q (w 0x1ac03a412b8916 0x27c06d87190263 0x93c19c824f086a 0x121c094409f888a) (w 0x4fe12780bc8253 0x9c4134812903e1 0x122c00a81550ffa 0xe6c2218437027e)) (q (w 0x5415780bc802b 0xdf200ac09f049e 0x2cb404fc50b0ad2 0x5600a824f0212) (w 0x109205ec24f1659 0x42600a878b152a 0xada00ac0150f11 0xd8c1f180e381c6))) (q (q (w 0x48c1554129895a 0x48e17083c30252 0xc4a071c5c501c5 0x27c25680e304b2) (w 0xfdc53d81590246 0xf0454a82e10786 0x38e21a8109002a 0x11bc1f2824f07f1)) (q (w 0x111c3c5883b0782 0x42607184350e62 0x29ec11880a906fd 0x541e083f713ee) (w 0x5621a80e30212 0x1e22054c24f0671 0x2f410f80e3888a 0x4262838584817b)))) (q (q (q (w 0x5600a80bd0151 0x2a639780b50e2d 0xfdc4fb8a7b0461 0x36c1b940b58782) (w 0x36455c40bd802a 0x604067804301fe 0x2f605e83fd039e 0x1eba067c0b50215)) (q (w 0x1cba06cc37305ee 0x33c06c810b88a2 0x36c05e8015086a 0x56200ac0db084a) (w 0x10d41fb80b501ce 0x179c2b48108817b 0x1982067c0150ed6 0x122c3bd82f9007e))) (q (q (w 0x50c3d287450dfa 0xa6403c802d11be 0x15a42f3858509f6 0x2a8c21a80e50e5e) (w 0x1e2422385690bce 0x5405e876b019e 0x2d205ec79d0e2e 0x10d405ac9f704c6)) (q (w 0x36607187ae819f 0x1e72071c85f0e1d 0x2f605e80cf01b2 0x1d2067c1310ee1) (w 0x10d43d88a4307de 0x1d600a8435019e 0x1d421a80b501b1 0x1d63d6879d017a)))))) (q (q (q (q (q (w 0x6dc02e8049021d 0x42c3c4404982de 0x290c49387af071a 0x1d43d683fd0bd6) (w 0x1d61fe837080bb 0x5600a805d0ed5 0x5202ec2f50e1d 0x8cc18c401581b6)) (q (w 0x6b429240b5960e 0x226284808909e6 0x216205ec2b905d9 0x1dec1cd82f9064e) (w 0x1e7404987890f4a 0x179c06383fd07ee 0x86c05e40938ed6 0x51a05ec8b702de))) (q (q (w 0xbe404e885900f2 0x33e05e87170736 0x426245814f0425 0x1e243d280cf0ef5) (w 0xfdc14c85e7018e 0xff43ce80930ed6 0x24e3d68015039e 0x422067c27d0545)) (q (w 0x16a43a283bb01f6 0x203436b80e507a2 0x22cc44b869904da 0x3ee2c7809d0736) (w 0x1ebc07d814f0191 0xfdc3c487170193 0x24c3d680150ef6 0x1ec43d683fd0f3a)))) (q (q (q (w 0x1cf440387628127 0x2d0a07dc14f02ce 0x1664127876300d6 0x53c05a41098bb2) (w 0x394063873d0f0e 0x4243c6824f1106 0x1ac4e340b58b8a 0x3c2035c5d9018e)) (q (w 0xbe4539880d007a 0x1dac42e84fb00d6 0x5405a839b049e 0x24c3d683f70f5a) (w 0x17844918744807b 0x2443d7406b8286 0x1dac2f080c70f4a 0x2742048c24f0f5a))) (q (q (w 0x93c048814f00d6 0x1eb41fb8093016a 0x2c1a01ec03d002a 0x31a035c3190472) (w 0x1e1c08e80918bc2 0x298a035c09d00d6 0x1cf425287631106 0x1e34035814f02ce)) (q (w 0xf430c809d0212 0x17143d683f7002a 0x1e743bd87170126 0x27d201ec7ad07fa) (w 0x1bf4152803300fe 0xfcc0a682ff0286 0x11e4459804b05c2 0x1f2c397869f0416))))) (q (q (q (q (w 0x144406786df0bee 0x15b42c784ff011a 0x1ebc3d2839b0782 0xdc425687890f62) (w 0x3243d840339486 0x1eb401e80331486 0x1daa019c717002a 0xce019804b849e)) (q (w 0x1fe3d6803d06e1 0x1eb2019c0330e2d 0x24e019803d155e 0x203405a8a730f49) (w 0x2d61cd84b30d32 0x2743c680fb00d5 0x154c0568479016a 0x542f081b9145e))) (q (q (w 0x24c019803d0f5a 0x13fc3d2403380fe 0x1c5c019804a80d7 0xbdc12e40338ef6) (w 0xcc17b87131486 0x1e7203fc7ad007a 0x1c5c025856d125e 0x1e22025c7ad0066)) (q (w 0x24e3d887a506da 0xf400a87af06e2 0x12e02587ad00fe 0x1e742ef83c51241) (w 0xcc01e87ad0096 0xb22019c0db0ef6 0x2343a286df0d3e 0x1ec43d787a501ca)))) (q (q (q (w 0xf604f864d025a 0x1e72025c5ef03a5 0x17ac0e9403d807a 0x1eb201ec03d0ed6) (w 0xb540258033013e 0x543d68033007a 0x93c19280088097 0x5401e804b00ff)) (q (w 0x1daa00ac0330f5a 0xcc00a81cf03ce 0x1cba00ac0db0f5a 0xc12019c74501fa) (w 0x212a01ec1990336 0x12e173821505c6 0x112c43e87c91435 0x22dc4e180bc813b))) (q (q (w 0x170c51a85ac813f 0x286c34c86970dae 0x2d62068346815b 0x2f6176814105dd) (w 0x32624781050851 0x33e09c80cd0085 0x1334269849b164d 0x9f4225889681e3)) (q (w 0x1ebc2c7872f01f7 0xd1433940fd91be 0x824126852f0abe 0xbac4cb813b0366) (w 0x297a082c2bf0096 0x112438e8781007e 0xdc09d838f0a4e 0x12f435186970c26)))))))) (q (q (q (q (q (q (q (w 0x31c0828435041a 0x1cbc2b685e70286 0x237c3d680150f26 0xdc07e87b0806f) (w 0x64c20d879d0286 0x5437e83b3032a 0x1dd201bc193027a 0x2763cc8729013a)) (q (w 0xca401e851509cd 0x3cc1ba82b30f4a 0x170c3e98603018e 0x1a6434b86130f8a) (w 0xe8c47c80830d46 0x25c3a2839b055a 0x1ec438b877b007b 0x179c58a858509f6))) (q (q (w 0x543c9814302ee 0x73c3b540978f5a 0x15b4397809701e7 0x1eb400a80370836) (w 0x3443d840978f3a 0xe6c07d40d18e5e 0x120c2c787290eea 0x3bc06387aa81fb)) (q (w 0x3f43c087710e6a 0x34458a81770bde 0xdc0a180150f5e 0x290c3ce80970f5a) (w 0x27201bc0f30f5a 0x25e3cc879701fa 0x25c24180d10f5d 0x1e7404bc7b1002a)))) (q (q (q (w 0xca01bc143006e 0xce001876b01a6 0x1ec43d680370f3a 0x13ec0ab803c806f) (w 0x73c3b585e70b0a 0x1e4c24185690e2e 0xdc19387ad002a 0xde3d8877b0e5e)) (q (w 0x2f44a982970571 0x25c01b879c807b 0x1eb201bc79d064e 0xdc3ce87b10066) (w 0x149c27d84748067 0x106c23c8585041a 0x28bc5a180a513d6 0xde2cc85d90ad2))) (q (q (w 0x543d6839b01e6 0xf438340978066 0x5840a5815f0e16 0x176404b814302b6) (w 0xf639780330f5a 0x24ac074806900f9 0x7fc080822f07c6 0x4944be820d040e)) (q (w 0x2944f5839111be 0x18ec2ec80370582 0x1c34392877302b6 0x1e4c0008033007a) (w 0x1e2201bc7ad002a 0x176400080371562 0x1eb400a87930066 0x543c940018f3a))))) (q (q (q (q (w 0x93c14780c6806f 0x9f42258b070f4a 0xc9c2e287170f5e 0xf600087ad0066) (w 0x1e243d2850710fd 0x1ebc0968a5101de 0xdc01e839b01d6 0xf639787ad0002)) (q (w 0x16340bb88df01f5 0x18ec16982c70162 0x56c23c84850e76 0x1eb4386815b1496) (w 0x112c13e80150eea 0x1f62428b3280d3 0x1b5c0f783710c6d 0x28ec25b87e30d32))) (q (q (w 0xc3b081610896 0x1c94034807d0f5a 0x5401e87750efe 0x63ce80010066) (w 0x221c3b188dd0f19 0x221c3c440038a16 0x43d682830067 0x75c303403d806e)) (q (w 0xe841cc886f0022 0x24140e381210476 0xcc225827d0142 0xf401b80010f5a) (w 0x56c0b0812c8003 0x1e7439787ad0002 0x1ebc1aa81828003 0xee40d540118506)))) (q (q (q (w 0x24a406387890ef6 0x443b587ad0bd6 0x4600087ad006e 0xd543c44033849e) (w 0x1a63d78283007b 0x1f63d680150f26 0x28843a2846d0f61 0xdc43d2856d01a6)) (q (w 0x25b41234097882a 0xdc43d280970f12 0x9cc3d68717082a 0x1eb400480150f26) (w 0xcc008800100fa 0x423187ac8023 0x2cc3b840338022 0x1d943b185df0012))) (q (q (w 0x142c443817b0b16 0x1eb42088325002a 0xcc000801104fa 0x1eb403f80008013) (w 0x1ec2000c0090022 0x1cba004c7890172 0xac17540018002 0x120c3a2804b055a)) (q (w 0x179c3d8809f005a 0xe6c14c84710fda 0x1dec3d7812d0ed6 0x42b687930f3a) (w 0xa0c00180150f5a 0xe00a87ad0f26 0xa0c00180290f19 0x1d12001c0150f26)))))) (q (q (q (q (q (w 0x5b41cd80118602 0x1ec444380ff0ef6 0x103c0078aaf0086 0x1ebc12787170152) (w 0x3fa007c1190f3a 0xa6065816d0086 0x3c000402b881e 0xc00a87ad0f26)) (q (w 0x3e14187888007 0xe00180150f26 0xa0c001803d0f5d 0xe00a87ad0f26) (w 0x69c188801b06d5 0xc84095401b817e 0x1a5c36b87d304f6 0x45c1568a770d32))) (q (q (w 0xb6241858f029e 0x7145278439008d 0x9ec0c883210f76 0x1a5c36b85c30fa6) (w 0x22e406286610d32 0x120c2c78165007e 0x9a019c39b005a 0x9e11080491422)) (q (w 0x206421a85330f99 0x13ec03587d30036 0x59445c80330d2e 0x18400680270dfa) (w 0xe6c016874501ba 0x1e743b5877b0906 0x163c01b85a30002 0x6e3d688870006)))) (q (q (q (w 0x150c0fa86bd0479 0x1f1436b86b91482 0x5cc04186990d3a 0x12140a7839b0976) (w 0x1d1427d877b0a22 0x27c2c288870f4a 0x1dac3d8828f0122 0x27e2013c56d0f3a)) (q (w 0x6c013402d80a2 0x1eb40018001006e 0xac3a2401b849e 0x9e08c87170152) (w 0x6c3d6840f0e2d 0x13ec09a87a48057 0x294c34c858906e2 0x15b408c80a9004e))) (q (q (w 0x4b43bd839b04ea 0xc3c980010f5a 0xac00a801b0f3a 0x1daa00dc7ad110e) (w 0x1eb400d80279252 0x15b400e402b849e 0x43d6802b0e2e 0xdc43d2401b8036)) (q (w 0x54075841b0f5a 0xe943bd401d8036 0xdc00e879d0f12 0x4b400ec0030036) (w 0x1214042402b8f5a 0x36438b877b015a 0xac13a801b0b46 0x743c9879d0006))))) (q (q (q (q (w 0x1a6423b401d802a 0xa3c406809f00f2 0x1e243b580b700be 0x168c00087ad01b2) (w 0x1e7401b80030036 0xce09687ac8057 0xf6127802b8056 0x1d1200dc01b0f11)) (q (w 0xefc16b808f0052 0x1b6c36f86790d3e 0xdc43d2851105f6 0xc38b8417088a) (w 0x1e4c00d87ad0002 0xac01e80150f3a 0xb0c3b54015803a 0x763d68001002a))) (q (q (w 0x26240424029849e 0x1bf2015c7170772 0x1ad421a86a101e2 0xdc43d280e10516) (w 0x60401587b10bbe 0x9d438b877b082a 0xdc014801b0772 0x40018015003a)) (q (w 0x543d6807f0f5a 0x1c5c1298001803a 0x5619987ae8007 0x1e3a00dc2510001) (w 0x29741f3401d8062 0x46c00140298922 0xde06d80028057 0xe1400d804d0ed5)))) (q (q (q (w 0x401583e50f3a 0x5fc05a402b8006 0x1b5c08a85ac807b 0xa01fc445101a) (w 0x6c3b54047819e 0x1602b80048037 0x52c3d280810e5d 0xe451f80630dfa)) (q (w 0xc0698745090a 0x1f143bd800d0002 0x1a7c36185c30d8a 0x10c000857f0d9a) (w 0xc06b80cd0016 0xc00d804d0f3a 0x1a4a006c00106f6 0x10d40be84bd0646))) (q (q (w 0x33400583090402 0x1e7402b803d01ae 0x10340238143009a 0x15fc366869f0006) (w 0x400d800d0042 0x6c27d80048037 0xe3c98003001a 0xc002c0310f61)) (q (w 0xfc07c400d8002 0xc01587890906 0x400a800d0b1e 0x522000c0370f26) (w 0x204c43c8309009e 0x40ae40038ec2 0x5a40da841e801b 0x694113816b085e))))))) (q (q (q (q (q (w 0x1c4200dc0010a0e 0x13c2010c00103f2 0x1104064402b87da 0x8ac0574037877a) (w 0x114c45240398002 0x3438b403d8a2e 0x6d401781be801b 0x1bc15881d4807f)) (q (w 0xf42c789a5006e 0x8540dd40378dae 0x5ac0d28219005e 0x2c3b58001036a) (w 0xe412a8227012a 0x41d8800d034a 0xd7c3a2400d8f5a 0x4232806c8073))) (q (q (w 0x3600d800c807b 0xec40ef888f0055 0x6e00081a50386 0xe4c22581e100a5) (w 0xa0c3c9402b8002 0x11e00082408087 0x90a024c0010489 0x411f404b8002)) (q (w 0x13e00080c0809b 0xcea028c0010185 0x41a440538002 0x17e000836080af) (w 0x89a031c0010761 0x4149406d8002 0x1f600083cc80df 0x1ca03fc001079d)))) (q (q (q (w 0x41e940738002 0x20e00082888103 0xeaa042c00107a9 0x41ef40918002) (w 0x25e0008188812b 0xfd204ec00107e1 0x41fd409f8002 0x29600084028143)) (q (w 0x1012003c001000d 0x421140a98002 0x2be0008236815b 0x10b2058c0010855) (w 0x421840b38002 0x2de00082c4816b 0x113205cc00106ad 0x422740bd8002))) (q (q (w 0x3060008454817f 0x115a04dc0010135 0x41da40c38002 0x31e00081a0818b) (w 0xd2038c00100e1 0x420f40358002 0x32e00083408193 0x2aa066c0010711)) (q (w 0x418f40ab8002 0x34600081e0819f 0xba206bc00108b1 0x40d240d98002) (w 0x376000812e81b7 0x68a070c0010225 0x402040e98002 0x8e00080228083))))) (q (q (q (w 0xe02077c001033d 0x40b540f18002 0x3e6000842e81e7 0x58a03dc00100f5) (w 0x41e440fb8002 0x3fe000828081fb 0x112080c00102a1 0x106c1b840018002)) (q (w 0x743c54045801a 0x1c64018871c803b 0x2dc078800a820b 0x1c5c05bc0db00c6) (w 0x2dc08240f181ce 0x1e7427d8065007e 0x342be81b10026 0x8407c808f01b6))) (q (q (w 0x2cc055800a80cb 0x1e22055c0f900da 0x6406f40b3801a 0x660d9824d13b2) (w 0x1eb2082c2af1369 0x3c6078810984aa 0x5a40d980950f5d 0x141c079806d01b6)) (q (w 0x154150410b81e2 0x176389805d0e1a 0x40c099806705b1 0x1c9439d811f024e) (w 0xd4c4fd88b3072e 0xa9c32586990c36 0x156222805504ee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125351036977176),(1,527420490967880268915430457408),(2,14228111481),(3,1026939476592099475),(4,9371900800398572888089),(6,1876181),(7,14228095063),(8,5829743137777047437377),(9,66527433515093),(10,14362312825),(11,16980385985),(12,7932951229892960485525),(13,127558718169224),(14,136353669955668),(15,16711950537),(16,125908443381784),(17,120960776315033),(19,136904298897472),(20,14094852773214035828815),(21,524944913378933249667695878228),(22,13490077833),(24,17114497145),(25,8053587992),(26,17114341511),(27,69293757475231887265729159357729595421),(28,5829743151521613971521),(29,4686035998007800537108),(30,1013428677710069917),(31,15570600071),(32,532513),(33,14362312789),(34,9187509996181689794712),(35,134153036513444),(36,134152365310100),(37,134153036513428),(38,12617810068),(39,14295474325),(40,14295408773),(41,2040053),(42,272252148954032935358258832253602473648148),(43,2072821),(44,139104865656919),(45,1531271707766267929),(46,304928229359917367500199936794472380301332),(47,2007253),(48,1302660),(49,2007269),(50,8449572622605389922328),(52,136904298168407),(53,15301681225),(54,179),(55,16980123837),(56,14295728275),(57,16711647396),(58,136904567431383),(59,106114818867366),(60,140750441652369),(61,2072749),(62,16442687608),(63,16376103076),(64,16979828869),(65,12685000861),(66,16711450772),(68,76170776163352235037982853),(69,5111731788485360360886503850901528),(70,1711437685778587740),(72,17181909224),(73,9371972926716114600009),(74,16980091054),(75,1148555906574942356),(77,17114833145),(78,16442687572),(79,16980123796),(80,16980123812),(81,1657381842846195757),(82,16376103060),(83,38388006850642804872552468),(84,117109935161501),(85,15369216134),(86,1556615),(87,134153036513413),(88,136901815582853),(89,1876052),(90,136903493189789),(91,15369183366),(92,666601472448569436),(93,73751042726502088359551037),(94,684629065969401880),(95,134153036341395),(96,16979828883),(97,17181909208),(98,136904298913985),(99,136902151094420),(100,14295408774),(101,14161313940),(102,14295769245),(103,140204444491929),(104,12953559197),(107,10537312390),(108,1878069770868924489),(109,1876133),(110,1581209),(111,105016045371528),(112,963874784063692932),(113,9298113859840010592280),(116,1351813),(118,15301812329),(119,1417381),(120,136354811535425),(121,1876156),(122,14429397057),(123,118211727753246),(124,1876116),(125,17114112146),(126,16711876809),(127,1581245),(128,14295441541),(130,9150553404306864218175),(131,13577375654783513796655),(132,16643530777),(133,125908510801985),(134,10000318596),(136,9150233644883486449689),(150,16710631448),(155,1026937271394009175),(180,1044939029345517732),(184,4686036011203483730014),(186,704536),(188,1711436585126076507),(216,123703179010133),(241,30528955996470739517055005),(244,140754200461513),(249,13909417057457275707421),(267,70126147069782688925884552),(278,38388007003775639711571997),(292,4612140928723895689241),(309,1842040971433844782),(321,8322211925),(322,4686036004055584063548),(330,12819202207),(335,71335183677956947709296777),(353,136904298733725),(356,12987079838376688607257),(357,17114325164),(365,7748194943147316844747545991684126),(366,4686036011203081052189),(367,10201538625),(370,37783433354946641343520793),(376,4612235510914549817373),(382,5829743153170210242625),(385,7822284264151601283133),(405,15348177515266009800772),(407,25233924197),(411,4464580493531110694929),(414,12544240881519320178708),(417,224306412503116),(423,126035202730826948493983789),(424,114860939934234693262360653),(429,37783433323421443952320585),(430,9150553404306864480351),(436,1540300898193563679),(440,16711983320),(444,1135023664799686749),(450,123709421158521),(451,4624765761792530616035333242085400),(458,13023964323173747884068),(493,990910679573102740),(526,10671505540),(531,13134644787616005259300),(566,38388006913694299167621151),(569,1144053407936053374),(580,12752142511),(715,1720444882952626235),(737,3383639),(767,1535796199658586172),(782,13909417055807135875151),(806,136904567349449),(813,14020088513049668362285),(828,3449173),(847,3514721),(860,3481969),(875,3416445),(1001,3383679),(1003,38388006873161902521286687),(1030,3416405),(1034,1873550777474744352),(1055,3320765255823988736044),(1084,1253508),(1091,16711852233),(1098,37783433305411993916112928),(1105,38387896215219308503482400),(1149,1126034062429560979),(1167,954848893111279748),(1170,12544348966810663755796),(1177,3121509),(1178,37783433323421443348201508),(1180,14429503620),(1202,4686036011203080994878),(1206,14363033683),(1211,250093207781356229803358027796),(1212,14020088513048594620445),(1218,11946737727),(1231,138548934615101),(1233,9298185943824139460677),(1236,3579051200253008257049),(1241,38388006895683750760792096),(1246,38386973864499874327928857),(1258,1711437685778587708),(1260,1761412),(1295,37783433354953239218593817),(1324,23690420325),(1325,1139547609352544449),(1346,9445746381771073093791),(1368,140754200207513),(1375,38388006945224996063715360),(1383,1148554810553540809),(1393,1148554810553598177),(1411,37782658542159797328248864),(1430,136353871233048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722615 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b5c492854712f1 0x1543ce4067901a 0x1934072810b00ba 0x99c00680b301e2) (w 0x10407c808f01e6 0x15607380ab016e 0x15602a807501e1 0x36c00d81eb053d)) (q (w 0xc8c10b401b81e6 0x941118089068a 0x15402140258386 0x954032405d8166) (w 0x1eb405980550082 0x384016802480cb 0x11400d82cb010e 0x15416a80f90bde))) (q (q (w 0x2441b8805d0b46 0x5a40d9803f016e 0x1b407980db0a0e 0x29c38e401b80ca) (w 0x3e40478021017a 0x2dc02e80b300aa 0x6c57180db007e 0x86032850700c6)) (q (w 0x843c980090e5d 0xfc055801b15c6 0x18c02a80650a0e 0x62004c0db001a) (w 0x3fc3b5400d80da 0x2a004c00901e6 0x6602f8071015e 0x17c02880e90091)))) (q (q (q (w 0x1e2c010c9d90037 0x963c9806d01ea 0x1d94010c06d0041 0x2a012c0250ec6) (w 0x1daa016c0c10102 0x11144d9403f81ea 0x1d1c3d982af0916 0x39c02080e5005a)) (q (w 0x4141ae89bc808b 0x1e7c59680450e62 0x1e4c012803f0eda 0xfe074804c804b) (w 0x1b407380ff0031 0x15606e870f008b 0xfe0058051007d 0x247a028c0450049))) (q (q (w 0x39c04f80af005a 0xb603780dd00da 0x9404e80510f1a 0x176074893880a3) (w 0x2964164406381ce 0x1e1c07380630056 0x14402280f70012 0xfa015c02500aa)) (q (w 0x1143c2403f80e2 0x1eba015c0250056 0x18c38380a1070e 0x14600480dd01ca) (w 0x39c03180d70099 0x2343a4405581a2 0x1b5c34f82c90e86 0x19600486c50d9a))))) (q (q (q (q (w 0xde403280ed0afd 0x2402883cb00aa 0x14402b802c80a3 0x7cc19740518796) (w 0xac072805080ab 0x154395402b804a 0x28402687a101ae 0x1e6c07380ff00c6)) (q (w 0x1e4c00480250056 0x17404240258f5a 0x94015c0e701ae 0x2b406b804a80a3) (w 0x228c44a82a904ce 0x156036858f00a6 0x1e4a02ec2f10e5d 0x843c940658056))) (q (q (w 0x1c620080fc80df 0x9203ac0090f49 0x35401c406580ca 0x1e240f184470a8e) (w 0x1c438b877b0e5e 0x943c9806f00ea 0x1c43bd403980ca 0x111c04c89768103)) (q (w 0x2041cd872f0f12 0x1bc03a803902ce 0x1dac03280250f26 0x11602280398f3a) (w 0x1cca032c0dd0e2d 0x243c689a31352 0x1dec1cd80650126 0x1714028804506f2)))) (q (q (q (w 0x24012803900e2 0x296c01640458f3a 0xe40128053008a 0x40443c40258f26) (w 0x6d404a803e805b 0x15402e40398366 0x11142c784830082 0x1eba022c12d0f12)) (q (w 0x52028c02500b2 0x1443c5801587ca 0x1bca028c0250506 0xcdc385839b0006) (w 0xb6c32d80a30e46 0x165c1a8883f03e6 0x1ae40fb89d502f2 0x5c436b87d30d3e))) (q (q (w 0x1b34365861d12ca 0xcbc27e86c50d86 0x14441e5858f0906 0xc01687188007) (w 0xe028802500ea 0x243d382550ed1 0xb6c1b4834e805b 0x5e42cb8351107e)) (q (w 0x1f4c34f81f713aa 0x25940b886d70b86 0x1b1436186cd0c3a 0x163c241832f09fa) (w 0x261414240558a22 0x13c0d9804b04ce 0xbc403687310152 0xb428880550eda)))))) (q (q (q (q (q (w 0x163c01284830006 0x1e9a001c05f00a2 0x1e22016c009026e 0x2afa009c4fd0026) (w 0x4c3b6878b0082 0xc241802d0a22 0x42001c02500a2 0x1dec126839b052a)) (q (w 0x221c036803900f6 0x9400187af0ed6 0x4e55887168023 0x65c25d82670729) (w 0x2d41cd806b0096 0x1cbc027877b00da 0x102c3b5816705e2 0x14c24180750186))) (q (q (w 0x17bc00480130b1e 0x942e280110b46 0x3c01240118006 0x106a009c011001f) (w 0x30c02280eb03d2 0xc029802507ca 0x4c2d185ef0022 0x1ec03b40038b8a)) (q (w 0xc3d7806d0072 0x8b406687048023 0xb5438c800109fa 0x1cb2009c00901ba) (w 0x1e9c07680cd045a 0x287c39840398012 0xe42888055019a 0xc01284830026)))) (q (q (q (w 0x1cba009c0110b1e 0x1d42888a1f019a 0xb54096858f0906 0xc01280110026) (w 0x1c62007c00f0023 0xec04780b9025a 0xb54000870f01c6 0x600485a301ba)) (q (w 0x1cc455f80790221 0x144402a8a1f0f16 0x120c2e285ed005a 0x3c000858f0b46) (w 0x601280030022 0xec07f808f0149 0x3c00080530f12 0x1e7401280030022))) (q (q (w 0x10d43eb87428003 0x39c05789388007 0x1d8a007c05700da 0x23c19e40118042) (w 0x3a400680488027 0x1b4007809513b2 0x1e4c12a807d0f5e 0x924397400d82ea)) (q (w 0x1d43bd8789001f 0x42403880210056 0x360ba800d0f26 0x3143b440218066) (w 0x1c8a012c0090f4e 0x1c401587610492 0x4012876d0022 0x4406287ac8023))))) (q (q (q (q (w 0x46000800d0042 0x1eba006c00d0ed5 0x5e000800d002e 0x35c03a82dd0e5d) (w 0x18c07f80ed009a 0x2400b800d01ce 0x363c980170022 0x1843a14011802a)) (q (w 0x170c3e98029006e 0x1c8a00ac6c50d86 0x6d4077804f00ee 0x17c00c80470096) (w 0xc011401780da 0x17c20480d30176 0x4400681b10f0e 0x2403682df0002))) (q (q (w 0x6623687448007 0x6c402f80d30176 0x1b416f8001001a 0xf941c280110006) (w 0x15fa001c001001a 0x3b4066872d002a 0x340d884ad0ed2 0x1b400d80030022)) (q (w 0x5a00ac0090002 0x1b5c4ea826703e6 0x5427e857f0d8a 0x41c280030022) (w 0x62001c00d07ca 0x24cc4ea4011933e 0x65c27d8267084e 0x32c17985890096)))) (q (q (q (w 0x13c01e83db0aca 0x4203805f08ca 0xe00187ac802b 0x200bc0ff007d) (w 0x66001800d00d2 0x3403a80150021 0x4600c85a30006 0xf94008896d05f9)) (q (w 0x2008c019001a 0x560088003004e 0x86008812d0005 0x1dac16182e50e5d) (w 0x1d4288878912da 0x400880150042 0x163c001800d07ca 0x1c20e40118032))) (q (q (w 0x4203801b110e 0x24008800300da 0xc00f8000800f 0x19e40098084802b) (w 0x275449a86db032e 0x1ad41a1810704d6 0xd6c035843d0656 0x24c28882f901b2)) (q (w 0x163c2e287a50ef6 0x543c483b90032 0x240068003000e 0x3fc15f8a84800f) (w 0x4400180010bd6 0x23ea000c0070ed6 0xe064800b012e 0x1b400d88790e2d))))))) (q (q (q (q (w 0x1222002c001000a 0xa003c06d05a2 0x954002400380be 0x3bc06f807e800b) (w 0x6d4126802f0596 0x17c00d80a90006 0x1eb2001c00700da 0x105c07e4005800a)) (q (w 0x111403388148017 0x1de43cd872d0736 0x221c3c0400d8012 0x4600080050f1e) (w 0x20c03980bf01f5 0x4e003800500a6 0x4400ac0030f11 0x4600484d705aa))) (q (q (w 0x142c23985ef0121 0x1416a878100e2 0x1c43c940198002 0x17fc02d401b800a) (w 0x1d4288872f133e 0x2c02187170036 0x26c009837900e2 0xf2c00284ad0032)) (q (w 0x1ec2005c77b0022 0xde458340118002 0x4c3c687870606 0xb54008809b0006) (w 0x2c020800509ae 0x3a443c40198012 0x26413c80850116 0x364006872d011e)))) (q (q (q (w 0x1ebc1cd84bd0d32 0x4404d801306f2 0x2c19280190796 0x240028041095a) (w 0xb5400a80108017 0x1e72006c00909ae 0x140088053159e 0x1d200ac77b0016)) (q (w 0x1e740678717001e 0x26c00987af002a 0x14005800d0022 0xc01a8016800b) (w 0x24008801d09ae 0xc43d640018002 0x600880010796 0x31a001c0050ed5))) (w 0xd407f80b1021a 0x4001806d000e 0x22 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h51 h56 h58 h59 h64 h75 h81 h91 h115 h120 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u84 := (R (R (R Z4027 u20 20) u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have good : Claims4 f s2722615 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),Z2257,Z3339⟩,⟨Z404,Z1521,Z2387,Z3716⟩,⟨Z619,(R Z1735 u33 33),Z2661,Z3916⟩,⟨Z816,(R u101 Z1986 101),Z3095,Z4113⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1225 84),Z2275,Z3467⟩,⟨Z478,Z1546,Z2420,Z3763⟩,⟨Z697,(R (R Z1815 u97 97) u115 115),Z2797,Z3944⟩,⟨(R u84 Z921 84),(R u56 Z2031 56),(R u121 Z3144 121),Z4139⟩⟩,⟨⟨(R u84 Z173 84),(R Z1336 u92 92),Z2339,Z3603⟩,⟨Z504,(R u91 Z1586 91),Z2468,Z3854⟩,⟨Z774,Z1870,(R (R u56 Z2884 56) u64 64),Z3972⟩,⟨(R (R u84 Z1040 84) u92 92),(R u121 Z2093 121),Z3209,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨Z288,(R u85 Z1481 85),Z2362,Z3654⟩,⟨(R u91 (R u75 Z555 75) 91),Z1640,(R Z2562 u58 58),Z3879⟩,⟨Z793,(R u101 Z1936 101),(R u121 Z2942 121),Z4067⟩,⟨(R u85 Z1106 85),Z2168,Z3297,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,Z2262,Z3390⟩,⟨(R u65 Z437 65),Z1532,Z2391,Z3722⟩,⟨(R Z643 u5 5),Z1753,(R u84 Z2689 84),Z3923⟩,⟨Z820,(R u101 Z1997 101),(R (R Z3102 u92 92) u123 123),(R (R Z4117 u51 51) u115 115)⟩⟩,⟨⟨Z87,(R u121 Z1268 121),Z2299,Z3496⟩,⟨Z489,Z1553,Z2432,Z3776⟩,⟨Z719,Z1822,(R u56 Z2814 56),Z3951⟩,⟨Z926,Z2048,(R (R Z3179 u58 58) u64 64),Z4146⟩⟩,⟨⟨(R u84 Z179 84),(R u91 (R u75 Z1379 75) 91),Z2343,Z3614⟩,⟨Z510,(R u91 Z1591 91),Z2482,Z3861⟩,⟨Z780,(R u101 Z1895 101),(R u57 Z2925 57),Z3979⟩,⟨(R u85 Z1062 85),(R Z2112 u97 97),(R (R Z3233 u59 59) u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1501,Z2370,Z3663⟩,⟨(R u75 Z560 75),(R Z1653 u92 92),Z2574,Z3885⟩,⟨Z797,(R u101 Z1940 101),(R u121 Z2973 121),Z4071⟩,⟨(R u85 Z1110 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3306,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z1197 56),Z2266,Z3437⟩,⟨Z463,Z1538,Z2399,Z3746⟩,⟨Z650,Z1758,(R u56 Z2764 56),Z3930⟩,⟨Z824,Z2011,(R u57 Z3111 57),Z4124⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R u101 Z2320 101),Z3524⟩,⟨Z496,Z1569,Z2444,Z3823⟩,⟨Z724,Z1845,(R (R (R Z2855 u115 115) u117 117) u120 120),Z3958⟩,⟨(R Z934 u81 81),(R Z2060 u120 120),(R (R Z3184 u58 58) u64 64),(R (R Z4153 u51 51) u115 115)⟩⟩,⟨⟨(R u84 Z183 84),(R u28 Z1407 28),Z2348,Z3619⟩,⟨(R u75 Z543 75),(R u91 Z1597 91),Z2486,Z3866⟩,⟨Z785,(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4039⟩,⟨(R u21 Z1078 21),(R (R Z2140 u44 44) u58 58),(R Z3259 u123 123),(R u21 Z1078 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1511,Z2374,Z3670⟩,⟨(R u28 Z582 28),(R Z1658 u92 92),Z2589,Z3901⟩,⟨Z807,(R u37 Z1961 37),(R u121 Z2977 121),Z4078⟩,⟨Z1129,(R u75 Z2205 75),(R Z3316 u120 120),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1216,Z2270,Z3449⟩,⟨Z472,Z1542,Z2409,Z3759⟩,⟨Z671,Z1774,(R u56 Z2768 56),Z3937⟩,⟨Z901,(R u56 Z2025 56),(R u121 Z3132 121),Z4132⟩⟩,⟨⟨Z141,Z1305,Z2332,Z3569⟩,⟨Z500,Z1582,(R Z2459 u64 64),Z3829⟩,⟨(R u75 Z751 75),Z1866,(R u56 Z2865 56),Z3966⟩,⟨(R u84 Z1031 84),(R u57 Z2067 57),Z3205,(R u84 Z1031 84)⟩⟩,⟨⟨Z189,(R u21 Z1452 21),Z2354,Z3645⟩,⟨(R u75 Z547 75),(R Z1630 u64 64),Z2541,Z3875⟩,⟨Z789,(R u37 Z1915 37),(R u121 Z2934 121),(R (R Z4043 u51 51) u115 115)⟩,⟨(R u21 Z1085 21),Z2164,Z3291,(R u21 Z1085 21)⟩⟩,⟨⟨Z400,Z1516,Z2382,Z3710⟩,⟨(R u75 Z596 75),Z1726,Z2593,Z3908⟩,⟨Z812,(R u37 Z1972 37),(R u121 Z2981 121),Z4106⟩,⟨(R u21 Z1145 21),Z2253,Z3328,(R u21 Z1145 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1168 85),Z2259,Z3341⟩,⟨Z405,Z1527,Z2388,Z3718⟩,⟨Z621,Z1749,(R u56 Z2664 56),Z3917⟩,⟨Z817,(R u101 Z1987 101),(R Z3099 u123 123),Z4114⟩⟩,⟨⟨(R u65 Z69 65),(R Z1232 u120 120),(R u37 Z2278 37),Z3475⟩,⟨Z479,Z1547,Z2425,Z3764⟩,⟨Z698,(R (R Z1817 u97 97) u115 115),(R (R Z2802 u117 117) u120 120),Z3946⟩,⟨(R u84 Z923 84),Z2042,Z3158,Z4140⟩⟩,⟨⟨(R u84 Z175 84),(R Z1337 u92 92),Z2340,Z3608⟩,⟨Z505,Z1587,Z2471,Z3858⟩,⟨Z777,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u56 Z2885 56) u64 64),Z3973⟩,⟨(R (R u84 Z1041 84) u92 92),(R u121 Z2096 121),Z3210,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z290,(R u85 Z1482 85),Z2367,Z3656⟩,⟨(R u75 Z556 75),Z1646,(R Z2563 u58 58),Z3880⟩,⟨Z794,(R u101 Z1937 101),(R u121 Z2943 121),Z4068⟩,⟨(R u85 Z1107 85),Z2169,Z3300,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,Z2263,Z3420⟩,⟨(R u75 (R u65 Z443 65) 75),Z1533,Z2392,Z3724⟩,⟨Z645,Z1754,(R u84 Z2693 84),Z3925⟩,⟨Z821,(R u101 Z1998 101),(R (R Z3103 u92 92) u123 123),Z4121⟩⟩,⟨⟨Z88,(R u121 Z1271 121),(R u101 Z2304 101),Z3517⟩,⟨Z491,Z1557,Z2434,Z3778⟩,⟨Z720,(R Z1839 u44 44),(R u56 Z2815 56),Z3952⟩,⟨Z927,Z2050,(R (R Z3180 u58 58) u64 64),Z4147⟩⟩,⟨⟨Z180,(R u91 (R u75 Z1384 75) 91),Z2345,Z3615⟩,⟨(R u75 Z539 75),(R u91 Z1592 91),Z2483,Z3862⟩,⟨Z781,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2926 57),Z3980⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2117,(R (R Z3234 u59 59) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z323 u5 5),Z1504,Z2371,Z3665⟩,⟨Z565,(R Z1654 u92 92),Z2580,Z3895⟩,⟨Z798,(R u101 Z1941 101),(R u121 Z2974 121),(R (R Z4072 u51 51) u115 115)⟩,⟨(R u85 Z1111 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3309,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z1202 56),Z2267,Z3439⟩,⟨Z466,Z1539,Z2400,Z3752⟩,⟨(R Z665 u69 69),(R Z1761 u97 97),(R u56 Z2765 56),Z3931⟩,⟨Z825,Z2016,(R u57 Z3112 57),(R (R Z4126 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z127 65),(R u28 Z1299 28),Z2325,Z3525⟩,⟨Z497,Z1573,(R (R Z2456 u44 44) u64 64),Z3825⟩,⟨Z740,Z1851,(R u56 Z2860 56),Z3959⟩,⟨(R u91 (R u84 Z967 84) 91),(R Z2062 u120 120),Z3192,Z4165⟩⟩,⟨⟨(R u84 Z184 84),(R u28 Z1410 28),Z2349,Z3620⟩,⟨(R u91 (R u75 Z544 75) 91),(R u91 Z1598 91),Z2487,Z3868⟩,⟨Z786,(R u37 Z1910 37),(R u121 Z2931 121),Z4040⟩,⟨(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),(R Z3260 u123 123),(R u21 Z1080 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1512,Z2376,Z3680⟩,⟨(R (R Z587 u11 11) u44 44),Z1712,Z2590,Z3903⟩,⟨Z809,(R u37 Z1969 37),(R u121 Z2978 121),Z4103⟩,⟨(R u21 Z1131 21),(R Z2217 u123 123),Z3321,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1219 84),Z2271,Z3458⟩,⟨Z474,Z1543,Z2411,Z3760⟩,⟨Z678,(R (R Z1788 u33 33) u51 51),Z2770,Z3938⟩,⟨Z903,(R u56 Z2028 56),(R u121 Z3137 121),Z4133⟩⟩,⟨⟨Z146,(R Z1313 u58 58),Z2333,Z3570⟩,⟨Z501,Z1583,(R (R Z2460 u44 44) u64 64),Z3830⟩,⟨(R u75 Z755 75),Z1867,(R u56 Z2869 56),Z3969⟩,⟨(R (R u84 Z1036 84) u92 92),(R u57 Z2070 57),Z3206,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1456 21),Z2358,Z3651⟩,⟨(R u91 (R u75 Z548 75) 91),Z1634,Z2547,Z3876⟩,⟨Z790,(R u101 Z1932 101),(R u121 Z2939 121),Z4047⟩,⟨(R u21 Z1086 21),Z2165,Z3293,(R u21 Z1086 21)⟩⟩,⟨⟨Z401,Z1518,Z2383,Z3712⟩,⟨(R u75 Z600 75),Z1727,Z2647,Z3909⟩,⟨Z813,(R u37 Z1974 37),(R u121 Z2982 121),(R (R Z4107 u51 51) u115 115)⟩,⟨(R u85 Z1156 85),Z2254,Z3331,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2260,Z3372⟩,⟨Z406,Z1529,Z2389,Z3719⟩,⟨Z622,Z1750,Z2687,Z3918⟩,⟨Z818,(R u101 Z1988 101),(R (R Z3100 u92 92) u123 123),Z4115⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),(R u37 Z2285 37),Z3491⟩,⟨Z480,Z1550,Z2427,Z3774⟩,⟨Z700,Z1818,(R (R Z2803 u117 117) u120 120),Z3949⟩,⟨(R u84 Z924 84),Z2044,Z3166,(R (R Z4141 u51 51) u115 115)⟩⟩,⟨⟨(R u84 Z177 84),(R Z1338 u92 92),Z2341,Z3611⟩,⟨Z506,Z1588,Z2473,Z3859⟩,⟨Z778,(R u101 Z1889 101),(R u57 Z2923 57),(R (R Z3974 u51 51) u115 115)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2100 121),Z3211,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z296 u69 69),Z1496,Z2368,Z3658⟩,⟨(R u91 (R u75 Z557 75) 91),Z1647,(R Z2565 u58 58),Z3881⟩,⟨Z795,(R u101 Z1938 101),(R u121 Z2944 121),Z4069⟩,⟨(R u85 Z1108 85),Z2170,Z3302,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1191 56),Z2264,Z3433⟩,⟨(R u75 (R u65 Z447 65) 75),Z1536,Z2394,Z3735⟩,⟨Z647,Z1755,(R (R Z2694 u115 115) u120 120),Z3928⟩,⟨Z822,(R u101 Z2000 101),Z3105,Z4122⟩⟩,⟨⟨(R u1 Z92 1),(R u121 (R u91 Z1274 91) 121),(R u101 Z2311 101),Z3519⟩,⟨Z492,Z1562,Z2435,Z3780⟩,⟨Z721,(R Z1843 u44 44),(R (R Z2832 u51 51) u53 53),Z3953⟩,⟨Z928,Z2052,(R (R Z3181 u58 58) u64 64),(R (R Z4151 u51 51) u115 115)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2346,Z3617⟩,⟨(R u91 (R u75 Z541 75) 91),Z1595,Z2484,Z3863⟩,⟨Z783,(R u37 Z1906 37),(R u57 Z2927 57),Z4035⟩,⟨Z1076,Z2135,(R (R Z3236 u59 59) u64 64),Z1076⟩⟩,⟨⟨Z334,Z1507,Z2372,Z3666⟩,⟨Z576,(R Z1655 u92 92),Z2586,Z3896⟩,⟨Z804,(R u37 Z1959 37),(R u121 Z2975 121),Z4076⟩,⟨(R u85 Z1112 85),(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3311 u120 120),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1213 84),Z2268,Z3446⟩,⟨Z469,Z1540,Z2401,Z3756⟩,⟨(R Z666 u69 69),Z1765,(R u56 Z2766 56),Z3932⟩,⟨Z829,(R u56 Z2017 56),(R u57 Z3117 57),Z4130⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u28 Z1300 28),Z2329,Z3564⟩,⟨Z498,(R Z1574 u27 27),(R Z2457 u44 44),Z3827⟩,⟨(R Z747 u11 11),Z1859,(R u56 Z2862 56),Z3960⟩,⟨(R u91 (R u84 Z970 84) 91),(R Z2063 u120 120),Z3199,Z4166⟩⟩,⟨⟨(R u84 Z186 84),(R u28 Z1413 28),Z2351,Z3632⟩,⟨(R u75 Z545 75),Z1606,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3873⟩,⟨Z787,(R u37 Z1911 37),(R u121 Z2932 121),Z4041⟩,⟨(R u21 Z1081 21),(R Z2142 u58 58),(R Z3262 u123 123),(R u21 Z1081 21)⟩⟩,⟨⟨Z353,Z1513,Z2379,Z3707⟩,⟨(R u75 Z592 75),Z1723,Z2591,Z3906⟩,⟨Z810,(R u37 Z1970 37),(R u121 Z2979 121),Z4104⟩,⟨(R u21 Z1133 21),Z2250,Z3322,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1220 84),Z2272,Z3460⟩,⟨Z475,Z1544,Z2413,Z3761⟩,⟨Z683,Z1796,Z2771,Z3939⟩,⟨(R (R Z904 u17 17) u20 20),Z2029,(R u121 Z3138 121),(R (R Z4134 u51 51) u115 115)⟩⟩,⟨⟨Z148,Z1331,Z2335,Z3596⟩,⟨Z502,(R u91 Z1584 91),(R (R Z2461 u44 44) u64 64),Z3833⟩,⟨(R u75 Z757 75),Z1868,(R (R u56 Z2880 56) u64 64),Z3970⟩,⟨(R (R u84 Z1037 84) u92 92),(R u57 Z2076 57),Z3207,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨Z284,Z1470,Z2359,Z3652⟩,⟨(R u91 (R u75 Z550 75) 91),Z1635,Z2548,Z3877⟩,⟨Z791,(R u101 Z1933 101),(R u121 Z2940 121),Z4048⟩,⟨(R u85 Z1103 85),Z2166,Z3294,(R u85 Z1103 85)⟩⟩,⟨⟨Z402,Z1519,Z2385,Z3713⟩,⟨Z606,Z1729,(R u56 Z2658 56),(R (R Z3911 u51 51) u115 115)⟩,⟨Z814,Z1983,Z3052,Z4111⟩,⟨(R u85 Z1157 85),Z2255,Z3333,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2261,Z3380⟩,⟨(R u75 (R u65 Z434 65) 75),Z1530,Z2390,Z3721⟩,⟨(R Z640 u5 5),Z1752,(R u84 Z2688 84),Z3919⟩,⟨Z819,(R u101 Z1996 101),(R (R Z3101 u92 92) u123 123),Z4116⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1265 91) 121),(R u37 Z2290 37),Z3495⟩,⟨Z488,Z1551,Z2430,Z3775⟩,⟨Z718,Z1821,Z2806,Z3950⟩,⟨(R u84 Z925 84),Z2046,Z3178,Z4145⟩⟩,⟨⟨Z178,(R Z1340 u92 92),Z2342,Z3613⟩,⟨Z507,Z1589,Z2474,Z3860⟩,⟨Z779,(R u101 Z1891 101),(R u57 Z2924 57),Z3978⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),(R (R Z3232 u59 59) u64 64),(R u85 Z1060 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1500,Z2369,Z3661⟩,⟨(R u91 (R u75 Z558 75) 91),Z1652,(R Z2567 u58 58),Z3883⟩,⟨Z796,(R u101 Z1939 101),(R (R u121 Z2945 121) u123 123),Z4070⟩,⟨(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),Z3303,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1192 56),Z2265,Z3436⟩,⟨Z459,Z1537,Z2395,Z3742⟩,⟨Z648,Z1756,Z2753,Z3929⟩,⟨Z823,Z2009,(R u57 Z3106 57),Z4123⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u121 (R u91 Z1277 91) 121),(R u101 Z2317 101),Z3521⟩,⟨Z495,Z1563,Z2437,Z3782⟩,⟨Z723,(R Z1844 u44 44),(R (R (R Z2853 u115 115) u117 117) u120 120),(R (R Z3954 u51 51) u115 115)⟩,⟨Z929,Z2055,(R Z3183 u58 58),(R (R Z4152 u51 51) u115 115)⟩⟩,⟨⟨Z182,(R u28 Z1406 28),Z2347,Z3618⟩,⟨(R u75 Z542 75),(R u91 Z1596 91),Z2485,Z3864⟩,⟨Z784,(R u37 Z1907 37),(R u57 Z2928 57),Z4038⟩,⟨(R u21 Z1077 21),(R (R Z2138 u44 44) u58 58),(R Z3258 u123 123),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z348 u69 69),Z1510,Z2373,Z3668⟩,⟨(R u28 Z577 28),(R Z1657 u92 92),Z2588,Z3897⟩,⟨Z806,(R u37 Z1960 37),(R u121 Z2976 121),Z4077⟩,⟨Z1128,(R u75 Z2203 75),(R Z3314 u120 120),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1214 84),Z2269,Z3447⟩,⟨Z471,Z1541,Z2406,Z3758⟩,⟨(R Z670 u69 69),Z1770,(R u56 Z2767 56),(R (R Z3933 u51 51) u115 115)⟩,⟨Z883,(R u56 Z2019 56),(R u57 Z3118 57),Z4131⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u28 Z1302 28),Z2330,Z3566⟩,⟨Z499,(R u91 Z1580 91),(R (R Z2458 u44 44) u64 64),Z3828⟩,⟨(R Z749 u11 11),Z1865,(R u56 Z2863 56),Z3964⟩,⟨(R u84 Z1019 84),Z2064,Z3204,Z4167⟩⟩,⟨⟨(R u84 Z187 84),(R u21 Z1449 21),Z2353,Z3635⟩,⟨(R u91 (R u75 Z546 75) 91),(R u28 Z1611 28),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3874⟩,⟨Z788,(R u37 Z1913 37),(R u121 Z2933 121),Z4042⟩,⟨(R u21 Z1082 21),(R (R Z2143 u44 44) u58 58),(R Z3263 u123 123),(R u21 Z1082 21)⟩⟩,⟨⟨Z360,Z1515,Z2380,Z3708⟩,⟨(R u75 Z595 75),Z1724,Z2592,Z3907⟩,⟨Z811,(R u37 Z1971 37),(R u121 Z2980 121),Z4105⟩,⟨(R u21 Z1144 21),Z2252,Z3327,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1222,Z2273,Z3463⟩,⟨Z477,Z1545,Z2414,Z3762⟩,⟨Z694,(R (R Z1814 u97 97) u115 115),Z2796,Z3940⟩,⟨(R u84 Z920 84),(R u56 Z2030 56),(R u121 Z3143 121),Z4138⟩⟩,⟨⟨Z159,(R Z1335 u92 92),Z2336,Z3598⟩,⟨Z503,(R u91 Z1585 91),Z2465,Z3835⟩,⟨(R u75 Z761 75),Z1869,(R (R u56 Z2881 56) u64 64),Z3971⟩,⟨(R (R u84 Z1039 84) u92 92),(R u57 Z2080 57),Z3208,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨Z287,(R u85 Z1475 85),Z2361,Z3653⟩,⟨(R u91 (R u75 Z554 75) 91),Z1636,Z2560,Z3878⟩,⟨Z792,(R u101 Z1934 101),(R u121 Z2941 121),Z4049⟩,⟨(R u85 Z1104 85),Z2167,Z3296,(R u85 Z1104 85)⟩⟩,⟨⟨Z403,Z1520,Z2386,Z3715⟩,⟨(R Z617 u92 92),Z1732,(R u56 Z2659 56),Z3915⟩,⟨Z815,(R u101 Z1985 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4112⟩,⟨(R u85 Z1159 85),Z2256,Z3337,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
