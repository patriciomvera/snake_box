import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2507185 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1053962173398220994) (lf 8389566517) (lf 16643981364)) (node (lf 50029725442067) (lf 1540295949585891398) (lf 3391749) (lf 16644923512)) (node (lf 11879653513) (lf 1153045214430625952) (lf 3539303) (lf 11879653513)) (node (lf 12685025441) (lf 893035) (lf 86871887822876) (lf 12685025441))) (node (node (lf 110510650499207) (lf 7449731143) (lf 8389615707) (lf 16107724912)) (node (lf 53328528793629) (lf 68725987057741) (lf 3375413) (lf 53328528793629)) (node (lf 15906349229) (lf 13208400238713586335814) (lf 3506553) (lf 15906349229)) (node (lf 1630403) (lf 139104396091597) (lf 92369580261406) (lf 1630403))) (node (node (lf 927837190414786694) (lf 53331750412305) (lf 2089087) (lf 139651399532616)) (node (lf 10805813393) (lf 140202833862875) (lf 3162443) (lf 10805813393)) (node (lf 11879702697) (lf 57731273269289) (lf 83572547584016) (lf 11879702697)) (node (lf 127007486189767) (lf 140203907735759) (lf 15033172003) (lf 127007486189767))) (node (node (lf 47830836371475) (lf 123709085556881) (lf 141304224751857) (lf 139653010145376)) (node (lf 15302197413) (lf 1843297) (lf 3440993) (lf 15302197413)) (node (lf 171531867422760) (lf 132506789404841) (lf 86871619387416) (lf 171531867422760)) (node (lf 128106595131529) (lf 9445818464106941382832) (lf 11275165736) (lf 128106595131529)))) (node (node (node (lf 4630618117) (lf 7315529805) (lf 8121147479) (lf 13423370312)) (node (lf 33537319477275) (lf 14899929286) (lf 3211543) (lf 138554572243056)) (node (lf 1433773) (lf 107598678076773038304280612) (lf 3342703) (lf 1433773)) (node (lf 12617908384) (lf 1958123) (lf 10469531676) (lf 12617908384))) (node (node (lf 110511187435657) (lf 14027448519) (lf 2072701) (lf 16913031292)) (node (lf 53328528777233) (lf 139103322218715) (lf 3211577) (lf 53328528777233)) (node (lf 7449485359) (lf 16040911047) (lf 3375485) (lf 7449485359)) (node (lf 11953832472922519257092) (lf 1957999) (lf 109961766567966) (lf 11953832472922519257092))) (node (node (lf 7674638256168252850316) (lf 62128917192777) (lf 17181958382) (lf 14362173526)) (node (lf 15100813457) (lf 140202833862815) (lf 3342667) (lf 15100813457)) (node (lf 11879686289) (lf 66527500738633) (lf 9664102416) (lf 11879686289)) (node (lf 127007083520135) (lf 140203773255855) (lf 16107044899) (lf 127007083520135))) (node (node (lf 2214797333) (lf 8265082710607389065360) (lf 17249050865) (lf 136354743648356)) (node (lf 1384583) (lf 193520556802080) (lf 3539297) (lf 1384583)) (node (lf 68723570860085) (lf 136905372803301) (lf 10201096216) (lf 68723570860085)) (node (lf 1044945627757707400) (lf 958563) (lf 138549740404776) (lf 1044945627757707400)))) (node (node (node (lf 13355786375) (lf 15906513101) (lf 2039929) (lf 15033983072)) (node (lf 8117414157133615890572) (lf 12765696388745191374874) (lf 3522857) (lf 139654889193596)) (node (lf 4094042157) (lf 129757943210148) (lf 3482023) (lf 4094042157)) (node (lf 17181311136) (lf 68727060930637) (lf 123155772080156) (lf 17181311136))) (node (node (lf 1155085) (lf 14966972615) (lf 14020088513050138345532) (lf 123158724870216)) (node (lf 88521357598865) (lf 16980386013) (lf 3350935) (lf 88521357598865)) (node (lf 16040468655) (lf 66527500755045) (lf 3473789) (lf 16040468655)) (node (lf 1026932878649893058) (lf 69826572574799) (lf 136350046027806) (lf 1026932878649893058))) (node (node (lf 29138736029715) (lf 123709085573321) (lf 141304359002361) (lf 138552827412566)) (node (lf 55528357437477) (lf 140202699579599) (lf 3424599) (lf 55528357437477)) (node (lf 16174686353) (lf 66528037642281) (lf 117657408552976) (lf 16174686353)) (node (lf 1646665) (lf 62129722695761) (lf 11274715176) (lf 1646665))) (node (node (lf 87971199090824) (lf 5839151123) (lf 17249018081) (lf 15772467302)) (node (lf 1892527) (lf 123710025212113) (lf 3457381) (lf 1892527)) (node (lf 12684992669) (lf 136904835899561) (lf 123155503644696) (lf 12684992669)) (node (lf 1679555) (lf 1007715) (lf 13422362676) (lf 1679555)))) (node (node (node (lf 40134925950981) (lf 15906611405) (lf 2097401) (lf 15436636262)) (node (lf 122056529404058) (lf 122060556427418) (lf 3309867) (lf 122056529404058)) (node (lf 11879686309) (lf 1892455) (lf 3408249) (lf 11879686309)) (node (lf 581699) (lf 68726792429613) (lf 131951865233436) (lf 581699))) (node (node (lf 112710479126669) (lf 1712209) (lf 140754468831420) (lf 15772221512)) (node (lf 123705863954577) (lf 14832738461) (lf 3408201) (lf 123705863954577)) (node (lf 26941055115281) (lf 62129454243913) (lf 3383707) (lf 26941055115281)) (node (lf 56630687899719) (lf 110620845065368920025317422) (lf 548899) (lf 56630687899719))) (node (node (lf 10470228117) (lf 132505178595473) (lf 141304358969569) (lf 15772418144)) (node (lf 55528894275589) (lf 9371954918371161194702) (lf 3490139) (lf 55528894275589)) (node (lf 8120606761) (lf 136904835916005) (lf 136349106503696) (lf 8120606761)) (node (lf 12101532526851584983048) (lf 13577312604388730732592) (lf 117659019165736) (lf 12101532526851584983048))) (node (node (lf 10738671752) (lf 1605780) (lf 3252619) (lf 139653412798566)) (node (lf 10920940892388331913224) (lf 141302345474209) (lf 3408231) (lf 10920940892388331913224)) (node (lf 138551150084252) (lf 132506789159081) (lf 131951596797976) (lf 138551150084252)) (node (lf 1794255) (lf 8389599349) (lf 15435874356) (lf 1794255))))) (node (node (node (node (lf 1597575) (lf 1679437) (lf 7852564533) (lf 16912449588)) (node (lf 10604478619) (lf 1540278906820018198) (lf 3416479) (lf 16913358972)) (node (lf 128104447385737) (lf 6913040483) (lf 3178861) (lf 128104447385737)) (node (lf 17248526513) (lf 909419) (lf 10469269532) (lf 17248526513))) (node (node (lf 92919001325703) (lf 5302181903) (lf 8389615675) (lf 16643981379)) (node (lf 53328528793625) (lf 53332555702301) (lf 3391797) (lf 53328528793625)) (node (lf 15906218125) (lf 13208400242012188368966) (lf 3539321) (lf 15906218125)) (node (lf 1613893) (lf 139104127590573) (lf 10603626526) (lf 1613893))) (node (node (lf 82209907429036952849072136) (lf 53331750395977) (lf 1720444884832141422) (lf 123159664394326)) (node (lf 15100813469) (lf 123710025162959) (lf 3195211) (lf 15100813469)) (node (lf 11879702673) (lf 66528037642341) (lf 85771570872336) (lf 11879702673)) (node (lf 113812943986823) (lf 140203907735727) (lf 15301640227) (lf 113812943986823))) (node (node (lf 47830836371463) (lf 132506252353737) (lf 141304224751841) (lf 126459138850916)) (node (lf 1433769) (lf 53332555735073) (lf 3473761) (lf 1433769)) (node (lf 4228358203) (lf 136904835915977) (lf 10200834072) (lf 4228358203)) (node (lf 1044949476249747652) (lf 9445818463007429755056) (lf 15771959336) (lf 1044949476249747652)))) (node (node (node (lf 4630814725) (lf 7315497029) (lf 8523800679) (lf 14362001475)) (node (lf 85837127663781805736280084) (lf 1818839) (lf 3522841) (lf 139654083887216)) (node (lf 15704899756) (lf 107598678058756990325784612) (lf 3375473) (lf 15704899756)) (node (lf 17181409456) (lf 1941613) (lf 13087506460) (lf 17181409456))) (node (node (lf 110512261177481) (lf 14966989007) (lf 14020088513050675347548) (lf 17046683715)) (node (lf 53328528744465) (lf 16980353243) (lf 3326265) (lf 53328528744465)) (node (lf 7449600047) (lf 130857454854342) (lf 3391869) (lf 7449600047)) (node (lf 13758963909) (lf 69826572574823) (lf 117658348077086) (lf 13758963909))) (node (node (lf 7674638256168252850312) (lf 53331750363153) (lf 17181958366) (lf 15772336214)) (node (lf 303139) (lf 140202699612375) (lf 3359055) (lf 303139)) (node (lf 16174686381) (lf 66527500738601) (lf 9664225296) (lf 16174686381)) (node (lf 127008023044231) (lf 8855513644349823500462) (lf 16643981347) (lf 127008023044231))) (node (node (lf 2214797321) (lf 8855378520966094717072) (lf 17249050849) (lf 138553766936676)) (node (lf 1892521) (lf 1585320401323032608) (lf 3375461) (lf 1892521)) (node (lf 68723570810925) (lf 132506789388489) (lf 13087473688) (lf 68723570810925)) (node (lf 1044949476249731208) (lf 958547) (lf 139649252048936) (lf 1044949476249731208)))) (node (node (node (lf 1630343) (lf 14832738501) (lf 1693419988264583272) (lf 15301640259)) (node (lf 1302559) (lf 14967087323) (lf 3162411) (lf 1302559)) (node (lf 7315234853) (lf 127558718357668) (lf 3391859) (lf 7315234853)) (node (lf 140750106263712) (lf 68727060930605) (lf 125354795368476) (lf 140750106263712))) (node (node (lf 24740957921293) (lf 16040845519) (lf 14020088509751603462204) (lf 125357748158536)) (node (lf 10805829785) (lf 15101304989) (lf 3547567) (lf 10805829785)) (node (lf 1958063) (lf 57731273498697) (lf 3506557) (lf 1958063)) (node (lf 1630279) (lf 69826572574767) (lf 139648580960286) (lf 1630279))) (node (node (lf 29138736029701) (lf 132505178595529) (lf 141304359002353) (lf 139652339056726)) (node (lf 29139809902597) (lf 122609976598687) (lf 3473751) (lf 29139809902597)) (node (lf 4094074917) (lf 62129453998121) (lf 126453501706256) (lf 4094074917)) (node (lf 44535120453641) (lf 13577312605488510992464) (lf 11274838056) (lf 44535120453641))) (node (node (lf 87971199090824) (lf 14832672917) (lf 17248952545) (lf 131956831289446)) (node (lf 1892487) (lf 123710025212065) (lf 3506533) (lf 1892487)) (node (lf 16980091053) (lf 128108474212521) (lf 125354526933016) (lf 16980091053)) (node (lf 1794253) (lf 1007699) (lf 14362001460) (lf 1794253)))) (node (node (node (lf 40134926016521) (lf 15906480269) (lf 2040040) (lf 1925187)) (node (lf 122056529404046) (lf 1810525) (lf 3326251) (lf 122056529404046)) (node (lf 15906250925) (lf 61029942616135) (lf 3424633) (lf 15906250925)) (node (lf 680003) (lf 110016824881924623630434348) (lf 136349911810076) (lf 680003))) (node (node (lf 87420906365063) (lf 53331750412361) (lf 140754468700348) (lf 131954818023496)) (node (lf 15100813471) (lf 16980353181) (lf 3424585) (lf 15100813471)) (node (lf 62125695672361) (lf 62129454243881) (lf 3408255) (lf 62125695672361)) (node (lf 47833655336967) (lf 110621361574202983892762670) (lf 1597475) (lf 47833655336967))) (node (node (lf 47830433718291) (lf 123709085556937) (lf 17249067257) (lf 131956428636256)) (node (lf 88253503491431971867082756) (lf 8265145767599913156766) (lf 3318163) (lf 88253503491431971867082756)) (node (lf 8120606745) (lf 128108608659657) (lf 138548129792016) (lf 8120606745)) (node (lf 12101532530700077023240) (lf 132507192107185) (lf 123156577386536) (lf 12101532530700077023240))) (node (node (lf 87971199090824) (lf 14765555860) (lf 3293443) (lf 16107044971)) (node (lf 11879653541) (lf 1153045214564942032) (lf 3424615) (lf 11879653541)) (node (lf 69823216705567) (lf 136904835670185) (lf 136349643374616) (lf 69823216705567)) (node (lf 1925327) (lf 8121131109) (lf 876596) (lf 1925327))))) (node (node (node (node (lf 1589382) (lf 5436448837) (lf 8523817079) (lf 17046683700)) (node (lf 14631010459) (lf 1540295949585891350) (lf 3547567) (lf 17047576702)) (node (lf 368675) (lf 1876069) (lf 3211631) (lf 368675)) (node (lf 17248526497) (lf 1007723) (lf 92369446043676) (lf 17248526497))) (node (node (lf 110511187370119) (lf 7449731087) (lf 8523833435) (lf 16644595832)) (node (lf 53328528793617) (lf 68725987057693) (lf 3473717) (lf 53328528793617)) (node (lf 8707709976289488437388) (lf 131407277777095) (lf 3187075) (lf 8707709976289488437388)) (node (lf 55530505183301) (lf 8855504637150434525356) (lf 10603749406) (lf 55530505183301))) (node (node (lf 6493974569610265067656) (lf 62127843418185) (lf 14093884496544902529086) (lf 125358687682646)) (node (lf 10805780625) (lf 140202833862871) (lf 3244363) (lf 10805780625)) (node (lf 16174686383) (lf 62129454227529) (lf 86871082516496) (lf 16174686383)) (node (lf 127008023060679) (lf 132507191861423) (lf 15435874339) (lf 127008023060679))) (node (node (lf 10256524826167014998022) (lf 132505178546321) (lf 17249050873) (lf 15772450916)) (node (lf 11745435783) (lf 193520556802128) (lf 3490145) (lf 11745435783)) (node (lf 4228341787) (lf 136904835915945) (lf 92369177608216) (lf 4228341787)) (node (lf 936859236700815496) (lf 974965) (lf 131952670539816) (lf 936859236700815496)))) (node (node (node (lf 78582687194285503361908741) (lf 14027432133) (lf 8523800663) (lf 14362894422)) (node (lf 85837127663781805736230924) (lf 1761478) (lf 3522845) (lf 138555109113976)) (node (lf 1417261) (lf 107598678076773038304034852) (lf 3408241) (lf 1417261)) (node (lf 17181409440) (lf 68727060930661) (lf 109961632350236) (lf 17181409440))) (node (node (lf 110512261243017) (lf 16040730831) (lf 14020088513050675347516) (lf 17047249022)) (node (lf 88521357631641) (lf 14832853149) (lf 3178813) (lf 88521357631641)) (node (lf 7449468943) (lf 1908841) (lf 3416479) (lf 7449468943)) (node (lf 15369576645) (lf 62129856897103) (lf 126454441230366) (lf 15369576645))) (node (node (lf 7674638256168252833928) (lf 62127843385361) (lf 140754603065566) (lf 131955757547606)) (node (lf 811043) (lf 122610245099679) (lf 3359063) (lf 811043)) (node (lf 11879653521) (lf 57731139051561) (lf 13087408144) (lf 11879653521)) (node (lf 8486430125394151096454) (lf 9372026984762365821102) (lf 16912449571) (lf 8486430125394151096454))) (node (node (lf 10330320810210796666888) (lf 8855446076609906966672) (lf 141303956250849) (lf 139653278580836)) (node (lf 15503532167) (lf 193520556703776) (lf 3391845) (lf 15503532167)) (node (lf 68723570810909) (lf 132506789388457) (lf 109961363914776) (lf 68723570810909)) (node (lf 12175328519692063703106) (lf 1007735) (lf 548916) (lf 12175328519692063703106)))) (node (node (node (lf 1122313) (lf 15906480325) (lf 17181909224) (lf 15302418532)) (node (lf 87971601793166) (lf 14832853147) (lf 3195179) (lf 87971601793166)) (node (lf 7315365933) (lf 129757741613220) (lf 3252619) (lf 7315365933)) (node (lf 1597507) (lf 62129722466349) (lf 126454307012636) (lf 1597507))) (node (node (lf 42333143965709) (lf 14966972559) (lf 139104127525053) (lf 126457259802696)) (node (lf 123705863954585) (lf 139103322218701) (lf 3227973) (lf 123705863954585)) (node (lf 1450033) (lf 57731273498665) (lf 3539325) (lf 1450033)) (node (lf 47834058006599) (lf 69826438291535) (lf 11274616867) (lf 47834058006599))) (node (node (lf 29139004465157) (lf 114912858284177) (lf 17249067261) (lf 125359358771296)) (node (lf 55528894308389) (lf 140202699579551) (lf 3359067) (lf 55528894308389)) (node (lf 11363716799950764670996) (lf 66527500509225) (lf 15771762704) (lf 11363716799950764670996)) (node (lf 12101532530700077023300) (lf 13577312605488510992432) (lf 13087604776) (lf 12101532530700077023300))) (node (node (lf 10738671764) (lf 1802436) (lf 3195139) (lf 136354877866086)) (node (lf 126455515512966) (lf 141302345474257) (lf 3539301) (lf 126455515512966)) (node (lf 16980091037) (lf 136905372803273) (lf 126454038577176) (lf 16980091037)) (node (lf 1925325) (lf 811091) (lf 15033172020) (lf 1925325)))) (node (node (node (lf 40134926082057) (lf 5436465223) (lf 17181909224) (lf 1925315)) (node (lf 1318945) (lf 68725987057755) (lf 3522861) (lf 1318945)) (node (lf 12684992677) (lf 108203214782563847118798918) (lf 3449251) (lf 12684992677)) (node (lf 811075) (lf 139104396091621) (lf 138548935098396) (lf 811075))) (node (node (lf 96217938927759) (lf 62127843434569) (lf 139104060407996) (lf 136352864600136)) (node (lf 88521223381137) (lf 9298167940976811278492) (lf 3457353) (lf 88521223381137)) (node (lf 62125695639569) (lf 66527500755017) (lf 3441023) (lf 62125695639569)) (node (lf 56630687948871) (lf 140203907735783) (lf 13422362659) (lf 56630687948871))) (node (node (lf 47830836387863) (lf 114912724066449) (lf 17249067249) (lf 136354475212896)) (node (lf 125905692598437) (lf 9371954918371161129118) (lf 3375457) (lf 125905692598437)) (node (lf 8120508441) (lf 136905372803303) (lf 139647641436176) (lf 8120508441)) (node (lf 12101532530700077006856) (lf 9445818464107210014896) (lf 125355600674856) (lf 12101532530700077006856))) (node (node (lf 32437673631771) (lf 14765555860) (lf 3326211) (lf 16108052592)) (node (lf 11342749833) (lf 1153045214564941984) (lf 3457383) (lf 11342749833)) (node (lf 69823216607263) (lf 8855486620552901755048) (lf 138548666662936) (lf 69823216607263)) (node (lf 1794243) (lf 8121131061) (lf 1925172) (lf 1794243))))) (node (node (node (node (lf 4630585349) (lf 6241787981) (lf 8121147495) (lf 13422362691)) (node (lf 1286173) (lf 1540295949585793046) (lf 3522833) (lf 136355548954736)) (node (lf 10994736881380318609442) (lf 107598678076773038304280644) (lf 3244399) (lf 10994736881380318609442)) (node (lf 17248428193) (lf 1941739) (lf 10469408796) (lf 17248428193))) (node (node (lf 92919001391241) (lf 12322920481182758518798) (lf 8523833403) (lf 16912449603)) (node (lf 53328528777241) (lf 15101305051) (lf 3522869) (lf 53328528777241)) (node (lf 1433647) (lf 15638257863) (lf 3219847) (lf 1433647)) (node (lf 55530236715013) (lf 9298240007368015970476) (lf 13087522846) (lf 55530236715013))) (node (node (lf 7674566190327676371080) (lf 62128917192781) (lf 1720444884832141374) (lf 126458199326806)) (node (lf 15100813465) (lf 140202833862863) (lf 3293515) (lf 15100813465)) (node (lf 11879686313) (lf 62129454227497) (lf 92368640737296) (lf 11879686313)) (node (lf 118210990497927) (lf 140203773452463) (lf 1925155) (lf 118210990497927))) (node (node (lf 1253401) (lf 8855446076609906966728) (lf 141304224686305) (lf 131956697071716)) (node (lf 15503581353) (lf 1585320401323032608) (lf 3514795) (lf 15503581353)) (node (lf 1548349) (lf 128108608430249) (lf 10200973336) (lf 1548349)) (node (lf 8560226109437932765320) (lf 1007733) (lf 136350717116456) (lf 8560226109437932765320)))) (node (node (node (lf 1122439) (lf 14832771277) (lf 7986798679) (lf 15033172035)) (node (lf 88521223397525) (lf 14899929286) (lf 3227941) (lf 139654620758136)) (node (lf 3288703013) (lf 129757943210180) (lf 3457393) (lf 3288703013)) (node (lf 140750106263712) (lf 62129722662989) (lf 117658213859356) (lf 140750106263712))) (node (node (lf 900812294115631238) (lf 14027448463) (lf 14020088513050675216444) (lf 117661166649416)) (node (lf 10805829789) (lf 15101305037) (lf 3309887) (lf 10805829789)) (node (lf 1450159) (lf 62129454243941) (lf 3441021) (lf 1450159)) (node (lf 15369609413) (lf 62129856897071) (lf 131951999451166) (lf 15369609413))) (node (node (lf 1220629) (lf 62128917192721) (lf 17114710238) (lf 136353804124246)) (node (lf 1351717) (lf 140202699612319) (lf 3408215) (lf 1351717)) (node (lf 16174686377) (lf 66528037642313) (lf 109960827043856) (lf 16174686377)) (node (lf 8486466157489704943750) (lf 1974385) (lf 17046683683) (lf 8486466157489704943750))) (node (node (lf 88520954912905) (lf 6107619411) (lf 17249018097) (lf 15435915366)) (node (lf 1433735) (lf 1585320401323032608) (lf 3424613) (lf 1433735)) (node (lf 11658617006051033448476) (lf 136904835899593) (lf 117657945423896) (lf 11658617006051033448476)) (node (lf 1695949) (lf 974931) (lf 1597492) (lf 1695949)))) (node (node (node (lf 40133852209157) (lf 13758931085) (lf 17181909224) (lf 15435874371)) (node (lf 999887088878043278) (lf 14967070875) (lf 3244331) (lf 999887088878043278)) (node (lf 90673421238059478307602444) (lf 1062977070777794724) (lf 3375481) (lf 90673421238059478307602444)) (node (lf 565315) (lf 68726792429645) (lf 15771861020) (lf 565315))) (node (node (lf 95118293082253) (lf 16040714383) (lf 140754468831452) (lf 13422649416)) (node (lf 10805829777) (lf 16980353229) (lf 3375433) (lf 10805829777)) (node (lf 62125695688745) (lf 66528037642343) (lf 3359103) (lf 62125695688745)) (node (lf 56630151028807) (lf 69826438291503) (lf 426019) (lf 56630151028807))) (node (node (lf 10537345173) (lf 132506252353743) (lf 141304358969585) (lf 126458870415456)) (node (lf 55528894341157) (lf 140202699514015) (lf 3440987) (lf 55528894341157)) (node (lf 3557105689) (lf 132506789404901) (lf 131951059927056) (lf 3557105689)) (node (lf 99135754491495030974873608) (lf 13577312605488242360368) (lf 109962437656616) (lf 99135754491495030974873608))) (node (node (lf 10268868744) (lf 1802388) (lf 3227907) (lf 138553901154406)) (node (lf 1384489) (lf 123709890896033) (lf 3359079) (lf 1384489)) (node (lf 139100905906333) (lf 136905372803241) (lf 15771828248) (lf 139100905906333)) (node (lf 1695939) (lf 13651140118578578866258) (lf 15301640244) (lf 1695939)))) (node (node (node (lf 84122371432583) (lf 7449747535) (lf 8523849851) (lf 16107044931)) (node (lf 18144022470673) (lf 53332555816989) (lf 3211569) (lf 18144022470673)) (node (lf 15906218149) (lf 13208400242012188368994) (lf 3473785) (lf 15906218149)) (node (lf 1614019) (lf 132507057823917) (lf 139648446742556) (lf 1614019))) (node (node (lf 113810124972175) (lf 62128917192783) (lf 1153060608667254972) (lf 138551887888456)) (node (lf 10805813401) (lf 123710025195735) (lf 3490121) (lf 10805813401)) (node (lf 11215841098488869093392) (lf 66527500754985) (lf 3506559) (lf 11215841098488869093392)) (node (lf 56630687883271) (lf 132507192058063) (lf 14362001443) (lf 56630687883271))) (node (node (lf 47830433718279) (lf 132506252353741) (lf 17249067233) (lf 138553498501216)) (node (lf 11544101029) (lf 9371950412022486253726) (lf 3408225) (lf 11544101029)) (node (lf 171527303921688) (lf 132506789404873) (lf 85772107743256) (lf 171527303921688)) (node (lf 110514274869385) (lf 9445818464107209818288) (lf 126455112319016) (lf 110514274869385))) (node (node (lf 50029859676187) (lf 1761367) (lf 3350935) (lf 16643981419)) (node (lf 15637749925) (lf 1153045214564843680) (lf 3506535) (lf 15637749925)) (node (lf 1432179320012783646) (lf 9150634525732254580904) (lf 139648178307096) (lf 1432179320012783646)) (node (lf 1925339) (lf 8389566565) (lf 16107044916) (lf 1925339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a349c1b90501 0xfcc2234695883e 0x117c180469787de 0x13b629684ec8d33) (w 0xa0e14383ef0505 0x1332143c2d10511 0x1a6e25b83ef8a72 0x137c34ec52d0a55)) (q (w 0xba4350c42b0d3f 0x11161d584448d47 0x10dc13a839d0361 0x20e04780828d4b) (w 0x1432047c5390a6d 0x1a9e1e9842b0d3a 0x197a354c05d0505 0x1e2355c46508e2))) (q (q (w 0x14e428b46ad8166 0x115421d46af8a6e 0x116c23286908d63 0x1ad629384c28d67) (w 0x14dc35bc53909b9 0x106a35dc2ed0d73 0xb5414546bd86c6 0x1afe2f985a30c0a)) (q (w 0x1acc34684550d1d 0x13f428884d28d83 0x1b161de84488d87 0x15b42b9836f0af5) (w 0x133635b84cc8d8f 0xa32272c4e709c9 0xfcc22146b7838a 0x9d2365c2810d93)))) (q (q (q (w 0x2fc2c041ab8356 0x19624480648d9b 0xc02244c1470215 0x14e428546cf84c6) (w 0x1b4e1bd841a8da3 0x7b424c84db098d 0x89436546d5820e 0x53c0c542238446)) (q (w 0x1b2e0e38004844b 0x126a36bc0b30321 0x1a3a24dc10708fe 0x2b403946d9881a) (w 0x2b602b858680e7 0x128a36dc2bb04ed 0x189400244a38a5a 0x1b7e06385f48dbb))) (q (q (w 0x146a365c1a10d95 0x14e427b46e18a3a 0x126624c810689ef 0x14da371c29b0601) (w 0x53c0c845378da2 0x169e2d380048da3 0x1b9605f81750325 0x106a297c51d0a5d)) (q (w 0xa942174327864e 0x1ba605482ea8dcf 0x10ba375c02900f1 0xa5c16c46ed8536) (w 0x7b435a850485b3 0x147426846b58772 0x1bbe140853d09a3 0x138425dc51d0975))))) (q (q (q (q (w 0xbb4379c1db0de3 0xc4c08f83a68deb 0xa6c13d43a7861e 0x1a8635082e48def) (w 0x120e241852b085d 0xbbc295c69f085d 0x1bee1f883088df3 0x42a37ec40d0501)) (q (w 0x354185417782ee 0x11f623f847c8dff 0xbba23fc4e505c9 0x92417747018d3e) (w 0x1c1629582e88e07 0x12fa383c4cd05d1 0x1214245470989ce 0x1c2e05781908917))) (q (q (w 0x2386c24f05d9 0x42a23bc47908ee 0x1214248447981e2 0x11bc1c685e48923) (w 0x1214253470f8bba 0x129e37882ee890b 0x41a388c24903a9 0xfcc2154497892e)) (q (w 0x1c5607585d68e27 0x143a262c4c503d9 0x1c5e271850f8a22 0x12f225cc4ed0971) (w 0x93c2a744bd8a22 0x2dc0c447198492 0x1c1e38386fc8e37 0xbb238ec29b04ed)))) (q (q (q (w 0x16a238fc283099a 0xa94253472180ba 0x5b405087048e47 0xe3421547258802) (w 0xe4c0b5842c8e4f 0x1ca612182e48727 0xf52395c4cd05c9 0x9f2396c4430a6e)) (q (w 0x11c420c472f8346 0x1cce0dc82828e63 0x1b5239ac3ab0885 0xf5a03ec07d00fe) (w 0x105a39bc4430a6e 0x116420c446d88da 0x13be29784ee88b3 0xb142254739885a))) (q (q (w 0x1cf60d782748e77 0x42a39fc4e709fd 0xdbc20d474182e2 0x12fe39f84be8e87) (w 0xed61da83b70da9 0x1e21dbc3f50641 0x514085473f801e 0x1d1e0c887458296)) (q (w 0x1d2615a825b0601 0x13f239bc41f0e6d 0xb0c17f44fd8a22 0xe34216474b84ae) (w 0x13c628884f08e9b 0x146a288c3590835 0x107c209842f0a5e 0xfbc28b451b87f2)))))) (q (q (q (q (q (w 0x14be0dc84130506 0x101434a86af0825 0x1cee22f873a8d5f 0x18ea3a7c39d0871) (w 0x11223a8c64d0372 0x1d4e0c881318262 0x23aac2110601 0xcc03e447d88fa)) (q (w 0x22e04f808b011a 0x1d5e1a8834b0ccd 0xc7a3acc1b90645 0xc0c190475b8606) (w 0x1d7e20781b90ebb 0x1a22357c3f90d5d 0x153a3b0c55b027a 0x13ea3b1c63b027a))) (q (q (w 0xac413b44fb8a3a 0x1d9609781908a3b 0x1d9e03c800f0009 0x47406f47698bde) (w 0xb8436f87688ed7 0x5cc085476982b2 0x5e608481788edb 0x1d9a098c1310ed9)) (q (w 0x1cc43b480c70c4a 0x159c0ae86008c4b 0x5640ab857a8ecf 0xa323b3c7670af7) (w 0x1cc43b347698366 0x102436c46258c4a 0x73e0d081ce8db3 0x7321e5c3890795)))) (q (q (q (w 0x67c0d841cd8342 0xe261c483cc8363 0xe6a1c3c3870749 0x32c06d439b8702) (w 0x6a60cb81a881b7 0xee21d2c3830775 0xccc3af43b98706 0xeee20786928667)) (q (w 0x1a521e6c4050a35 0x7f4352451b881a 0x1a9615287248d27 0x4c2297c40f0a5d) (w 0xe0c1da41318306 0xed623d80008307 0x32000c4750001 0x124c083400d8902))) (q (q (w 0x41e24a810688eb 0x7b208bc49d022d 0x130c0f6447b8982 0x124e26381ec8903) (w 0x89a0f6c4c903d9 0x135414842278996 0x127626c8290892b 0xfda148c4d70521)) (q (w 0x14e411343f78a26 0x125629c8494844f 0xfda006c52d0019 0x139c24e43f78a5a) (w 0x1236259848c893b 0x45a243c4b3090d 0x149423a41178966 0x11ee292847a88eb))))) (q (q (q (q (w 0x41a000c5270001 0x149c24041078a4e 0x123e28a848e8903 0xed2259c5150969) (w 0x136c24943b589b6 0x12ae25884aa8927 0x12258c61d0009 0x67c00241f783ee)) (q (w 0x12d62dd8004833f 0x120cac1950009 0x7c400241a18342 0x7f60fe800483e3) (w 0x12260c5d50009 0x182400244c38c2a 0x13263148004898f 0x12265c62d0009))) (q (q (w 0x183400244d58c42 0x136630c800489af 0x1226dc56b0009 0x17bc00244e78c22) (w 0x14562a680048a27 0x802002c58b0009 0x7cc34940038006 0x88e20682228403)) (q (w 0x1b72292c33d0a5d 0x1d32293c6810006 0x48421d452d87fe 0x9e2297c3870243) (w 0x6e42fc45398346 0x6ec23b454d8be2 0x9c6142828304e2 0x15ae2ff83ab0bf1)))) (q (q (q (w 0x162e2ff83430bed 0x16ee19883430ce5 0x17da297c52f086d 0x14ba2eac3fb07fa) (w 0x17da10ac275042a 0x6422f7c5f10692 0x50c0c841318262 0x632304c18d0eda)) (q (w 0x9240ee41318262 0x5240a1810a8c1b 0x8fc12381ec8c23 0x1a043088558848f) (w 0x186614f82e88c2b 0x149a0e1c1c303c9 0x10e421d82190556 0x6ae15b81aa8433))) (q (q (w 0xc7230ec4550895 0x111a310c3030756 0xc242e1462982f6 0xc1a316c0cb019a) (w 0x184c3138693871a 0x5ba392c197033a 0x115421c416f895a 0x11ec281839a895b)) (q (w 0x71414443818702 0xe6e278851e838b 0x110a23dc303060d 0x1a2a1c2c3850706) (w 0x1a42281c45508d2 0x140e281868908ba 0x10b23a6c4070eb9 0x1bec3aec3990222))))))) (q (q (q (q (q (q (w 0xc261475f8732 0x1dc638485208edf 0x147a283c5070771 0x14241dc477389fa) (w 0x192c00184d68eeb 0x1bc637881dc8eef 0xbba3bcc1c70519 0x117422546f38de6)) (q (w 0x1df622e84488ef7 0xc1a3bfc2b70a4d 0xe5c102842b09de 0x59c0c5420587fe) (w 0x9e410981b08f03 0x107c382421384ee 0x1e16001819e8f07 0xb5631582d50b49))) (q (q (w 0x10622d2c22904cd 0x72c146478788de 0x1bc637882e48f13 0x10aa3c5c71705d5) (w 0x1ae4221478d8842 0x107c22146b985d2 0x1e461e184488f1f 0x1e4e1d082b7086d)) (q (w 0xc1a20ac4570829 0xe5e1ff81a5072e 0x87610f821d0639 0x754303479585da) (w 0x104a3cbc199032e 0x1c1427083ed0dc2 0xc9c195479985d2 0x1e6e2728520864f)))) (q (q (q (w 0x10723cec1ad04f1 0xbb23cfc37508de 0xbfa3d0c0ab0496 0x107c35347a384a2) (w 0x107c39646a78756 0x1062396c40b0756 0xcf4209446388c6 0x1e9e1ce84368f4b)) (q (w 0x1df23d4c0c700f1 0xea422647ab877a 0x1ea400784c08f5b 0x1ec624281548f5f) (w 0x1bd23d9c45b0831 0x1cfc26047b58372 0x1ee6196841a8f6f 0x1dc13c81e10835))) (q (q (w 0x5b412786f883c3 0x17a42f28401083e 0x11bc2f585850a8e 0x1ecc05f80c508ca) (w 0xa942f447bb813a 0x2fc23287bb0b0a 0x1ef61f982848f77 0x133617484cd0509)) (q (w 0x1ebc2ed87bb0831 0x119420c47bb8f6e 0xe023e0c5e90f7f 0xc2c183879501ae) (w 0x148427684f709ca 0xc0c20985190a2e 0x17642ee85df0812 0x174c3bc81ad06be))))) (q (q (q (q (w 0x68c1e7832d07fa 0x6cc14685d88f87 0x12ec20981d50812 0x92c17684e10dc2) (w 0x13040d187c30bae 0xa8c152829f04ea 0xcb41fe809d0536 0x177c36285ea8547)) (q (w 0x1b842098407080a 0x1f0e1fe82e909c2 0x3142a3832d0546 0xa8e04e80bf0b0a) (w 0x17ac14683250891 0x101c20285d90bbe 0x138437084130812 0xa8c2f2824f05da))) (q (q (w 0xff40628547065a 0x5b43cc42a3813a 0xbb2192c3fd054a 0x93c3ccc4130f36) (w 0x11a42f585e5080a 0xcb419285e908aa 0x161404e82a307fa 0xa8e0628547017e)) (q (w 0x1f162ee83430bc9 0x1db40c583db0959 0x5521edc4490786 0x9e406784ad809e) (w 0x175c2ee81ad062e 0xe2c2ef833d0662 0x1a742248433077a 0xc9427484df090a)))) (q (q (q (w 0x17a4152816d05d2 0xc5e1fe85e307b6 0x7a21edc41f0d49 0x1bc26087c78026) (w 0x3cc260406f84f2 0x6b42ee83310bbe 0x3bc3b6406f80de 0x1f262f1843b0982)) (q (w 0xc4421c817301bd 0x175c1a485dd073a 0x1f2414d87c300de 0xc5c2f583db0bd2) (w 0x27405f85850546 0x175a18bc0b30b42 0x1122037c06f069e 0x177c2f5828d0652))) (q (q (w 0x102420384050bb2 0x1384370806f0826 0x93c1fe809d05da 0x3142a383170bca) (w 0x120c29d43178546 0xa940b68695083e 0x1eec18b85e68653 0xc5e3d785db0f6e)) (q (w 0x1e622ecc79b0825 0x1794202824f00de 0x27422a84690bd6 0xc9234ac0c50a8e) (w 0x17aa037c09d00de 0x1bc2f2845d07b6 0xa8c18b86950bd2 0x2fc05985850b42)))))) (q (q (q (q (q (w 0x1edc3dd85e707fa 0x4c2037c7af0bb6 0x1154224413188aa 0xc5e1a784128547) (w 0x1e6234ac4690e8d 0x106a3ccc34f0492 0x118420c47af86ba 0x1d4e3a987408f6f)) (q (w 0x7323ddc0bf00e9 0x1f0e146828b0462 0x1f2600f80b100f1 0x1f2e1d681b70639) (w 0x13323c5c78b07ad 0x17423e6c70507e6 0x117436b406f80de 0x1f4638084328f9f))) (q (q (w 0x10f23e9c3a30879 0x1e6c17247d58236 0x10243ebc4130f37 0xede1db83ba8fb3) (w 0x104c28b83ef09ee 0x6e419e840907f2 0x1f7628b84128fb7 0xf7a3efc359061d)) (q (w 0x184438547e18472 0x179c0ad85d08fc7 0x1bc2b287b30fcb 0x1bc3f285648fcf) (w 0xc9e1ac83268fcb 0xeac3f4c5110bbd 0x1064387846f0bca 0x1f9420f86b90d46)))) (q (q (q (w 0x1c3a3f5c7e70bd6 0x102c2ef84190a22 0x107c3f286a30fd6 0x1792351c7e70bd6) (w 0x177c1d587eb8f0e 0x1ae42ee83a9064e 0x107c35183e507fe 0x1f043f287e70bd6)) (q (w 0x54c2e846a38fca 0xffc1c6852d061a 0x106423285e9083e 0xc363f287e70bd6) (w 0xbb426f84ed0d3a 0x1f9419687eb0492 0x1f0620c87e48d73 0x9c402d805f08f9))) (q (q (w 0x62a02dc4c503da 0x88c113405f8236 0x23c1f783b1036a 0x89e0d182748447) (w 0x1ae6351829b0d72 0x106a361c6c30639 0x1cd235cc7e50d72 0x23c2ef87358816)) (q (w 0xbb420d84dd06b2 0x17a42f2841f0492 0x177420c846508de 0x1f9c2f587e50d72) (w 0xc0c1ff86928d73 0x36c24784c48d27 0x1d743ca800b02a6 0x139418483070a5a))))) (q (q (q (q (w 0x14fc276869d09f6 0xeac221853b0a7a 0xffc181872d0816 0xd8c2ee870f0bbe) (w 0xa8420d832d06de 0x17a42f2841f053a 0x175c3e0846508de 0x17842e986a30d72)) (q (w 0x2e3f287e70bd6 0x23c39a86bd0bbd 0x107c171842b0a52 0x1cd429b83d281b7) (w 0xd8c2ef81538756 0x107c06d841b065a 0x12140aa85d081b7 0x1d74088810f0a6a))) (q (q (w 0xffc28783d9027e 0x4fe0b585d08223 0x4fc36a816902c1 0x12a408885310a5a) (w 0xec41d98481093e 0x17842ee841f0b6a 0x89c18641118ba6 0xf4c28684ed0d3a)) (q (w 0xa6c14e82a10222 0x175c12483450d42 0x177438783ff01b6 0x2c03480ab0822) (w 0x11bc2f2806f0aca 0x1f9423285e9083e 0x772034c7e70bd6 0x106c1b785d7044e)))) (q (q (q (w 0x1394172829b0f72 0x1cd429e853f0976 0x1594005806b0fd2 0x11942f4841f00de) (w 0x1f9423785e500d2 0x175a035c7e70bd6 0x179403582490e86 0x1f8c03487e508de)) (q (w 0x2ac2a380a70b0a 0x159400580a30b42 0x622005c5e300de 0x9d2034c0b70c22) (w 0x1cc42f3406b835a 0x44625b81da81b7 0x182209fc26307c5 0x56c06d40c98192))) (q (q (w 0x176c03785650ba2 0x9bc266400b8016 0xe6c209406f853a 0x184c1a1872501b7) (w 0xb8e1d4832682c3 0x1c32186c3c30899 0xd3c3884327814a 0xcaa1cdc1970332)) (q (w 0x1dc40ec41c18382 0x47e08f80de83b3 0xf061e082d70899 0x1bfa247c2bb0879) (w 0xa3224fc19d032e 0x1c2118c28b0462 0x18942e944a9804e 0x184c1ff87248a6f)))))))) (q (q (q (q (q (q (q (w 0x1596055870c8a8f 0xba22c2c0570db5 0x28c17445a1813a 0x176e125854a8baf) (w 0x10fa2eec1c903d1 0x31c17e443f8eaa 0x5b42c445df88d6 0x53c1f145e180ae)) (q (w 0x17a60d6827c8bcb 0x182630d80030329 0x65c0cc81d90825 0x8ac116844c83b3) (w 0x1ae610682748d47 0x1ae205ac0b505bd 0x151c31342df841e 0x127e201849e8a8f))) (q (q (w 0xce434dc69b0f2d 0x66c30382490776 0x1e5c25f831c8db7 0x6740cc83ab0672) (w 0xd9420d44bf8c0e 0x1c3e02b82768dff 0x652388c0230329 0x3ac2e947258ef2)) (q (w 0xd543aac6170e5b 0xa4c13a475d867a 0x182611886090516 0xc941e680a105a9) (w 0xadc307862702da 0x9d42c4829b055e 0x9e402b828b0bda 0x188c3ae82d58c12)))) (q (q (q (w 0x182639286070836 0x17b40ac87110ba5 0x1dc600781948e4b 0x47e189811f061d) (w 0x8e412581eb0c0d 0x274062854b05da 0xfbc26e872500f2 0x66c0cc860f0502)) (q (w 0x1826304860b0812 0x1c4429b47258f52 0x1e2304c7250c12 0x106c3114711804a) (w 0x129c3cb46098c12 0x27417c860f0492 0xc82253c29b0c0e 0x75c25b872589ee))) (q (q (w 0x5400f854b049a 0x66420784a700f2 0x65e303819d032e 0x182a0ebc0130519) (w 0x65413a81d7032e 0x187c30b8419065a 0x18241b4851106de 0x182419682d4832f)) (q (w 0x17b2126c1970c46 0xa0216ac5d302b2 0x104c28b84a787de 0x6642f683fd096f) (w 0x182419684090336 0x93430581970c46 0x9362288418832f 0x13b42e9849f0bd9))))) (q (q (q (q (w 0x188436d84f90da6 0x103419686130332 0x65c20d87b30c56 0x92434d8280893f) (w 0x127c30b83630c0e 0xcb43d9862b081a 0x127e0cd81990836 0x10241fd8343096d)) (q (w 0x66c0cc849f0c46 0x1cb224fc1970c26 0xfbc28b84130696 0x66c0cc86170502) (w 0x129a25bc3fb0812 0x1f74204819b0332 0x10241fd84b70662 0x115e22b8418896f))) (q (q (w 0x189c1ff841f07ed 0x1bf4267841908c2 0x66c0cc84570c56 0x185a230c40f033a) (w 0x12dc31184610f5e 0x65c309849f0c3e 0xa34009819488c3 0x1d52230c4610c16)) (q (w 0x104a24fc3310696 0x92425f44b78ee6 0x1184398860e897f 0x183c0168536899f) (w 0x31c307453788c2 0x5403c454b88c2 0x182c39d862a8ba7 0x76234dc409080a)))) (q (q (q (w 0x188c1fd854b0ba6 0xcb40cb8613099e 0x14dc3d441978c12 0x181a0ecc4610c1e) (w 0x183c34d81d9032e 0x65e267862308c2 0x1e20ecc2b104e9 0x1c8c1cd44618ee2)) (q (w 0x2fc30785890492 0x181c230809d018e 0x183a230c197035a 0x11c4315840b097e) (w 0x144420c87b30c2e 0x12fe0cb81ad0c0e 0x118625f84610c45 0x1cec303839b0c1d))) (q (q (w 0x185c27986b70e12 0x101c2a3860b0c56 0x5841a18409080a 0x17842f641618c26) (w 0x14b4215829b04ee 0xe6e1c683ff07da 0xc8430b80f30329 0x676196819d0332)) (q (w 0x12fe0cd81990501 0x13dc298839b0339 0xcb42a384eb09e2 0x10a40b086230836) (w 0x586230861307fe 0x6520cec3770835 0x314017439b81d2 0x1dc03a800f03be)))))) (q (q (q (q (q (w 0x188c1cd82d4805f 0x5860b0861f0f0e 0x1e5c06285db0c1d 0x71c03c87a90c0e) (w 0x182c1468195001e 0x14841f78709097e 0xff420284130a2e 0x17c21c41958bda)) (q (w 0x4cc3b6810b00bf 0x65431582a308aa 0x6560b086270c36 0x189c0ca87bf0c45) (w 0x127c309416182c2 0x188c3ae8607035a 0x58419681970836 0x656016807882c3))) (q (q (w 0xc1a0cbc1410911 0x36e1fd838d01b6 0x136a0efc3390f95 0xa16ac5770006) (w 0x19ca1cdc25104b6 0x1b9a230c33d069e 0xbb2244c41f02da 0x63224fc24b014a)) (q (w 0x1bca25fc45f0ea6 0x6e419044cf8492 0xc22190c0cd081e 0x13bc21544f3871a) (w 0x14de2e1838d0c5a 0xa122a3c3ab063d 0xdd42e4454b8d92 0xc7c19083ab0b7a)))) (q (q (q (w 0xc822c4c32d019a 0xc842de44b7896e 0xdd61ae83750b8a 0x106a2e9c0b30319) (w 0xffc29b45db86e2 0x116c2e745e18b86 0x182606685468c0f 0x18b2307c0a70b05)) (q (w 0x622309c5c3071a 0x5b42c1461b8166 0x32c027805702aa 0x9da30fc5b70802) (w 0x100430f869d0dda 0x1c2313c4a30b6e 0xcf425b469b8046 0x5b43dd8582896f))) (q (q (w 0x16dc251861f0c4e 0x18b41c685c88947 0xcb41b883770b86 0x106c313c5b70802) (w 0x13b42db81570b6a 0x16dc20086128d93 0x1b240ad85ca8c27 0x128e25185630b6e)) (q (w 0x173a364c41b0b95 0x1bb620f86e78f66 0x5642da80e90969 0x1c8e2e584b58b6e) (w 0xdd2251c4a30dda 0x1d21bac415065a 0x1624303441580ae 0x1782303c3630b8a))))) (q (q (q (q (w 0x187c2e7841f0e3a 0x184c27a848508b6 0x16f419085c506b2 0x13e420c841b0c0e) (w 0x13d625a85cb0946 0x1ebc2e285890835 0x13d42e483750b9e 0x12d42e584a309f2)) (q (w 0xc843d785c486eb 0x128c27c879f0b7a 0x1b2227ac4b50b96 0x55c2da4589896a) (w 0x16dc19085c506ca 0x171430486e68643 0x162419085bd06c6 0xdd42b184f50b92))) (q (q (w 0x12d42e584a309f2 0xdd60ab85b68643 0xc86190832d0b11 0x16d42e381970dc9) (w 0xe1a251c5b702b2 0x1732091c21b0246 0x64210dc3210f7e 0xf0c3b64387818a)) (q (w 0x12d611583008787 0x8ac135806b0a5d 0x177c18087470d72 0xac42e380c70192) (w 0x1626155827489eb 0x7ac11481cf0006 0xb40d6837303d2 0x171c18c84b70b7a)))) (q (q (q (w 0xff419085cd04fe 0x56c2b181590b6a 0xc662db821b0b96 0xc6425b81ab0b79) (w 0xc842e680eb0b8a 0x172c0ac85b507fa 0x13d218cc5b70436 0xa8c2e744b788d6)) (q (w 0x33418f86090752 0x13d407585c489eb 0xd0c209851709ee 0x16d41fe83190b86) (w 0xc842e685b702b2 0xe0227ac21b0b96 0x1e54174820b053e 0x13dc272862d0616))) (q (q (w 0x146428b852109da 0x3ac2e283310826 0x2742c183190b86 0x172423486950946) (w 0x158c25b85c109ea 0xff40ac815b0b6a 0xc842e6821b0b96 0x41406680cb0b8e)) (q (w 0x172a082c5b70b72 0x10342e784090f66 0x183c3814105820a 0x76414d82bb0b82) (w 0xc2c2e681a304ea 0x13fc27684e50c4e 0xeac205831f09f2 0x171420187b30b9e))))))) (q (q (q (q (q (q (w 0xdec1b285c30b7a 0x16d43dc841b06e2 0x16dc06680cb06ea 0x151a065c7870b92) (w 0x184c1ac85c50816 0x128425284f709e2 0xcb43c385c9019a 0xdc4017828c819b)) (q (w 0x9e413b829b0a6e 0x173c20f80cd0c3e 0x1efc2e684010f66 0x1e1c2e485b7065a) (w 0x32c2b181050b7e 0x104a017c7230836 0xad421f40cb87fa 0x4162ec82e6819b))) (q (q (w 0x15a2105c0c70601 0xcc43a6416182c2 0x80615582008437 0x122218cc32f0c41) (w 0x81c10243218802 0x32623580c8840b 0x36a1bac0bf097d 0x43c3af40db8686)) (q (w 0xd0e206854a821f 0x1e3a18cc40b0631 0xffc087443f881a 0xca62008328821f) (w 0x242111c23d0445 0xe343e840918246 0x103c33a41238492 0x6e418e423d8812)))) (q (q (q (w 0x1c2439781d4863b 0x19943b744898a42 0x6941c783068943 0x1ea0d2c3f507d6) (w 0x92c082438f818e 0x129605087988947 0x14b2091c3ff0245 0x2a42c044b78df6)) (q (w 0x2942a144bf8a8a 0x18ea25fc4bf0142 0xbf227ac24f0496 0x1aec39a44b5896a) (w 0x14b6212844289ff 0x81e176820705d1 0x22a03ec02f00f9 0xbc0c1408b805e))) (q (q (w 0x601780008307 0x11da23ec02f08f9 0xbc1da4477805e 0x12660178498876b) (w 0x125a24dc02f0935 0xbc23a4497805e 0x41e017810688eb 0x1b52138c02f04e1)) (q (w 0xbc02d4537805e 0x16e1da8498805f 0x139a2a3c24907ad 0xa8a2a5c6590006) (w 0x1d9c00543c38786 0x600080648ac7 0x1112032c0e30215 0xdc420b4445883e))))) (q (q (q (q (w 0x160e22d84488ad3 0x17f22dac05700e1 0x107c21545b782ae 0x15c0d8827c8b73) (w 0x1a8414d82a50b2e 0x12841ff838d083e 0x7d60fd81f503fe 0x2a2dec1590d01)) (q (w 0x31403c45bf8c4a 0xede0dc83b68b83 0x3d22e1c01f0961 0x3d2080c00f0202) (w 0x13dc1db45c583ae 0x126c28445c787de 0xebe1d785368a13 0xc722e4c41f0859))) (q (q (w 0x13fc26e83f109ee 0x102c124833905da 0x92423f44ff8756 0x92418281f488ff) (w 0x9240a941f58c72 0x19c420d832d0c72 0x1d6a2e5c38d083e 0x165a2e6c52909ee)) (q (w 0x10ac14d82a50e1e 0x106c1ff832d0b9a 0xeac1c6840b083e 0x116c342846f0cfa) (w 0xfd418e45978ce2 0x14f426884fb0776 0x1a122e6c40b087e 0x7d432c45cf8f66)))) (q (q (q (w 0x173c1b183650b7e 0x199420c84650d06 0x106c1ae867d06b2 0xd762db857683eb) (w 0x106c1b285e303ea 0xd8e3c3867c83eb 0xdc41bd85cb0cc9 0x196422d86850836)) (q (w 0x15de232868308e2 0x4f403c85c30aa9 0x7ec16e87370166 0x15dc2f1840b03fe) (w 0x19941b786390492 0xeac23886590b2e 0x19c41b1845b0d0a 0x1064232868303ea))) (q (q (w 0x192c145841b065a 0x19941b786390b9a 0x196420d832d0b2e 0xeac232868308e2) (w 0x1064338845b0d0a 0x178c1ae81f506c6 0x7d41b184190aee 0x7ee12482e483eb)) (q (w 0x7fe18384b903a9 0x9d413c80570579 0x102c377873485bb 0xfd427d831c860f) (w 0x102c39a83070a7a 0x13ca18ec1b90756 0xd76200830301aa 0xd8e21181690859)))))) (q (q (q (q (q (w 0x1cd2211c3b3092d 0xfc418f44b9883e 0x76a279c3ab0e6a 0x7d42de41db8036) (w 0x178c07484b083eb 0xc7a0fac5fd03ea 0x2fc20a44b18256 0x63e09a818e882b)) (q (w 0x111a2aac4270c51 0xcaa213c42702c6 0x4dc24b43bd877a 0x8dc227413b8276) (w 0x11ac33042378136 0x119c2ff449788aa 0xd5c18745778bea 0x16de1d180de8b2f))) (q (q (w 0x11e2085c1f50215 0x7d40bb447983ea 0xe9e0fa83a682ef 0x1db22dec1f50e81) (w 0x7d430845c383ea 0xe0fa80028b97 0x1a522e6c1f50e89 0x7d409845cf83ea)) (q (w 0x17660fa87468263 0x322034c1f500d1 0x7d41ba40c983ea 0x65e0fa819686eb) (w 0x1e121cdc1f50735 0x7d41e145e183ea 0x1960fa80648787 0x7d605f80c70b21)))) (q (q (q (w 0x144a0b7c47502dd 0xe7c18844758006 0x62206ec36d01ba 0x65c36b45e3832e) (w 0x181e22a85a30bfb 0x11540cbc1970321 0x182405986cc8c13 0x184618183088c1f)) (q (w 0x4fa1d1c3a30871 0x3ac2a6413f86f2 0x112411982da8c27 0xc002461f8896) (w 0x98c1bc83e08c43 0x38c075810087c3 0x16f2313c18900e2 0x18a60c681910282))) (q (q (w 0x5ba316c71707ad 0x105a08ac12b022a 0xb8c2fc416f86ca 0xf7a171c7350886) (w 0x3040c443df878a 0xc0405a82fa8c73 0x10dc0f781f30422 0xe340ff40b58a5e)) (q (w 0x6f438f41ff8492 0x116c33c41bd847e 0x133605184cc847f 0x18a2325c1750b0d) (w 0xad423a40c38186 0x8a40e742b58552 0xc62314c1e903d6 0xfb438243198372))))) (q (q (q (q (w 0x92439583ba8cb3 0xeec1f886c28ccb 0xeee1d5831d0372 0xeea1f8c14d0311) (w 0x1c5c17643bb881a 0x23c279467187a6 0x19f620684f389ee 0x112a340c07f0929)) (q (w 0x2a341c4490466 0x172c0c8468582ae 0x4cc1e54695816e 0xc3c2db83128d73) (w 0x1aee0ac800a8b6f 0xa8a361c7570f89 0xd2c2e843c7878e 0xd442e846c98bee))) (q (q (w 0x4d407c46cd8bfe 0x2cc3b240f98312 0x23401a808a8dab 0x22e1e385c2806b) (w 0x198a1e3c003098d 0x702372c667066e 0xcd430841c1877e 0xc461ab8310877f)) (q (w 0x14ba1e5c3cb0891 0x1a0c1e546118422 0x184630884368dcf 0xeba376c0bd00e1) (w 0x4bc08043ad875a 0x4be206852c8203 0x1e3a0d2c3450349 0xfe42dc43af880a)))) (q (q (q (w 0x7061af81c08a5b 0x111218bc3f9062d 0x584000435f8816 0xe4e20083928003) (w 0x1b421aec32f06b9 0xffc393444588ba 0x1bbe20785c68b73 0x13ca37dc4690449)) (q (w 0xe0c1d644f38816 0xc7619c831c875b 0x178a38bc3390775 0x2cc31345e3815e) (w 0x32e20280ca8c4f 0x19b2266c05d0999 0xe9238ec64106de 0x1dac18843a58a12))) (q (q (w 0x7260e481a08623 0xcc62fb83310bf1 0x1b9218dc31b0501 0xcdc2fc45098b76) (w 0xcdc31a45bb8bfe 0x18b417646e58c76 0x1c8e04586b08c5b 0x10da393c7bf0ac5)) (q (w 0xadc16a41218242 0x12a395c6830556 0xfe01f809b0456 0x1c9a025c2ab0efd) (w 0x85421b472781d6 0x9bc2128290842b 0x9bc0d284c48523 0xfbc111828504e2))))))))) (q (q (q (q (q (q (q (q (w 0x1cb6158806a834b 0x141a2f0c1af0bc1 0xa0c1a182710442 0x4ac34b4507881a) (w 0x10342838343050a 0x6640cd86fc8a0f 0xfbc04785068333 0x7bc0f982da8337)) (q (w 0x141e15b847483df 0x141a37ec1210215 0xaac30f45078556 0x1d0613782848e5f) (w 0xf641eb83950845 0x4ee262813b048a 0x91623b806304e1 0x1aea1cac10d08f1))) (q (q (w 0xa7c340442381d6 0x1c8a23bc26f084a 0x16fa340c4550e56 0x108c32e472381d6) (w 0x1c8c2fa44238e46 0xec02344238846 0x1cae0cf81d8808f 0x80412f87458006)) (q (w 0xac43678301096a 0x1b3e063846788ce 0x170a24dc49b0ee9 0x1b7421d874781de) (w 0x10d40c083de8e9b 0xcc08b47538b86 0x187c155852e8067 0x86208bc61d03de)))) (q (q (q (w 0x22e04581ef8d06 0x15e23aac0e30dcd 0x1e442e1475782b6 0x1aec112c2250ebb) (w 0x10d43f082e68ebf 0x1bbc31e42e78536 0xf7412984dd065a 0x10d41e2875305ce)) (q (w 0x1d342e685c30096 0x5d42cd80a10b9e 0x62a173c5b10cea 0xb9e17383c58b9a) (w 0x170a21ac0b30b9d 0xe74188474d81e2 0x62c0a584788623 0x92c31a414b8e9a))) (q (q (w 0xb6404d47538aa6 0xfe01e803f012a 0x9fc3ae872f0d61 0xb3c18642d985c2) (w 0xf040b984750216 0x1ac41558474861b 0x17fc3c983c1061a 0x170c2e683de861b)) (q (w 0xce09c803287bf 0x152a072c0e509cd 0x1bf209cc2ab056e 0x1aec2fa472f81c6) (w 0x1ac407285c28ebb 0x3963ae86610272 0x1a6209cc6830cc1 0x17840ec46b1818e))))) (q (q (q (q (w 0x177e15885df0582 0x2d23b3c19f04e9 0x31c25a40b58562 0x1ac42ef86108ed7) (w 0xac439745df8562 0x118623086e48d63 0x15d2372c14d0321 0xc3416c476d8d9e)) (q (w 0xc3606285ce85b3 0x15d23b7c0c50ab9 0x18123b8c595014e 0xb661e786bb05b2) (w 0x6423b9c09d0b9d 0x1dd605986fd028a 0x14dc1c580d10065 0x9040b384370c32))) (q (q (w 0x2fc2a4818b0b0e 0x173c1868127028a 0xe142d185550dfa 0xba414d82ed040e) (w 0x158c174829b0eea 0xb640cc86bb0ee6 0x14841f7808f09ca 0xd2c20985230a2e)) (q (w 0x102420883fb0016 0xcc35d85f68067 0xf7c23a40338eba 0x153400d86f281a3) (w 0x2742a4833f0be2 0x173c18685f904a6 0x8e42b1831108ea 0x1aec1ce841101a2)))) (q (q (q (w 0xaac14d874f0016 0x1d7401987a7056e 0x170c1e4844c8067 0x15242e5838681a3) (w 0x1b5427285a3064e 0x17fc20985c30a42 0x1b0c20885d50ac6 0x49e01984090d76)) (q (w 0x10ea0ccc6bb0c09 0x2740c642d9824e 0x148427282e90623 0xd2e20485d50826) (w 0xf262af80a90a81 0x1b0c16c829b0695 0x1122093c033024e 0x1814090810b0266))) (q (q (w 0x34423a41218d76 0x11d4119844881a3 0xadc35d860501a2 0x187a068c1210556) (w 0x5742b3818d0166 0x1aec21d82ab04fe 0x3460cc80d10016 0x158406287110b4d)) (q (w 0xe1a090c5a90a8a 0x3c42b5415d8286 0x1524127813d0c5a 0x17fc36685c302ba) (w 0x2c20886bb0ac6 0x170c0ae85488333 0x1aec2b1864b0152 0xcc06884110332)))))) (q (q (q (q (q (w 0xc741f9871682bb 0x17e41d184788333 0xe2c18742d989fe 0x15ac1ec835b063b) (w 0x4f4271862d0a1e 0x3142a4870d049e 0xb642f881ad031a 0x2c2b185ff06a2)) (q (w 0x49c01984110d76 0x574188815d01a2 0x24424740338eba 0x5d415d8057017e) (w 0x9c403082448123 0x49e3a6806881a3 0x2a42a485a30bf2 0x13dc18c815d8142))) (q (q (w 0xcc22a86050a2e 0x7c038424585c2 0x640d3860c84e3 0x1154048859e85b3) (w 0x110c09583b88697 0x4ea1d1c3f30d2e 0xca09dc55501a2 0x104a226c2e108d2)) (q (w 0x17dc2c38799048a 0x10242ff80910baa 0x1baa122c44d0d76 0x1c342a485a7818a) (w 0x19f4272815d0c1b 0x161c20985170a42 0x17fc30285d50be2 0x102422a80910d76)))) (q (q (q (w 0x91422682e10066 0x144a0aec4110ac6 0x17e435d824581e6 0x181422685ff0332) (w 0x1aec170803308aa 0x6cc1ad832a8c3f 0x110c14085f90752 0x104c1f383eb0e6a)) (q (w 0x13841f7808f0dc2 0x144a34bc40909ba 0x1a5c306809d0e22 0x1154302861f0be2) (w 0x1aec0ae844d0bfe 0x10442b182e10066 0xcc1a885fe8067 0xce35d800b089a))) (q (q (w 0x16ca0aec4690ebd 0x91a1a8c59f0142 0x91e17682e9053e 0x1dba226c1170d15) (w 0x11341278197022e 0x1572226c2e10bfa 0x170c0c4460d8b82 0x1a5e0a683868c3f)) (q (w 0x1c34075867d0aa5 0x1b0e29084e50a2e 0x187a366c09d032d 0xfe0a68027007e) (w 0x28405485af0aae 0x187e04e82e10b32 0x1bae075867d0b59 0x3ac279803f0aa5))))) (q (q (q (q (w 0x9fc05080a90dd6 0x1bae04e844105c2 0x1bb22c0c70f0b01 0x1bb62a7858d004e) (w 0x170a2f2c4690bc9 0x1352073c61b01ce 0x1b3230dc0570d36 0x4c430f46f388d2)) (q (w 0x171c28b461f813a 0x1652387c0eb0ce6 0x167c38bc19901d6 0x154a3afc1310e9f) (w 0x27405280eb07e2 0x3ac31385ac8edf 0xb41b981ea8c4f 0xb43564773835a))) (q (q (w 0x1a6c26347758b1a 0x16043ba80570bd2 0x163411c87728b03 0x1a6e14d82bb05ca) (w 0x9742c482550c41 0x16342a181ad0ee6 0x1dcc07484c68a87 0xfc28a47758472)) (q (w 0x19c13f812101d2 0xb8405080a90262 0x17a43764121813a 0x1604052854300ae) (w 0x48604e81210d36 0x168c2ff84690bf9 0x3ac2e387528a2b 0xa022a1c1d1061a)))) (q (q (q (w 0xc41d1800d03a6 0xedc0d380d900aa 0x1414068804d0a06 0x9c062814d0d2e) (w 0x19ec2ab8481098a 0x10a42a186670bfe 0x13dc1f7806702c2 0x92c11d8239011e)) (q (w 0x104c28b8519053e 0x3620480330baa 0x145c2a180910b31 0x102401985d50826) (w 0x31422a803e8063 0x150c2ab85af0bfa 0x3412582e104fe 0xbb417482070062))) (q (q (w 0x1e6428b852109ca 0xcc20485d50826 0xc60488586801b 0x34600686f30065) (w 0x166436687170695 0x3406880a10122 0x3ac2d640d98066 0x154a0e9c5b30332)) (q (w 0x9fc075803f0dde 0x4c40e9813105c2 0x27413f861f007f 0xcc2ea84130a2e) (w 0x21c06880d90812 0x187a043c00d0152 0x21c30780910e9e 0xcc13f80d901a2))))))) (q (q (q (q (q (q (w 0xff423a400d801a 0xa6c15582b7020a 0xf7411c822d0f4e 0xdb4234814f0bca) (w 0xcc2048087873a 0x1c3c209400d801a 0x10242ff80d187fa 0x137430984a681b3)) (q (w 0x9241f583fd05da 0xcc20480d90f32 0x1522006c00d03a2 0x28405280ad0952) (w 0x53407340d9813a 0x192c2f1858681cf 0x17e407385490152 0x168c30386050332))) (q (q (w 0x32073c0d90a2a 0x3620e9c0330de6 0x1024019800d01a2 0x5d43b740d183a6) (w 0xaec02b84890372 0x104c06882490ebe 0x102405080d907fa 0x346006809d0066)) (q (w 0x274379861b0c3d 0x274054803e81b3 0x12240dc8626807f 0xfc3af805702ea) (w 0x36412482e50536 0x104c28b852109ca 0xcc204827f07fa 0x39c068800d013a)))) (q (q (q (w 0x1cba006c00d0066 0x3a426a403f88d2 0x19f438a863481a3 0x153c06286090c82) (w 0x115430640d981ee 0x170436140e7889a 0x93c06c802d01ce 0xcc13f803f01a2)) (q (w 0xa6c1768517001a 0x104c29084e505d2 0xc2068c40907fa 0xfc2fd85ff048e) (w 0xba414d806702c2 0x1754209852109ca 0x3dc0af84ab0812 0x11d2018c0670066))) (q (q (w 0x16240f482290356 0xc43b981ad06e6 0x3401985f1005a 0xbb43ba80d10063) (w 0xff4209852109ca 0x3401984090062 0x1904375858c8063 0x1bcc30480910c3e)) (q (w 0x652068c09d04fe 0x139409040d9813a 0x104c28b852101a2 0xc406c85f107fa) (w 0x360198409001a 0xc6029805108f9 0x11542b3815d0ea9 0x15e2028c0330d02))))) (q (q (q (q (w 0xa6c01f80538cfa 0x14842ba84e505d2 0x15fc06587270a2e 0x346006803300a2) (w 0x14a06cc00d0acd 0x145c04e85750b9e 0x36406580d10e4e 0x14600680510afe)) (q (w 0x14e1b981ad03cd 0x142065c4550ea9 0x89406540d182b6 0x34393803308aa) (w 0xba414d803e8197 0x1754209852109ca 0xfe0198409010e 0xac18381b300a5))) (q (q (w 0x15241f383eb0baa 0xbb438684130472 0x17c433e84dd0a2e 0x181401f85ff09fe) (w 0xcc20480cb01a2 0x1c9c06885f8807f 0x145a006c03f001a 0x56c325403f8cfa)) (q (w 0x56c1f8854880a7 0x29c04e803300a6 0x36028800d0156 0xb40d681c903d1) (w 0x14e0ad85ba80a3 0x21e2ba83370af1 0x8a40e781ab0005 0xb43b9858903d2)))) (q (q (q (w 0x118404380cb835a 0x1bea043c32d0a12 0x34601980e30b86 0x8b43d382b704d1) (w 0x11a42f2830d07ba 0xc3a06cc39d029e 0xc6c09740e78bc2 0xcf42f8412184de)) (q (w 0x14c043412f8bf2 0x344006803304fe 0x340758032801b 0x9aa019c75d001b) (w 0x1dac18082df0192 0xca029c2b1018e 0x13dc19940338b7e 0x3a427340d18a2e))) (q (q (w 0x1ac20aec033001a 0x57e0ae803308d2 0x11ac3b585df0169 0xac410a40b58562) (w 0x5760ae815f08d6 0x1e9a0afc15b0be9 0x4e407241958562 0x65a072c00d092e)) (q (w 0x1ac40724139818e 0x32a072c00d092e 0x394019419786e6 0x3661b680d881cb) (w 0x18c406c81990cb5 0x9fc2b88197001a 0x3940ae8033001a 0x656234819481b3)))))) (q (q (q (q (q (w 0x4e6019846b0271 0xfe204803f0825 0x3941fe81390af2 0x3960ae80d9032a) (w 0x65431880cb0ae1 0x21e1968087067a 0x32e00684970d61 0x32c2ff81990be1)) (q (w 0x654006808701ca 0xcc0ae819701b2 0x6642bf40d984fe 0x39406c85668273) (w 0xcc006827f010e 0x340af408782ba 0xcc04380cb01b3 0x6540cc85fe8197))) (q (q (w 0x17c2072c15b01b2 0x56c06580e50e5a 0x21e0ae808701b2 0x2d4235819700a5) (w 0x195c019827f0eda 0xce0438575001a 0xcc043815b0bf1 0xcc20884228067)) (q (w 0x53438d400d801a 0x14e20e863c8067 0x18f433a81990d0d 0x119423484290d82) (w 0x3421a82e6810f 0x45c36a86e6816b 0x2d434381990d1e 0x14c20e865d0cea)))) (q (q (q (w 0x14e006827f010e 0x14c1bf87b706f9 0x34043841880a7 0x14e2df80530ac6) (w 0x1c9c02940878296 0xb6423b813a816b 0x23c11184bb0a1e 0x137427084e307de)) (q (w 0x174c18885b105da 0x9241a6867f0c46 0x1a3c36c874d001a 0x2d4048859b0116) (w 0x1a1c2f3866900a6 0x3431e865d010e 0x2040dd8000810f 0xa7c24a870700fe))) (q (q (w 0x16c2000c26f084a 0x27405980010276 0x1034033867f0c46 0x6111808f07de) (w 0x62407c801b0c29 0xb642e181a50002 0x13b425d850f01e2 0x137427084e30922)) (q (w 0x19fc31184e909be 0x1562000c40d069a 0x28405485b1024e 0x166c124800105da) (w 0x1c9c343865d0122 0x34334860101aa 0x179c02984290d82 0x11a4043800d0c7a))))) (q (q (q (q (w 0x2b403d4001810e 0x1fe3e484d480a7 0x420c84650001 0x8a414440018b7e) (w 0x21e0b687048103 0x1b42045c3530a8d 0x804135409188e6 0x184205ac1f303f2)) (q (w 0xaa405a826300d6 0xaa417e80b905f6 0x14740418298816b 0x2d415482fd0552) (w 0xb042254083857e 0x30c02c851c816b 0x1e8a05cc5bf08d6 0x1c4439540c38586))) (q (q (w 0x170a065c0b9018e 0xc0413580cd0eca 0x32c063846b096a 0xac405c80c90d9e) (w 0x8a400181cc8173 0x32e13087448193 0x32c23382df04d5 0x82c17e84b5057e)) (q (w 0x32e063846b0562 0x30c04187490e89 0x30e23580c70196 0x32e21883e70865) (w 0xeac29e84fb0eb5 0xa42f840cd8972 0x2a419240d98a92 0x3e637784dc81cb)))) (q (q (q (w 0x632093c3ad07a5 0x2ec048413b8b7a 0x14407486288123 0x1460168373035a) (w 0x57616882cb08e9 0x47a0afc00d0be5 0x92438f411f86d2 0x6dc0ea41958372)) (q (w 0x5b40024197843a 0x6ae11481cc834b 0x1e320dbc3350199 0xacc13e41bb853a) (w 0x73615980588393 0x31c0e7c15b09b5 0xa320e9c45f0602 0x77c29b41d58342))) (q (q (w 0xcac099838883bf 0x79e0ad86dc8267 0xaf402b815709b5 0x18940f881fd0852) (w 0x82e0cf827504f2 0x82e10587bf0991 0x82e10581590db9 0x78c0f4802b04d9)) (q (w 0xaf402b81ce8057 0xac1bd86dd001a 0x1ddc0d0819f079e 0x7dc0fe83c703aa) (w 0x1d9c10584c103e2 0x143c3d683d2839f 0x32c35385310996 0xcb41b984c3071a)))))))) (q (q (q (q (q (q (q (w 0x7a411c82f105ea 0x10040b6802d03ca 0xacc264800500b2 0x67c13c81cf03b2) (w 0x82c26083c70342 0x7c40fb87670536 0xb40e6405983fa 0xd9c0f4802b04f2)) (q (w 0xf3c3b3805909b2 0x7f41e381a1033e 0x82c26081f103ee 0xdc41d3402b8a26) (w 0xe343ef84a080b3 0xfdc27c41cd8716 0x103c200841f0632 0x1ecc26541cf8606))) (q (q (w 0x7543bb84d9039e 0x144c01581fd03ee 0x7c421480590986 0x4ca0e7c3cf033e) (w 0x73c1b2816f08b6 0x5be1e781f70342 0x15a4297829b0cc9 0x152c1dd84cb08a2)) (q (w 0x136419c83cf08c6 0x7dc0ea87770dfe 0x132401581fd03e2 0x6643bb416f82de) (w 0x7f40f881f703aa 0xa6c35041cf8056 0xfcc0cf81d984ea 0x7c40fb854b0492)))) (q (q (q (w 0xfac264838d03fa 0x73c26584590056 0x5bc1e780590986 0x136202cc1f1033e) (w 0x132a02cc05901d6 0x1bfc26c8199049a 0x7dc0ea877700b2 0x16601581fd03e2)) (q (w 0x7340ec416f8b7e 0x420184c9083e 0x136409983590986 0x67c1e784cb0332) (w 0x16428981d10342 0x152c12481d50eee 0x7f40f881f702de 0x79c02cc7b30056))) (q (q (w 0xc5a099c51309b6 0x102400684c90f36 0x7c40fb81d50eee 0x92402c86dd03fa) (w 0x15c13d416f8056 0x5bc14d82a50c42 0x1ddc00684c9033e 0x7f40f881f703aa)) (q (w 0x73609980590dba 0xa6c15981a5085d 0x7342a585130ece 0xc5c28c869d07f2) (w 0x1ddc204800d0992 0x7f40f881f703aa 0x69601580590dba 0x40c13d838f0579))))) (q (q (q (q (w 0x33c0aa86bb009e 0xe3425083a7062a 0x140b680cb0716 0x12141fc819f079e) (w 0xc5c28c869d0a46 0x1ddc204800d0992 0x7f40f881f703aa 0x4cc01580590dba)) (q (w 0x5bc0e4854a819f 0x7dc0cf80cf00ae 0x144c09981fd03e2 0x40e0cf86f7019f) (w 0x74c22f86e504d5 0x1aec152854b018e 0x144c0818057000a 0x107c26580cf0536))) (q (q (w 0x342648133034a 0xac0e880590dba 0x7dc0f881d50eee 0x11a02cc3cf03fa) (w 0x8bc02240218042 0x50c2de4045809a 0x40e342857e819f 0x6c2e287b50ca5)) (q (w 0x62404e80c50aba 0xcb438e868b0492 0x47433c841b0f0e 0xc1428881090232) (w 0x19842f580e101be 0x40e34781030e62 0x1a3c08180ff0835 0x46611d871e8207)))) (q (q (q (w 0x181208ec0e90995 0x75c26541038206 0xfe415284a28267 0x564302416f8152) (w 0x40e08e85eb0206 0x16fa08ec79f0c81 0x1aac20c41a58dfe 0x9428941c985c2)) (q (w 0x8ac1078474839b 0x2b413b41cf8526 0x17ca0e9c29b054a 0xabc23a41d98512) (w 0x82e062854883cf 0x180a10ac2b704e9 0x97c23a42258f7e 0xc0415f822f84ae))) (q (q (w 0x1d2c0f3424785fa 0x91e12382a7048e 0x1cda126c6d10b7d 0x95e11c8191026a) (w 0x14ec34e86e3085d 0x63412b8167075e 0x9342ff856b0b76 0xfe420f85f90816)) (q (w 0x180413f815f0c06 0x16ec01f424d8e62 0x180c1fc85f90bfe 0x10b201fc27f02be) (w 0xebc29d869d0f02 0x4fc1f0838b0752 0x14942f8803f029e 0x2ec2b385a300ba)))))) (q (q (q (q (q (w 0x17e42df824d018e 0x57c30183f9083e 0x2ee398860104fe 0xfa09fc08f0971) (w 0x1cc430080bb08e6 0x16e417185f6807f 0x137c26e869d011e 0x1034112841f03f6)) (q (w 0x5c1a281dc8177 0xb8c01785f7034e 0xfbc04782230976 0x17ec2f684dd09c2) (w 0xa842068249083e 0x5e11280bb053a 0x17e42fb838d02a5 0x106c196836506e2))) (q (q (w 0x17fc1248225083e 0x180439885f5033a 0x54e3d98604805f 0x16f2017c601005e) (w 0x6642fc806901e2 0x17fc05d82a50b0e 0x28c2d1822508de 0x5c3d082ed0a92)) (q (w 0x11bc2ff82490ace 0x17d43d986050832 0x2b43dd40178e62 0x2ec1528587002e) (w 0x181439885f5044a 0x106423785ff0f66 0x1a63c481d4802f 0x14f427d87690645)))) (q (q (q (w 0x17e42b5840b0e6a 0xd4c112841f00d2 0x174400b85f30bfe 0x106423787b30c0a) (w 0xaa00bc601005e 0x102c066402b804a 0x17c40158078805f 0xcb401785fe8057)) (q (w 0x1af420d879f0bf2 0x17c43a185f7044a 0x18040a98601002e 0xbe29582e4802f) (w 0x2bc0c681450b79 0x33c0c640bb8e16 0xfb424140cd8322 0x17440768512819f))) (q (q (w 0x3b62f8812f06aa 0x5160f181cf051d 0x1ac0a281c70a25 0x51619680ed035a) (w 0x5142f786b70661 0x54e3c48512828b 0x165c189839f01bd 0x57414540df86ae)) (q (w 0x6760b7854882bb 0x69e2f8834f0bfd 0x141c0e7808102bd 0x8bc12881a6838f) (w 0x69e10782a708ea 0xcb42c581ad074d 0x1b240d680de83bb 0x71c10781dd01d6))))) (q (q (q (q (w 0xc7429640df81da 0x1a74196877b0c0a 0x17d40d682ef09be 0x16ec13285490152) (w 0xab42c380df0662 0x180c0e7829b0472 0x3b40d385f5038e 0x11d412981dc81bf)) (q (w 0x71c10780ed01be 0x3b63eb85f481bf 0xa6c11c847504a2 0x71c30183f9041e) (w 0x7142f9840901be 0xa9c07641a7839e 0x7142f98409034e 0xfe40e7829b0472))) (q (q (w 0x3b60e3860301be 0x7620d3c5a50511 0xa6c0fd41c58812 0x148427285f50be2) (w 0x1c8c2d281c50826 0x37c0e7820f01da 0x71c30183f90bfe 0x716153822e81db)) (q (w 0x73c14540ed81da 0x7643ec85f283b3 0x37c1fc829b0472 0x71c30180ed0bea) (w 0x73c365828e81db 0x6ac01d809683b3 0x161c05085a3051e 0x2740ec80ed039e)))) (q (q (q (w 0x96423a8295055a 0x17e42038105041e 0x180c1fc80df01da 0x25e14d8239038e) (w 0xb8404b808104d1 0x2060ec820f039e 0x17d417a82f7048d 0x63c1eb40818102)) (q (w 0x18141e6856b02ce 0xa9c23a80c9050e 0xa6c11c82f505ee 0x147c28780df041e) (w 0x17c404085ff062e 0x3b42fc840703b2 0x73c0d381c70c06 0x2060ec8081041e))) (q (q (w 0x180c1fc829b0fb1 0xa9c3518474812f 0x8e404b85f505ea 0x2042f981c7041e) (w 0x1cd42ff408181be 0x139417285f5038a 0x104c28b8521011e 0x101c0408605083e)) (q (w 0xfe406f80ed0bf2 0xa6c11c81c70c06 0x33c26f4081802e 0x32612786e8812f) (w 0x33e16682d308e9 0xbb206fc4550d05 0x1de428940ed8146 0x10a4112860102be))))))) (q (q (q (q (q (q (w 0x152400f8046820b 0x27405080a90b46 0xc2c08983810c32 0x17e4181847b032e) (w 0x144c101820d042e 0x2b40d181b102a6 0x1394283827704ea 0x148427684f70e12)) (q (w 0x17b420985190a2e 0x17dc08285f10692 0x10141e785d502be 0x11e21482250c02) (w 0x20c23a83a1086d 0x11c2fa8577056a 0x10a4112860102be 0x114c3c94047879e))) (q (q (w 0x57c0ae80470c0a 0x181421482250c02 0x8ec1724047808e 0x10ac08a83ae8107) (w 0x145c0b1869d011e 0x104c35783cd0a32 0x180a089c405083e 0x17cc0af840902de)) (q (w 0xbfc04082fc822b 0x58e23486fc8103 0x158c0b7c0e90a25 0x17c20cbc411031f) (w 0x4428941a78ef2 0x2fc03d4011851a 0x3140ce86de80f7 0x6ae22f8080833b)))) (q (q (q (w 0x13dc14681b30435 0x72c0d041b18a2e 0x6c614681b10bf2 0x2b414d80a105d1) (w 0x17dc2f0827904ea 0x1afc29084e50362 0x17d4118827f0882 0x6c614582cb0e76)) (q (w 0x104c20381530bf1 0x8520d8c1b1028a 0xfe42ea86030bc2 0x57411882cb0362) (w 0x1c9426e415d8516 0x6c424f820a8363 0xfa4202801100f2 0x168c08285f10bf2))) (q (q (w 0x18140a981af019e 0xafc2fa814502ba 0x175428382750bc2 0xa2c3b483f90c06) (w 0x1cf402340cf8462 0x11a41004047856e 0x11e082804708ea 0x2b40d0819d034d)) (q (w 0x514008807700f2 0x2b40394145851a 0x51430140738b0e 0x18142028231008e) (w 0x10140a2404782ba 0x1292056c15d0c0a 0x1ab42d14145880a 0x4406185f5028a))))) (q (q (q (q (w 0x17fc067815d0c0a 0x161c08285f1008e 0x5c05686030b0a 0x5e20880168023) (w 0x1e3c095842702fd 0x124c257841f088e 0x18040088196808f 0x16f40c440ad802e)) (q (w 0x33e1fc85c88187 0x21a0a2c2a703cd 0x21e20f82a50802 0x104a010c25d0041) (w 0xffc0dd41538692 0x1e00381a882bb 0x2520bfc05909a9 0xa40fe8041010a))) (q (q (w 0x1d403c805703ee 0x10623c810901e6 0x42628d812b0f1d 0xd8a095c45d0781) (w 0xe0c24d41978802 0x69e23483de833b 0x4620d4c34d05b1 0x103c0904119836a)) (q (w 0xd604f80348243 0x1e3a023c385008d 0xe4010409f8762 0x6be10f83ae8043) (w 0x37607180dd0215 0x1aa0bbc177091d 0xb3c22541b1854e 0x19dc0cc863e8367)))) (q (q (q (w 0x2c605882708377 0x7161f583e50509 0x1b5a02fc17300bd 0x2cc35680410202) (w 0x44a020c5f108ba 0xa4417483cd0112 0x148427286e1053a 0x17d436f81aa8113)) (q (w 0x44e056815e8203 0x120a0d5c0ad0be5 0x6d437a41c787e6 0xffc0ff41b58476) (w 0x73e02e81948397 0x144a0ecc017031d 0x92c0ed41dd8076 0x1ce0e6807283b7))) (q (q (w 0xa8417282090855 0x28406c8052839b 0xba42b3809d014a 0x74c30140538bae) (w 0x5c300827f02be 0x9143ed85f881b3 0x180413f815f0c06 0x14e06c8053002e)) (q (w 0x63a06cc0dd0661 0x142029c01700a6 0xcfc2e8833104fe 0x5c30082450bf2) (w 0x1e9420985f103b2 0xfe402984e10dc2 0x101c13f815f0c06 0x5c30082450bf2)))))) (q (q (q (q (w 0xa942d040538356 0x2bc2c381050c06 0x148427280530b46 0x4bc056811481bb) (w 0x15242c380dd0be2 0x180412280b7015e 0x2de02985a3002e 0x17e419e86ef0a2d)) (q (w 0x180405685f3048a 0x1cc0ec40dd802e 0x17c40828603054a 0x86010851280e7) (w 0x37402980730b45 0x11c090808880e7 0x6bc20f81cd085e 0x17e420385ed0bf6))) (q (q (w 0x146434e8053048a 0xfe428b808f07de 0x3742f881050c06 0x180429084e505ca) (w 0x842a44047802e 0x159c05380ab0b0e 0x4ac0d984750082 0xba4023860508ba)) (q (w 0x139402985a300e6 0x3742f880b70a42 0x1522010c5ff0356 0x168c176824f03ba) (w 0x8429084e500a6 0xe42e580488083 0xb3c16b854908ea 0x181411c824f0b0e)))) (q (q (q (w 0xba425c82ed054a 0x14c2d182450bf2 0x14842728517011e 0x17c40828603016e) (w 0x10404d802101ba 0x10605b80530b46 0xce019817100c9 0x91401d803d01e9)) (q (w 0x161c05585490066 0x14c2d18041014e 0x97401c80488067 0x12e430282d708ea) (w 0x26c04a85cb052e 0x2ac2c385490066 0x9142fc8041014e 0x145c04780530b46))) (w 0x17c40828603016e 0x19c02101ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139536063473451095),(1,119860593524871),(2,10470080540),(3,1459208065542299657),(5,1376296),(6,16979533911),(8,14429659188),(11,2039860),(16,207265458823220),(21,720660060602695732),(23,37783433390982036103757884),(24,15089733919008555704326),(25,207264451821593),(26,386578382959305066761281567924922548912145),(31,1035951617876877364),(34,7637744768020833730696),(37,1139547059999326328),(40,1031441975902281881),(44,1097841),(45,262463237744553761983627837444),(47,17181941933),(52,1892567),(53,15369732297),(55,37783285731457754636484630),(61,86321931649160),(62,2150128559605231334346751075393563),(63,1080951332012171376),(64,1153045214564450356),(65,1585320401323024457),(67,4686035998005518401565),(69,111225344864155832655675433),(71,3383679),(72,132506252026015),(75,13023964331421091987516),(79,14093884498194169995343),(86,1761332),(88,716156463324733575),(90,140754602959067),(91,207268747157556),(92,2072801),(93,140753662894237),(97,96768701497501),(100,12987016787981905403921),(101,1711436585126035516),(102,140748227059857),(103,14020097521899533074492),(104,1697913691146215497),(108,8892366564359152672820),(109,37783396506509884636545092),(110,25300639796),(111,17114833103),(114,37783396443450690538545169),(115,1062977070777974990),(118,1585320400517324825),(124,1589827849979355209),(128,1148539961038602292),(129,17047003262),(131,1769972931565568044),(132,14093884498194169782319),(133,1425580),(135,114861087508177387602190381),(136,15200585535083281694728),(137,16979533876),(139,633902378470248623925200863390),(140,3579060206902842753046),(142,1144051210724032584),(143,1121528813735936168),(145,309519165702428384634585186336),(147,500914421643819640010504582637496452988972),(152,17114833056),(153,17047412862),(156,76772397864690748878299160),(157,140749166608541),(159,1860056473481912423),(162,123709890871348),(165,140754468872423),(169,13872496543863466139721),(174,14020088505353087230043),(176,548888),(177,139104395952302),(183,1384500),(187,139104060031133),(188,138551150108828),(191,1966214),(193,314470321470415540720478142508),(202,34155954870289455863037974),(203,1711436585125765173),(204,572019281995948105),(205,8376949636931804848533996983992324),(206,33854018585804027250196524),(207,1613958),(208,1630342),(210,16711999713),(211,9335137998563561824445),(212,99136086627477144262221829),(213,704564),(216,125909182669001),(218,31435650370187261385113608),(219,38388006990269789034553385),(221,76170813038785297185120343),(222,34155954870289456265691158),(224,132506654990537),(225,7674777890300112208007),(226,188024340799510),(227,15385147571205036466236),(228,16711950460),(229,2535581006341135292624876180389956),(231,279805582297411222430007156761),(234,1761414),(235,1761415),(237,99135754568056224639950865),(239,32702415033070910310111986987623380248706257633324),(240,136902687793300),(246,15053020595190753755202),(247,9445881522749135356024),(248,1679494),(250,88520954478620),(251,1695878),(253,1585329197751697481),(254,1794182),(258,37783433336941040001228877),(259,193520556679200),(265,15302459540),(268,9445872512798282973304),(270,108203214755541699263078479),(275,1802309),(279,1085491219885858868),(283,1148539964663005343),(286,136354877857879),(287,1157562008867946598),(290,1892404),(321,188022327394326),(337,17114833134),(362,981897982155882520),(366,9298167939326604247193),(390,139104395403409),(400,14020097521897922011165),(403,1585329197751197713),(404,38388006990260990189674525),(409,1612345298226176073),(417,14094852773213029195798),(424,9371657643955940237345),(430,107599010140683813456879657),(431,14093884498193834369086),(442,140202833322137),(451,140749300768913),(457,14020088513050473570349),(458,1892397),(459,107599010100150317097787465),(461,1013429776953188487),(466,311994441502579288907440308268),(474,1823994134176776196),(476,13503521126143398363182),(478,1148550411701772486),(479,107598678076772488547999780),(481,140204713058493),(482,17181843644),(484,5756068777312087449624),(485,9445881515601101963438),(493,4686035998005518393373),(503,3383639),(522,1286297),(538,139104395452569),(543,1720444885033402455),(546,140203907162272),(555,17114800369),(566,136905372795105),(570,119860593524788),(572,1892524),(575,1932106369059225673),(578,3547445),(579,3547409),(581,3547417),(582,3547421),(588,1819512527466643500),(590,15827855904980976943130),(591,1585320400047562769),(598,11363865449525263376420),(600,108203214755541699262930991),(601,3252549),(603,63145550647122476797166260155119534116),(604,1720444885033427047),(605,3449161),(606,3481929),(607,711654512695975969),(609,15301918820),(610,14610298737421724516418),(611,13422870600),(612,16912531580),(613,17046749310),(614,35666890761360860283920409),(615,279805884528888644087987830792),(616,3449175),(618,16107225200),(619,14362394710),(620,15436136550),(621,10201645080),(626,3514721),(627,15033483360),(630,3416421),(631,3121509),(632,3481957),(633,1860056472676532327),(634,1080973868241920017),(635,3383655),(637,3449191),(638,3481959),(644,1080990369707925609),(647,3481969),(648,16711999717),(653,1720444885033214014),(659,1117012568181407864),(663,9445872508401713119436),(667,262470492037476332793191841836),(668,1212485),(678,1035937871297044532),(682,1720444884563222559),(689,16644374680),(690,1585329197751148561),(693,1080990362929848372),(701,136349642825769),(705,17114800366),(723,13490135185),(730,87971467567240),(731,1139538264443093160),(733,1080990362527146036),(734,12685000861),(735,1843368),(737,16980091054),(742,1974449),(743,16980517024),(748,17181843616),(749,16711983273),(750,8560329692229227577479),(778,136351321096208),(782,17114833118),(786,1843241),(790,34156213156237183216386080),(796,103365905457297),(812,37783322710517593846284320),(818,34155954870292205582041161),(824,34156213174255431157678112),(834,11274723353),(841,107599010140684363347304516),(842,17181171857),(844,1148541614803255456),(846,3416445),(847,3121505),(850,4612235510911798075421),(851,2576175539736601708340871393149008),(852,1540278906014392345),(854,10671562888),(857,141303955308668),(858,2271904730338006202848682145497134),(860,131957436235982),(861,11275280437),(862,16711999689),(864,141295700902008),(866,140754603090151),(867,8596867351469420511256),(873,16711753897),(876,139654620700759),(877,7379206592873072615491),(878,16644096120),(879,88520954478644),(887,1860043827621584969),(888,31435650392705809278074888),(890,31435650338658765257310216),(892,309521886338924839761984585760),(895,16711999657),(896,1715924790516776992),(897,12987016787981905764384),(901,140749300818077),(904,110511657263239),(905,14020088509751603462227),(908,900799097895395409),(911,3579060207452397240342),(912,7379409246058533036055),(916,1585320401323008073),(920,2040033),(921,1540287703248609302),(923,314474553264290115619553673264),(924,13171538285660035973180),(927,10738671751),(928,1540295949854367766),(929,16711983305),(931,16980091015),(936,8855401035659521876039),(939,1080947481573720117),(940,108203214782563847118708809),(941,13208400242012188368997),(944,9298239956233342033961),(945,8855337954475728314409),(946,17181302944),(952,8486204919017993150497),(956,14430052487),(958,17114734830),(961,38388006981253792948256800),(963,2040049),(965,279807698175895011507852148768),(967,1720444885033468014),(974,15369576596),(975,16712081609),(978,13872496543863466156105),(981,17114734823),(983,16712081639),(984,15975402818378152574996),(985,2089209),(990,1540298700445376534),(991,2072825),(993,126458267238534),(995,1044945627622998151),(998,2535593389368158004291826824249366),(999,1148550407943086233),(1001,1139536614571606189),(1002,1139531664621707437),(1005,563016480787718217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2507185,get4 s2507185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2507185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8406e80b70055 0x1802010c0330ace 0x1742015c0170226 0xfe4209833f02de) (w 0x84203802b0c06 0x5c30082450bf2 0xcfc06c85d08043 0x5c30082450bf2)) (q (w 0x17dc06887a48057 0x101c1bc836d0be2 0x180c1fc82450bf2 0x17d400b86010172) (w 0x1ef421640338042 0x159c1f1805d0716 0x8bc0b3869d07de 0x62c28c8517018e))) (q (q (w 0x18142098445016a 0x53c2d18033007e 0x9142fc84070122 0x180405c860307f2) (w 0x842fa802b08e6 0x842fa85bf002e 0x1534191402b8356 0x13dc056856b0be6)) (q (w 0xac2dd84130a2e 0xfe412285f9080e 0x842fa80b90c06 0x1aa2019c0170c02) (w 0xb242f985a30a9a 0x117c2254039858a 0xfbc01986050072 0x17e420384130a2e)))) (q (q (q (w 0x17d405c860307f2 0x91401585bb0042 0xf2a019c0170c02 0x4040c682c702f2) (w 0x2e4122845f06ea 0x8436f802b0bea 0x18142b583228073 0x104c28b84f70072)) (q (w 0x159c00885f30a9a 0xfe42fc84070066 0x842fa80b90c06 0x1804122802b0b76) (w 0x96c34c4011802e 0x2041638475028a 0x89c06d403388be 0xc0c00b8601080e))) (q (q (w 0x2e430182450bf2 0x17d4008806b0bee 0xe601585ff0042 0xee01085f5028a) (w 0xbe422584b90c09 0x145c04785ff05e6 0x101c01585bb0826 0x180c1fc82450bf2)) (q (w 0x180401085f50172 0x181200bc039002e 0x17d400b8033007e 0x17cc00882450042) (w 0x4601d81f9015a 0x104a00bc1a70871 0x47434540218812 0x16bc3cf85a88057))))) (q (q (q (q (w 0xe63c3863a8067 0x5f401a804f03c1 0xd633d806702c2 0xca420586bd0ce5) (w 0x13941758241006a 0xc8429a8533091a 0x1664152801102da 0x2fc32d85570066)) (q (w 0x27406380c50166 0x1efc34487b30056 0x5fa015c0390f3e 0xe401587110f3e) (w 0xac34285788057 0x1e1c31d86d30022 0xce36986848057 0x5fa01ac02502fd))) (q (q (w 0x1de40bf40398e22 0xac35d86868077 0x3ac284403d8022 0x144006868901ca) (w 0x166401d865b0c9a 0x1a1c06280bf0aae 0x1a1c008803d0eae 0x1a1a01ec63b0056)) (q (w 0x15e201fc02b02b6 0xf431d803f0072 0x1c4426a40398022 0xfe0ad8010807b) (w 0x10604c82350129 0x4e009800f03c9 0x15e201ec0c70079 0x18ec01c803d007e)))) (q (q (q (w 0x197a01cc02b0d0e 0x1af4000403d8392 0x12620a8598808f 0x155a028c0570425) (w 0x21c2d780a900fe 0x1a2c028859907b6 0x1af434285790f66 0x4432d80470d12)) (q (w 0x11e28886ff034a 0x11e02380690c99 0x1d2029c0f300b1 0x11a02cc057017a) (w 0x1efc328404780a6 0x196054808680a7 0x12da034c4150b25 0xe341ff84ed0d3a))) (q (q (w 0x11e3d7804680e7 0xbe14e8421005d 0x155a001c00302fd 0x7cc297408189ea) (w 0x24619786928113 0x8da044c2ab0111 0x1d9409d409585ae 0xab415c80028133)) (q (w 0x2b639f84d68137 0xc82021c4870085 0x54a05ac2a50e02 0x115402f40b787f6) (w 0x50c062818880bf 0x2f6398864e8173 0x34632887bf0c9d 0xaa06cc7b30c9d)))))) (q (q (q (q (q (w 0x154405a824f0496 0x193c05f80c50b1e 0x36432980d1013a 0x2b400880bd0c86) (w 0x2b602b879c8057 0x1e2a03dc05700f5 0x166c054813d0756 0x197434386750ab2)) (q (w 0x70c00140bd8bce 0x6b40d882af0736 0xe0bf802500d6 0x1f1a068c35b0bb9) (w 0x4435d80d986e6 0x36e0d6817f004a 0x5fc06cc02501b1 0x169c13640dd835a))) (q (q (w 0x83c001822901cb 0x83c07240f580d6 0x2f4227868e81cb 0x39412a822b045a) (w 0x3d40f4832d06de 0x94068829b0472 0x1ac0bf800301b6 0xe06e81ad015a)) (q (w 0x4a05ec0250d59 0xe0d6817f0006 0x7ac0f180250341 0x7a4016811e8027) (w 0xdac0d681a10dba 0x943e340d18006 0xc0d6836b01a2 0x1aec0d680d881a3)))) (q (q (q (w 0x16da068c01101a2 0x7f40f482bd005a 0x83c13180d10342 0x1ac001836b0026) (w 0x1b72001c1ad015a 0x23c1a1401381d2 0x1c4c266406b87de 0x81c34f82a10722)) (q (w 0xc0098562815b 0x34625881de8027 0x36631e87330c9d 0x601380290001) (w 0x1b72013c7190101 0x176c00540298e22 0x36e00986688103 0x1982011c0230015))) (q (q (w 0x1f0a06ec47108b6 0xec02380e583ae 0x40620c846f01eb 0x4161eb84f30a15) (w 0x169c2ad8761049e 0x1b4c00586890756 0x18fc001866b065e 0x19dc23786890332)) (q (w 0xac3d98691008e 0x106401e84110202 0x1442c9403d8f7e 0x12e429d869d0642) (w 0xe3436980110bb6 0x1cc432a4051807a 0x1442ed803d071a 0xf4c124865480a3))))) (q (q (q (q (w 0x176c19684710c66 0x68c048841b0832 0x64a080c03d04fa 0x4d40fa859108e2) (w 0xce41e983d50492 0xa6c08080570b1a 0x10b4215816702da 0x100429484eb0a16)) (q (w 0x14409f8011007a 0xeac01e841f0da6 0x40625c803c80a3 0x195400187590c61) (w 0xcec1d5840b0b7e 0x13b41ae853d09f6 0x40429d80510016 0x392080c011007a))) (q (q (w 0x11c080802b0076 0x3d201dc3cf0822 0xc03440e5879e 0x9c3b1873680d3) (w 0xc84034858d00b2 0x66429d81b70d3a 0xec072802b087e 0xeac028800b0676)) (q (w 0xf420880110816 0x11fc299403b879e 0x1654028c321054a 0x195c01e8011082a) (w 0xec02386350e62 0x314256807480d3 0x137c24280c90aa6 0xc8415280730a6a)))) (q (q (q (w 0x35420a859502da 0xc1bd86630016 0x1cc4196865700d2 0x4420080470836) (w 0x4201dc03b007a 0x1e1c2d7841f0d4a 0x1e1c024803d0076 0x1942cc40498076)) (q (w 0x4403f84150aae 0x1e1c01d8049007a 0x1e1c398865a8093 0x1a2a01dc03b0092) (w 0x1263d9803b0f0e 0x2cc03c800f0995 0x19601d87b30b66 0xbb42ae805906a1))) (q (q (w 0x9240328093064e 0xec3d9841901ba 0xc32080598092 0x19627187b30076) (w 0x1a60b682a50195 0x106406e84150b3e 0x14c4032866d071a 0xec3d9803d0022)) (q (w 0x3e402c40658092 0x19b400186410676 0x13c4008803d06ba 0xec33c804900ca) (w 0xe00587b3008e 0x1b4c33683330c81 0x11c01d86790bb6 0xc03284fd0f66))))))) (q (q (q (q (q (q (w 0xc099802a8007 0xe20887b30076 0x10f201dc1d703a9 0xd7a01ec437030a) (w 0x23c0cb839301a2 0x1434285869d09ee 0x1a9c1e982a1053a 0x107c200838d0606)) (q (w 0xce41d5840b0492 0xce41a786748093 0x196369800a80b3 0x7dc01f87bf0a4d) (w 0x1ce26481f103fa 0x1b7400681d509ad 0x7dc03982d50006 0x3626481f103fa))) (q (q (w 0x8fa039c3790015 0x102405b4075808e 0x24e20581b680ff 0x422065c0c10199) (w 0xe0c1d240cd881a 0x3761c186b481a3 0x5a072c3450395 0x28c056401788d2)) (q (w 0x3d61bb800a815b 0x2a080c1470015 0x53400541098282 0x4560a7800a8227) (w 0x2a08ec3710015 0xd84005411f86da 0x3ee07d800a8243 0x2a016c02d0015)))) (q (q (q (w 0x3ac00540e381c6 0x3f607e800a81d7 0x2a07fc0ff0015 0x3dc070400b81d2) (w 0xb403981e881c3 0x3a608f831280e7 0x1fa07bc0bf0185 0x135c19984f70a2e)) (q (w 0x1cc03fc1d5098e 0x684261819f02fe 0x40c1d4877c823f 0x1a7427b80cf0646) (w 0x8420385190a2e 0xe2c07b800502da 0x135c07380110372 0x13643e1811f067a))) (q (q (w 0x341fc80eb01c6 0x3ec0fb81fd02fe 0x3f407f81e9098e 0xb72002c19f0342) (w 0x5fc00286dd08da 0x7c40068429033e 0x106a002c0ff03fa 0x564039402181ea)) (q (w 0x6840cf817f0022 0x14074407f80fe 0x1362002c19f02fe 0x6840bf807f077a) (w 0xcac1d4844280ff 0x33e006841f0342 0x13643ed87c309ad 0x33a006c1d1001a))))) (q (q (q (q (w 0x101405b8517011e 0x34090807f0996 0x131c00284c302fe 0x67c0bf81a100e6) (w 0x11b2002c01102b2 0xc36e400d81ea 0x38c2de4005800a 0x1e1c0bf40738312)) (q (w 0xfc26d407f8dba 0x2c002c07f000a 0x11c0018574807f 0x2de089807280ff) (w 0x12067c7210ad9 0x8e06380790046 0x139a004c0090119 0x197400881590016))) (q (q (w 0x56401f408d8006 0x102c0c1878e818f 0xe6406b830881cf 0x5ac1cc87390802) (w 0x44c31c40d78802 0x494108826681d3 0xde01b804d008a 0xa8a022c08d0ae1)) (q (w 0x38c2e1404d8d72 0x38e05f8188811b 0x22a07ac7d50311 0x14da045c3b3026e) (w 0x18f204fc555013e 0x19d402c832f01b6 0x36e08e841680b3 0x112204cc0af0131)))) (q (q (q (w 0x3ac33a40f78d72 0x1ce057807281f7 0x42a07ec57b007d 0x1ce03981010212) (w 0x62a07fc15d024d 0x2362348115011a 0x2d2080c4690315 0x4f408240b58142)) (q (w 0x2c605886dc8207 0x36a082c0af0319 0xe5c07f40db88b6 0x5ac276869d0a1e) (w 0x48c26f84e302d2 0xe3418182490e06 0x4760e8803881ff 0x1a3c343819901f5))) (q (q (w 0x24207dc63d0c9e 0x122c276806d000e 0x2da003c4e909be 0x2bc061406d8182) (w 0x2be079817e8123 0x193c0ca80b78cea 0x30e343863d0076 0x18540bb80a90b35)) (q (w 0x3c40b981890236 0x1a3c0cc867508f2 0xec346864f0262 0x30c04e863d0d0e) (w 0x61c0c0843a8187 0xa6c1c5803c8237 0x156412780c907a6 0x137405f80c50b36)))))) (q (q (q (q (q (w 0x1e41d584f30a16 0x1b0408b403d805a 0x19d402c803d0d1e 0xb8401686ad01d6) (w 0x30c00980fd0d0e 0x40a016c03b0d1a 0x1e40628559049e 0xeac0098669068e)) (q (w 0x3f434380350cea 0x32407986dc8193 0x22405982da8193 0x1b04098861d01be) (w 0x4c01680c90d1e 0x1a3417080fd0186 0x1540aa402d8076 0xfbc0cd81c501a6))) (q (q (w 0x13a426e81b9090a 0x166c125849f0e3e 0x16c404e80bf0ab2 0x18f421a85cf061a) (w 0x193c1e780fd0c46 0x94c0e140898076 0x1d1c21d821904e6 0x30e07e8077000a)) (q (w 0x3f406180250db9 0xf12044c0890187 0x22434780d38786 0x1a340168469011a) (w 0x41408485bc805b 0x1ef421740898e16 0x137c26e869d07de 0x93c380408d83f6)))) (q (q (q (w 0x166c2ac82a500d2 0x3f404e80bf018a 0x4c334838d00f2 0x1ca406e407981fa) (w 0xa0c3a080cd0442 0x23c03584e501b2 0xc84294853307de 0x1b6431e8623054a)) (q (w 0x31601d864f0d1e 0x3ce06285b50b35 0x23c03580cd01b9 0x1c7c26e82a10372) (w 0x127c01786f90232 0xbe20f824b014a 0x5fa035c6590f99 0x25c172400f801e))) (q (q (w 0x3f2046c249011a 0x234152859b00f6 0x193c20086870c7a 0x236016800f0076) (w 0x1e204bc4150b35 0x1a1c0468035806a 0x3f203cc02d01fa 0x2a4035408d81e6)) (q (w 0x5442cd8559054a 0x23422e87cf0176 0x3f405983cf0802 0x166a035c03b0c9e) (w 0xf3c07e80c500f6 0x2360a8838680f7 0xfbc26e849f0ab2 0xec31e80fd01b2))))) (q (q (q (q (w 0x1eac33a40a988ba 0x1ec054c0a901e7 0x1562035c06b0b62 0x134c25e808d03b6) (w 0x3f40dc834101b2 0x1ee01d864f0c7a 0x6e41a086ef0221 0x244078867501b3)) (q (w 0x2c42ac824b0b9a 0x3f4062859b00ae 0x193c0358015079e 0x3ca00ac63d0076) (w 0x5600a845d00f6 0xbc2ac801f0db9 0x100407e86230d1e 0x2a401d864f0c7a))) (q (q (w 0x1ac1e780150b62 0x13c3d88500802b 0x1b7401280770eb6 0x35419a84490752) (w 0x8f433a80130cd2 0x7e07e803b0c9e 0x1272012c0bd0db9 0x874073807d04de)) (q (w 0x5f40bd84f7011e 0xca410285290a66 0x35c15280b50642 0xcd404b841f0606) (w 0x4c334867f0c46 0x1b6407e80250b62 0xbe01d864f0d1e 0x1e3c10f83950339)))) (q (q (q (w 0x14a40be817b011e 0x16c405a83210652 0x25c33a80fd004a 0xf3c34786d9005e) (w 0xec32780fd002a 0x1eac22e801e805f 0xfc03c8015005e 0x137a00ac02d0802)) (q (w 0x9241728665038e 0x2e00586dc805b 0x3d2017c1730fa5 0xfe23c81730166) (w 0x42cd80e1006d 0x156430a809d0142 0xb8407e849f05da 0x18f434382490c9e))) (q (q (w 0x62d881730076 0x15540d4808b00b5 0x138c04784bb0a1e 0x18c00084dd09c2) (w 0x19a401f85b100c2 0x3f433f8623005e 0x19d423c810d0db2 0xec327868f0332)) (q (w 0x102000c63d0d0e 0x1bc2017c0b3010a 0xed400c80550012 0x18c05085550932) (w 0x22c01785b100c2 0x138c246808f0a1e 0x7ec2cd84e909ba 0xa6c02582ab0576)))))))) (q (q (q (q (q (q (w 0x19d423c810d0002 0x188c34786d90332 0xd4c124864f0cfe 0x3f401d863d0d0e) (w 0x37c23c804c8003 0x54346800100be 0x3c03840018016 0xa942cd80bf00ae)) (q (w 0x18f401686748013 0x100400480af0d0e 0x3f401d864f0002 0x6e41a086f48003) (w 0x3c0a58674801f 0x2742ac801b0496 0x1a3423485cf061a 0x6612580d8802b))) (q (q (w 0x54017c2a5012d 0x3f4005863d0002 0x1bba01bc03b0c9e 0x594083403f8682) (w 0x9bc24e8505021a 0x19d406e83b908f2 0xb940418243007e 0x139428d878f019a)) (q (w 0x10bc2948533011e 0x54200841f006e 0x19fc311868f0db2 0xec327863d01fa) (w 0xde0058001079e 0x156433a801b0031 0xdc22e808d0d8a 0xec327863d0002)))) (q (q (q (w 0x1a3a000c00b01fa 0x66000800b0192 0xde0b180ef0db9 0x13b41df838b002d) (w 0x19d200bc2e909be 0x12c12980170382 0x100c06a80370536 0x10540128669097e)) (q (w 0x3f434680130b4e 0x9425f87828027 0x3f401785a7082a 0x64009868f0802) (w 0x3da009c0010016 0x1b0402f80df08f2 0x3f200bc4410d1a 0x400b8687006a))) (q (q (w 0x34c34640178026 0x1b1400f401988ba 0x5c22e80190802 0x600580010026) (w 0x4e08a81010d19 0x4c0b680e30b35 0x59c07e80fb022a 0x2da009c03b0002)) (q (w 0xec32786870332 0x18f200bc63d0d1e 0x17340c44015802a 0x540b6859b017e) (w 0x59c07e8013002e 0x4e01d864f0002 0x59c34686c103dd 0x5600984410002))))) (q (q (q (q (w 0x25402b809b04f5 0x2fc00486f10346 0x2631e86870492 0x13a4068812d0085) (w 0xc9c0da800f0c5a 0x6c00485b1014a 0xd4c124864f0882 0x42a004c6870c7a)) (q (w 0x242ac80b90292 0xec0058189026a 0x5ac0b4801302ce 0x540b6859b017e) (w 0x1762004c0fd0002 0x166c05f800908ba 0x3f4009801502da 0x16401e40098002))) (q (q (w 0x3f434680eb0cea 0x2e34786870012 0x2c34780c90011 0x2c22a81ee8017) (w 0x2e00081670d1a 0x3f4005816d012d 0x30c004400b8002 0x2e346800b08d2)) (q (w 0x166c05f80290011 0x3f4000800b02da 0x6c125800e8003 0x4011865c8013) (w 0x432e862501fa 0x167c0cc858c8003 0x18ba005c5990b2a 0x1934329858f00a2)))) (q (q (q (w 0x4e0e785b2801f 0x19e4345802d0c81 0x2c0b682a5010e 0x4023803b001e) (w 0x1efc00040158802 0x3e0078650802f 0x11c00a81bb0d11 0x5601d800f0002)) (q (w 0x133c336801d0101 0x6e419c82a501fe 0x18ac34586410d22 0x2c00a857f0cf2) (w 0x4023803b001e 0x4e42b64015802e 0x5405387710af2 0x11c01d800f0016))) (q (q (w 0x195a005c0170002 0x198432180470332 0xec005865b0c62 0xc000400b8002) (w 0x8cc07b400b8016 0x116c023844b0b06 0x2e000800b001f 0x15f200ac0030afd)) (q (w 0xc2b940178006 0x6e01980008033 0x6c00ec7bf002d 0x1a200dc00b0002) (w 0x641c6835d09de 0xe403f80650e86 0x2c000803303a2 0x1efc2ce401b8036)))))) (q (q (q (q (q (w 0x167c0498592803f 0x11c2ca87b30e86 0x42cc8065003e 0x11200dc01b0016) (w 0x4005801b0066 0x2c39880008017 0x6e0e480008017 0x15e200fc02b0add)) (q (w 0x46c0c540238006 0x5d415d8465031a 0xa60238677004b 0x18fa015c19900a5) (w 0x4a015c02b004a 0x5d40c68089013a 0x1a4400a86b30c82 0xa4029802b0cc2))) (q (q (w 0xec000800b0f66 0x740ab800100ca 0x9434440138002 0x4e000800b0026) (w 0x92419c80f905d9 0x4e00d8012803b 0x4c02480810c89 0x11c32386490c16)) (q (w 0x160a00dc03b0002 0xe3405186710752 0x36c04486450b56 0x92400d865308b6) (w 0x191c005862f0672 0x401d8013008e 0x401d864300ca 0xe4c066809e8037)))) (q (q (q (w 0x137c26e869d011e 0x28c05680ed00de 0x107c206840100ba 0x9403985ac804b) (w 0x19bc32b86350492 0x2c00080470c2e 0xc7a012c0130036 0x19c067828507ea)) (q (w 0x14f426884fb081a 0xa60cc83ab087e 0xf44216816701d1 0x1cc2d4802901da) (w 0x1a7427285650a9e 0x66421f853b0a7e 0xa61d5841f0802 0x9401481990c61))) (q (q (w 0x194009801b0016 0x43c06840258002 0x143c0cb83d90252 0x137c27184ed0d3a) (w 0x92417686710232 0x18d41c6805d0146 0x19433185ad065a 0x1d406d8089082e)) (q (w 0xa602386570cf2 0x19042d4845b0111 0x151422d80ca8057 0x28c05580730b66) (w 0x6c0128029003a 0x76000800b0026 0x6fc01884b3000d 0x6f403781ed098a))))) (q (q (q (q (w 0x2b431982ed0e3e 0xac06d805d0146 0x100400e86410c6e 0x9401486db081e) (w 0x400580130036 0x44c22d8190800f 0x92401386410182 0x940058001000e)) (q (w 0x1982003c00100ca 0x40128007001e 0x1c7c0368026800f 0x7603985ae8037) (w 0x7200dc01b00ba 0x2c3a8801b0146 0x193400080470ce6 0x474003865b0076))) (q (q (w 0x15fa003c157000e 0x11c2ba8199001e 0xc0c29c80e4801f 0x3c02b80810032) (w 0x15b2007c07f0372 0x400780198006 0x114009801f0016 0x4032803b000e)) (q (w 0x15fc22d8098801f 0x6e02385750332 0x32c2a080a50011 0x158200ec0470aea) (w 0x15fc22d801d0036 0x15b402385750332 0x1c022801f0016 0xc000800f0076)))) (q (q (q (w 0x24c363400b8002 0x7443d980150836 0x4c000800300fe 0x8c005800f000e) (w 0x43988001000e 0x2e0018560800f 0x3e0008021000d 0x242a0401382ae)) (q (w 0x11bc05d86950792 0x7c000807f000e 0x4001803b0026 0x62c3a380048013) (w 0xf6c00e855e800b 0x11bc2e68005002e 0x2c01d801f000e 0x2400180010026))) (q (q (w 0x3c0098001002a 0xc22b80068007 0x1e7c00c40038002 0x4c00180070002) (w 0x11400680068007 0x11431280010026 0x4406380130006 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h47 h64 h66 h75 h81 h91 h95 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u19 := (R u83 Z936 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2507185 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R Z1904 u69 69) 101),(R u57 Z2953 57),(R Z4047 u90 90)⟩,⟨Z625,(R (R Z2191 u44 44) u47 47),Z3330,Z4157⟩,⟨(R u83 Z1021 83),(R Z2487 u108 108),Z3792,(R u83 Z1021 83)⟩,⟨(R u96 Z1646 96),(R u37 (R u21 Z2710 21) 37),Z3940,(R u96 Z1646 96)⟩⟩,⟨⟨Z174,(R u37 Z1970 37),(R u57 Z3111 57),Z4096⟩,⟨Z781,Z2343,Z3563,Z781⟩,⟨(R u85 Z1111 85),(R Z2618 u19 19),Z3863,(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2793,Z3963,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R Z349 u69 69),Z2020,Z3211,Z4113⟩,⟨(R u96 Z817 96),Z2411,Z3661,(R u96 Z817 96)⟩,⟨(R u96 Z1213 96),Z2657,Z3895,(R u96 Z1213 96)⟩,⟨Z1797,Z2840,Z3999,Z1797⟩⟩,⟨⟨Z525,Z2052,Z3301,Z4140⟩,⟨(R (R (R Z933 u66 66) u81 81) u90 90),Z2435,Z3760,(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2680,Z3919,(R (R u28 (R Z1416 u27 27) 28) u32 32)⟩,⟨Z1860,Z2910,Z4028,Z1860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 Z1908 37),(R u57 Z3002 57),Z4080⟩,⟨Z674,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3424,Z4163⟩,⟨(R u85 Z1060 85),Z2563,Z3825,(R u85 Z1060 85)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u101 (R u85 Z2742 85) 101),Z3947,(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩⟩,⟨⟨Z185,(R u101 Z1985 101),Z3158,Z4100⟩,⟨Z792,Z2358,Z3582,Z792⟩,⟨(R u21 Z1133 21),(R u83 Z2639 83),Z3873,(R u21 Z1133 21)⟩,⟨(R Z1734 u42 42),Z2806,Z3969,(R Z1734 u42 42)⟩⟩,⟨⟨Z403,Z2028,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4127⟩,⟨(R u96 Z823 96),Z2418,Z3670,(R u96 Z823 96)⟩,⟨(R u96 Z1222 96),Z2661,(R Z3901 u90 90),(R u96 Z1222 96)⟩,⟨Z1801,Z2852,Z4009,Z1801⟩⟩,⟨⟨(R u28 Z577 28),Z2059,(R u96 Z3305 96),Z4145⟩,⟨(R u91 (R u83 Z970 83) 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3764,(R u91 (R u83 Z970 83) 91)⟩,⟨Z1507,Z2684,Z3926,Z1507⟩,⟨(R Z1868 u108 108),(R u57 Z2916 57),Z4032,(R Z1868 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u101 Z1934 101),Z3052,Z4086⟩,⟨Z723,(R Z2299 u47 47),Z3515,Z4167⟩,⟨(R u21 Z1078 21),(R (R Z2589 u113 113) u122 122),Z3830,(R u21 Z1078 21)⟩,⟨(R u96 (R (R Z1657 u92 92) u95 95) 96),Z2767,Z3952,(R u96 (R (R Z1657 u92 92) u95 95) 96)⟩⟩,⟨⟨Z247,(R u101 Z1995 101),(R Z3182 u64 64),Z4105⟩,⟨Z808,(R u106 Z2367 106),Z3613,Z808⟩,⟨(R u85 Z1159 85),Z2649,Z3877,(R u85 Z1159 85)⟩,⟨(R Z1761 u66 66),Z2814,Z3978,(R Z1761 u66 66)⟩⟩,⟨⟨Z462,Z2042,Z3291,Z4131⟩,⟨Z896,Z2425,Z3719,Z896⟩,⟨(R u96 Z1228 96),Z2665,Z3908,(R u96 Z1228 96)⟩,⟨Z1818,Z2871,(R Z4017 u90 90),Z1818⟩⟩,⟨⟨(R (R Z612 u75 75) u92 92),(R u57 Z2080 57),(R u96 Z3309 96),Z4149⟩,⟨(R u91 (R u83 Z980 83) 91),Z2463,Z3780,(R u91 (R u83 Z980 83) 91)⟩,⟨(R u96 Z1540 96),Z2688,Z3931,(R u96 Z1540 96)⟩,⟨(R u101 Z1890 101),(R u57 Z2923 57),(R Z4038 u90 90),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨Z157,(R u101 Z1939 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4090⟩,⟨(R (R Z773 u75 75) u95 95),(R (R Z2325 u105 105) u125 125),Z3524,(R (R Z773 u75 75) u95 95)⟩,⟨(R u85 Z1103 85),Z2594,Z3859,(R u85 Z1103 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2771,Z3957,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z288,Z2011,(R (R Z3206 u122 122) u125 125),Z4109⟩,⟨Z812,(R u106 Z2373 106),Z3653,Z812⟩,⟨Z1194,Z2653,Z3881,Z1194⟩,⟨Z1773,Z2829,Z3989,Z1773⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u90 90),Z2047,Z3296,Z4136⟩,⟨Z903,Z2429,Z3739,Z903⟩,⟨(R u28 Z1409 28),Z2675,Z3915,(R u28 Z1409 28)⟩,⟨(R Z1842 u44 44),(R Z2885 u64 64),Z4024,(R Z1842 u44 44)⟩⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3322,Z4153⟩,⟨(R Z1012 u19 19),Z2477,Z3786,(R Z1012 u19 19)⟩,⟨(R (R Z1551 u90 90) u93 93),Z2692,Z3936,(R (R Z1551 u90 90) u93 93)⟩,⟨(R u101 Z1895 101),(R u57 Z2947 57),(R Z4043 u90 90),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1905,(R u57 Z2955 57),(R Z4048 u90 90)⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R (R Z2192 u44 44) u47 47),Z3331,Z4159⟩,⟨Z1031,(R u57 Z2490 57),Z3810,Z1031⟩,⟨(R u96 Z1647 96),(R u37 (R u21 Z2716 21) 37),Z3941,(R u96 Z1647 96)⟩⟩,⟨⟨Z175,(R u37 Z1971 37),(R u57 Z3112 57),Z4097⟩,⟨Z784,Z2344,Z3564,Z784⟩,⟨(R u85 Z1112 85),(R Z2619 u19 19),Z3864,(R u85 Z1112 85)⟩,⟨Z1712,Z2797,(R Z3964 u90 90),Z1712⟩⟩,⟨⟨Z378,Z2022,(R (R Z3232 u47 47) u64 64),Z4124⟩,⟨(R u96 Z819 96),Z2413,Z3663,(R u96 Z819 96)⟩,⟨(R u96 Z1216 96),Z2658,Z3896,(R u96 Z1216 96)⟩,⟨Z1798,Z2841,Z4001,Z1798⟩⟩,⟨⟨Z530,Z2054,Z3302,Z4141⟩,⟨(R u91 (R u83 Z967 83) 91),Z2450,Z3761,(R u91 (R u83 Z967 83) 91)⟩,⟨(R u21 Z1449 21),Z2681,Z3920,(R u21 Z1449 21)⟩,⟨(R Z1865 u108 108),Z2911,Z4029,(R Z1865 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1911 37),(R u57 Z3010 57),Z4083⟩,⟨Z694,(R (R (R (R Z2219 u75 75) u105 105) u108 108) u123 123),Z3439,Z4164⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93),Z2565,Z3826,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93)⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2753,Z3948,(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩⟩,⟨⟨Z186,(R u101 Z1986 101),(R Z3179 u64 64),Z4101⟩,⟨Z795,(R u106 Z2361 106),Z3587,Z795⟩,⟨(R u21 Z1144 21),(R (R Z2641 u113 113) u123 123),Z3874,(R u21 Z1144 21)⟩,⟨(R u106 Z1749 106),Z2811,Z3971,(R u106 Z1749 106)⟩⟩,⟨⟨Z404,Z2029,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4128⟩,⟨(R u21 (R u1 Z836 1) 21),Z2420,Z3680,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u96 Z1223 96),Z2662,Z3904,(R u96 Z1223 96)⟩,⟨Z1811,Z2855,Z4011,Z1811⟩⟩,⟨⟨(R u28 Z582 28),Z2060,(R u96 Z3306 96),Z4146⟩,⟨(R u91 (R u83 Z971 83) 91),(R (R Z2459 u47 47) u64 64),Z3775,(R u91 (R u83 Z971 83) 91)⟩,⟨Z1518,Z2685,Z3927,Z1518⟩,⟨(R Z1870 u108 108),(R u57 Z2917 57),Z4033,(R Z1870 u108 108)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R u101 Z1936 101),(R (R Z3073 u44 44) u64 64),Z4087⟩,⟨Z724,(R u101 Z2304 101),Z3517,Z724⟩,⟨(R u21 Z1083 21),(R (R Z2591 u113 113) u122 122),Z3835,(R u21 Z1083 21)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z2768,Z3953,(R u96 (R Z1658 u92 92) 96)⟩⟩,⟨⟨Z261,(R u101 Z1998 101),(R Z3184 u64 64),Z4106⟩,⟨(R u96 Z809 96),(R u106 Z2368 106),Z3620,(R u96 Z809 96)⟩,⟨(R u85 (R u83 Z1168 83) 85),Z2650,Z3878,(R u85 (R u83 Z1168 83) 85)⟩,⟨Z1765,Z2815,Z3980,Z1765⟩⟩,⟨⟨Z473,Z2043,Z3292,Z4132⟩,⟨Z897,Z2426,Z3721,Z897⟩,⟨(R u28 Z1299 28),Z2666,Z3911,(R u28 Z1299 28)⟩,⟨Z1825,(R Z2880 u64 64),Z4020,Z1825⟩⟩,⟨⟨(R (R Z613 u75 75) u108 108),(R u106 Z2161 106),(R u96 Z3310 96),Z4150⟩,⟨(R u91 (R u83 Z982 83) 91),Z2465,Z3782,(R u91 (R u83 Z982 83) 91)⟩,⟨(R u96 Z1541 96),Z2689,Z3932,(R u96 Z1541 96)⟩,⟨(R u101 Z1891 101),(R u57 Z2924 57),(R Z4040 u90 90),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨Z160,(R u101 Z1941 101),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4092⟩,⟨(R (R Z775 u75 75) u95 95),Z2329,Z3525,(R (R Z775 u75 75) u95 95)⟩,⟨(R u85 Z1106 85),Z2600,Z3860,(R u85 Z1106 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2777,Z3958,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z331,Z2016,(R (R Z3207 u122 122) u125 125),Z4110⟩,⟨(R u96 Z813 96),(R u106 Z2374 106),Z3654,(R u96 Z813 96)⟩,⟨Z1195,Z2654,Z3882,Z1195⟩,⟨Z1774,Z2832,Z3990,Z1774⟩⟩,⟨⟨Z516,Z2048,(R u96 Z3297 96),Z4137⟩,⟨Z904,Z2430,Z3756,Z904⟩,⟨(R u28 Z1410 28),Z2676,Z3916,(R u28 Z1410 28)⟩,⟨(R Z1843 u44 44),Z2889,Z4025,(R Z1843 u44 44)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3325,Z4154⟩,⟨(R u83 Z1016 83),(R Z2482 u108 108),Z3787,(R u83 Z1016 83)⟩,⟨Z1569,Z2693,Z3937,Z1569⟩,⟨(R u101 Z1896 101),(R u57 Z2948 57),(R Z4044 u90 90),(R u101 Z1896 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R u37 Z1906 37),(R u57 Z3000 57),(R Z4049 u90 90)⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R (R Z2193 u44 44) u47 47),Z3339,Z4161⟩,⟨(R u21 Z1045 21),Z2541,Z3820,(R u21 Z1045 21)⟩,⟨(R u96 Z1648 96),(R u37 (R u21 Z2720 21) 37),Z3943,(R u96 Z1648 96)⟩⟩,⟨⟨Z176,(R u37 Z1974 37),(R u57 Z3117 57),Z4098⟩,⟨Z786,Z2345,Z3568,Z786⟩,⟨Z1128,Z2626,Z3866,Z1128⟩,⟨Z1724,Z2802,Z3967,Z1724⟩⟩,⟨⟨Z400,Z2023,(R Z3233 u64 64),Z4125⟩,⟨(R u96 Z820 96),Z2414,Z3665,(R u96 Z820 96)⟩,⟨(R u96 Z1217 96),Z2659,Z3897,(R u96 Z1217 96)⟩,⟨Z1799,Z2842,Z4003,Z1799⟩⟩,⟨⟨(R Z533 u27 27),Z2056,(R u96 Z3303 96),Z4143⟩,⟨(R u83 Z968 83),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3762,(R u83 Z968 83)⟩,⟨(R u21 Z1461 21),Z2682,Z3922,(R u21 Z1461 21)⟩,⟨(R Z1866 u108 108),(R u57 Z2914 57),Z4030,(R Z1866 u108 108)⟩⟩⟩,⟨⟨⟨Z61,(R u101 Z1932 101),(R u57 Z3011 57),Z4084⟩,⟨Z697,(R (R (R (R Z2220 u75 75) u105 105) u108 108) u123 123),Z3458,Z4165⟩,⟨Z1076,Z2567,Z3827,Z1076⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z2764,Z3949,(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩⟩,⟨⟨Z187,(R u101 Z1987 101),(R Z3180 u64 64),Z4102⟩,⟨Z804,(R u106 Z2362 106),Z3598,Z804⟩,⟨(R u21 Z1145 21),Z2647,Z3875,(R u21 Z1145 21)⟩,⟨(R u106 Z1752 106),Z2812,Z3974,(R u106 Z1752 106)⟩⟩,⟨⟨Z405,Z2030,(R (R Z3262 u95 95) u123 123),Z4129⟩,⟨(R u21 (R u1 Z849 1) 21),Z2421,Z3716,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u96 Z1225 96),Z2663,Z3905,(R u96 Z1225 96)⟩,⟨Z1814,Z2856,Z4013,Z1814⟩⟩,⟨⟨(R Z587 u44 44),Z2061,Z3307,Z4147⟩,⟨(R u83 Z972 83),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3776,(R u83 Z972 83)⟩,⟨Z1519,Z2686,Z3928,Z1519⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),(R Z4036 u90 90),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1937 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4088⟩,⟨(R (R Z771 u75 75) u95 95),(R u101 Z2311 101),Z3519,(R (R Z771 u75 75) u95 95)⟩,⟨(R u21 Z1085 21),(R (R Z2592 u113 113) u122 122),Z3854,(R u21 Z1085 21)⟩,⟨Z1659,Z2769,Z3954,Z1659⟩⟩,⟨⟨Z262,(R u101 Z1999 101),Z3204,Z4107⟩,⟨Z810,Z2369,Z3635,Z810⟩,⟨Z1182,Z2651,Z3879,Z1182⟩,⟨Z1770,Z2823,Z3981,Z1770⟩⟩,⟨⟨Z476,Z2044,(R u96 Z3294 96),Z4133⟩,⟨Z898,Z2427,Z3733,Z898⟩,⟨(R Z1313 u25 25),Z2667,Z3913,(R Z1313 u25 25)⟩,⟨(R Z1839 u44 44),(R Z2881 u64 64),Z4021,(R Z1839 u44 44)⟩⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3319,Z4151⟩,⟨(R u83 (R Z985 u81 81) 83),Z2475,Z3783,(R u83 (R Z985 u81 81) 83)⟩,⟨(R u96 Z1542 96),Z2690,Z3933,(R u96 Z1542 96)⟩,⟨(R u101 Z1892 101),(R u57 Z2926 57),(R Z4041 u90 90),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨Z161,(R u37 Z1959 37),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4094⟩,⟨Z777,Z2332,Z3534,Z777⟩,⟨(R u85 Z1107 85),Z2615,Z3861,(R u85 Z1107 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2790,Z3959,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z334,Z2017,(R (R Z3209 u122 122) u125 125),Z4111⟩,⟨Z814,Z2379,Z3656,Z814⟩,⟨Z1201,Z2655,Z3883,Z1201⟩,⟨Z1782,Z2837,Z3993,Z1782⟩⟩,⟨⟨Z519,Z2050,(R u96 Z3299 96),Z4138⟩,⟨Z922,Z2432,Z3758,Z922⟩,⟨(R u28 Z1414 28),Z2678,Z3917,(R u28 Z1414 28)⟩,⟨(R Z1844 u44 44),Z2907,Z4026,(R Z1844 u44 44)⟩⟩,⟨⟨Z621,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3327,Z4155⟩,⟨(R u83 Z1018 83),(R Z2484 u108 108),Z3789,(R u83 Z1018 83)⟩,⟨Z1573,Z2696,Z3938,Z1573⟩,⟨(R u101 Z1898 101),(R u57 Z2950 57),(R Z4045 u90 90),(R u101 Z1898 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u37 Z1907 37),(R u57 Z3001 57),Z4079⟩,⟨Z671,(R (R Z2195 u44 44) u47 47),Z3399,Z4162⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2562,Z3821,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 Z1652 96),(R u101 (R u85 Z2736 85) 101),(R Z3944 u90 90),(R u96 Z1652 96)⟩⟩,⟨⟨Z184,(R Z1983 u47 47),(R u57 Z3118 57),Z4099⟩,⟨Z790,(R u106 Z2356 106),Z3570,Z790⟩,⟨Z1129,(R u83 Z2630 83),Z3868,Z1129⟩,⟨Z1728,Z2803,Z3968,Z1728⟩⟩,⟨⟨Z401,Z2025,(R (R Z3234 u47 47) u64 64),Z4126⟩,⟨(R u96 Z822 96),Z2416,Z3668,(R u96 Z822 96)⟩,⟨(R u96 Z1219 96),Z2660,Z3900,(R u96 Z1219 96)⟩,⟨Z1800,Z2850,Z4006,Z1800⟩⟩,⟨⟨Z565,Z2058,Z3304,Z4144⟩,⟨(R u83 Z969 83),(R (R Z2457 u44 44) u47 47),Z3763,(R u83 Z969 83)⟩,⟨Z1500,Z2683,(R Z3923 u90 90),Z1500⟩,⟨Z1867,(R u57 Z2915 57),Z4031,Z1867⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R u101 Z1933 101),(R u57 Z3013 57),Z4085⟩,⟨Z698,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3491,Z4166⟩,⟨(R u21 Z1077 21),(R (R Z2588 u113 113) u122 122),Z3829,(R u21 Z1077 21)⟩,⟨(R u96 (R Z1656 u95 95) 96),Z2765,Z3951,(R u96 (R Z1656 u95 95) 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u101 Z1988 101),(R Z3181 u64 64),Z4104⟩,⟨(R u96 Z806 96),(R u106 Z2366 106),Z3611,(R u96 Z806 96)⟩,⟨(R u85 (R u83 Z1156 83) 85),Z2648,Z3876,(R u85 (R u83 Z1156 83) 85)⟩,⟨(R u106 Z1755 106),Z2813,Z3977,(R u106 Z1755 106)⟩⟩,⟨⟨Z459,Z2031,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4130⟩,⟨Z883,Z2424,Z3718,Z883⟩,⟨(R u96 Z1226 96),Z2664,Z3906,(R u96 Z1226 96)⟩,⟨Z1817,Z2859,Z4015,Z1817⟩⟩,⟨⟨Z602,(R u57 Z2076 57),(R u96 Z3308 96),Z4148⟩,⟨(R u91 (R u83 Z979 83) 91),(R (R Z2461 u44 44) u64 64),Z3778,(R u91 (R u83 Z979 83) 91)⟩,⟨(R Z1521 u32 32),Z2687,Z3930,(R Z1521 u32 32)⟩,⟨(R u101 Z1889 101),(R u57 Z2921 57),(R Z4037 u90 90),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨Z156,(R u101 Z1938 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4089⟩,⟨(R Z772 u75 75),(R u101 Z2317 101),Z3521,(R Z772 u75 75)⟩,⟨Z1102,(R Z2593 u122 122),Z3858,Z1102⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2770,Z3956,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z287,(R u101 Z2000 101),(R (R Z3205 u122 122) u125 125),Z4108⟩,⟨(R u96 Z811 96),(R u106 Z2372 106),Z3652,(R u96 Z811 96)⟩,⟨Z1189,Z2652,Z3880,Z1189⟩,⟨Z1771,Z2824,(R Z3983 u90 90),Z1771⟩⟩,⟨⟨(R u106 Z498 106),Z2045,Z3295,Z4134⟩,⟨Z901,Z2428,Z3737,Z901⟩,⟨(R u28 Z1408 28),Z2674,Z3914,(R u28 Z1408 28)⟩,⟨Z1841,(R Z2884 u64 64),Z4022,Z1841⟩⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3321,Z4152⟩,⟨Z989,Z2476,Z3784,Z989⟩,⟨Z1546,Z2691,Z3935,Z1546⟩,⟨(R u101 Z1894 101),(R u57 (R Z2929 u25 25) 57),(R Z4042 u90 90),(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨Z172,(R u37 Z1961 37),(R u57 Z3106 57),Z4095⟩,⟨Z779,Z2333,Z3546,Z779⟩,⟨(R u85 Z1109 85),(R Z2616 u19 19),Z3862,(R u85 Z1109 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2792,Z3960,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z335,Z2019,(R Z3210 u122 122),Z4112⟩,⟨(R u96 Z815 96),Z2409,Z3658,(R u96 Z815 96)⟩,⟨(R Z1203 u32 32),Z2656,Z3885,(R Z1203 u32 32)⟩,⟨Z1785,Z2838,Z3997,Z1785⟩⟩,⟨⟨Z521,Z2051,(R u96 Z3300 96),Z4139⟩,⟨(R (R (R Z930 u66 66) u81 81) u90 90),Z2434,Z3759,(R (R (R Z930 u66 66) u81 81) u90 90)⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2679,Z3918,(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,⟨Z1848,Z2909,Z4027,Z1848⟩⟩,⟨⟨Z622,Z2170,Z3328,Z4156⟩,⟨(R u83 Z1019 83),(R Z2486 u108 108),Z3791,(R u83 Z1019 83)⟩,⟨(R (R Z1574 u27 27) u32 32),Z2697,Z3939,(R (R Z1574 u27 27) u32 32)⟩,⟨(R u101 Z1901 101),(R u57 Z2951 57),(R Z4046 u90 90),(R u101 Z1901 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
