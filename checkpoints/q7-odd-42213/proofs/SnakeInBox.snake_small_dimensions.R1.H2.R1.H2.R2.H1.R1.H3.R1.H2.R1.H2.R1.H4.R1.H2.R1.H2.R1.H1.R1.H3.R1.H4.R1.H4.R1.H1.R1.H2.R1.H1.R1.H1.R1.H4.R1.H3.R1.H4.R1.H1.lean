import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 522450545680875540) (lf 139103322218709) (lf 3162431)) (node (lf 10134659219) (lf 1432179870104240174) (lf 9003074083391570215076) (lf 138550545711156)) (node (lf 4362346513) (lf 127007486173319) (lf 2023651) (lf 4362346513)) (node (lf 1433773) (lf 51132995510293) (lf 9445872513899808129212) (lf 1433773))) (node (node (lf 13221666949) (lf 855785096216887446) (lf 123710025162959) (lf 3293515)) (node (lf 5704425477) (lf 17114325167) (lf 1908841) (lf 139652204838996)) (node (lf 55528894308389) (lf 5436448837) (lf 8389566517) (lf 55528894308389)) (node (lf 11611185293) (lf 47834326425623) (lf 9445881521099733975230) (lf 11611185293))) (node (node (lf 13356032135) (lf 16845873339) (lf 53332622934096) (lf 3285391)) (node (lf 14429642887) (lf 141300197695649) (lf 139104127590573) (lf 1884262)) (node (lf 56627600613383) (lf 6376005711) (lf 17114783975) (lf 56627600613383)) (node (lf 16040583343) (lf 15101272277) (lf 3260675) (lf 16040583343))) (node (node (lf 9731956871) (lf 4094074925) (lf 15436906723) (lf 105564391079976)) (node (lf 6241624097) (lf 15369674949) (lf 1007735) (lf 6241624097)) (node (lf 468396903785332744) (lf 15101206673) (lf 17114816731) (lf 468396903785332744)) (node (lf 797232803100295312) (lf 68725718605909) (lf 3227943) (lf 797232803100295312)))) (node (node (node (lf 1204357) (lf 101716973625493) (lf 53332690034775) (lf 3178821)) (node (lf 14161207443) (lf 140200686117051) (lf 61029808365639) (lf 123158187999296)) (node (lf 6509830161) (lf 14564335815) (lf 2056403) (lf 6509830161)) (node (lf 1417261) (lf 522468140014665748) (lf 69827243663423) (lf 1417261))) (node (node (lf 2617319431) (lf 1107989974287171734) (lf 15101321423) (lf 3293521)) (node (lf 117110136283283) (lf 292768064666468384) (lf 7047258153) (lf 1753174)) (node (lf 10773348923201055662084) (lf 7315497029) (lf 16980549861) (lf 10773348923201055662084)) (node (lf 1433647) (lf 531476438915366934) (lf 141304359002337) (lf 1433647))) (node (node (lf 2751537159) (lf 9224227824150620029082) (lf 53332488618016) (lf 3187075)) (node (lf 1543675913) (lf 9445602264933595480224) (lf 69826438291535) (lf 2080894)) (node (lf 11342766215) (lf 7449862223) (lf 2023655) (lf 11342766215)) (node (lf 35737416622121) (lf 8255152219) (lf 3178761) (lf 35737416622121))) (node (node (lf 26939175837705) (lf 106115557187765) (lf 57731139018789) (lf 125355600674856)) (node (lf 414364153214566412) (lf 125907840311429) (lf 1007699) (lf 414364153214566412)) (node (lf 92919941079177) (lf 5704933395) (lf 68727731888189) (lf 92919941079177)) (node (lf 1378133375302656018) (lf 68725987057749) (lf 3162411) (lf 1378133375302656018)))) (node (node (node (lf 2483101701) (lf 9002857885867424759956) (lf 69825498701903) (lf 3342661)) (node (lf 172051) (lf 12953575599) (lf 4353900032388126785574) (lf 138551351017536)) (node (lf 15100813457) (lf 1044949476048404616) (lf 1728691) (lf 15100813457)) (node (lf 4094009381) (lf 8117540287063797563540) (lf 572024230805094462) (lf 4094009381))) (node (node (lf 4764917767) (lf 12953526441) (lf 17114587355) (lf 3309923)) (node (lf 1237015) (lf 35738154827808) (lf 15638241449) (lf 126458870415456)) (node (lf 99517145063557) (lf 15906513101) (lf 16443547829) (lf 99517145063557)) (node (lf 4228243495) (lf 8191327264458147414166) (lf 141304291885280) (lf 4228243495))) (node (node (lf 9740061023700435124228) (lf 68723839311931) (lf 8302034753247350751392) (lf 105562780467216)) (node (lf 1476558856) (lf 55531042086981) (lf 140203773452495) (lf 1476558856)) (node (lf 15503581351) (lf 14966972559) (lf 8389615707) (lf 15503581351)) (node (lf 35737416605713) (lf 14832853147) (lf 3244301) (lf 35737416605713))) (node (node (lf 7674638247921714299016) (lf 139101174472885) (lf 4280113054993776934948) (lf 139649252048936)) (node (lf 999903581619568790) (lf 56630687948871) (lf 679987) (lf 999903581619568790)) (node (lf 8560118009301034123428) (lf 14430150867) (lf 563013732344234044) (lf 8560118009301034123428)) (node (lf 1532083) (lf 68725718556749) (lf 3309867) (lf 1532083)))) (node (node (node (lf 9463472261) (lf 12819308711) (lf 12913288357382577635406) (lf 3162443)) (node (lf 172037) (lf 17114325179) (lf 9076870068535266394278) (lf 125358553464916)) (node (lf 1351717) (lf 181425459019852) (lf 958549) (lf 1351717)) (node (lf 11879686309) (lf 9003002018649834291348) (lf 4686022498755334094910) (lf 11879686309))) (node (node (lf 13355786375) (lf 4094124083) (lf 17114587343) (lf 3342701)) (node (lf 1237139) (lf 106115557171377) (lf 68726792429613) (lf 126459138850916)) (node (lf 125906229436549) (lf 15906480269) (lf 974935) (lf 125906229436549)) (node (lf 12819243183) (lf 9076798001593970114710) (lf 3187075) (lf 12819243183))) (node (node (lf 11342520453) (lf 68723839311925) (lf 9445746396616225063072) (lf 1179664)) (node (lf 12550627475) (lf 1459221259950268420) (lf 131407076245678) (lf 12550627475)) (node (lf 1384489) (lf 53331750395921) (lf 13946306041455445753914) (lf 1384489)) (node (lf 106114751783081) (lf 9224371956933029675162) (lf 3178789) (lf 106114751783081))) (node (node (lf 1204243) (lf 1135012671898730668) (lf 9003074085041039229124) (lf 123157382692916)) (node (lf 1318945) (lf 15503843527) (lf 2007267) (lf 1318945)) (node (lf 8560118009301034107016) (lf 14430134419) (lf 139104127525053) (lf 8560118009301034107016)) (node (lf 270245118056103956) (lf 123709890978005) (lf 3244337) (lf 270245118056103956))))) (node (node (node (node (lf 155655) (lf 99517816152213) (lf 139103322218701) (lf 3211583)) (node (lf 10403094675) (lf 1432213954964701230) (lf 9003074085041038983332) (lf 139650057355316)) (node (lf 6509830161) (lf 1035945575865442438) (lf 2023635) (lf 6509830161)) (node (lf 1532077) (lf 522468140014780484) (lf 9335178535360133824700) (lf 1532077))) (node (node (lf 13221798021) (lf 1107989974287270054) (lf 140202833862871) (lf 3342667)) (node (lf 5704687637) (lf 1581121) (lf 7047274597) (lf 123159664394326)) (node (lf 55528088969221) (lf 6241787981) (lf 7852564565) (lf 55528088969221)) (node (lf 15906218149) (lf 52232641372183) (lf 9445881521099197104318) (lf 15906218149))) (node (node (lf 7305658333200028598407) (lf 16845889723) (lf 436900847076114464) (lf 3309935)) (node (lf 1761431) (lf 7121298999747529801888) (lf 130307430383788) (lf 138553901154406)) (node (lf 1324083581899038726) (lf 7449747535) (lf 17114783959) (lf 1324083581899038726)) (node (lf 16040452239) (lf 123159866687700) (lf 3293443) (lf 16040452239))) (node (node (lf 11745239183) (lf 68723570810925) (lf 1876069) (lf 116559507521576)) (node (lf 6241296397) (lf 14295801989) (lf 974931) (lf 6241296397)) (node (lf 468400752277372936) (lf 1728595) (lf 17114816699) (lf 468400752277372936)) (node (lf 1466419) (lf 6241869909) (lf 3260711) (lf 1466419)))) (node (node (node (lf 9798992004) (lf 134702591025301) (lf 69825498701915) (lf 3195205)) (node (lf 14161240211) (lf 12953575599) (lf 61029808136231) (lf 125357211287616)) (node (lf 6510092321) (lf 15638077639) (lf 2056371) (lf 6510092321)) (node (lf 3288703013) (lf 121510599237843) (lf 69827243532351) (lf 3288703013))) (node (node (lf 4764803079) (lf 1107989973884518550) (lf 17114603743) (lf 3162451)) (node (lf 117110136283269) (lf 35738289143856) (lf 15638257893) (lf 138552827412566)) (node (lf 10773348927599370608644) (lf 5167947789) (lf 16980549845) (lf 10773348927599370608644)) (node (lf 3288719399) (lf 531472590289027094) (lf 141304359002305) (lf 3288719399))) (node (node (lf 1140924421) (lf 1548349) (lf 123710025212065) (lf 3219847)) (node (lf 2214780937) (lf 9445602264933327044768) (lf 69826438291503) (lf 139654889193596)) (node (lf 15503532199) (lf 16040730831) (lf 2023639) (lf 15503532199)) (node (lf 26941189333009) (lf 6376087635) (lf 3211529) (lf 26941189333009))) (node (node (lf 44533509398537) (lf 139101174472891) (lf 59930162274341) (lf 126455112319016)) (node (lf 10805797015) (lf 125908377182341) (lf 1007667) (lf 10805797015)) (node (lf 128104447402149) (lf 6107619411) (lf 563017031416119388) (lf 128104447402149)) (node (lf 1482931) (lf 6510321749) (lf 3195179) (lf 1482931)))) (node (node (node (lf 4630585349) (lf 9002839869819446395028) (lf 69825364451415) (lf 3211591)) (node (lf 3556941843) (lf 140200686117039) (lf 4353927054535982366758) (lf 139650862661696)) (node (lf 15101075617) (lf 1044953874094915720) (lf 9224480056518695862450) (lf 15101075617)) (node (lf 3020201997) (lf 9003002018649834406036) (lf 572024230804963390) (lf 3020201997))) (node (node (lf 4765048839) (lf 106115288703145) (lf 140202699579599) (lf 3178861)) (node (lf 5838659603) (lf 106115691421873) (lf 128108541542568) (lf 1835104)) (node (lf 125906229469349) (lf 14832738501) (lf 16443416757) (lf 125906229469349)) (node (lf 7449468967) (lf 9076798002144061571222) (lf 141304291655872) (lf 7449468967))) (node (node (lf 9731907719) (lf 8389107771) (lf 9445746397716005191840) (lf 116557896908816)) (node (lf 2147663880) (lf 46734412128261) (lf 140203773452463) (lf 2147663880)) (node (lf 127005338427527) (lf 16040714383) (lf 8389615675) (lf 127005338427527)) (node (lf 35737416572945) (lf 16846151899) (lf 3277079) (lf 35737416572945))) (node (node (lf 7674638256168252850316) (lf 139101174472877) (lf 4280131071041755185188) (lf 105565196386356)) (node (lf 999903581619568782) (lf 56630687883271) (lf 4501537042519412064306) (lf 999903581619568782)) (node (lf 8560081976655523119240) (lf 14698586323) (lf 141304224653533) (lf 8560081976655523119240)) (node (lf 1466515) (lf 6241820749) (lf 3326251) (lf 1466515)))) (node (node (node (lf 13221568645) (lf 12416508055) (lf 123710025195735) (lf 3195211)) (node (lf 434197) (lf 1564847) (lf 9076843046387410583718) (lf 126458065109076)) (node (lf 29140078370853) (lf 1794255) (lf 958517) (lf 29140078370853)) (node (lf 12685025453) (lf 1761367) (lf 140204578824383) (lf 12685025453))) (node (node (lf 11208351879) (lf 8254890043) (lf 1843297) (lf 3162479)) (node (lf 14429642899) (lf 106115557171361) (lf 1639370194458083372) (lf 1867876)) (node (lf 810742502202318980) (lf 8707854109071898083468) (lf 8523800679) (lf 810742502202318980)) (node (lf 16040468655) (lf 123709622509781) (lf 3195139) (lf 16040468655))) (node (node (lf 11342585993) (lf 4362575917) (lf 6913040483) (lf 138548129792016)) (node (lf 14698111123) (lf 14295867589) (lf 139654017433774) (lf 14698111123)) (node (lf 26940786663461) (lf 1513254010252525584) (lf 17114833147) (lf 26940786663461)) (node (lf 106114751783057) (lf 1810525) (lf 3227941) (lf 106114751783057))) (node (node (lf 1543675923) (lf 1564735) (lf 9003074085041039229092) (lf 125356405981236)) (node (lf 270353) (lf 15503909063) (lf 2007251) (lf 270353)) (node (lf 385069) (lf 981902380739747986) (lf 9445872513900345131228) (lf 385069)) (node (lf 522450545680990244) (lf 139103322218715) (lf 3326257) (lf 522450545680990244))))) (node (node (node (node (lf 141838207991812) (lf 103916265447589) (lf 139103053717709) (lf 3277119)) (node (lf 14161191059) (lf 12953575611) (lf 1892455) (lf 116561118134336)) (node (lf 6510092321) (lf 14027382981) (lf 2023603) (lf 6510092321)) (node (lf 1532079) (lf 522468140014780436) (lf 9445872510601273245884) (lf 1532079))) (node (node (lf 1105927) (lf 1107989974287270038) (lf 15101321431) (lf 3211601)) (node (lf 5704687637) (lf 35738356260897) (lf 57731273498665) (lf 125358687682646)) (node (lf 55528894341157) (lf 7315529805) (lf 7852564533) (lf 55528894341157)) (node (lf 15906349229) (lf 531476438915366982) (lf 9445881518900173848766) (lf 15906349229))) (node (node (lf 1122313) (lf 12550824091) (lf 53332622934048) (lf 3342703)) (node (lf 14429642887) (lf 9445602264933595545776) (lf 138554371571884) (lf 139653412798566)) (node (lf 1324114368627269638) (lf 6375989319) (lf 2089207) (lf 1324114368627269638)) (node (lf 8781505959783715618958) (lf 6376104027) (lf 3326211) (lf 8781505959783715618958))) (node (node (lf 13892722831) (lf 8389107765) (lf 59930162520133) (lf 117659019165736)) (node (lf 270233571573268492) (lf 15369543813) (lf 974899) (lf 270233571573268492)) (node (lf 468400752277356552) (lf 5839167571) (lf 2072701) (lf 468400752277356552)) (node (lf 3959857203) (lf 8389369947) (lf 3309863) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 6936804533563976614036) (lf 53332690001999) (lf 3227973)) (node (lf 7748434236364146507923) (lf 1581247) (lf 4353927054535982596166) (lf 126456722931776)) (node (lf 53330676293649) (lf 1044953874766020804) (lf 1859795) (lf 53330676293649)) (node (lf 4094042157) (lf 134704470204565) (lf 69826438225983) (lf 4094042157))) (node (node (lf 1543626759) (lf 12953526453) (lf 140202699612375) (lf 3211615)) (node (lf 98966046916740) (lf 35738289143840) (lf 128108608659625) (lf 139652339056726)) (node (lf 99517413531813) (lf 7315628109) (lf 16980549813) (lf 99517413531813)) (node (lf 4228259887) (lf 531476438915268630) (lf 141304358772929) (lf 4228259887))) (node (node (lf 2751537157) (lf 35738222026805) (lf 123709890961569) (lf 3342715)) (node (lf 17593662603272) (lf 9445602263833815416992) (lf 1648378493358686254) (lf 17593662603272)) (node (lf 127004935774343) (lf 16040714439) (lf 2056315) (lf 127004935774343)) (node (lf 35737416622097) (lf 6376087579) (lf 3326217) (lf 35737416622097))) (node (node (lf 2951623176328392572936) (lf 139100906021045) (lf 4280131071041755430980) (lf 1376296)) (node (lf 14966595735) (lf 1026937276964839556) (lf 811091) (lf 14966595735)) (node (lf 128105521160359) (lf 5839151123) (lf 563017031416119356) (lf 128105521160359)) (node (lf 12550840499) (lf 6510321741) (lf 3244331) (lf 12550840499)))) (node (node (node (lf 4630683653) (lf 9002857884217955877012) (lf 69825364418639) (lf 3227975)) (node (lf 5704425491) (lf 17114341567) (lf 131407143297191) (lf 117661971955796)) (node (lf 123708011454609) (lf 1044953874766020744) (lf 1024117) (lf 123708011454609)) (node (lf 7315234853) (lf 9002984002601856041108) (lf 572024230268092478) (lf 7315234853))) (node (node (lf 10134560903) (lf 105565532881064) (lf 14967038159) (lf 3195245)) (node (lf 5838659591) (lf 106115691323553) (lf 1941613) (lf 138553498501216)) (node (lf 125905424130181) (lf 15906480325) (lf 1040503) (lf 125905424130181)) (node (lf 7449600047) (lf 9076770979996205891734) (lf 141304157438144) (lf 7449600047))) (node (node (lf 11342520455) (lf 35738221977645) (lf 9445746397716005126304) (lf 123154966773776)) (node (lf 2147647496) (lf 55531042021381) (lf 131407143362735) (lf 2147647496)) (node (lf 15503515783) (lf 1712209) (lf 8523833435) (lf 15503515783)) (node (lf 11215841098488869093392) (lf 14967070875) (lf 3326231) (lf 11215841098488869093392))) (node (node (lf 7674638256168252850312) (lf 139100905971885) (lf 128108474425509) (lf 116560312827956)) (node (lf 999903581619536014) (lf 1468229558850871302) (lf 2023669) (lf 999903581619536014)) (node (lf 8560118005452542083208) (lf 14295916691) (lf 141304224653501) (lf 8560118005452542083208)) (node (lf 1482805) (lf 8389369941) (lf 3178801) (lf 1482805)))) (node (node (node (lf 11074117765) (lf 12013854871) (lf 140202833862875) (lf 3244363)) (node (lf 696341) (lf 17114325167) (lf 9076870068535266164902) (lf 1736788)) (node (lf 55528357437477) (lf 14631420108) (lf 8389566565) (lf 55528357437477)) (node (lf 15906250925) (lf 52232641470535) (lf 9445881521099734106334) (lf 15906250925))) (node (node (lf 11208417415) (lf 4228341811) (lf 53332690051153) (lf 3211631)) (node (lf 14429642899) (lf 141300197728433) (lf 1639378441399271468) (lf 138553766936676)) (node (lf 1026915284316102788) (lf 1695823) (lf 8523800663) (lf 1026915284316102788)) (node (lf 12819226791) (lf 14564384981) (lf 3227907) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 68723839311917) (lf 194620404039779) (lf 139647641436176)) (node (lf 14698373275) (lf 15369609413) (lf 958547) (lf 14698373275)) (node (lf 26940786647049) (lf 15101206735) (lf 16980599003) (lf 26940786647049)) (node (lf 106114751766697) (lf 53332555817045) (lf 3309861) (lf 106114751766697))) (node (node (lf 5570207763) (lf 69823350956091) (lf 8707908163813707907236) (lf 126455917625396)) (node (lf 532513) (lf 14430036103) (lf 2007219) (lf 532513)) (node (lf 483373) (lf 1744981) (lf 9445872513900345131196) (lf 483373)) (node (lf 522450545680990228) (lf 139103053766869) (lf 3227955) (lf 522450545680990228))))) (node (node (node (node (lf 1106053) (lf 103916265447573) (lf 1826911) (lf 3350935)) (node (lf 10403111059) (lf 12953575611) (lf 61029942616135) (lf 117660629778496)) (node (lf 4362346513) (lf 14564253893) (lf 2056419) (lf 4362346513)) (node (lf 12483674284) (lf 522464291522641940) (lf 2089087) (lf 12483674284))) (node (node (lf 1543577607) (lf 1107986675349635222) (lf 140202833862863) (lf 3244369)) (node (lf 46732801122309) (lf 35738221944865) (lf 7047274537) (lf 126458199326806)) (node (lf 55528894275589) (lf 6241755205) (lf 7852433461) (lf 55528894275589)) (node (lf 15906218125) (lf 423386199232135190) (lf 9408965512754617893054) (lf 15906218125))) (node (node (lf 1140924423) (lf 16845856923) (lf 53332622835744) (lf 3252619)) (node (lf 2214780949) (lf 9445602264933595545760) (lf 1957999) (lf 2064508)) (node (lf 11745435815) (lf 7449731143) (lf 16577781975) (lf 11745435815)) (node (lf 1450033) (lf 6241869907) (lf 3350935) (lf 1450033))) (node (node (lf 13892968591) (lf 8389107757) (lf 55531981545509) (lf 123156577386536)) (node (lf 414348759649124364) (lf 125908377247941) (lf 1007715) (lf 414348759649124364)) (node (lf 97318121824421) (lf 6107603027) (lf 68727732019293) (lf 97318121824421)) (node (lf 3557187603) (lf 53332555767885) (lf 3326247) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 9002857885867424759972) (lf 69825498701911) (lf 3293509)) (node (lf 1220629) (lf 17114341567) (lf 4353927054535982596134) (lf 1572928)) (node (lf 12953329809) (lf 972891882010476680) (lf 1859763) (lf 12953329809)) (node (lf 7315267629) (lf 9003002018649834406084) (lf 572024230805094494) (lf 7315267629))) (node (node (lf 2617434119) (lf 12416622761) (lf 14967070935) (lf 3318163)) (node (lf 116558232961156) (lf 35738289045536) (lf 15638257833) (lf 125359358771296)) (node (lf 125905692598437) (lf 14027432133) (lf 16443547861) (lf 125905692598437)) (node (lf 7449485359) (lf 9076798002144061571270) (lf 141304224555201) (lf 7449485359))) (node (node (lf 2751602697) (lf 4362575931) (lf 9445746397716005191888) (lf 98965710602256)) (node (lf 2147663892) (lf 1613893) (lf 1648386740299874350) (lf 2147663892)) (node (lf 11745419399) (lf 16040845519) (lf 8523849851) (lf 11745419399)) (node (lf 35737416605737) (lf 14967087323) (lf 3195149) (lf 35737416605737))) (node (node (lf 6493974569610265067656) (lf 106115557138605) (lf 4280131071041755430948) (lf 138549740404776)) (node (lf 855771900466610318) (lf 1630279) (lf 811059) (lf 855771900466610318)) (node (lf 6789194545579406164104) (lf 12470404365078758055954) (lf 563017031415988284) (lf 6789194545579406164104)) (node (lf 12148170899) (lf 8389402717) (lf 3260715) (lf 12148170899)))) (node (node (node (lf 4630814725) (lf 9002857885867424645268) (lf 12913288357932669026382) (lf 3342663)) (node (lf 46732801122323) (lf 1564859) (lf 9076870068535266394310) (lf 123159530176596)) (node (lf 123158188531856) (lf 1044953874766004360) (lf 958565) (lf 123158188531856)) (node (lf 7315365933) (lf 9003002017000365523092) (lf 572022031244836926) (lf 7315365933))) (node (node (lf 11208302727) (lf 4228358203) (lf 17114587351) (lf 3309933)) (node (lf 1252047976952643590) (lf 141300197744817) (lf 68726792429645) (lf 139653010145376)) (node (lf 125906229502117) (lf 15906611405) (lf 974951) (lf 125906229502117)) (node (lf 11879702695) (lf 9076798002144061472918) (lf 3162371) (lf 11879702695))) (node (node (lf 9731907717) (lf 4362575925) (lf 9445746397715736690848) (lf 125353990062096)) (node (lf 1270064576834265106) (lf 1459212463857246212) (lf 140203773255855) (lf 1270064576834265106)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 8523833403) (lf 1035923583082487942)) (node (lf 11215908654132681342992) (lf 14698569883) (lf 3244315) (lf 11215908654132681342992))) (node (node (lf 7674638256168252833928) (lf 864795044787683500) (lf 130307766132901) (lf 117659824472116)) (node (lf 999903581216882830) (lf 14430101703) (lf 2056437) (lf 999903581216882830)) (node (lf 8560118009301034123400) (lf 14698602707) (lf 141304224522429) (lf 8560118009301034123400)) (node (lf 29140480991253) (lf 8389369933) (lf 3211569) (lf 29140480991253)))) (node (node (node (lf 11074183301) (lf 12819161239) (lf 15101321435) (lf 3260747)) (node (lf 3556941829) (lf 2089151) (lf 9076870067985174806694) (lf 138552693194836)) (node (lf 29139809902597) (lf 1679437) (lf 8389566549) (lf 29139809902597)) (node (lf 12684992677) (lf 52232641470487) (lf 9445881521099734106302) (lf 12684992677))) (node (node (lf 13355901063) (lf 12819341499) (lf 53332690051105) (lf 3244399)) (node (lf 1237127) (lf 141300197695665) (lf 139104127590605) (lf 139653278580836)) (node (lf 1368103) (lf 5436465223) (lf 7986798679) (lf 1368103)) (node (lf 16040452263) (lf 15101272279) (lf 3252619) (lf 16040452263))) (node (node (lf 112161729912964) (lf 8389140541) (lf 15504023779) (lf 98967321215016)) (node (lf 119859250946194) (lf 13758931077) (lf 958515) (lf 119859250946194)) (node (lf 468400752277372964) (lf 15101206733) (lf 16980598971) (lf 468400752277372964)) (node (lf 106114751766673) (lf 6510321755) (lf 3211559) (lf 106114751766673))) (node (node (lf 5570224147) (lf 69823350956079) (lf 9003056068993060733092) (lf 1474612)) (node (lf 794657) (lf 15503777927) (lf 2056439) (lf 794657)) (node (lf 163831125229612) (lf 51132995624981) (lf 9445872513900345000124) (lf 163831125229612)) (node (lf 522446697188851732) (lf 123709890928845) (lf 3309875) (lf 522446697188851732))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88611085050451 0x85a114c0a3019d 0x892106c20d09fa 0x153c2c946cd83d6) (w 0x1b461b283a88d9f 0xa261448293030d 0x1b4e27184e90b25 0xe9a36ac4af0621)) (q (w 0x16021d3c3ad09c6 0x7f21d6c58509ee 0x13e424145818146 0x143c24c447d88fa) (w 0x107c18e44838a0a 0xea22c2c42909f3 0xe4236bc4e509e2 0xe4a1c8c39909f6))) (q (q (w 0xe66295857b0a12 0x1b66295855b0af5 0x15ba36dc3650709 0x140c1db46dd8a9e) (w 0x108417b83b18762 0x2ac1718394876f 0x95c04d81fc8dbf 0x37a370c4f109ba)) (q (w 0x178a371c1f303e2 0x44c34845e38c82 0xa440c346e58d6a 0x116c2464287850e) (w 0x156c2d5857e8523 0x1ba6325861a8dcf 0x882375c55b0afd 0xa7c11246ed853e)))) (q (q (q (w 0x152c11246ef8a8a 0x1bce37786928de3 0x163a37ac2fb0769 0x13a42c746f78a9e) (w 0xe2628c83888df3 0xb6c1c746fb87d6 0x1bfe2ad857c8dfb 0x1baa380c2fd0761)) (q (w 0x157c12446eb8b52 0x1c1628282108e07 0x7e2383c1dd030d 0x164a0fcc20109be) (w 0x18bc31042018a6a 0x137e0bf83190be2 0x1c2605481ef0421 0x892385c2fd0015))) (q (q (w 0x9c42bf470d84f6 0x17ca388c52d0e1f 0x8922f9c17f0b8e 0x52411047138a8a) (w 0xd941c34715851a 0x1c6614a80f48e2f 0x61a38dc4ef08e1 0xcbc18a471d8abe)) (q (w 0x171c2ea471f8626 0x1c860cc81868bab 0x1272391c2fd0769 0x51c110449d8a92) (w 0xa6614c81868e4b 0x11c2393c28d0449 0x12d41d6472988b6 0x1c5e28c87168e57))))) (q (q (q (q (w 0x89a396c5550b25 0xf62397c5030a22 0x13c41c347318aba 0x17c62f8817e8e67) (w 0x1c621e8c3d108a5 0x89a38cc1130856 0x9942b747358a96 0xb8423f473787de)) (q (w 0x1cee2ad859c8e73 0x17b439ec6470b79 0x9d40c3473f800a 0x1cf430e474184da) (w 0x3da39ec319000a 0x18723a1c2250dc6 0x103c1d247458c8e 0x12fc23c47478a7a))) (q (q (w 0x17162e385c48e93 0x11b22e3c1ef0119 0x61a3a5c38309da 0x84c1088297033e) (w 0x144a3a6c1eb0d9a 0x7c40c3474f83e2 0x1d4e2a7856a8ea3 0xfac3aac0a50709)) (q (w 0x158c0c347578a4e 0x16fc2de80048eb3 0x16fe28f856e8b7b 0x1d6e0de81b70589) (w 0x1d760ff84f10709 0x1d7e0de81b70591 0x16fa3b0c04f01a5 0x17cc32245bf84b2)))) (q (q (q (w 0x1d9605880ce8ec7 0x8923b3c3290ad5 0x1dae0a887698ea2 0x5fa3b6c1eb041d) (w 0x13ac0fe473f8e7e 0x28c28f85bf04b2 0x17b62f6817e8b7f 0xc623b7c4e708d9)) (q (w 0x9a40c3461d8c3a 0x1dce274856e8ee3 0x7fa3bac04501a9 0x67c10847778e66) (w 0x149c05181fe8ef3 0x1df6260847a8ef7 0xe0a3bfc4eb0b25 0x16dc002478187ce))) (q (q (w 0xfac1c245b78b72 0x1e0e1f584448b73 0xe9a3c2c0ff0889 0x59c16147878162) (w 0x1e2e20384448f13 0x167a3c6c08f019d 0x9f43b1478f8ab6 0x163c2c981b5099a)) (q (w 0x1e4602280d28ec7 0x169a3c9c2eb08fd 0x27c06a4795853e 0x7f4275856e8f2f) (w 0x1e6e0f182248f33 0x1e761ba81f30a25 0x1b6a3cfc14b0cc1 0x29429387a187d6)))))) (q (q (q (q (q (w 0x1e961b883b28f47 0x91612382450a25 0x106418c86e90c59 0x10661378770848f) (w 0x1142374c19f04f1 0x3f41584771884a 0x13bc23747a784be 0x1b6a3d5c1ff0f53)) (q (w 0x1eb629080a507ea 0x1ebe1d584ed0919 0xb2c16381db0831 0x142c0cc820e8f63) (w 0x1d23d9c19d0afa 0xfd41c247b580c6 0xddc20d83ae8f6f 0x2f41bc83b48f73))) (q (q (w 0x108c2d047bb8a96 0x123a3dec54b051e 0x192c30547bf88b6 0x1bce05886f28c17) (w 0x60c0f6813d041d 0x1f0e1a684da8f83 0x132626484cb09bd 0x55a265c45f0931)) (q (w 0x14443978225037a 0x1f1e1af84588f8b 0xbbc24f47c98806 0x2c411347cb898e) (w 0x1ba23e7c13f0f9b 0x1ba61098211047e 0x106414381b70595 0x77c14347d184de)))) (q (q (q (w 0x7123e9c2c7059a 0x1f4414381db00c6 0x7163e9826f0832 0x1b723e8c1510445) (w 0x1f561ed86dd8a2a 0x16bc2bf8401015d 0x1b3e29a86ce8faf 0x1f662a2828f0445)) (q (w 0x1ef23d2c3bb0f49 0x14541c247bd8b5a 0x1da3edc3f506ca 0x1c823eec1870342) (w 0xe424d47218372 0x85c0f687208fbf 0x1eda10bc2cd0422 0x14e436847218a32))) (q (q (w 0x17162e280048fc3 0x1aea3f1c4230761 0xa7414c47e58952 0x14c409c82128533) (w 0x1fa6263859e8fcf 0x89a3f5c1bf0445 0x6f60f586cd037a 0x1fb627f855f030e)) (q (w 0x1b323f7c5490fa1 0x9ec36747f18a92 0x1de410947f3880e 0x1fd60e986588ef3) (w 0x8823fbc27b0445 0xa6436641b7836e 0x1fee22d84908ff3 0x1fe23a6c1bd0e99))))) (q (q (q (q (w 0x151436647f98a8a 0xb8409e47fd851e 0x200610983950fff 0xe4a401c03d0445) (w 0x9ac0c348058802 0x6ec3c7480784e6 0x142c2cf4809900e 0xa2c0db82ca9017)) (q (w 0x20361468220836f 0xb6418c87450c19 0x15ec28384808e8b 0x9c410b82c6901f) (w 0x168c27f85a4842f 0x16963db86c68b47 0x68600e81a10279 0x1ff21dbc3bf076d))) (q (q (w 0x2fc38a47b7845a 0x1ce629787388e2b 0x1e4a3bec5290ef9 0x14a440747938a5e) (w 0x1ece13a87b28ffb 0x1f4a3b5c5490ed5 0x140c3e2480f821e 0x204629f84928f8b)) (q (w 0x712404c2bd1011 0x170c00241c5821e 0x16ee2dd80048b87 0x5fa002c5c10009) (w 0x17ac0bf45c18bd2 0x5fe2f7817e8bd3 0x7a22f5c5fd03d1 0x186418c41e98bfe)))) (q (q (q (w 0x17f630d83188bdf 0xc622ffc61f0631 0x188c18c46198c42 0xdbe315836e8633) (w 0x156222ec63108b9 0x192430045598c9a 0x186e324863a8c03 0x17ba2e0c6490b81)) (q (w 0x19241b745ef8c92 0x173e32585ce86df 0x16ea30fc64b0c69 0x192c2f445bb8c96) (w 0x17f632585fc8bd3 0x17822edc6470bb5 0x191c30645e18c8e 0x185632386148c1b))) (q (q (w 0x122f5c6470bd5 0x19040bf40058c82 0x17fe32085fe82ff 0x18a2307c62f0c1d) (w 0x18bc2e146218c5e 0x186631786188b87 0x17322f3c6070bcd 0x181c2fd45cd8c0e)) (q (w 0x181e11887148bf7 0x882311c52d0f65 0xacc40446298ed6 0x18ae27781fe8567) (w 0x11ca317c1210f55 0x1c6c0fd46318242 0xb8c00546358242 0x10041c9839106ea))))))) (q (q (q (q (q (q (w 0x79439f463b8a56 0x7f408f864183ce 0x149431a464783f2 0x192612b82b08c6b) (w 0x52c325c5490935 0x1c560d2857e8c9b 0xcd4284871b8986 0xe6429583930722)) (q (w 0x9e410843998802 0x9e628585630ef2 0x1a622b1c2990e25 0x137a3b5c5190a2e) (w 0x11bc238818f0652 0x1ece09882128f57 0x9e2404c52d03d6 0x128c360427989ee))) (q (q (w 0x1cbc0a4800a9027 0x1c6e38d857a8e5f 0x205628a85170d79 0x205e28b851b0cf5) (w 0x2066090852503f5 0x201c15982930595 0xace14582ca8527 0x1f4e3e9880703b6)) (q (w 0xe5a40dc4fd0afd 0xa4c163481d859e 0x207e00f820e8527 0x61c3e0c7c103da) (w 0xb3416386230372 0xd9c39e4821842e 0x27406a482386d2 0x209e0d184c2904b)))) (q (q (q (w 0x7f2414c0491045 0x67438e47338e66 0x168238ec3ad0afe 0x14b4410482b8ab6) (w 0x68c09e482184e2 0x142c1078211003e 0x84209ec3ad0afe 0x61a3e0c1ed0f82)) (q (w 0x1cb20efc1df03b6 0x26406a472d8816 0x142e980b6905b 0x23605d808c800b) (w 0x20a205dc09d0709 0x27406a8385009a 0x27406745d387d6 0x8b406187269053))) (q (q (w 0x13ca393c54b03d6 0x3e43b2482f88ca 0x20ce20584449063 0x1f3c067483587ba) (w 0x150c41547cf82be 0x20e6116876c906f 0x111241dc5370919 0x157c2bf483d87ba)) (q (w 0x21060328072907f 0x16ac21b8295106d 0x20ce1ef88329087 0xbf4422c0a90015) (w 0x11bc09182d6908f 0x1f3a424c51708da 0x1db41088119011e 0x1f3e2a581eb045a))))) (q (q (q (q (w 0x39a425c4e71091 0x2ac00540e78122 0x213e20286fc909b 0x20aa428c0910b85) (w 0x8b416148538b56 0x215e116822490ab 0x215242cc7270d15 0xef41d94855851a)) (q (w 0x30c21b885b86e2 0x304380485d8a96 0x217e14682ca8e03 0x91a430c3bd0725) (w 0x218e36e856f0aa2 0xb5a060c0c10e45 0x1c8e0b28473009a 0x94c432c5530add))) (q (q (w 0x21a62a185a690cf 0x164236fc5330dbd 0x165a435c1ad035e 0x16da436c1ad035e) (w 0x11ac0698161005e 0xe0c02780a1012a 0x18841b3835b070a 0x12f431986370bde)) (q (w 0x112422283250682 0x21be28b818f01fe 0x852438c5fd0c49 0xbc0b0487383d6) (w 0x209243ac04901a6 0xd042e94877809e 0x21c6438835a8ba7 0x3fc22485d30889)))) (q (q (q (w 0x145c437874b05a2 0x12f430f85f690df 0x187e0c7832503ae 0x17be2f786330979) (w 0x13342c74879831e 0x62c3d584e708b6 0x17dc31e81d702fa 0x17042fa487b8bfa)) (q (w 0x63c25e487d83ae 0x7ac116821090ff 0x220e42d869c9103 0x220a442c29f1055) (w 0x101c441c54b0186 0x222600a80d4910f 0x3fc222886f110d 0x2dc2ea831890df))) (q (q (w 0x17ac2f640b790ea 0x13342c845d5847a 0x31405e800a8bd7 0xd0412984de9117) (w 0x14d4435840b0892 0x15ac25b86dd031a 0x13ca446c5170a9e 0x15c2447c4cd08b6)) (q (w 0x224e25c8891831a 0x174e28b85d30891 0x174c25b82d10e95 0x18841ad45d38a2e) (w 0x219244ac5f10c43 0x219c43e486584a2 0x1a1244bc5171126 0x7ac11682150a66)))))) (q (q (q (q (q (w 0x23c44cc119041a 0x39a44dc0d502c2 0x18942e785bb00ba 0x39e026804906b6) (w 0xd6e2de862706b5 0xf3412580e71135 0xd0428b824710c6 0x1dbc2b540e78892)) (q (w 0x39a123c4b70642 0x91c44988970356 0x39e28b80ff0892 0x112412383411129) (w 0x39c0e4851710ca 0x39e28b80ff1126 0x21d21e6c51710cd 0x92c04c85bd1132))) (q (q (w 0x145c1e685ed10c6 0x354069807b011e 0x39c02781d30396 0xd0444685d3048e) (w 0x21bc44980ff0892 0x1242073c7850a2e 0x6ac3df41cb8062 0x28406a41af835e)) (q (w 0x116c2374247809a 0x208a2e7c517079b 0x174e1c2838905a2 0x189611684190419) (w 0xd14313c3490919 0x218e02688888edf 0x21be29682711101 0x17e20e5c02f0395)))) (q (q (q (w 0xc8416b45f98b7a 0x222621b86ca9103 0x223629687410429 0x18960f586250d22) (w 0x8b429682710ed9 0x35404786249127 0x224c3db86ca8c4b 0x225e14e878e912b)) (q (w 0x75c2fb83ed0bf9 0x62c0ae86250352 0xcb42f748998232 0x17be3d5846f02fa) (w 0x1eae193832d08e5 0x226e30e80910b79 0x13340be82810b21 0x17ec321886b03ae))) (q (q (w 0xc6430c84e70c0a 0x21e42e7846f0bfe 0x14d428b88990f56 0x5f620883c5087e) (w 0x1401680e300d9 0x2da016c07b0246 0x35403d802d0f56 0x10440be804f01a6)) (q (w 0x145c21f843d078a 0xf1c03e836e805b 0x30c115406d86fe 0xd0c447407d8a96) (w 0x1b42c9858f0baa 0x17d42ab807b0c36 0x75c43e80d301aa 0x21b40fa818b02ba))))) (q (q (q (q (w 0xf74305888080db 0xd0c266887b0c7a 0x11cc27388630b1e 0x187c03685cf08de) (w 0xc8c29a886d0a2e 0xdc4430406d888e 0x14b443b868500f7 0x18940de822d0d22)) (q (w 0x23c06980b10a96 0x17ba05bc04f01aa 0x9ec396859309ce 0x4640b0813f0456) (w 0xd5c06980b1016e 0x3fc223806d009e 0x152c0f5802d10da 0x14d407383db0a2e))) (q (q (w 0x21241c0846c805b 0x142c2bf406d8a2e 0x38e1968878816f 0xab413e83ed09bd) (w 0x35404788730496 0x724085811902ba 0x10441e2852d039e 0x9f431e85ea82fb)) (q (w 0x173c27384df0bfa 0x14d428b87ab08de 0x1044071817d03af 0x73c0e480e7078a) (w 0x17cc31c417d805a 0x139c2c7436f90fe 0x137c1a1806d06ff 0xdbc2f9861107be)))) (q (q (q (w 0x21cc12582ad04fa 0x4640ae80d5011e 0x111c19181cf0392 0x1cb221ec5350216) (w 0x17ae1b780e304fa 0x11bc2e784e70ec5 0x17ae29a85170bd6 0x9f4273836f08dd)) (q (w 0x17ac1a185970b1e 0x17ae19185350a2e 0x14b40be8447087a 0x73c0e4810b01ce) (w 0x116c036417d805a 0x9f42ab8591099a 0x187426f863d0c1a 0x1ea036c5350bfa))) (q (q (w 0xf9c03dc69f0a66 0x57406a808f00da 0xf1420880e303ae 0x73c0e4810b07b6) (w 0x9f42ab820080db 0x11b41a1837e81c7 0xe04071836f09be 0x354299869f106a)) (q (w 0xc8c2f5815d087a 0x145c0be806d088e 0x724085853501ce 0x1a3a016c02d039e) (w 0x5f6364806d8b56 0xcb423641d78d8e 0x10f6299869e86ff 0x72a2f5c3eb1105)))))))) (q (q (q (q (q (q (q (w 0xe5a2f7c53708b6 0x173c0a245f586e2 0x17fe29b87fa8bf7 0x39c2f584370d91) (w 0x134416402d805a 0x111c1a1858e8bd7 0x9f4156460b8822 0x186e0f588568c1b)) (q (w 0xb607383ef0059 0xed436f88470725 0x2c41b883bd01cf 0x2182312c54b0c3f) (w 0x1d8e1b880cf011e 0x189629683db0c4a 0x1af431283eb0d31 0x189601683ef01fe))) (q (q (w 0x2f400583bd0dbd 0x152c42d8371018a 0x1fc1c247fb8d32 0x124412482d812a) (w 0x42c123882d000a 0x1fec28c810b1052 0x21640858445080e 0x2242016c02d0c4a)) (q (w 0x21d42fd4625831e 0x178c08e819702be 0x178e30186050bd2 0x186425e884b0c15) (w 0x182431983df07da 0xa0c29a85c10be2 0xabc15882370bc6 0x5142f386108b83)))) (q (q (q (w 0x1eac43a85cf0e46 0x170408e819702be 0x5922e0c2b10a2e 0x1bd22f1c123009a) (w 0x1efa2f3c371077a 0x10dc44145fb8a6e 0x1704157827f0d92 0x170601683eb07de)) (q (w 0x39a21ec52d0879 0x1a141b883bd0a96 0x1c8e2a5861a81cf 0x17d23d5c43d01ce) (w 0x21bc005868505c6 0x10f403d80c5017a 0x17d6426868480f7 0x1eac058878d00f5))) (q (q (w 0x2f42fa807a8f57 0xf6c21e80e7018a 0x10643e7407b87de 0x1ec21e87ab0516) (w 0x170401683ef07b6 0x9ec2c9402d87d6 0xb607f802c80f7 0x39e01688870889)) (q (w 0x1d2a2e0c5110765 0xd6a2fac321064a 0x3541b48049009e 0xd042fa809d070a) (w 0x145c1238449088a 0xb607f80e7005a 0x1d8a073c4110b25 0x1aea1adc5330c3e))))) (q (q (q (q (w 0x1914266402d805a 0x19161f484448c3f 0x1243a5c82d0009 0xfac04e80d5019e) (w 0xd6c3b58699048e 0x12a425386b90a8e 0x1e2c1d7435b805a 0x2ea3b1c371077a)) (q (w 0x101c1dc878b86c6 0x1dac34c84450186 0x151c1ad83db0ec6 0x12a425386b905f6) (w 0x1832016c0ff005a 0x73c2f8425184a2 0x9fc157435b8392 0xb601686a88c1b))) (q (q (w 0x164c2ca853b0999 0xa0e30282828a77 0x7bc05487791001 0x302302c6df0a66) (w 0x155c29d40c18a96 0x17f426f863d04fa 0x165c27085948a77 0x16561a0844489c3)) (q (w 0x18722cbc3ef0889 0x1bba31ec4110816 0xf6c22247638186 0x1ec40e084188f57) (w 0x1964087880f038a 0x1ec617b831c838b 0xac23e7c3710dbd 0xbb418947fb84ba)))) (q (q (q (w 0x6c18642ed8e3e 0x2a41ca401b862a 0x200640f82108e3f 0x1cec407c1c109b1) (w 0x7ac3b1481f906e 0x1f4614d87d0904b 0x19a2414c34b09b5 0x2743904669845e)) (q (w 0x6be0d782ae906f 0x18da3b7c76f088d 0x18de25d82d90c1e 0x12322cac5950891) (w 0x1dbc423c343067e 0x7460e882b08edf 0xe22424c1470445 0x15b2425c2d50142))) (q (q (w 0x18cc25d484d84b2 0x1d400c805e8977 0xd7422b401980e6 0x85a039c42900bf) (w 0xe4210bc5af0a5a 0x151414946338802 0xdc3ef4293851e 0xa4e2d582928fbf)) (q (w 0x1ffa42bc5ab0f1d 0x14e41d447ff85c6 0x16dc30482d890b3 0x214e2a2885290c3) (w 0x2a3f5c1c10fd5 0xed2431c0b9017e 0x14fc368486d86e2 0x1ffe3ff839090eb)))))) (q (q (q (q (q (w 0x1f6243bc0ab1089 0x202e0a884d31016 0xb123c1c0ff0f05 0xdc41c74879833a) (w 0x16843f5875890f7 0xb0a3f5c2990b46 0xe3a0efc10f03be 0x1ffa43ec3c105c2)) (q (w 0x10041d647ff8782 0x1f4e08a87d290ff 0xac2441c0c510d9 0x1142312c25d0c4a) (w 0x10841ae844f0582 0xf141e583848583 0xe3c01083928797 0x221e07f80ce8043))) (q (q (w 0x3fc224488f813a 0x226604d80ce9123 0x27437d489d81fe 0x227e08284448df7) (w 0x7f2450c0a50e2d 0x44422848a384ae 0x134417c8496914b 0x41415648a78a82)) (q (w 0x22ae12f82ac9153 0xe52451c0a51145 0x1bd21cac52f05c2 0x9cc2be46f58a8e) (w 0x22b626085290ab6 0x22be04d826503f9 0xaba402c52b1009 0x203c2d048b183a6)))) (q (q (q (w 0x14ac427459d8b3a 0x1c02407c371077a 0xf6c3c24435886a 0x22ce07e82ac909f) (w 0x109438048b584be 0xf461ea83d0916f 0xe4245cc04f01a9 0x40415848bb85c2)) (q (w 0x22f621484508203 0x1c3a398c41b0e61 0x15841ec470f8b5e 0x1df245fc373083a) (w 0xb8443d41998332 0x23061bb83b290f7 0x5d2461c2570559 0xa7c11541758296))) (q (q (w 0x231e2a5822a918b 0x89a3cac5450f29 0x21e437f48c98296 0x7ac298821290f3) (w 0x23162a288c49197 0x842466c09d0e2d 0x4cc46548cf845e 0xa3442948d1845e)) (q (w 0x234e02b830e90a7 0x83a46ac1bb09b5 0x1c1a46bc13303da 0x1524111470783b2) (w 0x236e1b283aa91b3 0x1d3a2f3c5470bcd 0x8c09d474f8a92 0x12440d9814291bb))))) (q (q (q (q (w 0x117c32641b3891a 0xfec1bb873091bf 0xd741af831c86ef 0x69411f81868e63) (w 0x7f2470c57f0af6 0x14bc43d46418c82 0x1cde2a7873690f7 0x237a471c2630add)) (q (w 0xffc37e44ad895a 0x237e0ca85708dfb 0x70e0e1835309b1 0x98e13188df03f5) (w 0x1eca46fc28b1091 0x1f3a472c5330156 0x4142cb47cf877a 0x1f462a487d08b2f))) (q (q (w 0x33a3bac0fd0ee9 0x6e40b848e781fa 0x51c14d822091d3 0x23b604e87da91d7) (w 0x1b6a265c1510995 0x1be41d446db8a32 0x100c261857c8df3 0x23c609b877c91df)) (q (w 0xe561b883bd0729 0x1812479c12d02e1 0x9a446b460586ea 0x35246bc2330a62) (w 0xb841cb48f581f6 0xbfc24d48f78a5e 0x7c4111414d829a 0x1cae125872a91f3)))) (q (q (q (w 0x1d1a44fc40f113d 0x182e305833f09d2 0x1be2265c5490995 0x2c428783a70f96) (w 0x103c2a482210446 0x17fe25185fe91f7 0x22b245bc3bf116d 0xef443d48ad8b56)) (q (w 0x2026117880890f7 0x17ba2fdc4a30bf5 0x14bc43e45ef8946 0x220e2a5888290fb) (w 0x18ea387c52d0e1d 0x1494318463b8782 0x9e62ad82788c63 0xb022e7c4a30b9d))) (q (q (w 0x148439b42c1877e 0x1cce29387328e6f 0x1dca2fac5230be9 0x150c40f477389ba) (w 0x4f6296813c903f 0x1f4a405c5491015 0x14fc3d747d38b5e 0x236e29c88da8f5f)) (q (w 0x18ba47ec1071161 0x15143f5462f8a4a 0x1be629e86f88fd7 0x17d247dc53911f5) (w 0xa7440545f58646 0x152c39783b49017 0x4b4449472f8f76 0xf741f3831891ff))))))) (q (q (q (q (q (q (w 0x214604c88509203 0x7fa481c51b03f9 0x16a439d4905824e 0x241e23085128e77) (w 0xeaa484c3350759 0x2212485c36d0166 0x17e40ea48858a8a 0x2436146861a8bf3)) (q (w 0x243e2ad85450a25 0x1cf2488c0b30751 0xe94059873d85e2 0x18b420b487590ea) (w 0xf841c144178bfa 0x18b62e288610632 0x244e1f887670705 0x169a48ac18b0255))) (q (q (w 0x65425e491789a6 0x13b426e847108da 0xa34118822089bb 0x8c40a587d89233) (w 0x2476051862e9237 0x742467c1eb119d 0xbec3dc41d1820e 0xb8c46947b98a8e)) (q (w 0x1554209858e91a7 0x185e30b82f4923f 0x2486209841509bd 0x22122c0c1e50b01) (w 0xc8c22249238b52 0x13943bf4323888e 0x170c2f2814289cb 0x24960a381868eff)))) (q (q (q (w 0x13fc285855f044e 0x1442db85c8924f 0x17b42f081428b93 0x152c05e83b29253) (w 0xccc484492b86f2 0x242609081fe8667 0x13ac2a781fd0d05 0x5fc141492d8ade)) (q (w 0x146c09281fa82ff 0x24be117876c8507 0x24c620684090c39 0x1d42396c53d0e59) (w 0x24ce1108563028e 0x1e661fa80a50f31 0x228a49ac2990b4d 0x152446448a38a4e))) (q (q (w 0x24de11788e49193 0xbd249cc3e90709 0x23da30ac61d0c2a 0x37a49dc0cf011e) (w 0x185a043c0f3010e 0xbbc3c340f38b8a 0x237423c46178456 0x150442b478788f6)) (q (w 0x237608282ae90af 0x100429583710041 0xa0e12a82828043 0x7ac111493d9252) (w 0x6440cb846e927f 0x250e27e82229283 0x8aa4a2c0c30761 0x83a4a3c27b0162))))) (q (q (q (q (w 0x220a4a4c4f50a0a 0x55e1de81570082 0x15b2441c0a30e65 0x4640fc494b8a9e) (w 0x253e1b18384929b 0x5924a8c01f0275 0x6ca4a9c11d039e 0x116c29b85ef0746)) (q (w 0x2cc04a80d092ab 0x48c16a847092af 0x50417985fe92b3 0x257620a831892b7) (w 0x170a3b8c3bf0ee1 0x1b6a4afc0d5009a 0x17124b0c7e1018e 0x1b324b1c0b3016a))) (q (q (w 0x25843224965845e 0xfbc3c2464587d2 0x25a607d805092cf 0x112242fc23110bd) (w 0xd8422a496b87da 0x25be0e8805092db 0x25c62a580c30f49 0x25ce13f827d0be1)) (q (w 0x191a489c3651225 0xc62323c1f90236 0x146c3cc4975868e 0x25de08283228f33) (w 0x25e60d881b5091d 0x22c20fdc15b03f5 0x13c43ab410d821a 0x2d406848b19146)))) (q (q (q (w 0xcc0b1497b8092 0x258c1d582f50056 0x25f62fe83190c26 0x91a4bfc7db0cdd) (w 0x96c4b9498181fa 0xd6c27089838562 0x10541d280e3068e 0x2cc05a83190b86)) (q (w 0x3f436480cf12c6 0xb542d286eb07c6 0x14e4359866d0d76 0xc9c1ed820b040e) (w 0x14640478385070e 0x10ac491420b86ca 0x1bac4b986c89247 0x92c12d85c3130b))) (q (q (w 0xabc15880b3016a 0x169429680fd019e 0x14641c283db0d66 0x22342d2498786ca) (w 0x1dc03a81a100c6 0x261c3fa83610222 0x1aec04e838705aa 0xd9428c86b30cda)) (q (w 0x1de105807583d6 0x44414b87dd0ed9 0x1964296874106c2 0x9ec04788fd0b4a) (w 0x15243668075037a 0xd9428c86b30cda 0x8e4155407580ee 0xe0a03bc1e9047a)))))) (q (q (q (q (q (w 0x13ca0f4c2d106fe 0xbc4313420b8792 0x258c18c823990ea 0x256c07e83e3019e) (w 0xe14193853908b6 0x14641b2838705aa 0xe941a386f686ff 0x41c0284627882a)) (q (w 0x16f411c861c8fbb 0xdfc360423986ca 0x223607e80d486ff 0x13cc0d885690555) (w 0x170c2ef8077028a 0x59405a84670b76 0xd944ab80d102c6 0x14b44c241b185aa))) (q (q (w 0xac4363824b04b6 0x2cc05a85c3055e 0xe141ed80fd019e 0x23f628c86b306ca) (w 0x4fc279846702bd 0xac446280770ad2 0x32c03bc6c90b86 0xd1c3f086f70166)) (q (w 0xb541c28539068a 0x12428c8365070e 0x32c20a80768ad3 0x15a41d583a50166) (w 0x6c41f0804912fa 0x7d429c81eb11fa 0xe1c16a8385064e 0x1de242851906ca)))) (q (q (q (w 0x1dc0e3877500e9 0x116203ac46306fe 0x14643d040778222 0x1d405888e68197) (w 0x2d411c40758196 0x3f41f180cf0166 0xe141c383270a72 0x6c622d83650a32)) (q (w 0x1d604e80750cd9 0x1a4a1bfc4b90ad9 0x12cc18844598b26 0xd941f183848ad3) (w 0x7a411c809d0a32 0x14e428c845b12b2 0x1f8405a80b306ca 0x1e862a4861a8eeb))) (q (q (w 0x23f614686e70d8a 0x25f634489230d25 0x14b44be827111f9 0x261629c858e91fb) (w 0x1ac4486c5491219 0x26142a6868f0e1e 0x2c403a83eb11fa 0x3cc1a3838507b6)) (q (w 0x2d428c838705aa 0xe943ba87e10166 0x1a424c2c3650a72 0x24363ed86c3121a) (w 0x1f840588075130a 0x6ac0a247758eea 0x1dd24c2c16102ca 0xd842b44775813a))))) (q (q (q (q (w 0x261e32886890ad3 0x21bc449801f015d 0x261e1be8987015f 0x1c8432d85690d69) (w 0x13c177843f130e 0x255c1d580cf008a 0xb3c11c80790166 0x14e41c283870796)) (q (w 0x12143ba807508c6 0x116c0f4895912b6 0x1e604e851906ca 0x33c2b4c9631201) (w 0x14641c2843f081a 0x124068465b86ca 0xbd24abc9630b8a 0x255c30983ab0006))) (q (q (w 0xbd618c85fd12c6 0x10541d580b111f9 0x14e417a865b068a 0xe1419383db0796) (w 0x14641b2838705aa 0xeac058890c8c27 0xbd41b28539068a 0xf2c19382d50c26)) (q (w 0x14e428c8385070e 0xcc0b0461386ca 0x1e404e86128067 0x19ba03cc0750eea) (w 0xf84309c6670e1e 0xb544b182391202 0xd941c2838707b6 0x116c27f80b50166)))) (q (q (q (w 0xa3430d85490cd6 0xbc40f4809d0162 0x186c2a4866b08b6 0x1f841d280b1051a) (w 0x19841b285390a32 0x4f20f4c07900ea 0x25fc11cc2710b5e 0xf6c16a865b0cce)) (q (w 0xd9428c8385070e 0x1e4330822d08c6 0x1d604e81e900ea 0x218203cc539123d) (w 0xc9c05a81e98166 0x2312335c9810c37 0x154c2b6477583d6 0xe1c335868e8aa7))) (q (q (w 0xd9428c83850cd7 0x5ec0a248fd8fc2 0x261448a812b02c6 0x1d404e88fc828b) (w 0x23f6138885482f7 0x4fc406c22d1019 0x186c009801702c2 0x2c428c8385070e)) (q (w 0x5ec04e83650fc2 0x3f4347417b80ea 0xe1403a866a921b 0x4fc40683650a32) (w 0x7a4009801702c2 0xc9c4bd80750162 0xd9428c8385070e 0xd1402687448cd7))))))))) (q (q (q (q (q (q (q (q (w 0xc9c33583ab01a2 0x14641c283870796 0x5ec03a83650a72 0x19ae442869282f7) (w 0x24560b0891502c5 0x21820bdc09d02f5 0x2d4446891f8026 0xc9c03a87e10166)) (q (w 0xd9428c8385070e 0xd14009874492b3 0x3524bfc3ab01a2 0x196c21f89818026) (w 0x14641b28387070a 0x258c4ae8670887f 0x35433780131246 0x10fc33380fd0e42))) (q (q (w 0x14e44ac83cb12fe 0xe141c3832700ea 0x196e0bd83650a32 0xc9c36883cb12fd) (w 0x25661b28385070e 0xfac39084ff0c25 0x2c4116828d0d9a 0xf6c32d866112b2)) (q (w 0xd9429c8519070a 0x1d604e817b00ea 0x1b120bdc6ef0d05 0x184e11385490a8a) (w 0x13ac112827b0b31 0x1a343bd854903c6 0x21d4090897d068e 0xe9433986910632)))) (q (q (q (w 0x260c157459986ca 0x260e071865b86b6 0x1a0433c89230d05 0x262612b81f8930f) (w 0x3f44c189870242 0xc9c05883e30b32 0x255c05a85c3070a 0xe1c3f080b30a72)) (q (w 0x21843ed851906ca 0xc9c3f080b50166 0xd9428c8385070e 0x260e07081f88b33) (w 0x1bb4275827b08b1 0x1166339877b0442 0x116415381f90cfd 0x91c0b08165027e))) (q (q (w 0xe1c2cc8013002e 0x2c41b285390a32 0x28c33f42a78fc2 0x1d411a82a708b3) (w 0x7e40cb84bc854f 0x18e433f891d0242 0xe1c19387e112c6 0x186c1b28519070a)) (q (w 0x14641c283870fc2 0x65e04e87db06ca 0x6422a835109f1 0x1ff432784bf06c2) (w 0xb24139813b01f6 0x19ec340828d0b5e 0x260c00cc0f90cf2 0x5943ed81c707b6))))) (q (q (q (q (w 0xe1c16782d5002e 0x2840268247070a 0x14641538197001a 0xbd20cbc07506ca) (w 0x19cc4c384150362 0xe1419383cb0a72 0x6c628c8365070e 0xc6406784150de5)) (q (w 0x79c4ab80e104ae 0x4843bd81f903c6 0xe141c383270796 0x3860d883650a32) (w 0x6c64bd81e912fd 0xc9c1e5853901c2 0xd9428c8385070e 0x1d40cb82350fb6))) (q (q (w 0xc9c1e581b081c3 0x6c61b28385070e 0x7a64b1895d130d 0x13c07c896d0c9d) (w 0x16bc0f480d1019e 0xf2c20386790d02 0xe141c3832707b6 0x12f20f4c51906ca)) (q (w 0x79c4a089570c72 0x484232877b03f2 0xe1c19381e9123a 0x14e40d88365070a) (w 0x1d407087db0a32 0x19ca070c09d032e 0x1f6c00c41b181fa 0xf6c123800d0362)))) (q (q (q (w 0x71c16a8385059e 0x2841c3801702ca 0x13403a851906ca 0x12344c2401981c2) (w 0x137c2f483490bbe 0x6340b081650356 0x1dec0fc84ef03ca 0x5c1d181650032)) (q (w 0xe1c1e580d1064e 0x4050804d070a 0x14e428c819701c2 0x14642dc401986ca) (w 0xc6419f844680eb 0x32c05080c712c6 0x1f841b28539074a 0x384168878081c3))) (q (q (w 0x32c0638519107a 0x2182070c3650fc2 0xe0c22181658642 0x3840a282f11202) (w 0x16ec2e185df0bba 0x28406380c912c6 0x2d405985190196 0xd9429c83a50fc2)) (q (w 0x10fa064c3650eae 0x6600c80c9013a 0x32612a812503f1 0x80427083c912e9) (w 0x258c065c5c312e6 0xc9c05182d50192 0x19b2070c0b50166 0x1d7c11541458032)))))) (q (q (q (q (q (w 0x15fc16484ff0e3a 0x1f720c6c5290b5e 0xeac06880cf0056 0x65e29c85cd12c6) (w 0x344067802b12d1 0xc642e689630756 0xe141938539082a 0x28c1c382d50796)) (q (w 0x1e5a0d5c51906ca 0x258c00980171306 0x7a612e837e8363 0x8062a084d3112d) (w 0x9762ee860f05b1 0xa9e13885af0599 0x1852065c5c50195 0x55424d42d1868e))) (q (q (w 0x153403d822485eb 0xa1c112407b89fe 0x63429480b686ff 0x10e0308042816f) (w 0x1862ab82370b25 0x63635789230d7d 0x187211bc5450455 0x21821e5c3f107c2)) (q (w 0x110e1c28387064e 0x8ee1e4823b0ab1 0xf26365886f0d05 0xca232c5a90d65) (w 0x9c0b040338056 0xbe01983ab005e 0x1ada019c8850d6d 0x16a434441618b5e)))) (q (q (q (w 0x58434944bd8b56 0x9840fc4161897a 0x224c33c411b8236 0x11e2130c6b50d12) (w 0x134c39d44bd8a0e 0x2fc11045578a82 0x159e2b3882e8ab3 0xc3a00cc1590031)) (q (w 0xd9405d459980b6 0xa7c46c40bb8a32 0xb1c13487068b9b 0x9a614a85ad0596) (w 0x1a0a30ac5ad0d65 0x24ca30dc5190eaa 0x44c16346f3853e 0x9ac383473b851a))) (q (q (w 0x235c2af88ee8ebf 0x76431187070e3a 0xa9e2968271054e 0xb3416382850e0d) (w 0x201c38382b28c47 0x1682159c62304d6 0x1c12311c5450532 0x3ac124470589ea)) (q (w 0x1e06499818703e2 0x4a20d9c1cb0365 0xac1d541cb88d6 0x2544b180d30b8a) (w 0x1f6e29c83650216 0x17c23eec22f0289 0x2a126c24d04aa 0x28c33c482f8172))))) (q (q (q (q (w 0x97612e8128907b 0x245a44bc1a90e81 0xc72477c5410542 0x2843ed491780ca) (w 0x24761f580ba8fb7 0x4fc0a588110d61 0xa7c1a283490446 0xf141f98545082e)) (q (w 0x199c3ee81eb0176 0x236a408c91d0032 0xa6442449338162 0x33c05886ee9093) (w 0x25760f580f912af 0x9a434880fd12ad 0x7ac04e892312ba 0x204447681450fba))) (q (q (w 0x1be031806e84d3 0x10fa408c3c5082d 0x52c0e147db8fb6 0x204640880ba92af) (w 0x24744aec8ed130d 0x1194019426984d2 0x23b448e86b5080e 0x1a44303800a8067)) (q (w 0x1764094466f8cde 0x15b42db846b032a 0x240c0fc84eb002e 0x28c05a80b31106) (w 0x168a441c0190a32 0x16b448c871912ae 0x25f238cc691053e 0x1c6621d871910a6)))) (q (q (q (w 0x1740e6c1cd0c91 0x35c07281930c82 0x5c2de85d10bae 0x95c07e858103f2) (w 0x2c405a80b30e32 0xe1c20b83450756 0x101c29c851906ca 0x514019843b078a)) (q (w 0xfcc1fa8269014a 0x25f434840338176 0x14c4099892e84d3 0xa6c14b8186882f) (w 0x249c04080ae852f 0x23fc1f586b70e1e 0xf6c1be86830792 0xf2634982310d96))) (q (q (w 0x1cec089875f10bd 0x10fc35b81610b03 0x1a4c11883c90146 0x1b2c00c86710176) (w 0x24021e4c03311da 0x105a21fc40d0fb6 0x124c35f8143112e 0x16ec36285df12aa)) (q (w 0x2d405980131192 0x3541a283490162 0x3f44088387019e 0x7ac3ee83f3013a) (w 0x19c429c851906ca 0x10fc47686cb0032 0xfce05d80330792 0xaa40c9806900b9))))))) (q (q (q (q (q (q (w 0x8ac06b827b01ca 0x15240a585d10bae 0x123400986c50b7a 0x13bc0f280d503f2) (w 0x228c07e825703c6 0xeac05880b50166 0xc9c40883450692 0xfcc34180a3070e)) (q (w 0x14641b283c9087e 0x19c405d83c50a72 0x1112019c0330032 0x8c4339405d92c2) (w 0xfac02e40698fba 0x7743c0405d8066 0x35e14782c503b2 0x21d2072c5190ea9))) (q (q (w 0x78c4624193802e 0x119c11d84f283b3 0x10e418e423b8b8a 0x241411d42a98862) (w 0x8ee1c381ff03fa 0x1f8405881eb0ddd 0x139c48943458066 0xbc42fd848f0c5a)) (q (w 0x2c33e84c7001a 0x4fc0a4814b0b4e 0x7cc21586ed053e 0x261c0bd83a50a16) (w 0x1f8405880b50166 0xd941a286790a8a 0x17401985390a32 0x1f744ae417b828a)))) (q (q (q (w 0x1b1a0bdc05d02f6 0xf2c37243458b52 0x5c37382c30b7a 0x240c0ff82f10496) (w 0x7740f184fd0d62 0x246437986ef0296 0x6433386890462 0xd941c380e507b6)) (q (w 0x220a1a4c29f0a32 0x5c22143c584b2 0xfce0ff823b0793 0xe1c29c86ef03c6) (w 0x8ea218c51906ca 0x12c411b86af03c6 0x41c32a416d82da 0xc4c022805b01aa))) (q (q (w 0x16e1c382cf02da 0x41e35884ad0d5d 0xd241e2805b0861 0x2cc1d282ef053e) (w 0x3943f080b1016a 0xe6c1be83c3107a 0xcc29c851906ca 0x64333817b03ea)) (q (w 0xfcc1c2405b80ba 0x1eb40bd405d870e 0x2c4215871882db 0x51401987e102da) (w 0x28c0bd405b80b6 0x17c40e6805082db 0x16ec2e180c90b96 0x7e406a8017123e))))) (q (q (q (q (w 0x228c12b80fd03ca 0xe141c383270166 0xc400c851902da 0x1f841b28539074a) (w 0x16e019817b00b6 0x5a4099813105d9 0x2464177889502d6 0x1f8405883a50c8a)) (q (w 0x19c429c836506fa 0xfac30d41698032 0xdf435b83c302d2 0x16c01983650736) (w 0x83c0b3885482d3 0x25940a384f50832 0x2c414689190226 0x8c434181eb0fc2))) (q (q (w 0x5a43d680190ce2 0x1cea0b5c05b0066 0x5ac3658161100e 0x1f840588919028e) (w 0xcc11881690876 0x16c34980190ce2 0x354009887482c3 0xe1419380fd07c6)) (q (w 0x2324362809d070e 0xd9434187dd03d6 0x6433885390a32 0x1f8405a80b100b6) (w 0x7e20b4c1610066 0x2d412b83e30326 0x39419380330fc2 0x5a405183870a72)))) (q (q (q (w 0x5ae28c816106ca 0xb54079833d09b5 0x8ac35f849d0536 0x1524256814b095e) (w 0x1740f1816b0d8a 0x5a405183c5070e 0x2d405983a505de 0x14641b287e10162)) (q (w 0x6433880330a72 0x2322019c16100b6 0xcfc18c405b83d6 0x111c41a832312c6) (w 0x58620780c70142 0xcc3a3840f0fc2 0x12d4237416986ca 0xd940b485b882d7))) (q (q (w 0x21bc37241698a32 0x5ee2d782a682db 0x19ba0c9c86f0d69 0x85c0f5837f0172) (w 0x834382812d0262 0x13d43d9866e839b 0x7ac40682230172 0x9c420c828b028e)) (q (w 0x640b68193039a 0x2464124892482db 0x2040418927050e 0xdf40f588ff015e) (w 0x1c0a0c9c6e504e2 0x4c400587070106 0xa340f588fd04e2 0x73635a82610c0e)))))) (q (q (q (q (q (w 0x64c0e6817b0d8d 0x5140b488ed02da 0xa6c431822082db 0x20244678741028e) (w 0x5242ac417b8a5a 0x5b60b6868e8327 0x1a040e6c5af0b01 0x5140b686790ce6)) (q (w 0x51403488ed02d2 0x13cc244845c80d3 0x1842a9823d0ace 0x5e20b4c54f0b1e) (w 0x4cc46b84b10e0e 0x5e60c582b082db 0x65c10bc0fd1301 0x1b6c1c383270632))) (q (q (w 0x1a400c8365013a 0xcc20a84130a32 0x8de0968296832f 0x223211dc741125e) (w 0x32c2e5825b12de 0x14e41d280310b76 0x1b6c193821706ca 0x1a40cb87e1013a)) (q (w 0x2cc46680190066 0x2284034c1970fc2 0x65e43582aa8197 0x7e40ca80170395) (w 0x25620e5c2590ada 0x14e428c81ab0362 0xc641c080690032 0xcc20a8413064e)))) (q (q (q (w 0xf2a05dc0bb0196 0xe0c04b80a70b7a 0x72c14041ab870e 0x18642ed860302d2) (w 0xe041f083cb0bfa 0x6ac0da854f1226 0xe9401886f7068e 0x5a61b285190a72)) (q (w 0x18404b80a70e7d 0x5a436e838511c6 0xe9437b8031036a 0xd942a786cf0fc2) (w 0xcc00c85390a32 0x7e200cc0bb00d2 0x110c06a8017054a 0xd9407080b3123e))) (q (q (w 0xc419383810a32 0x1a401988a309ca 0x1f841b28539074a 0x73436340318176) (w 0x64018868f0462 0xfac35940198196 0xd9407240198032 0x660a280690032)) (q (w 0x170a018c7c30931 0x5841d24033816a 0x1a629e83650da2 0x25e1af82df061d) (w 0x61a05dc12f0ef9 0x84410681ed025a 0x38628f89388197 0xc720a2c4d70b4d))))) (q (q (q (q (w 0x65a0b0c3fb0806 0x70c2d3416984fe 0xb9423e419781ea 0x1cca0d5c4b1026a) (w 0x140423f41b1802e 0x4d417281c389ea 0x1c1c15b88f88397 0x85e14d822a83db)) (q (w 0xe1a11ec2f30e79 0x149c0ff8443002e 0x9862e18972802f 0xe1c1c282d50ad1) (w 0x12bc0ba42a786ca 0xaae1a980f482eb 0x7e20e5c4b10395 0x15ea15bc7330792))) (q (q (w 0x14a425f82dd097a 0xade29382b685ab 0x35a16fc01103f1 0x35e11882b30ab6) (w 0x20aa176c8ad0511 0xcf62ad859f069e 0x9c4410844d0279 0xd3e08487608693)) (q (w 0x882084c1091171 0x1cac3174353837e 0x664143438183f2 0x11fa0ccc2c7059a) (w 0x19b2163c2e50272 0x253423f42cd8fca 0xc72172c717059e 0xbb4415833d079e)))) (q (q (q (w 0x150437386ff066e 0xe0e16685290d92 0x201c1e1c4d310ad 0xe0c16686c905da) (w 0x6ee0dd84ca85db 0x126c24b821b0555 0xc6018849a8707 0x52c47f828711b1)) (q (w 0xf0a1e2c23303d6 0xa2640382730512 0xa1a0e6c2310399 0x20c439243c391fe) (w 0xb442c743c98566 0x13ac3a382d307ba 0x1c5c00b8443070a 0xb4628c853906ca))) (q (q (w 0xbe421482ab092d 0x2dc20183fb063a 0x1aec22f8113051a 0x12a425086c10a92) (w 0xbb416886b3094e 0x2c405a80b30d82 0x12a40ac80a30fc2 0x21ba05bc019094e)) (q (w 0xaae05b867f011e 0x1c44285822d00f5 0xe143f083db0162 0x19fc28c853906ca) (w 0x2c43db86c9016e 0x2dc33f82ab0fc2 0xc7417c8382816f 0x6ec38e840307f6)))))))) (q (q (q (q (q (q (q (w 0x44c14681990592 0x152435d852908be 0x1b04176840f0d66 0x129c25481590942) (w 0x2de05b84070032 0x14643f080b50c8d 0x1b020ccc67f0352 0xc2424d41bb85da)) (q (w 0x15240a8845508a6 0x117c08987870af2 0x1b0435d86b30a52 0x9c440382730942) (w 0x664203840f0032 0x9c4403809d0376 0x12a425380b70496 0x19fa05bc01902b2))) (q (q (w 0x73435941998f46 0x6660cc80b70cda 0xf140ddc8130d75 0x66400c866d082e) (w 0x26044304199816e 0xa1c1e442ab8e2e 0x9cc403866d0462 0x2de0cc80b7013a)) (q (w 0x1f844bd80b305a1 0x19fc3598459081e 0x19b400c84a9094e 0x8c40a588fa8333) (w 0x6440986b3051a 0x121c168810685a7 0xbbc00b84eb0b1e 0x1f841d280b50166)))) (q (q (q (w 0x5e29c801906ca 0x19fc00b840f0d65 0x664169819908b2 0x1e8200bc0b70b5e) (w 0x1a44ac828d0162 0x129c35986c1081e 0x146400c85390952 0x204c1e282cc80d3)) (q (w 0x41e00b801908c6 0x41c33684170d75 0x2dc2d7801700d2 0x2de0be80b680d3) (w 0x2dc00b827100d1 0xb743a440178d1e 0x141c05d892680d3 0x2ee25283cc816f))) (q (q (w 0x113a083c4d90f1d 0x18a20bec35d0852 0x101c4424199852e 0xaa6154888485a3) (w 0x1612169c04901a5 0x1cc0b084530f92 0xbb6198871a80e7 0x15ea083c33d020d)) (q (w 0x54410b42ed85da 0x67e0cf8480842f 0xdea10bc549042d 0x1d3c124808b07ae) (w 0xefc3dc408b83e2 0xc260f5893685f3 0x16a010c3bb0041 0x14543a9405b845e))))) (q (q (q (q (w 0xb1e29882c68663 0x24121b7c18f06dd 0x151449a437b8a4a 0x5b6119816c8707) (w 0xaca1e4c5211099 0x148413142b38462 0xf2e293875c84c7 0x15ba0f6c2bf03d9)) (q (w 0x142c03d42bf8a2a 0xd262d7834880f7 0x174a06bc5ab01ad 0xac48f43cd8a46) (w 0xf5e1328798879f 0x23820bdc22f02f5 0x8aa1eec82b0aae 0x22a1f0c4ff0a16))) (q (q (w 0x1d0414b81870abe 0x117c10b88f107c7 0x85e25581eb0a5a 0xfce3a0812d0ed9) (w 0xc4606980450621 0x51621c82a10289 0x16a065c7410195 0x129c33642a18162)) (q (w 0xb1c43182168827 0xb3420986c108be 0x12841be839b046a 0x85e00c80170546) (w 0x1284052825705c9 0xd7445e40a58032 0x10c6234898885cb 0x10e6280850f0449)))) (q (q (q (w 0x117c29480a5002d 0x6420986c1059a 0x24cc31440a58cfe 0x132c24d81c105de) (w 0x64250854902a2 0xdf41cd83e308be 0x2944788529042e 0xb3420986c108be)) (q (w 0xf62052c0190942 0x128c362421781ba 0x9ec27043e38d7e 0x127428784c70456) (w 0xea417780b10936 0x10fe20785490e8e 0xa9a065c52d0195 0x1d1c22383cf067e))) (q (q (w 0x111405983e701aa 0xd940858717019e 0x61a153c40f0a32 0xf3e2968741107e) (w 0x2d405981d900b9 0xd9429c80cf0162 0x52c02d867f0a32 0xa9c36480cf0162)) (q (w 0x5c2b2809d0216 0x95c15b405d814a 0xd944ac80b50166 0x3ca0ecc5390a32) (w 0x10c40ec42a7882a 0xd9400b8019070e 0x11436a41d98a32 0x127406881c11052)))))) (q (q (q (q (q (w 0x2c449188db05de 0x8bc0f5805b11b2 0xe1c16781d90cfe 0x128428c83650296) (w 0x6ec02e86b3014a 0xaaa02ec09d0032 0x256405a80b301fa 0xe14193805d08c6)) (q (w 0x1c5c28c83650a72 0x107418e4017802e 0x51c474822280bb 0x70c2ba8579079e) (w 0x8bc0f5813308fa 0x5a052c41704ea 0x4841c04017813a 0xaae05980ce83b3))) (q (q (w 0x190215bc0b5019d 0x149406481f9024e 0xff4202831c859f 0x10e029804286cb) (w 0x194a029c28f0679 0x1b9a19ec0fb0fa6 0x7c1c843818512 0xbae1758793079f)) (q (w 0x76e16481db0e39 0x1114164c2d10d91 0x10c61ed889f082b 0x7e2221c0170d39) (w 0x1ea0aec2b102ba 0x156c364807b881e 0x14ac0ae824b0afe 0x33c05884310886)))) (q (q (q (w 0x10c633f853901aa 0x19c20aec25702b9 0x113644f844505a2 0x14ac2ad87150db1) (w 0x15fc0d2857a88ab 0xf6c22a867100f6 0x33c0588199089a 0x8d421886630a56)) (q (w 0x10c629c80170546 0x1136222840f0591 0x1a7429583810d91 0xae43da88068703) (w 0x1964295810f03b6 0x206a0edc28d0d3a 0x18a4112807b04e6 0x14e400b828d03b6))) (q (q (w 0x103c22383550a92 0x33c02280b10702 0x1a3c00b810901aa 0x19b4218844d07b6) (w 0x1b8c07841db81fe 0x11140588407044a 0x245c3a142b9819e 0x152421d82b9022e)) (q (w 0x111420380cf0162 0x1a4c4618682822f 0x103c08b827b053e 0x110c222840507fa) (w 0x1aea08bc23507b6 0xb3415cc67f0c5e 0x19fa1c0c4b50982 0xe042c1824b1206))))) (q (q (q (q (w 0x152411281e30a16 0xa7c2d943818a56 0x10ec08b81990702 0x33c058844303b6) (w 0x9ec3cd4117846a 0x2c412b82ad03fa 0x197c330851b019e 0x45e2a48235022e)) (q (w 0x666222840f03ad 0x103c18c860b088d 0x75c1ef83ed0b8a 0x13405981990a72) (w 0x15944bd80d5019e 0x76c08b866d0546 0x55417f8042822f 0x5560f1822a8087))) (q (q (w 0x45a079c34701e5 0x5440aa411781fe 0x9cc40381fd050e 0x18320aac5490496) (w 0xd8403b41998392 0x1adc32e84010782 0x3540ae868e80ef 0x576486867f0cda)) (q (w 0x76e22f84ab0e71 0x1ca08bc1170d65 0x1ce08985af0782 0x45e0ae8443022e) (w 0x61a0aec8d502e5 0x68c0b841738372 0x142c15a82870afa 0x52c11888c90442)))) (q (q (q (w 0x251c15641a38566 0x7f40f180fd11ce 0x103c42742b584ae 0x52c2a482b48703) (w 0x45c347867f0a36 0x127424186168863 0x1b4c2c7827b098e 0x1524207843f09d2)) (q (w 0x4641a6815c887f 0x143c24181ff0c9a 0x2a0aec14b03c6 0x5743ef81ff80b2) (w 0x5762a4850f03e6 0xb3a221c24d059d 0x115613f844d854a 0xa9406780b30065))) (q (q (w 0x17c2019c1fd06f6 0x68a152c24f04b6 0x2c4464815509fa 0x3e4118851b019e) (w 0x1f3406841558566 0x7b40bb804502ba 0x152428d81550b56 0x35a068c2310296)) (q (w 0x10fc34141558512 0x52c29c80d10cf2 0x10c42578155039a 0x4c23840d1822e) (w 0x16a421583dc822f 0x23620aac55b0a82 0x131c13d849f0a1e 0xe9c37c86d305de))))))) (q (q (q (q (q (q (w 0x2b20aec5490752 0x100443e839106ea 0x7e20bbc2e10782 0x24220bcc25502f2) (w 0xf0445d41a38a4a 0x956173831c83db 0x3ca068c09b01a1 0x34c1d386f90092)) (q (w 0xb4e05a82d281e7 0x1be41a3836b10e1 0x14f41d3834f0752 0x34433f42e7881e) (w 0x556200815481a3 0x1b4c27087cb0749 0xcbc1a5831c868f 0x4843d48818865f))) (q (q (w 0xdee047881c8697 0xe4629581d90c6a 0x14a1eec5f30c3d 0xdcc1c740538a8a) (w 0x1c92218c52b07fa 0x214c118810701da 0x3b614a85450566 0x1b6425a84bf0571)) (q (w 0xaa43368413080a 0x26c0fa86c101da 0x144411141078d1e 0xdec31842958a06) (w 0x8cc096820e8573 0x10fe2ae831c86f7 0x26c22ec97b0c8d 0x119e12588070352)))) (q (q (q (w 0xe5a234c509071d 0x2a1cbc48112a2 0xf040be44838326 0x10fc38d44878802) (w 0x122604d81d8887f 0xf041c744978d76 0x9c438883330a12 0x19b421f84970cfe)) (q (w 0xcce16684010a56 0x6a404d851b08b9 0x1c3c12588070cfe 0x1004295855d0afe) (w 0x14241cb41a98cda 0x15ec13982710a0e 0xc7412a84bf10fe 0x6a6200852b0352))) (q (q (w 0xa1c033808701e9 0x9ac40381130852 0x127a033c31b04e6 0x21e26a81530602) (w 0x19c2bf850910f9 0x83a033c4010a56 0x8cc38881330a16 0xd74227415384e2)) (q (w 0x9ae26c85a28467 0x9c41bd84c310fd 0x14ac200871b0a16 0xdee11682388603) (w 0x541ad802f0b85 0x7e427881e503ce 0x12a409088190c6a 0x13c449e40158a72))))) (q (q (q (q (w 0x95c00a8648805f 0x186432d438f820a 0x2644b144299066 0x117615282b08133) (w 0xc64438804b0b89 0x26c06a82ab056e 0x103c22383231066 0x26604c8108856f)) (q (w 0x145c05d815b0bf5 0xac44bc82a482b7 0x186443881d3021a 0xc94236410d820a) (w 0x145c22d810d0642 0x7dc2e7410d8952 0x7de15882cf06de 0x182a0e8c25b03a1))) (q (q (w 0x1344a9436f8a72 0x2144155895e88db 0x11761ad845c892f 0x44ad80b501e5) (w 0x38c22e84970006 0x21441d180ce8007 0x3ce29c895b0522 0xd2c22ec4670d15)) (q (w 0x19b433f82cd0496 0x11721a5c4b5102e 0x19b433f824b0722 0x205c1a5857b0a12) (w 0x1a3a1a5c2cd0a56 0x168a1a5c34b04e2 0x14c364439189ae 0x101c207866b063a)))) (q (q (q (w 0xf6c1fe84050f0a 0x8b409e40538696 0x14ac15c81d8827b 0xae409e86828573) (w 0x15fc35f84b50a12 0xd2e29586e7075a 0x1e14364840710a5 0xb34336834b07b6)) (q (w 0xd5442086508697 0x111422080f90206 0xff40ce831d05a2 0xcdc26181a707b6) (w 0x1a4c2ad86ff0afe 0x19fa081c52b0696 0xeb425a86bb0572 0x14ac2bf82cd0a12))) (q (q (w 0xe04029866d027a 0x14e34780530206 0x5635d80150cfd 0x226a081c2b10cda) (w 0x2ec06a83430246 0x1b04022815b12b6 0xce4031820100e2 0x1b641ef871b096a)) (q (w 0x1b243a085170ab6 0xd5433687f50d76 0x14ac22284470646 0x92c08182b1038e) (w 0x2214338406380a6 0x131c0ad86c080e3 0x1b642d18201096a 0x1c435d86c90e82)))))) (q (q (q (q (q (w 0x9ec0818063080e 0x92c02982b1055a 0x1d02031c053020a 0x54364831d0722) (w 0x111413d840700e2 0x41412582b1055a 0x18c1ed83fd080a 0x10a4336401580a6)) (q (w 0x38c223832306de 0x540828063881e 0xf6c20a401580a6 0x14ac364855b0afe) (w 0x414031c063020a 0x19fa00ac053002a 0x1b241388289020e 0x101c31140538d1e))) (q (q (w 0x130407f855b088a 0x15fc1ed80150dfe 0x1b24029852b0ab6 0x111c1b782b680a7) (w 0x422081c40f00e3 0x21bc1b78871011e 0x103c22383231066 0x14c33681030cfe)) (q (w 0x14ac234857e80a7 0x21e043831c8207 0x14e34780ff00a5 0x1b2436c84bf0551) (w 0x14c08287ab002a 0xdbc31040158592 0xab4223832312e6 0x103c15881cf03a6)))) (q (q (q (w 0x414336824b0247 0x14c0318053002a 0x563598053020a 0xc64173809910e1) (w 0x20cc191844706de 0x14e0eb840f01fe 0x33c06980491135 0x1594029406392c6)) (q (w 0x24402485c480a7 0x17ac4b180cf01a6 0xdbc22340998632 0x54029866c827b) (w 0x18c18c40538876 0x18e444084dc80c7 0xe941d389630c22 0x18e2f58063067e))) (q (q (w 0x18a0adc0b10085 0xf7c29c83230952 0x5c2b28445088e 0x41404c4063820a) (w 0x6760318409081a 0x2ac473815b0015 0x1d04439808f0152 0x196423988ef0232)) (q (w 0xd6419283210d82 0xe3c224810d0cfe 0x1034204819d07da 0x16cc2ad8063080e) (w 0x10ec00a852b020a 0x12a428b80530546 0x14ea031c5390cda 0x4f412d81991066))))) (q (q (q (w 0x436082840f0246 0x25da091c40f0279 0x18c35d413d881e 0x163c0da84cc80c7) (w 0xd8c1cf893a82b7 0x7940fd8492833b 0x19240e4835b099e 0x69e321851b04ae)) (q (w 0x71e20483df0889 0xc644388963069d 0x1b04021800a83af 0x1dbc33f80a90156) (w 0x13b437080b111ee 0xe941d3865906c6 0x17ac0eb833f06ae 0xc8c22381c70cda))) (w 0x18c22283db0a72 0x4380a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,314467298823811593973231067168),(2,387322213545590788),(10,9445872499604613038167),(11,16979255381),(12,6980034645),(13,1044953874766020741),(16,1139534415213011077),(22,1026920227353051177),(23,2048728887662524715710651734220806),(24,76775866388575340004229286),(25,8214663122096627701429239443505172),(33,626462041376871334562788728864),(41,9335011860383150039104),(45,127005741097110),(46,1148541615004565708),(47,9445746397715736682656),(48,572022030170824763),(49,9335079439121337032791),(51,77380587539285588236165313),(52,9335151507164830122189),(54,141304359002176),(55,6494042131851214160008),(56,4685909895568966459424),(57,139103322153153),(58,53332018872340),(59,77380624540853523803013136),(60,69826371084375),(61,75866884258246876841386071),(62,118210252128422),(67,74357461319995124302078087),(69,5071206585475893846513996392792251),(70,7933045805483725848723),(75,8302007723402040770693),(76,3320805789321354616864),(82,9335097462317819273385),(87,1139527266910773394),(91,76473819401111317475827862),(93,4280131070491999150116),(96,118761685926023),(100,454899300049461268),(101,9334881263145949929620),(104,139103724535895),(107,1148557006153941161),(112,563003285440184340),(113,69825297129531),(114,50583239802933),(115,4686022498754461556798),(118,9445881522747927437481),(121,8214648267723441099534452293705760),(128,35738154827793),(129,77380587498748243787415740),(131,77380661434351022909161525),(132,53329065574417),(134,4685909891719937663017),(139,35062686146509018503389189),(141,29140078370836),(145,572010484829118496),(158,572010484829102145),(162,1148555360443424943),(166,9076843046387410346119),(169,633901773675247879287813349545),(170,9408979022453518639317),(171,8486470664935945076903),(173,906210496653208160525018054719),(174,571983914862439014447174049814),(176,139103322218702),(178,3689713644246086500356),(180,4686022498752313917487),(181,8744279165676485885988),(182,1031430429688012936),(185,105015844151468),(186,1040432680335081608),(187,9335083949321054748804),(188,292763115857379348),(189,139100369002644),(190,1153045214430691535),(191,567488191557648428),(198,1139536058506838112),(201,104465954054279),(203,631424986976103888759909777558),(204,571992889958408224),(206,69219120699648905726025760),(207,73753182891143743202107565),(208,125355601207437),(209,454892702778335252),(211,549917242678752025273597932133803054407712),(212,5192923325414011198100268117196887),(213,129757741392005),(215,292185285143143903719556767776),(216,3136216737647807332357),(217,727944410248868925175312482327),(219,9445602261634188050582),(221,15436906601),(222,1107986675551035542),(225,1112516666678870180),(226,1153027619828441104),(227,53332421566496),(229,135805055344773),(230,139103321989289),(232,4362444817),(236,633901772789241148365995319316),(237,127008962683044),(239,7121298999747664085137),(244,4612235521360380043309),(246,1031448024491663508),(251,1382786415427115132286943000059930974710136838),(252,32988905898004),(255,92918531563654),(261,35667591764660558150385714),(262,846777897163456660),(267,9224371956933029675195),(272,104465954029718),(276,46732801212438),(281,9445746397716005191887),(283,105015508541605),(284,626466576952146184164456439976),(285,9335151484621620101289),(286,31133160660864922755940356),(290,9076897086833086128283),(291,46731995906053),(294,1819489987679658030),(296,572025876515348512),(298,1031444175731146949),(302,30225949706237499448532996),(304,38385793133245025526792196),(305,563000534513369133),(308,864760406009970752),(309,77380661330763832964399278),(316,9408969986663807099028),(321,454899300049502253),(323,12953575596),(328,4353927054535982620742),(329,1148557006153908384),(330,116011228922022),(331,1564844),(332,17114325164),(336,127005741096983),(338,222105711386670),(339,314467601092159989074599395332),(341,47830903455763),(345,1153060605781156000),(346,9076545745579279818772),(351,68727664771132),(352,8302025743298712838329),(355,1044961022799421573),(358,15302197353),(359,30527775292244086690578438),(360,140754603188319),(361,47831507533831),(362,9445872504003733717197),(367,270245116042616837),(370,1013430876934627488),(373,70126147164368727669645445),(374,77380587633871626778149073),(378,9076843046387410583687),(380,127008694296791),(384,5192923325111779743195511311999145),(388,117110136447109),(392,8560226107788529762326),(396,224306412503116),(401,53332622811168),(407,131406270963909),(408,69827377856604),(409,633901773084934050683180032168),(414,76472860080327700821737505),(418,141304358772860),(419,4990044759106894469259077324824638),(420,626466576952132673365574328488),(423,53329065590801),(425,1076464776895651990),(429,1819489987478298665),(434,139103053717710),(443,1139534415481462938),(445,76472970819353782246613160),(447,9076667380160198443158),(449,1148555359906676908),(452,50583239688212),(458,125908511531156),(459,332154806985943009991273135773549839351976),(460,77380587534781988810170516),(467,51682885550102),(470,1153060608667254972),(472,999917878962077846),(475,123709488226454),(481,1139516821416091817),(482,1139537712271237289),(484,563017030878896181),(485,414377898519330836),(486,30528771529027799841030148),(487,8117540287062857785477),(488,9445746396066468855963),(491,8389304373),(494,4095636594410358423596),(496,138001461330070),(497,1144040764491153513),(505,76473560930495114478198953),(521,11275149415),(523,125906699329705),(524,106115557138606),(536,1139531116745236676),(538,118761685901447),(540,124807321944214),(542,134702322122836),(543,77380587606841232383918284),(545,122105234316143551899140102),(550,250083535304744022612348403718),(554,314467297753792344709077827590),(556,12080291861),(562,141304359002208),(566,3837377666631099293701),(574,1062977070777794724),(577,855785095612743812),(579,1153060607929000143),(580,77380587498686663618895913),(590,1071984270166769830),(605,1747456585514975276),(612,38387490413869084560539692),(613,1071984270167023791),(623,3320765255823988736044),(636,123710025089228),(669,314465183056012789434441646124),(689,1148519071996018838),(714,53332488609824),(715,68725987065921),(716,7969930297429825233041),(718,77380661420849021262217422),(721,1153061708313116862),(722,1134970883476701204),(731,213856219611140),(733,216055242866692),(734,218254266122244),(735,563000536660975669),(736,9076798002144061317270),(737,222652312633348),(739,7748447747163028619411),(740,1475820599486753849348),(742,1148544910921973926),(743,59380540940324),(746,2324523968508660645906),(749,3252517),(752,3252519),(753,468429889805295621),(755,127008023158934),(756,216057927548972),(757,2751725573),(758,217707194990636),(759,56631627014151),(760,222105241501740),(762,468429892288651341),(764,121332028120386467543837097988),(767,56631627399206),(768,3187007),(770,7969952807730374049939),(771,12953395335),(775,3318085),(777,6789203551128319410278),(778,141304358510688),(782,217709342736460),(786,4612208486566060204064),(787,4686036009552672604239),(789,522471986157617172),(793,9335065929974743072916),(795,4021840609817492029444),(797,1139534415078260870),(798,1783495277937418316),(800,287220224957064504800886964228),(804,35737685065760),(805,1044962122311188646),(820,1026922432013565992),(870,1107989974287294614),(871,69827377741886),(875,51682885394454),(878,69827377725500),(879,972894631594729605),(880,5570568245),(881,14631198875),(884,623995531359238163929329189012),(885,9408979022453115945148),(886,140200081932438),(887,140200082030742),(888,968378385838784662),(890,1040450275608510614),(893,6510256196),(894,9003024536647971258573),(896,122060287959175),(899,106115355779241),(900,9002970478057333629075),(901,118210855846020),(902,1107986675349504063),(905,1148522370933604502),(911,73752444949314404689027219),(912,68725181661204),(913,968380035508904086),(914,855785096015585430),(915,14429986997),(916,4280113056093489889316),(918,572010485097619518),(919,65289927250955563173068932),(920,15101280465),(921,382843355748802580),(922,968375086901149846),(923,69827377766453),(924,1044961022799683748),(928,139100905971886),(930,3689754181594427990020),(933,35062243357090107365572612),(934,9076897063741395484820),(935,9224471042172615540923),(936,12013912236),(939,53332018872373),(940,140204578291884),(941,9445602263833815408807),(944,22542136033297),(945,140202162454706),(946,10133700628),(947,4612235521359776161861),(948,9076653869361047896214),(949,15302557813),(950,1098981675520925860),(952,1013430876867526816),(953,68725651431484),(954,140199880605846),(955,4280027468455894876180),(956,9002839869819446468756),(957,46732801359908),(959,1697280620208058318852),(961,6510329941),(964,477902286077393007963029151904),(965,116006262112341),(966,9999482902),(968,9194176534),(970,140204511707358),(971,29139205685253),(974,9224480056518695886995),(975,1040437078246555688),(978,9076811516241478590614),(979,8389140528),(983,4058752127208035762198),(984,119861197504711),(987,140200686035094),(989,118761685827731),(990,1148555359034204353),(991,4353927054535982620710),(992,73752887558569537844977832),(994,8486452634594114191494),(995,9445746396616225038496),(996,9445872500154570481824),(999,118211795656837),(1000,127005942497455),(1001,1139534413736378513),(1002,121504558719036),(1003,5132068673496292208019745268711556),(1004,1148524020201046182),(1009,9408852906269715513494),(1010,15301681193),(1011,8449437547608159715461),(1012,9445881521099733713007),(1013,9445881505702410076332),(1014,9335183005970720981142),(1015,1040435979876712623),(1016,1040435979876737174),(1017,122608365330557),(1018,79169199677481),(1019,1107986675349635135),(1020,1148519072197345430),(1021,562985690770808864),(1022,77380587570812985120686244),(1023,68010194880076613185478804),(1024,9002857885867424759941),(1025,9076653869361316159623),(1026,9335065929974743187604),(1027,139101174472878),(1029,9445881510650816430255),(1031,139102651064525),(1033,15435898981),(1034,16913301621),(1039,77380661434351023514378446),(1040,633901773084789919550507647136),(1041,3136320334185749331972),(1042,140202162454709),(1043,130307430383781),(1046,522468140014297107),(1047,10134536324),(1048,10805764116),(1051,8389304402),(1052,1098984424568430756),(1053,495453140528414790),(1057,140204712845505),(1058,959366236432547972),(1059,4353900032388126875727),(1060,77078097627277074703417513),(1061,55531511914501),(1064,27179261958),(1068,51682885648406),(1069,1108007568553975958),(1070,17114521813),(1072,3689691126247949647876),(1073,1237124),(1074,563013731270271035),(1075,68727262117947),(1076,9408965508355497582782),(1078,9076770979996407218326),(1079,139101174407316),(1080,405368501919383568),(1081,1098981675319459988),(1083,117110136283270),(1084,5192928284428424143503154749046957),(1085,125908847091925),(1086,1031448024491663570),(1087,9445872506202488479932),(1091,6509740052),(1092,1135029716073300092),(1093,14429642884),(1095,6510256150),(1096,6510313552),(1097,139101174407332),(1100,3557031958),(1101,3320765255821505380356),(1102,6509994006),(1103,572010485164728385),(1106,8302034753247350751377),(1107,1148545463832297679),(1108,53330676531260),(1109,68723839320096),(1111,68727261798450),(1112,53332018733109),(1113,4362584124),(1114,8389140542),(1115,15101255815),(1116,22542136016913),(1119,9408852908469007327386),(1120,9076798003793396162710),(1121,35738289086496),(1122,140199679279254),(1123,968378385436033174),(1125,1031425481885646996),(1127,1098981675319500948),(1128,125906229469332),(1129,7969952820925654245509),(1132,1040435979876712614),(1134,53330676531248),(1135,9076667380160198467753),(1138,7859141737249454235781),(1139,4362256404),(1141,101166815191190),(1142,8389320789),(1143,1148555359436914863),(1144,9335097462319832539309),(1145,70124486754715918436475046),(1146,1342316552),(1147,1031445275242807444),(1151,1139516820744937641),(1153,32988906012692),(1155,75566940623003356736667826),(1157,64877025083411),(1159,9408979022453182972082),(1160,531476438915366931),(1162,722988418703555085364703068164),(1164,106114214838422),(1165,1148544911525953705),(1168,38386900045993434027507756),(1169,17114833121),(1172,2140029502325107515398),(1173,122060287959187),(1174,76773430936409219302653972),(1175,1098981675319500964),(1176,1783478785128718412),(1180,4612208489316181753876),(1182,2048684319705305776743618332385286),(1183,1107989974287294630),(1184,4280113054993776877613),(1185,1108020211259736230),(1186,122060287959238),(1188,1112492474403037348),(1189,572025879938302012),(1191,950323299224297492),(1197,463926292795170823),(1201,224855966539780),(1203,8389402718),(1205,53331683287072),(1208,123709958054101),(1209,1819524072808636460),(1212,4353900032388126728239),(1213,47831507435527),(1219,810717210481524788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75e17783a30621 0x1d042c1847710e5 0x140c1b9831d028a 0x23c04d88f70cfe) (w 0x14ac1d181d711ce 0x16cc2ad806305c2 0x10ec00a80530546 0x19fc09f8774828b)) (q (w 0x170c26381a70926 0x2c405a80b30f2a 0x14e40ce81450756 0x16cc2ad840f080e) (w 0xd5418f85eb0546 0x19b404c83ed0892 0x103421d801500c6 0x51602981c70086))) (q (q (w 0xe2c23a81eb121d 0x11433f830f10e6 0x239c069808f0136 0x14ac17783a303ae) (w 0xa8c2d9806305c2 0x10ec00a857700a6 0x3dc37188c4808b 0x1ebc24980b1027e)) (q (w 0x11414f8795098e 0x5141fe831d00ca 0x16cc2ad84070a72 0x19641aa831f0546) (w 0x2641f6844906b2 0x10c0e3840d0cda 0x11621d801500a6 0x61c2b98373042d)))) (q (q (q (w 0x229c09b8479063a 0x76c25580d111de 0xc7c02286c108be 0x16cc336855b0132) (w 0x10c203840d05c2 0x18c21d80150a56 0x41402981c70546 0x4f4086404380a6)) (q (w 0x144c10188f6808b 0x1941b9831c80cb 0x1a423c88a70ae6 0x117c2a081db01a2) (w 0x16cc36082e10ab6 0x10ec00a852b0826 0x128402982a300c6 0x200c3f640158086))) (q (q (w 0x226a021c1eb09fe 0xc8c1d3833f07be 0x25aa029c447088a 0x144029893106b2) (w 0x2442de85bb0b96 0x21243a04051801e 0x15140f5822f04ea 0x13b41ce848c80a7)) (q (w 0x344036810680c7 0xdb404f85c880cb 0xbcc42c80cf01a6 0x16ac0764069874e) (w 0x34400a80650ce6 0xdac04f889a80cb 0x2661918859019e 0x19fc03280710d91))))) (q (q (q (q (w 0xd5c015809880cb 0x111c03480d3074e 0x21c4025823c80d3 0xbc404d81c701aa) (w 0x15602a81fe80e3 0xe92038c0b300e1 0xc8c03480710dc2 0x540ac8065088e)) (q (w 0xac02840658a72 0x14606980cf074e 0x45a032c0650cfd 0x1b02034c797024e) (w 0xb42032c0d100ca 0x18ac0d9406d80da 0x3541d189630022 0xc642f0809b019e))) (q (q (w 0x146c204840d1262 0x1b436440718a72 0x1c2036c065081e 0x19400a815907da) (w 0x1ac00885f880cb 0x5e40d681e7016a 0x7e448180cf01aa 0x192412b809b1152)) (q (w 0x540ac80650892 0x344360867f00da 0x6f41f987f880cb 0x1440588545045e) (w 0x14ac00a806502b2 0x10c0b5858280d7 0x1aec005851708b6 0x224c20b80a90232)))) (q (q (q (w 0x9c443788ff0786 0x14ac22283db0d1e 0x19400a8309045e 0x9ec39287408087) (w 0x1b6117824b1152 0x4b43f685b30afd 0x14ac117806d0eda 0xf6c05882a30876)) (q (w 0x1ac021844500a2 0x10e032801502b2 0xa7c035c0a90905 0x1c6117830902f6) (w 0x2660bd86071089 0x1c603886930612 0x158a076c4b10e71 0x1db4047812d0eca))) (q (q (w 0x8bc0f58053119e 0x2c14b819281ef 0x41e3b680a9025a 0x218c036810d919e) (w 0x103c038822f0612 0x19400a852b0086 0x1c60ae86928087 0x1e7c096829911b1)) (q (w 0x14c06b876d0d1a 0x35e0f5822f02b2 0x10c18480990d19 0x1c204cc01500ca) (w 0x16c0a583c50162 0x14e429580d70132 0x19400a822f0086 0x1b1403d857e80e3)))))) (q (q (q (q (q (w 0x144058805b00da 0x11141ed80f70b66 0x14e429580710546 0x8bc02181590876) (w 0x16a028c01500ca 0x103c07b86c510c6 0x54295830900a2 0x10e07f804300ca)) (q (w 0x14634684a30d15 0x20ba02dc09b0569 0x211406540658326 0xc2411781470292) (w 0xdfc058889c80db 0x3b4260850f00e3 0x19fc0e581350356 0x12840dd82e1014a))) (q (q (w 0x20c056407b8462 0x9242b9850311ee 0x59c0f882c506fe 0x2dc0768807030e) (w 0x2c421c87250442 0x29407f809b019e 0x1304143823105c2 0xb84052867f00f6)) (q (w 0x5402184a10376 0x143c097807080f7 0x14ac23c847d0a02 0x6ec17080a50cfe) (w 0x10c03d82310942 0x16dc2ec4071802a 0x7e40f380b50252 0x26c0fe80cf02f2)))) (q (q (q (w 0x35203dc51b04ae 0x26c03d809985be 0x1a3c085807b84ae 0xb84052867f00e2) (w 0x540ac81bb1026 0x1d02038c0430942 0x8bc49781710372 0x8bc0f588d9046e)) (q (w 0x10c250852b01a2 0x5600a80710296 0x10e0ed813301a1 0xd6c42882ab0b85) (w 0x3f415682b104fa 0x2962e182a480e3 0x198205bc19f072d 0x19c0d440d78226))) (q (q (w 0x7600e813a80cf 0x1aca07bc8510549 0x121c1994117802a 0x1a3a093c1170d1e) (w 0x45c09381298b5e 0xc5c01c830c824f 0x2ac1af82db0016 0x5f433f843f0152)) (q (w 0x100429586bb03b2 0xe61e08399011e 0xabc152858d01e5 0x3f403881990006) (w 0x104c35d895b0bc6 0x101c07e800281e7 0x7241b0811108a2 0x1aec36480f30fea))))) (q (q (q (q (w 0xe42d483c10802 0x104c33684b3024e 0x19c3474003822e 0x5f418e40398252) (w 0x10c4295857b097e 0x21f428483c105c2 0x19e08b80030802 0x66405980a500e1)) (q (w 0x3f4052c8e70bd6 0x19c2d4897b0d92 0xc0f6808f0072 0x1b0433681170802) (w 0x9c416d81028007 0x79c2dd40398602 0x162c0a184f30bbe 0x100401c406792f2))) (q (q (w 0x45a01cc3c10b5e 0x24f2039c68f00e6 0xa442c782f309d6 0x3ce13f827d0f7e) (w 0xe9c1d285ef005d 0x322017c5390916 0xbcc0338929013e 0x16343df829100c6)) (q (w 0x18e13f827d08b6 0x2c39280a90195 0x8bc184819310c6 0x32607e88c280cf) (w 0x982081c29b0475 0xea436b836d0506 0x173c19481f68253 0x110c09280c708e2)))) (q (q (q (w 0x170c2798973049a 0xbcc09480b30742 0x3cc2c4802f0922 0x9f422d85170a72) (w 0x27c22a402f84fe 0x6017800100d2 0x1efc14882f30efd 0x31e1b68910805f)) (q (w 0x1a6034809f0899 0xce0f380930065 0x17940198069005d 0x1efc14882f30286) (w 0x1fa2017c45b12f2 0x1b24017854508ca 0x14e4364855b04f6 0x6ec0018159002a))) (q (q (w 0x261a017c51700e6 0x14ac375856500a6 0x1a0a019c0150802 0x9ec017803300ce) (w 0x1ca017c003022e 0x22ca019c02f0192 0x100429586eb0496 0xab4125810c80a7)) (q (w 0x19e117830901fa 0xbc01980530d06 0x1cc001852b022e 0xbc00a818c805f) (w 0x14e40318000805f 0x564064845b0a2e 0x2a431d40018aca 0x8bc18481930016))))))) (q (q (q (q (q (q (w 0x5413d86b30cfe 0x14ac033867e8067 0x6000803300a7 0xce0ac80fd00f5) (w 0x1cc01780030002 0x19411040638376 0x19a4184806d0206 0xbc00080630cf6)) (q (w 0x56429580730376 0xbac05640018006 0x21f40f6850d06ea 0xbe20083c10962) (w 0x3b2031c5af02a5 0x4cc032c87d0a1a 0xce231803280cf 0x1960bb813500c9))) (q (q (w 0xbe08b81f5005d 0x192034c0670ce5 0x14ac017806900c6 0xc00081170802) (w 0x176213805c805f 0xbc00180330001 0x8bc03588d080c7 0x14c33f827b0612)) (q (w 0xbc001800100c6 0x1ac40e680028003 0x1b12017c001002a 0x5400086b11246) (w 0x9fc05a82ce80a7 0x32404d82571132 0x1a3402986b901fa 0x32a031c001005e)))) (q (q (q (w 0x8bc4758741020e 0x19629580b10612 0xd8c1d582a70751 0x24431d8805004a) (w 0x239c069808f001e 0x19f403283c101fa 0xbc346805300c6 0x435880030a72)) (q (w 0xcc001400f802a 0x4007802f0d1a 0x94033867c804b 0x1ac42008003001e) (w 0x344000c0150002 0x140c257814c8007 0x209c10a400f8a1a 0x21c3a040258b06))) (q (q (w 0x81c3e8402f8c76 0x554338403383d6 0xbc01240538a56 0x1444286837305b6) (w 0x201431985030a12 0x961e084010a56 0x1dc37580330e81 0x1b22017c4010a56)) (q (w 0x354027802f0b52 0x400a805301fa 0x29200ac117011e 0x19b407e808f12f6) (w 0xc0008025002a 0x1a3a00ac127022e 0x5400181170072 0x8bc2a4893e804b))))) (q (q (q (q (w 0xce15088e6805f 0x18ea017c14b005d 0x3e1e08805001e 0x94007808f0065) (w 0x45c0008003002a 0x1cc417f830c801f 0x1ffc21880a90016 0x4e408b84010782)) (q (w 0x11e402184c10006 0x117c0ed82e10956 0x62958001001e 0x1254001c34d09b1) (w 0x14241f083b9037e 0x3e2a285a10b46 0x5621183bf075d 0x962a587bd0a12))) (q (q (w 0x1f9a019c4a71075 0x13b41d240398156 0x207a021c8470682 0x434e40538b52) (w 0x2a032c01700c7 0xc2c46081c30272 0x1aa445b83b1060a 0x36c227806505da)) (q (w 0x44c06e827701d6 0x15fc2bd81a508a6 0x1aa2033c55d07f6 0x19e032806706ee) (w 0xf6407583b30d51 0x19403384f509f6 0x19e1fd84530aba 0x1a52034c2310e49)))) (q (q (q (w 0xefc03280670782 0x5c354406b80ce 0x352039c06b00db 0xefc0394077804e) (w 0x1ce2d7841b00ce 0x33203dc4f51285 0x107c03540878162 0x1ce03986a880d7)) (q (w 0x16bc039801700d5 0xacc116882080d7 0x13fc04087d680e7 0x7843ad82230442) (w 0x16bc09b8287058a 0x224c00f81eb04e2 0x7e11687d310de 0x112c34a892b015d))) (q (q (w 0x1cc11c83490802 0x159421e822d003e 0x1222039c0630b5e 0xbdc1d740918952) (w 0x199404886a48127 0x1eec00540918cee 0x8440780c10f62 0x24403583710776)) (q (w 0x332010c5af0802 0x3e408a8653009e 0xd741db84570162 0x1cc010869c8123) (w 0x1084048402180c6 0xefc2d781610136 0x12fc15d83ac8123 0x244160831d0f92)))))) (q (q (q (q (q (w 0x2461df806b0b5e 0xeb43fe82730039 0xd7c16e84bf0676 0x1084119401d8b5e) (w 0x16bc00e831d013f 0x21c1db40a5877e 0x2940b0809b067a 0x2443e98653009e)) (q (w 0x1a5433a866300d6 0x18e010806300e6 0x2da043c5af090d 0x15ec43f85070a12) (w 0x21c12a831d097e 0x8429480630802 0x73403585af00e6 0x24a031c06d0043))) (q (q (w 0x2a036c421077e 0xbdc380892b0036 0x1ce21083bf06ba 0x253a00ec4030039) (w 0xefc04f806d07b6 0x27400e8087863a 0x1ac2d78529003e 0x1464031854b039a)) (q (w 0x1464043401d8042 0x195c0ec864e803f 0x100c1bd80d71172 0x45400e809d003e) (w 0x1ac2d782a301f2 0x84031854b039a 0xefc210805e803b 0x743e4831d003f)))) (q (q (q (w 0x18c1df806b0b5e 0x100c16a82cc803b 0x16bc2508073063a 0x7403181cd00d6) (w 0xebc286849e803b 0x150c00a40218a8e 0x7c41883b6802b 0x35401383cc803f)) (q (w 0x1bc2031c84b019e 0x4c411406b851a 0x3541c48385004e 0xac2484073819e) (w 0xa62f780d30052 0xae1bc81f30119 0x1a5a043c0190d0d 0x57a046c0170002))) (q (q (w 0x24608e80bb031e 0x1f1a049c3690709 0x92c3ea409f87fe 0x2b63b98384814b) (w 0x2b2057c4230f49 0x92c056c515013a 0x30c46240b587ea 0x2ee1b08770816f)) (q (w 0x170a064c3610b31 0xafa04ac0950142 0x16a403340cb89d6 0x1edc01e87d880cf) (w 0x6ba066c1eb045a 0xf3a06bc45b12f2 0x1d441bf40238046 0x376299871e81b7))))) (q (q (q (q (w 0x3ae04d826503f1 0x40206ec37501b9 0x2302079c1d304be 0xcac43041018836) (w 0x3a41c4882d0092 0x27406785eb01aa 0x10bc3d883b481d3 0x30c1b8880f10b6)) (q (w 0x30c2a583b88207 0x3b609a80ec820f 0x97c056c3f50159 0x144410e83b8821b) (w 0xebc177848c822f 0x14a08ec36309da 0x56c2c940538846 0x7cc05e8226824b))) (q (q (w 0x25e42c841278a96 0x4be09f85fe8253 0x167209ac5151295 0x70426d413b8ac2) (w 0xb8c44585e6827b 0x10e19f80428287 0x51611f819b02e5 0xbd20a6c01305ad)) (q (w 0x12620a9c54905fe 0x84410c8299027a 0x5560f585490116 0x7ac108821b0b8d) (w 0x132c0e0822a82b7 0x5520b3c54902a2 0x192c115834d047e 0x14c40f5845f0a92)))) (q (q (q (w 0xde41ba85090306 0x8420aac089010a 0x5ae0f5823f0432 0x11fc23d83350989) (w 0x1fc4136820502e7 0x60c298845f0116 0x2241bc83750a12 0x5ac0aa84988113)) (q (w 0x117c2a480850112 0x1d6401840898a62 0x117c0f580890a26 0x60c0c285310a92) (w 0x1fc410481728063 0x90c018815b0102 0x144c122855f0482 0x117c2a481830112))) (q (q (w 0x1a12018c53103d6 0x15b42b583f504be 0x1b1c289854d0a2a 0x85441c80a9010a) (w 0x23c423d84b5034a 0x15240a88187026e 0xc429881eb08be 0x144c2cd813c8113)) (q (w 0x7ac04080850456 0x1264325834d0a62 0x2062a4845f0112 0x4dc23d81a50429) (w 0x2e40b340858a62 0xc40408085030e 0x54a018c1eb08be 0xb1c018800b08be)))))))) (q (q (q (q (q (q (q (w 0xba4240403188be 0xc2040c5310272 0x4dc41c40318956 0x21629882870832) (w 0x1692044c3d70d21 0x137a045c69d013a 0xab42b881ad064a 0x4de31288650562)) (q (w 0x16f209cc09b11e9 0x2ba09ec5eb05a6 0x8c446f40af8a86 0x16b4211826a82a3) (w 0x152c0a8828f1236 0x54e20986c082a3 0x25c20aac5330e11 0x1074033415b884a))) (q (q (w 0x1a6145806880cf 0x1aa0b3c3c10df9 0x44405d406b8186 0x21614580848177) (w 0x10a048c4a50121 0x138c08e40438a7e 0x57629e815c823b 0x23ca014c4a30051)) (q (w 0xbc14282870e0e 0x23b4363402f8296 0x5c34c416b802e 0x62c23741738d4a) (w 0x8b4143822282ef 0x1a140b5868682f7 0x60e29088ae82fb 0x1a9c00b80010d35)))) (q (q (q (w 0xdcc1fc887c830b 0x63612581de8317 0x1a7a0c9c1eb0e69 0x9cc43c419b87d6) (w 0x67e0e787fa833b 0x69625c89410269 0x4a622d84c90251 0x1d3a0d3c51d03d1)) (q (w 0x3a0c3c1870eb2 0x12542d341a98186 0x4dc22441ab8772 0x54209bc3ef04be) (w 0x1ef4012850b05ee 0x4de0828136804b 0x4ea0a8c09d11e9 0x106433f413b8636))) (q (q (w 0x6ce1938766835f 0x19fa0dcc0310fc9 0x5ac34f41bf84f2 0x17c18e41c18d56) (w 0x10b409d405d80ba 0x4ee09080ea80bf 0x1aa200fc01f00a5 0x1720e5c0651086)) (q (w 0x1763598615013e 0x1741e883f9117d 0x19b202ec43b0c2a 0x259c363409f8ec2) (w 0x18e2ca8062839b 0x60c13283ef0195 0xb3401781ba8197 0x62017c22d0942))))) (q (q (q (q (w 0x894354854902a6 0x19620e9c28d00d6 0x28c08481fd031a 0x146433686b3051a) (w 0x19fc0e981f103c6 0x6da084c1d303d6 0x217408181570b62 0x8842a583bd0bce)) (q (w 0x103c4b34157851a 0x19436386c9031b 0x32c33f41b78d66 0x1b1c0db87b703a7) (w 0x1a740ab86a900ca 0x1b1a084c6b30212 0x19fc0f181830396 0x7320abc7b70dde))) (q (q (w 0x1c9c3548065081e 0x1b2409c81cb8cfe 0x43c32c804f02ae 0x426359866d0212) (w 0x1d5c34e83bd0205 0x1aa4002854b00fe 0x33c39b86c700ca 0x3e409c804b008e)) (q (w 0x72c04d810f0cb2 0x19436340478d92 0x11e0ab80468397 0xa4c0abc0cb0d8d) (w 0x9cc2d841cd8d66 0x36c0ee82c30596 0x7340db86a90a96 0x1e244a440db80d2)))) (q (q (q (w 0x36c33f86cd0832 0x8840848069008e 0x62023c28d0d66 0x23940b6869d005e) (w 0x1ba017c1eb00aa 0x84c20c82bd0342 0x14cc05580391002 0x640dc815280ab)) (q (w 0x71402b80550d3a 0xbc336834f0cb2 0x19436381d303d6 0x19fc017809e80ab) (w 0x3e408786590196 0x2c03286c700aa 0x30c05f80b90d52 0x11e35980470162))) (q (q (w 0x1a7436384591271 0x14d4364885d1086 0x15633f851b09c6 0x68c08f81b30c6d) (w 0x98c2b583cb0712 0x24e41f484f109d2 0x6d4300828080d3 0x39c304858f00c2)) (q (w 0x1863a282d90822 0xe2403083211121 0x68c0fe811f07d6 0x13c427483670ef6) (w 0x1b1c42186c90eae 0x146c151845900d2 0x8c433f866d00aa 0x1acc023822d0d52)))))) (q (q (q (q (q (w 0xef4081815680ab 0x1aa42a580550d3a 0x1acc023822d0cfe 0x3c41a880ee80ab) (w 0x154032815680c3 0x1acc023822d0cfe 0x16dc19684ba808f 0x24b408d81350242)) (q (w 0x26c13280eb12f6 0x1fba02ac5150cfe 0x1de42598419050e 0x14cc05580391002) (w 0x242c02a822d03d6 0xc5c02e82ef0d92 0xd8408a805711a6 0x14e40ac801d0d8e))) (q (q (w 0x1a741e082e3001a 0x1fc43e2400d82d6 0x19fc05886df051a 0x3ec003813901a6) (w 0x196116867e80af 0x1964027813900ae 0x1a741e08159001a 0x154364400d82d6)) (q (w 0x79c08f811300ba 0xf04363818301d6 0x7433f816b0d3a 0x107c3e080de80ab) (w 0x53c07a80ef0832 0x44c05f82210076 0x8b40ac8463051a 0x2c0b5869d0a66)))) (q (q (q (w 0x10401b830e8077 0xd401f830e806f 0xb8439880370442 0xec35d80850316) (w 0x56411686050016 0x1540b5869d0782 0x4bc35d400d801a 0xffc13d887b118e)) (q (w 0x1ec436486c10d9e 0x1bd4080840705de 0x2f449587bb015e 0x152c1df86c703e6) (w 0x4ec35d403786e2 0xee3e7867f0d8e 0x62c29781670639 0x30401b800b0076))) (q (q (w 0xefc00e837100da 0x13c40c140378a96 0x1454393867f0116 0x1aa401b801d0d8e) (w 0x1fcc112400d801a 0xbf400581f31256 0x152c44586c90e5e 0x743638025077e)) (q (w 0x29416140258462 0x36404187070726 0x13e4078403786ea 0xf04089803700c2) (w 0x13d4364837502ce 0x2c0f982250e26 0x8c436382210292 0x1aa4146816b0d3a))))) (q (q (q (q (w 0x19b4431801d004a 0x3ec0648658804b 0xb9406781750606 0x153c15f83db0046) (w 0x174364809b04ca 0x1a7433f83c105c6 0x30c354816b005e 0x8c400e86c70162)) (q (w 0x44c02c80070012 0x4a431384de800f 0xf941fb84f103ca 0x116c36e8903034a) (w 0x1b2435d81bb0a9e 0x174076809b04ca 0xbc34e867f0782 0x74363851502d6))) (q (q (w 0x8c421c81130012 0x52c3608537051a 0x1aa004c0071232 0xefc2a584250b82) (w 0x8c400380090d52 0x11c006866d004a 0x26393867e800f 0x18a006c08d0d45)) (q (w 0xca40a6401d87d6 0xf22011c5cf0e52 0x672012c1fd09d6 0xb433f402f851e) (w 0x12741978314805b 0x1cc400d40378626 0xd401e80368037 0x1a1400b8686806f)))) (q (q (q (w 0x7607f801c8077 0x19fa01ec2530991 0x78c0c1403f9002 0xf0439884508083) (w 0x7bc33f40478316 0x3f404d817880ab 0x166096867e80af 0x19fa02ec20f0cfd)) (q (w 0x9bc33f40618426 0x1a6106867e80c7 0x19fa035c0a90cfd 0x14b433f406f8156) (w 0x216299867e8107 0x19fa045c5310cfd 0x8bc33f408d8262 0x2960f5867e813f))) (q (q (w 0x8d2054c1330cfd 0x9d433f40ab83ea 0x2e63b6867e815f 0x19fa05fc74d0cfd) (w 0x1d0433f40c98dd2 0x34e0de867e8197 0x19fa06cc7230cfd 0x209433f40db9126)) (q (w 0x39e3e7867e81bf 0x19fa075c8cb0cfd 0x105c33f40ed8fda 0x3460fa80d081df) (w 0x19fa06ec0dd0cfd 0x33433f40f182aa 0x206040867e819b 0x19fa01cc0390cfd))))))) (q (q (q (q (q (q (w 0x5ec33f40318062 0x3ee0c9867e81eb 0x1dda081c8770cfd 0x7e2008c0130022) (w 0x123a009c0a70362 0x87c2d340a789da 0x14241d884d10042 0x8617d8547075e)) (q (w 0x92084c3230a75 0x1c34740258a42 0x44e1fb8330821f 0x251208ac18f02ed) (w 0x46e21282fb077e 0x362017c5ab005d 0x1ac00540d99116 0x165a08fc39501ce))) (q (q (w 0x154422481370682 0x113a090c3ef0ade 0xc8403941298e62 0x19c09440738712) (w 0x19e1df84230b52 0x66a077c0ef0cd9 0xbec00a412987de 0x2a6054866c802b)) (q (w 0xab402b81ad0c81 0x35406782b1004e 0x15e04d82570a36 0x17a08bc505022d) (w 0x10cc010405f8a86 0x3d605280f48043 0x6aa012c2590049 0x153c0b4412d8a82)))) (q (q (q (w 0x460508010825f 0x19b2014c45b0051 0x12c4336405980b2 0x4c6257866c8143) (w 0x19b2099c2310cd9 0x27c336408d811a 0x4d60a3866c813f 0x19b209bc14b0cd9)) (q (w 0x5c433641398292 0x51e0b7866c8277 0x72055c1590155 0x4dc24d401d813a) (w 0x12dc08941498a92 0x95c04c80568227 0x26607e80578136 0x216c03f80750d3d))) (q (q (w 0x33c013804d000a 0xe6c04d80ff01aa 0x3c2d686b500ff 0x222414f85490012) (w 0x24c2e1400f8b0e 0xc1c1d94093812a 0x4cc3ec409b8772 0x143c1a3414b826e)) (q (w 0x2c4110822704f6 0x5362a4813702ba 0x37607380dd0015 0xf54289838d0055) (w 0x11840f987b107a6 0x50c04d800b10da 0x152c17182db1116 0x362015c3710182))))) (q (q (q (q (w 0xac06e409b851e 0xae1b880c1023e 0x4ea060c0a901d5 0x3206cc223028a) (w 0x13c0a840dd9086 0x6bc09a80f4809f 0x16405c40e780c6 0x3d638682ac81d7)) (q (w 0x151421b829f032d 0x4e406280fa8277 0x2bc07540c5813e 0x1a12057c083013e) (w 0xa7c0d44087810e 0x27c06f40eb886e 0x50e1e3820a81bf 0x1d5a0a7c9230381))) (q (q (w 0x44013800506d2 0x4ec07c822901aa 0x3ac06185b50ab6 0x161cd851b0146) (w 0x156c09d80f900ad 0x1a2407580c30b6a 0xf6c3c54005800a 0x150c029806700da)) (q (w 0x654235825c8023 0x4c0fc873307e2 0x28c12c85bf004a 0x146c00880888027) (w 0x1634e80050132 0x22c400680130d69 0x702008c005001b 0x4c0a7402587ae)))) (q (q (q (w 0x4600280110027 0x14008803b0049 0x1404c8684800b 0x5ac354400581be) (w 0x71a002c0050023 0x5140a3403b820a 0x1434e4053843e 0x15e1eb86b4800b)) (q (w 0x16a002c0070009 0x143c05b405b8a82 0xbec09881370292 0x1a3c0068067800a) (w 0xde401b800a801b 0xbec00a87e30036 0x4c00ac3bf05f2 0x5f400680050262))) (q (q (w 0x14098800d002a 0x52c2878148801b 0x14006813105f6 0xd8c04e80e08027) (w 0x143c0178186802b 0x52c405807b052a 0x16ac1478133026e 0x4c00680050382)) (q (w 0x4dc2e6400d87ae 0x4e00280a5013e 0x344002400d801a 0x6e00680670d2a) (w 0x1409b851b00b5 0x4cc02087d8805f 0x6c34f802f0d0a 0x4c0068005026e)))))) (q (q (q (q (q (w 0xa741a98382800b 0xc08b400d8302 0x34110871310d2 0x2ac14f80c3086e) (w 0x3645886b28007 0x142ad88430005 0x1fa001c0170d52 0x141eb80c30a86)) (q (w 0xc0128003086e 0x15c06e86888007 0x9a2001c003001a 0xc21d85870132) (w 0xf6c072400d87ae 0xefc398811d089e 0x150c14785a3098e 0x16b402f84a70846))) (q (q (w 0x1b04002800d0006 0xc4918024801b 0x14440964003801a 0x30c14f87630dda) (w 0x156c42180ab001b 0x30c0074013886e 0xc45880130d22 0x54083400f800a)) (q (w 0xc007843705f6 0x2ac21b800c801f 0x14001855b01ba 0x360078057001e) (w 0x44006811b0005 0x13dc031803e8007 0x1122006c09b0fd6 0x1bec1b4802702ca)))) (q (q (q (w 0x1d444380d507d6 0xb41238463013a 0x3f400286b30736 0xc00480030d1e) (w 0x1b1c1a2801e801f 0x25a008c09d021a 0x2c18e80b10f22 0x84380892b0fc6)) (q (w 0x441df82fb05f2 0x46007842301fa 0x18543de80650019 0xc05280110d1e) (w 0x3600784230876 0x129c3f280310d81 0xc00686a90032 0xe1a001c69d000a))) (q (q (w 0x97c090400585b2 0x2174001400d820a 0x461de802a801f 0x1d2a009c3eb0d41) (w 0xa5c3b4401587d6 0xedc080831c802f 0x12c2e1401b877e 0x860c286c2803f)) (q (w 0x1a9a012c0010d51 0x1aaa013c6c5001e 0x492015c6cb001e 0x1ada017c63f0c7a) (w 0x33a007c6a3001e 0x264087403780ee 0x12e0ad869c8083 0x7a02bc29700f9))))) (q (q (q (q (w 0x33c06a80370166 0xde00186a0803f 0x10e2068043088d 0x6e061854b0035) (w 0x16e1db81610175 0xb8405081c301b1 0x3bc04f80a50152 0x10d41b2405f8082)) (q (w 0x1b1c43d811f077a 0x9436340638082 0x1ac030402580c6 0x12c354405580aa) (w 0x15602080548097 0x154005813900bd 0x29404f80390116 0x1aa201cc0410152))) (q (q (w 0x4202fc0410022 0x145400640118082 0xf6c0234063804a 0x5fc215811110ca) (w 0x1fd40e480710d92 0x22d43d3825f0bd6 0x18c0cf82d30d66 0xe407e80250a2a)) (q (w 0x172012c05f021e 0x10403040398082 0x1760208068808f 0x1ba02fc04100d5) (w 0x10404140618082 0x196020808480c7 0x4aa033c0410149 0x10405c40698082)))) (q (q (q (w 0x1b602080be80d7 0x32a037c0410191 0x10406940758082 0x1ee02081be80ef) (w 0x175203fc04101b5 0x10401640838082 0xfe020803e805b 0x2452042c04101d9)) (q (w 0x10407840898082 0x25e02080cc8117 0xc2040c0410101 0x10407d40318082) (w 0x26e02081028133 0x2a2004c0410011 0x10404640a18082 0x27e020809e811b))) (q (q (w 0x3ba02cc04100b1 0x10406040a38082 0x2a602080ae814b 0x39a055c0410189) (w 0x29c41b40418082 0x2be012869c814f 0x19c06780b101e9 0x29404780a30496)) (q (w 0x1aa42a580fd013e 0x1a3a052c0af02d6 0x2ce05280a30082 0x152c0e0807f0d0d) (w 0x284012816b0166 0x28a03fc0af014a 0x1fe03f80af016a 0x170c1f383690009))))))))) (q (q (q (q (q (q (w 0x1630780950126 0x142ed80490111 0x118c0e7835b0bda 0x25ca044c0af00fe) (w 0x57c0248191000a 0x4fc04482b102c6 0x118c13d827d00fa 0x1464123819900ce)) (q (w 0x1fc25380fd015e 0x2240a080048127 0x2bc03f846306b6 0x2374156824f0113) (w 0x146412381990126 0x1fc25380fd015e 0x24e01886c10d66 0x1240268015111d))) (q (q (w 0x93c074401580fe 0x118c0e480890026 0x91c1cd8027094e 0x9400180310a32) (w 0x4e07e807f015e 0x64403480050bb9 0x4fc0b1815f0092 0x2374158827b00fa)) (q (w 0x129c03384630026 0x1464123839b004e 0x3f403f80af0062 0x161cd8093001e) (w 0x12fc28680810e15 0x6c1d983b11256 0x1094061854b077e 0x1600286c7001f)))) (q (q (q (w 0x1aa4002810d015d 0x48c01d8108800b 0x5ac0574013881e 0x129c0434005800a) (w 0x2434a401b8d1a 0x9e00280250d0a 0x3fc04e801501a9 0x1434480270a32)) (q (w 0x140078690802b 0x13241778032801f 0x13b41b381b3020e 0x94c133838906c6) (w 0x27405683f50e42 0x9c28c800f0a9e 0x109403f80310d1a 0x1c0028687002a))) (q (q (w 0x1a4c00486ac801f 0x140128003001e 0xc4012801a8013 0x241cd800500fe) (w 0xfc0054005800e 0x1b2004c0650116 0xb404f80ab0136 0x3e061854b00ca)) (q (w 0x3434f4015800a 0x27c03b80170152 0x30c00a876b005a 0x11a00ac0050a96) (w 0x5e0328061011a 0x4d409c80750011 0x19c05482970442 0x343554009813e))))) (q (q (q (q (w 0x27c00b88630012 0x1a543528517005a 0x260028067002a 0x2c02f80bd00d9) (w 0x19c04f80ab002e 0x1a8a00ac54b00ca 0x2600486970022 0x1a14344800f0d0d)) (q (w 0x1ca004c0050012 0x23c22284490822 0x2a4125805d0252 0x9ec14b82ad00b2) (w 0xb404f80c3044a 0x14642a5806706fa 0x1acc00280fd0012 0x2b401e80a6801f))) (q (q (w 0x2a422486910bea 0xa5c34680510312 0x264112813f0f3e 0xfac3c1840b0186) (w 0x1a24016809f01fe 0x2429a800f0d16 0x3e002854b00ce 0x3c352801d0d45)) (q (w 0x172004c0050012 0x22c0058061011a 0x260038008801f 0xec00981d110e1) (w 0x10c06b8323088e 0x436340118216 0x1a1425180108027 0xe6c00981c102e6)))) (q (q (q (w 0x140b5840f0a7a 0x440a680208023 0x103c29e839b013e 0x4e403a800e8023) (w 0x22009c09f026a 0x63400440118022 0x20a008c0110037 0x50c1d2848b0122)) (q (w 0x14f41b5872d00f2 0x187200ec45b081e 0x860858323027a 0xbc1ee846d0b79) (w 0x842aa8079003a 0x38c091889f0646 0x12a40cc82d3018e 0x103c29e86bd102a))) (q (q (w 0x7600080050216 0x2400e80010d21 0x114342401d8022 0x24008816b003a) (w 0x2635980070036 0x241a008c0050d75 0x2f40938085026e 0x2a401f800b06f2)) (q (w 0x19c2a5809f0156 0x1d200dc00500c6 0x2a400d8057026a 0x7636386a900ce) (w 0x33c32c80b100b5 0x7404e80fd009e 0x12c08786a90d8e 0x12c087810d0012)))))) (q (q (q (q (q (w 0x46401140098012 0x3dc035860f01aa 0x3f428b824b054a 0x7c0ea401d8946) (w 0x17a42f885f710a2 0xab4158827d022a 0x7400885170012 0x35c014845b02d6)) (q (w 0x24251853d01fa 0x17ac038401d8022 0x2407e82d304be 0x4bc490814c803f) (w 0x7412f81130d82 0x3f404f8251034e 0x153c008853d003e 0x5ac34e80650396))) (q (q (w 0x3a004c10f0012 0x1ec3ce400f8082 0xa6411140118016 0x1ab405480130a8a) (w 0x2404f80670056 0x1b409c809a8027 0x19404f8067044e 0x218c00486cb0a8a)) (q (w 0x5c00a80130002 0x42009c067013e 0x2436440118136 0x15140328010802b) (w 0x2c43c6806e8023 0x4409c82270446 0x4c2b280150a8a 0x11841518065002e)))) (q (q (q (w 0x3f404f8067090a 0x4d43fb4013800a 0x6c1258075055a 0x152c07e809f00ce) (w 0x6c08686ca8037 0xc1f180190d5a 0x242428013006e 0x14c0354013800a)) (q (w 0x88c01a829900b2 0x5c0088139044e 0x151404f806700ca 0x118436280030023) (w 0x26a00cc0050012 0xe40238053006a 0xc14c806500b2 0x4dc30988d9002a))) (q (q (w 0x19c00982a30032 0x14a009c009013e 0x15401c800b006a 0x2e04f806700ca) (w 0x2400980070d25 0xa6402c800a800f 0x151409b88d9044e 0x2e04f8067002e)) (q (w 0x11840088097001d 0xdc04f85450016 0x2e0048005000e 0x1c005837d0005) (w 0x43c00681ca800f 0x1c0168001102a 0x2292000c6b3000a 0xd840bf886707b6))))) (q (w 0x3cc3d386590392 0x145c0cf842b1156 0x3f435d804b0396 0x2400080150782) (w 0xdc0878005000e 0x52000c37d0012 0x10006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h56 h60 h64 h76 h79 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1314 u28 28) u154 154),Z2367,Z3606⟩,⟨(R u65 Z434 65),(R (R Z1574 u15 15) u27 27),Z2592,Z4048⟩,⟨(R u14 Z791 14),Z1810,(R u121 Z2936 121),(R u14 Z791 14)⟩,⟨(R u85 Z1060 85),Z2135,Z3208,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1388 91),Z2413,Z3668⟩,⟨(R u12 Z474 12),(R u79 Z1599 79),Z2647,Z4123⟩,⟨Z898,(R u37 Z1906 37),(R u57 Z2953 57),Z898⟩,⟨(R u85 Z1108 85),Z2185,Z3260,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u79 Z556 79),Z1651,Z2797,(R (R Z4150 u56 56) u120 120)⟩,⟨Z946,(R u37 Z1960 37),(R u121 Z3036 121),Z946⟩,⟨(R u85 Z1170 85),(R u100 Z2260 100),Z3323,(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u14 Z1517 14),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4019⟩,⟨(R u14 Z687 14),(R u100 Z1752 100),(R u57 Z2919 57),(R u14 Z687 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2055 100),(R u121 Z3143 121),(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1231 u120 120),Z2335,Z3501,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1328,Z2383,Z3632⟩,⟨(R u65 Z447 65),Z1583,Z2606,Z4070⟩,⟨(R u12 Z795 12),(R u100 Z1849 100),(R u121 Z2940 121),(R u12 Z795 12)⟩,⟨Z1076,(R (R Z2143 u44 44) u170 170),Z3226,Z1076⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1392 91),(R u79 Z2417 79),Z3694⟩,⟨Z495,(R (R Z1627 u28 28) u160 160),(R u60 Z2662 60),(R (R Z4129 u56 56) u120 120)⟩,⟨(R Z906 u17 17),(R u37 Z1911 37),(R u121 Z2977 121),(R Z906 u17 17)⟩,⟨Z1129,(R (R Z2193 u44 44) u171 171),Z3293,Z1129⟩⟩,⟨⟨(R u12 Z149 12),Z1496,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u12 Z567 12),Z1656,Z2823,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u91 Z970 91),(R u37 Z1972 37),(R u121 (R u91 Z3040 91) 121),(R u91 Z970 91)⟩,⟨Z1187,(R u37 Z2284 37),Z3351,Z1187⟩⟩,⟨⟨Z365,Z1527,Z2557,Z4026⟩,⟨(R (R u14 Z697 14) u142 142),Z1757,(R u57 Z2924 57),(R (R u14 Z697 14) u142 142)⟩,⟨Z1018,(R u57 Z2074 57),Z3168,Z1018⟩,⟨(R (R Z1256 u17 17) u27 27),Z2341,Z3517,(R (R Z1256 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1337,Z2390,Z3641⟩,⟨(R u14 (R u12 Z460 12) 14),(R u79 Z1587 79),(R Z2618 u179 179),Z4077⟩,⟨(R u79 Z812 79),(R u100 Z1867 100),(R u121 Z2944 121),(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),Z2165,(R (R Z3233 u64 64) u191 191),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1425 91),(R u79 Z2424 79),Z3773⟩,⟨Z512,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u100 Z2689 100),Z4134⟩,⟨Z923,(R u101 Z1934 101),(R u121 Z2981 121),Z923⟩,⟨(R u21 Z1140 21),Z2218,(R (R Z3311 u120 120) u124 124),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1504,Z2483,Z3903⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1729,Z2849,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z980 91),(R u101 Z1999 101),(R u57 Z3111 57),(R u91 Z980 91)⟩,⟨Z1196,(R u101 Z2311 101),Z3375,Z1196⟩⟩,⟨⟨Z402,Z1539,(R Z2565 u178 178),Z4033⟩,⟨(R u79 Z773 79),Z1782,(R u57 Z2928 57),(R u79 Z773 79)⟩,⟨Z1037,(R u121 Z2093 121),(R (R Z3184 u64 64) u190 190),Z1037⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2346,Z3524,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u91 Z1372 91),(R Z2408 u15 15),Z3661⟩,⟨(R u14 (R u12 Z470 12) 14),(R u91 Z1592 91),Z2642,Z4116⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 (R u57 Z2949 57) 60),Z883⟩,⟨(R u85 Z1103 85),Z2169,(R Z3237 u191 191),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1452 21),(R u79 Z2428 79),Z3817⟩,⟨(R u91 (R u79 Z550 79) 91),Z1643,Z2771,Z4141⟩,⟨Z929,(R u101 Z1941 101),(R u60 (R u57 Z3002 57) 60),Z929⟩,⟨(R u85 Z1157 85),Z2222,Z3318,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1513,Z2487,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u79 Z656 79),(R (R Z1735 u33 33) u36 36),(R (R Z2855 u117 117) u120 120),(R u79 Z656 79)⟩,⟨Z989,Z2026,(R Z3129 u53 53),Z989⟩,⟨Z1213,Z2325,Z3488,Z1213⟩⟩,⟨⟨Z406,(R Z1550 u78 78),Z2588,Z4041⟩,⟨Z777,(R u100 Z1797 100),(R u121 Z2932 121),Z777⟩,⟨Z1041,(R u121 Z2106 121),Z3204,Z1041⟩,⟨(R (R Z1309 u28 28) u154 154),Z2356,Z3547,(R (R Z1309 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1322,Z2369,Z3608⟩,⟨(R u65 Z437 65),(R (R Z1579 u15 15) u27 27),Z2593,Z4049⟩,⟨(R u14 Z792 14),(R Z1817 u97 97),(R u121 Z2937 121),(R u14 Z792 14)⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u170 170),Z3209,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1389 91),Z2414,Z3670⟩,⟨(R u12 Z475 12),Z1606,(R u60 Z2649 60),Z4124⟩,⟨Z899,(R u37 Z1907 37),(R u57 Z2954 57),Z899⟩,⟨(R u85 Z1109 85),Z2188,Z3261,(R u85 Z1109 85)⟩⟩,⟨⟨Z139,(R u85 Z1488 85),(R (R Z2457 u44 44) u176 176),Z3824⟩,⟨(R u91 (R u79 Z557 79) 91),Z1653,(R (R Z2802 u117 117) u120 120),Z4152⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1961 37),(R u121 Z3037 121),(R (R Z957 u17 17) u27 27)⟩,⟨(R u85 Z1171 85),(R (R Z2272 u76 76) u124 124),Z3325,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1518,Z2541,Z4023⟩,⟨(R u14 Z689 14),(R u100 Z1753 100),(R u57 Z2921 57),(R u14 Z689 14)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2064,(R u121 Z3144 121),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1235,(R u14 Z2336 14),Z3503,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1330,Z2385,Z3633⟩,⟨(R u65 Z450 65),(R u91 Z1584 91),Z2613,Z4071⟩,⟨(R u12 Z796 12),(R u100 Z1850 100),(R u121 Z2941 121),(R u12 Z796 12)⟩,⟨(R u21 Z1077 21),Z2144,Z3227,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1393 91),(R u79 Z2418 79),Z3697⟩,⟨Z505,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2676 100),Z4131⟩,⟨(R Z908 u17 17),(R u37 Z1912 37),(R u121 Z2978 121),(R Z908 u17 17)⟩,⟨(R u21 Z1130 21),(R (R Z2194 u44 44) u171 171),Z3294,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1500,Z2465,Z3868⟩,⟨(R u12 Z570 12),Z1657,Z2824,Z4167⟩,⟨(R u91 Z971 91),(R u101 Z1987 101),(R u121 (R u91 Z3041 91) 121),(R u91 Z971 91)⟩,⟨Z1188,(R u37 Z2287 37),Z3352,Z1188⟩⟩,⟨⟨Z372,Z1530,Z2560,Z4027⟩,⟨(R u79 Z751 79),Z1758,(R u57 Z2925 57),(R u79 Z751 79)⟩,⟨Z1019,(R u57 Z2076 57),(R (R Z3179 u64 64) u190 190),Z1019⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u14 Z2342 14),Z3519,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1338,Z2394,Z3644⟩,⟨(R u12 Z462 12),Z1588,(R Z2619 u179 179),Z4078⟩,⟨(R u79 Z813 79),(R u100 Z1868 100),(R u121 Z2945 121),(R u79 Z813 79)⟩,⟨(R u21 Z1082 21),Z2166,(R (R Z3234 u64 64) u191 191),(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1431,Z2425,Z3810⟩,⟨(R u12 Z516 12),Z1634,(R (R Z2695 u120 120) u124 124),(R (R Z4137 u56 56) u120 120)⟩,⟨Z924,(R u101 Z1936 101),(R u121 Z2982 121),Z924⟩,⟨(R u21 Z1142 21),Z2219,(R (R Z3315 u120 120) u124 124),(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u14 Z1510 14),Z2484,Z3907⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1730,Z2850,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z981,(R u101 Z2000 101),(R u57 Z3112 57),Z981⟩,⟨Z1199,(R u101 Z2316 101),Z3427,Z1199⟩⟩,⟨⟨Z403,Z1541,(R Z2567 u178 178),Z4035⟩,⟨(R u79 Z774 79),Z1785,(R (R u57 Z2929 57) u185 185),(R u79 Z774 79)⟩,⟨Z1038,(R u121 Z2096 121),Z3198,Z1038⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u14 Z2347 14),Z3525,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1375 91),Z2409,Z3663⟩,⟨(R u14 (R u12 Z471 12) 14),(R u91 (R u79 Z1596 79) 91),Z2644,Z4117⟩,⟨Z894,(R u101 Z1895 101),(R u60 (R u57 Z2950 57) 60),Z894⟩,⟨(R u85 Z1104 85),Z2170,Z3252,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1456 21),Z2435,Z3818⟩,⟨(R u79 Z551 79),Z1644,(R (R Z2776 u53 53) u56 56),(R (R Z4144 u56 56) u120 120)⟩,⟨(R Z930 u81 81),Z1957,(R u57 Z3010 57),(R Z930 u81 81)⟩,⟨(R u85 Z1159 85),Z2250,Z3319,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u14 Z1514 14),(R u57 Z2490 57),Z3916⟩,⟨(R u79 Z657 79),(R u100 Z1749 100),(R (R Z2856 u117 117) u120 120),(R u79 Z657 79)⟩,⟨Z990,(R (R Z2034 u36 36) u56 56),(R u121 Z3132 121),Z990⟩,⟨Z1216,Z2329,Z3491,Z1216⟩⟩,⟨⟨(R u1 Z408 1),Z1553,Z2589,Z4042⟩,⟨(R u14 (R u12 Z788 12) 14),(R u100 Z1799 100),(R u121 Z2933 121),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1044 21),(R Z2112 u97 97),Z3205,(R u21 Z1044 21)⟩,⟨(R (R Z1310 u28 28) u154 154),Z2358,Z3551,(R (R Z1310 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1325,Z2372,Z3610⟩,⟨(R u65 Z441 65),(R u91 Z1580 91),Z2594,Z4068⟩,⟨(R u14 Z793 14),(R u100 Z1845 100),(R u121 Z2938 121),(R u14 Z793 14)⟩,⟨(R u85 Z1066 85),(R (R Z2140 u44 44) u170 170),Z3210,(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R u91 Z1390 91),(R u79 Z2415 79),Z3690⟩,⟨(R u14 Z478 14),Z1609,Z2651,Z4125⟩,⟨Z901,(R u37 Z1908 37),(R u57 Z2955 57),Z901⟩,⟨(R u85 Z1111 85),(R (R Z2191 u44 44) u171 171),Z3262,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R u85 Z1490 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u91 Z558 91),Z1654,(R (R Z2803 u117 117) u120 120),Z4153⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1969 37),(R u121 (R u91 Z3038 91) 121),(R (R Z962 u17 17) u27 27)⟩,⟨Z1180,(R u37 Z2278 37),Z3327,Z1180⟩⟩,⟨⟨(R u79 Z335 79),(R u14 Z1519 14),Z2547,Z4024⟩,⟨(R (R u14 Z692 14) u142 142),(R u100 Z1754 100),(R u57 Z2922 57),(R (R u14 Z692 14) u142 142)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2067 57),Z3158,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u14 Z2339 14),Z3505,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,Z1335,Z2387,Z3635⟩,⟨Z455,(R u91 (R u79 Z1585 79) 91),(R Z2615 u179 179),Z4072⟩,⟨Z797,(R u100 Z1865 100),(R u121 Z2942 121),Z797⟩,⟨(R u21 Z1078 21),Z2163,Z3231,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1421 91),Z2420,Z3752⟩,⟨(R (R Z506 u76 76) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2677,Z4132⟩,⟨Z920,(R u37 Z1913 37),(R u121 Z2979 121),Z920⟩,⟨(R u21 Z1131 21),(R (R Z2195 u44 44) u171 171),Z3300,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1501,Z2474,Z3872⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1658,(R (R Z2829 u53 53) u56 56),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,⟨Z972,(R u101 Z1996 101),Z3105,Z972⟩,⟨Z1190,(R u37 Z2291 37),Z3359,Z1190⟩⟩,⟨⟨(R Z375 u136 136),Z1533,(R Z2562 u178 178),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u79 Z757 79),(R Z1763 u97 97),(R u57 Z2926 57),(R u79 Z757 79)⟩,⟨Z1024,(R u57 Z2080 57),(R (R Z3180 u64 64) u190 190),Z1024⟩,⟨(R u121 Z1268 121),(R u14 Z2344 14),Z3521,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1339,Z2399,Z3645⟩,⟨(R u12 Z463 12),(R u79 Z1589 79),Z2639,Z4114⟩,⟨Z823,(R u100 Z1869 100),(R u60 (R u57 Z2947 57) 60),Z823⟩,⟨(R u21 Z1083 21),Z2167,(R (R Z3235 u64 64) u191 191),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1446 u76 76) u124 124),(R u79 Z2426 79),Z3811⟩,⟨(R u12 Z521 12),Z1640,Z2753,Z4139⟩,⟨Z925,(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60),Z925⟩,⟨(R u21 Z1144 21),Z2220,(R (R Z3316 u120 120) u124 124),(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1511,Z2485,Z3909⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1732,Z2851,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z982 91),Z2011,(R u57 Z3117 57),(R u91 Z982 91)⟩,⟨(R Z1205 u56 56),(R u101 Z2317 101),Z3430,(R Z1205 u56 56)⟩⟩,⟨⟨Z404,Z1544,Z2571,Z4039⟩,⟨(R u79 Z775 79),(R (R Z1788 u33 33) u36 36),(R u121 Z2930 121),(R u79 Z775 79)⟩,⟨Z1039,(R u121 Z2100 121),Z3199,Z1039⟩,⟨Z1288,(R u14 Z2348 14),Z3545,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1381 91),Z2411,Z3665⟩,⟨(R u14 (R u12 Z472 12) 14),(R u91 Z1597 91),Z2645,(R (R Z4120 u56 56) u120 120)⟩,⟨Z896,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2951 57),Z896⟩,⟨(R u85 Z1106 85),Z2181,Z3258,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1458 21),Z2437,Z3820⟩,⟨(R u91 Z554 91),Z1647,(R (R Z2777 u53 53) u56 56),Z4146⟩,⟨(R Z932 u81 81),Z1958,(R u57 Z3011 57),(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),(R u100 Z2251 100),Z3321,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1515,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3917⟩,⟨(R u79 Z660 79),(R u100 Z1750 100),(R u57 Z2917 57),(R u79 Z660 79)⟩,⟨Z1001,(R u100 Z2042 100),(R u121 Z3137 121),Z1001⟩,⟨Z1219,Z2330,Z3495,Z1219⟩⟩,⟨⟨(R u1 Z415 1),Z1557,Z2590,Z4043⟩,⟨(R u14 (R u12 Z789 12) 14),(R u100 Z1800 100),(R u121 Z2934 121),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u21 Z1046 21),Z2117,Z3206,(R u21 Z1046 21)⟩,⟨(R (R Z1311 u28 28) u154 154),Z2361,Z3557,(R (R Z1311 u28 28) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1326,Z2382,Z3613⟩,⟨(R u65 Z443 65),(R u79 Z1582 79),Z2600,Z4069⟩,⟨(R u12 Z794 12),(R u100 Z1846 100),(R u121 Z2939 121),(R u12 Z794 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2141 u44 44) u170 170),Z3211,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1391 91),Z2416,Z3691⟩,⟨Z479,Z1620,(R u60 Z2656 60),Z4126⟩,⟨Z903,(R u37 Z1910 37),(R u57 Z2956 57),Z903⟩,⟨(R u85 Z1112 85),(R (R Z2192 u44 44) u171 171),Z3263,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u12 Z566 12),Z1655,Z2806,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),(R u121 Z3039 121),(R u91 Z967 91)⟩,⟨Z1182,(R u37 Z2281 37),Z3328,Z1182⟩⟩,⟨⟨(R u79 Z346 79),(R u14 Z1520 14),Z2551,Z4025⟩,⟨(R (R u14 Z693 14) u142 142),Z1755,(R u57 Z2923 57),(R (R u14 Z693 14) u142 142)⟩,⟨Z1016,(R u57 Z2070 57),Z3166,Z1016⟩,⟨(R u57 Z1245 57),Z2340,Z3506,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1336,Z2388,Z3639⟩,⟨Z459,(R u91 Z1586 91),(R Z2616 u179 179),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u79 Z811 79),(R u100 Z1866 100),(R u121 Z2943 121),(R u79 Z811 79)⟩,⟨(R u21 Z1080 21),Z2164,(R (R Z3232 u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1422 91),(R u79 Z2421 79),Z3756⟩,⟨(R (R Z507 u76 76) u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u100 Z2683 100),Z4133⟩,⟨Z922,(R u101 Z1932 101),(R u121 Z2980 121),Z922⟩,⟨(R u21 Z1133 21),Z2217,Z3306,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u14 Z1503 14),Z2482,Z3901⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1712,(R (R Z2830 u53 53) u56 56),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z979 91),(R u101 Z1998 101),(R u57 Z3106 57),(R u91 Z979 91)⟩,⟨Z1193,(R u101 Z2304 101),Z3373,Z1193⟩⟩,⟨⟨Z400,Z1537,(R Z2563 u178 178),Z4032⟩,⟨(R u79 Z771 79),Z1765,(R u57 Z2927 57),(R u79 Z771 79)⟩,⟨Z1036,(R Z2086 u33 33),(R (R Z3181 u64 64) u190 190),Z1036⟩,⟨(R u121 Z1271 121),(R u14 Z2345 14),Z3522,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1340,(R Z2406 u15 15),Z3651⟩,⟨Z469,(R u91 (R u79 Z1591 79) 91),Z2641,Z4115⟩,⟨(R (R Z829 u76 76) u78 78),(R u100 Z1870 100),(R u60 (R u57 Z2948 57) 60),(R (R Z829 u76 76) u78 78)⟩,⟨(R u21 Z1085 21),Z2168,(R (R Z3236 u64 64) u191 191),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R u79 Z2427 79),Z3816⟩,⟨(R (R Z538 u15 15) u27 27),Z1641,Z2770,Z4140⟩,⟨Z927,(R u101 Z1939 101),(R u60 (R u57 Z3001 57) 60),Z927⟩,⟨(R u85 Z1156 85),Z2221,Z3317,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u14 Z1512 14),Z2486,Z3910⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1734 u33 33) u36 36),Z2852,(R (R Z644 u5 5) u15 15)⟩,⟨(R Z985 u81 81),Z2020,(R u57 Z3118 57),(R Z985 u81 81)⟩,⟨(R Z1206 u56 56),(R u101 Z2320 101),Z3445,(R Z1206 u56 56)⟩⟩,⟨⟨Z405,(R Z1547 u78 78),Z2580,Z4040⟩,⟨(R u79 Z776 79),(R u100 Z1796 100),(R u121 Z2931 121),(R u79 Z776 79)⟩,⟨Z1040,(R u121 Z2102 121),Z3200,Z1040⟩,⟨Z1296,(R u14 Z2349 14),Z3546,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1384 91),(R u79 Z2412 79),Z3666⟩,⟨(R u12 Z473 12),(R u91 (R u79 Z1598 79) 91),Z2646,Z4122⟩,⟨Z897,Z1905,(R u57 Z2952 57),Z897⟩,⟨(R u85 Z1107 85),Z2183,Z3259,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),Z2439,Z3821⟩,⟨(R u91 (R u79 Z555 79) 91),Z1650,Z2796,Z4147⟩,⟨Z936,(R u37 Z1959 37),(R u57 Z3013 57),Z936⟩,⟨(R u85 Z1168 85),(R u100 Z2254 100),Z3322,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1516 14),(R u121 Z2516 121),Z4017⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1751 100),(R u57 Z2918 57),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2048 100),(R u121 Z3138 121),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1222,(R u14 Z2333 14),Z3500,Z1222⟩⟩,⟨⟨(R u1 Z421 1),Z1562,Z2591,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u100 Z1801 100),(R u121 Z2935 121),(R u14 (R u12 Z790 12) 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2124,Z3207,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1312 u28 28) u154 154),Z2366,Z3560,(R (R Z1312 u28 28) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
