import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2600730 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105564391079976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773132750418740527108) (lf 1679437) (lf 141304224751857)) (node (node (lf 110511187370117) (lf 16912449603) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 1761367) (lf 3326251)) (node (lf 47832446984211) (lf 855784546461073558) (lf 1585320401457250336) (lf 3309935)) (node (lf 10478020867438799912972) (lf 1728707) (lf 7584211023) (lf 138548666662936))) (node (node (node (lf 4630683653) (lf 109963242962996) (lf 4630683653) (lf 4630683653)) (lf 11745435815) (lf 5302181903) (lf 3195139)) (node (node (lf 96216999387271) (lf 138552693194836) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605737) (lf 2056411) (lf 3408193)) (node (lf 100615985488019) (lf 35738221977629) (lf 135255904026822) (lf 3187075)) (node (lf 1318945) (lf 1630279) (lf 13577312605488242360368) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 12214689846) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929608) (lf 53331750395977) (lf 3178773)) (node (node (lf 1543675923) (lf 16912449643) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 16980385949) (lf 3539273)) (node (lf 1261021641035644936) (lf 4228341791) (lf 16175145129) (lf 10939924496)) (node (lf 53328528744465) (lf 1646665) (lf 1024121) (lf 136350046027806))) (node (node (node (lf 40133852209157) (lf 13422362691) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430754) (lf 114912724066449) (lf 3490079)) (node (lf 46732801155093) (lf 6863008549520194945170) (lf 6510338079) (lf 3539287)) (node (lf 87421711769747) (lf 1441187619047702576) (lf 1941739) (lf 10200834072)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 17181909238) (lf 14228414548)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 14027432133) (lf 141304224686273)) (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 188022327394326) (lf 3424565)) (node (lf 47832446984199) (lf 1107989974220062870) (lf 193520556703776) (lf 3441009)) (node (lf 87971467575436) (lf 46734143692805) (lf 16175194287) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 12282355879) (lf 16040730831) (lf 3293443)) (node (node (lf 113810124955783) (lf 131955757547606) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446953) (lf 14967070875) (lf 3522881)) (node (lf 118208171532423) (lf 68723570810909) (lf 135255903748262) (lf 3416479)) (node (lf 35736342749209) (lf 12027664488512300269574) (lf 9445818464107210014928) (lf 98966650126366))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957412) (lf 53331750363153) (lf 3408153)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 16980222109) (lf 3260747)) (node (lf 87971199107208) (lf 106115691405471) (lf 16712081641) (lf 9664225296)) (node (lf 88521357631641) (lf 44535120453641) (lf 1024053) (lf 12080021539))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 132505178546321) (lf 3309863)) (node (lf 1237015) (lf 12148162724) (lf 6376054815) (lf 3375457)) (node (lf 120409073901723) (lf 141300197744817) (lf 68727060930637) (lf 100065759117336)) (node (lf 123708011454609) (lf 745551) (lf 16980598971) (lf 15033720928)))) (node (node (node (node (lf 1335443) (lf 15771959336) (lf 1335443) (lf 1335443)) (lf 12148056197) (lf 15906480325) (lf 141303956119745)) (node (node (lf 24740957921293) (lf 136352864600136) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 999917328870719638) (lf 3424567)) (node (lf 100615582834835) (lf 1414164371881811994) (lf 15906709669) (lf 3539313)) (node (lf 86441664369572614550765582) (lf 13758963909) (lf 1974385) (lf 13087506460))) (node (node (node (lf 882795696314450053) (lf 138550545711156) (lf 882795696314450053) (lf 882795696314450053)) (lf 1384489) (lf 16040845519) (lf 3514795)) (node (node (lf 26939175854089) (lf 15772418144) (lf 26939175854089) (lf 26939175854089)) (lf 106114751783081) (lf 16980386011) (lf 3211591)) (node (lf 7895918115861830975622) (lf 35738356244535) (lf 62129453998121) (lf 3408255)) (node (lf 53330676293663) (lf 14430052551) (lf 9445818463007429755056) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (lf 1044931881915941000) (lf 123709085573321) (lf 3522841)) (node (lf 29138736029715) (lf 8855301943827497320616) (lf 53332690034775) (lf 3359055)) (node (lf 87971199107208) (lf 105015911309471) (lf 16712016041) (lf 117657408552976)) (node (lf 106113677910169) (lf 12101532530700077023300) (lf 16712130743) (lf 12885426211))) (node (node (node (lf 92918464454791) (lf 876611) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 14698586323) (lf 3424553)) (node (lf 17044108140551) (lf 1482916) (lf 123710025162911) (lf 3490145)) (node (lf 1286173) (lf 140750441922720) (lf 16980517101) (lf 109961363914776)) (node (lf 319523) (lf 1794253) (lf 16980599021) (lf 16107044899)))) (node (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 1695823) (lf 1157563659344150720)) (node (node (lf 918828891648401540) (lf 14227955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 9076798001593970114710) (lf 3391803)) (node (lf 118208171548823) (lf 1126004372998078618) (lf 15570862244) (lf 3449251)) (node (lf 8191210140627843104918) (lf 14295867589) (lf 62129856716849) (lf 123155772080156))) (node (node (node (lf 4764803079) (lf 109963377180726) (lf 4764803079) (lf 4764803079)) (lf 57727649128457) (lf 1712209) (lf 3211535)) (node (node (lf 7674566190327676371080) (lf 16107044971) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 15101239501) (lf 3408201)) (node (lf 13745439023113) (lf 4362592311) (lf 1908937) (lf 83572547584016)) (node (lf 35736342732817) (lf 118211393151111) (lf 2056403) (lf 123155906297886))) (node (node (node (lf 40133852209159) (lf 15772155968) (lf 40133852209159) (lf 40133852209159)) (lf 1925293) (lf 123709085573265) (lf 3375389)) (node (lf 29139004497941) (lf 12148170899) (lf 6510338135) (lf 3359063)) (node (lf 50029859676187) (lf 1581121) (lf 136904835670185) (lf 136349106503696)) (node (lf 88521223381137) (lf 12101532530700077006856) (lf 2039929) (lf 1597603))) (node (node (node (lf 110512261111943) (lf 16107044931) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 8043744303020015894674) (lf 3162411)) (node (lf 47830433718279) (lf 170428463505446) (lf 1008928926708973774) (lf 3342701)) (node (lf 33537319477269) (lf 565315) (lf 16980484301) (lf 10201423896)) (node (lf 1351717) (lf 1925327) (lf 25636487262) (lf 16912449571))))) (node (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 5436448837) (lf 141304224751841)) (node (node (lf 92919001391241) (lf 16913031292) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 52232641372183) (lf 3178801)) (node (lf 30238650327047) (lf 1107989974220161190) (lf 193520556818464) (lf 3342703)) (node (lf 10805813403) (lf 1613893) (lf 7584210991) (lf 86871887822876))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 100949364644900102929432590) (lf 3227907)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672361) (lf 1794203) (lf 3440961)) (node (lf 118208171532435) (lf 68723839311925) (lf 135255904026790) (lf 3219847)) (node (lf 18144022470681) (lf 47834058006599) (lf 13577312604388730732592) (lf 10603487262))) (node (node (node (lf 10134560903) (lf 15772074038) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 62127843418185) (lf 3211543)) (node (node (lf 1812127763) (lf 16913358972) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 16980287693) (lf 3162443)) (node (lf 1261025489527685128) (lf 4228309039) (lf 16712016073) (lf 92368640737296)) (node (lf 53330676293657) (lf 44535120453701) (lf 991317) (lf 138549069316126))) (node (node (node (lf 40134925950981) (lf 13423370312) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 123709085556881) (lf 3244321)) (node (lf 29139004465157) (lf 1482805) (lf 6376087639) (lf 3391835)) (node (lf 102815008792731) (lf 1441187619047702560) (lf 1958123) (lf 10939990040)) (node (lf 106113677861009) (lf 1044945627757707400) (lf 16712122600) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 12148088997) (lf 1712333) (lf 141304224555201)) (node (node (lf 6198790635083801870468) (lf 13422649416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 1540282755446259734) (lf 3522869)) (node (lf 84022336846697872777953286) (lf 9076653868811560468630) (lf 15101321377) (lf 3457393)) (node (lf 1302559) (lf 11953832472922519257092) (lf 132507191861423) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 15772057652) (lf 11074117765) (lf 11074117765)) (lf 11745419399) (lf 14966972615) (lf 3326211)) (node (node (lf 113811198828687) (lf 136353804124246) (lf 113811198828687) (lf 113811198828687)) (lf 62125695639569) (lf 14698569883) (lf 3547567)) (node (lf 118209782210711) (lf 95509714830349899919622172) (lf 1908841) (lf 3506557)) (node (lf 53328528793625) (lf 118211393167559) (lf 9445818464107210014896) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 62127843385361) (lf 3424537)) (node (lf 14161240211) (lf 132503030800529) (lf 1008926177527169180) (lf 3293515)) (node (lf 87971199107208) (lf 106115691372719) (lf 16175145161) (lf 13087408144)) (node (lf 88521357631633) (lf 57729259986953) (lf 696373) (lf 12080930868))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 132506252353681) (lf 3326247)) (node (lf 17044108140563) (lf 1482930) (lf 123710025195735) (lf 3408225)) (node (lf 981871590655615122) (lf 141300197744801) (lf 68727060930605) (lf 105563317338136)) (node (lf 8264866511433774596240) (lf 12175328519692063703106) (lf 16846119099) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 13758931085) (lf 141303419248833)) (node (node (lf 86321394720901) (lf 138551887888456) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 1108007568553951382) (lf 3473719)) (node (lf 118207768879251) (lf 12819325083) (lf 15637979301) (lf 3252619)) (node (lf 105014032031895) (lf 14295834821) (lf 62129856946257) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 14966972559) (lf 3547567)) (node (node (lf 82209907429036952849072136) (lf 131956428636256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849705) (lf 16980336853) (lf 3227975)) (node (lf 7896026205551422750854) (lf 4362592315) (lf 66527500509225) (lf 3441023)) (node (lf 18143888220177) (lf 118210990497927) (lf 2056439) (lf 109961766567966))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 132505178595529) (lf 3244315)) (node (lf 46730922074131) (lf 8855234388183685070992) (lf 6510338139) (lf 3178833)) (node (lf 10738671752) (lf 105015642808479) (lf 15638012073) (lf 123154966773776)) (node (lf 123705863954585) (lf 12101424440460528091144) (lf 2023639) (lf 12886237248))) (node (node (node (lf 110510650499207) (lf 1925187) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 14295916691) (lf 3457321)) (node (lf 30238650343447) (lf 1499191) (lf 123710025097375) (lf 3514795)) (node (lf 18143888236565) (lf 1153027620231053472) (lf 16175177933) (lf 116558433779736)) (node (lf 1351843) (lf 1925325) (lf 17249050861) (lf 16107462768)))) (node (node (node (node (lf 4630585349) (lf 105565196386356) (lf 4630585349) (lf 4630585349)) (lf 10846892702916925472774) (lf 5436465223) (lf 1157561459784024256)) (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622121) (lf 1794139) (lf 3277117)) (node (lf 100615582834823) (lf 35738222026805) (lf 15839297700) (lf 3473785)) (node (lf 8191210140627843104910) (lf 13758931077) (lf 62129722499121) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 10920688686960707141640) (lf 53331750412361) (lf 3326223)) (node (node (lf 7674638256168252850316) (lf 16108052592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 16980386005) (lf 3424585)) (node (lf 18143619751945) (lf 4362592303) (lf 1908905) (lf 85771570872336)) (node (lf 53328528777233) (lf 13893165191) (lf 2056371) (lf 10604077086))) (node (node (node (lf 40134925950983) (lf 131954281152576) (lf 40134925950983) (lf 40134925950983)) (lf 1532079) (lf 132505178595473) (lf 3391773)) (node (lf 46731190542357) (lf 12550856883) (lf 53332690001951) (lf 3424599)) (node (lf 10404369013426501156891) (lf 35738356260897) (lf 1925227) (lf 138548129792016)) (node (lf 106113677893785) (lf 114912455614661) (lf 25233924200) (lf 13422362659))) (node (node (node (lf 84122371432581) (lf 16107724912) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693858444) (lf 1744981) (lf 3244331)) (node (lf 47832447000599) (lf 170428463505430) (lf 1008928926708908190) (lf 3211631)) (node (lf 33537050976269) (lf 581699) (lf 16980484269) (lf 15771828248)) (node (lf 29140078370853) (lf 1794243) (lf 25636487230) (lf 16912769148))))) (node (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 5436448781) (lf 141304224751809)) (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 188022797295686) (lf 3211569)) (node (lf 47830836371463) (lf 1107989974220161174) (lf 1585320401457250336) (lf 3375473)) (node (lf 10537361549) (lf 46734412161093) (lf 13503521126143666798638) (lf 10940022812))) (node (node (node (lf 9463472261) (lf 117659824472116) (lf 9463472261) (lf 9463472261)) (lf 12282306727) (lf 14027448519) (lf 3252619)) (node (node (lf 96217938927759) (lf 14362173526) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446957) (lf 14967070931) (lf 3473729)) (node (lf 118209782145171) (lf 35738221912093) (lf 130857454583974) (lf 3375485)) (node (lf 35736342749213) (lf 47833655336967) (lf 141303419347121) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 62128917192781) (lf 3277079)) (node (node (lf 1234000593027235859) (lf 136355548954736) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030833297) (lf 14295867549) (lf 3195211)) (node (lf 1261025489527668744) (lf 4228309023) (lf 16712016041) (lf 98965710602256)) (node (lf 53330676293649) (lf 40136939708425) (lf 991285) (lf 11274616867))) (node (node (node (lf 22541666230281) (lf 14227767363) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 132505178579089) (lf 3227941)) (node (lf 46731190509573) (lf 33538661720085) (lf 6376087583) (lf 3440987)) (node (lf 102815008776339) (lf 1441187619047604256) (lf 2056427) (lf 92369177608216)) (node (lf 123705863905425) (lf 1044949476249747592) (lf 17181909224) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 11342749829) (lf 14027432077) (lf 141303956250849)) (node (node (lf 7379454313395251101828) (lf 15772221512) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 1540282755446259734) (lf 3359031)) (node (lf 84023517546408279781031942) (lf 4228358203) (lf 1153045214564843680) (lf 3482023)) (node (lf 34636831121431) (lf 11953868503918561476612) (lf 16040714415) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 131953475846196) (lf 13221601413) (lf 13221601413)) (lf 12282290311) (lf 16040714439) (lf 3350935)) (node (node (lf 927837190414786694) (lf 138552827412566) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446929) (lf 16846119067) (lf 3178821)) (node (lf 118209782145159) (lf 95509714816837451367415836) (lf 66528037642313) (lf 3359103)) (node (lf 35736342749201) (lf 13893181639) (lf 8892402629997261095088) (lf 105563719991326))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 1044928033423917192) (lf 62128917192721) (lf 3473689)) (node (lf 945853788618670227) (lf 132504104607889) (lf 1135030266031079580) (lf 3342667)) (node (lf 10738671766) (lf 106115691372703) (lf 16175145129) (lf 109960827043856)) (node (lf 106113677910173) (lf 44535120437257) (lf 2040055) (lf 12214255651))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 8855446076609906966728) (lf 3375401)) (node (lf 30238247673875) (lf 12148162724) (lf 123710025195679) (lf 3440993)) (node (lf 981886983818403986) (lf 106115624206496) (lf 62129722466349) (lf 10201096216)) (node (lf 1335331) (lf 1695949) (lf 2072701) (lf 1335403)))) (node (node (node (node (lf 873787397950718084) (lf 136350717116456) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1941709) (lf 1157563659344281824)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 1108003719927611542) (lf 3506487)) (node (lf 87421443301511) (lf 12550824091) (lf 15839592644) (lf 3375481)) (node (lf 7010483411371519295630) (lf 117111478853765) (lf 62129856913489) (lf 116558702215196))) (node (node (node (lf 1543577607) (lf 12214362166) (lf 1543577607) (lf 1543577607)) (lf 57727649128487) (lf 16040714383) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 136354475212896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783057) (lf 14698586269) (lf 3342663)) (node (lf 1253401) (lf 35738356211759) (lf 1974505) (lf 3506559)) (node (lf 35736342732825) (lf 13490512007) (lf 2023635) (lf 116558836432926))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 114912858284177) (lf 3277083)) (node (lf 46731190509587) (lf 12282405043) (lf 53332690034719) (lf 3391829)) (node (lf 1269787) (lf 864796144299327662) (lf 136905372803273) (lf 15771762704)) (node (lf 106113677910161) (lf 12101532526851584983048) (lf 2023607) (lf 548899))) (node (node (node (lf 92919001325703) (lf 1597547) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 14698602707) (lf 3506473)) (node (lf 47830836387863) (lf 34638307581975) (lf 122610245099679) (lf 3539297)) (node (lf 33537319477275) (lf 140750441808032) (lf 16175177901) (lf 117657945423896)) (node (lf 1368227) (lf 1695939) (lf 140754468946156) (lf 16643981347)))) (node (node (node (node (lf 4630618117) (lf 12080144436) (lf 4630618117) (lf 4630618117)) (lf 10846928735012479320070) (lf 7449747535) (lf 3162371)) (node (node (lf 9961593105864873598982) (lf 131955623329876) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695688745) (lf 190221820583962) (lf 3350935)) (node (lf 118207768879239) (lf 35738222026781) (lf 129757942939812) (lf 3506553)) (node (lf 8191210140627843072142) (lf 14295801989) (lf 13577312605488510992464) (lf 131951865233436))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331929636) (lf 62127843434569) (lf 3522833)) (node (node (lf 7674638256168252850312) (lf 16643981419) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 15101239453) (lf 3457353)) (node (lf 10330320810210796666888) (lf 4362592287) (lf 16712081641) (lf 86871082516496)) (node (lf 53330676293661) (lf 14430036103) (lf 1728691) (lf 15771877406))) (node (node (node (lf 13745036271621) (lf 136352327729216) (lf 13745036271621) (lf 13745036271621)) (lf 1925295) (lf 123709085556937) (lf 3440925)) (node (lf 29138736029701) (lf 12282388627) (lf 6510338127) (lf 3473751)) (node (lf 10404369013426366930962) (lf 35738356162593) (lf 893035) (lf 85772107743256)) (node (lf 123705863938201) (lf 1044949476249747652) (lf 140754200477928) (lf 13423108168))) (node (node (node (lf 110510650499205) (lf 16643981379) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 186922681532436) (lf 3260715)) (node (lf 30238650327059) (lf 170427993604118) (lf 1843297) (lf 3244399)) (node (lf 10477894764999764770828) (lf 1614019) (lf 9298240007368015970476) (lf 131951596797976)) (node (lf 29139809902597) (lf 1925339) (lf 25636356158) (lf 98967321215016))))) (node (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 11611218085) (lf 12249124497688531337228) (lf 141304224686305)) (node (node (lf 110512261177481) (lf 117661166649416) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 188022797295638) (lf 3391797)) (node (lf 47832447049751) (lf 1107986125593821334) (lf 1585320401457250336) (lf 3408241)) (node (lf 10805813389) (lf 42336097181701) (lf 16175194319) (lf 92369446043676))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 11342766215) (lf 14966989007) (lf 3260675)) (node (node (lf 113810124972175) (lf 15772336214) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 16846151899) (lf 3506497)) (node (lf 100615985488007) (lf 68723839311901) (lf 135255501095078) (lf 3391869)) (node (lf 53328528793629) (lf 12027628456416746422278) (lf 141303419314353) (lf 92369580261406))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 128104984289447) (lf 62128917192777) (lf 3375385)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 16980287645) (lf 3244363)) (node (lf 88520954929289) (lf 106115691405495) (lf 15638012073) (lf 105562780467216)) (node (lf 87046200935750735069642768) (lf 57729796874311) (lf 1024085) (lf 11275624488))) (node (node (node (lf 40133852274697) (lf 14228676692) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 132506252353737) (lf 3309861)) (node (lf 83417800140907063963435012) (lf 1387141674136010772) (lf 6376054863) (lf 3318163)) (node (lf 120407194820755) (lf 1441187618913386528) (lf 1941613) (lf 98966247473176)) (node (lf 123708011454617) (lf 1044949476249731208) (lf 16980599003) (lf 15033172003)))) (node (node (node (node (lf 1597575) (lf 11275165736) (lf 1597575) (lf 1597575)) (lf 12148121765) (lf 1679557) (lf 141303956250817)) (node (node (lf 7379454317793297612932) (lf 131954818023496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226791) (lf 1108007568553951430) (lf 3408183)) (node (lf 87421443301523) (lf 4094124059) (lf 15906709701) (lf 3506545)) (node (lf 86441664369572614550798358) (lf 117111747322053) (lf 1080995317913600174) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 136351522422836) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 13893165199) (lf 3449251)) (node (node (lf 1187857) (lf 15033262176) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 15101288661) (lf 3227973)) (node (lf 6715326495144419672198) (lf 1564735) (lf 66528037642281) (lf 3383707)) (node (lf 53328528793617) (lf 113812943986823) (lf 9445818464107209818288) (lf 10603749406))) (node (node (node (lf 13355901063) (lf 109964048269376) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957384) (lf 101553901283135817486237712) (lf 3490073)) (node (lf 15944596496403) (lf 7084346957107568115856) (lf 1826911) (lf 3490125)) (node (lf 10268885128) (lf 106115691307167) (lf 16712016073) (lf 116557896908816)) (node (lf 88521357598865) (lf 57729796874249) (lf 16712130775) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 14430150867) (lf 3408169)) (node (lf 47830433718291) (lf 12148162724) (lf 123710025162959) (lf 3473761)) (node (lf 981886983952621714) (lf 140750441922736) (lf 13429788191944845393964) (lf 13087473688)) (node (lf 303139) (lf 1679555) (lf 208915598770236) (lf 1925283)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 15906480269) (lf 1157563659344281792)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 1108007568553853078) (lf 3522871)) (node (lf 100615985504407) (lf 16845856923) (lf 15839592612) (lf 3424633)) (node (lf 8191075032088930599054) (lf 13490495621) (lf 62129856913457) (lf 117658213859356))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 57727112241161) (lf 8781650092566125265038) (lf 3178761)) (node (node (lf 6493974569610265067656) (lf 138553498501216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 16980336797) (lf 3375433)) (node (lf 18143619768341) (lf 35738356211743) (lf 2040041) (lf 3539327)) (node (lf 53328528777241) (lf 14430101703) (lf 2023603) (lf 117658348077086))) (node (node (node (lf 22541666164743) (lf 12885778496) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 132506252353743) (lf 3326235)) (node (lf 15944596496389) (lf 12550840499) (lf 53332690001999) (lf 3424597)) (node (lf 32437673631771) (lf 860289795624386718) (lf 132506789159081) (lf 131951059927056)) (node (lf 123708011454623) (lf 12101532530700077023240) (lf 16577650871) (lf 1335363))) (node (node (node (lf 110511187370119) (lf 1925315) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 14430134419) (lf 3522857)) (node (lf 30238247673863) (lf 1396149973036613654) (lf 122609976598687) (lf 3309933)) (node (lf 18143888187405) (lf 1597507) (lf 139104396091565) (lf 123155503644696)) (node (lf 1466531) (lf 1794255) (lf 7449862207) (lf 16644333688)))) (node (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 7449731143) (lf 3187075)) (node (node (lf 87420906365063) (lf 136353669906516) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446959) (lf 1827035) (lf 3375425)) (node (lf 118209782161559) (lf 35738221977645) (lf 15637995687) (lf 3539321)) (node (lf 8191210140077751713934) (lf 7822338331541218279556) (lf 13577312605488510992432) (lf 136349911810076))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 10920940888539839889416) (lf 62128917192783) (lf 3490067)) (node (node (lf 7674638256168252833928) (lf 16644923512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 16980385997) (lf 3490121)) (node (lf 1261025489527685140) (lf 4228341815) (lf 16175145161) (lf 9663963152)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 137455463973042) (lf 131951999451166))) (node (node (node (lf 22541666164741) (lf 138551351017536) (lf 22541666164741) (lf 22541666164741)) (lf 1925307) (lf 132505178579145) (lf 3522845)) (node (lf 46730922074117) (lf 12550824083) (lf 53332689936415) (lf 3490135)) (node (lf 10404369013426501148690) (lf 11806208975238779502624) (lf 909419) (lf 86871619387416)) (node (lf 106113677893777) (lf 936859236700815496) (lf 140754200477928) (lf 14227767331))) (node (node (node (lf 92919001325701) (lf 16644595832) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 14295908548) (lf 3309867)) (node (lf 47830836371475) (lf 1396149973036613654) (lf 193520556818512) (lf 3285391)) (node (lf 10478020867438799962132) (lf 1630403) (lf 1957999) (lf 136349643374616)) (node (lf 10773096719422698307588) (lf 1053962173398220994) (lf 210014103650366) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc0618085b70611 0xc2632587190dd9 0x17f2465c2d50609 0x1b6424548cd868a) (w 0x233e0a186470c6a 0x1adc468c72f0db1 0x2356397868c91a7 0x236617d88d78c8e)) (q (w 0x237607088db827e 0x1c9a46fc4e11199 0x85c17c47278e52 0x16dc29148e18686) (w 0x239607d813e91c7 0x239e24388d10c8d 0x1ccc2fe48e98286 0xbea475c6db0c5e))) (q (q (w 0x1cbc39648ed820e 0x43c08a801491df 0x23ce083848891e3 0x13a447ac8eb090d) (w 0x16d424b48f7820e 0x13bc1d584918922 0x23e61ca847e892f 0x5b2383c7270e0d)) (q (w 0x17fa47dc2dd05b6 0x20c247ec6350e5a 0x228247fc82d0ae2 0x2152480c89d0ae2) (w 0x217a481c6050c06 0x240e48188b70c22 0x22dc42f81d70f85 0x241e0e98150920b)))) (q (q (q (w 0x24261a4834f04c1 0x932485c1d102a1 0x1ca432d490d8416 0x2172487c6eb0cb7) (w 0x244645a87c103ae 0x1ba2489c7290d41 0x245e39689158e5e 0x17342f149198a0e)) (q (w 0x17f248ec5431237 0x1a7c48fc6350e5a 0x1a2638c86889243 0x1b52491c6e90a0d) (w 0x249e37589258e52 0x1452494c39307c5 0x1b62495c3930ae2 0x24b62808915922a))) (q (q (w 0x1ba2497c9150909 0x89429348fd91fa 0x1bc2498c3b10ba6 0x24d635389338de6) (w 0xec424a49378a0e 0x24ee31887349273 0x124249ec93706cd 0xce42fe493f8766)) (q (w 0x18d434f83649283 0x190c08549438e5a 0x190e46a869e8217 0x17924a2c1c90329) (w 0x16dc17545558aaa 0x252615d8260928f 0x65a4a5c33906c9 0x243c284494d8392))))) (q (q (q (q (w 0x1cbc382490f82fa 0x25462e885e2929f 0x16ec2fa45598ab2 0x2556497850692a7) (w 0x1b2a4abc20b05d1 0x9541f5867f0dce 0x256e2e785e092b3 0xbaa4aec5d10bc1)) (q (w 0x1084242495f85b2 0x18bc36b847c8843 0x1a020bec17d0cba 0x178a340c2550c5a) (w 0xe8424246d78b9e 0x258e111830092c3 0x252a4b2c93706c9 0x18be38b862f0d46))) (q (q (w 0x259e1f1840907c9 0x1a1a4b4c26f04c1 0x24ec4a046878e52 0x21fc00a46f18de2) (w 0xb7400a487f8fee 0x25b616a82ea92d7 0x17f24b7c9430bfd 0x79c42849439286)) (q (w 0x7243dc4971912e 0x7d4126497383ba 0x1c6438b497583e6 0x16a24bbc6a30e2f) (w 0x16f418349798ae2 0x19fc12a497b8b6a 0x1cb64a7872c8cff 0x253e2a38227049d)))) (q (q (q (w 0x17541da896b060d 0x1b64243496b844a 0x25fe374897d8c6a 0x1ec400a49818a0e) (w 0x47408987a58f4a 0x23c43db47b18232 0x1ec63d887e510d6 0x219c3f088f10f69)) (q (w 0x260e26c898091e3 0x26162ab82c9049d 0x246a4c3c1db06e9 0xce41b1451f8a3e) (w 0x262e042814a9313 0x11fa282c1bb0a09 0x190c17b498d873a 0x190e19c82f885ef))) (q (q (w 0x1a8a4c7c6350d1a 0x13e24c8c6710e32 0x65421589938952 0xe4c28c4995833a) (w 0x26662f585be932f 0x1b644cdc4d90909 0x1b7c242499d8c6a 0x136417c86950c62)) (q (w 0x1c6436d46318672 0xd924cfc7330db7 0x12124d0c1b1067a 0x1aea31ac6350db2) (w 0x1b6637686bb8e32 0x269628389a387ae 0x1ccc348c7190d21 0x26a62fe82f9134f)))))) (q (q (q (q (q (w 0x15f24d5c0690e71 0x26b628a851904ee 0x15f4139827704a1 0x19c638c8670935f) (w 0xbb24d8c7130d8d 0x15e428a49b385aa 0x26de2bc8516936b 0xd524dcc9170bf9)) (q (w 0x26ee0ce81970626 0x16fa315c62d0c55 0x1bcc36f462d85b6 0x17f24dfc695137b) (w 0x270e18289c1865e 0x26a24e2c2db04c1 0x17342ef49c78672 0x140c49a83629393))) (q (q (w 0x24be49785029397 0x140a4e6c4470a11 0x26fc17e4915922a 0x1afe37986be937f) (w 0x18cc32849cf8cea 0x141a4e8c1450ca3 0x188c00049d3889a 0x58c0cc46238c4a)) (q (w 0x275603281428c4b 0x275e26c84e10f6d 0xc124ccc4751331 0x27160fa8229138a) (w 0x1a5a33bc6330ced 0x1b641e946978c66 0x88413043d38a12 0x111c29883d693b3)))) (q (q (q (w 0x1a2a4eec06b13b7 0x83c4d946338c66 0xf4e22483d28d17 0x9524efc44707a1) (w 0x1b1c1f5467b8cf6 0x1c2e386870a8d8f 0xd1446e49e18dde 0x18142ef48dd81e6)) (q (w 0x1af638686bc93c7 0x25413d49e58c9a 0x27a64f2814493cf 0xd9246ec1ab11b9) (w 0x27a44ed49eb8d46 0xc2428449e980d6 0x145a4f7c14513db 0x6dc3c649f18af6))) (q (q (w 0x235c0a149f38386 0x249432448d785fe 0x187c30e800093eb 0x187e4df84888c3b) (w 0x1934339c70d0ce5 0x27de1d0899a8e1b 0x1b7e36f893b0bf1 0xdb249dc0f70285)) (q (w 0x3ec17e49f983aa 0x192e38c864a93f7 0x136449747198d46 0x27fe2e5882493fb) (w 0x51236ac9130da9 0x1664283491380c2 0x280e1ce85189403 0x50a502c7190285))))) (q (q (q (q (w 0x13642814a0780d6 0x282e07489949413 0x50a496c92d0915 0xb1405d49e593ca) (w 0xcf427085fc858b 0x283e26c880a941b 0x284623982dd0b7d 0x1bd2509c1610199)) (q (w 0x1ba450449d193a2 0x285e154879c942b 0x19b250cc9350a11 0x23da346c68d0e5e) (w 0x73c0a848f7868a 0x287623784929437 0xc5618b83150b7d 0xd9a18bc08902a5))) (q (q (w 0x1943a94a1f854e 0xbde17b83649443 0x17f2511c46f08fd 0x512512c4e9067a) (w 0x1ac29882410e1a 0x14c40358240944f 0x4400681309453 0x28b628882e89457)) (q (w 0x17842d985b70bea 0x9bc1744a2f8bca 0x28c613985f50b76 0x5660ab815912b1) (w 0x177a396c72d0b41 0x173429e860d8c1a 0x173429b85269467 0x140018130946b)))) (q (q (q (w 0x28de308895a8263 0x123a51cc4ef091d 0x21fa51dc47509d6 0x13a44884a3d824a) (w 0x1ac032874c947f 0x290e1c1851a9483 0x163a2a7c54f0bc5 0x234c1ea4a45885a)) (q (w 0x292638285a0948f 0xbb2525c04502a1 0x2332526c153004e 0x1b742424a4f89d2) (w 0xdd4161890894a3 0x115c2864a5386e2 0x295e278850c94ab 0x296622b84ef0a19))) (q (q (w 0x178a52dc3a10a51 0x179252ec5cd0a6e 0xb044844a5f8a7a 0xbaa530c37106ea) (w 0xb0c1304a638b76 0xdc41ba83470696 0x299e1a3826094cb 0x121a534c1630631)) (q (w 0x9c178499f933e 0x29b62e188a094d7 0x15c42fa4a6f8b82 0x25a6145896894e3) (w 0x25a2539c0470a4d 0xdd417582f105ae 0x29de014851894eb 0x253cc5d30a51))))))) (q (q (q (q (q (q (w 0x171c44f462b8c56 0x14d42e9852694f7 0x29fe03483d894fb 0x672540c8f70f81) (w 0x27c05e4a83814a 0x2a1e10882ec950b 0xf92544c5d51195 0x1aac3544a8b876a)) (q (w 0x13a44cf8a248d53 0x2a360538436933f 0x231a547c39308fd 0x2272548c75b0556) (w 0x11fa549c74f0556 0x25dc1b24a958052 0xfac4d886ae952f 0x14bc447438b8716))) (q (q (w 0x15842fa46af8a66 0xdc41758a750b76 0xb5416c81329363 0xb860fb82e08267) (w 0x11e21dfc37f077d 0xdf41cf44798702 0x8be0fa822e873f 0x15f22c7c5630b1d)) (q (w 0x7cc109457d8ac2 0x29d62e885de8427 0x29124b4c1f312d1 0x15742b74a458ac6) (w 0x8760f8821c8adf 0xe3210dc1f10435 0xdec1d4438d86f2 0xe9e1bd83a68753)))) (q (q (q (w 0x7fa2c2c55f0b09 0x7bc10041ff83de 0x253e03c894e8403 0x26ba4e2c5d51389) (w 0x75453049af8ac2 0x25ae1bf896a94c3 0x2210c4e70841 0x188400046298c52)) (q (w 0x631380008c43 0x952062c63f0189 0x19f412a46278cf2 0xc4634c831084ab) (w 0xfaa31fc6c307d5 0x1b241f546798d8a 0x1a6636583ea8cfb 0x101a1f5c6cd07d5))) (q (q (w 0x1b4421144078d9e 0x1b0e371849c8847 0x108a24ec6e50939 0x1ca418844238e5e) (w 0x1b0e39486c28623 0x1982327c6f30c9d 0x1bcc06246618de6 0x101e3798406818b)) (q (w 0x18f232fc6ab0cbd 0x1c84313463d8d56 0x18fe390863e8c4f 0x19e2310c7230c41) (w 0x1c4c33246798e46 0x1aae38986b28ccb 0x952000c6ff0001 0x1bfc33e42558dfe))))) (q (q (q (q (w 0x18a637386288cfb 0x18ea34cc6e70d31 0x1a7432b463b8d3a 0x19ae34e866a8caf) (w 0x5234ec8770029 0xe0400a43f587ea 0xdf61be80148703 0x52359c8750029)) (q (w 0xdfc00a437786ee 0xfbe1f7801486ff 0x521fdc3fb0029 0x218c00a46c5900a) (w 0x1b2e43380148d93 0x52366c84d0029 0x21ec00a46cf9106 0x1b8e43580148da3))) (q (q (w 0x52372c8370029 0x21bc00a46e78ede 0x1bfe40f80148de7 0x52389c74b0029) (w 0x4c1ff40158f22 0x1c863ec83fe8027 0xffa004c00907fd 0x1fbc390400f801e)) (q (w 0x1a763f7869c87ff 0xdda359c7ed0d65 0x1f1c36243778fae 0x1b263ee86c88d8b) (w 0x1b32365c7e10d95 0x1fec36746cd8fa6 0x1b463f986d08d9f 0x1b92371c7e50dc5)))) (q (q (q (w 0x1d8c37346e58f9e 0x1bce3f486f28dcf 0x1c4a37fc7cb0dfd 0x1e1400a47138e82) (w 0x1c864e28300802b 0x24007801310fd 0x4441be4723917e 0x44443f47298236)) (q (w 0xcdc476472f8236 0x8942ea85268e83 0x1dbe34b82fa8e97 0x82c17847918e6e) (w 0x1f6616c82ec8f9f 0x25dc1b147ed8416 0x207e1128522900b 0xdc415a82c114cd))) (q (q (w 0x70c4e6483786ea 0x18ee31d809c909b 0x218e1458293016d 0x11f2433c44707b1) (w 0x36c0a2886b93ea 0xb0415a826090df 0x21de076862290eb 0xfaa43dc4d30bf9)) (q (w 0x512441c43f088a 0x135428149c581ae 0x17a416b8a6893eb 0xd9a533c37310ea) (w 0x157c2cf4a998552 0x7bc11e4a9b8aba 0x48c0664a9d83e2 0xb64550c477153f)))))) (q (q (q (q (q (w 0x21d43ac4aa382c2 0x1912552c7f7117e 0x15ba000c10d0002 0x140a086c6990dee) (w 0x134c43d8645922e 0x2a9e07682fa8def 0xb54095834d0609 0x2aa642387c10bae)) (q (w 0x140a555c6730e35 0x3ac09f4aad89a6 0x1541214aaf81a6 0xcb412a869a9563) (w 0x2ace0798142865b 0x2ad627b84f50e45 0x1b3255bc0cf0c51 0x1b36004800f0026))) (q (q (w 0x2fa55cc21905f9 0x2a1255dc09300fa 0x11142844a8580e6 0xd061a085fc957b) (w 0x3c602b80f10285 0xbea43bc0f710ed 0xd1417d4abf81e6 0x24fa561c0f31583)) (q (w 0x13dc248493f8252 0x2aec542887e958b 0x48c094887e950b 0x28f60968a3c958f) (w 0xa0614082830bf5 0x1a0a564c0951211 0x18fc3694acb8c4e 0xec4247444f889e)))) (q (q (q (w 0x49436746d38ba6 0x37c0a24acd825a 0x194438f4acf80be 0x21e4304884a95a3) (w 0xea41eb4ad39102 0x2b5e2af85f895ab 0x176a56cc3330bf9 0xec42904ad195a2)) (q (w 0x2b7603583d695b7 0x1374283841d0bf1 0x2b7e017837c883b 0x140a49dc0571275) (w 0x175c4654ae189c2 0x2b96568813e95c7 0x2b9e2ed8aab0485 0x514574c70d0485))) (q (q (w 0x2bb635f871c95d7 0x176a56fc1f315bd 0x2164366497792ee 0x2bbe26e85fc8d9b) (w 0x2bc623f840f0999 0x2bce39d84c70eb5 0x161257ac01306fd 0x1aac3634af78e06)) (q (w 0x140c184814295f3 0xa6c150867e95f7 0x2bfe114852295fb 0x3c3714b018b12) (w 0x2c0e45380130012 0x141c582c6d907b1 0x2a160e58a84960f 0x1422584c6a906c5))))) (q (q (q (q (w 0x24841b149a39346 0x2c2e10a823e9243 0x512586c8ef1281 0x12dc39147198e32) (w 0x235417d4b0f8992 0xd94589c69f1623 0x193435e83d8962b 0x2c661db8528962f)) (q (w 0xdca585c1f91615 0x1b4a58dc2cd03aa 0x15fc2fc46d388de 0x2c7e1d08490963b) (w 0x2c42590c5870e45 0x237a591c647068a 0x72c05c4b25934e 0xfdc053845b099a))) (q (q (w 0x2ca62f485f4964f 0xd92322c6450bf9 0x2b3c31147198e32 0xf52078c0f1155e) (w 0x3c56f4aaf8706 0x2cb619c82fa9657 0x2cc63238b2f91aa 0x2cce26e84d30d31)) (q (w 0x2cd626e84d30d8d 0xd7a59bc69705f1 0x263c336435f9322 0x2ce649a85029323) (w 0x904386c70d0285 0x2cf6212846c9677 0xade16182b704c1 0xb0e0fb81f305d1)))) (q (q (q (w 0x1262358c6b10751 0x2d060748b3f8742 0x2d0e0a283090a0d 0x13fa5a2c3bd0929) (w 0x27041b64b05960a 0xcbc48f4b4791de 0xecc57a4b498dd2 0x3c3684af58756)) (q (w 0x2c425a5c8bb0026 0x11bc47c4b11866e 0xeac27b848e969b 0x1484148822e969f) (w 0x192c4f54b518a4e 0xf9401483dc93d7 0x2c5619c8b1496a7 0x2d5619e84e112dd))) (q (q (w 0x17e25abc4770701 0x2d662818917922e 0x17825adc68d047d 0x10a42c74b5d8c0a) (w 0x3cc19b82fa96bf 0x2d8e1d0848e96c3 0x2ea565cacb055d 0x141a5b2c0bd004a)) (q (w 0x24cc38e44df89be 0x2da6224850696cf 0x9404d4b6b8382 0x140a012c0bb017a) (w 0x26c05f4b6d837a 0x2dc6228850c96df 0xa4c0564b7389e6 0xfdc2768199032e)))))))) (q (q (q (q (q (q (q (w 0xa4e30185e0815b 0x26c25bac08102a5 0x17441494b778c16 0x29ce0228a728ba3) (w 0xc1c5bcc045029d 0x2df64bf850296f7 0x29925bfcb670a0d 0x25ec24a4a658c12)) (q (w 0x11342d1497b823e 0x2e0e03b83809703 0x73c5c2c11502a1 0x27842844b8780de) (w 0x4740a84b898b42 0x23bc5274b8b80de 0x5340218152949f 0x2e3e2e287fc971b))) (q (q (w 0x2e462ba820f0a2d 0x148a5c9c52d1025 0x141a5cac5210a3e 0x177a5cbc1b109b6) (w 0x1ec0a44b998a92 0x2e7629b85149737 0x28d25cfc46f0929 0x14dc5ca4ba1845a)) (q (w 0x3ec2434ba38b9a 0x173429b85de974b 0x2ea6302895a974f 0x16041d184210845) (w 0x21d41b6442191a2 0xd1c4b4442383aa 0x1adc1eb4bab9366 0x2ebe0968b9e975b)))) (q (q (q (w 0x12225d8c1f105f1 0x6dc4374bb381f6 0x6dc435813e90df 0xb6456f486b81b6) (w 0x4fa5dac2f105d6 0x36c23e4bb78386 0x136419c88ea9773 0x111c29e88789777)) (q (w 0xde41bd852b07a2 0x15fc5d14bbd8d7a 0x2f061bd8bb2977f 0x1c525e1c4d916d9) (w 0x69c5be499d933a 0x2f1e0838bc589b6 0x22025e4c5c310c9 0x171440e4bcb8b82))) (q (q (w 0xdec29689de979b 0x6f44c44bcf86f2 0x2f461bd88f29313 0x17f25e9c3ad0a41) (w 0x13644754bd58e6a 0x2f5e19c837b1336 0xdda5eccaed07a9 0x21925edc0130012)) (q (w 0x17042e188810976 0x2f7e10882f097bb 0x3241754be186ee 0x14cc1ea40c997c2) (w 0x12525f0c37906f6 0xec45a84be38ba6 0x14ac29988610ba6 0x174c49c4be59006))))) (q (q (q (q (w 0x1714064881c9273 0x2bb657685da8193 0x2f86035853317c2 0x2eca11bc2370bb5) (w 0x124a5f3c71511a2 0xe4c28e4be98ba6 0x15c428b4beb90c2 0x255e4ab8be497db)) (q (w 0xde41bd806707a5 0x2fbe22c850c87a7 0x12525f8c5510bc9 0x5325f9c4930856) (w 0x173c2494bf583ce 0x70c19b864497ef 0x140c4938bb897f3 0x21b4432878f0386))) (q (q (w 0xde425f84c30992 0x2fee0e7898a924f 0x2ee25fec5431391 0x11fa5ffc6a1124a) (w 0x2c4c1b14c01881e 0x301615383649807 0x324603ca5d10f9 0x123607d848c8193)) (q (w 0x3026247804f0925 0x4a4605c3b90921 0x303e0b5800f181b 0x30462e7846f1811) (w 0x1b5a609c6610d29 0x4a424c4c158a6e 0x18362e7860c982f 0x294260cc04d0929)))) (q (q (q (w 0xdec2a18861177a 0x2eca528c4d91236 0x177a469c3d511a6 0x19c0a145df8a86) (w 0x306e1c98514977b 0x2b4a60ec4d91281 0x2f3c5eb8c1f8b82 0x21844cd86dd0d7a)) (q (w 0x1e448646dd86f6 0x20742978803044e 0x17042e2852b15a6 0x266c46887150bb6) (w 0x3245eb86dd06f6 0x1b7641a8a5d10fa 0x2194486c3931445 0x1a5c5964c218b86))) (q (q (w 0x92a612c8351847 0x8e4401820b044e 0x50c1b280550532 0x1a5446a864f0d3e) (w 0xce429581c305f6 0x1c7c2e285db103a 0x1db441a80c9184a 0x2bb211cca5d10fa)) (q (w 0x3a576cbcf0a5a 0x130c2518bcf89ee 0x2bb443083b30922 0x21941a287af0252) (w 0x17042e1888115a6 0x307a612c87d10e6 0x19845ea4c1f95da 0x2f560d584e1031e)))))) (q (q (q (q (q (w 0x1e442fe84cf127d 0x307c4308bd50f5e 0x3240aa8239184a 0x1db441a86dd10d2) (w 0x24e211cca5d10fa 0x170c4328bd588de 0x307e0748c1f10c2 0x309652e85c310f9)) (q (w 0x5b2613c3b90931 0x3a614c5e9095a 0x21cc25184c31816 0x309443280e91817) (w 0x307c1ac84fd0c32 0x21f436e88690472 0x2f22615c0c914ba 0x13dc00786190986))) (q (q (w 0x307c1ac8c2b0952 0x1db411c80f30f5e 0x297443e80c910e6 0x1b7443484fd106a) (w 0x3c1dc8ac48473 0x131c60084a302d6 0x21cc2e1886508de 0x1864434811d0016)) (q (w 0x186627e887d06b2 0x12442548bcf02d5 0x2f3e00583b30986 0x131c5e78aed10c1) (w 0x17b456985c310ca 0xdb260fc11d10e6 0x307c5e54c2b9212 0x1866434887d0c32)))) (q (q (q (w 0x2f3e08e84c7179d 0x32436e86190471 0x2f3c5e5423994ba 0x30a4538461990e6) (w 0x21e42e08881098e 0x2c30c886115da 0x297443e80c91792 0x7444d846198472)) (q (w 0x20745eb884b0dbb 0x1f5c2e085c51102 0x307e0d08502979f 0x2f4437086971581) (w 0x21a45e787af020e 0x20d452e887d0c32 0x1c542ed46198472 0x2f843e788029583))) (q (q (w 0x253e163894e979f 0x21a429583b31251 0x234438b8bc10bb6 0xf921d9c6e90dda) (w 0x21e42ab898500a2 0xecc2838439089a 0x1e44a787490382 0x187a1d9cbcf10c2)) (q (w 0x233c4688715046e 0x8de1bd80fb1782 0x1cc05b8ac906e5 0x1d2404f816310ea) (w 0x6dc0e087af0f1e 0x21cc3eb81a10356 0x8dc48688688aaf 0x21841d988030aae))))) (q (q (q (q (w 0x10e427f4237979e 0x155e0d585028767 0x8de3b682371799 0x13843d781291815) (w 0x21a2494cbcb099e 0x2f2411b892909b2 0x29745e5887c846f 0x253e264800e9253)) (q (w 0x16cc43984990772 0x5bc0948c290b72 0x2616256800b0bd2 0x5bc4c284f7129d) (w 0x21cc2f484ad1852 0x131c5e444ad8016 0x13dc493800e929f 0x133c254894f02d6))) (q (q (w 0x303a0b5c00b10e6 0x21cc2fa84a3082a 0x24a4256816b0016 0x18643b682371096) (w 0x297443e88350472 0x297443e894f0192 0x2f5c434416b9252 0x186411b884b02d6)) (q (w 0x297443e80c90472 0x12ec43640c9906a 0x297443e8bc90192 0x16cc2dc8c088193) (w 0x63c60982fa82d7 0xef41138a7c831f 0x2f2a11bc52d10f2 0x32652e887d0192)))) (q (q (q (w 0x33211cc1a906c5 0x128e08982d908ee 0x2f6a256c5e9056d 0x15c45944619801e) (w 0x18664398618924f 0x2a3a13cc2790af9 0x1540a5494f88e6 0x2b2619c8360930b)) (q (w 0x301a594c3ad07b9 0x112c2d04bcf97ba 0x8542944bd1855a 0x2f6e10a8a3497af) (w 0x16825eec5450bc5 0x2efc2fc4c078552 0x303e4de87351817 0x29465e78a5110d9))) (q (q (w 0x29465288c1510d1 0x24e2609c5cf0a9d 0xce42fd4c2988ee 0x30be07482fa985b) (w 0x155248cc9190bfd 0x2eec5e045558c02 0x30ce3078a5e9863 0x11962328097017d)) (q (w 0x152c4018be110c1 0x10a42d54c358a9a 0x186461a8c378b62 0x249c2f384c3056e) (w 0x21cc3eb857114e2 0x30944328a5110fa 0x212c2c8888115a6 0x212e528887d0b82))))))) (q (q (q (q (q (q (w 0x21f2569c39d0a39 0x176a61cca510b82 0x14ac5014c3b8a56 0x21f461288650bb6) (w 0x1f545654c3d94a2 0x1e3c18e828110e2 0xd8c1b28267098e 0x21942c888350672)) (q (w 0x21b442581c3184a 0x2f840e183d3179e 0x21f45e7886d1096 0x1c7c354892914a2) (w 0x200c10488ef187a 0x21945a6886117c2 0xf4e528887d184a 0x2204104857115a5))) (q (q (w 0x176c2e0852b17ca 0x294443e83d30e2a 0x176a1e9cc2510ca 0x294443e871512ae) (w 0x2a7c07487af1622 0xf4c1bb82d9019a 0x11bc42588350192 0x21821bbcc2510ca)) (q (w 0x133c28143d39272 0x21f45f08861127e 0x21b442581c314a2 0x82c28b47d5979e) (w 0x30d43ea880310e3 0x2d8444087af0ae2 0x20d438e89330b82 0xddc4258a5110fa)))) (q (q (q (w 0x8dc5f547d591aa 0xf4a11bc52b0416 0x4a411b880317c2 0x2d8444087af0ae2) (w 0x23543ea85db0b82 0x294443e884b106a 0xddc612886508de 0x2f8460d886087a7)) (q (w 0x22042b882371006 0x1c542ed85c10a56 0x294443e837707a6 0x21a211bcc2510ca) (w 0x212c41a82371862 0x21f45e68bcf10da 0xeb41f0423794a2 0x176c02a84390a56))) (q (q (w 0x1ba438a81430a12 0x3ec37088d10ca2 0x6dc61088691782 0x131c26186190f1e) (w 0xe4c61c88810966 0x2bb443085c310ca 0x21b441a823710f2 0x8de528887d179e)) (q (w 0x2f8a1bbc58b0b55 0x207425183f5023a 0x21f406487d70b8a 0xedc11b876d14a2) (w 0x18642378a23073a 0x176a064c4c30966 0x128e29583d3933a 0x21f45e7886d06f6))))) (q (q (q (q (w 0xdec1e947af94a2 0x294443e8bcf10da 0x145c1058bcc87a7 0x15c41e985331006) (w 0x21e43d78a5110fa 0xf4c495886087a7 0xd8a1e9c8790f5e 0x11541f347af837a)) (q (w 0x27f40dd8749010a 0x2bb4430837b0726 0x1e3c064886907a6 0x130c2598619098e) (w 0x294443e8bcf10da 0x21a425182370eda 0x2f3c436837b0192 0x52a064ca5110fa))) (q (q (w 0x3245e5423780ee 0x21f45e48a5110fa 0x8bc29140c994a2 0x128e23a849287a7) (w 0x2dea30cc225060d 0x25b440e47498236 0x297443e80c90b8a 0x1e3e16a8a868edb)) (q (w 0x175c022804712f5 0xfc61f884fa8fab 0x84a3ebc5d71439 0x59418c427584ea) (w 0x200e10589b282cb 0x1b2a41ac07d07bd 0x226c00780090026 0x124c1de8b569097)))) (q (q (q (w 0x163a43cc5d30922 0xb5c1744929851a 0xac44a449578416 0x25ee2ea83029293) (w 0x148c29285d3077d 0x18b62ea862c933b 0x294619f834312b1 0x2a3254fc02f0425)) (q (w 0x14b42ed4a8d88aa 0x3c00986e69597 0x5b2569c77b0012 0x117400743138626) (w 0x3ec17d4aed88a2 0x2d2a5abc8d51623 0x65a5a5c8bb0012 0x6bc28343138626))) (q (q (w 0x14ec3a54b618892 0x42455c81fe96f7 0x19fc33d86290cca 0x199620d83a683ff) (w 0x121a5e0c4d9090d 0x23b40838695137a 0x1a7c4778a249793 0x2f3622389a29797)) (q (w 0x1c6603282a70e31 0x11fa5e7c53712a1 0x2f961768be18a26 0x1f7a5f5c5c10fe9) (w 0xaac54e4c218b86 0x30c625d8c20984b 0x1f7a37ec6ab0df9 0x17042e187f91256)))))) (q (q (q (q (q (w 0x24ae03281448fbf 0x256a3eac7d502a1 0xaa454e4c358c06 0x82c5f64c398a5e) (w 0x7c43214c3d8a56 0x31062e68292987f 0x1fd2621c5bd05d9 0x30e2622cc411862)) (q (w 0x7c430387f11322 0x14b461e87f09323 0x2b0646a8ac0987b 0x31260f88c478c86) (w 0x1f6c10589971841 0x3124295852d1843 0x1fc43e889910f8a 0x180c303860b0fea))) (q (q (w 0x1f124c8c96d0f9a 0x92261ecc3d0a66 0x255c13089490442 0x1fc429787c50416) (w 0x1fac0f685710af6 0x26445174c498a56 0x1f8a4c8cc310fea 0x26fc2434c3192b6)) (q (w 0x312e10789f0937f 0x8fc03585430fb5 0x3ec17e86930ce6 0x2fc43e281ef03e2) (w 0x25b43e685e50a56 0x136c0588190989b 0x78c3d1873f020e 0xdd419781a103a2)))) (q (q (q (w 0x1f9c4b687cd06de 0x1fc2058c2991322 0x2c43e882a90a7a 0x19cc330823f153a) (w 0x7bc0f886930d2a 0x17942958bf10f8a 0xdc2058cc4d0ec2 0x30fc3e8819183a2)) (q (w 0x2ec4083832f0f46 0x1f340f880b105fa 0x30c4626876112da 0x7be62387d08163) (w 0x14ac61e87df0fb5 0x14bc3f8453d8bb6 0xdba330c5db0a7a 0x1fac0f68a71095a))) (q (q (w 0x235438a853c895b 0x12b41978bb10ec3 0x2c43fa896d0f9a 0x1f443b08c3e895b) (w 0x1fd44b687cd095a 0x2b045d844ad8162 0xdbc2fa832f1892 0x255c17489490b76)) (q (w 0x1f343f581ed0416 0x7b605887f512da 0x2a74197829906dd 0x1c7c34b86771762) (w 0x7b43e286610a5e 0x12b43f8896d0f9a 0x30e20f6c0b10fea 0x12b43f886611556))))) (q (q (q (q (w 0x7b43e880b10fea 0x14ac61e8c20895b 0x30fc46a87150bb6 0x7b43e884ad0f8a) (w 0x2c43fa896d0f9a 0x82c2a985168163 0x1cfc14c89f883db 0x1f12256cc25153a)) (q (w 0xd143d184ad0f9e 0x1a5c33b8bb1065e 0x18143fa85db0e3e 0x12b6058896d0f9a) (w 0x1a5c39b8bbf0bf5 0xce44b687cd1762 0x26444b687cd0c36 0x12b43e885910162))) (q (q (w 0x18240f787f4895b 0x7c425687f10c02 0x7be058896d0f9a 0x26443fa853d0c35) (w 0x235438a891b0162 0x7bc29581f10c86 0x12b64b687cd06b2 0x1f143ed8c4903d9)) (q (w 0x1fc43fa852f0a5a 0x2c605886090c0a 0x7bc05884ad0fa1 0xce44d385fa8163) (w 0x7be2db82ec83db 0x2faa176c1d11855 0x2c43fc84ad94ba 0x14f62e287f48163)))) (q (q (q (w 0x1fe2330c4d909fd 0x179239fc4ad188a 0x12b43fc87618c0a 0x1e8e4a887cc895b) (w 0x13643d181f1138d 0x12b43e8873f0fce 0x12b64778c0a83e3 0xd8a0f8c53703e1)) (q (w 0x7c429e473f867a 0x140a0f8c0b10f92 0x2bfa3d1c4d90386 0x3a424347c58baa) (w 0x1f461c18b9c8f9b 0x7c60f88c150fc5 0x8fa3edc1131851 0xbc1cf47df80aa))) (q (q (w 0x1f240f8853c805f 0x105c13c40b18162 0x9e62378bf683e3 0x2eba20bc5cd1729) (w 0x14ec498453d8bae 0x1f8e30185e48f93 0x2d52086c55d0219 0x6fc38c47e78362)) (q (w 0x1fae1f68b268e33 0x1b5a210c4e70841 0x73453347f18aa2 0x108621e84208feb) (w 0x1fe640a80870eb1 0x246e05880d7156d 0x1dc2498c0131655 0x2f924c8ca411356))))))))) (q (q (q (q (q (q (q (q (w 0x16d62f085b50b6e 0xba2f0c60114bd 0x145428b89a7881e 0x239c09f49ab8ae2) (w 0x271e18682f891cf 0x5b24fcc0fb0281 0x297e0ce819f0392 0x2c430e864101cd)) (q (w 0x1906132820081cf 0x22fa533c1130299 0x13a42434a9d8b82 0x170445b4aab820e) (w 0x1cf40dd8782956f 0x69c0d7873a95ff 0x21d43a64aff95fe 0x2c9e223844d111a))) (q (q (w 0x3c00480130e25 0x9a40864b2b8eaa 0xd82086c59d0b42 0x1242134c3391626) (w 0x17fa021c043008e 0xec451d472d8e5a 0xe5441a4a3b8ba6 0x20d627185f8872b)) (q (w 0x562589c6b5074d 0x2c430e41598162 0x188605886208c3b 0x188a315c0b10c55) (w 0x2c431446238162 0x19fe058867e8c53 0x19ea340c0b10d01 0x2c4313467b8162)))) (q (q (q (w 0x95605882548c4f 0x2562000c0b10001 0x2c457e49598162 0xcb6058832c95fb) (w 0x21da078c0b101e1 0x2c452848778162 0x2c605881fe94a3 0x25420ffc33d0471)) (q (w 0x14e456d42398aa2 0x2b6e082848692a3 0x2d56112853b0a45 0x2e5644984490eb5) (w 0xcf45068b090e6d 0x187431b4a0d8362 0x111c396406d80da 0x2c2622385a08c6f))) (q (q (w 0x1bca5cec0fb11cd 0x22c40098009001e 0x2ec631583ea975f 0xd8c1b3833115f9) (w 0x175c092849297cb 0x179c2654beb88ee 0x3643ca4bf78bea 0x7d44ec4c1581c2)) (q (w 0x1f5e08f87d693b3 0x42a610c27306e5 0xef4293410b8c42 0x39a612c5d3044e) (w 0x134436340e78182 0xa0c2c244d189ae 0x30ae1c28bb09853 0x296a30cc5d50c31))))) (q (q (q (q (w 0xda45d34c31842a 0x30f611285289873 0x204261fc5c5117d 0x622622c8bb0592) (w 0x170446140998132 0x15842b285f4988f 0x145401785169893 0x230c61c8a9c805f)) (q (w 0xba61cc3691892 0x3112017c56107e6 0x2d52622c5330a5a 0x14e460d4c4d8baa) (w 0xb3445d4c4f8ac2 0x11c1df4c518eaa 0x207e2ea881e98a7 0x22fa573c06915cd))) (q (q (w 0x16f423f4c558b86 0x2e341758bb518af 0x148c028852098b3 0x11fc56f851318b7) (w 0xbac2db85bd05b2 0x316a62ec56305e2 0x170c44d4c5b8ac6 0x1b1c35583a698bf)) (q (w 0x305e1de8c1698c3 0x20aa535ca6b02a5 0x46c34e4c638b8a 0x158460d4c658222) (w 0x290a634cc5f18cf 0x17d44614a4383f2 0x31ae2b085650b82 0x18246234c6d917e)))) (q (q (q (w 0x31c6328814098df 0x230a639c56b12b1 0x154c6334c759892 0x1c2438b85da98cf) (w 0x11bc2eb85be8e13 0x2e8a2b2c2d50aca 0xb1c3aa4c778ac6 0x2b741eb881100ce)) (q (w 0x31e663b88bf188a 0x31ee068833f0161 0x3142589c62b1625 0x97c3f78b270892) (w 0x31dc6364b27911a 0x90c52183d498a3 0x14ac2b0888d00d6 0xb546314a439022))) (q (q (w 0x31dc45f8c3912f6 0x28a429c888c98db 0x31b410a82471022 0x19dc2d388bb0532) (w 0x14ac62885db0e3e 0xff45698c77117e 0x31ea636c3f307f2 0x2c444fc81fb03fa)) (q (w 0x174c17488a71056 0x290c1d085290b6e 0x85410b824303f2 0x14e44468a2900d6) (w 0x156c2b182991022 0x1a5c2d388bb10e6 0x1afc38f86770ca2 0x14ac62885db0e3a)))))) (q (q (q (q (q (w 0x31dc45f8c6d1086 0xfcc1fc83fd15a6 0x27ec45345a78a76 0x1d2c10a85d31086) (w 0x31e41d085250a42 0xb2459588bb0896 0x1a5c2d38563058e 0x176c38e86bf0e3e)) (q (w 0x2b4c63b88bf188a 0x27ee1f983f907fa 0x90c521c1f90a2d 0x19dc4fd881100d6) (w 0xa6462285db0e3e 0x2b4c63b88bf0ac2 0x169c1f983f907fa 0x27ec634888c93f7))) (q (q (w 0x169e63b88bf0b4e 0x27ee4468c4f18bd 0x22fa588c5db188a 0x2c462b18b111746) (w 0x2a7e28b8a9f0a29 0x2cae2b18417187d 0x2cae5958537187d 0x319261fc101090d)) (q (w 0xb542ea88cb150e 0x30e42d38b2b1056 0x13c0258a5e98cb 0x43c0a64a5f8016) (w 0x532636cb7506fe 0x31e62d381d10232 0x1fbc63c8c6d077d 0x31b62d381d107f2)))) (q (q (q (w 0x210a63ccb2b1055 0x2c446328715149e 0x293e63687bd114e 0x79c5338a6b06fd) (w 0x2cac4158a4f0fde 0x44c0a44a6b8b4e 0x844169837f03c6 0xbc29a851b0a76)) (q (w 0xf5c1e880550706 0x11ec53588b1164e 0x158412e87ef04b2 0x169c595882b0742) (w 0x3114588871d0d7e 0xec44468c77117e 0x317444d402f949e 0xbe595882b005e))) (q (q (w 0x23cc2678a5f0f79 0x1c5442188d1090a 0xff412f8b1118ca 0x229c1d085a71872) (w 0x2de2017c02f077a 0x1484123822f009a 0xbc12e85630a52 0x20ac4a385a718ca)) (q (w 0x134525402f9656 0xb4e2b18416848f 0x169e027804b1375 0x11ac2d48607188d) (w 0xb4c45f85610ac6 0x97412c82cf05a2 0x6c458a47ef805e 0x72c0b648f3820e))))) (q (q (q (q (w 0x1ef40ce819f833e 0x2c026804911e6 0xd5411788a709f2 0x14942ea85d31086) (w 0xfe412f85630a42 0x1fbc458829907fa 0x216412e8259059e 0x67c2d34049805e)) (q (w 0xff4005804f0096 0x67e12e825f06aa 0x169e0e180fb1629 0x292e26c8bbb0915) (w 0x1dec52580e917f5 0x1ef40cf899d0b4e 0x18c447984f9042a 0xff41fc85630902))) (q (q (w 0xb3c3f788b10532 0x1241d0885904b2 0x67e017825d1086 0x229c2e983bd07a5) (w 0x12412e8563033e 0x268450d87bc833f 0x154035877b023e 0x1c7c35486770482)) (q (w 0xec444685330bb6 0x1fbc45888110532 0x96416782d3117e 0x124017885904ba) (w 0x67c2ea8523042a 0x45c50d42d38ac6 0x70c49743d3810a 0xe841e988590ef6)))) (q (q (q (w 0xbc12c82cf09b2 0x6c44a142cf84ba 0x136416787bd067a 0x316c16988a7077e) (w 0xa641fc819f0baa 0xbc42c87ef1162 0x2a5c2ed40498092 0xb4429a8048833f)) (q (w 0xbe017825d04b2 0x158443840498a76 0xb4e2b1881e859f 0x20aa1e9cb370e3d) (w 0xbc318c5c5059e 0x158c0248417117e 0x1262e68bdc805f 0x1fbe19e81a906c9))) (q (q (w 0x207e2b185d51879 0x1a02438c1190291 0x2cd2479c31b063e 0x3a45e0492f8c46) (w 0x286e0e18364933b 0x226a525c06b0485 0x17142e1882b0aca 0x14460c45659086)) (q (w 0xce43c885fe949f 0x204252fc4d901f6 0x111c49142cf859e 0x29ae3028ba69247) (w 0xd9a330c4470cc1 0x24ec3144a979672 0x27464e889cc9623 0x123258ac4e10f79))))))) (q (q (q (q (q (q (w 0x3b409f448d89b2 0x2a7652e8a9c964f 0x28762eb812b1439 0x22fc45d8c6f10b1) (w 0x284a59bcc5114ba 0x2ce623982dd0242 0x6fc458846b0ea9 0x152c2d64b798386)) (q (w 0x223401785610ac6 0x10e42844ba79176 0x176c38e8933174e 0x181c4588b370386) (w 0x22fc45d8a9d1186 0x31a25d3c77b14ba 0x22fc4468ba70a56 0x297462a4ba794ba))) (q (q (w 0x30e622085089833 0x24ba622c5351175 0xf64283803d0042 0x31142d6843915ba) (w 0x50c0a280c11872 0x1c7432886bf1266 0x1ac29985db0e3e 0x181c45881c3174e)) (q (w 0x21cc2b0855b0ac6 0x1dec59b88bb005e 0x2a744618a5d117e 0x5ec196492f9022) (w 0xc34135833b05ca 0xd940a28243016a 0x194433b863d06ce 0x156c2ed871f0d52)))) (q (q (q (w 0x26441538a5d117e 0x2a74233846b0eaa 0x10e42d5852b1022 0x24bc2d78b3716f2) (w 0x22ec01785610ac6 0x24cc284417b8ef6 0x22c4172c5db0e3a 0x14ac21c8b7902f6)) (q (w 0x158c49785ab0b5e 0x2cdc45d802f0ac2 0x5ee52e88bf0ef6 0x297445f854d0c61) (w 0x1643108684925f 0x22ea342c2af00c2 0x17ea0bdc17b125e 0x12ec62f492f8666))) (q (q (w 0x22c459bca5d117e 0x2de652e88bf188e 0xf625d3c60b18d5 0x131c3cd4c4780d6) (w 0x164c2fc4c51836e 0x230c628817b0a0e 0x14bc17245938ef6 0x315652e88bf02f6)) (q (w 0x31542238a8f1119 0x229c23788c318a2 0x1c74499859309b2 0x1dec2ed871511de) (w 0x5ec52e88bf0a5e 0x20445bc8c191136 0x14a4585851a8b27 0x2b7462383a10706))))) (q (q (q (q (w 0x174c4a8888d00d6 0x1c7c33b85610ac6 0x1dec2ed871d0d7e 0x297445f817b0a5e) (w 0x1c7449985028ac3 0x14bc62ac5db1617 0x297445f817b18b7 0x230c60c889b18a2)) (q (w 0x1b4c4464c5d8ef6 0x229a62fc5a3088e 0x287442145618ac2 0x16644ac85fb067e) (w 0xa741518561088a 0x138445387bd18be 0x133c26984dd09b2 0x164c60c889b18ba))) (q (q (w 0x1c5447788730ab6 0x2de42ed871b0e16 0x22fc0bd88110a5e 0x297445f85c114ba) (w 0x3bc07c862a89a7 0x12141d0881e8ac3 0x1c5446884d30b27 0x210c52e88bf0bb6)) (q (w 0x14ac16945998672 0x134c19c88430b32 0x16665d3885885a7 0x297445f83390ac9) (w 0x207e2c1867a8acb 0x164a50ecc3b0c61 0x1c545ab884311a2 0x22fc3bd84d3143a)))) (q (q (q (w 0x22fc2cc82d314ba 0x1c52169c8c314ba 0x22fc2698a1d123e 0x229c2cc856514ba) (w 0x22c452e88bf05a6 0x13c1df42d39186 0x22fc2e082d28acb 0x220c28342d394ba)) (q (w 0x134c29586308b27 0x140a2ccca5d117e 0x24cc60c889b18a2 0xb4c2cc85db0e3a) (w 0x230c3bd8a5d117e 0xb4e52e88bf0b82 0x1c542ccc8d11749 0x14b44fd46318bb6))) (q (q (w 0x28761d2862293f7 0x22c64588b371185 0xbf259bc4d905a5 0x22c201bc0fb006e) (w 0x186c6244b37966e 0x5ec27e859106b2 0x7545b74ba594ba 0x22343aa808711f2)) (q (w 0x14244e68439089a 0x216426384e10f7a 0x2cdc453846f174a 0x134c01783f304b2) (w 0x176c38e893305a6 0x31440bd8a5d117e 0x22c44618c191136 0x297445f89fb0ef6)))))) (q (q (q (q (q (w 0x297445f85c102f6 0xcec199867e82f7 0xb4e627888c84b3 0x297445f8533059d) (w 0x2c3438a42cf8a56 0xfcc4b6884287e7 0xfce52e88bf0bb6 0x8644cd8af90cc9)) (q (w 0xf4c43d8445087e 0x156c1b6832f09fe 0x24cc26c802f10e6 0x2aac3de81d10e3a) (w 0x1c544778b7911a2 0x25b4421866102f6 0x24cc26c83f310b2 0x22fc5bc85db0e3a))) (q (q (w 0x14d429043f394ba 0x158c4cd83a10baa 0x176c38a88d116f2 0xfcc45d8a5d117e) (w 0x58434e44d39022 0x1e6c3aa8017013e 0x71431089bb0332 0x140c37d81a1037a)) (q (w 0x85c4cd841f0b0a 0x4043de83d30bfe 0x2aac19c80e90212 0x134c4218355165e) (w 0x21cc12f825d06b2 0xff41fc84fd09f2 0x23bc46884d90902 0x176c38e89330e2a)))) (q (q (q (w 0xfcc52e88bf16f2 0x182463a43559022 0xd5442c8a9d1186 0xd5640883f31176) (w 0xd521f9c2d50c31 0x297445f8c630f9e 0xfe60de850886ab 0xe7a1fec8050bb5)) (q (w 0x5340bd44d38052 0xbc0d0836c8ab7 0xdb2332cb790a06 0x24cc332477b83c6) (w 0x297445f85db0e3a 0xe844ed8c448ccb 0x8542e985290a46 0xd544538b790ac6))) (q (q (w 0x2de460f855a900b 0x7144c587548ab7 0x140c5bc817b0342 0x21ce38e893316f2) (w 0x1a7404983b3017d 0x6f43de879b1546 0x1d541de81a10362 0x1a42e9852906ca)) (q (w 0x85440280550466 0x20445bc802f0ac6 0xce435f871f0d52 0xd54453896d1086) (w 0x1a5c17c871d1266 0x25b442183390e3e 0x30bc439888d1056 0x1a5c4b688430672))))) (q (q (q (q (w 0x22fc2ed882b0e3e 0x2cac41587cf14ba 0x24cc2ad402f90b2 0x297445f85db0e3a) (w 0x47c1ab86648467 0x97c12e82330232 0xbc1aa88a702f6 0x8ce13685a2805f)) (q (w 0x301212ec44709fd 0x11bc5f4425f838a 0xd544538c191136 0x2de2136c02f099e) (w 0x9b408c802f162a 0xbe0bd8355114e 0x1c540bdc8d11781 0x226c29982d284db))) (q (q (w 0xbc52e88bf1832 0x3064633889a85a7 0x31e2169c2d31022 0xbc169888d059e) (w 0x15c07c8140805f 0xb4e0bc8360859f 0x17e21aac26b0cfd 0x29121abc485083e)) (q (w 0x19412143b3852e 0x158e01f823e8ab7 0x902332c59d1171 0x1a6a320c23f0c82) (w 0xf7212ac32b04aa 0x1b3a195c53f08ce 0x152c2d8469b80ee 0x80411e469d8ae2)))) (q (q (q (w 0x1e6e30583748eab 0x149a3dec2a91535 0x27041b84805845a 0x20ae2d989c29023) (w 0xd1c1a581f504c1 0x210e0178305060e 0x7e00c801f0485 0xb9a42cc1e70f35)) (q (w 0xdc2439c1fb063e 0xcfc2fe488d869a 0x229e2bd851a9137 0x1da2458c09f00a5) (w 0x17f245dc76712da 0xa7433d48bf861a 0xe42b148c38546 0xec01a823e8073))) (q (q (w 0x9d201cc0390912 0x7d418142758056 0x154120430383ee 0x20fc4d988268ac7) (w 0x262e08d86ce91f3 0xbea4e0c5350a29 0x15ec10949c38202 0x23fc4e0882c93f7)) (q (w 0x98601782609537 0x1c82484c02f1211 0xbc4d64721805e 0x294e0178a52935b) (w 0x29824b4c02f12d1 0xbc0044a61805e 0x20de01788368013 0x21d23fac02f0fe9)))))))) (q (q (q (q (q (q (q (w 0xbc0074875805e 0x4e0178012801f 0x299215bc02f056d 0xbc57a4a65805e) (w 0x108e0178422953b 0x252257ac02f1755 0xbc5764949805e 0xbb601782ec95db)) (q (w 0x2762498c02f1261 0x304085402f805e 0x43c367410b8eda 0x2be600486fe93b3) (w 0x168a58ac96d107d 0xcd433f4b2b8552 0x25b40e487aa966f 0x2de600986ce96df))) (q (q (w 0x2be6009800f15f1 0x2e9600480130d89 0xbb6176820704a1 0x2e9e3cd89571291) (w 0xdd41b883471291 0x2a4189819c9757 0x14ec28c40a9822a 0x240078b788627)) (q (w 0xc6c18f867e96f3 0x4241d284888637 0x7240e7873a97d3 0x1e0c0ec873c9833) (w 0x82c1894c199832 0x7d451583068627 0x307e1d08b7a9457 0x9824b1c11b12c5)))) (q (q (q (w 0x982159c2b3057e 0x1ff215fc35306a2 0x521a8c7ff12da 0x560048013001e) (w 0x2122617c2dd0dfd 0x3c5d2498b9316 0xd1e1a38260974b 0x140a61dc5470e95)) (q (w 0x2eaa622c4d9026e 0x942624c60b03ae 0x82c4ab85531292 0x4361e1810c989f) (w 0xdd41e1c2bb1211 0xd2c1a341918322 0xd2e1618ba6868f 0x20b447f854d0b55))) (q (q (w 0x30ae1c48c2a974f 0x48609081270de5 0x49e06980df0c55 0x2d52628cc3b0d91) (w 0x2d562ea8b7b148a 0x189615f862504c1 0x3176309860710bd 0x1d2a62fc5830b3d)) (q (w 0x25ac61d474b8a82 0x30ee03a86c892d7 0x318e08b81d30299 0x1dfa632ca450a45) (w 0x1682633c79f01b6 0x2f0c3dc49e193c2 0x36c3bb4c698f06 0x3e43144c6b8f32))))) (q (q (q (q (w 0x24cc622848698db 0x36c3af4c45937a 0xcbc4754c6f8f06 0x314c12748eb890e) (w 0x31d63018bf098a7 0x121263bc20713e1 0x302c39986db183e 0x29d4301882709b2)) (q (w 0x200c41788310aa2 0x21fa401c5c30b8e 0x148a53ac10f022a 0x118c3914c0b8b12) (w 0x1541ea445988b2 0x307e5ba8a7488c7 0x1c8a63ccbc70f81 0x59c0564c7b89e6))) (q (q (w 0x31f62c585ae815b 0x2eee26c8bbb090d 0xe8c5d64c7f81f6 0x153428b4bad8842) (w 0xa2c0ce4c818ae2 0x32164f882609907 0x267a643c40f073d 0x255c642499f820e)) (q (w 0x321612682510512 0x322610580890aa6 0x54c07481a116f9 0x43c3724c8b829e) (w 0x1fc03a86ce991b 0x32463548710991f 0x321610589751909 0x2122370cc710dc1)))) (q (q (q (w 0x80c1304c718b8e 0x324e17582f105ae 0x20c2639c56918e5 0xd9264ac7cf0b8e) (w 0x31d464a4c919922 0x325e2e187cf105e 0x320428a820d190d 0x15442f6882d11fe)) (q (w 0x73c15687448aa3 0x10d419c89bb0c6e 0x18142c7881b0862 0x2fc43d482210afe) (w 0x3a40838a351746 0x20644cd84870742 0x20bc2a885911042 0x303c26c847b0b86))) (q (q (w 0x24742e1882f09b2 0x200c2e1882f0ece 0x1f3c64b8827192a 0x136460784868aa3) (w 0x325c413855101f6 0x1f3c40c85c3105e 0x27ac0a145519006 0x27ae14f83649007)) (q (w 0x291e5f483a5148d 0x49c1f583a311a5 0x2c5c0a148d3948e 0x2c5e1058c80948f) (w 0x2be2607c20b03dd 0x154264ac4b1097e 0xacc62945518b96 0x1d2c16d88e3085a)))))) (q (q (q (q (q (w 0x1b4230cc2250c32 0xa7c62f474b80ea 0x276608a89d891c7 0x21fa629c57f0a49) (w 0x4546464c5f82c2 0x325e0748bba991b 0x326621c82990b41 0x326e0e0844d0a11)) (q (w 0x211a64ec3530615 0x7d41244c9f9502 0xe8462941f583e6 0x714156836498a7) (w 0x328e05380bc9943 0x11340e289371941 0x329e2c8861a994b 0x217430584d91169))) (q (q (w 0x12c425f87229953 0x2dcc25887229957 0x2cda656c891097e 0x7440c843318662) (w 0x1dfc0e98cac8323 0xd1c1b74b37916a 0x32be0e289d2995b 0x32c622682ad13c2)) (q (w 0x32ce0f98c810fe5 0xdc265ac90906e1 0x2c7420b43c38786 0x75c1e18374963b) (w 0x8641d2861e8787 0x8541d0861e996f 0xefa30fc5230a42 0x10d44dd404b8096)))) (q (q (q (w 0x28d265cc58d0862 0xa5465dc297132a 0x242265ec58f0522 0x1e6e3cd83711462) (w 0x145265eccb91979 0x5842bd89f115be 0x10d4218894d0c4a 0x253608b85370b1a)) (q (w 0x163c1df82911469 0xd4c522494d929a 0x25341168ba10602 0x7044ea494d822e) (w 0x3d40d588e693ab 0x24ae0e0892a95bf 0x2e860e089d30612 0x2f6a370c6e1090d))) (q (q (w 0x75441b4bdb8742 0x2ba65748140997f 0x239a615c3791855 0x330607a84e90346) (w 0x2df256fc4db15bd 0x18145174b7d89b2 0x32d60eb8cb4945f 0x1892661c5870a49)) (q (w 0x8a465d4cc58862 0x32ec662858e9977 0x15dc4844cbb857e 0x432662c5f506de) (w 0x121c24485f709ce 0x26fa086c38505f6 0x20ba10cc1090432 0x74444644e78b96))))) (q (q (q (q (w 0x26fe0ed89b0911b 0xdd4518890918f1 0x2fda663c7f706e2 0x1f025fbc5150722) (w 0x1e7c6638bc703a2 0x210a664c7f7137e 0x1754543872f8e5e 0x15ec664884705aa)) (q (w 0x172c41789bf17ee 0x1dfc23d88910a72 0x13f42e18a5d0fee 0x41c22489809087) (w 0x7440f187c10eb2 0x1e7c26c8cc70342 0x1cba4dfc7f7137e 0x26cc2ea8a87041e))) (q (q (w 0x20bc4df884705aa 0x170c3bf88430b96 0x32d464f472f94ba 0x21641b88a3115ea) (w 0x22d40f385cb105e 0x170c3fb877f0e5e 0x3a4544472f94ba 0x210e5e38bc5108e)) (q (w 0x257c5c6821110fd 0x1f024dfc5c305e2 0x7441b5879f1086 0x172c41789bf03b6) (w 0x1dfc397860b116a 0x1462397ca5d0b86 0x211a421c51513f6 0x84428c49bf92da)))) (q (q (q (w 0x16542fc4397872e 0x1ba439a84ff0b2b 0x11f24fdc8d1137a 0x1342934a898036) (w 0x14541088c8695eb 0x23142b88517178b 0x2f1e1e0852b0a62 0x16c25fbc57f0b55)) (q (w 0xadc1c8893108a6 0x321e28b85150bce 0x327e29581f317d9 0x20fa65ac6af100d) (w 0x14bc3ce4cc791ee 0x249c6434cc98f0e 0x25d2643c57114e2 0x9224bac7dd0112))) (q (q (w 0x82c63b8949005e 0x25d43b1402f92ae 0x332e59b8a8092eb 0x1f12666ca5d09cd) (w 0x31942934ccf851a 0x334626c88f498cb 0x6845ce84d9147d 0x211c0e68a80947f)) (q (w 0x1fdc633896d1362 0xdc451f89be9503 0x1e7a51fc72f14ba 0x330445a8b9d8982) (w 0x28fc48487c115be 0x1fdc39785391896 0x1cbc09a8a8114ba 0x29742e5882f1122))))))) (q (q (q (q (q (q (w 0x7042118758947f 0x23d45be87c1065e 0x211c16b80fb11ee 0x2b7e3fb896d05d6) (w 0x3332660c0fb19a1 0x182c45a8ca915be 0x28fe51f8a5d0e5e 0x321a56fc4c118cd)) (q (w 0x119c34e4c878a96 0x14bc64f87f28d3b 0x2400786c8993f 0xd341814cd18026) (w 0x28fe2e18a3e8607 0x3332624cc490f51 0x4d45404cd38b86 0x1b8607d806b0dc2))) (q (q (w 0x115c23e810d1189 0x249446a88d10e16 0x1924323864d0e46 0x12fc28681410962) (w 0x138c45a891115be 0x1b8426784e909b2 0x21f466981350bda 0x3ec51f806b14ba)) (q (w 0x249c15b410d8e5e 0xa640d08aea8dc3 0x83c1a3836f06e2 0x26cc0fc806b0fee) (w 0x2f1c08688471502 0x28fc397813508f6 0x334a086ca5d19a6 0x297408688150f9e)))) (q (q (q (w 0x234437484fe821b 0x111c4df80fb090e 0x182c65488c5116a 0x1cbc52e810d0c12) (w 0x4362e18cd3147e 0x16ac2f385870d99 0x1454137840f14e2 0x216c2b88517153e)) (q (w 0x103e29582310a5e 0x26d2397c3ad1985 0x114c2d449b58722 0x179c13086cd0b12) (w 0x15c43e98a71124e 0x213c62585150722 0x28fe2b8852b0a66 0x297408685c310b9))) (q (q (w 0x2a062c38bd2821b 0x145a5e3c1b50f31 0x314a137ca9f04de 0x8542924bd3842a) (w 0x17fc1d086430afe 0x314e46888ef1336 0x330e2f48b0104c1 0x6724d5c5491355)) (q (w 0x17842734cd3857e 0x335e29a851699ab 0x1c8266cc4550171 0x32f45d14cdb857e) (w 0x164a66fcc8d19bb 0x87411d45938d02 0xcec334825904d6 0x4e41b283670c52))))) (q (q (q (q (w 0x2df4353867501f2 0x31142d380d301be 0x136408682a90386 0x19a65b98c9484d7) (w 0x2df62e5891d1041 0x32560e1806b1685 0x27a2319c63310e5 0x8a464e49e98386)) (q (w 0x32762fb85a08453 0x2112670c1c91299 0x7246708cdd192e 0x1fcc08683590902) (w 0x292264bc8b31746 0x292621e84210b02 0xc6a670c3831085 0x2d5c3234ce3853e))) (q (q (w 0x2f0c4a6878899cb 0xce40e789331032 0x18dc3a287a90e1e 0x15fc65887e71612) (w 0x120464a87671746 0x43415487cb0782 0x20b4298844709b2 0x268449a8b968fcf)) (q (w 0x121c1d2810a929b 0x19dc468801f1336 0x18dc38887050672 0x25345d1857f1612) (w 0x207441487e704d6 0x111c26c810d0552 0x209a085c82d0a62 0x172c3fe810b0526)))) (q (q (q (w 0x42e66a8b7d0b9a 0x139a149c0810295 0x175411447e78216 0x5be254816e8453) (w 0xc6406584ab08f1 0x21fa065c2db0c5a 0x174c4a8447980de 0x12ae08b8c8c8953)) (q (w 0x1ef2397c53f0e5d 0x181c34e47bd8a5e 0x25462ea8b008d3b 0x39a540c53f1501) (w 0x17b454d40e78eda 0x2c061bd8b129537 0x2b2515c1f71455 0xb0c64940ad8016))) (q (q (w 0xe2e1bc838a9627 0x2a25cbc37b18c1 0x157463940a98016 0xbe29d802e98c3) (w 0x2eb2415c5bb1055 0x150430c4bad887a 0x103e51f840e8c33 0xf0a054c3f70151)) (q (w 0x180c5fe43c38c16 0x31ce03589f8947f 0x32f2646c12119b5 0x2a3451a8b51009a) (w 0x1362a185cd075a 0x72c02684b7175d 0x2392026ca3f0992 0x74c5b94c9391b2)))))) (q (q (q (q (q (w 0x26ae23d89aa96e7 0x2d6264ac4250a41 0x32c65d181bd0afe 0x2dbc178821119bd) (w 0x1eac08683590902 0x1eac658878a8f57 0x136422382a9129a 0x2efc39647ab908a)) (q (w 0x136422385310552 0x18c5d8494d8efa 0x325c3df4b6f8886 0x13645df8636992f) (w 0x45453981488c6f 0x18dc3dc89730de6 0x84464b85310552 0xf0408682f112be))) (q (q (w 0x30aa08ac5370b9a 0x19dc46889c30072 0xe638887050d2e 0x23444e18be91855) (w 0xf34121866d11aa 0x159c0fc80391656 0x14c41c185150a32 0x245c28340398552)) (q (w 0x1ccc36d899a879b 0x6fc03381448c6f 0x325e2f0882c92e7 0x148a658cc1919b9) (w 0x190c0748215197a 0x32f62e68359165a 0x1592276c4ed18f5 0x31345bd8619085a)))) (q (q (q (w 0xafc06582608acb 0x17541148c4b1986 0x3332065c53505aa 0x8a652e884712da) (w 0x18663bf81b51739 0x120424380e90195 0x2c02065c7f708f6 0x2a0c3124b9d8b02)) (q (w 0x18646494625857e 0x3ec5dd88b50672 0x2974114810d0efe 0x1bf637e85848c33) (w 0x85439784c90e45 0x8a419c84b71352 0x2a0e0868a5d09b2 0x2a0c3cf86f11785))) (q (q (w 0x8a452e810d09b2 0x22d43038cca8de3 0x186409a83c10de2 0x1c8a378c22914ba) (w 0x149425b84c91972 0x2f0c29c83a10f3e 0x85436d8933090a 0x25044d487330e6a)) (q (w 0x32940748759039e 0xce445a84d91776 0x1bc446288f70f82 0x4341ac82f30c32) (w 0x4a541ca5d0452 0xed443f80ad097e 0x14e42928293075a 0xbe42fd82150afe))))) (q (q (q (q (w 0xd9434f88d511de 0xce45fd87590372 0x322440a88c50552 0x13043cf81d30fee) (w 0x1f0454181d3183e 0x333430c86f111ee 0xa4e52e810d0452 0x134a30cc9330cc1)) (q (w 0x134e1898c85136e 0x15c429a8bc519ad 0x333423d88c50de3 0xd524dbca5d0526) (w 0x1b0c3148243061e 0x11f41c48c2b078a 0x249436d8361090a 0x1ccc10b86a90cee))) (q (q (w 0x26a408087370e62 0x22f447a82191282 0x2924114833910fa 0x26dc298810d0552) (w 0x86652e82931122 0x1a3c1aac92508f9 0xf445b783d4878b 0xd5435c43d18a62)) (q (w 0x4242418c2b07a2 0xc3c0ad43558202 0x19f4062865502ea 0xe14615836506c2) (w 0x1a5446a83c50d3e 0x138c1aa82fb196e 0x14c41548a490432 0x23dc19c887d117a)))) (q (q (q (w 0x2244114810d136e 0x134a062ca5d0526 0x20542a8820b0a56 0xa4c666847b018a) (w 0x5a418c40c594ba 0x8660da813e82b7 0x8a60de81c30eb9 0xa4e1e0896d16f9)) (q (w 0x21043ff826b1089 0x337218ccc7f0192 0x12045df896f0342 0x13643be82a906b2) (w 0x1d7c5dd80e90672 0xc621aac76911ee 0xd521e2c10d0aaa 0x4341e287650aaa))) (q (q (w 0x1940df880286ab 0xf140268752878b 0x23d415487b9099e 0x3ec2aa88b311ee) (w 0x31ac406883f0672 0x120414983550eee 0x1360868359018a 0xa4e08689ab0631)) (q (w 0x1da419c85e11299 0x43414987710eca 0x1dbc360429392da 0xe44698443188e) (w 0x14c45d684e30a6e 0x3ec4d588b311ea 0x203441f806b0672 0xa4c3bb8889115e)))))))))) (q (q (q (q (q (w 0x134085896d0192 0x42a01cc0c5021a 0x1eac41c404d92da 0x73c66e4293821a) (w 0x1ecc4478ca50e9a 0x31a218cc33906b2 0x24cc12f8bc31962 0x17fc39b87350d52)) (q (w 0xc6408a8ba30afe 0xce447a88f701d2 0x13641ac84810526 0x73c3a14293821a) (w 0x1e9c0748ca519ba 0x1ffc47b8bbb0672 0x13644d582931026 0xa4e08683590902))) (q (q (w 0x452169c2d306c9 0x122208ac10d0672 0xa5c14a81cf1416 0x148c3a983a1148a) (w 0x90c10a8069146a 0x14dc17881f9047a 0x22cc29884810b9a 0x1a7c35188d10ce2)) (q (w 0x1ee408a879905a6 0x26ac45982a911ee 0x2224406883f0672 0x434085804d0526) (w 0xe60628039123a 0xa6c15088bf0659 0x1360e18a1b06c6 0x32a085c6e90a05)))) (q (q (q (w 0xcf442387c1122a 0x1cd4462804d0672 0x3114417826b0d4e 0x1dfc07081c301b6) (w 0x21f445e80c50bda 0x13608684d9102a 0x1c8c39782151351 0x43419c84d9136a)) (q (w 0x25b442384b70a96 0xc7457e82d28197 0x18a437a89cb0d52 0x13640728bc3037a) (w 0x1454264839e81b7 0x11ec2b880cb0a6a 0x36c07380170f3e 0x4d445e887d0182))) (q (q (w 0x23d4062810905c6 0x25b426c88470672 0x14c62f40cb821a 0xa2c1448995032a) (w 0x2e405e809505a2 0x132439180a708aa 0x7a029c1c9010a 0x111c29883d9139e)) (q (w 0x12dc3ac80531122 0x32c46282a9194a 0x39c00b80210032 0x4243e080db0f3e) (w 0x23d447b80e90182 0xb8c4b688470672 0xd6402681350fce 0x205445a84d9021a))))) (w 0x120401c88bd10fa 0x21818a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(15,10920940892388331790341),(16,9335061399980594618453),(18,515044718053547161499015979150),(23,1139516820744904866),(27,11437373169105750794247),(33,122060220211335),(36,2039977),(37,963883583378350223),(54,178283314408939000453610389508),(76,61661563200969706373775492),(84,67103020661321796974485639),(86,68010157747890537482051728),(88,421967749017640905964235219188644524998660),(98,1139476682261569556),(100,1491011),(120,983009019136208714960300400665),(133,226505905651744),(134,139094060081216),(144,8264965591174996852832),(147,15089819494548301324294),(152,963857191877664901),(153,7896021713497137275014),(172,2150128559605231334346751075393563),(173,9224358429639325401247),(178,9224227823600260079763),(181,138003609215111),(183,1004404982089474194),(189,227055661408278),(190,25692182568136027200978956),(199,28412044404924499362005014),(200,9445602253386978418841),(207,4464580475937247068192),(246,170981440626743),(247,16577372324),(248,138554573168781),(250,127555161366691),(255,1441187618913247257),(256,1315079681447600132),(265,810742502202318980),(268,10330469431197724491796),(269,1324083581899038726),(270,1324087980348203014),(276,702645111263600673),(279,819750800968704134),(281,111225344837124888237309997),(283,905311496300576903),(284,16711606441),(291,91819959591047),(298,307041168638452088749129302044),(300,1819512527936544812),(302,1585329197751713865),(303,11806353092076256960529),(304,102266259734690),(308,292766964819296278),(310,207264452108310),(311,1062977067489304744),(314,98967322140813),(316,1121518367436087446),(320,25635987503),(345,1085469776657326242),(347,1085473625552068770),(351,860288145685758111),(353,1482915),(354,72845455256526777146785932),(359,10330568516986596392967),(361,11806208975237974040597),(368,837769598330101906),(370,544992736026689568),(374,574462515393227964764774408328),(379,19647332212727234408218646),(384,104465886920854),(385,1107991623487479967),(388,2892057),(392,1878035133500973082),(393,13154820265),(394,135254024609947),(395,110512261300377),(397,14905446628856040955950),(405,1085491218744918212),(406,307041168527758110209454997532),(408,14905446628856175190060),(416,210013029621791),(419,869299743725289634),(421,9335065917328211648672),(424,92362601037864),(427,1720563080452825167),(431,10957658747848140128288),(443,77380144848956864486310063),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(453,32039854985043498058162180),(454,1459212463857246212),(458,7859249834636969386117),(459,127556839186565),(463,954875284611965060),(467,1468216364308684806),(468,1468220762757849094),(473,131957435981967),(479,963883583378350214),(481,9335065917327406284959),(486,495449291633590304),(488,3657476037802967013552518815928230494878187526),(489,207262103035942),(501,15053020595190753755202),(503,923326993851793540),(504,1008928925903593630),(505,100617462030486),(506,932334193106534532),(508,1585320400517603357),(509,986377388634980484),(510,4464580475937247166496),(511,119860593524899),(515,15827792847988184350732),(519,633901773564400727227611217961),(523,16712057064),(526,1720568578212225056),(528,1860048774350102601),(529,7121298998646541639825),(551,2271892346101135253292025345753104),(556,9150598490336890331256),(561,12101681162681919782980),(562,72845344589573134576918664),(572,74959046177398833338679416),(582,12618009843414642122777),(584,122060220711062),(587,1013428127551529110),(590,230903750811674),(593,1108007568822427798),(596,15973671113),(597,716156463525953590),(598,27718000734),(616,119687567288493311217205314),(623,12986944721041146249247),(627,136351522422869),(630,9150598493085333971064),(642,12986944728737794727953),(655,16711737511),(670,968391031162069127),(679,16712122569),(683,1585320401456848921),(684,136902688039081),(685,89464347790445215033270289),(688,15089828501747556081668),(689,10921089541962830520358),(690,8892294523811706249378),(695,1639378441399271468),(702,1135039063399170220),(706,1648379043718479918),(711,131957436039342),(713,479136350120297425260912114396912823926816),(714,1720437187109699665),(716,1860038328989442073),(723,3579060199205053530137),(730,1153058409442615477),(744,139104932864183),(751,140754200477897),(752,16980582641),(774,1121528813937500375),(780,1932106369059184713),(782,1751936540138848260),(783,9076870068525601316886),(784,1769950938648330244),(785,1787965337157812228),(786,4503148070054836992469201363058833),(787,1751958533056086060),(788,1823994134176776196),(789,1842008532686258180),(790,137453047865527),(791,1697892797337960480),(792,4464580491881843449881),(793,15975173130948329152532),(794,227055460081734),(795,210562986991686),(797,15089787958356128948230),(798,3547409),(799,14352044320389790793794),(800,732948758678933967724783665156),(801,170428664832038),(802,53332622688288),(805,3449113),(807,3514649),(808,3547417),(811,3350811),(813,3416349),(815,3547421),(816,1585329197751656521),(818,111230030337156604477898832),(820,633901772974145481704836685876),(821,3350823),(824,3449129),(825,3481897),(827,3547433),(828,14499618272979467206722),(829,1783483730447679532),(831,1819512527466643500),(832,1842030525603495980),(834,152458630924802334858062705820768063848457),(835,3416373),(836,3449141),(837,12282405037),(838,2548009),(840,3449143),(843,3547447),(844,14942340130748496445506),(845,76169742915970285777748092),(846,1139543211977023664),(852,3547457),(853,3252551),(855,1080973869852729385),(856,1765458338164301830),(857,80273342496875),(861,3449161),(862,3481929),(863,3514697),(866,756685010740740136),(867,14610298737421724516418),(868,900800198816596040),(869,954843394345042004),(870,981897982156210240),(871,1134987379439861884),(872,1080944183911415920),(873,122060220833993),(874,2793793),(875,16712007895),(876,2892105),(877,3449175),(878,77380587377131808972071065),(879,23019241566),(880,9445872508949119770786),(881,963850593599782998),(882,819735405523927094),(883,684627416702812184),(888,1139543211104600245),(889,1008886589873487968),(891,53332421361696),(894,1472738658251030574),(895,810728206269186100),(899,3121521),(900,24764162152),(901,3481969),(902,1337586683192983560),(905,657604719426961424),(907,3449209),(908,2398355975300804935697),(912,104465886970006),(913,1117012568181407864),(915,3416445),(916,7268841412844082880644),(918,34156213156235533949059120),(919,132505044328614),(927,1441187618913255455),(928,1396163717603188767),(932,1107986125593714823),(933,72541784865505680842326128),(938,6004316231097827095129925926305796),(944,139104932921537),(950,67),(957,869299193499558033),(967,12282404997),(968,210560637919254),(973,633901772974109453457707761823),(977,1585320400987365401),(978,711649014467035166),(983,11806353092076257116189),(984,689133764974657566),(990,13577348635934729969705),(994,130857454461103),(996,118210990366889),(998,188026622558295),(999,1482921),(1000,16712040517),(1002,7932924198398115102855),(1003,999917329071923353),(1004,12148048019),(1005,118210990121107),(1007,10921089541962360733732),(1009,139104932921569),(1011,9334863241596990316629),(1013,623994625845537117522585813128),(1014,12148088979),(1015,1441187618107940889),(1016,16711868585),(1018,5192923314532387405344066262769809),(1020,9150490359409638965264),(1026,1108013064971018375),(1032,1720515808097206366),(1039,14610330274165867102252),(1045,1720513058646966366),(1050,210014103625815),(1051,9445602261083559821457),(1057,9335097444174803566724),(1061,981901280825409620),(1062,12987016787980630630425),(1068,1139534413736312985),(1073,7047444454062500708488),(1075,99136086640987943144554504),(1077,3579051193653321211926),(1079,3579051193653321211912),(1080,968361891486441608),(1081,11363487112520941248532),(1082,869296994543485073),(1083,14647012062339038109700),(1084,999917325649100932),(1085,210013231210558),(1087,1116972980930379896),(1089,123314603042287727034376258),(1094,1153027619761152153),(1101,210013029621815),(1107,139101375668388),(1112,59847953106111429574983815),(1117,83566508015640),(1119,210013029638203),(1121,14610330271413866733609),(1125,1107989974220185750),(1126,210013029589023),(1127,28412966809682178847457288),(1128,3383639),(1130,3383607),(1131,18740379517029239962648584),(1132,154485544902678),(1133,2287643980713353723924),(1134,3579051186508106293273),(1135,210013230915615),(1136,170427993677865),(1137,13577312604388730609711),(1138,10330568524683647590420),(1139,3468379716618840883220),(1140,3468379716618840883208),(1141,105009669398550),(1142,1396163717401862175),(1143,3383679),(1144,7822108621017824526366),(1145,15089914069593136472110),(1147,5838921759),(1148,1008896482927362100),(1149,981885336094474395),(1150,194071185047614),(1151,1067452076055724084),(1152,1067469668241768532),(1153,1157562001754161216),(1154,9297884160865784561694),(1155,1013397337601654920),(1156,869299742987010207),(1157,869282149525799048),(1158,14430150857),(1159,29319402748837683754336268),(1160,9150310206077084893214),(1161,10330505461644010881029),(1162,188572754493472),(1163,23690330206),(1164,4058720597062372016160),(1165,14942159953224739758086),(1166,2040009),(1167,27716730942),(1168,423374103261970464),(1169,15200626076827186176032),(1170,3416405),(1171,140754468872379),(1172,131957436039345),(1173,10330613552982870097937),(1174,29319919505397767626555414),(1175,210014103412795),(1176,981897982156251301),(1177,3514721),(1178,2892097),(1179,1445708813008764960),(1180,118211594494102),(1181,10330424401798990340103),(1182,29319919473864323226796064),(1183,999917328266420359),(1184,210013029670967),(1185,423374103261872160),(1186,57429843203460139597349006),(1187,2023605),(1188,869296994543542434),(1189,1441187618577842208),(1191,14295834771),(1192,132506721902767),(1193,140754468831411),(1194,3579091736498750930976),(1195,12550840489),(1196,262470492037476332793191841836),(1197,17181909207),(1198,17181909175),(1199,1482899),(1200,188029843783767),(1201,855784545856987271),(1202,29319919473864323361013792),(1203,1044947826982305928),(1204,105015844151461),(1205,7416415369282653962372),(1206,1499317),(1207,4058707070319363227680),(1208,7822144650911939199040),(1209,10330505479785952739345),(1210,1044928033221836824),(1211,21542936680),(1212,9445872508952140120272),(1213,104465887019174),(1214,227055460081686),(1215,194070111248406),(1216,3579091736498750619670),(1217,436896997979717654),(1218,87971199107081),(1219,1153027619291373721),(1220,11806353092076122857501),(1221,76167972019532010070442038),(1222,14295908485),(1223,227053513662502),(1224,900803498021822473),(1225,1008928926440472731),(1226,554661822473859659052858130574),(1227,127557644656804),(1228,1108005919286321330),(1229,188022998622278),(1230,188026622582871),(1231,47833118335007),(1232,1441205211434975263),(1233,31435650338658765257310216),(1234,257520848090832965900962103304),(1235,116561655931045),(1236,51681207705638),(1238,1135039063063625924),(1239,76171182140357687318487176),(1240,9445872482560035274912),(1241,12282405028),(1242,139103791849673),(1244,23690199102),(1245,549703412597448901392638066830),(1246,3514711),(1247,136351589531702),(1248,16175169732),(1249,1396163717401862163),(1250,10330320812410021150725),(1251,1396149423549374502),(1252,17181909224),(1253,3579091724402914983968),(1254,1585329197751541792),(1256,34155733401243940500439048),(1257,12987016787982039646225),(1258,10330613552982870114321),(1259,117658348167263),(1260,9297875169613139968124),(1261,99136086609449551411879944),(1262,99136086609449551411879961),(1263,99136086640987943144570948),(1264,13023910283276955811888),(1265,1139547611433074881),(1266,1481701871268839432),(1267,8707655931444088512657),(1268,279803768023161519357078741012),(1269,11806425149670294937632),(1270,154487893917728),(1271,3579028655863706583048),(1272,139103791587492),(1273,864776896871931929),(1274,1585320401255530527),(1275,188029843808343),(1276,10330568524683177787400),(1277,1544796801642274910),(1278,53332152991776),(1279,117659824472149),(1280,106389641590200916993515552),(1281,127557644353669),(1282,1445673074249875464),(1283,10330505466592283009046),(1284,193520556761120),(1286,53330676514847),(1287,963862685744357416),(1288,1126035161068527763),(1289,7748434239113395355795),(1290,226505905594400),(1291,8855139752659871146012),(1292,176478126473248),(1293,11806353092076257017881),(1294,119989097659022580941733892),(1295,11806208974137992675345),(1296,8264789916147530276873),(1297,14430150852),(1298,210012559908895),(1299,279796513545776008663348224020),(1300,89464679944432381115809817),(1301,9076761955201610662040),(1302,130307765739698),(1303,139104932602037),(1304,1153060604975915181),(1305,16712081633),(1306,16711729318),(1307,136904298913985),(1308,9076811512392852299974),(1309,123709756727497),(1310,9150553435095270719608),(1311,139104932864201),(1312,900799093062967305),(1313,15839592485),(1315,257515709381282286892631638024),(1316,4169432582853663203376),(1317,89464347903039054343864345),(1318,815249399827603589),(1319,1108003719927357575),(1320,262470492037476332793527459884),(1321,9445818439363231744159),(1322,9445818456959444705440),(1323,9445746393866908729503),(1324,9445818456958974943392),(1325,135255903486023),(1326,249),(1327,4058720593213074628633),(1328,1153027618351866001),(1329,2056373),(1330,9335137974922383736992),(1331,118208238657683),(1332,9224227823600260079773),(1333,16980582593),(1334,138552693194873),(1335,16913170553),(1336,140754468946161),(1337,135255500595335),(1338,9150301217023463555192),(1339,127554355798149),(1340,130856313733286),(1341,136353669947512),(1342,132505581174950),(1343,99135754491495030840434705),(1344,135256105148617),(1346,5030552625516973389041000359534712),(1347,12148162693),(1348,1531270603892400133),(1349,1044949476249239687),(1350,71939277553794800009076881),(1351,14295908553),(1352,9298239956233342033961),(1353,8855391997672062066729),(1354,117112082342021),(1355,3579091724402780667936),(1356,11806425149670160670752),(1357,1139518469944770612),(1358,65894390187793823386845316),(1359,1062977067489263784),(1360,968371787091099795),(1361,968373436358566035),(1362,9150454357554480742416),(1363,1396149973036507155),(1364,74961333785352945877303326),(1365,188022327271455),(1366,193520556793888),(1367,12101951378659562012680),(1368,10921089541962830520356),(1369,10330424396851120906248),(1370,9150589481488032718968),(1371,138553498476640),(1372,1396146123806261255),(1373,62871559003799854209179781),(1374,1585329197751574560),(1375,1396149973036556313),(1376,20871848040),(1377,170427993546777),(1378,968387732626989206),(1379,9150553421901131186296),(1380,1441187618913443888),(1381,206716307120201),(1382,9298127387684947132540),(1383,10330559509787811454981),(1384,18858582120),(1385,981897982155882520),(1386,6653437518338606477285825278181382),(1387,25636462686),(1388,210013029670971),(1389,1540282755445940231),(1390,99135754491495030974652441),(1391,76473708689079342333599765),(1392,193520556310559),(1393,968378385771700374),(1394,4464580457792821968916),(1395,36573843294899027950469137),(1396,257506036793989630105254789128),(1397,257506036793989633953746812936),(1398,1013429776953188487),(1399,210013231112254),(1400,9298167939327208341660),(1401,959345893788844048),(1402,1108013064970756231),(1403,1837530228068040750),(1404,981897982156111924),(1405,3579091706258489786376),(1406,14905446628855839596585),(1407,711654512695975969),(1408,2878016373705731522564),(1409,981902380337037398),(1410,31435650401713008532815880),(1411,257520848090832965900827885576),(1412,111225344864159682557190192),(1413,207264452165664),(1414,227055459901495),(1415,1139547058992291960),(1416,8215069155850231684807248299835396),(1417,12148129961),(1418,123157449801782),(1419,139104395632809),(1420,1108016364646949030),(1421,9445818439365110784145),(1422,210023432912990),(1423,122060220317767),(1424,9150670559476404813944),(1425,154485074944022),(1426,170980568129567),(1427,10330424396850718212115),(1428,1044949476652425412),(1429,111225344855152482161532969),(1430,170428664832022),(1431,227053513662486),(1432,154485746229270),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,633901773822506524921481986072),(1436,959367336615452819),(1437,257506036793998641153001570312),(1438,8855446076609772716231),(1439,9076798001593969721415),(1440,9076798001593969074199),(1441,29319919473846178935898120),(1442,1108003719927218311),(1443,1860092760788566110),(1444,23690993758),(1445,1080983771162443888),(1446,118211795820677),(1447,9076766473647598149791),(1448,9076843028242515689606),(1449,1044949476249747589),(1450,131953677680809),(1451,1860034479021023257),(1452,60479649857568),(1453,11474343210751126437896),(1454,139104933036225),(1455,131957436063918),(1456,12986944728737324982289),(1457,1108007568553951303),(1458,7674638256168252850309),(1459,3088737),(1460,12986944728737324990481),(1461,12986944728737324933137),(1462,1585320401457127453),(1464,9445746397715132653728),(1465,9445746389468392448153),(1466,110511657263237),(1467,9335065917328211591328),(1468,1135026966690889852),(1469,13289054377),(1471,1697910392141512736),(1472,111225344855152483302244369),(1473,63778253305456582278062212),(1474,720663361822457991),(1475,87421443252359),(1476,34156213156237183216386080),(1477,968361891083722887),(1478,10738671751),(1479,98967321780264),(1480,132506721886381),(1481,8855193826645483528232),(1482,9298059812248247607377),(1483,32039854985043498058178566),(1484,140754200477937),(1485,720660063086321797),(1486,34156249905595844747378692),(1487,1108003720128938134),(1488,34155733495824480477544465),(1489,2040046),(1490,981897982156013608),(1491,633897237842002364171157372980),(1492,139104932782273),(1493,9445602261084029599904),(1494,4169432582853663203336),(1495,1008926177124515936),(1496,262470492037476332790507159556),(1497,1540278906014588953),(1498,13221929094),(1499,10330613566177009647636),(1500,1531270607113789465),(1501,436896996973273110),(1502,10330505461644010897425),(1504,188022998622230),(1507,8264843959344669401113),(1508,423386197889835039),(1509,176477455261727),(1510,34155991763769906499420168),(1511,2039991),(1512,111225344864159680946511889),(1513,127550798487591),(1514,118211795820694),(1515,135255903748135),(1516,13909313446075121041416),(1517,16710688807),(1518,16712122537),(1519,1482885),(1520,128107400544421),(1521,118211594469526),(1522,1000352269719158943043713048608),(1523,1697904892972556313),(1524,1540278906215915527),(1525,122060220588179),(1526,139104396050596),(1527,9445746397715132317841),(1528,17181909161),(1529,1108003719927685270),(1530,123708011389078),(1531,9445818463007429492847),(1532,3579091724402444984345),(1533,905310946544763025),(1534,17181909193),(1535,1445702214193750041),(1536,14295908557),(1537,2398355985748178763798),(1538,11806208975237504303121),(1539,111225344864159681416273961),(1540,1108007568553951367),(1541,1108018015054979238),(1542,999917328669073543),(1543,16577372329),(1544,1121518367436087431),(1545,16711868617),(1546,954848886466486293),(1547,9076798001593969795207),(1548,725163654659670032),(1549,129757943079113),(1550,1720428389808480311),(1552,9445800424966601416864),(1553,238048629940246),(1554,127557778612359),(1555,74357129229057803783684231),(1556,1648379043718479921),(1557,262470492295739760873408970758),(1558,210014103412791),(1559,6752319077325906935860),(1560,135255902707751),(1561,16712081601),(1562,139104932864215),(1563,9445818463007429746864),(1564,1585320400316342304),(1565,60452526669359389095264328),(1566,1108016363505901737),(1567,1540282755446136851),(1568,16980582625),(1569,14161453220),(1571,99135754491495030840434713),(1572,5132006761078974153860047088025630),(1573,139103791653037),(1574,15973408937),(1575,7416460411876467294344),(1576,59848580340443732211957832),(1577,8377402759253773450245642115334199),(1578,544992736026804256),(1579,14295793843),(1580,117110136373401),(1581,4464621025928226873376),(1582,1157557610485874752),(1584,309519165997544756919495245870),(1585,123707340349593),(1586,1108017465299157158),(1587,9150287705672744869909),(1590,122406949266701350246432772),(1591,5829873772402676318229),(1592,138550679609398),(1593,84628017435285879810891796),(1594,139104932864169),(1595,139103791587497),(1596,74959230527719588487421981),(1598,77380144848943670346776751),(1599,436896996973273113),(1600,139104395534500),(1601,67101913924231918769062030),(1602,1139538261221646472),(1603,9445872508949656772770),(1605,689125516288704599),(1606,67706598181458418500403296),(1607,9297920205609078169724),(1608,1661864000788758560),(1610,1108016365787816143),(1611,1139547607002906676),(1612,13577744987886713684072),(1613,1585329197751148561),(1614,111225344837133135849709616),(1615,1139500324043431977),(1616,11806425167262682431505),(1617,62871780364728738858016904),(1619,1157561458710020209),(1620,77682819079699906169593920),(1621,1139547060267761784),(1622,9445602261084499443874),(1623,12987016787982039916561),(1625,139099563647088),(1626,8855337967673156640840),(1628,72240955538811803695046806),(1629,2776769488004536845765352958543815024030490774),(1630,421991512071685276963499887030922564345911),(1631,9445602261083559813265),(1632,436896996771946521),(1634,633901773896662836523308433567),(1635,1008906378532282399),(1636,8855193845888011018268),(1639,127555631194287),(1640,981897982156275784),(1641,549700692145365843807275499662),(1643,16175169700),(1644,62569327476830355533693064),(1645,824253300681728150),(1648,9335097435377904943173),(1649,122105677222655503727239217),(1650,1265559328208117785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2600730,get4 s2600730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2600730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7142268a191941 0x1360538cd88073 0x82029cc2b07a1 0x160c4b740cb9882) (w 0x39664189ba81b7 0x12fc65584ed14a9 0x2b7c06240e783a6 0x8208ac0cb0042)) (q (w 0x39e08a80cb01ce 0x17f4271848300a5 0x23bc35d8be905f6 0x1a7c35188d511a2) (w 0x25b4423833905a6 0x13043cf80d500a7 0xaa429887e71492 0x2cdc08680e7118a))) (q (q (w 0x22f401084fd018a 0x4d4065881510fa 0x23dc4df40e7822a 0x32c073810d8f82) (w 0x247c33640e78fce 0xa2e385869284d7 0x8ba149c4c10041 0xeb421b85250156)) (q (w 0x2b400984511972 0x13b45fd823710fe 0x14e41cb89b514ea 0x14a056cc6303a6) (w 0x2b444885311492 0x2174154887d117a 0x181c46288150c16 0x4543f3802101ce)))) (q (q (q (w 0x32c149879f01aa 0x1f9c065810d018a 0x14e27380490043 0x8602987cf0041) (w 0x14e406852f1165 0x2b63578b931969 0x17fa062cc9f0f8d 0x13644cd83d317a6)) (q (w 0x32e38a88ef11a2 0x3561ed8409073d 0x39e407852f1171 0xdfa010c5c30041) (w 0xe84293410d876a 0x4562ea88d11336 0xa4e394896b0ac9 0x2552168c29516a9))) (q (q (w 0xb4e26c83cb079e 0x19fa18cc5dd1121 0x239a06dc25901b6 0x11cc509435581de) (w 0x1a7c5ce8634878b 0x13640e18a1b12de 0x10fc58084848797 0x28fc44b43cf8a0e)) (q (w 0x180c2ee43d1913e 0xf6e46288b307a7 0x102644486030631 0x122640a83d31019) (w 0x1774269c5f30a29 0x18cc39b45518726 0x25bc31485f904b2 0xaa40e184d906aa))))) (q (q (q (q (w 0x164a2aac05f00ae 0x23bc37a8873106a 0x192432386510d0e 0x25bc0a283330676) (w 0xaa42aac4d90aaa 0x15444328899113a 0x14dc2e680210bc2 0x15965d1857f0386)) (q (w 0x51432886f51411 0x223c2c9c1c300d6 0x27a45ed8a268c07 0x1552319c2a90386) (w 0x222c2aac2a90386 0x1784301863310c2 0x15965d1857f0aca 0x14dc2e6855107a1))) (q (q (w 0x14641d08aae87a3 0x8540fc86bd146a 0x5145138aeb0c9a 0x180e298806b0a6e) (w 0x225c31ac4c10f29 0x148c4f88cba8cab 0x90c074821503f2 0x192433781411452)) (q (w 0x14c403585370b9a 0xf542bd87d08cdf 0x9ac26784830c4a 0x193c35f814101d2) (w 0x9ae03582430cea 0x7e44f88a031919 0x14dc1ad826b0907 0x6a43dc87e90342)))) (q (q (q (w 0x6d43cc81bf0ea6 0x6fc24182e6837f 0x1ee43cc866f0d0e 0x14c429b883f0fd2) (w 0x6a40da86550342 0x120401082a90c06 0x10242f083db07a6 0x1734010856507a2)) (q (w 0x11c439141bf8a6e 0x9841d685e90c5a 0x17543fb87c50a42 0x14544cb8277136a) (w 0x1552135c5390726 0x15c4462826b0afe 0x22f429c83930a2a 0xd6e010889f10fa))) (q (q (w 0x211c1ad85931121 0xf4625d88b486b7 0x6fc010889f06b6 0x120450783cc837f) (w 0x130c5d2435b8386 0x111c1ad43cd8966 0x201c2f0857f1026 0x14dc2448551082e)) (q (w 0x6fc40a88090b9a 0x18cc41641bf8042 0xf4c41085e1104e 0x1ff42e685370aa2) (w 0x840df882f1046 0x1ddc26c8b1c837f 0xd6e2e6853707a6 0x1684382840991de)))))) (q (q (q (q (q (w 0xaa429884470afe 0x17843bb877d1746 0x14dc2a883d30ee2 0x1dfc3b287730b9a) (w 0x21420dfc021037e 0x278428343d38ec2 0x17b448189c8882f 0x155625d88268907)) (q (w 0xc2409f45659046 0x136c07a85070b27 0x189665f87428c07 0x180c5a187a700ce) (w 0x180e2408a0f0f8e 0x6ac0e086250f4d 0x203440384470c06 0x272425d88130a86))) (q (q (w 0x1ffc40086050bc2 0x180e01087c71012 0x2d0c312c4c713e5 0x216c035844709b2) (w 0xf4c2a88603109e 0x8429b84830b9a 0x6fc29b85e113c6 0x2d743b543d38b9a)) (q (w 0xf4e0df85cd07a6 0x16ac25983991641 0x14d42b8851504de 0x9be010889f118a) (w 0x10e41f083b30171 0x9c01589170a0e 0x9ac4cb88430afe 0x2d0a015c5390726)))) (q (q (q (w 0x1c82135c06b088e 0x75409883b3868e 0xac421851504ee 0x224429c8393132e) (w 0x12045d0875904d6 0x2054010889f0fee 0x9bc2c884d90efe 0x120e263879e84df)) (q (w 0x227c1378603836e 0x1c82137c77f0042 0x210c28a82770262 0xe4c4cb81d506d6) (w 0x9ac448802b0a72 0x1d64010889f0902 0x231440a8ca91742 0x2174423826f0c12))) (q (q (w 0x180c1e9877f037e 0xf4c3bf8021113e 0x4c625d889e8057 0x9ae45a81bf8042) (w 0xe0c0fc85670a35 0xf4c015826a84df 0x9ae56881448057 0x20621b5c06b0a66)) (q (w 0xe4c41043d38b8a 0x18b62e28a9b1046 0x206a319c36b0042 0x13641e7466f8b8a) (w 0x4fc02f80ef079f 0x234449982cf028a 0x1c7c38a871d0ca2 0xdac319852f0bb6))))) (q (q (q (q (w 0x3be0158b8f0056 0x343c284c70d95 0x1e22008c011000e 0x17143d442cf8b8a) (w 0x19d626387868c67 0x19f62ed852f0c59 0x19ba347c5c51045 0x14cc33e46938386)) (q (w 0x21d405d467d8bb6 0x65421c8163030a 0x212c26c80a709fe 0x4426484b70e9e) (w 0x20b20c2c021098e 0x3a40c246c38b8a 0x24cc0db81c10342 0xd34010867d0e3a))) (q (q (w 0x2f0401580ef0d26 0x8433e871511a2 0x6dc16741858056 0xb3c0c28632859f) (w 0x2e3c07781ab0056 0x3be01583d30056 0x3bc0c2c5c50ecd 0x338c1b240ef8056)) (q (w 0xaa167c25906c6 0x19f45c7402b8b8a 0x3bc01585648c67 0x29c0ce402b8042) (w 0x12c425f884a81df 0x1a4e29c89968cfb 0x29c0ce84270179 0x15e41cc851a8e0b)))) (q (q (q (w 0x15fc36f84848e43 0x13645bd8c4d0742 0x12cc26187228dbf 0x1cc636f802a8e53) (w 0xac39882391169 0x1d860bd86468e63 0xac3988049108d 0x2d7c21285288e63)) (q (w 0x8463a81308edf 0x2fc2398c02b0e62 0x130c00a47858c0a 0x45437447ab8966) (w 0x209c3e8c7a30f8b 0x1f9e33782250b8a 0x280a401c2a504b1 0x1f9c3984835841a))) (q (q (w 0x12ec31a47e78056 0xb461688c4c9087 0x1714439c4bb1045 0x1f9e3f387310042) (w 0x234e18e83250cfd 0x200e1b1880306cd 0x1f9a24ec4e30939 0x28aa3f3c02b0a76)) (q (w 0x13a44be43038606 0x1ea407a813f0c8e 0x2eac0d083c30b8a 0x1b7c41343c38c16) (w 0x30ba1e1c3c30b8a 0xd1c180897b009e 0x8945bd8c77106a 0x1f9c18183c28dbf))))))) (q (q (q (q (q (q (w 0x1cc401584810baa 0x200c129831a8607 0xc6e31482cf859e 0xc0e398830307a5) (w 0x17fc2bf8a5b0909 0x61618181848787 0x1da40c282390efd 0x209a015c02b0606)) (q (w 0x191c5db82191086 0x171440d833916ae 0x61601580fb0042 0x12ec181cbc1104d) (w 0xf4e07d871511a2 0x8401585c51046 0x161c25989308e63 0xe6430482c9174e))) (q (q (w 0x2b2c54d882d1902 0x208c39887e78bda 0x1cc60c280210b8a 0x1ea4181860b0cd1) (w 0x234409f8aab0342 0x3ec38f87150ca2 0x19a64fd84868607 0x18b425d882709b2)) (q (w 0x61407d83030bb6 0x171441080211046 0x2cba0c2c7310056 0xc0c410473181f6) (w 0x31cc39885c51036 0x1c5432885c50ffa 0x840c286330e3e 0x31d442e41858056)))) (q (q (q (w 0x17ec2bf861e8607 0x22d439b85cd0a8a 0x2cb45db83390d2e 0x9941b3461f81f6) (w 0x187a173c31f05ce 0x8640c280211086 0x3ec598802b01f6 0x13642cc461f8056)) (q (w 0x191c312813e8b33 0x214418188550b32 0x840c280fb0c3e 0x2fc409843038056) (w 0x4fa098c0210c16 0x227c07d86038c06 0x187e09888b50042 0x187c473c5990c8d))) (q (q (w 0xc0c3c28131116a 0x2eda098c02b030a 0x6fc45a83039662 0x2cc230fc0fb10ba) (w 0x153c44448f581f6 0x173440688f518e6 0x187c62080fb0606 0xc0e0c281310056)) (q (w 0x1af417e8bdb13b9 0x31cc323864d11aa 0x153c42748f581f6 0x200442a885b11ea) (w 0x17342f08c410606 0x4c40c2802b0c3e 0x22d447386028607 0x3ec010889f037e))))) (q (q (q (q (w 0x12220dfc02b030a 0x13f42e68c730a6e 0x180e1d08bb28913 0x85446881bf146a) (w 0x3ec32388d505fa 0x14dc18c461f8056 0x614015861f0912 0xc0c30285cd0262)) (q (w 0x19d218cc1bf147e 0x202407d813f036e 0x122640688e70042 0x14c41ea800319c1) (w 0x148c1d0842d077e 0x14dc2f08a3507b6 0x8545e083c10b9a 0x235446886bd05fa))) (q (q (w 0x31cc03586470c9a 0x61407d84810912 0xc640df802b0262 0x17342ef8806830b) (w 0x12265fe888887b7 0x1f745208a610f65 0x4fc0d5860517fa 0x3ec3b080fb0282)) (q (w 0x4c40c283db0912 0xc0c0df86050056 0x17143bf41318632 0x6fe09881858ece) (w 0x1ccc36d89f71469 0x1cdc34b8643042a 0x31043bb876b183a 0xae0158131037e)))) (q (q (q (w 0xc0e098835b037d 0x24cc2f086610ef9 0x2ff43b883030e6a 0x31043bb802b0c0a) (w 0x22d2015c131037e 0x6fe25d81318b8a 0xffc007801306f9 0xc6a181c39d0732)) (q (w 0x34406e813b00ae 0x4ee263879880af 0xc6601580d90976 0x42a1adc5c5113d) (w 0x89408a410b8386 0xf6e263878a8733 0x50a241c5c50905 0x191c02b82cf18da))) (q (q (w 0x15e06880dd0d3e 0xff2167c0d90905 0xb3c01544838386 0x177e2a083988913) (w 0x1226010848906b5 0x37407c81370635 0xdec242431b81a2 0x1641d288ce86f7)) (q (w 0x84167835a8c3f 0x233e356838c859f 0x1224439c02110e5 0x2b2c2238b7e91eb) (w 0x8942a387d09207 0x1c7449987a28fa3 0x20843e889178c66 0x1364010882d1206)))))) (q (q (q (q (q (w 0x1ba43d147d18386 0x843e889170bbe 0x23d4413882f1032 0x187a2efc4891036) (w 0x131c3c4461f81f2 0x13a462488268fa3 0x1b7a274c7cb09b2 0x209c48188210a8e)) (q (w 0x1f2c010882310e6 0x21cc41344e989d2 0x13a627481b711eb 0x240c24380f9079d) (w 0x21cc41384d9036e 0x1c5438e88d11266 0x33c06b84e90c66 0x20bc40c802b0042))) (q (q (w 0x1f44244882d0bbe 0xf3e24480211046 0x1f2c41185410dbd 0x6dc28144e98042) (w 0x209c3e8854189b2 0x18cc38e893310e6 0x20642ef83cf09d2 0x84244882f1046)) (q (w 0x13a607d8bc0879f 0x15522efcb2f0e29 0xbec34a89bd09d2 0xce4010882301f6) (w 0xf3c01582cf1036 0x2c60fd80b0859f 0x176a36fc5990e29 0x209c26c86df0cd2)))) (q (q (q (w 0x19a607d882d10e6 0x1b7e41187e70c59 0x1b7c38a859911e9 0x19a601086690b22) (w 0x208c33483d30c65 0xf3c1678489105e 0xe643cc42cf8042 0x1e644f98a150f16)) (q (w 0xac06c87e3098e 0xe6616787850a8a 0x841cc82391075 0x1aa418d4399859e) (w 0x2c1c28383790dea 0x4dc09c84d9088e 0x136425641378a62 0x42c263878c86f3))) (q (q (w 0xac1bc84d901b2 0xb3c5358319059e 0x8406c86548217 0x4de09b817a8633) (w 0x96433881fb0475 0xc6c31483cb0d46 0x8540bd80f90272 0x4dc4428543022a)) (q (w 0xaa418c81c300ae 0x219441d80d101ba 0x8444e88091132 0x17345ae885080af) (w 0x15c2f082ce81a3 0xb3c010810b01a2 0x198202bc3990056 0x70c50040dd8dd2))))) (q (q (q (q (w 0x4de26c8a5f0b4e 0x225a09cc4c70f25 0x42c01082cf1882 0x7ec5dd80d083f7) (w 0x42c02b80fb059e 0x111c4c040578042 0x14c462340d189b2 0x843e888228217)) (q (w 0xc9418e80da83f7 0x28a218cc8030552 0xc043a282150556 0x206c302834d197e) (w 0x1ea448d87fd0632 0x3a407a80f90472 0x1ba4354867702f6 0x20a422385070dea))) (q (q (w 0x6dc26c87cb103a 0x5ee620882703f6 0x36c24380f91235 0x1ba4192831d11a2) (w 0x206c1548503152e 0x17742ac86050ffa 0x6dc0bd88210a86 0x207441485cd03f6)) (q (w 0x36e620882709b2 0x206c2cc86e9026d 0x20842a185dd0c0a 0x3ec0fd81b701a2) (w 0x209c2e680db1032 0xb3c0158c971882 0x324058402b80ae 0xdc036405785e6)))) (q (q (q (w 0x213201bc0c90ffe 0x121a058cacb16ce 0x15b440f40db89c6 0x230c22185a30b42) (w 0x2b6c31140f98d8e 0x5ee0158184826f 0xce426c88d518a5 0x1ddc20480dc830b)) (q (w 0x5ec015877d1882 0x7ec2a7877083f7 0x1784015817b0b9a 0xaa449e417b82f6) (w 0x171446241fb888e 0x6fe0df85548473 0x21fa167c3451791 0x42455c43198b8a))) (q (q (w 0x4c609888268637 0x4ea1bcc68115ed 0x17345ae88550642 0x235429b8cbc8733) (w 0xd84083869f0f72 0x2f3c41f833904d2 0x203415484810732 0x17345ae88550092)) (q (w 0x2f42134c5e11166 0x148c444857f0a62 0x73c3a985370aa2 0x23b432187b9042a) (w 0x1a7c35288d50e16 0x2f3c41f833906ca 0x203415482690342 0x209c45988550092)))))))) (q (q (q (q (q (q (q (w 0x17342f08b5d0976 0x208a024c17b037e 0x3104010804906b6 0x1260108049112e) (w 0x14520dfc53907c5 0x9a62b883930a96 0x16ba1adc5b50bc9 0xb241b74399884e)) (q (w 0x65421984f88797 0x74453243cf8332 0x6544c9819c87a7 0x2752204c0a50e0a) (w 0x80c174448981f6 0x12b610782ee8407 0x331448485bb0405 0x1d02101c2c90796))) (q (q (w 0x19c44843cb91aa 0x27941eb44f98eb2 0x162c29a85aa8a87 0xbbc10787e904c2) (w 0x16ec2f384c3175e 0x1fa453886e1124e 0x116c3a9454f8ae2 0x154614c82a70b5e)) (q (w 0x155625984c3175d 0x31dc159837704c1 0xace2a685710bd2 0x14a21bbc1b31779) (w 0x15662c6822b0776 0x158a2b6ca5105f5 0xffc1c045638532 0x149446886028b43)))) (q (q (q (w 0x235c0a182150c8e 0x78c53245ab81f6 0x177615c80248b6b 0x234c5f245e184ae) (w 0xa6e14d83648bcb 0x922f2c5e5066a 0x13645854603814e 0x107c37e83a68c0b)) (q (w 0x17fc17c899b050a 0x13645e083390212 0xa1646a88d111de 0x1c542ed82351351) (w 0x136419c8943050a 0xa6e19d829a850b 0x14ac5ac86e117ed 0x140c37687170bb6))) (q (q (w 0x2e3a1d3c7c70ae2 0x69c3b287a70dba 0x1e1c26c83a7036e 0xe9e3e38801098e) (w 0x7cc20fc2ef0f95 0x17e42bf85af0dc2 0x19562b88a710b76 0x249c2dd84ad04c1)) (q (w 0x1eb405385e114e2 0x1b340dd81a70e8e 0x19543e9881b0f1a 0x13fc0d084390b8a) (w 0x131c25984c30a06 0x1c5438e88ef1266 0x3342256c4d90bb6 0x130c64386e1186e))))) (q (q (q (q (w 0x14cc20780c50966 0x15c41d384ad0a56 0x103e5a48502874f 0x14ac4fe83a10a41) (w 0x1bb42bf87170bb6 0x12b626c850316b2 0x29c10785e104c1 0x1e0c57982ef08b6)) (q (w 0x7143c480110f56 0x12b40d081b1037a 0x29c449385b30b76 0xe9c26384c30b8a) (w 0x4c2008c0210bda 0x4c600885d90a9e 0x14cc2d484531111 0xe9e40685870a56))) (q (q (w 0xce441f81210615 0x116c2ee4121865e 0xd940d081b90ea6 0x1ee410a80ab0242) (w 0x23bc2a88a25047a 0x1c542c586a90cee 0x83c2ed82610e3e 0x209c17781f90422)) (q (w 0x15543cc83a70b8a 0x16cc2dd84c70986 0x4c442a8a71124e 0x15c400887e9101a) (w 0x4860db88e48023 0x4c63be89d30e71 0xc2e3ae81bb0e71 0xe9e042896107bd)))) (q (q (q (w 0x19d22a7c4c70f39 0x26740a54551837a 0x19843c9875d010a 0xf7a2c5c4c715e6) (w 0xe4c1d345a9810a 0x213c3e68bfa874f 0x178662b82ea8bbb 0x30fc4e98019006d)) (q (w 0x234449981430242 0x1c5438e86970ca2 0x3ec17984d90e3e 0x1cd42ca89828033) (w 0x642ed8487137a 0x1364409890301f6 0x17142f087fc8033 0x240c40380378726))) (q (q (w 0x17822cac4d91026 0x176c41680ad0726 0x1b422f0cb0b0b8a 0x13642f04655845a) (w 0x442ca8c5b0022 0x131c57f459589b2 0x17860d08837111a 0x17143df86dd1059)) (q (w 0x13642f08845059e 0x6dc2a745e18fe6 0xf7a2f0c5e10efa 0x26c43fe466993ee) (w 0x23bc40846718f8e 0x19c429785db0e2a 0x17840d084d90b8a 0x1f2a2cac5950022)))))) (q (q (q (q (q (w 0x17743d642c38586 0x11340d385dd8e8e 0x131c27f86610f1a 0x1c74499850311a2) (w 0x136429785db0e2a 0x1896312876a8bc3 0x1c7449985030bc2 0x216c29784d90bb6)) (q (w 0x165600885951002 0x1b422f0c53307f9 0xb543c7894f0e92 0x6f42a74671905a) (w 0x201c21c83a68dbf 0x176a1d3c9030a0e 0x165436f86058c0a 0x171433846fd8022))) (q (q (w 0x284432a87c48ce3 0x5ec1cb85f10f46 0x21142ea86710efa 0x1b7c1c98515050a) (w 0x1bf429580ad0a66 0x17c62ca80111026 0x14822a8c5510c09 0x2d643ff857f0baa)) (q (w 0x140c1d686e9030a 0x332232ac4d9079a 0x2b432a81bd098e 0x316a32ac5510a56) (w 0x6f42c5467189b2 0x32bc33881a10386 0x1c5438e88d11266 0x136432a852f0bb6)))) (q (q (q (w 0x442f685950be2 0x75451081428b17 0x156437945958342 0x2c5447b87b88be3) (w 0x28b232ac7e90dba 0xe8429485250b6e 0x3ec17e848b042a 0x122c2fb8b568917)) (q (w 0x1a5c2b3859f0afe 0x1c2c38a88d10e3e 0x1d4a245c5db0e36 0x9840328373056a) (w 0x7e410782431212 0x17d42dd85e905de 0x2aac3dc85950916 0x19dc32887e901f6))) (q (q (w 0x176c38a88d10e3e 0x209c58a86550eee 0xcbc17d459f90aa 0x2aac3dc859506e6) (w 0x1c7c328869701f6 0x1ddc2ed871511a2 0x83c65645958caa 0xa642ca883f11f2)) (q (w 0x1fa42e288270b3e 0x444598053101a 0x16a22cac58b10aa 0x110c4448393075a) (w 0x5d43a9849d12b2 0xd94192831d0372 0x1c7c38b86a906c2 0x10e420c88af10da))))) (q (q (q (q (w 0xaa44718b2b0bb6 0xce424587770e12 0x122e58a85670552 0x218c055810f0339) (w 0x1ee426783f50ea6 0x15640d081b900aa 0xd941218a251282 0x1c54354867711de)) (q (w 0x176c19c87e90e3e 0x1ddc0da819e8b3f 0x26c58a83390b3e 0x7e4107821104c2) (w 0x16cc2dd85e905de 0x130c2aa848b0bea 0x1fa40b885c5104e 0x22cc2ca82a900a6))) (q (q (w 0x4ec2c5880d0022 0xa9419840118b16 0x4da029c36706c6 0x13fa09bc48701fe) (w 0x17c4e2419f888a 0xbbe3de88b8854b 0x121c2c285610e05 0x23bc14d82a50bf2)) (q (w 0x1ba4354865111a2 0x70c26c85410dea 0x107420d8636888b 0xd5a245c4d90a0e) (w 0x122c37488d111de 0xa841b3435789b2 0x25b40bd448b864a 0xe9c3b280190ffe)))) (q (q (q (w 0x234449989d30e86 0x283c2ed87150e3a 0x200430488130902 0x134a00cc4fd0022) (w 0x201c1c980190a56 0x204c2408a0f1206 0x13f400888010c12 0xa1c2c240198cea)) (q (w 0xf45cb42878bf2 0x20821d3c485090e 0x25b441c45418b8a 0x1dc40bd80fb0ac3) (w 0x2b41c984d28b17 0x306c42744d38a56 0x134c2cac6090ae2 0x64302852b0a66))) (q (q (w 0x108a00cc4fd0022 0x186438e459f85ae 0x200430488130bb6 0x167a30cc4fd0022) (w 0x20b42fe82eb065e 0x69c3ab87bf0b8a 0x176c38a88ef0376 0x18242a786090fe6)) (q (w 0x1c74499825c8b3f 0x9bc12146378bb6 0xaac0348a7f0b46 0x6431b859e84df) (w 0x167e26c84fd0022 0x1afc0d0898507b1 0x32a31bc5db0e3a 0x85408a883305ea))))))) (q (q (q (q (q (q (w 0xe0c31b83c9047e 0x14d466b851503f2 0x19dc242848701d2 0x176c38a88d10e3e) (w 0x6442d857110b6 0x1764653859f0c32 0x13642cf84fd0022 0x1c7449984fe822b)) (q (w 0x4542cf86248c33 0x182440941158032 0x2140a9459f9002 0x18240d081bb0eae) (w 0x1896304888f0a9e 0x1894427826910b5 0x45400c84fd0022 0xcbc0aa83ce8c4b))) (q (q (w 0xe9c24d887b093a 0x13f424084ff087e 0x55624380e915ae 0x234438b81a10f66) (w 0x67c38a88ef034e 0xe9e2ed871d1266 0x55421c85a90e79 0xe4c24283a109fe)) (q (w 0x1c5c0d0819f074e 0x189438e893311de 0x176c38a88d1022a 0x136400c81a70376) (w 0x21422a86688033 0x17b42638af30f56 0x13fa042c39311a2 0x24cc09c8085089a)))) (q (q (q (w 0x176c38a86250e3a 0x6626c81150032 0x234426c858b090d 0x17cc29c8514810b) (w 0x4408a80850726 0x176c38a801909fa 0x4430484d28033 0x165442d408589fa)) (q (w 0x214400852f0a66 0x13f400880190a56 0x2160fc8cd68033 0x102208ac5510031) (w 0x18642ed41558572 0xf240428242833f 0x19dc56c8afd090a 0x23bc56b88d10e3e))) (q (q (w 0x110434c85db0e2a 0x643b6819f0876 0x23bc56b8571022a 0x8f20cfc5db0e2a) (w 0x1c0c335821d010a 0x250419d835d0b0a 0x1c7c33b85fd0bf2 0xf41f4857111de)) (q (w 0x1c544688485090e 0x64302819f0bb6 0x18140de8139022a 0x176430d82690032) (w 0x641ac84fd0022 0x13f400885d9194e 0xf626c801906b2 0x1e9c2e2899f06a1))))) (q (q (q (q (w 0x1ffc2558cda810b 0x1c5c3198c4b030a 0x140c01086e90dda 0x14ac28a839d010a) (w 0x6f42b8803d018a 0x2082042c0190f0e 0x171414280c58ac2 0x164400c82690a66)) (q (w 0x1e4a08ac03d010a 0x14cc08a81bd1836 0xf42958019010a 0x4426984c70ae2) (w 0x12b2042c03d09fa 0x23a407d87ff0baa 0x201a08ac1c305a6 0x643b281151836))) (q (q (w 0x15c4042803d0a56 0x1e4c1ab8444822b 0x14ac60d88610ee2 0x6408a82290a66) (w 0x15c42c88085007a 0x442ec861b098e 0x136400c835909fa 0x660c887a88023)) (q (w 0x14c469833513d5 0x6ec2ee403d8d32 0x1c5446881bd034e 0x171400c40538bb6) (w 0x16446598b170c12 0x4458b866f0022 0x6662a81a7037a 0xb1c041853b05d9)))) (q (q (q (w 0x1ea43e58745010b 0x69c00887cf0b8a 0x216a08acc550376 0x6f400c811504ba) (w 0x176c38e893318aa 0x17143e787d08033 0xf9a00cc0110032 0x1f3c2a041158aa6)) (q (w 0x67e00880190323 0x4561c980890229 0x24cc2838439033e 0x67e00885db0e3a) (w 0x1d3410ec2c7168d 0x14c27f8439022a 0x440cf81a10376 0x176c38e89330e2a))) (q (q (w 0x10e408a40538032 0x14c26384ff0f26 0x176c38e89330022 0x157c33240198032) (w 0x2af401e40538aba 0x6626c8018822b 0x80a0cfc4551945 0x75410e42038c12)) (q (w 0x17143b382030262 0x1c5438e875f1266 0x1dac00885db059e 0x4c600c84d90ec6) (w 0x80e07d826d0bb5 0x87418541318262 0x442ed8715098e 0x13643b581310342)))))) (q (q (q (q (q (w 0x4c626c86310032 0x176c38a88ef1839 0x154c64241318262 0x25ec07488ea843b) (w 0xb5400883f3044a 0x17143b381310ed2 0x5ea136c4d90032 0x4c41ed40198032)) (q (w 0x4c61368605036e 0x66098896d0031 0x12cc15984c31261 0x15c45388c810a2a) (w 0xb240fa86090a56 0x1b0c00880190a56 0xe4c08683e28263 0x43641a8089129e))) (q (q (w 0x14b4008852b0322 0x4c429689750032 0x5ec00c852b0022 0x14b4086884e8263) (w 0x19ba0c8c7d30a56 0x4d401541318262 0x7cc08641318262 0x14b441041f58d26)) (q (w 0x4363e5882d021a 0x141c36d83c71335 0x6144a086e90e66 0x171440c84d90c5a) (w 0x6429580210b22 0x171408641318262 0x14ac008817b0262 0x2c5c008410d8032)))) (q (q (q (w 0xf2c38a4131821a 0x6460c8885a830b 0x9b642d87f3005d 0x14b442787dd005d) (w 0xbe105869304da 0x4c408680190022 0x1fb43a58c8484db 0x30ec64242858efa)) (q (w 0xa1429687710fda 0x1a4c63f82858a56 0x14ac008820b106a 0xe4c41c42b38032) (w 0xacc42283130a5a 0x44086813104da 0x18241ba410d8032 0x2c5c0d0866f0592))) (q (q (w 0x1f42098c011021a 0x43409881bd0b8a 0x1efa098c011162e 0x9b63f98757010a) (w 0x1f743a680850f65 0x69c0dd826d0a5a 0x1e4c296879c810b 0x644042826d898e)) (q (w 0x44017817b03ea 0x4c408680190a56 0x14ac0fa826c805f 0x4c4086802f037a) (w 0xa12042c0110032 0x5ec10588350d26 0x4c401781c3010a 0x642958011021a))))) (q (q (q (q (w 0x1454149817a805f 0x15c441a8b171966 0x14ac00884810b22 0x5ea042c02f0032) (w 0x43634981f50416 0xfcc0bd82d112c5 0x10b408683bf009e 0xbc0428c4d16f6)) (q (w 0x120400880190a56 0x6648d88d28023 0xbe1f3804707b9 0x21607a81a30285) (w 0x66a086c2ab0ab5 0xcbc29484350862 0xbf417d816d042a 0x4c62db82d905ae))) (q (q (w 0x14842918051077d 0x7d600880488323 0x18a2136c7310e29 0x176a142c91b1226) (w 0x17c4130429384da 0xb6416b820f0422 0x1fa4175894705e2 0x4600881f50aaa)) (q (w 0x420fac39d0a35 0x8440fa40118976 0x176c154862e83eb 0x1804304885c8567) (w 0xabc31386828573 0xb461998958859f 0x211a169c7610285 0xce44df42ed8b32)))) (q (q (q (w 0xb4e03582d28617 0x39c29687c91115 0x151c29340e79172 0x111c02943138762) (w 0x11bc24740539172 0xcee2e088c0866b 0x232c1a8c5c51051 0xd421abc11f0bae)) (q (w 0xd762eb830705aa 0x11d43598a810011 0x222c49c87db136a 0x175c295853301ce) (w 0x8b440785db023e 0x1ccc38b835d044a 0x157c1ab832f0bf6 0x22f4420833b023e))) (q (q (w 0x170c44c40e794ba 0xd762c3852086af 0x304416a8a870d65 0x171c2e488991052) (w 0x230419d88bd17d6 0x25b419188288677 0xf1e2e088bc874f 0xcee420833b1149)) (q (w 0xcec1abc4bb06ad 0xf3e61a88bc8793 0xcee452833b0792 0x7fa1abc357079d) (w 0x17fc39b86a9074e 0x157c3088857067a 0x1de41ab88c112ba 0x1eec1ab88c1078e))))))))) (q (q (q (q (q (q (q (q (w 0x39c19d84cf09e2 0xd420ffc841114a 0x2bea19dc84112da 0x4ac26787bb0356) (w 0x11bc24a848f01d2 0x172c44c43518bae 0x203c035835106af 0xd4645e87f11052)) (q (w 0x1eec095827906ad 0x9e641484cf09c2 0x9e613c855f16b1 0x4ac1a6851f0601) (w 0x6ac0e187bb10ae 0x22f4445835104f2 0x25b419d88bd1826 0x39c3bc81ff115e))) (q (q (w 0x2c22073c841114a 0x71428341ff8a62 0x1484028822e84f3 0x4442940518a46) (w 0x2d041eb433b90a2 0x1c7432886bf0286 0x1cc434f43518e3e 0x208c010882486af)) (q (w 0x1d3c0338884874f 0x4401086ca878f 0x842e8889e8793 0x12ec27e85650b8a) (w 0xeac24743cf92da 0x1a3c4ad889e87b7 0x25b4305889507d3 0x21fa1e7c4bb079e)))) (q (q (q (w 0x10b42d743f38b86 0x11162e1877e8813 0xf3c010896d13fd 0xf6e27783da890b) (w 0x182c4ad896d09cd 0x2dc2242c485079e 0x2a74195449b89de 0x4c0048b4b06fa)) (q (w 0x170c24244ab801e 0x14bc44e43cf879e 0x2c0c010884a890b 0x134e2e18846895b) (w 0xfa2273c5c3105d 0x139c2e583e98c16 0x12ec305895b07d2 0x147e2778bee87d3))) (q (q (w 0x2dda2a0c5c31955 0x79c1f482e30586 0x151e2e5889e87d3 0x212a2a8c21514f1) (w 0x4ba2aac4bb0b86 0x12c42aa455b89e2 0x123c2ad84948aab 0xfd42aa87230b9e)) (q (w 0x12c454e83e9079e 0x156e2e1868e8aab 0xf7c1f2850f0be9 0x13bc0b585618086) (w 0x2a742aa8aed001e 0x4ba0b5c60b0962 0xffc24d849703ae 0x13bc2b0400d801a))))) (q (q (q (q (w 0x16e41c08aed001e 0xf3c0068a9d02d6 0x12fc30584b107d2 0x12c40098009001b) (w 0x1556001812e82d7 0x124424a84a509f5 0x13742c085fe894b 0x37c54481448ac3)) (q (w 0x1bac49286f50ca2 0x161619c8c028acb 0x162e2e685370a41 0x280a0b2c5e902c9) (w 0x49406645958422 0xbe2066c47705ba 0x16f424745a984fe 0xe0424745d18b6e))) (q (q (w 0x2c5c36245dd86fe 0x1bfc29986d10d9e 0x17142ed8acb0b82 0x18162e086ce8be3) (w 0x20ea308c5c30d95 0xcea30cc83d0042 0x112c13746258b86 0x1a0437c856e84df)) (q (w 0x18b61908a0c8adf 0x90a317c3231419 0xd7e153806906be 0x18c60108011112d) (w 0xe9e4128011074d 0x335a319ca5d0fed 0xce437246378ae2 0x19960d883fc8cab)))) (q (q (q (w 0x7cc0fb85c5083d 0x15e428d41f78c66 0x18ce0dd8b68883f 0x19a627f84cf091d) (w 0x1672337c4cf16c5 0x3244584467198c2 0x1a3e59982588ceb 0x17ea359c5c110fd)) (q (w 0x75c52b46c3867e 0x1b7e2e7848e8dbb 0xbfc375c57f17ad 0x3a409586e50bf6) (w 0x7dc1c0837f0932 0x170c61a87228df3 0x1b2c1f783f507f6 0x1aca37ec1f70976))) (q (q (w 0x7dc1c0837f0dbe 0x1aca382c6fd0d9e 0x308c39b47098b9e 0x3a408f86e51282) (w 0x6a45698709092a 0x1c1426784f10f4a 0xdfc1fd86fd0d9e 0x7dc1c083ef07ea)) (q (w 0xe041bf84948e0b 0x131c308470983ee 0x173c43f85c10d9e 0x2b4c00a87b10e12) (w 0x2ebc0e181b1037a 0xfbc1fa83fb0e0a 0x195200ac48103ee 0x9141f146558bae)))))) (q (q (q (q (q (w 0x334436289970626 0x176c565852b0a5e 0xfd41bf837d07f6 0x162a189c1f707de) (w 0xdfc154896f0afe 0x2f7436243e383ee 0xcf436f84cf07c6 0x7dc1c0837f0f4a)) (q (w 0x12521f1c5cf002a 0xdfc1f1858b8256 0xf8e2e781f70702 0xdfc4b786eb131d) (w 0xce41b2869f03ee 0x1c1626785dc8dd7 0x540fb82a90dd6 0x1bae1f186e50b9e))) (q (q (w 0x1c12348c69105f5 0x1cf62e7870583ee 0x17fc2bf85450a41 0x1a422a2c1f706fe) (w 0x1ccc2e7849501d2 0x1bac362873d0a8a 0x173c1f186e50672 0xf8e0fb838106fe)) (q (w 0xf8c43f83130c21 0x28045d743138ba6 0x151626784f10bfe 0x1e942a285d30931) (w 0xd9417d80e901e6 0x1aa434b88ef1266 0xc4c38f87150e3a 0xfd41bf83fb0672)))) (q (q (q (w 0x540fb838107de 0x17fc2bf8c3c8627 0x31422a2c1f706fe 0x151439987171596) (w 0xdfc4a182a90d8a 0x175c382454583ee 0x1c222ffc3130dca 0x151419e87a50256)) (q (w 0xf8c43f80150bfe 0xc4e18986e50bae 0x1b1404181e502a5 0xd9415682a90e26) (w 0x13ec3728b2f0d3e 0x12540748119023e 0x2b4c00a838106fe 0xfec1fa83ef0626))) (q (q (w 0x177200ac5d303ee 0x560fb80150ba6 0x195419e87b10929 0xfec1898ad3002a) (w 0xe041f783f506fe 0x1b9200ac48103ee 0x120408f87b1068a 0xe041bf8be2823f)) (q (w 0x18a208fc11f03ee 0x1842156c0d301be 0xdfc5d784f1066a 0x7dc1f783fb07ea) (w 0xc4e1a287a50ba6 0x7dc1c0837f0cd1 0x1c7422389330ba6 0xcd643f86c90be2))))) (q (q (q (q (w 0x1b2c070896d0dfd 0x13c43d243e388fe 0xdac074818d0932 0xc4c37283e30282) (w 0x1c7c3288335175e 0x21fc362806b0be2 0x14e429b853b0d92 0xfd41c0837f06fa)) (q (w 0x1b9c0fb83ef07f6 0x163a08fc5d3023e 0x63629385210522 0x174c2c8837f023e) (w 0x13ea08fc1f707ea 0xe041bf85dd0b16 0xfd400a86cd146e 0x174c0fb83fb07de))) (q (q (w 0xc4e3c885fc802b 0x1b7c267849501d2 0x47c0fb838106fe 0x5600a86e50b9e) (w 0xcd61b8896906e9 0x1bf436780150d65 0x1be42958ac087c7 0x15fc3d285d30a42)) (q (w 0x17f42fd84cf09c2 0xf8c5d7811f06fe 0xfd41f7801510fe 0x63208fc1f707f6) (w 0xfd41bf85910a56 0x47a1f1c5d303ee 0x21fc2ed871511de 0x181200ac3e3002a)))) (q (q (q (w 0x14dc0c6411f8792 0xfd41bf85910b9a 0x47c58143c983ee 0xfec1f783f5002a) (w 0x561e4887f03ee 0x47e27981d30151 0x30221e4c4ef1811 0x171c46443e389d6)) (q (w 0x13ce29888c489d7 0x1b8a27dc5c10f01 0x17ba29bc07b00de 0xbc22a2c6a10e4e) (w 0x71450f458b97c2 0x173e38682428b9b 0x162a1aec3b706b9 0xbf22f8c5e30b7a))) (q (q (w 0x183c5cc45ff96b6 0x128e27a84a28c0b 0x184615485310ce9 0x125424f842b0605) (w 0x19562e9846f10f2 0x174c2908431091d 0x10b421884908cd3 0x16401d8142885b)) (q (w 0x133c03583508077 0x1a4657a8b508ceb 0x1b162e983b71471 0x11fa0adc5eb02b5) (w 0x1cc1f0447388e6 0x1852364c469076a 0xdb41b882d7056e 0xc9c0dc83668dbf))))))) (q (q (q (q (q (q (w 0x1b9e27a83028dcb 0x3012195c3b10655 0x44c24a46eb835a 0x2a741d580088df3) (w 0x109c2058af88dfb 0xc245034705893e 0x151437247098a0e 0x47408986fe8a8b)) (q (w 0x1c36586869e8dcb 0x1c4e22489ed12e5 0x21e409481230bb9 0x1c9e0d18ab28bbb) (w 0x29fa399c5c11061 0x1b9a280c5010db2 0x297441746d989ee 0x14c415185a28dcf))) (q (q (w 0xe9e1d387328b47 0x16fa39ec4b915f1 0x11fc2508655018e 0xd72063c5d308de) (w 0x15cc4e0435d8ba6 0x2be42b9c3030943 0x20d437f80c706ba 0x14b43fe882d184a)) (q (w 0x14ac3e588210a66 0xec438283dc8cab 0x164c28447058da6 0x19541c987048b27) (w 0x2a6c39946558a56 0x1b14257873c8e0b 0x14063473388de 0x163c12d82e08e7b)))) (q (q (q (w 0x129c294853d0b7e 0x11bc5278c09077a 0x263437f425b8ba6 0x11bc3e5873d04b6) (w 0x96c6008af884b7 0x6ac384425b88de 0x1b92170c7fd0ece 0x208422382e1131a)) (q (w 0x13dc29d85390f52 0x3a42478669099e 0x209c12d8bf3076e 0x20b42e9846f0e66) (w 0xb86270890284b7 0x164406383030e09 0x309441a86ff06ba 0x129e3e5825b0a6a))) (q (q (w 0x11bc063830308fd 0x2a7c2e088fe818f 0x129c12d85350b22 0x145439e83028a7b) (w 0xd743e5853d0aea 0x1c1229ec25b0a6a 0xa0433d46698b22 0x206436186ab04ca)) (q (w 0x15fc1d48241047e 0x148420d8215045a 0x1ac1ea8c4714fa 0x1bfc4108033077a) (w 0x19a41c1839d0726 0x1c7433b88ef0d7e 0x20a42ed871f0e2a 0x14f429a85d30902))))) (q (q (q (q (w 0x195412d84a70ffa 0x31c5a283fa845b 0x1f2c1ce83030dca 0x1d9c51185d308de) (w 0x96c29a835d045a 0x4ac2eb8498818f 0x96e1ce8a22845b 0x1412132c5751381)) (q (w 0x182437043fb889a 0x13840d585068837 0x14e41488526894f 0xa462c785d30762) (w 0xfc2282c0811705 0x14d41ae43f187da 0xa1e14385fc86bb 0x149e26e843b09fd))) (q (q (w 0x2f8a29ec3451231 0x4941834575877a 0x191232ac5d705ba 0x69c334c4e1068a) (w 0xe8426789a48dc3 0xb92249c4950926 0x31c37344958892 0x155e2708556818f)) (q (w 0x176a372c3390905 0x7045de45df8bbe 0x1bfe59a85028dcf 0x97a0b3c1671541) (w 0xa542c747058672 0xb4209839e852b 0xe7e2e088a0805b 0x2322209c5330bb5)))) (q (q (q (w 0x170453d47338b86 0x1d0e2e088ac8e83 0x1d1628c8a0306f9 0x844368c0150da1) (w 0x2f6420947458e8a 0x20123a3c06b0a66 0x231a3a4c5d5077a 0x170c462474b8b82)) (q (w 0x241cd841e8eaf 0x281454c439b8422 0x170440b441f80d6 0x1a2e34583468ec3) (w 0x20223b1c5c31139 0x170c42847678b86 0x1fbc0d48a048ed3 0x1dcc01087748353))) (q (q (w 0x1e2610788a68f0b 0x22423c8c3030a29 0x13ce056881509e6 0x22aa3d1c5c91191) (w 0x25a23d2c89f0042 0xe4c13247a985b6 0xa6434e86f084cb 0xd5c42181b51296)) (q (w 0x4d40bd80210022 0x1f8464386f086af 0x8409a817b0c0e 0xd5c428469d8022) (w 0xd5e00880210d3a 0x1e6a28fc1e90a3d 0x18da34ec1d70c16 0x1bc62b889c1134e)))))) (q (q (q (q (q (w 0x84417582d90029 0x152c28b401585e2 0x12e4391479b8ae2 0x58c0cd47ab895e) (w 0x19f625d867c8f5b 0xf8a0b2c34902c9 0x14fc36443e388ea 0x14fe23b86f888eb)) (q (w 0x15ba364c609190d 0x174c2ee455d8aba 0x46e08d87d48adf 0x294a1bcc55f06f1) (w 0xffc25545dd8c26 0x4de1bd81368957 0x15121bdc3430b51 0x7043894545864e))) (q (q (w 0x3e629880f88b53 0x452098c3f70261 0x14bc46346f9837a 0xe442504713902e) (w 0x148c14480508943 0x14b446340518b5a 0x2436842899126 0x224c29988168a47)) (q (w 0x28ec1c884aa8b5b 0xcae2c8832b06ba 0x49a255c4e10a79 0x14f60a2814301ee) (w 0x1643158127164d 0xbea02cc53d00c2 0x3540284127861a 0x174c29082110416)))) (q (q (q (w 0x14629a89c119ae 0x301206ac5490c19 0x44404430d8372 0x1a3417f453d902e) (w 0x25b4424460d9452 0x1a36032875a8c57 0x9223d8c5c51061 0x1eee10589571292)) (q (w 0x1c123dec7ed191d 0x74c0a947c58d52 0xbc410888308f93 0x297439947cb85c6) (w 0x11a43468b428e67 0x20434d468d8872 0x1a6e0448c4e8103 0x1402088c1111315))) (q (q (w 0x1dc44985ad172a 0x2a5423f86cf0706 0x136c17585bd05b2 0x78c0e8875b0f86) (w 0x22840a6814f0342 0x2fd445b88170e66 0x251c2f845018f9e 0x228428088c905d6)) (q (w 0x51c64545018e66 0x14040e887c309b6 0x22820a3c1e7116e 0x51c2f8c73318b2) (w 0x2a542de8a4c828f 0x44442447cd93b2 0x1f4652e88c88223 0x1d6c5ca81c505c9))))) (q (q (q (q (w 0xcf433241c58b5a 0x1bc4af86ce8ccb 0x7163de885f038a 0x1ef603d806f0d9d) (w 0x11d403e894f0d9d 0x11d638985ad0726 0x6dc26c89150919 0x25b442484b50f42)) (q (w 0x11d41f3448d8742 0x16b4234852b0726 0x2a3a234ca6d0e26 0x114c5bc847588e2) (w 0xe4c4a7808107ce 0x36434647d38942 0x20c425a87a109b2 0x119c45b86930422))) (q (q (w 0x2284250845316f2 0x239c244468d8e66 0x84c4b688490913 0x119c45b81c10d1a) (w 0x11a43ad82650d26 0x1ccc45087d30f02 0x14ac38985ad102e 0x17ac23885be8427)) (q (w 0x2a041308b7905b6 0x9943fd85d512a2 0x12243ad42658942 0x21243e9878108d2) (w 0x205c39988a104ca 0xb6e29587130b5a 0x22dc2578b2916f1 0xe4c250821305b6)))) (q (q (q (w 0x1c4c29587331142 0x99434842138b5a 0x29b42e983b117aa 0x84c456852b05b7) (w 0x156a109c5ad0e26 0x17fa132c96d04ca 0x114c10a83e100aa 0x80c45b43e18e5e)) (q (w 0xf845bc84af0407 0x12840fc878101f6 0x228434983930fa6 0x212416d88ad0e66) (w 0x996109881704ca 0x12bc45b848d0f61 0x1f4c250878116f2 0xeb445687331142))) (q (q (w 0x26b2132c2650762 0x22841c98515082a 0x140a16dc2650e66 0x1b3a1d6c62309a2) (w 0x176a1f0c11d0226 0xc320c2c213030a 0x1f340a6446992ee 0x122645b81d30f92)) (q (w 0x2f2c456846f0d89 0x217c3ad833d0dd6 0x205c2f881e703ca 0x22dc25784b916f2) (w 0x12263e784890f86 0x2060a7894f0101 0x1aa43de825f0eb5 0x16b42ed871f12be)))))))) (q (q (q (q (q (q (q (w 0x123619b88170912 0x97c3ad895f0f79 0x11bc2c5425f8912 0x1a7c1e588ad0dae) (w 0xcdc24688c904be 0x53c40b87c30102 0x23424f804284bf 0x288c237802915e2)) (q (w 0x78c0ed8501115a 0x53c62c848909fa 0xa412f885e8053 0x323c0a740298102) (w 0xa4315425f8fda 0x1e3c088402984be 0x2ed2088c0291092 0x6144568a23023a))) (q (q (w 0xa43e187d110be 0xe741f041118222 0x4440a388ad1446 0x2762014c7cf0052) (w 0x712088c0290f96 0x316401481d10f96 0x12240888081029e 0x2f2c39f40298fa2)) (q (w 0xa60148a6c8103 0x1f42088c11d046d 0x3b457240298052 0x1aa42f286291236) (w 0x176c38f8651054a 0x158437c4147836a 0x1a0c135805d055e 0x234c31386291236)))) (q (q (q (w 0x24cc4a5887b06f6 0x3b4354869711de 0x1c7418e832501ee 0x1b942ef871f0e2a) (w 0x17619c81c30bb6 0x1720c2c3bd0a51 0x3242ef80f7028e 0x220c172405d85e6)) (q (w 0x86c33587031852 0xcb44e3892f15de 0x99c38a88ef10f6 0x3242ef80f70b8a) (w 0x1aa44a5837b05e6 0x176c38f83390d2e 0x170402e81c30dca 0x7162e38732828f))) (q (q (w 0x86e60e87c50e6d 0xb1202cc05907d5 0x3c43634237812a 0x97e21d850681e3) (w 0xe9a135ca5d09cd 0x20bc1358823018e 0xe1462340c794ba 0x15ac2d1426b8882)) (q (w 0x108c16b815a855f 0xb162e1889482b7 0x103423684270151 0x27c03780bd016e) (w 0x2f4206809a8153 0x2de12b82b510c6 0x103a12bc41b10b1 0xdd40e889d70342))))) (q (q (q (q (w 0x106c1b782571146 0x25e212bc6090fca 0x6c458543858c0e 0x1fec29d87ba874f) (w 0x88458943e18022 0x83c17843e187c2 0x1f0c3fd840d9212 0xcbc0148781157e)) (q (w 0x108e31582131582 0x10ee16c8bdf0d9d 0xbaa16dc53905b5 0xf24007443b8876) (w 0x10ec2e98c0107c6 0xdac3c043c988de 0x30e437f43e38052 0x11b62ed871d1266))) (q (q (w 0x6dc1f180d710ee 0x243444988811182 0xf8e0148781116e 0x1e8417581cd0dbd) (w 0x1fec07987c307c6 0xf8e01487810bb2 0x29f4494861506dd 0x8542ac83bd0a52)) (q (w 0x7e410785ff04c2 0xbac4a382f105ae 0x1e0403585d90ff6 0x243444983e30052) (w 0x18ac10988170792 0xb4a1dec43b0846 0x84c10142d381f6 0x3e2101c0290f02)))) (q (q (q (w 0x35c27183c98c46 0x31cc243833f019e 0x1944468870b05f6 0x1c7c38a871b0d2e) (w 0x177446385db175a 0x23041ac87c3120a 0x13f407d87fb1102 0xf8e014878100d6)) (q (w 0x1ac1f18b230109 0x205c10182db1126 0x3ec21d80330426 0x1e0431583bd115a) (w 0x19dc08640858052 0x21d438f88c70eb6 0x1fec1b685db056e 0x992101c0290f02))) (q (q (w 0x1942e78a910a96 0x77c169875b1126 0x12f445b82030342 0xbac17882d703f2) (w 0x22b407d80850f42 0x1e0440b8423077a 0x21631582130052 0xc42101c5351721)) (q (w 0x21dc5034213867e 0xdac38f80d70ca2 0x9960db846d0826 0xade0d584db0e11) (w 0x1eb2169c1ab05c1 0xb0643a82c11212 0x71216dc11d0ae9 0x1dc5c241c58042)))))) (q (q (q (q (q (w 0x1dc08786d080ef 0x43e39988a080ef 0x223a170c41b06e9 0x2b0a188cc33123a) (w 0x2354561433f964a 0x8444e43bd8c8e 0xc4411c43e38022 0x299c08886d08473)) (q (w 0x2e34368442396ea 0x22a41f1874a8877 0xebe1d783dc8913 0x23143b184bb0e95) (w 0x1224462448d8622 0x74421144d18622 0x2d2c26188c689b7 0x24fc27b84f50b82))) (q (q (w 0x31c4af8b4d0da2 0x223c11c84d10ec6 0x288a11cc311118a 0xcfc3be44e3976a) (w 0x1efc44784d10846 0x108e24688b30472 0x108c45981a10cd1 0x8e624682390f7e)) (q (w 0x4943688b4d0ec5 0x7dc3458ae3025a 0xc4406388c50912 0x171411c8845111e) (w 0x31a11cc311118a 0x10cc0ca43118b8a 0x49436841958332 0x170c3b94125825a)))) (q (q (q (w 0x108e2e18794825b 0x212219c96d018d 0x216456810f07c2 0x225a1f0c0290f01) (w 0x18c445144898b86 0x13e027819c891b 0x1e5a268c8fd0a05 0x1262273c7950042)) (q (w 0x156e1db850189ee 0x3a4384866f0a85 0x2682249c06b0926 0x6c60d884e1126e) (w 0xd7a07ac0f5056d 0x132442542b7867a 0xedc292435f896e 0xbc4063456b8b0e))) (q (q (w 0x6d4193841e85e3 0x15d631086b0883f 0x1b422d1c8ef1859 0x2e2c36845ad823a) (w 0x16b62d688788b7f 0x21e2271c4e3018d 0x2b122d6c5ad0226 0x29cc54545df8232)) (q (w 0xbae17580c68bd7 0x28522d0c0090b41 0xc9c3cb45f18b32 0x9c404d45ff90a6) (w 0xdda138c0bd0172 0x3c291437791b2 0x160448c45238026 0x18ae55e8bb08c4f))))) (q (q (q (q (w 0x18c61db86910859 0x19a6428802110a5 0x1682335c5870cf9 0x3dc14245a1801e) (w 0x1324291466f91a6 0x193c0a04683896e 0x130c291468d8d2a 0x26e425346918966)) (q (w 0x50a253c4e1068a 0x2cd444d43c7878e 0x117622e85228d63 0x326a1dec3bd027d) (w 0x233a36bc92b0612 0x15a4528463f8c7e 0xb5c1a48a688dbf 0xd6e1ad80c68693))) (q (q (w 0xfea372cc59018d 0x20521fdc3451372 0x14f2375ca5d0b82 0x1c4e2e086f98b86) (w 0x202a39fc3ab0bbd 0x297440a853d121a 0xb9229ec6eb08f6 0x111c2c880ad036e)) (q (w 0x297440a853d100e 0x13dc1db822c8a7b 0x15c42d7422d88de 0x19e437d82868dd7) (w 0xe9e27083a68cf3 0x1c5237dc7671029 0x12ec3b0474b8b46 0x15c418189c08ec3)))) (q (q (q (w 0x135e26b825e8ecf 0xd9216cc2d9018d 0x1c2c38f86a9193a 0x4444c478f8e36) (w 0x1a7402447ad9182 0xdb23d8c481091a 0xbd4197890b0ac6 0x13645e085fd01d2)) (q (w 0x1ed43f081d10f62 0x158e2e180111556 0x14341b98c991139 0x12340d0860b06ae) (w 0x50c267832f0bee 0x3ec24382fb1782 0x12042b1878500d6 0x19dc32886970b86))) (q (q (w 0x1c5447788d10e3e 0x442ed871b0e16 0x12434e87b4890f 0x120424687e11556) (w 0x1f3c18845638022 0xc462f684870df2 0x1f84170c60905c1 0x121440444878042)) (q (w 0x843f087cf0d92 0x210a242c13502f6 0x8542cb82f7036a 0x15fc1ab8525113a) (w 0x2ecc616848d0742 0x1a5c4de873709d2 0x19a419c82fb0d2a 0x3ec240852b090a))))))) (q (q (q (q (w 0x16642b144858042 0xa4c31288d10042 0x120424285db0e2a 0x844b884868527) (w 0x1f84364448586b2 0x32e06585da890f 0xb9e0da80d905cd 0x31a274c1711085)) (q (w 0x232c06342e985d2 0x82610480c68ac7 0x31a16ac2d5018d 0x82c06342d785ae) (w 0x83e10780c68417 0x31a108c211018d 0x28c406345979366 0x189654380c68bef))) (q (q (w 0x31a334caa9018d 0x26c406346f99546 0x1eee3fa80c68f63 0x31a099c133018d) (w 0x251c06347bd8f9e 0x7be0f780c68f7f 0x31a3e2cb15018d 0x257c06347c9989e)) (q (w 0xd2e1a580c68f97 0x31a3e6cb77018d 0x28bc06347cf962e 0x1f5662580c68fa7) (w 0x31a1cbc397018d 0xb8c01547dd981e 0x12617180488057 0x31a10ec21d018d)))) (w 0x7d406341318262 0xc2e18580c683eb 0x5ea2cac595018d 0x17b85c6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(6,76472860093842898354847876),(7,119860593524871),(8,139102516093015),(9,119860593524883),(10,12147802225),(12,2150098845719558013830939430526982),(15,10920940892388331790341),(16,16979255381),(18,515044718053547161499015979150),(20,138550613057660),(21,1139494274447351833),(22,116561655931021),(23,1044949476249731207),(27,959377232823787560),(28,508960088569397265),(29,10330505465492771381255),(30,435580207154399965940830382033066233430045),(33,122060220211335),(36,139094664077365),(37,963883583378350223),(38,62569327476838052316414088),(39,67102725648525156399825031),(40,72846562344928217310609589),(41,13577884560991651110985),(43,421967749017621098016838501415330152333316),(44,381133865048022566926482104952647709884441),(46,299613529878641466431978577945),(54,178283314408939000453610389508),(59,72542965488658743544701060),(64,391848905735929887),(66,9298122889584891101305),(76,61661563200969706373775492),(84,39881383628527908515178591336019402887),(86,1080973873006977129),(88,4464621025926817783833),(91,3914977999496187675971710406951044),(98,109955995058228),(99,1474612),(100,1491011),(101,70122162118142023243907127),(102,118209782169747),(104,4169401057655868620822),(106,136905372737751),(109,188022595969046),(110,1855545175393886281),(114,549703412597462412191520178318),(115,7181353014),(119,67103020796430335752716433),(120,381133865048022566926482073413704879431705),(122,29319661219451688064376857),(124,65804249997893968256935446047940362281),(133,99136086532888357612363801),(134,89464680084040120937947153),(135,16913170556),(136,968384431541919879),(138,3925366735148544090211014647609288722236047389),(141,968374535937269895),(143,8301967165713808564359),(144,84628386433217747979804692),(146,1080982120351064196),(147,1396149423549374486),(150,116558434082840),(152,51511783785731806861912885875907657750),(153,7896012694752540540980),(155,14648255077280829923332),(156,1139527817135456284),(157,1139533865322020892),(163,299613529878641466431978668057),(170,40047537162667575893057693577821429896),(172,2150128559605231334346751075393563),(173,66195809922896845077733521),(178,9334921798841399500947),(179,986406527840805011),(181,76472860093845647872565441),(183,1004404982089474194),(189,139098422173749),(190,25692182568136027200978956),(194,1108016364646613127),(198,1108017465299419334),(199,28412044404924499362005014),(200,9076870068534125379784),(202,7637807818416556556438),(207,62569327548896197049720968),(212,2398292919408463626248),(216,436893148682518559),(223,110514207752328),(226,712789),(246,170981440626743),(247,16577232948),(248,138554573168781),(250,129756667355188),(251,163),(253,279803768797938281253037219872),(255,111225344864155832655675433),(256,1315079681447600132),(257,16174719149),(260,92919806599220),(261,11342749748),(263,11611185204),(264,11074052148),(265,1878034033922203674),(268,10330469431197724491796),(269,3579060199205053472785),(270,1139521217985839156),(276,702645111263600673),(278,968391031766048927),(279,819750800968704134),(281,111225344837124888237309997),(283,72845455256526777952116878),(284,131954348261448),(291,91819959591047),(298,307041168638452088749129302044),(299,9335137986467926843478),(300,1819512527936544812),(301,14430150789),(302,1585329197751713865),(303,12986944728737727979552),(304,102266259734690),(306,20106723629185686970741674708203446297),(308,139104395894985),(309,812120101421570639296444309529),(310,1697904892637011993),(311,911223011752229737491532685329),(312,515044717463179285298995593348),(314,98967322140813),(316,12986944728737795022865),(320,25635987503),(322,8215069157966257656968425051930630),(323,1720576275800375374),(324,9298239987019668201577),(325,3023159),(328,1080995316638531785),(329,76472380415402599543922713),(330,131957436039359),(333,1441187618040913952),(338,10330361346456203501573),(342,14942245541958624911366),(343,111225787599515054718165033),(345,36574175475913289959284768),(347,2109551357672767752304596720279569),(348,1157564208629350464),(351,860288145685758111),(352,4503172830366779974592985813885070),(353,1335348),(354,117661972242518),(359,277330607474187983474303238160),(360,2150158270771006118245676999884844),(361,4464621025926817505305),(362,12282388532),(363,12550823988),(364,12013690932),(365,118211594100871),(368,1139543209829220512),(370,544992736026689568),(371,96725429056282854917644313),(372,11946721332),(373,1458228),(374,124830741279992131615383577),(375,13577884568688433569833),(376,1343540),(379,19647332212727234408218646),(384,104465886920854),(385,119861063303365),(388,2892057),(389,1116958682648141876),(390,11806208975237504278545),(392,76471679078830482542633015),(393,51681207705622),(394,135254024609947),(395,110512261300377),(396,1116972980930379829),(397,1396163716931985415),(405,132506252402889),(406,307041168527758110209454997532),(408,14905446628856175190060),(410,1153027619962527904),(413,9335016377178527531072),(415,53330005188633),(416,210013029621791),(419,869299743725289634),(420,9224241334399343517853),(421,9335065917327406268468),(424,513186687580872898765867060572174262935560),(426,3468379716618840866835),(427,76473450434645265754808345),(429,140754200207412),(430,16174997711),(431,1139527267782991956),(437,4464440851152645595156),(443,22065183851946046524669969),(444,4132570614954423861292),(445,170427993694255),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(450,9335137999664684212432),(453,32039854985043498058162180),(454,1459212463857246212),(458,7859249834636969386117),(459,127556838793268),(460,77380144857966263838302384),(461,1139530566318071941),(463,138552693170260),(467,207264451928095),(468,1468220762757849094),(470,58488181990140950046975194948603789316),(471,8560226112736668975239),(473,869295344940499094),(478,2029285980340234666004),(479,963883583378350214),(481,115465034454120277624938558),(482,7859114703555652665491),(483,693310502447598723301567045654),(484,4103490941773579476383233033762195393608728580),(485,1860034479222349855),(486,1139527817538895912),(487,139103321989303),(488,1139547059461750880),(489,76473450290564167573430425),(493,9076811512392852299977),(496,138550612819992),(497,1139542655241158743),(500,1139534415212847257),(501,15053020595190753755202),(503,923326993851793540),(504,123160269267102),(505,1116972980930379861),(506,932334193106534532),(508,1585320400517603357),(509,34155733495832177461665809),(510,4464580475937247166496),(511,119860593524899),(515,15827792847988184350732),(516,77380144848943670346965168),(518,869299743590989983),(519,105009870782496),(521,206716306792489),(523,279807698175895012607363776544),(525,1139543209829343394),(526,1720568578212225056),(527,309519164669266573278274854934),(528,1860048774350102601),(529,116558702518300),(534,131406069620886),(537,1499188),(541,1080951881767993476),(546,136349643087896),(551,2271892346101135253292025345753104),(556,9150598490336890331256),(558,8855450585157538005193),(561,12101681162681919782980),(562,72845344589573134576918664),(564,36573843258877927512842257),(566,980485085031242691571526156320),(569,14295793811),(570,14698586313),(572,74959046177398833338679416),(577,36573843402994766265679897),(578,76473450376138057447112791),(579,9335137985368952414292),(580,123159530381408),(581,11806208965891655467037),(582,1139533865389334624),(584,122060220711062),(585,40878122108417200351131589983590416409),(586,4464580493530171179025),(587,1013428127551529110),(589,9445746393866841956512),(590,230903549452314),(592,16174915785),(593,1108005919286091926),(594,74357203016031898994720918),(595,436893148011290649),(596,15973671113),(597,4058720589364112654367),(598,9335034403677772824780),(616,495449291633442848),(617,136351656353846),(619,12986944724889437282336),(621,8855405539814341337241),(623,12986944721041146249247),(625,118211795271732),(627,1139528367697264668),(628,139103321694292),(629,138555109081173),(630,9150598493085333971064),(633,1117024662406365289),(636,9150485859658302169097),(637,138548666638360),(640,74356870952121123841761430),(642,7785431311701242953865),(655,9445746393866841890961),(657,131956026753228),(659,193520556695625),(667,7895895594564756512854),(670,64381498509447856853852185),(671,1108003719121936531),(672,1139547060267761749),(673,257515709381291294091886379016),(674,4612172442924493283345),(675,136353669906485),(679,1139542661415174172),(680,130856313733159),(682,6715326495144419672197),(683,193520556302361),(684,135253823185031),(685,9076766473647597805718),(686,4575283464424686731308),(688,1720437186572705854),(689,1107989974219931700),(690,1589817399853654021),(693,1085495067975213222),(694,6287809447624055307756440889163798),(695,999917325649174660),(697,1085487371259592909),(698,25994783133581884581265412),(702,1135039063399170220),(706,292766964819165206),(709,128107400544437),(711,131957436039342),(713,3579028655863706599444),(714,127557644099636),(715,12282265652),(716,1860039978256883737),(719,9482765956958927716392),(720,981900731069595794),(721,227056533643319),(723,3579060199205053530137),(724,3578997148808256847889),(725,589329579607391381585192493064),(726,8855437072706233901188),(730,76473450290564167573381265),(735,72543481997489508407451780),(742,11806353092076122742801),(743,257506036793989633953746829320),(744,122060220711091),(750,8892344059557907267743),(751,968387732626989209),(752,36572699560745358795808800),(754,1000352269719158940293994381341),(757,1108013065642254471),(760,436896996301996057),(763,1153060604707446836),(767,7896071240446439505981),(769,4219253766397522424581977686638737),(770,136905708413121),(774,2292093043198753985496359578574870),(776,279807697917532493240246542368),(780,1139528367697477686),(782,1751936540138848260),(783,3468379739159299039239),(784,1769950938648330244),(785,1787965337157812228),(786,11946467380),(787,34155733495845924578508832),(788,1823994134176776196),(789,479136350120297424051543572910219089461252),(790,436884901539864605),(791,563003284097769503),(792,74357756494920252353069224),(793,12986944728737324965905),(794,1139534415010627612),(795,16980517028),(797,15089787958356128948230),(798,3547409),(799,262470492258846274375257702404),(800,732948758678933967724783665156),(801,170428664832038),(802,53332622688288),(805,3449113),(807,3514649),(808,3547417),(810,118209782268051),(811,3350811),(813,3416349),(815,3547421),(816,1585329197751656521),(818,4464580493529634537503),(820,74961333785319406343454750),(821,1139543212916744276),(823,25577460692159741781977912399438903222636397125650),(824,500916415587240220985275169935878724730926),(825,3481897),(826,513186687438883620103046252620795215085593),(827,3547433),(828,945820043848112871114478813250),(829,1783483730447679532),(830,139103322095700),(831,1819512527466643500),(832,1842030525603495980),(833,139104328728733),(834,152458630924802334858062705820768063848457),(835,3416373),(836,3449141),(837,869299743725363362),(838,1400633229484130312),(839,262472608284849956900842233900),(840,139104328786126),(841,14295834788),(843,3547447),(844,14942340130748496445506),(845,7416460411876467294361),(846,9335065917328211591327),(852,3547457),(853,3252551),(855,1080973869852729385),(856,980563967440941009382442229815),(857,1116972980930379901),(861,3449161),(862,3481929),(863,3514697),(865,210014103363639),(866,123709488251087),(867,14610298737421724516418),(868,1139543210366345378),(869,954843394345042004),(870,981897982156210240),(871,1134987379439861884),(872,131951194325124),(873,122060220833993),(874,2793793),(875,4169401032363879858193),(876,1004420928699408543),(877,3449175),(878,9445746393866908999839),(879,20771479616327491572077829284180713516),(880,53330005188637),(881,963850593599782998),(882,117108727029812),(883,10330613570575056158737),(885,9445872508952139923632),(888,139104395886792),(889,1008886589873487968),(891,53332421361696),(892,968361341596360756),(893,136353670299688),(894,8043748802220925706402),(895,119696643127111071736283168),(898,11806353092075787198481),(899,3121521),(900,240188780329932554224498057238),(901,3481969),(902,176477925023799),(905,92367097618472),(907,3449209),(908,2398355975300804935697),(912,139102516781220),(913,1117012568181407864),(915,10330424396301230874632),(916,1139547059462455416),(918,34156213156235533949059120),(919,132505044328614),(920,1860034479222349849),(921,16912449621),(926,986406530189639827),(927,968387732828315801),(928,16644735101),(929,138552827387990),(930,72544109425494189019381894),(931,4464440867097980248089),(932,127557778727047),(933,207265324343351),(938,6004316231097827095129925926305796),(939,136355548889173),(944,1013427025422000168),(945,131955623403632),(947,1139543211507359950),(948,116561118437440),(950,67),(951,9076879063088526377126),(957,869299193499558033),(962,1139528367697231896),(964,139101375733933),(967,933440945612931493829139628064),(968,1062977070039736526),(973,139104395796644),(977,138555109081141),(978,1139547059529613432),(980,860288146155643045),(981,1117016416941883512),(982,558512881428783188),(983,11806353092076257116189),(984,9445872482558760190004),(989,5192923314532387319774023940972596),(990,1384500),(991,2023476),(994,123151745204276),(996,7416460405278927552564),(997,1204276),(998,9335065917326936506420),(999,139104395534388),(1000,16912449656),(1001,139104932601908),(1002,139103791587380),(1003,999917329071923353),(1004,12148048019),(1005,118210990121107),(1006,16577273908),(1007,10921089541962360733732),(1013,623994625845537117522585813128),(1020,9150490359409638965264),(1025,122113314206249757130063904),(1045,1720513058646966366),(1051,9445602261083559821457),(1057,139103321096220),(1073,7047444454062500708488),(1075,99136086640987943144554504),(1077,3579051193653321211926),(1079,3579051193653321211912),(1080,968361891486441608),(1082,869296994543485073),(1083,14647012062339038109700),(1084,999917325649100932),(1085,210013231210558),(1087,1116972980930379896),(1089,123314603042287727034376258),(1094,1153027619761152153),(1101,210013029621815),(1112,59847953106111429574983815),(1117,83566508015640),(1119,210013029638203),(1121,14610330271413866733609),(1126,210013029589023),(1128,3383639),(1129,14905446628856040898589),(1130,3383607),(1133,2287643980713353723924),(1134,3579051186508106293273),(1135,210013230915615),(1136,170427993677865),(1143,3383679),(1144,7822108621017824526366),(1145,15089914069593136472110),(1147,5838921759),(1149,981885336094474395),(1152,1067469668241768532),(1153,4464621025928227135520),(1154,9297884160865784561694),(1155,1013397337601654920),(1156,869299742987010207),(1158,14430150857),(1159,29319402748837683754336268),(1160,9150310206077084893214),(1168,423374103261970464),(1169,15200626076827186176032),(1170,3416405),(1171,140754468872379),(1172,131957436039345),(1174,29319919505397767626555414),(1177,3514721),(1178,2892097),(1181,10330424401798990340103),(1184,210013029670967),(1185,423374103261872160),(1186,57429843203460139597349006),(1189,1441187618577842208),(1191,14295834771),(1193,140754468831411),(1196,262470492037476332793191841836),(1202,29319919473864323361013792),(1203,1044947826982305928),(1204,105015844151461),(1208,7822144650911939199040),(1209,10330505479785952739345),(1214,227055460081686),(1215,194070111248406),(1219,1153027619291373721),(1220,11806353092076122857501),(1224,900803498021822473),(1226,554661822473859659052858130574),(1228,1108005919286321330),(1229,188022998622278),(1231,47833118335007),(1233,31435650338658765257310216),(1236,51681207705638),(1238,1135039063063625924),(1239,76171182140357687318487176),(1242,139103791849673),(1245,549703412597448901392638066830),(1246,3514711),(1248,16175169732),(1249,1396163717401862163),(1253,3579091724402914983968),(1254,1585329197751541792),(1256,34155733401243940500439048),(1261,99136086609449551411879944),(1262,99136086609449551411879961),(1263,99136086640987943144570948),(1267,8707655931444088512657),(1271,3579028655863706583048),(1272,139103791587492),(1273,864776896871931929),(1274,1585320401255530527),(1276,10330568524683177787400),(1281,127557644353669),(1283,10330505466592283009046),(1286,53330676514847),(1291,8855139752659871146012),(1294,119989097659022580941733892),(1297,14430150852),(1305,16712081633),(1307,136904298913985),(1310,9150553435095270719608),(1313,15839592485),(1315,257515709381282286892631638024),(1317,89464347903039054343864345),(1320,262470492037476332793527459884),(1321,9445818439363231744159),(1324,9445818456958974943392),(1326,249),(1328,1153027618351866001),(1329,2056373),(1330,9335137974922383736992),(1331,118208238657683),(1335,16913170553),(1336,140754468946161),(1337,135255500595335),(1338,9150301217023463555192),(1339,127554355798149),(1341,136353669947512),(1342,132505581174950),(1346,5030552625516973389041000359534712),(1350,71939277553794800009076881),(1351,14295908553),(1353,8855391997672062066729),(1362,9150454357554480742416),(1363,1396149973036507155),(1366,193520556793888),(1368,10921089541962830520356),(1370,9150589481488032718968),(1371,138553498476640),(1373,62871559003799854209179781),(1374,1585329197751574560),(1377,170427993546777),(1379,9150553421901131186296),(1380,1441187618913443888),(1381,206716307120201),(1382,9298127387684947132540),(1383,10330559509787811454981),(1384,18858582120),(1386,6653437518338606477285825278181382),(1390,99135754491495030974652441),(1392,193520556310559),(1394,4464580457792821968916),(1395,36573843294899027950469137),(1396,257506036793989630105254789128),(1399,210013231112254),(1406,14905446628855839596585),(1410,31435650401713008532815880),(1415,1139547058992291960),(1416,8215069155850231684807248299835396),(1420,1108016364646949030),(1421,9445818439365110784145),(1423,122060220317767),(1429,111225344855152482161532969),(1430,170428664832022),(1433,14942340134597927993410),(1434,14610298741271156064322),(1436,959367336615452819),(1437,257506036793998641153001570312),(1438,8855446076609772716231),(1439,9076798001593969721415),(1447,9076766473647598149791),(1449,1044949476249747589),(1454,139104933036225),(1456,12986944728737324982289),(1458,7674638256168252850309),(1459,3088737),(1461,12986944728737324933137),(1462,1585320401457127453),(1465,9445746389468392448153),(1466,110511657263237),(1472,111225344855152483302244369),(1475,87421443252359),(1476,34156213156237183216386080),(1477,968361891083722887),(1478,10738671751),(1485,720660063086321797),(1486,34156249905595844747378692),(1487,1108003720128938134),(1490,981897982156013608),(1492,139104932782273),(1494,4169432582853663203336),(1496,262470492037476332790507159556),(1497,1540278906014588953),(1499,10330613566177009647636),(1500,1531270607113789465),(1507,8264843959344669401113),(1510,34155991763769906499420168),(1518,16712122537),(1520,128107400544421),(1523,1697904892972556313),(1526,139104396050596),(1529,1108003719927685270),(1532,3579091724402444984345),(1533,905310946544763025),(1535,1445702214193750041),(1539,111225344864159681416273961),(1540,1108007568553951367),(1541,1108018015054979238),(1542,999917328669073543),(1546,954848886466486293),(1547,9076798001593969795207),(1548,725163654659670032),(1550,1720428389808480311),(1552,9445800424966601416864),(1555,74357129229057803783684231),(1556,1648379043718479921),(1558,210014103412791),(1560,135255902707751),(1563,9445818463007429746864),(1564,1585320400316342304),(1569,14161453220),(1571,99135754491495030840434713),(1582,1157557610485874752),(1586,1108017465299157158),(1587,9150287705672744869909),(1591,5829873772402676318229),(1592,138550679609398),(1593,84628017435285879810891796),(1596,74959230527719588487421981),(1598,77380144848943670346776751),(1599,436896996973273113),(1610,1108016365787816143),(1613,1585329197751148561),(1632,436896996771946521),(1635,1008906378532282399),(1639,127555631194287),(1641,549700692145365843807275499662),(1650,1265559328208117785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2600730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a2c5c58b018d 0xb8c13a47e394c6 0xb8e34580c684eb 0x31a345c69d018d) (w 0xe6c063469d8e8a 0x5600a80c68737 0x31a3a2c789018d 0xa4063405180a2)) (q (w 0x1e2662180c68053 0x31a1f0c3e1018d 0x56c0634085810a 0x103620680c682b7) (w 0x31a3ecc7d9018d 0x80c063469b8d36 0x31e1a480c68407 0xf5a1a4ca5d113d))) (q (q (w 0x148a1ebc2411862 0x27423f3c4b5098a 0x1a3417e47e980d6 0x4401087b485fb) (w 0x1cc1ca887e8d1b 0x1176228845c872b 0x1a723f6c2d705d1 0x11cc29c83dd076a)) (q (w 0x164434ec4af08ba 0x17242e3889f0726 0x7c428d47ef8fee 0x21fc10880310fe3) (w 0x102c391403188e6 0x33c1aa449f893e 0x1fce2e287a286ab 0x11f211cc23910b5)))) (q (q (q (w 0xe7a23ec7b518de 0xa4c44247f58526 0x1dcc5b9867c8ff7 0x22141a282930f6a) (w 0xce4428860b0622 0xd5c24287728cfb 0xc5a1abc34909fa 0x20243de817b12e2)) (q (w 0x13f41ab889d0a5e 0x227218bc3590692 0xc5c442852d0de2 0xa4c3b943178692) (w 0xd2418b8311110a 0x25c43f087cc8623 0xc442e284fd06b2 0x532188c349112a))) (q (q (w 0x1ed40e88b7500ee 0xd5e3e9889e862f 0x63218bc8f7062d 0x1a6c29c84a90c62) (w 0xbcc3f083b10ba6 0xba218bc317112a 0x12163048a710b76 0x1b32296c0210e65)) (q (w 0x11bc36284b9095e 0x1a6e14884a88c63 0x2b82366c433108d 0x131c4564733834e) (w 0x154c105851c8fa7 0xad615a877a8a3b 0x90c339871b1595 0x1dee44380690a5e))))) (q (q (q (q (w 0x1efc455858b0bc5 0x178e155877a8b17 0x178c45482570e85 0x95e42982f103f2) (w 0x2dc2f1c5c10fa5 0x78c29b80a1056a 0x2a3c2c582570ea2 0x16f416b86e304c2)) (q (w 0xbac3e58211041e 0x1ef440587e505e2 0x297445540a190a6 0x110426a8698816f) (w 0x294a12bc5090a06 0x6b415b42b58c12 0xa6c24582d0835b 0x1e5a15bc1bd0f5e))) (q (q (w 0xb641e242d1837a 0xcdc2f08886878b 0x165c3c4883d151e 0x2da19bc0b70142) (w 0xa9c57344d58cca 0x2e1c44387510a66 0x8442de86e3151e 0xbc417587cb03f2)) (q (w 0x14de3db80b70142 0x14de29b87bd1015 0x14dc37281a1066d 0x1d4219bc7bd1016) (w 0x135445181e5035a 0x1b9405b80a10a66 0x7e43de880b0a6e 0x2d9c12b41ad866e)))) (q (q (q (w 0x228c18184190826 0x234c45684bb0966 0x21a445287970bfe 0x178c05b41e586b2) (w 0x2dc0f2847e84af 0x95c54788870142 0x984443827d035a 0x83c2de82d7151e)) (q (w 0x1ef440582f105d6 0x1f9429b86e50342 0x1772050c0b7058a 0x14cc13241ad83ae) (w 0x141429c83e683cb 0x95e1c9894f03ee 0x102c2d08425037d 0x7dc238850504ae))) (q (q (w 0x142212bc94f0726 0x2a3a132c44d0376 0x15c43c8425784ae 0x9a43f9427d899a) (w 0x114c1d7426994ba 0xe5c1fa4337801e 0x2a3c25a85a1066e 0x11cc2a581f7098a)) (q (w 0x9f21d7c39304d2 0xfbc1fa83dd08ce 0x11cc2a581f706fe 0xba13ec3af0726) (w 0xe4c13e833708be 0x11d42a58269072e 0x9a62468ab6805f 0x6d445a84bd0f3d)))))) (q (q (q (q (q (w 0x95c3bf885d0386 0xcde25e88b484fb 0x2e416382750fe1 0xc03e8b650062) (w 0x9f41e881a10726 0x29c01784af08ba 0x6cc3ac88b50f56 0xcdc3cf81a30f82)) (q (w 0x1b42018c2570efe 0xc41388073129e 0x1d6425c87ab014e 0x1e7c0d181b30f82) (w 0x22d4257845d066e 0x68412b877f005e 0x10ac1ca83de8063 0x11540538a850582))) (q (q (w 0xe4c0fb894f0fce 0x1d6413e81a1005e 0x1e7c0d587c10382 0x95c3bf8031036e) (w 0x131c29c89ac8063 0x2e60178393098a 0x1dfc2e4802b1191 0x326c3ac41a384ae)) (q (w 0xcc4a786d100fa 0x22f443e8abd075a 0x33c01788c50062 0x1dfc05c879f01ae) (w 0x3ec366407d84ae 0x1bd432881430173 0x1dfc02a803100fa 0x191a03ec1a304ae)))) (q (q (q (w 0x15403e814505da 0x10cc01882570efe 0x2434455407d8346 0x232203ec07d0347) (w 0xbc46284bb0fde 0xeb203ec07d116a 0x4841528abd019e 0x1e7c2cc86470dd2)) (q (w 0xed44b389ad098e 0xe5c3e5887f0066 0x1dfc43e83930a72 0x10cc4238031117a) (w 0x7dc3e4881504ae 0x68c01788c500fa 0xc434e88b48063 0xc6017839303ee))) (q (q (w 0xbc1c981f70d39 0x10cc2d388468243 0x2314018885d0552 0x1dfc09088b5005e) (w 0x26ba018c1a304ae 0x154c28e821d082a 0xbc1c98031102a 0x23242e4803180fa)) (q (w 0x1ca41d581be8243 0x1f6090807d0726 0x48403e802b1155 0xae12b877f0062) (w 0x1f61ae85731749 0x2b2090c44904f1 0x1f6389880b00fa 0x2b62e084c7102d))))) (q (q (q (q (w 0x83c21c8c7d04c1 0xba41e6807d05ca 0x29c449385bb0bce 0x204c2cf85710836) (w 0xd643b0880d0f8e 0x1e1a0d1c5c1102e 0x1d8440680ad0a7a 0x6fc2e281a2837f)) (q (w 0x20340568787036e 0x12cc03e41a38ec2 0xf3203ec5c1102e 0xe9c3ff87a7045a) (w 0x200403e85db00ba 0x1c4c405880f0346 0x1d8440685c1102e 0x2fca0d1c0ad0f0e))) (q (q (w 0x11bc1e681bf8ba6 0x1e9c08c85c1102e 0x1d8440685db074e 0x1c4c40581a30eca) (w 0x52c1d08462843b 0x1e9c08c81d10bbe 0xf3451183830e66 0x1c7440086bf1266)) (q (w 0x1d9403e85db043a 0x201c05687870346 0x1c4c4058761101a 0xde01b85c1102e) (w 0x205203ec1a50101 0x297437d803714ba 0x2065ff8988806f 0xb12056c5e9018d)))) (q (q (q (w 0x8405b847b0042 0x68c12b83108347 0x8b652e877e843b 0x8743ba87850022) (w 0x1dcc51b8444843b 0x87610e83e9121a 0x16cc2dc850b091d 0x142aa42718bea)) (q (w 0x2354561847c800b 0x4f43248647124a 0xf741f2838300aa 0x4d43ee8553182a) (w 0xf7c28783e4827b 0x11dc1ed813d0116 0x784002800d0016 0x147c36e80e90342))) (q (q (w 0xeac22884970936 0x182c179857902d6 0x2e486821d026a 0x182c1d582710935) (w 0x12fc0b5400b8016 0xa4c162400b8016 0x1e92006c00b043a 0x2c006808b94ba)) (q (w 0x172c1a4400b8976 0x151a006c5c50976 0xb0c3e6413d8976 0xda0b5c00d03ce) (w 0x221429981e18f7a 0x50c0d087b0843b 0x1f84305803700d6 0xf1a138c773110a))))))) (q (q (q (q (q (q (w 0x9c41a581a103d2 0x8740b58ad10ee6 0x341888a37113e 0x1a2c3da41e98016) (w 0x1dcc3f081e901e6 0x32520f4c16b001a 0x12ec0f442718852 0x28dc277854083d3)) (q (w 0x4bc43c427583d2 0x3c004801307fe 0x9e616183f4825f 0xbaa13ec00d0f95) (w 0x9f413c83b90ba2 0x12fc13a812f001a 0x9e6179816b0962 0x14216841b0dd5))) (q (q (w 0x4bc22b8279000e 0x12c40b582f304ea 0x1502002c4bf0c16 0x28dc00281d714b2) (w 0x2cea002c60b03d2 0x1d640d982ab0aa2 0x170c3bf879f118a 0x13cc248899101d2)) (q (w 0xd2c2148425006e 0x3451b81d70dba 0x1304005816b03d2 0x14291851f09de) (w 0x1e30584bf0962 0x22443ac834506ed 0x3cc3bf879f0f82 0x2c2e1877f0f82)))) (q (q (q (w 0x130451b81e902d6 0x12c400285230a3e 0x16003860b097e 0x1600281a303d1) (w 0x50c0da84e909cd 0x194400880fb00d6 0x8419d84130e3e 0x19ac2d74007800a)) (q (w 0xf8c480860708d6 0x442f682990552 0x2e00280210676 0x14cc008867d05f5) (w 0x84209871f0d2e 0x6e426084e6801b 0xf642218958825f 0x18a40118421093a))) (q (q (w 0x234c0ba8325063a 0xbd431b8361113a 0x90c12081f9042e 0x1eb400882f30192) (w 0x1c5c38a85330bda 0x1afc38f86770d52 0x8419d84130e3a 0x340848101000a)) (q (w 0x8427484e70016 0x4bc3a7400b8022 0x8419d80110016 0x14d42d8400b800a) (w 0x24043a7860708d6 0xa6415482a707c6 0x8419d80110bda 0xce419d400d800a))))) (q (q (q (q (w 0x1d52084c0050042 0x71c4698325042e 0x12433386630796 0x18c02d86290c46) (w 0xd941b0800b00d2 0x1c00681091386 0x1c5435486970cee 0x32429984130e3e)) (q (w 0x17b43d684fd05e6 0x1e00280210676 0xdc27e80490f79 0x3cc1de4007800e) (w 0x443c2400b8356 0x1dfa006c48109f6 0x4b43bf405b8b82 0x4be2e1883a8213))) (q (q (w 0x5ae3a780210ea1 0x30e403088770dfd 0x193c4998145027e 0xfb41fb84ca82eb) (w 0x71e16288aa8347 0x297445584bb0589 0x7a60e780ee83af 0x53c02387bf173d)) (q (w 0x906271814f823a 0x94401b42758142 0x9e610882f084a3 0xa213ec5c31169) (w 0x79c1f48a670d66 0x1f2c37942c7946e 0xb1e0508279058e 0x225c13eca5d04f9)))) (q (q (q (w 0x174c0c2427584ea 0x82e1058036830b 0x112c396857f0309 0xdc46284f30556) (w 0x1f041a28a7d1122 0x91c51b8759108e 0x133c278804700de 0x54408d80750086)) (q (w 0x17040f38111023a 0xb1c13a83e90052 0xda40ce40438142 0x21c2037c09f0152) (w 0x2e2c00a40a983a2 0x1be0f1806e8223 0xb843e582790b7d 0x2ac208dc2c303c6))) (q (q (w 0x4745c581491526 0x104c38f8677002a 0xbc4442889d03f2 0x54601b84c703b6) (w 0x1aac26e86bf15a9 0x104c23689030e3a 0x1d3c0dd8069088e 0x46c44e88990066)) (q (w 0x1db40a788850f2a 0xa42e18151006e 0x53e05080430b82 0x1f2c0a782790da1) (w 0x221424a874e829f 0x53c17081e30342 0x9041618043043a 0x53e05085c10052)))))) (q (q (q (q (q (w 0x10cc41d86c9062d 0x2840a782410586 0x1ef42e185c10052 0x54637086cc829f) (w 0x261c0e8879f0f82 0xd6415c841b05c2 0x5bc04c41858fee 0xb5c023849907e2)) (q (w 0x4440a4820f0b7a 0x1e7c17887bf05d6 0x21fc08e84fd02a2 0x61446282790f96) (w 0x5443cf40478f82 0x11e3e0804703b6 0x2d42c180910ab9 0x6ec0348b81082e))) (q (q (w 0x1d62048c4470556 0x1c2c44d80910236 0x1ba4377863d11de 0x2ad427f84010dea) (w 0x62c33485ed099e 0x2463cf8891088e 0x1ad2037c06f14c1 0x18f41d480b30c76)) (q (w 0x268c37a85810b06 0x6ec03485091712 0x24403787590556 0xcc3fb84fd0f3e) (w 0x2314223818b023a 0x53c05084db1122 0x13dc587406f8086 0x10340548041033a)))) (q (q (q (w 0x74426d84f300de 0x21fc08e8185008e 0x1ef401b80430f96 0x53c05082790fee) (w 0xdc416b89688087 0x90453d404786ea 0x53c05080430052 0x44c08e887e8087)) (q (w 0x10e52e804280df 0x1e7a048c22b0a51 0x26645a884718f2 0x41c0d380d11109) (w 0xf8c41d8795062e 0x1204246868d0022 0x24413040a98086 0x83c00a857f0742))) (q (q (w 0x1efc22384ab125a 0x24608384d903e6 0x69c04882571121 0x22d43e0879f108e) (w 0xb5c3df835716ba 0x10cc17880a905d6 0x24601480430a5a 0x2a40488b5d1189)) (q (w 0x10c014852d0866 0x297404c40918f7e 0x2f7401b40998086 0x2d652e88b48153) (w 0x2442e084330131 0x1f2c13c843a8123 0xbaa048c09103b6 0x12045c6814d0266))))) (q (q (q (q (w 0x24604881e70086 0x2e340a980270da1 0x2440e882eb05b2 0x331c3dc409185e2) (w 0x2e343e586b28133 0x2440f982e10052 0x11a068c2f1004e 0x54a023c2eb0c1e)) (q (w 0x244178804701a2 0x1f04370879e808f 0x2642e080d1908e 0x10c02381d103b6) (w 0x1824538404385aa 0x2443f180430052 0x2443df860505d6 0xcd416b82ea8087))) (q (q (w 0x24402181e70c26 0xb0c0d6404385e2 0x90c2958514808f 0x1de5ba80768123) (w 0x17ba03ac075006d 0x1f5c05b40998e56 0xda088c4cf09b2 0xa843404113849a)) (q (w 0x23cc1b183670666 0x15dc2fa411b8536 0x8a45e387768267 0x53e2e187b4829b) (w 0x5463ac85c30e9d 0x5be233854b0709 0x18620c2c5c31109 0x2e6a0c5c83d0022)))) (q (q (q (w 0x131c1af41ad83b2 0x79e0fb837c83b3 0x11fa0f9ca5d0631 0x8760fb838103ce) (w 0x1eb2114c7cf006d 0xb7c0b2422b8a5a 0x90627b8c0c82cb 0x1b22123c427093d)) (q (w 0xfb42b9424d83ee 0x77e0ef883684eb 0x16b213cc0110525 0x2974185429383ee) (w 0xb060e682c08587 0xda02bc1fd00ad 0xaf401b41fd8576 0x81610280368577))) (q (q (w 0xda158c2b1006d 0x153401b42bd8592 0xb2629d8036858f 0xda16fc553006d) (w 0x20c01b42cb8596 0x21e04380368107 0xda044c089006d 0x1c401b407f80fe)) (q (w 0x1e603c803680e3 0xda104c209006d 0x88401b421f843e 0x89e11380368443) (w 0xda112c225006d 0x83401b4207840e 0x9161228036841b 0xda111c223006d)))))))) (q (q (q (q (q (q (q (w 0x93c01b42498492 0xde1258036849f 0x232117c231045d 0x8c4047408d8462) (w 0x14542a483f2811f 0x1b2c36881e70ae2 0x158a0f3c6cf043a 0x17040f3421d85c6)) (q (w 0x8c6105851883cf 0x92e427825710a1 0x21fa170c2c70461 0x79e0f382ed94ba) (w 0x3e2167c281059d 0x33c3118213093a 0x32406b817902e6 0x1c246430b85e6))) (q (q (w 0x19540f343118902 0x13845fc4027804e 0x2fc02080ba862f 0xc0419783c28083) (w 0x1754112897d01d2 0x221205fc8ef11a2 0x2d4c0f343198022 0x14e414884290bd6)) (q (w 0xa461d885d30952 0xcd6164820d1405 0xe620c0c01d0301 0x1f6c148434b8862) (w 0x82610482f086af 0xc0418387a9049d 0x22d424082688603 0xb1c127426994ba)))) (q (q (q (w 0xcc417c424f844a 0xc0408942a18542 0xc06212840885f3 0x302a126c24d0de1) (w 0x79a198c2c70442 0x26004800f0026 0x214400283cf1075 0x15c42198050801f)) (q (w 0x12bc25c80088027 0x9ea1b0ca5906bf 0xaee10380950576 0x81e2bd82070a2d) (w 0x1fe03a807f03e5 0x7ce139827704a1 0x222a13bc2dd00fd 0x9a4451405380a6))) (q (q (w 0xda647983ea85bb 0x22ea119c2670465 0x28c29142678386 0x25e02080bd012e) (w 0x137a051c0a70011 0x15ec15d4375887e 0x2240ee81528577 0x74c03b890682a7)) (q (w 0xcc43f6826080ef 0x7760fb82030416 0x1fb21bbc5391369 0xa3c130823d03f2) (w 0x2c64341423d842a 0xdd44fa80f0851f 0x302436840f1957a 0xdf616b899886eb))))) (q (q (q (q (w 0xdfe107857b13cd 0x49616a86250249 0x225c4428b1f13b9 0x7c4fc43818ee6) (w 0x3b45db401f80be 0xbcc0648629055a 0xe4e0948c26870b 0x221cac0670d09)) (q (w 0x48c0f343998966 0xec420583dc874f 0x28c05e438f871e 0xad2051c1cb08ca) (w 0x221d4c1f703a2 0xb2c23280a308b6 0x157c61680e68597 0xeb60fb82b48757))) (q (q (w 0x29c11b84f719a5 0x7dc0e5812b08b6 0x160c14e81fe8257 0x8de26e862683ff) (w 0x1d6402a81cb0595 0x227a165c973028a 0xed62e583af898e 0x1a9a13ac2750e45)) (q (w 0xee60de898902ea 0xef6190870d1311 0x9d21e1c2c90a2d 0x111c0d8427586ba) (w 0x12dc00441b18552 0x29dc01b43c78942 0x31941768ccf041a 0x8942eb82c90e92)))) (q (q (q (w 0x194449980f0806f 0xdca078c7370e6a 0x1f02106c1cd069e 0x89432a434f8016) (w 0x305a01bc847006e 0xf3c42343cd8ba6 0x1af41eb43cf800a 0x3a428043d78ce6)) (q (w 0x111c00585930f82 0xf6606c81b71122 0xf943e083fb0ff1 0xb7c5a784cf048e) (w 0x11bc2e983d90da6 0x23143488037076e 0x1dfc3cf88b50a8e 0x126201bc3b50f46))) (q (q (w 0xe3c55a42478246 0x1e8a1c7c6d305be 0x30dc3944037806e 0xc042d98498876b) (w 0x130c39485f5156a 0x242446d857701d2 0x11bc1ac82b9065e 0x18443743d983ee)) (q (w 0xd341b743898712 0x85407482fc87bb 0x2ad41db856b0932 0x2c6c261872909f2) (w 0xb1c2e9846f07b2 0xd6415c83dd108e 0x22d40db8547057a 0xe3c2a342fd81b2)))))) (q (q (q (q (q (w 0xdc3bf879f05fa 0x7ac038802685fb 0x8941278a650492 0x9e0fb82c7057a) (w 0x1f04013800b108d 0x1e7c06c88b505fa 0x2e3d180370efe 0x2c01b81cd0759)) (q (w 0x1c607083ae804f 0x2c0388027069d 0xc1a013c77f116a 0x81451e81e70446) (w 0x60c4a9827b019a 0xdbc1a38577030e 0x9c42385d714ca 0xdc15e83590572))) (q (q (w 0x22005c1f70016 0x1e8a013c4c5096a 0x11244f7400b8016 0x1c6448875909f2) (w 0x1e8a066c02b0a8d 0x22f41dc4183898e 0x36442e832110fa 0x1a3a0c3c77f0f3e)) (q (w 0xb9c3d785031872 0x194434386a70dea 0xc840e186490c9e 0xd9c19982ce83d7) (w 0x1a2435082e70f5e 0x196432e865b11de 0x18400080c302fe 0x7ac10c8145006a)))) (q (q (q (w 0x16a419081c30c5a 0x21f445e848101b2 0x21743cf81870b22 0xdc45a877f0016) (w 0x11041b440359122 0x252c284852704fe 0x1bd4321887b06c6 0x194446a88ef0d4e)) (q (w 0xce40e186470c9e 0x5fe26388c880c3 0x1843e084b70595 0x70c43e88bd11ba) (w 0x227c2e388c901c2 0x224445a885d0306 0xa0c075839480c3 0x19441b2813f028a))) (q (q (w 0xc7c26886f50d52 0x283419e84e10aae 0x4ac58740eb8386 0x1c446480eb0f82) (w 0x60c44f80e10b8e 0x22d442e81c310fa 0x18442388910b22 0x1dfc0058037006a)) (q (w 0x2c01785468017 0x1fa4448400b806e 0x1e7c0db80d90056 0x231400588b50efe) (w 0xad201ac5470306 0x7ac3e0885d03aa 0x172437a88c90aae 0x1c403581450ca2))))) (q (q (q (q (w 0x2c43e88bd1122 0x36445a81b7006a 0x1e7c01581f70efe 0x128c004400b8306) (w 0x2e0058546806b 0x16e4180834b091d 0x106c5388b0f0b66 0x98201bc1f70ae2)) (q (w 0x7dc484406183ee 0x3660fb87ba80e3 0x2992070c1f710e9 0x7dc37e40eb83ee) (w 0x4fe0fb88788257 0xf4a0c1c1f7057d 0x7dc2da418783ee 0x8160fb83b283d7))) (q (q (w 0x15ba0efc1f703bd 0x7dc39e422383ee 0x9860fb82e2849f 0x56a13dc1f70835) (w 0x7dc160415b83ee 0x8760fb821c84ff 0x2a0fbc1f70479 0x6fa005c7a3027a)) (q (w 0x1a44237825b00de 0x1be2e5800b113e 0x7fa09ec24f05d9 0x1e8a0dfc8e10516) (w 0xac44f406f80de 0x78c0418148847b 0x9d412d813c8107 0x172c44f846f05b6)))) (q (q (q (w 0x21fa005c06f0016 0x2f404984251162 0x26ec072816110c6 0x13dc05381e9032e) (w 0x21fa037c1190392 0x188a05ecb87035a 0xf5a07ec10301fa 0x2e2437781038afe)) (q (w 0x5860db89d0827b 0xefa005ca5d0015 0xa542c78297009e 0x13e1388191031a) (w 0x1e920c6c1c5113d 0x64600588c90056 0x2c455817b1191 0xd0c10b860c82f7))) (q (q (w 0x5ea0cbc29d01f6 0xc245b5417b8b92 0x63445541ad8dce 0x1840b286d083c7) (w 0x14944f88221044e 0x5220b2c2c9066a 0x5942928a75048a 0x5960e882c9066a)) (q (w 0x2c455897d01b9 0x231400588ab09b2 0x10bc02540dd9122 0xac06e404b932a) (w 0xae00588c90f4a 0x9ec2b885350769 0xac15c800b0f4a 0xae2e4885d1192))))))) (q (q (q (q (q (q (w 0xaac0dd813d04c9 0x1a6298844700d2 0x24a421a84310339 0x1c4025816506da) (w 0x7443d282c9040e 0x232445581070f82 0x2c0bd84fd01d2 0x1fe03f81488097)) (q (w 0x211c05f86e904b9 0x136444888c50096 0x1ba2025c00b1156 0x1d644238b61017e) (w 0xea43e08083020e 0x217446484d90096 0x22440bd802b01d2 0x12e2e4800b1156))) (q (q (w 0xe0c5824083819a 0xbd43ef40dd88fe 0x226c02b85fd0292 0x1ba434b867711de) (w 0x13640df825d0dea 0x224429880e9117a 0x1f040e881010106 0x2c455802b020e)) (q (w 0x15e462817b10ba 0xd3418288fb0329 0x604582410183a2 0x19fc314806301c6) (w 0x3fc08281a70682 0x1c2c0ff81010f82 0x1ba4377865f11de 0x131c12e879f0dea)))) (q (q (q (w 0x81413187290966 0x3a445e887d0baa 0x231429884471156 0x2c3d281111122) (w 0x232402b884702f6 0x1724041802b10ba 0x3fe1d687a28107 0x41c3e0817b03a2)) (q (w 0x812082c00b1156 0x1ba4477882b0266 0x7ac3e0875916c2 0x217446482b9030e) (w 0x5ec2e4811189b2 0x2c455889101d2 0xac0418105108e 0x15a015c0cd10ba))) (q (q (w 0x23dc3e081d101fe 0x2c455885d02f6 0x740ac890e80af 0x18c0718b05070e) (w 0x4043e081a7026e 0x25f407487290966 0x8cc33d825502e2 0x108438588bf03fe)) (q (w 0x1ba437788d111de 0x21f446487a50cc2 0xac42e817b117a 0x12c298844709b2) (w 0x2c45588c50baa 0x7602b88471122 0x1f041b881af081d 0x77c44681db0eb2))))) (q (q (q (q (w 0x17b419486150f3e 0xac42e817b003a 0x2c45584d909fa 0x18ca00ec057108e) (w 0x76c3ac879f12fe 0x44407581eb01d2 0x1364448885d1192 0x15c423801d0b92)) (q (w 0x7600588ab02f6 0x171c11e402b8322 0xef200ec02b003a 0x131c3d2402b89b2) (w 0xac3cf804b9192 0x172400e800b1156 0x1ba40fd80be8057 0x13640de83210a0e))) (q (q (w 0x17240254057888e 0x7446280570f3e 0x22ac448802b108e 0x9dc17c40578016) (w 0x17541638225060e 0x7431687c1022e 0x5ec015884700ae 0x72459c807e80c7)) (q (w 0x18bc0bf407f822e 0x71444f807f0f82 0x211c00588ab003a 0x18c3cf817b0056) (w 0x2ab426b83ea80c7 0x1a7c374811b1872 0x24d42e6407f837a 0x135c33c40838242)))) (q (q (q (w 0x6f426c8c39155a 0x266a05fc07f11de 0x1c0c26c82870746 0x1aa446888ef0236) (w 0x164403f80bf0dea 0x18c43e88bd00ae 0x22ac00e81bd1122 0x1ec23c407f8016)) (q (w 0x2fe3f5802680f7 0x2fa071c35302a9 0x58c4a240bf89fa 0x21fc0c18061013e) (w 0x131c05f8093012a 0x227c59c807b01c6 0x1d6460c8117038a 0x5ec50680830f82))) (q (q (w 0x2244015884709b2 0x15c27e800b1156 0x1fc3cf801d00c6 0xac191804a8057) (w 0x1fc3cf800b003a 0x5a4030401d819a 0x6740cc8723014a 0x180a015c1cf03d2)) (q (w 0x74024404b88b6 0x2e3d1800b1156 0x94428b81fd0af9 0x2e52e800a803b) (w 0x2a024c4550011 0x21dc329400b8b8a 0x160426e85f880af 0x2dac267835080c7)))))) (q (q (q (q (q (w 0x14cc33a890280ff 0x215a041c4470826 0x39c4608c2d000a 0x3c45040938abe) (w 0x1b1c50e83d4801f 0xf340f340958c7e 0x704224807e817f 0x8541d08a7c80ff)) (q (w 0x7e41c1823f0e8e 0x14cc2b886371382 0x104c38f867700d6 0x24cc033807e819b) (w 0x62c42440678e3a 0x2ccc12f869880ff 0x6f4071cc39155a 0x3ae1ae876681cf))) (q (q (w 0x225a07fc4c30731 0x13dc0774101801e 0x126230804881df 0x1a6c21a84f70339) (w 0xd741e341058952 0x45e1c981e68223 0x46e443852d1109 0x22ba090c22b1149)) (q (w 0xc6444340938126 0x79c03980968267 0x12407080739576 0x1260248072812f) (w 0x1a6c148847707b5 0x1cfc01a40738ba6 0x10c425440358232 0xc08e813f094a)))) (q (q (q (w 0x177a001c3b10ba6 0x2c114411d876e 0x4f646982b6826f 0xb6c1db853f03cd) (w 0xa407f813f8ba6 0x526005846f04b6 0xce41b284c705a1 0xa400880a082ab)) (q (w 0x782050c00b0292 0x18041ad41598016 0xde4354829a82c7 0x1064192831d0dea) (w 0x3fc4e584d10a06 0x1364263879f037a 0x5960ac83390b22 0x10ca0b1c00b02c5))) (q (q (w 0x59442381698016 0x6f44b2416382c6 0x111c263879f0586 0x95c44888c50552) (w 0x2c0b184d902b2 0x7d453a416394ba 0x58e0b180b682cb 0x58e0b184bb05b9)) (q (w 0x2840b18a5d10b9 0x2c02180290292 0x28648688ac8053 0x526030800b06f9) (w 0xd7419882e10606 0x58e00585d30406 0x1564013417b915a 0x84416b81e700c2))))) (q (q (q (q (w 0xbc417587bf041e 0x5ec0f287a10df2 0x2304440833f0f86 0x224c45680290f02) (w 0x21220bdc00b0142 0x2c0bd817f8866 0xaa40a3817e82f7 0x176c22389030f1e)) (q (w 0x224c0bd8289118e 0x1e040e188c10142 0x1fa050c00b0052 0x1e0463f81478866) (w 0x2c05084810052 0xbec553866e8143 0x1a5c328894b06f6 0x176c1fe871f0d52))) (q (q (w 0x58a0bdc339036a 0x58e44982890a66 0x224c0b1817b02fd 0x22b425e890d0f42) (w 0xa446088810f02 0x28600580a1116e 0x2ecc1d081ef0a41 0x1a540f689bd0afe)) (q (w 0xce410582c705f6 0xa43c080a101f6 0x1c5456541638016 0x231c34987311126) (w 0xa43c080a102c6 0x104a0b1c00b0416 0x284017889304da 0x5fe0b180290f02)))) (q (q (q (w 0x49c01f83c91739 0x2f9c55382ff0b02 0xce43a58ac901b6 0x234434b86a901f6) (w 0x7c38d870b0e2a 0x1c7c32882a90cee 0x5fc463852f0bb6 0x284460888102c6)) (q (w 0x12040a380290f02 0x79a00fc00b0142 0x92412880450fb2 0x82c16382bd0b2a) (w 0x29cc0f3403f8016 0x8c4208801d0f96 0x174c16483c3066a 0x217c01f800b0416))) (q (q (w 0x1e8200ec8ad003e 0x230444081e5004e 0x1e843938904807f 0x22dc62e84bd06c2) (w 0x1c7c328835d007e 0xbc449806b0826 0xa4456801f0f02 0x8bc3b740a1803a)) (q (w 0x9fc0f3820d16ca 0x13dc05386f9079a 0x18543e181a10f42 0xcfc04181e5007e) (w 0x230444085d909fa 0x174c46382f308de 0x1b141af403f8016 0x9bc3ad803f116e))))))))) (q (q (q (q (q (q (q (q (w 0x1afc385890d1126 0x1c7c38e871b0cee 0x284463852f0bb6 0x11bc00f885f0f02) (w 0x7600e8029115a 0xb5410e86251599 0x22b400e88490bae 0x76005801f10be)) (q (w 0x7c42f84810109 0xf200ec00b003a 0x131c3ae814d1872 0x1db43bb856110f6) (w 0x1dac19c877d0ef2 0x23bc38f86a90976 0x2b2c38e89330e2a 0xac4030401f8efa))) (q (q (w 0x39c4698802807f 0x131c3c7878b053e 0x32422382670a0e 0x24cc38f86a9108a) (w 0x20fa042c00b0e3a 0x211456580850976 0xa44868770810b 0x3ae25980ea8143)) (q (w 0x2434445805d0271 0x49e48686ae80bb 0x11bc1ce86d9017d 0x163421c8436817f) (w 0xb941db84f70156 0xba416b80ff00c2 0x6dc05f87450016 0x1ecc3ec84c70f26)))) (q (q (q (w 0x2c093890d067e 0x3bc1e683a68273 0x75407f814789ee 0x84408680710e9a) (w 0x1ecc09c81f9041e 0x19dc486884f067e 0x176c02e871f0472 0x2c075812708de)) (q (w 0x243425d888880bb 0x56400e80a100ba 0x17448680c480bb 0x1b64123405d8016) (w 0xe8446f875f017e 0x174c237838313be 0x48c18a816c8143 0x126403880a70336))) (q (q (w 0xedc267875f0342 0x3fc12e873305ca 0x1c74499846f0966 0x1d742e984470bb6) (w 0x1ce405084c70e8a 0x3ac3be801f04de 0x1c54477871f0cee 0x1c6c385871d0d7e)) (q (w 0x22ec00585330bb6 0xa40ac805d003a 0x12ec3bb401f8016 0x7e00e8029003e) (w 0x215c26381e50f19 0x234c12c84828143 0x24cc3b680e70916 0x1aa40e1829b0e3a))))) (q (q (q (q (w 0x31629985db0e3e 0x1740ac80cd003d 0x131c50b4127803a 0xba209cc1c31296) (w 0x3bc10880e90262 0x2c23780ff028e 0xe0c3a2807101df 0x277443381d50742)) (q (w 0x131c3ce87830e76 0x4e405085d300ce 0x1ac237833f03ca 0x1c7c34b86a90eda) (w 0xf04029871d0d7e 0x14cc2ed871b0e16 0x20c2a740678016 0x2140e180c50bae))) (q (q (w 0x1c2c1e0805308de 0x19c29985db0e36 0x175c4f98082810b 0x11bc42d8833098e) (w 0x4942eb821c8107 0x496005878b0143 0xec42282d30001 0x199c06086410866)) (q (w 0xa94071836b140e 0x20c2638125036e 0x1ac0088067010a 0x1c7c33b86510eda) (w 0xf04029871d1266 0x14cc2ed871b0e16 0x7401481270016 0x60ac805d003e)))) (q (q (q (w 0x1db4299817b0275 0x9ec130836e8077 0x24c25d803a80a7 0x14cc2ed871511de) (w 0x18c442a403b8022 0x1d1c0918b3e80cf 0x11bc1c186d9017e 0xedc07f40838ba6)) (q (w 0x20c3a2807101de 0x1c9c3a987b903aa 0x14459879904de 0x7401d84c700ce) (w 0x19dc328869700d6 0x1c2c38e86bf0e3e 0x14cc00f85db0e36 0x49c000815900ba))) (q (q (w 0x2c3e2401f8016 0x74000801f0976 0x7e26387968003 0x21a43ba803b83ca) (w 0x31400f405d8022 0x1824029401f8022 0x17403f801f0676 0x484008877502b2)) (q (w 0xbc00e847b0266 0x7e00580290002 0x11ec19d82a902a9 0x230a017c0111152) (w 0x50c12188770d62 0x1340ad800880a7 0x1d440ea805300aa 0x844038810d0136)))))) (q (q (q (q (q (w 0x14e41bb87d503f2 0x6dc55e82a50d26 0x1edc01784c70f2e 0x1aa44348121067e) (w 0x23bc38f86770ca2 0x176c38e89330e2a 0x56400f88a90a5e 0x7400880010eea)) (q (w 0x4ca00fc00b0052 0x5a403f801f0076 0x564434812108f6 0x7400880010eea) (w 0x75c451401f8052 0x740088001003e 0x8b2008c7d10003 0x4200ec0010052))) (q (q (w 0x40c352401f81d6 0xbe19c894b0c22 0x1ac2e98433108e 0x14c442e82a90386) (w 0xc444888c5088e 0x564000801f0016 0x4400083d1003a 0x2c050401d94ba)) (q (w 0x1d640ea819a803f 0x184034816d0156 0x1d1425980ff00e2 0xba405f8ab505ae) (w 0xc444887d90e42 0x1e7c2e983cf116a 0x174c2ad403b8016 0x8445638729009b)))) (q (q (q (w 0x131c005846f0076 0x7c42384a70f82 0x224407588c5088e 0x2c1e788b50062) (w 0x740ac80290efe 0x745d480010022 0x166449140118022 0x10cc31b8847118a)) (q (w 0xc444884d90386 0x1dfc1e8800b0416 0x232400888ab0052 0x76000885d0002) (w 0xa1400c82591241 0x1944245829b028a 0xd5428186f50d52 0x21f445e84d90c3e))) (q (q (w 0x131c3cf81c300d6 0x1dfc00580311122 0x232400888ab0052 0xf4400e800110ba) (w 0xba200cc0011192 0x254c1da85b917c2 0x15c415c827b0bea 0x1c2200ec00b06b2)) (q (w 0x2c22384d90172 0x1e7c01dc1b7003f 0x56400e88c5098e 0x22ac00c83cf116a) (w 0x1dfc46480311122 0x2c00880010052 0x170442e400194ba 0x663f680608023))))) (q (q (q (q (w 0x200ec04300b5 0x170405b40298b82 0x93c09f830280a7 0x288c23782db03ce) (w 0x14e000805304b6 0x1e7c05e800b0789 0x1d64074893316da 0x86c18987350f82)) (q (w 0x136419c8c1d0b82 0x4008800111ee 0x52c0fa808c8023 0x16142a280e90ace) (w 0x95c05781b9054e 0x1560058001064e 0x12c2d2816501c9 0x143402a8759014e))) (q (q (w 0x1f040e984ed023e 0x12f43cf832700fa 0xbcc00084570406 0x9a425c84af0012) (w 0x12e00580290022 0x143422c80550eb1 0x1f040e984ed023e 0x12f43cf832700fa)) (q (w 0x17b4014804b0c2e 0x12e425780090002 0x2172008c01104d2 0x56402980110052) (w 0x59a008c00100b6 0x74008404b85b2 0x1652008c00b0002 0x1b143d5401d8016)))) (q (q (q (w 0x1562258a4680a7 0xa43cf835d004d 0x14c4035802e80b7 0x174c15481c3088e) (w 0x16c46281590022 0x12f445a80311122 0xbe00580290f3e 0x15f40c481931841)) (q (w 0x13456381f503e2 0x1f040e68027098a 0x11bc2f684a70c2a 0x231422380010022) (w 0x22d4018889100b6 0x1e7c017885d097a 0x79a013c00b0052 0x7427a8c170096))) (q (q (w 0x174c237853504ea 0x18c2ba402f8016 0x35c32888ef1276 0x274437a86e9019e) (w 0x231429889cd179a 0xbcc06480d1005e 0x5c40ac889100d6 0x9c00881b70062)) (q (w 0x9e00580291156 0x11bc01380531169 0x1492013c0291156 0xbe04780450776) (w 0x1d64166845b0145 0x136442e87c1035a 0xbc07d8c7f11ee 0x56429a8587003a))))))) (q (q (q (q (q (q (w 0x131425a80091122 0xc40088135004e 0x2a92017c00b0052 0x6842dc8373018e) (w 0x21740d680dd065e 0x1364660801f0c2a 0x3ec03585ed18fe 0x3d43e0853109fa)) (q (w 0x23140188891088e 0x9c0088001005e 0x7e005802902b2 0x16ac323857f0b45) (w 0xbe19c80fb0286 0x7e014801f066d 0x17c2017c1b5005d 0x11c45a4045836e))) (q (q (w 0x217447b87c1008a 0x7c3cf8535005e 0xc4448806b004e 0x2c014801102b2) (w 0xd146728726805f 0x11e0d98054808b 0x12e17980c90ad9 0xa8c2be8a430b9d)) (q (w 0x234406d804b04c6 0x291c323844311aa 0x1ac5d680fb0286 0x1364d683830a62) (w 0x15a422184070131 0xc6c06d8bb080a7 0xbcc06488d511a2 0x292c2cd8c4680ab)))) (q (q (q (w 0x1c9433686b70bde 0x5dc0bc805300aa 0x2eb407d80cf01ae 0x12a029c53100d6) (w 0x1af406d8c470886 0x193415188d511a2 0x14c6398ae90c8e 0x14c40358bad01f6)) (q (w 0x21fc027804080a7 0xba43ec82730b6e 0x7e428b81f10afa 0x11c3ac804d00a6) (w 0x17b400e89ad0706 0x24442988481117a 0x12e427680fb083e 0x22d403580450f82))) (q (q (w 0xbc46280010076 0x2244013801f0f3e 0xa400881590062 0x98c012401d8016) (w 0xbec070809f14a2 0xba43ec82d710fe 0xbcc064839d0a26 0x744888bad117a)) (q (w 0x191c46880db11aa 0x1143e084390886 0x3ec20f885d00d6 0x14c4385826f0eb2) (w 0x12e432686730d7a 0x2314000803b116a 0x9c00f879f005e 0x440ac80311122))))) (q (q (q (q (w 0x92020c00b0052 0x83c2e780258532 0x29c09882e903f2 0x10e41d084af0012) (w 0x24443e08a4707aa 0x22d425c841f008a 0x235400f879f0076 0x1c2c13787590c8e)) (q (w 0xbc46285310002 0x50c32686730d7a 0x9c07d815900d6 0xa401888910022) (w 0x1b7c2ce40478016 0xe8421b857f0bf6 0xbcc0648543055e 0x1c2c32388ef0a62))) (q (q (w 0x13603581430c9a 0x8c02582a315d1 0x134221863f01ae 0x12bc22c8009014e) (w 0x36c1378759008e 0x234433986bd0e16 0x50c323864d11aa 0x22f417980c908f6)) (q (w 0x13b42988bad01f6 0x1ac02287c10972 0x2314000803b116a 0x9c00f879f005e) (w 0x440ac80311122 0x502011c00b0052 0x1944387831b0616 0x1ae435f86bb0d2e)))) (q (q (q (w 0x1ac5d680fb0d82 0x1c1c2ce40478a62 0x1ab41c685690bde 0x33c06b81790c3a) (w 0x36c36186708097 0x193446888ef0e16 0x15fc0258c730c8e 0x116400480a7086e)) (q (w 0x2b741d083a5095e 0xbcc064847b0216 0x1ac5d6819701f6 0x6cc3ac84ed0a62) (w 0x36c36d849c8097 0x33c06b8173012a 0x14440128090809b 0x9600581f9041e))) (q (q (w 0x7c42be82730175 0x2405380250a36 0x19340208673095e 0x10e4221804d18e6) (w 0x6cc3ac80470096 0x11ec25c801d0046 0x22f417980c90bda 0x22d43e08531175a)) (q (w 0x1ac022803b1222 0x401788c5083e 0x3ec00f879f02b2 0xa401880271122) (w 0xa4366800b0022 0x772000ca5d0016 0x46005820b03de 0x44c2fb821f0031)))))) (q (q (q (q (q (w 0x76005807504a2 0x1f6400e820903cd 0xf8400ec2c90016 0xd64008861b0416) (w 0x1d02008c00b09fa 0x424008801f8002 0xc0f340118002 0x12843ed8397006a)) (q (w 0xe005854b0ba6 0xa011c00114dd 0xa6c09e400389fa 0x6f40738c39155a) (w 0x43788022804b 0x453d40278006 0x227c2e383e08053 0x1bc40058001004e))) (q (q (w 0x40e380010006 0x4b2001c0010212 0xb14001800106ae 0xa3c3ca40278002) (w 0x8542bf80250ba6 0x190c2fd8aef110a 0x1c7c34b86a90b86 0x1c74499871511de)) (q (w 0x176c38d870b05de 0x32419c80010d5e 0x4400180270046 0x13dc1088116804b) (w 0x1a0c17485b30b72 0x2c37c89530bea 0x401282c4804f 0x1dfa012c001025e)))) (q (q (q (w 0xc01288ab06ae 0x1bc33b81f6805f 0x2ad400487110056 0x159c2bd85791656) (w 0x1be401384b700f6 0xd943ac81bd0f3e 0xce446282a90e0a 0x13f41ac861b108e)) (q (w 0x1e7a015c00b0232 0x2cac2b3802707f2 0x1a94353870b1266 0x1f042e383e10056) (w 0xd6427e81b10c36 0x444f85310efe 0x224400588c5088e 0xc01288ab005e))) (q (q (w 0x10c3b440038022 0x4b400580118002 0xc00840258002 0x46000812d0016) (w 0x9e3bf804310b9 0xe00580030022 0x46000813714dd 0x139a015c3390195)) (q (w 0x250c25681bd096e 0x26a410a82350e5e 0x13642a5802b0942 0x12042e0810f0672) (w 0x14d4015402f8002 0x1704017811b0a66 0x409784810002 0x43a017c0030022))))) (q (q (q (q (w 0x2c1058001003a 0x8cc196401d8b82 0x46c564889b088e 0x6f435488ef0e16) (w 0x1c5438d82170a72 0x26a401589430e3e 0xf8c29782a90bb6 0x170419c810f0456)) (q (w 0x2c26c84810002 0xbc30d801d025e 0x41ac800309fa 0x145a006c003001a) (w 0x76005820b03e6 0xc000800d0319 0xc01380250007 0x31fc09740038016))) (q (q (w 0x341ae8894801b 0x22012c0030002 0x12a425085890292 0x79444285d30406) (w 0x228401281d90f2a 0x32444a88990b82 0xc000800d0022 0x107461440098016)) (q (w 0xeac4a58afd0d86 0x22008c7010386 0x26000812f0b86 0x2a340cf828d0031) (w 0x132415d81cb0256 0x21c10584b70d06 0x68c34d40198016 0x22143a784cf0032)))) (q (q (q (w 0x13f405880390c8a 0x228419c889d0386 0x419f87b50b82 0x9429782b2804b) (w 0x70c0008895113a 0x252c1548010804b 0x170c01240118386 0xc0068009025e)) (q (w 0x12141cf40098002 0x3600580010416 0x221410681e50f29 0x249c243820f00c2) (w 0x2264242827b0c12 0x34000833f0f6a 0x4428839f0016 0xc06480090b86))) (q (q (w 0x2b2006c001025e 0x18940f340258016 0xe841c085d10252 0x1ac12e89db099e) (w 0x12dc37c8049110a 0x444e813509fa 0x19843fd40278016 0x9407080268057)) (q (w 0x33c572402783aa 0x140c59a88770c46 0x6dc55e82a51276 0xac44a80270f2a) (w 0x24cc0118c9b0e9e 0x1c7c38e86510d7e 0x1ed40ac852f0bb6 0x226444e8851067e)))))))) (q (q (q (q (q (q (w 0x3400480010192 0x162004c5c30006 0x7401f400d955a 0xba403c82d704a2) (w 0x2c16f820b002a 0x12dc0128096803b 0x9e00581cd0df2 0x260008009025d)) (q (w 0xb1c0148bed1191 0xae00588c50416 0x42017c0090051 0x191c32788ef0d4e) (w 0x149c61c800d1666 0x2cd2006c1c30a06 0x188c11a889b04d6 0x24ec1c282a115fa))) (q (q (w 0x23bc35d894b154e 0x159435486970ca2 0x3437a86e90dda 0x22ac19c81111122) (w 0x70c017852d1192 0x231445e8001113e 0xc06488470056 0x13ac44f400d8012)) (q (w 0xda008c0090002 0x4400087a50c12 0x24462800d10ba 0x171c3cd88c8801b) (w 0x2314000889f0416 0x17c02b40118016 0x20418780c302be 0x100c0be886f10d6)))) (q (q (q (w 0x142426e844f080a 0x6dc37b83170a06 0x2c42015c3390e32 0x1a5c32885e5154e) (w 0xac37a85650d52 0x6dc45e83c10022 0x46000889f0672 0xa0433d88771659)) (q (w 0x1cd4192831d1296 0x5d41dc86a70d2a 0x22f400888910712 0x460db8001113e) (w 0x231427580010499 0x227c633801110ba 0x343cf81350002 0x240648003108e))) (q (q (w 0x132455a8018801b 0xe43e0875909d6 0x31fc4558591062e 0x2174000889f0672) (w 0x2ee436a803c8023 0x1b42b2801b157a 0x8640a280ed01ee 0x1bd408a40198386)) (q (w 0x6432786510d4e 0x10fc11b40198386 0x1e7c63380390032 0x70c19c86f70022) (w 0x444f813510ba 0x32400e83c1117a 0x3400488470006 0x1584567862a8023))))) (q (q (q (q (w 0x23bc3258933154e 0x1a8c353803311aa 0x252c37b80150d3e 0x3240e182a90672) (w 0x3445e8001113e 0x2c00488470006 0x138407888cc8033 0x1b5c3ac401b8356)) (q (w 0x227c00d87c1004e 0x762c888bd0002 0x226c32b815d031d 0x138407886f71106) (w 0x3cc0d58345094e 0x85c100823a8057 0x2c3c20c809d04a6 0xab431086670c72))) (q (q (w 0x19dc31e893b0166 0x113464d86f50ca2 0x1d640e080650556 0x34c01587c1004e) (w 0x6442e801d01be 0x32429688c91156 0x211c45e8001113e 0xc008800d0b22)) (q (w 0xa400581710012 0x2ad41ba401d8012 0x2c28c83970722 0x400d889e804f) (w 0x2af41c5401b917a 0x24cc2b08bb9159e 0x1a9c47789250c96 0x1bdc34f86a10d46)))) (q (q (q (w 0xaa40db83391296 0x1e7c1e088bd10ba 0x211c0068011003a 0x24000889f0006) (w 0xb6429c80268057 0x2c2c885b70b7a 0x6c3e088ab05d2 0x2b1c08240278016)) (q (w 0x9c107821100e2 0x14b4455802b03aa 0x1f0436b87590b22 0x227c00e8c670036) (w 0x3400881350002 0x240648003108e 0x444f85c70016 0x640ac40118012))) (q (q (w 0x146a00cc00910ba 0x2cf42e8401b8be6 0x2c1405d84cf0992 0x29400d8383005a) (w 0xdfc038806101b2 0x124c0e08759154a 0x417485b70b7a 0x94448806b09fa)) (q (w 0x2c3a00dc00b039a 0x6c10881e70482 0x129c3e085310df2 0x227c29688ab1192) (w 0x224422380010b22 0x319c0b0401b8016 0x1ac00c801b0f3e 0x227c001813502b2)))))) (w 0x4444888470002 0x240148009001a 0x394ba 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,213),(1,1491041),(2,139103321989175),(3,76472860089295311148228663),(5,53),(7,1013426472713093184),(9,9335137999663543255092),(10,8993513524),(15,2031741),(16,16979255381),(17,2064505),(33,12953264180),(40,72846562344928217310609460),(48,12483674284),(57,131956496589001),(59,8855450575808333291656),(68,110511187370024),(69,139102583947384),(73,1720443234557886550),(84,16712122408),(90,15033368672),(100,1491011),(102,76473450389609268541464601),(106,136905372737751),(124,65804249997893968256935446047940362281),(126,14647012062339440762884),(128,954831297166606400),(135,16913170556),(137,1044926384022028328),(141,963886881912619080),(142,118211392823449),(150,116558434082840),(155,16980516904),(167,116558836736030),(168,136353670103056),(169,1013420427614298152),(172,40),(180,183),(181,1139528367697166352),(183,1139543212849635529),(189,2454434036764945453804329382420505),(194,116561655308360),(212,2398292919408463626248),(235,139103322161238),(241,136353804877944),(247,16577232948),(257,16174653492),(261,11073388584),(265,1878034033922203674),(273,122060220391556),(293,864775246732394560),(296,1044931881580167208),(316,9334957791348426989593),(318,15033172053),(329,1080985970789261444),(354,117661972242518),(367,15638011944),(373,1458228),(379,19647332212727234408218646),(390,11806208975237504278545),(392,9334597489634342150199),(405,132506252402889),(420,14228062292),(459,127556838793268),(461,1139530566317678644),(485,1860034479222349855),(486,999917328870400135),(496,138546787024920),(521,206716306792489),(529,116558702518300),(564,36573843258877927512842257),(580,123159530381408),(593,1108005919286091926),(617,136351656353846),(662,8322211925),(780,1139528367697477686),(794,1139534415010627612),(852,3547457),(901,3481969),(939,136355548889173),(945,131955623403632),(1000,16912449656),(1018,64080484575676366804410393),(1021,626461737411345919634829664281),(1057,139103321096220),(1130,3383607),(1143,3383679),(1144,7822108621017824526366),(1171,140754468872379),(1184,210013029670967),(1231,47833118335007),(1305,16712081633),(1326,249),(1335,16913170553),(1341,136353669947512),(1430,170428664832022),(1533,905310946544763025),(1539,111225344864159681416273961),(1592,138550679609398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2600730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x5bc0eb80070235 0x249c03085890026 0x80c00083e10c0e 0x28cc44f85c10016) (w 0xc000889d112e 0x3600582ea8013 0xe5a008c00b03dd 0x2c1cd40138016)) (q (w 0x6e00580508033 0x80a00ec00b07c1 0x2c10540258016 0xa60058042804f) (w 0x9f2005c00b0029 0x18200ac0090006 0x4012801b0b12 0x181c0eb801b924e))) (q (q (w 0x171c00e852d0ae2 0x1d5a00ac0150012 0x26004801514ba 0x2d400180010911) (w 0x8c46440158006 0x8e00a80d5026e 0x8c00a80d5003d 0x22140bd8634803f)) (q (w 0x33444240239142 0xcac2e180011142 0x15c4303801a804b 0x6e06a80251192) (w 0x2400a801f0b82 0x6c06a800114f6 0x6e0048015003e 0x75c00385c30ff5)))) (q (q (q (w 0x540008a6f0002 0xd22003c01b0012 0x408781d70042 0x7e2e383488013) (w 0x6c00380090002 0x170c0804007802a 0x43b140098002 0x1e0038a5d118a)) (q (w 0x441d80d509a5 0xc003883f108a 0x6c30c8c708037 0x1e00380011076) (w 0x6200dc0010309 0x13c408e82230946 0x6a00cc5d30232 0x1c2c8801500e6))) (q (q (w 0x6942e188428037 0x104c38f86a906ca 0x1c1548339002a 0x6e00e801b02b2) (w 0x540008019029d 0xf342de800c8043 0x2e27880070016 0x400d80210259)) (q (w 0x55c109400d803a 0x5c07e8b2c8037 0x133c272829301f2 0x23bc46a85911282) (w 0xd94352870b0d3e 0x5e1548339034a 0x14c421e8581180d 0x5c18e801a8043))))) (q (q (q (q (w 0x1a84352870b0042 0x13043cf81a506ca 0x22443bf80190f82 0x32400e800d117a) (w 0x164400a807314ba 0x56400382a90672 0x24c2e18022801b 0x14bc2ed871511de)) (q (w 0x120400180c90002 0x1c2c8801500e6 0x6a200bc159001a 0x2c3e0401981e6) (w 0x1cc448806b0032 0x56400382a90b22 0x3400b801514ba 0x2600180090017))) (q (q (w 0x243e8800510b9 0x1600a8a5d0016 0x14000801f0b82 0x1dcc014824a800b) (w 0x69417b40098002 0x1ed414c8215020e 0x108c03b82510226 0x240a980890672)) (q (w 0xb7c44a8027025a 0x22143fa8001110a 0x16442e18001112a 0x260028015000e) (w 0x444f80110151 0x22c087400b804e 0x4002800d8b8e 0x5aa004c0090016)))) (q (q (q (w 0x1304211830d17f6 0x1a7c4cf87b511e2 0x225413c87730672 0x2fec23481508017) (w 0x1ed447884c10846 0x14e4009800b0796 0x3c13c83390ee6 0x14bc2ec8015021e)) (q (w 0x1444a8009000e 0x170c2e08001110a 0x260008348800f 0x1c00480010019) (w 0x141624007800a 0xc4453740098002 0x1c00180010012 0x2974002800103c6))) (q (w 0x20ec52e84d28007 0xb480030002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h74 h92 h94 h108 h110 h114 h115
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2600730 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4019,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z908 u50 50),Z1905,Z3301⟩,⟨⟨Z182,Z4099,Z182,Z182⟩,(R u21 Z1131 21),Z2170,Z3525⟩,⟨Z528,(R Z1388 u92 92),(R (R Z2457 u44 44) u46 46),Z3824⟩,⟨(R Z697 u46 46),(R u101 (R u65 Z1703 65) 101),(R u63 Z2814 63),Z3938⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u115 Z969 115),(R u37 Z1971 37),Z3319⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,Z1193,(R u110 (R u101 Z2310 101) 110),Z3615⟩,⟨Z550,Z1512,(R u115 (R Z2641 u113 113) 115),Z3866⟩,⟨Z777,Z1765,(R Z2884 u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1014 u28 28),Z2022,Z3412⟩,⟨⟨(R u1 Z408 1),Z4158,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,(R u110 Z2371 110),Z3660⟩,⟨(R (R Z589 u28 28) u44 44),(R u63 Z1569 63),(R u115 Z2680 115),Z3899⟩,⟨Z795,Z1818,(R u58 (R u57 Z2947 57) 58),Z3978⟩⟩,⟨⟨⟨Z156,Z4079,Z156,Z156⟩,(R u85 (R Z1075 u69 69) 85),Z2050,Z3465⟩,⟨Z475,Z1282,(R u63 Z2392 63),Z3724⟩,⟨Z645,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3920⟩,⟨Z819,Z1867,(R (R (R Z3101 u92 92) u108 108) u122 122),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R u101 Z1932 101),Z3305⟩,⟨⟨Z187,Z4105,Z187,Z187⟩,(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3566⟩,⟨Z532,(R Z1392 u92 92),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3828⟩,⟨(R (R Z718 u74 74) u94 94),Z1727,(R u115 Z2839 115),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u115 Z980 115),(R u101 Z1987 101),Z3325⟩,⟨⟨Z344,Z4129,Z344,Z344⟩,Z1200,(R u101 Z2317 101),Z3619⟩,⟨Z556,Z1519,(R u115 (R Z2646 u113 113) 115),Z3875⟩,⟨Z783,(R Z1791 u51 51),Z2906,Z3964⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u92 92),Z2029,Z3433⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,(R u110 Z2375 110),Z3666⟩,⟨(R (R Z612 u74 74) u92 92),Z1582,(R u114 Z2684 114),Z3904⟩,⟨Z804,Z1825,(R u58 (R u57 Z2953 57) 58),Z3983⟩⟩,⟨⟨⟨Z160,Z4083,Z160,Z160⟩,(R u21 Z1080 21),Z2056,Z3505⟩,⟨Z512,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u63 Z2401 63),Z3758⟩,⟨Z660,Z1641,Z2767,Z3924⟩,⟨Z823,(R u37 Z1879 37),(R u121 Z3138 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z929 114),(R u101 Z1937 101),Z3309⟩,⟨⟨Z261,Z4111,Z261,Z261⟩,(R u85 Z1168 85),(R Z2218 u108 108),Z3575⟩,⟨Z541,(R (R Z1470 u25 25) u61 61),(R u114 Z2580 114),Z3832⟩,⟨Z749,(R u114 Z1750 114),Z2859,Z3948⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4048,(R Z87 u74 74),(R Z87 u74 74)⟩,Z989,(R u101 Z1998 101),Z3337⟩,⟨⟨Z359,Z4136,Z359,Z359⟩,Z1213,(R u110 Z2358 110),Z3644⟩,⟨Z560,Z1554,Z2666,Z3882⟩,⟨Z787,(R u115 Z1799 115),Z2911,Z3968⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u92 92),Z2042,Z3439⟩,⟨Z462,Z1230,Z2383,Z3680⟩,⟨(R (R Z616 u92 92) u108 108),Z1591,(R u114 Z2688 114),Z3908⟩,⟨Z809,(R Z1839 u44 44),(R u121 Z3029 121),Z3987⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,(R u85 Z1105 85),(R u121 Z2096 121),Z3510⟩,⟨Z517,(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),Z2415,Z3762⟩,⟨Z671,(R (R Z1655 u92 92) u94 94),(R u114 Z2790 114),Z3928⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R u110 Z3192 110),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4034,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,Z1958,(R Z3313 u127 127)⟩,⟨⟨(R Z296 u69 69),Z4118,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,Z2222,Z3591⟩,⟨Z545,(R Z1496 u94 94),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3861⟩,⟨Z773,(R u114 Z1755 114),Z2869,Z3952⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4053,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1008,Z2011,Z3384⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,Z1218,(R u110 Z2366 110),Z3653⟩,⟨Z567,(R u63 Z1560 63),(R u115 (R u114 Z2676 114) 115),Z3895⟩,⟨Z791,Z1809,(R u121 Z2940 121),Z3972⟩⟩,⟨⟨⟨Z150,Z4074,Z150,Z150⟩,(R u85 Z1064 85),Z2046,Z3451⟩,⟨Z471,(R u121 Z1271 121),(R u63 Z2388 63),Z3716⟩,⟨Z622,Z1606,Z2693,Z3915⟩,⟨Z814,(R Z1844 u44 44),Z3052,Z3992⟩⟩,⟨⟨⟨Z177,Z4095,Z177,Z177⟩,(R u85 Z1112 85),Z2112,Z3517⟩,⟨Z521,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2429 u127 127),Z3817⟩,⟨Z683,(R u37 (R u1 Z1666 1) 37),(R u114 Z2796 114),Z3934⟩,⟨Z883,(R u101 Z1896 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R u37 Z1906 37),Z3302⟩,⟨⟨Z184,Z4100,Z184,Z184⟩,(R u21 Z1133 21),Z2188,Z3545⟩,⟨Z529,(R Z1389 u92 92),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3825⟩,⟨(R u110 Z701 110),Z1712,(R u63 Z2815 63),Z3940⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z1983,Z3321⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,Z1195,(R u110 (R u101 Z2311 101) 110),Z3616⟩,⟨Z551,Z1513,(R u115 (R Z2642 u113 113) 115),Z3868⟩,⟨Z778,Z1770,(R Z2885 u64 64),Z3961⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),Z2023,Z3424⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,(R u110 Z2372 110),Z3661⟩,⟨(R (R Z590 u28 28) u44 44),(R u63 Z1571 63),(R u115 Z2681 115),Z3900⟩,⟨Z796,Z1819,(R u58 (R u57 Z2949 57) 58),Z3979⟩⟩,⟨⟨⟨Z157,Z4080,Z157,Z157⟩,Z1076,Z2052,Z3471⟩,⟨Z476,Z1288,(R u63 Z2394 63),Z3735⟩,⟨Z647,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3921⟩,⟨Z820,(R Z1868 u108 108),(R (R (R Z3102 u92 92) u108 108) u122 122),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z924 114),(R u110 (R u101 Z1933 101) 110),Z3306⟩,⟨⟨Z188,Z4108,Z188,Z188⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3570⟩,⟨Z533,Z1393,(R u110 Z2465 110),Z3829⟩,⟨Z724,(R Z1735 u50 50),Z2842,Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u115 Z981 115),(R u101 Z1995 101),Z3327⟩,⟨⟨Z346,Z4130,Z346,Z346⟩,Z1201,(R u101 Z2320 101),Z3620⟩,⟨Z557,Z1524,Z2647,Z3878⟩,⟨Z784,Z1796,Z2907,Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,Z2030,Z3434⟩,⟨(R u65 Z450 65),Z1227,(R u110 Z2377 110),Z3668⟩,⟨(R (R Z613 u74 74) u108 108),Z1584,(R u114 Z2685 114),Z3905⟩,⟨Z805,Z1828,(R u58 (R u57 Z2956 57) 58),Z3984⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,(R u21 Z1081 21),Z2057,Z3506⟩,⟨Z513,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),Z2409,Z3759⟩,⟨(R Z666 u69 69),Z1642,Z2768,Z3925⟩,⟨Z825,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z930,(R u101 Z1938 101),Z3310⟩,⟨⟨Z284,Z4112,Z284,Z284⟩,(R u85 Z1169 85),(R Z2219 u108 108),Z3577⟩,⟨Z542,(R u85 Z1487 85),(R u114 Z2583 114),Z3854⟩,⟨Z762,(R u114 Z1752 114),Z2862,Z3949⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z995,(R u101 Z1999 101),Z3339⟩,⟨⟨Z378,Z4137,Z378,Z378⟩,Z1215,(R u110 Z2361 110),Z3645⟩,⟨Z564,(R u63 Z1557 63),Z2667,Z3883⟩,⟨Z788,Z1800,(R u121 Z2935 121),Z3969⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,(R u21 Z1044 21),Z2043,Z3445⟩,⟨Z463,Z1231,(R u63 Z2385 63),Z3689⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z1596,(R u114 Z2689 114),Z3909⟩,⟨Z810,(R Z1840 u44 44),(R u121 (R u115 Z3039 115) 121),Z3988⟩⟩,⟨⟨⟨Z174,Z4092,Z174,Z174⟩,(R u85 Z1106 85),(R u121 Z2100 121),Z3512⟩,⟨Z518,Z1341,Z2417,Z3763⟩,⟨Z672,(R Z1656 u94 94),(R u114 Z2791 114),Z3929⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R u110 Z3198 110),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z959 u51 51),(R u37 Z1959 37),(R Z3315 u127 127)⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1187,Z2276,Z3602⟩,⟨Z546,Z1501,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3862⟩,⟨Z774,(R u114 Z1757 114),Z2875,Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1010 u28 28),Z2016,Z3390⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,Z1219,(R u110 Z2367 110),Z3654⟩,⟨Z576,(R u63 Z1562 63),(R u115 (R u114 Z2677 114) 115),Z3896⟩,⟨Z792,(R u115 Z1810 115),(R u121 Z2941 121),Z3975⟩⟩,⟨⟨⟨Z151,Z4075,Z151,Z151⟩,(R u85 Z1066 85),Z2047,Z3452⟩,⟨Z472,(R u121 Z1274 121),Z2389,Z3719⟩,⟨(R Z642 u5 5),Z1609,Z2700,Z3916⟩,⟨Z815,Z1845,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z178,Z4096,Z178,Z178⟩,(R Z1128 u94 94),Z2117,Z3521⟩,⟨Z522,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2432 u127 127),Z3820⟩,⟨Z688,(R u37 (R u1 Z1672 1) 37),(R u114 Z2797 114),Z3935⟩,⟨Z894,(R u101 Z1898 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u37 Z1909 37),Z3303⟩,⟨⟨Z185,Z4103,Z185,Z185⟩,(R u21 Z1142 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3546⟩,⟨Z530,(R Z1390 u92 92),(R (R Z2459 u46 46) u64 64),Z3826⟩,⟨(R u110 Z706 110),Z1723,(R Z2829 u51 51),Z3942⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u115 Z971 115),(R u101 Z1985 101),Z3322⟩,⟨⟨Z334,Z4127,Z334,Z334⟩,Z1197,(R u101 Z2313 101),Z3617⟩,⟨Z554,Z1514,(R u115 (R Z2643 u113 113) 115),Z3873⟩,⟨Z780,Z1774,Z2900,Z3962⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,Z2025,Z3427⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4162,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1224,(R u110 Z2373 110),Z3663⟩,⟨(R (R Z591 u28 28) u44 44),(R u63 Z1572 63),(R u115 Z2682 115),Z3901⟩,⟨Z797,Z1822,(R u58 (R u57 Z2950 57) 58),Z3981⟩⟩,⟨⟨⟨Z158,Z4081,Z158,Z158⟩,(R u21 Z1077 21),Z2053,Z3491⟩,⟨Z477,Z1305,(R u63 Z2398 63),Z3737⟩,⟨Z656,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3922⟩,⟨Z821,(R Z1869 u108 108),(R (R (R Z3104 u92 92) u108 108) u122 122),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z925 114),(R u101 Z1935 101),Z3307⟩,⟨⟨Z190,Z4109,Z190,Z190⟩,(R u85 Z1159 85),(R (R Z2196 u41 41) u59 59),Z3572⟩,⟨Z538,(R u21 Z1449 21),(R Z2486 u108 108),Z3830⟩,⟨Z730,(R Z1737 u50 50),(R u115 Z2851 115),Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u115 Z982 115),(R u101 Z1996 101),Z3328⟩,⟨⟨(R Z349 u69 69),Z4131,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1202,(R u101 Z2322 101),Z3632⟩,⟨Z558,Z1525,Z2664,Z3880⟩,⟨Z785,(R u115 Z1797 115),Z2908,Z3966⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1039 u92 92),Z2031,Z3436⟩,⟨(R Z455 u74 74),Z1228,(R u110 Z2379 110),Z3670⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z1585,(R u114 Z2686 114),Z3906⟩,⟨Z806,Z1831,(R u121 (R u115 Z3027 115) 121),Z3985⟩⟩,⟨⟨⟨Z164,Z4085,Z164,Z164⟩,(R u21 Z1085 21),Z2058,Z3508⟩,⟨Z515,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2412,Z3760⟩,⟨(R Z669 u69 69),(R (R Z1653 u92 92) u94 94),Z2769,Z3926⟩,⟨Z830,(R u101 Z1889 101),Z3158,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,(R u110 (R u101 Z1939 101) 110),(R Z3311 u127 127)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u85 Z1170 85),(R Z2220 u108 108),Z3578⟩,⟨Z543,(R u85 Z1490 85),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3858⟩,⟨Z771,Z1753,Z2865,Z3950⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4051,(R u1 Z90 1),(R u1 Z90 1)⟩,Z996,(R u101 Z2000 101),Z3341⟩,⟨⟨Z379,Z4138,Z379,Z379⟩,Z1216,(R u110 Z2362 110),Z3651⟩,⟨Z565,Z1558,(R u115 (R u114 Z2674 114) 115),Z3885⟩,⟨Z789,(R u115 Z1801 115),(R u121 Z2937 121),Z3970⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),Z2044,Z3446⟩,⟨Z466,(R u121 Z1265 121),Z2386,Z3708⟩,⟨Z618,(R Z1601 u127 127),Z2690,Z3913⟩,⟨Z811,(R Z1842 u44 44),(R u121 (R u115 Z3040 115) 121),Z3989⟩⟩,⟨⟨⟨Z175,Z4093,Z175,Z175⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3514⟩,⟨Z519,Z1358,Z2421,Z3764⟩,⟨Z674,(R (R Z1658 u92 92) u94 94),(R u114 Z2792 114),Z3930⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R (R Z3206 u94 94) u122 122),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4036,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z962 u51 51),(R u37 Z1961 37),Z3317⟩,⟨⟨(R Z326 u5 5),Z4120,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1189,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3613⟩,⟨Z547,Z1503,(R (R u114 Z2593 114) u122 122),Z3863⟩,⟨Z775,(R u114 Z1758 114),(R Z2880 u64 64),Z3957⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1011 u28 28),Z2017,Z3399⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,Z1220,(R u110 Z2368 110),Z3656⟩,⟨(R Z586 u28 28),(R u63 Z1563 63),(R u115 Z2678 115),Z3897⟩,⟨Z793,(R u115 Z1811 115),(R u121 Z2944 121),Z3976⟩⟩,⟨⟨⟨Z152,Z4076,Z152,Z152⟩,(R u85 Z1068 85),Z2048,Z3454⟩,⟨Z473,(R u121 Z1277 121),(R u63 Z2390 63),Z3721⟩,⟨(R Z643 u5 5),Z1614,(R u37 (R u21 Z2710 21) 37),Z3918⟩,⟨Z816,(R Z1865 u108 108),(R (R Z3099 u108 108) u122 122),Z3994⟩⟩,⟨⟨⟨Z180,Z4097,Z180,Z180⟩,Z1129,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3522⟩,⟨Z524,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2435,Z3821⟩,⟨(R Z693 u46 46),(R u101 (R u65 Z1692 65) 101),Z2803,Z3936⟩,⟨Z897,(R u101 Z1901 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z922 114),(R Z1931 u46 46),Z3304⟩,⟨⟨Z186,Z4104,Z186,Z186⟩,(R u21 Z1144 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3564⟩,⟨Z531,(R Z1391 u92 92),(R (R Z2460 u44 44) u64 64),Z3827⟩,⟨(R u110 Z712 110),Z1725,(R u115 Z2838 115),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u115 Z972 115),(R u101 Z1986 101),Z3323⟩,⟨⟨Z335,Z4128,Z335,Z335⟩,Z1199,(R u101 Z2316 101),Z3618⟩,⟨Z555,Z1516,(R u115 (R Z2644 u113 113) 115),Z3874⟩,⟨Z781,(R Z1788 u51 51),Z2903,Z3963⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1022,Z2028,Z3432⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R u110 Z2374 110),Z3665⟩,⟨Z596,Z1580,(R u115 Z2683 115),Z3903⟩,⟨Z799,Z1824,(R u58 (R u57 Z2952 57) 58),Z3982⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,(R u21 Z1078 21),Z2054,Z3495⟩,⟨Z480,(R (R Z1309 u25 25) u28 28),(R u63 Z2399 63),Z3756⟩,⟨Z657,(R (R Z1632 u28 28) u64 64),Z2753,Z3923⟩,⟨Z822,(R Z1870 u108 108),(R u121 Z3137 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z927 114),(R u110 (R u101 Z1936 101) 110),Z3308⟩,⟨⟨Z191,Z4110,Z191,Z191⟩,(R u85 Z1166 85),(R Z2217 u108 108),Z3574⟩,⟨Z539,(R u21 Z1455 21),(R u114 Z2579 114),Z3831⟩,⟨Z747,Z1749,(R Z2856 u127 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4047,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,(R u101 Z1997 101),Z3333⟩,⟨⟨Z353,Z4135,Z353,Z353⟩,Z1205,(R u110 Z2356 110),Z3635⟩,⟨Z559,Z1553,Z2665,Z3881⟩,⟨Z786,Z1798,Z2909,Z3967⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1040 u92 92),Z2034,Z3437⟩,⟨Z460,Z1229,Z2382,Z3677⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z1587,(R u114 Z2687 114),Z3907⟩,⟨Z808,Z1837,(R u121 Z3028 121),Z3986⟩⟩,⟨⟨⟨Z172,Z4086,Z172,Z172⟩,(R u85 Z1103 85),(R u121 Z2093 121),Z3509⟩,⟨Z516,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2413,Z3761⟩,⟨(R Z670 u69 69),(R (R Z1654 u92 92) u94 94),(R Z2778 u50 50),Z3927⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,Z941,(R u101 Z1941 101),(R Z3312 u127 127)⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,(R u85 Z1171 85),(R Z2221 u108 108),Z3579⟩,⟨Z544,(R u85 Z1493 85),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3860⟩,⟨Z772,(R u114 Z1754 114),Z2866,Z3951⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,Z999,Z2009,Z3351⟩,⟨⟨Z400,Z4139,Z400,Z400⟩,Z1217,(R u110 Z2365 110),Z3652⟩,⟨Z566,Z1559,(R u115 (R u114 Z2675 114) 115),Z3886⟩,⟨Z790,(R u115 Z1808 115),(R u121 Z2938 121),Z3971⟩⟩,⟨⟨⟨Z149,Z4073,Z149,Z149⟩,(R u85 Z1060 85),Z2045,Z3449⟩,⟨Z470,(R u121 Z1268 121),Z2387,Z3710⟩,⟨Z621,(R Z1605 u127 127),Z2692,Z3914⟩,⟨Z813,(R Z1843 u44 44),(R u121 Z3041 121),Z3991⟩⟩,⟨⟨⟨Z176,Z4094,Z176,Z176⟩,(R u85 Z1109 85),(R u121 Z2106 121),Z3515⟩,⟨Z520,(R (R Z1362 u25 25) u28 28),Z2426,Z3816⟩,⟨Z682,Z1659,Z2794,Z3931⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R u63 Z3231 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u37 Z1970 37),Z3318⟩,⟨⟨Z331,Z4121,Z331,Z331⟩,Z1191,(R u110 (R u101 Z2304 101) 110),Z3614⟩,⟨Z548,Z1511,(R u115 Z2630 115),Z3864⟩,⟨Z776,Z1760,(R Z2881 u64 64),Z3958⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1013 u28 28),Z2019,Z3408⟩,⟨⟨Z405,Z4157,Z405,Z405⟩,Z1221,(R u110 Z2369 110),Z3658⟩,⟨(R (R Z588 u28 28) u44 44),(R u63 Z1566 63),(R u115 Z2679 115),Z3898⟩,⟨Z794,Z1813,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3977⟩⟩,⟨⟨⟨Z155,Z4077,Z155,Z155⟩,(R u85 Z1073 85),Z2049,Z3458⟩,⟨Z474,(R u121 Z1280 121),Z2391,Z3722⟩,⟨(R Z644 u5 5),(R Z1627 u28 28),(R u37 (R u21 Z2716 21) 37),Z3919⟩,⟨Z817,(R Z1866 u108 108),(R (R Z3100 u92 92) u122 122),Z3995⟩⟩,⟨⟨⟨Z181,Z4098,Z181,Z181⟩,(R u21 Z1130 21),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3524⟩,⟨Z525,(R (R Z1366 u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3823⟩,⟨(R Z694 u46 46),(R u101 (R u65 Z1698 65) 101),Z2806,Z3937⟩,⟨(R Z906 u50 50),(R u101 (R Z1904 u69 69) 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
