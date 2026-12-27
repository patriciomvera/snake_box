import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2673120 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 548899) (lf 286725) (lf 286725)) (lf 12953329809) (lf 1581121) (lf 1108016365720617126)) (node (node (lf 11342520455) (lf 15301640259) (lf 11342520455) (lf 11342520455)) (lf 26940786647049) (lf 12175328519692063703106) (lf 2023603)) (node (lf 10182836931262867980292) (lf 35737416605737) (lf 1728595) (lf 3244301)) (node (lf 10537361555) (lf 8254890043) (lf 16980353229) (lf 3309933))) (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 1351843) (lf 9445602264933595480224) (lf 68726792429645)) (node (node (lf 95118293049477) (lf 125359358771296) (lf 95118293049477) (lf 95118293049477)) (lf 483375) (lf 14832771277) (lf 16577650871)) (node (lf 12147925125) (lf 11879686289) (lf 134155184144532) (lf 3309861)) (node (lf 121506572230797) (lf 35738221977645) (lf 15101321423) (lf 105562780467216))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 1613957) (lf 13503516619794991923246)) (node (lf 44531361882121) (lf 7315234853) (lf 7449731087) (lf 68726725247036)) (node (lf 12282175639) (lf 12282388627) (lf 6376087635) (lf 3309885)) (node (lf 12819062935) (lf 103916399665309) (lf 1153045214564941984) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 12214689846) (lf 13355901063) (lf 13355901063)) (lf 100617059377319) (lf 118211393151111) (lf 1153052362329948336)) (node (lf 12013707411) (lf 4228243495) (lf 15101206735) (lf 7382745150)) (node (lf 144128933447761928) (lf 1499191) (lf 68725987057693) (lf 3178833)) (node (lf 53328528777241) (lf 35738356244535) (lf 1099004218327990436) (lf 13087506460)))) (node (node (node (node (lf 548871) (lf 14362001443) (lf 548871) (lf 548871)) (lf 106113677893785) (lf 35738289143856) (lf 827433)) (node (node (lf 10268778629) (lf 876611) (lf 10268778629) (lf 10268778629)) (lf 92919941079177) (lf 1695939) (lf 1859795)) (node (lf 99516339626131) (lf 11215908654132681342992) (lf 1761491) (lf 3277077)) (node (lf 14698111123) (lf 12685107355) (lf 1826911) (lf 3309935))) (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 565315) (lf 15906676941)) (node (node (lf 918828892453732493) (lf 138553498501216) (lf 918828892453732493) (lf 918828892453732493)) (lf 1417379) (lf 13758931085) (lf 8389615675)) (node (lf 47830433718291) (lf 12953460881) (lf 47834259308566) (lf 3309863)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 1843297) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 125905692565637) (lf 15369543813) (lf 1076488969238724782)) (node (lf 114908697043081) (lf 11879686285) (lf 16040730831) (lf 139104127525053)) (node (lf 118209782161559) (lf 32988906012692) (lf 14832853147) (lf 3309887)) (node (lf 12819030159) (lf 106115557138589) (lf 1859683) (lf 125354526933016))) (node (node (node (lf 13745036271623) (lf 13087801408) (lf 13745036271623) (lf 13745036271623)) (lf 127005875314855) (lf 13356277897) (lf 1007667)) (node (lf 12013756563) (lf 12819243183) (lf 123709085573265) (lf 17248821441)) (node (lf 17593863929864) (lf 30239925518358) (lf 15101305051) (lf 3227987)) (node (lf 35736342700049) (lf 4362592303) (lf 7449927751) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 106115691421857) (lf 909419)) (node (node (lf 11342585993) (lf 16912449603) (lf 11342585993) (lf 11342585993)) (lf 792726454291169416) (lf 1925339) (lf 16980549861)) (node (lf 99516339658901) (lf 106114751783057) (lf 14430134419) (lf 3211543)) (node (lf 33537319477269) (lf 12550824091) (lf 6510338135) (lf 3219847))) (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (lf 55528894341157) (lf 1614019) (lf 15906480301)) (node (node (lf 11745239183) (lf 138553766936676) (lf 11745239183) (lf 11745239183)) (lf 1532067) (lf 1695823) (lf 16980598971)) (node (lf 47832446984211) (lf 3959857203) (lf 1108007568553951382) (lf 3260715)) (node (lf 8117414157133615890572) (lf 68723570810909) (lf 53332622835744) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (lf 8412526040113556504708) (lf 12027736546106338197510) (lf 16040730801)) (node (lf 7674638256168252850312) (lf 15906218149) (lf 13893165199) (lf 9445872513899808129212)) (node (lf 12282159239) (lf 103915996881045) (lf 16846119067) (lf 3293511)) (node (lf 999887088542466190) (lf 139101174472861) (lf 8634112179769926238370) (lf 138548666662936))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298439) (lf 114362498449544) (lf 2023669)) (node (lf 15944596496403) (lf 11745419407) (lf 14027432081) (lf 3195139)) (node (lf 87971199107220) (lf 855784546461073558) (lf 14832853149) (lf 3277149)) (node (lf 10625756950164750401552) (lf 106115691405495) (lf 61029808136231) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 876579) (lf 1204359) (lf 1204359)) (lf 303139) (lf 141300197728417) (lf 1958123)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 368675) (lf 7315529805) (lf 16443547829)) (node (lf 12147957909) (lf 97318390276241) (lf 120960373522580) (lf 3293467)) (node (lf 3394345040695296950284) (lf 35738222026781) (lf 123710025195735) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 1613893) (lf 9298226494919463764140)) (node (node (lf 13892968591) (lf 16912449643) (lf 13892968591) (lf 13892968591)) (lf 3288703013) (lf 6375989319) (lf 68727664902236)) (node (lf 10268893331) (lf 12282405043) (lf 1794139) (lf 3211569)) (node (lf 14966595735) (lf 95509714816837451367415836) (lf 123709890896033) (lf 92369177608216))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 15503909063) (lf 17248690353)) (node (lf 5570224147) (lf 1433647) (lf 1712209) (lf 7449862207)) (node (lf 1253401) (lf 1098981675319574676) (lf 53332555816989) (lf 3244363)) (node (lf 999903581216882830) (lf 139100905906333) (lf 486444291670442020) (lf 98966515908636))) (node (node (node (lf 92918464454791) (lf 14362001475) (lf 92918464454791) (lf 92918464454791)) (lf 1384489) (lf 13960249480) (lf 2007219)) (node (lf 29139004497941) (lf 8781505959783715618958) (lf 1843409) (lf 3293443)) (node (lf 1269787) (lf 1107989974220062870) (lf 15101304989) (lf 3342691)) (node (lf 15100813469) (lf 12953575599) (lf 1108016365720846534) (lf 12214255651))))) (node (node (node (node (node (lf 548869) (lf 1597475) (lf 548869) (lf 548869)) (lf 15100813457) (lf 35738356260897) (lf 9076870067985174806694)) (node (node (lf 84122371432581) (lf 15302418532) (lf 84122371432581) (lf 84122371432581)) (lf 3288670217) (lf 1695949) (lf 2056419)) (node (lf 86321931657363) (lf 35737416605713) (lf 6107619411) (lf 3244303)) (node (lf 12550643867) (lf 4501284810151336230938) (lf 14832738461) (lf 3211631))) (node (node (node (lf 873787397950718084) (lf 16912769148) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368227) (lf 1153027620231053472) (lf 68726792429613)) (node (node (lf 112710479093893) (lf 126458870415456) (lf 112710479093893) (lf 112710479093893)) (lf 483363) (lf 15906513101) (lf 2056315)) (node (lf 6641530511650192507012) (lf 106114751733905) (lf 1761367) (lf 3211559)) (node (lf 121508719730843) (lf 35738221977629) (lf 14967070935) (lf 9664225296))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 15369543813) (lf 16040911055)) (node (lf 2951623176328392572936) (lf 7315365933) (lf 4058707078566841466894) (lf 139105067180221)) (node (lf 14429659287) (lf 12550824083) (lf 4501428942933745877018) (lf 3162431)) (node (lf 14966546583) (lf 139100906021045) (lf 9445746397716005126304) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 15772074038) (lf 13356032135) (lf 13356032135)) (lf 96218610196615) (lf 127008023044231) (lf 140753461969072)) (node (lf 14161191059) (lf 7449468967) (lf 1712335) (lf 17249050849)) (node (lf 17593863946260) (lf 34638307680279) (lf 68725718491165) (lf 3211601)) (node (lf 35736342732817) (lf 4362592315) (lf 9003074083391570215076) (lf 117658213859356)))) (node (node (node (node (lf 286739) (lf 14362632278) (lf 286739) (lf 286739)) (lf 123705863938201) (lf 35738289143840) (lf 197918938923048)) (node (node (lf 11342520453) (lf 1925187) (lf 11342520453) (lf 11342520453)) (lf 97318121808009) (lf 1794255) (lf 1859763)) (node (lf 10537312403) (lf 106114751783081) (lf 1794259) (lf 3293461)) (node (lf 981886983818403986) (lf 16845873339) (lf 53332690034775) (lf 3342703))) (node (node (node (lf 2483101701) (lf 11274838056) (lf 2483101701) (lf 2483101701)) (lf 29140078370853) (lf 581699) (lf 15906676909)) (node (node (lf 918828892453707908) (lf 126459138850916) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 15906611405) (lf 1007707)) (node (lf 30238247673863) (lf 7084346957107568115856) (lf 51682885550102) (lf 3162411)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 53332690051105) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 125906229436549) (lf 1630279) (lf 16040960209)) (node (lf 6493974569610265067656) (lf 15906250925) (lf 14027448463) (lf 9445872513900345131228)) (node (lf 12282159251) (lf 29140413874196) (lf 16846151899) (lf 3326271)) (node (lf 14966513807) (lf 139101174472885) (lf 6913040483) (lf 126454038577176))) (node (node (node (lf 22541129293831) (lf 117660629778496) (lf 22541129293831) (lf 22541129293831)) (lf 127004935774343) (lf 14027382921) (lf 811091)) (node (lf 14161240211) (lf 11879702671) (lf 14027448465) (lf 141304157438144)) (node (lf 88520954929289) (lf 34088551759894) (lf 139103322218715) (lf 3277139)) (node (lf 53328528744465) (lf 4228341815) (lf 7449927719) (lf 10469859356)))) (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 106115691323553) (lf 876643)) (node (node (lf 11342651529) (lf 16913031292) (lf 11342651529) (lf 11342651529)) (lf 92919873962120) (lf 1053962173398220994) (lf 2072821)) (node (lf 10537345173) (lf 12953460911) (lf 14832672917) (lf 3227927)) (node (lf 51129505521685) (lf 9224227824150620029082) (lf 6510338127) (lf 83572547584016))) (node (node (node (lf 10000343173) (lf 125355600674856) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 1630403) (lf 139104127590605)) (node (node (lf 13892722831) (lf 15435915366) (lf 13892722831) (lf 13892722831)) (lf 1925307) (lf 5436465223) (lf 16846119099)) (node (lf 47832446984199) (lf 3557187603) (lf 1108003719927611542) (lf 3309867)) (node (lf 10805797015) (lf 68723570745373) (lf 53332488618016) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 14430101703) (lf 17248919761)) (node (lf 7674638256168252833928) (lf 12684992653) (lf 16040845519) (lf 9335178535360133824700)) (node (lf 14429642887) (lf 134702322458773) (lf 9224371956933029675162) (lf 3342663)) (node (lf 999903581619568790) (lf 103915996946589) (lf 1876069) (lf 10469269532))) (node (node (node (lf 22541666230281) (lf 12885778496) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 114362498449544) (lf 2056437)) (node (lf 29138736029715) (lf 16040452263) (lf 15101206733) (lf 3227907)) (node (lf 84122707067016) (lf 1107989974220161190) (lf 139103053766813) (lf 3293533)) (node (lf 10805813401) (lf 12953575611) (lf 495452590436827174) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 319523) (lf 869299194305052832) (lf 1925347)) (node (node (lf 95118293082253) (lf 14362173526) (lf 95118293082253) (lf 95118293082253)) (lf 483373) (lf 6241755205) (lf 2007221)) (node (lf 99516339626117) (lf 11879686313) (lf 134155184259220) (lf 3326241)) (node (lf 3394471143134332092428) (lf 68723839311931) (lf 15101321435) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 1679557) (lf 1957999)) (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 7449731143) (lf 68727664902204)) (node (lf 100615582834835) (lf 12550840499) (lf 6376104027) (lf 3178813)) (node (lf 12819112079) (lf 106115557187765) (lf 141302345474209) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 56628540137479) (lf 14430036103) (lf 140753462198480)) (node (lf 3025491222364862709779) (lf 3288719399) (lf 53331750412305) (lf 8188182622)) (node (lf 18143619768341) (lf 1098977826827436180) (lf 68725718605853) (lf 3260747)) (node (lf 1318945) (lf 7084401006900703232156) (lf 1099008066820260036) (lf 100066027552796))) (node (node (node (lf 9731907719) (lf 14362894422) (lf 9731907719) (lf 9731907719)) (lf 26940786663461) (lf 630851) (lf 2056439)) (node (lf 29138736029701) (lf 1450033) (lf 15101206673) (lf 3326211)) (node (lf 1270046982634954770) (lf 9076653868811560468630) (lf 139103322218701) (lf 3228009)) (node (lf 10805780625) (lf 12819325111) (lf 1108016365720846502) (lf 12215148598))))) (node (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (lf 15101075617) (lf 35738356162593) (lf 843877)) (node (node (lf 9731907717) (lf 15435874371) (lf 9731907717) (lf 9731907717)) (lf 216195324652584968) (lf 1679555) (lf 2056403)) (node (lf 99516071190675) (lf 35737416572945) (lf 5839151123) (lf 3178773)) (node (lf 14698127515) (lf 12819341499) (lf 16980353181) (lf 3244399))) (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 1466531) (lf 1153027620096835744) (lf 13429720636300764741676)) (node (node (lf 112711552966797) (lf 15033262176) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609442) (lf 14832738501) (lf 1024123)) (node (lf 1237015) (lf 12953460905) (lf 51682885648454) (lf 3227943)) (node (lf 103914386137229) (lf 68723839311925) (lf 14967038159) (lf 13087408144))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 15369609413) (lf 16040911023)) (node (lf 114908697059465) (lf 11879686309) (lf 14027448519) (lf 141304224653501)) (node (lf 100615582834823) (lf 1482805) (lf 14967087323) (lf 3211583)) (node (lf 12819062927) (lf 139100906021021) (lf 1153045214564843680) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338443943) (lf 8486466157489704943750) (lf 140753327751344)) (node (lf 10403111059) (lf 7449600047) (lf 14027448465) (lf 17249050817)) (node (lf 13745371906056) (lf 34088551858214) (lf 12839366271999406604316) (lf 3293521)) (node (lf 53328528777233) (lf 35738356211759) (lf 1099008066820014244) (lf 123155772080156)))) (node (node (node (node (lf 548883) (lf 15033172003) (lf 548883) (lf 548883)) (lf 106113677893777) (lf 35738289045536) (lf 1925227)) (node (node (lf 92919001391241) (lf 1597547) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 1925327) (lf 1728691)) (node (lf 12147925139) (lf 97318524493969) (lf 1728659) (lf 3326229)) (node (lf 1286173) (lf 12819325083) (lf 6510338139) (lf 3252619))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (lf 29139809902597) (lf 680003) (lf 16980484301)) (node (node (lf 1216014783430647814) (lf 15301697636) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1925293) (lf 14832738445) (lf 1007675)) (node (lf 47830433718279) (lf 1466419) (lf 1108007568553951430) (lf 3195179)) (node (lf 8117414157133615939724) (lf 33538661785629) (lf 53332622934096) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 6641602578041397330052) (lf 56630687948871) (lf 17248936145)) (node (lf 7674566190327676371080) (lf 12684992677) (lf 14966972615) (lf 9445872513900345131196)) (node (lf 14429642899) (lf 270245118056103956) (lf 14967070875) (lf 3350935)) (node (lf 14966841495) (lf 106115557073053) (lf 106993846205060452603936802) (lf 10201423896))) (node (node (node (lf 22541666164743) (lf 123158187999296) (lf 22541666164743) (lf 22541666164743)) (lf 100617059360903) (lf 14027366537) (lf 679987)) (node (lf 7748434236364146507923) (lf 16040468655) (lf 15101206733) (lf 3162371)) (node (lf 720660063086346376) (lf 105015642742935) (lf 123709890977949) (lf 3342675)) (node (lf 53330676293657) (lf 4228309039) (lf 6912794663) (lf 15771861020)))) (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 8265006124671490523280) (lf 106115557105825) (lf 1007723)) (node (node (lf 15944059559941) (lf 123159664394326) (lf 15944059559941) (lf 15944059559941)) (lf 96768366002312) (lf 1679437) (lf 16980549813)) (node (lf 99516071190661) (lf 11879702673) (lf 16443285653) (lf 3277079)) (node (lf 51131384569877) (lf 1548349) (lf 6376087639) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 88253503491431971867082756) (lf 1728707) (lf 139104127590573)) (node (node (lf 11745222791) (lf 15772467302) (lf 11745222791) (lf 11745222791)) (lf 1053944579064430754) (lf 6376005711) (lf 2072701)) (node (lf 10256632912558071889926) (lf 3959873587) (lf 1108007568553853078) (lf 3326251)) (node (lf 12819112091) (lf 95507501207548606221221916) (lf 123710025212113) (lf 10200834072))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (lf 30239724216359) (lf 15503843527) (lf 17248919729)) (node (lf 1543675923) (lf 15906349229) (lf 14966972559) (lf 9445872510601273245884)) (node (lf 14429905047) (lf 846776247694688404) (lf 1810525) (lf 3162443)) (node (lf 999903581619568782) (lf 139100905971885) (lf 59930162520101) (lf 10940022812))) (node (node (node (lf 9740061023700435124228) (lf 15772155968) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8486285992611741450374) (lf 13289160840) (lf 2007267)) (node (lf 29139004465171) (lf 12819226767) (lf 123709085556881) (lf 3252619)) (node (lf 87971199107208) (lf 1107989974220161174) (lf 15101305037) (lf 3342685)) (node (lf 10805813393) (lf 106115691372719) (lf 131407143526567) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 417827) (lf 1153027620231151792) (lf 2056427)) (node (node (lf 112710479126669) (lf 15772336214) (lf 112710479126669) (lf 112710479126669)) (lf 876589) (lf 7315628109) (lf 16577781975)) (node (lf 10537312389) (lf 106114751766673) (lf 134154513055892) (lf 3178789)) (node (lf 86322065875085) (lf 33539064504349) (lf 123710025162959) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 15369609413) (lf 7449927759)) (node (lf 1187857) (lf 7315267629) (lf 5302181903) (lf 68727664771132)) (node (lf 118207768879251) (lf 12148170899) (lf 6241869907) (lf 3244349)) (node (lf 14966841505) (lf 106115557187741) (lf 1153045214564942032) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 125356540198966) (lf 13355835527) (lf 13355835527)) (lf 88859811084653856798556166) (lf 15503777927) (lf 140753462198448)) (node (lf 10134659219) (lf 4228259887) (lf 53331750395921) (lf 8188182590)) (node (lf 13745439023113) (lf 9002857884217955877012) (lf 68725987057741) (lf 3293515)) (node (lf 18143888220177) (lf 9298023808194401632412) (lf 1099008066820260004) (lf 105563585773596))) (node (node (node (lf 92919001325703) (lf 15033172035) (lf 92919001325703) (lf 92919001325703)) (lf 22542605918217) (lf 745549) (lf 2023651)) (node (lf 29139004465157) (lf 35737416622121) (lf 1712273) (lf 3350935)) (node (lf 1270064574820999186) (lf 4228358203) (lf 123709890863261) (lf 3178861)) (node (lf 12953329817) (lf 12819292335) (lf 1071983720075411622) (lf 12885426211))))) (node (node (node (node (node (lf 286727) (lf 1597603) (lf 286727) (lf 286727)) (lf 88521223381137) (lf 292768064666468384) (lf 843817)) (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 1794253) (lf 2056371)) (node (lf 10268876947) (lf 11215841098488869093392) (lf 12470404365078690807826) (lf 3227925)) (node (lf 12550627475) (lf 12685107379) (lf 9298167940976811278492) (lf 3285391))) (node (node (node (lf 872488965) (lf 100066832859176) (lf 872488965) (lf 872488965)) (lf 1859747) (lf 1597507) (lf 16980484325)) (node (node (lf 918828891648401540) (lf 15772418144) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433773) (lf 15906480325) (lf 8389615707)) (node (lf 30238247673875) (lf 11879653521) (lf 51682885648406) (lf 3260711)) (node (lf 6936696433977169445004) (lf 35738221912093) (lf 1008928926708973774) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 125906229502117) (lf 13758931077) (lf 16040714415)) (node (lf 97316510998665) (lf 12685025453) (lf 14966989007) (lf 141304224522429)) (node (lf 118207768879239) (lf 32988906012708) (lf 16846135515) (lf 3277119)) (node (lf 14966841499) (lf 106115557138605) (lf 1153045214430625952) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 100616656707719) (lf 14027382981) (lf 1007699)) (node (lf 14161207443) (lf 11879702695) (lf 15101206735) (lf 141304224555201)) (node (lf 17593863946248) (lf 34088551858198) (lf 12839492372788972978204) (lf 3162451)) (node (lf 53330676293661) (lf 4362592311) (lf 1892455) (lf 125354795368476)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033720928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454621) (lf 35738154827808) (lf 893035)) (node (node (lf 10268844169) (lf 1925315) (lf 10268844169) (lf 10268844169)) (lf 96768366002340) (lf 1794243) (lf 9224480056518695862450)) (node (lf 86321931657349) (lf 11879702697) (lf 14698602707) (lf 3162391)) (node (lf 33537319477275) (lf 16845889723) (lf 53332690001999) (lf 3187075))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 811075) (lf 16980484269)) (node (node (lf 9731956871) (lf 15772450916) (lf 9731956871) (lf 9731956871)) (lf 1925295) (lf 8707854109071898083468) (lf 16980599003)) (node (lf 47832447000599) (lf 3691421747) (lf 999917328870719638) (lf 3244331)) (node (lf 8117414155484147122316) (lf 68723570810925) (lf 53332622934048) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 8412490009117514285188) (lf 56630687883271) (lf 17248936113)) (node (lf 7674638256168252850316) (lf 11611185293) (lf 16040714439) (lf 9445872513900345000124)) (node (lf 118209782145171) (lf 32988905898004) (lf 14698569883) (lf 3227975)) (node (lf 855771900466610318) (lf 139101174472877) (lf 15504023779) (lf 15771828248))) (node (node (node (lf 13745036271621) (lf 125357211287616) (lf 13745036271621) (lf 13745036271621)) (lf 127005875364007) (lf 13960265924) (lf 67076786634802)) (node (lf 1220629) (lf 12819226791) (lf 1712333) (lf 3187075)) (node (lf 720660063086346376) (lf 135801968320663) (lf 16980353243) (lf 3178845)) (node (lf 53330676293649) (lf 11732417495893935570990) (lf 56631493189671) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 141300197728433) (lf 1941739)) (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96768365985928) (lf 6241787981) (lf 2007269)) (node (lf 10268876933) (lf 106114751766697) (lf 134155184259268) (lf 3244315)) (node (lf 2213753419977885646860) (lf 35738222026805) (lf 6376054863) (lf 9663963152))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 88255274378863047984037892) (lf 1859779) (lf 139104127393965)) (node (node (lf 13892706439) (lf 138553901154406) (lf 13892706439) (lf 13892706439)) (lf 1417261) (lf 7449747535) (lf 68727732019293)) (node (lf 10256777027746147745798) (lf 3691405331) (lf 9076798001593970114710) (lf 3178801)) (node (lf 10805764239) (lf 95509714830349899919622172) (lf 141302345490653) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (lf 30239321546759) (lf 13893165191) (lf 15906513073)) (node (lf 5570207763) (lf 15906218125) (lf 8781650092566125265038) (lf 8255168575)) (node (lf 118209782145159) (lf 1098981675319574692) (lf 68725987057755) (lf 3195211)) (node (lf 999903581619536014) (lf 139100905971869) (lf 7315693605) (lf 92369446043676))) (node (node (node (lf 84122371432583) (lf 138551351017536) (lf 84122371432583) (lf 84122371432583)) (lf 8486322024707295297670) (lf 13960265864) (lf 2007251)) (node (lf 15944596496389) (lf 16040583343) (lf 14027432081) (lf 3260675)) (node (lf 87971199090824) (lf 1107986125593821334) (lf 16980386013) (lf 3318163)) (node (lf 12953329821) (lf 12953575607) (lf 131407143297191) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 811043) (lf 1153027620231151776) (lf 1941613)) (node (node (lf 112711552868493) (lf 138552827412566) (lf 112711552868493) (lf 112711552868493)) (lf 385059) (lf 14027432133) (lf 16577781943)) (node (lf 12147990677) (lf 12953460909) (lf 1098999269451923604) (lf 3227941)) (node (lf 103914386186381) (lf 68723570860085) (lf 15101321431) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 1876165) (lf 7449927727)) (node (lf 26939175837705) (lf 4094009381) (lf 7449862223) (lf 563017030879117372)) (node (lf 10268893319) (lf 12550856883) (lf 6241869851) (lf 3277117)) (node (lf 10403111055) (lf 139101174472891) (lf 1013431976714698912) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 88859811120685952352403462) (lf 127008023109831) (lf 130857723101360)) (node (lf 10403094675) (lf 7449485359) (lf 1513254010252525584) (lf 8188051518)) (node (lf 18143619768329) (lf 1098981675319459988) (lf 53332555702301) (lf 3342667)) (node (lf 35736342732825) (lf 1564735) (lf 1062975421309026468) (lf 10469531676))) (node (node (node (lf 10268778631) (lf 15033983072) (lf 10268778631) (lf 10268778631)) (lf 2751782949) (lf 745551) (lf 2023635)) (node (lf 10182728842672787832836) (lf 35737416622097) (lf 15101206673) (lf 3211529)) (node (lf 1270064576834265106) (lf 4094124083) (lf 139103322218653) (lf 3195245)) (node (lf 15100813465) (lf 864796144299327662) (lf 1108012517094375590) (lf 12886237248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc61b8868106f1 0xd561aa867906bd 0xde608d824507a6 0x1b7a45ec33906e9) (w 0x199c36f48bf8d4a 0x75c03084d69183 0xbb617482ed0b42 0x1b42461c4a9014d)) (q (w 0x1792368c6d50ce6 0xd922efc5df0cea 0x8dc15283ed04aa 0x1bbc37a871d0e5e) (w 0x179600786ed0de6 0x1b56340868b0bf5 0xd9a462c12f02c5 0x166c24948c78cd2))) (q (q (w 0x19b429348c98b42 0x148433b85189197 0x1486342851a8a33 0x8a466c32f06cd) (w 0x14d2467c139027e 0x114c297c52f0cfe 0x110428e45358b3a 0xd22469c12111a3)) (q (w 0x1e1c39348d581f2 0x214431388488e4f 0x22a4102887691af 0x236e0ff817491b3) (w 0x23761f983f90569 0x146a46fc1fd02e9 0x1e443ab48e18232 0x239627c85bc91c7)))) (q (q (q (w 0x5d40ff88df10d9 0x23a631385da91cf 0x1a841ba48eb887e 0x23be22c853291db) (w 0x1b6a478c6a50db5 0x23d629288f38cce 0x1b7247bc43b0a2d 0x1a6c47048f98d4a)) (q (w 0x90445782b491c3 0x14ba47dc2210472 0xf9c36f48fd88b6 0xad2480c6a511ff) (w 0x1814450490384c6 0x241e27c8476920b 0x73a388c7110269 0x4643ec490983e6))) (q (q (w 0x243634083589217 0xd2a487c3170569 0x10ec28c4911865e 0x24561f3840c9227) (w 0x171a48bc3250849 0x19a436d491989f2 0x247608c88249237 0x1b3248fc6270da1)) (q (w 0x1d72490c6790d0e 0xa9424087330eee 0x43419e83589247 0x12f426088f4924b) (w 0x1306192841c897b 0xdd247ac45b0045 0xe54367492787be 0x6660cc81970aaa))))) (q (q (q (q (w 0x1cd615286fd0e69 0x1492494c5090a35 0x99c1b8492b9182 0x1a54367492d87ee) (w 0x1ac415a492f87ae 0x24ce2c885b09263 0x1c4a49ac1f302dd 0x44c48547138f1a)) (q (w 0x1614349851a9217 0x11d424f8476926f 0x24ee16282b49273 0x8a49ec45b0a65) (w 0x1a7c300493f8682 0xf5c1ac494184d2 0x251613083709287 0x251e18b8239052d))) (q (q (w 0x21b247ac43311e9 0xa4a4a4c20b0412 0x14ba4a5c2210446 0x1aac36f494d8b3e) (w 0x19fc3468376929f 0x254e33486de92a3 0x16f2203c3a3080d 0x189c32e49558af6)) (q (w 0x1cce39982a492af 0x198a4acc26b0529 0x129c32d495b8dd2 0x117449f837692bb) (w 0x124a49fc2690d3e 0x171c2668545094a 0x19e4365495f8b8a 0x258e31d86e092c3)))) (q (q (q (w 0x2596317831b0cc9 0x233a4b3c8c10a4d 0x233e0a1880b10f6 0x1fec4b4c6a106ed) (w 0xa524b5c223044a 0xf9c205496d864a 0x25c6197834892df 0x244a4b9c5610d79)) (q (w 0x23c0b749758b06 0x25e635286bc92ef 0x25ee26c806708f1 0x187c4bec6a50d75) (w 0x26062aa86bc92ff 0x5da4c1c3e706c9 0x15342d34985821e 0x75c0e784cd130f))) (q (q (w 0x262e21f85e09313 0x1e0a4c6c5910a49 0x238e320848111c6 0x1e34379498f87d2) (w 0xad24c8c00f0e5e 0xd1a4c9c3c307aa 0x15cc2a94995865e 0x18cc2ed4573830a)) (q (w 0x265e19783648c67 0xf161e283d90569 0x75c0e8838d07fd 0x1bee37e86fa9333) (w 0xd641fd82cd0569 0x1bf619c88bd06b6 0x1ae24cdc33f0569 0xf9c4cb499d8d4a)))))) (q (q (q (q (q (w 0x198c165865a933f 0x23724d0c65b0c72 0x7dc2128423079a 0x269609281669347) (w 0x3a4d3c61f0d71 0x59a379c6f50de6 0x1cd43c546f580e6 0x9bc4cd83749353)) (q (w 0xce41ab499b8446 0x26b61c7868e9357 0x88c15a899b067e 0x99415a49af84de) (w 0x26ce1ef86dc9363 0x26aa4c8c9910549 0x1cbc15249b5848e 0x1d663ac84808e5f))) (q (q (w 0xad24dbc3bb0569 0x154a1e0c3d30782 0xb341ac43d3830a 0x26ee33488fe9373) (w 0x2640d849bd9306 0x270631a85dc937f 0x270e0f681e10fb9 0x1bb637786ed001d)) (q (w 0x2632377c3f70835 0x7842d749c58896 0x27262c886de938f 0xe4a4e5c1250a55) (w 0x3bc0b149cd867e 0x19041f189a8939f 0x26a636d86df05ca 0x17824e8c32f06d1)))) (q (q (q (w 0x19b429449d38892 0x275e2c885ae93ab 0x6aa4ecc0fb02d1 0x19a435e49db8302) (w 0xdd24efc34913bb 0x112428c49e1865a 0x27962c8882e93c7 0x279e28683410d1d)) (q (w 0x42c4f4c18101d9 0x27b6286834113d7 0x27be42982691051 0x5b235fc6a50d7d) (w 0x161428d49f1824a 0x27d60c281aa93e7 0xda24fbc1fb02e9 0x37c0e849f9824a))) (q (q (w 0x1ddc3b284de93f7 0x27fe284853093fb 0x5da500c2f10175 0x4942944a038126) (w 0x281e182840e940b 0x26da504c6670a49 0xb341ee49b7878e 0x283603987a89417)) (q (w 0x1472507c59f0b7d 0x77c2074a118a12 0xb141ab4a138756 0x285616586cd0d0e) (w 0x14b250bc0b101a1 0x16642964a198b3a 0x14442994a1b8a1e 0xad250ec6a1029e))))) (q (q (q (q (w 0xd5a50fc3bd079a 0x2886155833b049e 0x288e030806306ed 0x289631e863f1245) (w 0xdd4513c2ef04e9 0x5d2514c68d12a2 0x288c5134a2b80ae 0x524299837706ea)) (q (w 0x10941fa8a1e9447 0x13b42e34a278846 0x2322517c57b145b 0x2372464c843109e) (w 0x28c620f8425063e 0x25aa519c59f0b89 0x2612511ca230292 0x112c30149858112))) (q (q (w 0x5c251bc63b146b 0x146251cc1750066 0xe145054a3b8aaa 0x2372505c35b06b2) (w 0x28f620f8425063a 0xad251fc0b105f1 0x10941f883f5063e 0x9bc1b94a41883e)) (q (w 0x29161f882b49487 0xd52523c1830725 0x17e2524c033006a 0x60c0d54a4b8c76) (w 0x293e31386cc949b 0x17fa49dc2e91275 0xcec49d4a5180b2 0xd7e212835906be)))) (q (q (q (w 0x1782529c1190a39 0x105c50b4a55806e 0x19d4345835a882f 0x1a6c2848a5294af) (w 0x1bee37d800e94b3 0xc4c21182f70cc1 0x297634e85fe94b7 0xc4c4db4a5f8b9e)) (q (w 0x298e138837694c3 0x109421183f5136d 0x299e05780d094cb 0x29a634c824b06b5) (w 0xdda535c2f306e5 0x29b619c88bd05de 0x22f2537c69f1485 0x26e41ad4a718d3e))) (q (q (w 0xdc417881d69373 0xe40d84a7387fa 0x1bf653686fc94eb 0xd6c28e843f049d) (w 0x81446e842294ef 0x29ee2bb851a94f3 0x29f6314843d0bb5 0xad253fc5890b81)) (q (w 0x292a540c3cf077e 0x173c2fc4a838896 0x2a1e22e8906950b 0x2a2643283ab0fb5) (w 0x2a2e45b83ab0fd1 0x29865328a611481 0x1b2c532c6830bc5 0x1a1c30b86cc951b))))))) (q (q (q (q (q (q (w 0xf2c20f835906be 0xe4167824e86bf 0xee01d88c28073 0xe2461c05b1401) (w 0x186432440398442 0x119621984648c93 0x9ca2e8c4370ba1 0x88c13b42738446)) (q (w 0x9d6111827484ef 0x93a31cc6170c71 0x884126424f8442 0x9461108250849b) (w 0x189249dc2211275 0x86c12f46258c1e 0x97610d825c84bf 0x1142283c42d0a0d))) (q (q (w 0x86411a44518856 0x19063088640846b 0x8da2e6c6130b99 0x54449642378432) (w 0x25660408958925b 0x27024c5c6971315 0x1a5c4e949c18d22 0x294e34d8a529403)) (q (w 0x2852546c6911519 0x10c44af4a1587aa 0x266e34f899a92bf 0x28f2510c2b11441) (w 0x19fc5144a3d8402 0x24fe219893e9453 0x289225ec5970979 0xbac1764a258c22)))) (q (q (q (w 0xbb634f89ae85d7 0x17924d7c3611445 0x1be400745e58432 0x1bc6378800e8df3) (w 0xa92007c6f7001d 0x1cb415246f78e56 0xa9639882a48e57 0x1202396c7550901)) (q (w 0x1d6c24047318eae 0x1d5e3ae84808eab 0x141a240c75f0901 0x1dac283475b8ed2) (w 0x1d7e3b685068ebb 0x1732283c7670a0d 0x1e3c3a145cd8ef2 0x1c3e3c7870e8e87))) (q (q (w 0x1cb237bc78f0ded 0x1e3c283472d8f1e 0x1d9e3c8877e8a0f 0x1caa378c7910de1) (w 0x1e44398472b8f22 0x1c1e3c687068e63 0x1c9238fc78d0e3d 0x1e343a747258f1a)) (q (w 0x1da63c6877a8e9f 0x3a3adc78d0eb5 0x1e1c152400f8f0e 0x1d563c38754854b) (w 0x1c62385c7770e15 0x1ddc3a847198eee 0x1d963bb87648ea3 0x1be23b5c7770ee5))))) (q (q (q (q (w 0x1ddc3ab46f98eee 0x1d2e3a6874a8eaf 0x1c6a386c74d0e19 0x223c011471b8e9a) (w 0x122624480228e9b 0x8a21ac4350045 0x200c01144318862 0x1dce44680228edb)) (q (w 0x8a213c4270045 0x10dc01144338866 0x12162428022886f 0x8a247c48f0045) (w 0x220c0114777905a 0x1dee43480228ef3 0x8a3bfc8930045 0x215c011478790f6))) (q (q (w 0x1e3e44380228f1b 0x8a3c8c7c30045 0x210c01147c390fe 0x1e963d280229007) (w 0x124a011c7e10045 0x201c24940218042 0x5e00b84928fc3 0x1f8200ec01d0925)) (q (w 0x207c3a64493903e 0x174611385d08e9b 0x1dca3b6c2170ed9 0x20142134773903a) (w 0x10de1138436884f 0x1dda2e6c21f0b99 0x204c3bc47778fe6 0x1dee3ff877a8ef3)))) (q (q (q (w 0x1e1a3bfc8230efd 0x1fec3c647879016 0x1e3e40b878e8f1b 0x1f0a3c8c7b70f21) (w 0x1fdc40147c3901e 0x1e663cc87a48fc3 0x2852011c7d50045 0x266c1b847a58d2a)) (q (w 0x201e35089ae9007 0x20760a2813b0ef5 0x10d2416c07f150d 0x146c28c850d0882) (w 0x2642421c6930aee 0x8b442bc3330662 0x11e2434c34f0692 0x21fe27c887b887e))) (q (q (w 0xd6c4dc8035049d 0x51409d84309107 0x9a434f85fe910f 0xa4c1628250911b) (w 0xd6a447c26b12b2 0x1dda449c241067a 0x11d24c8c107022e 0x4ec0a288870866)) (q (w 0x26be11f835a9337 0xeac3ec4a158672 0x139c2de4a23874a 0x23842868430951f) (w 0x4ec3bb4a918a32 0x4ec3f04a93828a 0x9a42fd4a95828a 0xc4418e8a44952f)))))) (q (q (q (q (q (w 0x108a522c425083e 0x19e43674a9987ea 0x2a7601e83569537 0xad4510ca210676) (w 0x109420f87a505d2 0xe40d8435f86be 0x162429b4a9f86aa 0x1b3c16589309543)) (q (w 0x1a541af49318da2 0xb44127435f8796 0x1a1c1ab8359007a 0xd62551c6d10d9e) (w 0xad2510c33b1442 0x1bca18ec31d0622 0x16344a74aa5824e 0x168c2878572929f))) (q (q (w 0x53407645738d5e 0xcf4554c511154f 0x1eaa555c1090302 0xcdc1b34aad8402) (w 0xdd2558c127155f 0x1a8419c815507ee 0x2ad62c685ae9567 0x1b3a55bc66d06cd)) (q (w 0xa9439f4ab98d62 0x3c38443b98772 0x1c262ac8ab4801f 0x2ad63d081f50fb9) (w 0x109a55dc11f0a35 0x23da55ec10d0242 0x3c437c4abf8b02 0x74010877a9583)))) (q (q (q (w 0x19a41b24ac3802e 0x2b1e12b8368958b 0x2b2604c808501a5 0x32a533c07b14cd) (w 0x2a92565c0af0136 0x54c47e4aa58256 0x185435d88b8959b 0x1cec1da4acf8c1e)) (q (w 0x2b46077851a876b 0x24f2569c6150d71 0xcd4337493d82a6 0x2b5e2d2852e95ab) (w 0x11e256cc6a90d79 0x234a56dc0670882 0xb7c36e48d38d36 0xb7c3704add85ba))) (q (q (w 0x2b1456e4adf85ba 0x1cda562c2dd05b6 0x1cb43b04ae18dee 0x1164296476189be) (w 0xce41ac4ae38d3a 0x28fe1fe8a3e95cb 0x2b9e0ab814f0efd 0x2ba616e82db06d5)) (q (w 0x1b02569c60f15a5 0xe6c56c4aeb8576 0x3e007810095db 0x26aa080c45914b9) (w 0x137a52ec6950796 0x214a23ec47f08fa 0x159a577c8650dca 0x1d54379877101e2))))) (q (q (q (q (w 0x1b944334af18eb2 0x35c2834af39122 0x18bc46e4af58a7a 0x185430886da95ef) (w 0x2bee35686de95f3 0x11642fc4afd87c6 0x2c06284851e95ff 0x1b6a581c4fd08e5)) (q (w 0x2c162c985b1096e 0x2aea583c3e30815 0x19ba584c69b0a12 0x10c22eac6b70baa) (w 0x4343bc4b0b8082 0x234c28d845b161b 0x58a587c5090a66 0x1de2588c50915a2))) (q (q (w 0x2c4e00b8021003a 0x23ba575c2bd15d5 0xfa42064b158a12 0x2c6613e8368962f) (w 0x1b7a58dc1210efd 0x8845854b1d87be 0x2b0e43a8ac29617 0x1b7a58fc3210cc1)) (q (w 0x1ab436e4b218b26 0x147425285869647 0x2c7e31d8b1e964b 0x1ec24d9c63b1365) (w 0x2c3a593c7950b0a 0x2c3e34d8b11024a 0x10ca588c1530ef1 0x1e043124b298042)))) (q (q (q (w 0x1e2c3204b2b8eae 0x2b245338778965b 0x187c3324b2f89fa 0x22ac34e8b0e9663) (w 0x16ba587c6090c0e 0x1554284852d0b12 0x22ac22c869d161e 0x1992587c6090c0e)) (q (w 0x2cba57bc42115ee 0x21bc3d58aab0652 0x7840f681eb0fce 0x2c3e3048b0f03b6) (w 0x1cca583c39b160d 0x17ea597c2fd0602 0x1e1a599c64504de 0x22740108017003a))) (q (q (w 0x2cde1fb841c966b 0x2c3c59cc609112d 0x2cee1ca8978961f 0xcf408689b914ed) (w 0x14ca53bc8d30d36 0x2cf6350845b02ae 0x248a59fc43b08e1 0x26ec1b34b4195fa)) (q (w 0xf2408f8ae49377 0x1e243204b438d36 0x13f41008af6968b 0x2b8a57bc6e50652) (w 0x18ec36d4ae38a12 0x2d2622c8476968f 0x1b325a5c38b1441 0x19143004b4d8d62)))))))) (q (q (q (q (q (q (q (w 0x2d4600e8b0a969f 0x2d4e2b083ab0d79 0x2d562c9858d0eb1 0x2d5e32184550c01) (w 0x16ba5acc4dd0b65 0xc4c15a4b5b8ac2 0x8841ab4b5d863e 0x2d7420e4b5f844a)) (q (w 0x14dc34485fe96c3 0x47c090802296c7 0x1f541e48b5e96cb 0x114c22d8b2896cf) (w 0x2da608684329653 0x14b25b5c50911a5 0x11da5b6c4530b4a 0x4345b24b6f80f6))) (q (q (w 0x26ee1f389ba96cb 0x17fc2fc82f304e5 0x174630d85d096e3 0x2dce23b803708dd) (w 0xd625bac10d0a39 0x144421a4a9d953a 0x290e1fe8a4296ef 0x2de608f83c106b1)) (q (w 0x2d825bdc51306b9 0x2b841834b619442 0x2df6033829095c3 0xf945bfc25906c9) (w 0x2a9412d83689703 0x96e399872f0df2 0x34c05780990ef5 0xc0c2074b8381a2)))) (q (q (q (w 0x2e1e1308372970b 0x1aea5c4c5a90dd5 0x10fc1274b8b874a 0x34401880aa971b) (w 0x13842e24b8f819e 0xbd405d4b918b42 0x119217ac1d303a2 0x4540bb4b93899a)) (q (w 0x4fc3bb4b958112 0x1b8c3654b978272 0x2e6e2bb85189733 0x2a625cec6270d95) (w 0x29041df8a8116ba 0x298e34f8a629483 0x177a4c0c3951301 0x15c5284b9f8c3e))) (q (q (w 0x2e8609e877694a3 0x29025d1c26d06e1 0x1dc3bb4ba58dca 0x2ea64f285ae974f) (w 0x5d25d5c07f0869 0x1dc0fd8bad827e 0x5c402a8176975f 0x2e362208b8c9763)) (q (w 0x9d25d9c9b9049d 0xd625dac2f10d3e 0x173c2ee4bb78d36 0x29ae17b8a6a9773) (w 0x2eee0a581510eed 0x14625dec5090a65 0x4343bb4bbf971a 0x17c13a4bc18242))))) (q (q (q (q (w 0x12f625e84c29787 0x2792261c5090a2d 0x10fc28b4bc59566 0x2efe5df835a978f) (w 0x19925e4c5770da1 0x2bac2074bcb89f2 0x13e42e24aeb8752 0x86c10e8364979b)) (q (w 0x2f460978528979f 0x24ea5e9c42d0856 0x2f56212841f071a 0x1b9c5ebc6a51121) (w 0x1a3a5edc5c117b3 0xf9c1b34bdd8b9e 0x2f86352866e97bf 0x2f8e28b803f0a35))) (q (q (w 0x16ca5f2c1df12dd 0x6143ef4be783c2 0x78407c816297d3 0x2fb60f6816297d7) (w 0x21e25f7c0df084d 0x45c5f74bf1931a 0x153c5f9c51b17df 0x2fd644886930a92)) (q (w 0x2f86217842d17c1 0x1a6c4204bf7865e 0x2fd45f98bf717f3 0x19ba5f9c54f0a92) (w 0x2f6e217842d17b6 0x21e25f9cbf310a9 0xfc0914bf597a6 0x153c28d851701be)))) (q (q (q (w 0x110428c4bfb8a92 0x22425ffc11d17fb 0x30063498be197c2 0xcbc600818517f5) (w 0x2fce5f98855068a 0x2fea600c43f1101 0x2af45f78427023a 0x1f7a5fdc51b01be)) (q (w 0x47419783490746 0x37c55e84271082 0x79c4b74c0381de 0x25ba603c3a3180b) (w 0x302e3698c09872a 0x1b3a601cc030a35 0x15242a886e31812 0x303e27d85be981b))) (q (q (w 0x21525f4c1e317d1 0x13e42df4c1197ee 0x2fec5f98bf89827 0x300a5f9c5490a9e) (w 0x11542fc4bf98d26 0x300e120835497f7 0x3056216842b1319 0xe5c09b87130e5d)) (q (w 0x244448801119a 0x2fbc1ac4713801a 0x1c5409b8367065a 0x244448801054a) (w 0x210434a8395001a 0x103415d8ac50e26 0x2644881590816 0x10b4006c38115a9)))))) (q (q (q (q (q (w 0x2c2c1ae4137885e 0x1a6c52c8aab065a 0x210448587df0cde 0x2438983ab0d4a) (w 0x564217842d158a 0x103415d839510f2 0x5ba004c40b026e 0x604213810f0106)) (q (w 0x79c0f787df0f46 0x2209bc14303b6 0x219c43e813707ce 0xcbc337400990f2) (w 0x2209bc42f085a 0x2642a887d182a 0x5a1c0c589117d 0x167c29a85bf09da))) (q (q (w 0x13842df47138286 0x109a56ac59d0e2b 0x2bfa389c88b0e26 0x305e2e78aff8d3a) (w 0x1c4c01084ed141d 0x1c4e0ff888b15aa 0x2b56216842b0a51 0x7fc56a81251471)) (q (w 0x2fcc004871310f2 0x109c06f81709833 0x21e456a81251832 0x2fcc00481ff0e26) (w 0x8400b84268e27 0x25e260dc4e71833 0x15e444887df0756 0x1c4c2aa8577183b)))) (q (q (q (w 0xd22004c8670012 0x10fc28e47138746 0x308626581d6983f 0x62a611c6991125) (w 0x20aa612c3890792 0x7f40b84c278c12 0x5da615c0e51853 0x30ac21381fd0112)) (q (w 0x14ca004c00917de 0x173c5b84bef8d3a 0x2214440869d08b2 0x30ae41586070c12) (w 0x1b42616c2d10499 0x7f40bb4c2f87a2 0x30ce04981729863 0x23ba61ac0931861))) (q (q (w 0xf4436748ef8d3a 0x30e66158878986f 0x146424f84c71831 0x222c10985c70b82) (w 0x306e2798c1a9877 0x29e25eacbd506a9 0x2f541e389b70616 0x30e25eac88b100a)) (q (w 0xf2c1aa4c3997a6 0x109c11f8c26987b 0x30fc0748358987f 0x31061e586951102) (w 0x30f46208c031871 0x215400487c10796 0x1f041208c38987b 0x2f5261cc8550012))))) (q (q (q (q (w 0x25e25eac6e9040a 0x1f7c5ea887d0ac2 0x1a6c1ac83950792 0x220407486091056) (w 0x224461c8881187e 0x30941aa4bd5987a 0x30f630288809873 0x30f661e88ef1109)) (q (w 0x30e407580e517ea 0x30946018c2a81d7 0x21545f98bd501d6 0xd6a612c0090f82) (w 0x3ac34c8c2501d2 0x1f0442a8bf317aa 0x243e08bf50012 0x23ba075cabd10aa))) (q (q (w 0x18144428ae30386 0x16143694bd58a12 0x2f5443c4c258d26 0x243e08bd597a6) (w 0x146a615c88110aa 0x1b3c1c4818b01be 0x2f4c43c85090d2e 0x10b4351866e9873)) (q (w 0x1c7c11b4c3f885e 0x25c4cb870104fa 0x16cc1d680c10dae 0x5a41a481990b5e) (w 0x21f40f089110cde 0x10b461c85550aee 0x5e423d842f0006 0x30fc3ef80f90ba6)))) (q (q (q (w 0x1004579832f0d2e 0x47421340038d6a 0x161428d809781be 0x21e428486970006) (w 0xcbc6158be117a6 0x1f045f980eb1082 0x25ba001c8550012 0x1f7c0ef80c18756)) (q (w 0x1a2c50040eb8f82 0x112458081a306ba 0x604213824b0d32 0x3ac3e08bd310f2) (w 0x46c213417990ce 0x219c075817901be 0x15545cf86c082f3 0xd1c22482291602))) (q (q (w 0x1a5c04b8181084e 0x5e4420832f074a 0x219c5e9887901d6 0x2f5444040978f82) (w 0x224400487c1012e 0x250a04bc8550006 0x3ae34a80e901be 0x219c205839506b1)) (q (w 0x77c34a885507ce 0x262a0bcc7c110ce 0x5e43ef41998b9e 0x25c001800901d6) (w 0x2352074c0e901be 0x6043ef80eb8746 0x1a4c53d4179865e 0x3a40bc88408347))))))) (q (q (q (q (q (q (w 0x219c42a80090f82 0x14245fa40e98006 0x109c349857717c6 0x25c42a80090f82) (w 0x16145fc417981d2 0x305443c85090fbe 0x1c0655e835888f7 0x2104075c32f01d5)) (q (w 0x62c1c883890e02 0x1f044338bf3031a 0x2400180e90d26 0x21f423d809710aa) (w 0xc433809702f2 0x16145fe400390aa 0x14c426685328013 0x3a60f685ae812f))) (q (q (w 0x14720bcc1fb12ed 0x146a1c8c51b094a 0xc74210447b964a 0x250e182840c8e03) (w 0x306a4b7c4591271 0x16244804b019116 0x2e7e2cf8878964b 0x2f5629680610a61)) (q (w 0x54c5f0c4610a5d 0x725f9c57b003a 0x189c2ee4bf9898e 0x7fc09f81d697fb) (w 0x30ae21f85da9837 0xa5261cc5911201 0x1b1c1ac4c4180fa 0x46452985190d1a)))) (q (q (q (w 0x307e34b8c1e8d8f 0x2afa621cb251121 0x31162848abf8d26 0x74277843b08dd) (w 0x116c566854d0b4a 0x305443c80031116 0x1ac42a8818a988f 0x1a4c08989f28aa3)) (q (w 0x30a2624c50913e7 0x237420d4c4b8232 0x313e1d88348989b 0x24e2628c4e308f1) (w 0x18144424c5388b6 0x315e60a887898ab 0x21e262ccbd3161d 0x16bc2aa8bd30986))) (q (q (w 0x31762d28acc98b7 0x14da5fbcbf71081 0x54c342867b08b6 0x31862aa85ae98bf) (w 0x153c4708bd30f81 0xe2416a818b07b6 0x15dc2a886cf0d96 0x11d22a7c4010d26)) (q (w 0x1b8c2a74c6388ba 0x21f442a80030032 0x49456a454f988e 0x153410281d718cb) (w 0x2a040c583f9016a 0x219c37386cf0712 0x20142bb86930a9e 0x1544623887d1116))))) (q (q (q (q (w 0x2e7205ac0030032 0x1b9c2e0454f8d22 0x29fc2924b9d8426 0x82c2bf842d0856) (w 0x2d6623887d016a 0x2d2105c2eb01a1 0x2d6623887d0dc6 0x171c2e084a717f1)) (q (w 0x1a1436742eb8d96 0x2d45e887c094ff 0x2d642a842d0856 0x167c37382050b81) (w 0x2fce2a48bf297f3 0x2fe6445859f17f2 0x1b3a5f9c59f17e5 0x62c1c486930dc6))) (q (q (w 0x222c5f980190aa2 0x77c3498c0c8aa3 0x2fe443385510fbe 0x1b8c43e45518f82) (w 0x2fcc2bf88e497e7 0x21f405a88790aa2 0x167c42a8003188e 0x2d443c8c4710fa)) (q (w 0x51c2cf88fc8aa3 0xc05a88790aa2 0x102a05acc4710fa 0xeac27f87a317d2) (w 0x6140ff87df0b7e 0x15242a6889107ce 0x2fa60778c1e8aa3 0xeac5fcc1df0815)))) (q (q (q (w 0x1f041f381850fbe 0x2b322a8c8910aa2 0x2f4c43c8c0d8b3e 0x2dc49c801c98cf) (w 0x62c1c68c1b00ba 0x2c9403f888b0226 0x5dc63387c10032 0x319c3e081ff00fe)) (q (w 0x21f405a85511122 0x2d642a8003188e 0x313a2a8cad510f1 0x1fc5d64ad5865e) (w 0x1f0260dc213175b 0x2d44338c1b18ce 0x21540018c4710fa 0x2d619286648007))) (q (q (w 0x46460dc43f0a31 0x143402c8434988f 0x2f1c4c5803508de 0x201427c887f087e) (w 0x319e0398168989f 0x2242627c699189d 0x1ba437188671202 0x31a62df85c70b12)) (q (w 0x2f1a580c01d1601 0x313e34c8c4f0d12 0x11040b980611521 0x14440764a918232) (w 0x31ae09e8105067a 0x10ac5e881ff0f81 0x13e46348c6d885a 0x21e45a48c5498d3)))))) (q (q (q (q (q (w 0x146a62ac4f918d2 0x1a6c55e8c698a1a 0xdc0408c6f884e 0x2154627888118aa) (w 0x31566278881184e 0x11e4040808b18dd 0x220427c8c55184e 0x2b8c4424c4f989e)) (q (w 0x31be2bb8c4e98ab 0x103c36082fb1661 0x22442bc87df0756 0x16e40ed855518de) (w 0x2d722dccc4f0b76 0x8144334b318d62 0xe3c20f45b98b72 0x31bc1f9839298df))) (q (q (w 0x26dc37485b90006 0x222c5ae833b0626 0x7460c4393900a 0x198c25584d307e7) (w 0xe4c2a2888b0cca 0x2f343748c4f0b6a 0x2d321c9c5b90dd2 0x222c58045b58c4e)) (q (w 0x3072580c4a109ce 0x310a5a6c5550dc6 0x2c045a685c50aee 0x21541c988670ad2) (w 0xfca1c9c5b9189e 0x51c5f043f39116 0x2c062868c1e8b73 0x15425a6c5a10b7d)))) (q (q (q (w 0x293a2a8c143024a 0x15440b74a4f8d22 0xfca018c0a70062 0x149443c85990b3a) (w 0xc427d85bf0b12 0x1022018c42d0856 0x14945cf4be187ce 0x10ac5ed8c198b12)) (q (w 0x2f6e2bc832f085a 0x6a41ec84a90061 0xc08985190356 0x2fcc2e040318af2) (w 0x1f045e888790b3e 0x16a4216842b0062 0xea018c8550af2 0x14640d581a905a6))) (q (q (w 0xd242df80ef09f6 0xc444883a5164a 0xcbc0018bdb10ce 0x15e41c9884110aa) (w 0xbac61d403183f2 0x29ec3e0850b0426 0xd2407780f90a32 0x224434986cf072a)) (q (w 0x1a8c197888b0d4a 0x16842cd83f285d7 0x1f0424f81ff0b82 0xd2407780f90a32) (w 0xcbc17588670746 0x31b45cf42eb826e 0xbae17585c70b7a 0x12a6216842b1831))))) (q (q (q (q (w 0x14c26580c505e9 0x16fc2a881d102de 0x3e43e081ff0952 0x219c1d1834901de) (w 0xcbc00182eb17b2 0x210409b80310fbe 0x2f5a018c8550726 0x215409b80310aee)) (q (w 0x11ba018c3931082 0x7e42df40c588aa 0xcbc5ef42eb8afa 0xd1a1c9c12f05eb) (w 0x144447744a9874a 0x2c9604988828aa3 0x34e27b809d01a5 0x189c2da8b5d0cc9))) (q (q (w 0x2b8c44286051102 0x16cc2d784d90b12 0x15542c287df03c2 0x21e4349888b100a) (w 0x2154018887d17a6 0x191c271866289ef 0x18b41f98b5d056a 0x1b4435786b10c5e)) (q (w 0x222c40284f70d9e 0x132432e44f78d26 0x23525ecc665173f 0x21043ef8bdb865e) (w 0x13dc1ca83cb07a2 0x219c42a889115e6 0x1c1e383873c89ef 0x1f7c1e481f70355)))) (q (q (q (w 0x58c2aa856101de 0x4dc42080030b5e 0x1a9433788bf06c6 0xc443e842f085a) (w 0x160c0d5436390aa 0x7843ef83c9023e 0x168c1f9836303b6 0x21e400185890b4a)) (q (w 0x1a9409b884117a6 0xd8e42a803110fa 0x2af45538b6b084d 0x19bc420832d159a) (w 0x14243528363026e 0x219c27b8bd310f2 0x2154001842f085a 0x22244008ae086c7))) (q (q (w 0x109c19e8aa689ef 0x14240018abd16d6 0x2d5c2a2801c8e7b 0x2b8c135851b0722) (w 0x220430288850d3a 0x142434d888b0482 0x20ac60f8c58954f 0xc443e8855154e)) (q (w 0x11d2553c73d0a12 0x31641238b8d08b6 0xc443e88551056 0x90461e4abd8e7a) (w 0x5a40928067157a 0x7b455380ef17da 0x1424018887d06c6 0x162462f8552954f))))))))) (q (q (q (q (q (q (q (q (w 0x16cc2d883f30aaa 0x24e423b84d909c6 0x21f4001845b0102 0xd8c0f685090062) (w 0x2af639e803110fa 0x316c33e858917a9 0x20ac62c843f1316 0x7b442a8aa7157a)) (q (w 0x1a6c018887d06c6 0x176a39ec73d0a12 0x2af621f8aa78b9e 0x1cf642a873d17e9) (w 0x301c60585850fbd 0xc443e88550c4e 0x7b45eb86970d46 0xd8c018887d026e))) (q (q (w 0x2b8642a873d1082 0xfcc30285a518a9 0x16142b98c0b0c5a 0x224460386930fbe) (w 0x7b457088810d4a 0x2f4c43c81370d46 0x21041b1803110fa 0x11d21b1c8550e7a)) (q (w 0x11ba39ec48900fe 0x114c2718ae1887e 0x2f5e323865c971b 0x16042b78b8d07e5) (w 0x11dc0498c2697e7 0xd8c3e0845309c6 0x15bc1f98bf31102 0x305443e4bf38b02)))) (q (q (q (w 0x11da60cc03117eb 0x306443c4c1d88aa 0x4f42134bf397e6 0x30444484c27828e) (w 0x5dc3e04bf397e6 0x1fc2134c1186c6 0x296460880371877 0x16bc43c81db18d6)) (q (w 0xc216842b0a4a 0x1f0408c803110fa 0x23f4213403786c6 0x142463588d3184e) (w 0x16241b187c10006 0x10b42158bf1006e 0x2fcc420803110fa 0x21c21340038aaa))) (q (q (w 0x9ac149403780fa 0xa5c449803691fb 0xfca5f8c2410d32 0x142c2fc84770992) (w 0x2a4421d867f0d12 0x2214049851911c2 0x46400188050c0a 0x109a548c3630f82)) (q (w 0x280419d82931206 0x295c1ad82c7006e 0x9046018bf11126 0x46434d8a911102) (w 0xd8c3e0888b100a 0x182462388809207 0xd8c3e089031056 0x9cc2fd49038006))))) (q (q (q (q (w 0x21544818bf69523 0x195c14b4bf19122 0x221411480931692 0x182430285d91056) (w 0xd8c3e0842f0852 0x10a630f8c1910f2 0xc3498c3f0da5 0x10a442a832f17e2)) (q (w 0x13de15c84f68853 0x142428d80ef0691 0xc21483950d26 0xcbc60c887917e2) (w 0x464494442990aa 0x220421488410d2a 0x2fc400183630f82 0x13da1b1cc1910f2))) (q (q (w 0x7bc20482db04f6 0xd1c60583e7133e 0x1b2c356839515e6 0xcbc09b8c3f0da6) (w 0xc443e89031082 0x1a4435a800310aa 0xe5f883630c4e 0x1cf2018c43f0985)) (q (w 0x201459483f3143a 0x14c21b1c0031116 0xd8c1f9c50f0b46 0xd8e00181490d42) (w 0xd8c214c4ef08f1 0x130e303888486c7 0x20ac213851111de 0x5241b1809300fe)))) (q (q (q (w 0x45c0b943638006 0x5241b184f78112 0x1a242ed43638006 0x21561a083768e7b) (w 0x1a242f08c2d0bb5 0x13e423c49038cee 0x17842e784c295e7 0xe8c34b834f0452)) (q (w 0x2fc61b18c568987 0x319446d4bf390fa 0xd8e5f9836310f2 0xdc3ef84c31055) (w 0x5c407781070226 0xde1b18bf303fe 0x103c41583050f45 0xe5412081db0422))) (q (q (w 0x4641ac835b02e2 0xdc42083390d32 0x30ea01bcbf30006 0x84c0b88a39020e) (w 0xd8c5f9803710ce 0x4ec0448426806f 0xc1b1803700aa 0x8461348292806f)) (q (w 0x5d21b1c1071601 0x23a2261c14500fe 0x1b8c48f47a38d22 0x2214134882a91b7) (w 0x23a600186050c12 0x13e45f9c09308f1 0xdc44086091056 0x145a01bcbf110fa)))))) (q (q (q (q (q (w 0xdda5f8c5770d26 0x1a6c1ad4bf784d2 0xcb41a44c038232 0x30462c485be9817) (w 0x20ac345893f0bfd 0x18143048377110a 0x10fc220888111d2 0x23a601b8003100a)) (q (w 0x1a7c44286051801 0x23a601b800311d2 0xc4748441110d 0x23ba01bc037100a) (w 0x1a641ad48058292 0xd6a600c33911d3 0x306634c8241020a 0x23aa592cb2502e5))) (q (q (w 0x9046004c278b9e 0x30b61d2840a9803 0x2dda61dc8cb06d1 0x1a74297853108c6) (w 0x90419d835696ef 0x243e185890e987b 0xf14322830f0cb9 0xc3c14a4c3f8da2)) (q (w 0x1a7c1b94c4384ca 0x127429d8480989f 0x2c5634e8b1498ab 0x315e1f583ed1245) (w 0x1e4262cc0410499 0x1f3c00b801d0042 0x27ee06e89fa98b7 0x721c6c38d0315)))) (q (q (q (w 0xd9a62fc4e109da 0xad2632c12f1196 0x1b3c36582d5070a 0xbc37d8c5498d7) (w 0xd1c35e83490d76 0x31be0a0837098db 0xc242bc8570691 0xec44b940318d2e)) (q (w 0x1d82639c6a518e3 0x15d447b4c758966 0x4cc563823698ef 0x1ccc39786f90e3e) (w 0xd1c16086c098f3 0x1442944c7b875e 0x114263ec13306d2 0x16444b34c7f8966))) (q (q (w 0x8742544c8187ce 0x267c3fe4c838432 0x21c449876c990b 0x7fc0b84c8780fa) (w 0x1fc460088109913 0x29a2645c6070c0a 0x4ec3b68c8d822a 0xa32647c339028a)) (q (w 0xfd45c34c91858e 0x32560a485329927 0x26be34d8121135d 0xddc08a82670ed9) (w 0xce46478c011832 0x51409d876c9803 0x325e3028810991f 0x326e1498c998482))))) (q (q (q (q (w 0x4543b6826700fa 0x322c34f8815020a 0x2052645c69f102a 0x21c1088c9d8c0a) (w 0x30044088c8f047e 0x9a464e4c8f9916 0x204419c8c8f06ee 0x3b2600cc8b1802)) (q (w 0x4543b64c8b8cee 0x17444d64c8f820a 0xd4c11c8241056a 0x325a1a9c81b042e) (w 0x19c0b449ad8d32 0x1ff414b81df193f 0x26b41ab89b7058e 0x1f4c1a983fb056a))) (q (q (w 0x206c10b80e30212 0x29b40778c010f6a 0xddc1348815117a 0x26b454e43538672) (w 0xa5c1fd82b5058e 0xd4c3b6823f0066 0x22f41338269102a 0x206c10b837714da)) (q (w 0xcc14943538672 0x5443b649ad847e 0x3741b689ad1943 0x328e0ef816286db) (w 0xa5c65183250ff9 0x8fc08d80330fa6 0xdb41b9805f0eda 0xce41a9812501ba)))) (q (q (q (w 0xd4e0778c010f6a 0x26b43b680551935 0x1a7c40a80dd06de 0x7ac2d8436d86a6) (w 0x326440a436f8b22 0x25124d6c3530d3e 0x26b41ab89b707ea 0x19c419c881b042e)) (q (w 0xa5a4d6c36d06a6 0x103c0b482fb00ce 0x85c1e087d303be 0x30043da80ef1036) (w 0xd5c1ca89ad0ffa 0x26b619c83530ce2 0xdc4600c2e9051d 0x32641b689ad04c2))) (q (q (w 0xd4e1a9869f102a 0x19bc2aa85010a35 0x264c41086a512f2 0x87c40d8217043a) (w 0x52c650436d872a 0xdb413083fd06e2 0x1a6c1ac835b047e 0x197a1a9c3530672)) (q (w 0x1824408436d89f2 0x326630387f0935b 0x1e1252fc45914bd 0x15544d34c9b8e9e) (w 0x10fc5e389a78bb6 0x874352866f0a02 0x181c40a85cf043e 0x1fc430488110d32))))))) (q (q (q (q (q (q (w 0x23ac4104ca186a6 0x20442e786991942 0x1fc430388150c12 0x23cc293435386a6) (w 0x87410d898291e7 0x9043138bb89943 0x74010876c994b 0x4bc1b44ca7802e)) (q (w 0x32ae12389c09953 0x307a656c1fd083d 0xc945b04caf8a12 0x85c1e5841d149e) (w 0x10725b0c6951036 0x206c10b8b611662 0xf7c5e74b318796 0x1fe465087fd1662))) (q (q (w 0xe543694b3186a6 0x32c611c828e96c3 0x32ce1a98ca10ff1 0x1ff2598c6e51661) (w 0x329a598cb311966 0x32d640d85a30b4a 0x32de10e821b1951 0x32e635285910db5)) (q (w 0x321a65dc6250d75 0x134c00e4c87991e 0x2d3e1328b4e991f 0x32f61a98bcf0ff1) (w 0xda428081250a6d 0x15842d785890cde 0x8140fb880d0fa6 0x32f41ef841b03b6)))) (q (q (q (w 0x87c10e821b0d4a 0x32cc3fe8b311042 0x11641a987f90d3a 0x85c1928b4f136e) (w 0x1ff422c869d1036 0x2a8436d4cbd9966 0x17c352866f0a02 0x17fc2fc8b710c76)) (q (w 0x2cc4410821f043a 0x32f422c83530d3a 0x2a842e789ac9543 0x1ed24d6ccbd0fe2) (w 0xda4092812f1896 0xd4c3fc821d0436 0x26b44048cb30ffa 0x26b62868a7686a7))) (q (q (w 0x30f253bc1fd1899 0x5a2550c6990776 0x1f46434b3183ba 0x29543b64c3d8d32) (w 0x15c34c889314ae 0x2a84487828f052e 0x32cc3fe881b042e 0x2cc43cb48938482)) (q (w 0x1db408487d30122 0x1ed444980ef0066 0xa3c0338057187a 0x904550890f052e) (w 0x32cc3fe881b042e 0x325c1a988151932 0x1f4a1a9c353102a 0x3bc089834d0762))))) (q (q (q (q (w 0xd4c3fa8219043a 0x182450187f0869b 0xec43fe87d30412 0xd341a987f5074a) (w 0x87460f8811068e 0xd341a987f50432 0x87410f866f0a02 0xd4c64187f4869b)) (q (w 0x160c2b88ca69127 0x56c2954a559036 0x223433a851a987b 0x1fc4134896d08d2) (w 0x20443028609102a 0x2d5a625c519087e 0x182440a87f104d2 0x18ec65c4c4d8c0a))) (q (q (w 0x1fc4192865f1907 0x176c2e788150c0e 0x31344088697087e 0x203427186b90c3e) (w 0x312c2aa857914aa 0x1ff410f866f0a02 0x3e43e980ef1126 0x1fd410c821d0696)) (q (w 0x31361a687b506a6 0x321e34b843f0a3d 0x2044625843f134d 0x19f434f88150c0a) (w 0xd2c0778c4d0ce2 0x1fd433785010432 0x1ff410e821f06a6 0x173c4d34c4b9126)))) (q (q (q (w 0x204434b843f190e 0x269e3038609102a 0x1ed46258ca90ff1 0xd3610e821b069a) (w 0x312e135845d0bfd 0xd32626c23b052d 0xda43fc434d8d4a 0x86410e834a992f)) (q (w 0x16b2654c3530fea 0x16143e94cb38b22 0x32f61ca83a30d9e 0x1fd265fc6850a3d) (w 0x32f63498353197a 0x8641a383951959 0x2f3c1ef83530fea 0x2f3e10e8ca10ffa))) (q (q (w 0x2082650c18701d9 0x285a660c34d0dca 0x33046424cc3861a 0xd4c3fa821b179e) (w 0x29fc53d4bcf8f6a 0x27ca53fc6930aee 0xe8c65e87d30d0a 0xd4c3fa834d1042)) (q (w 0xedc38380fe990b 0xa8c14c800b0002 0x6540c889d68e0f 0x1ed464281918e0e) (w 0x8741a3834b069a 0x1c1e1a987f50432 0x2e74642c4c70b8d 0x129c3fe801d0426)))))) (q (q (q (q (q (w 0x1db43e98bf10746 0x44c08386850d5e 0x29fc5e486cf022e 0xd4c3fa881b072a) (w 0x20341a385770d26 0x208410c821d0e0e 0x1ed41a987f5069a 0xd3437188208e0f)) (q (w 0xd340c847078e0e 0x140c355866e8323 0x259a53fc21f043a 0x16c409ac403026a) (w 0x100e2c8800b000e 0x16ba5cec4970acd 0x29fc2018b9d026a 0x1c3438787750b22))) (q (q (w 0x6441d180ff0e0a 0x1c1c4068ca9068e 0x1c000821d179e 0x1fd41a682190016) (w 0x1644074400186a6 0x1a4c2808a7a800f 0x32f2005c34d1042 0x2c33786a30dc6)) (q (w 0x3bc1a68821043e 0x32a410e8219068e 0x2034005c3530fea 0xea074c001000e) (w 0xb5c1fb851f0e02 0x1b440c187f90d0a 0x6c40d58cb70d9e 0x3bc07c87d307a2)))) (q (q (q (w 0x1a4c40d82171952 0x1b9c00083530fea 0x8141a688210aee 0x1d0c1f788c08077) (w 0xedc0ad873b0a4e 0x3e465b83470b5e 0xec40685911952 0x86410e80e90ffa)) (q (w 0xd34151829f0532 0x3a600083530fea 0x16c40ad83ef12cd 0x1d043a1876b173a) (w 0xa7c14c83b70e76 0x3e42c8834d0546 0x263209ac3530fea 0x56e58284b30cce))) (q (q (w 0x2e7424b876f0e5a 0xd1c09a81ed0b62 0x32a407c8a7f196e 0x200410c821d0b22) (w 0xd4c3fa834d1032 0x1ff2000c0e90002 0x4406803b0016 0x2e19f8a468003)) (q (w 0x1a2c2958a3711e5 0x1a7c1b88373024a 0x21543b6403b8b22 0xa54620808702d6) (w 0x3a6192869f04d2 0x1fe410e821b13f1 0x18144778814826b 0x4404813502d7))))) (q (q (q (q (w 0x4d40a4816a826b 0x204433b80011012 0x21c0bb41358d22 0x64640d8ca682d7) (w 0xa660928149192d 0xa7e221808908e9 0x323a151c13d0aa1 0x23bc29789390a1e)) (q (w 0xa8c3b6814714a2 0x173c22c85f9053e 0x4404881b0d3a 0x87410d8298853f) (w 0x192214cc0011012 0x18bc32e86650992 0x85c1fa83f1056a 0x98454042d79036))) (q (q (w 0xc9416b841d06e2 0x205464c881b042e 0x182414f881085af 0xb5c07487f1053f) (w 0x3a640d82171482 0x2ddc29984cd0041 0x146c1c8856f0eda 0x5cc03e80870a12)) (q (w 0xa7c3f8891101de 0x86440d82170d3a 0x440483530fea 0xa7e07487f9026a) (w 0x86448880ef1865 0x3a43fc83530fea 0x3a614f88151932 0x32a414fc0ef02e1)))) (q (q (q (w 0xc1461987f085af 0x76c103840d0f2e 0xd1c1d187d305ae 0x86410e8ca901de) (w 0x3a43fe83530fea 0xd361ca834685af 0x1fd410c821d0d9a 0xdd2201c62d06a6)) (q (w 0x32d435084030d0e 0x440483e70ff2 0x1ff416b83df026a 0x1a844ff413581d2) (w 0x3a43fe83e70ff2 0x4404813505ae 0x127c0c840e98532 0xc3c32e86650c8e))) (q (q (w 0x17742ed8041049a 0x1a0c35783d9078a 0x85c313854f123e 0x4d634883531036) (w 0x1fd410c821d0699 0x161409a419186a6 0x147c21c85d8826b 0x32a407785090d26)) (q (w 0x4404821f0432 0x20440c886d10c3e 0x32a209ac585026a 0x1ed409a87d301f2) (w 0x20841a987f501d2 0x1ff209ac89301d3 0x269a0c8c135122e 0x1a9410f866f0a02)))))))) (q (q (q (q (q (q (q (w 0x7dc0c84217843a 0x4d43fe82170fe2 0xd1c1d887d3072a 0x3a41a987f50432) (w 0x3a665480ef043a 0x53c4b6808b0ed9 0x181440a8b1504d2 0x142460f8b3d1022)) (q (w 0x32a407780011012 0x1fe410c8910826b 0x6461a987f5026a 0x307c58a8c9d1021) (w 0x49400088090a12 0x1fe410e821b06d2 0x4d60c880ef026a 0x1baa0c8c2991865))) (q (q (w 0x295428d86930b3e 0x1a842988533099a 0x87410d89830ff2 0x202428487fd01d2) (w 0x5543fc40e98002 0x3e43e980e91306 0x86c07781910f6a 0x1ff40008809043a)) (q (w 0x32a41a987f5026a 0x4d62848be881d3 0x1fc430488111952 0x6000880901d2) (w 0x173201bc0370f81 0x1a7c52140e9885e 0x85e5e980368323 0x16d210cc697178d)))) (q (q (q (w 0x183c62a421b8d22 0x87e00f89ac843b 0x2de214cc011111d 0x1a5455142d78d36) (w 0xd4e34d86c6869b 0x2efa201c1f51705 0x19f4300442f9372 0xcf460c44398bfa)) (q (w 0xa6604082988aa3 0x22aa217c69b085d 0x24422dac6070c12 0x8e452e45cd845e) (w 0x407b8ac08bfb 0x1b1e0108b508c03 0x161408f8521125d 0x55442947018d26))) (q (q (w 0x1c36119834a8e0f 0x1c3e31783210cc9 0x1b4239dc7650f01 0x13ec2e344a7894e) (w 0xdf41bf83648e83 0x1d0e097816486ff 0x1b423b2c8af1625 0x149a3b6c62f07aa)) (q (w 0x83c2e347818252 0x171e37484f90af2 0x1e5e03e82670525 0x146c3dac12116d1) (w 0x7640f9818a8f83 0xcdc1b447d383ae 0x2ecc60147f18262 0x5da3fac1190d36))))) (q (q (q (q (w 0x1a3446947f98426 0x161c28f47fd935e 0x2006242848f0862 0x5da404c2630519) (w 0xa52406c4150516 0x203608c880d0126 0x1f448788090569 0xcf423d88010922)) (q (w 0xeec1e482250d1a 0xd541ad83c70796 0x20063fe81190d36 0x200408c82891861) (w 0x10c40fe8bb08513 0xd6419e868d0a3a 0x46440082210ffa 0x18ec17c47fd8d36))) (q (q (w 0xa2440687fc9013 0x32142e042899002 0x20062bf86d28ffb 0x2e122a0c5410eb9) (w 0x164297475d83d2 0x116450d480d80aa 0x165436d48118d3a 0x231c36e48158d56)) (q (w 0x206e3a984509033 0x42ca85971245 0x13d427480169043 0x19d4344851e89eb) (w 0x16c424b85ae911f 0x224e00089a8892f 0x21a2463c0011449 0x437648698002)))) (q (q (q (w 0x1bc600086f08ddb 0x1bca37dc0010df5 0x437c46f38002 0x1cce00087328df3) (w 0x1cba39ac0010e69 0x437b472f8002 0x1cae000872a8def 0x2d02152c0010549)) (q (w 0x449149178002 0x24be0008b2e9247 0x2bc21dcc0010771 0x400749a78002) (w 0x26a60008aa4801f 0x315a12dc00104b5 0x442b49ad8002 0x27e60008c6c90af))) (q (q (w 0xa52000c00118f1 0x972512c07d04ce 0x217a394c6f90e52 0x1dc251bc85d0c0a) (w 0x1dc65ce87558eaa 0x197a520c6f90e65 0x1c82521c2d1058a 0x1f0a52ac2370df2)) (q (w 0x229c0108017003a 0x29fe37d848094f7 0x265a551c1e716b5 0x14c212cc25907da) (w 0x2a9628886a1029e 0xd2a252c4a5094d 0x22c3c844a7845e 0xa3a560c959052a)))))) (q (q (q (q (q (w 0x2582578c295006a 0x88c4d849618d0e 0x51c406816e9363 0x1cb43b785649627) (w 0xd240178a548edf 0x1bc43884a55868e 0x163c2c587588e23 0x2d0616f8640965f)) (q (w 0x14625a8c69f17ed 0x11c25b4c441022e 0x2dde22085190066 0x2de6197812f06cd) (w 0x20e25c1c2690c05 0x30aa5c2c609064a 0x2ece30d86170d2e 0x2e165c28bbf915e))) (q (q (w 0x10e254bc69f152d 0x18c2fc4bcf8896 0x2f4e30d86190bf6 0xd6434780e30e99) (w 0x2fa630d861d153a 0x2fde3ac874f08a1 0x306609f807f11bd 0x30ae33886811539)) (q (w 0x1d92618c14906ed 0x3740bb4c41845e 0x181c41c4c5582ea 0x31b6083874c98af) (w 0x31e61b98bc306e9 0xce445e8bc306e5 0x1fe608b87f89787 0x30ea642c11702ed)))) (q (q (q (w 0x22742c88c8f825e 0x10e42fc82530d3a 0x14aa64bc61b0c32 0x1bec40d4c99825e) (w 0xdec22589ca9037 0x327634f86031397 0x329e1b4866d17a1 0x32a62ee8c590bb5)) (q (w 0x5b265ac5050cdd 0x4c42934cb7821e 0x1a7c0a088bc997b 0x41408a874c9983) (w 0x5c23a6c45d1406 0x16c3e94cc58272 0x5c23e9c01900be 0x17c5154cc7820e))) (q (q (w 0x140434d868e9457 0x16242cf889d0a4a 0x1af40ed85550b7e 0xbec30d861d081e) (w 0x33263528b8510ea 0x33241ca869b17d1 0x2b425f4c44b0672 0x14041ba83490cf2)) (q (w 0x14ac29281250cda 0xf7c2aa85bf0b12 0x213c1d284090d7a 0x116444e820317d2) (w 0x186c2fd8bd304e6 0x1b8c45d86a505f6 0x185c27f865b10ea 0xab45c2832b0c32))))) (q (q (q (q (w 0x1fb25f4c44b055e 0x76c1d585bf0af2 0x240420684090b12 0x2fa434f886307ce) (w 0x21d437188bb05f6 0x186430b84ff0cb6 0xabc1568b850656 0x16240ed899897d3)) (q (w 0x240402f805b081a 0x1a7c431827307ce 0xbec30d85f90872 0x196c43a86e31176) (w 0xcac30c861709fe 0x13fe15782ad170a 0x3326030805d1331 0x62a27fcbe909fd))) (q (q (w 0x75c5f4c1d903ea 0x169c00c805f00b6 0x1a7c34e83ff04e6 0xacc30c85f90872) (w 0x13fc30d8491091a 0x2e1415782ad0656 0x1745f48cc89997 0xffc248801900c2)) (q (w 0x24525f4c2af0566 0x2e1443a82fb03b6 0xfc06f8432999b 0x333e0f68914807f) (w 0x5e2668c5910a55 0x334409281d3007e 0x333c3e7808f08f2 0x169c5f484fd199a)))) (q (q (q (w 0x1244246881f0a46 0xcac27f88a705f6 0x332c2258875055a 0xabc15983ff10c6) (w 0x118c548448d970a 0x1864246889d0d3a 0x1236665861b055e 0x27da548c4591995)) (q (w 0x1b4a4fbc08f0282 0x18741ba867918c2 0x10ca666c1ed0c2e 0x4940a5816715b6) (w 0xe542074adb903e 0x21d40f682fb199a 0x2b6c20683df170a 0xbec4fb87cf03da))) (q (q (w 0xcac27e859110ea 0x1bac1578b85055a 0x2a4444e84fd0cb6 0x1864246869f17a6) (w 0xcac27f88a70c2e 0x332c5c282af055a 0x43c0818432855b 0x1fd2103c20702de)) (q (w 0x2bfc44e432b8672 0x229c30d86190b22 0x22bc47d85dc891b 0x186c30b82b3055e) (w 0x186c30c8a9689ff 0x334409282068feb 0x1a742258be9113a 0x1fb440f85fb0872))))))) (q (q (q (q (q (q (w 0x7b43e7808d03ce 0xf9c20681ef0f5e 0x186c30c87f510c6 0x2e1443a88a705f6) (w 0x254c1b2408d855a 0xf9c0468253040f 0xab43fa8863091a 0x62a046cb8510ea)) (q (w 0x17e406f84330236 0xd541ab867103a6 0xe5419681db024a 0x2f844c1840d06d6) (w 0x9ac14383ff07ce 0xabc40f861904a6 0xbec30d84910566 0x2e1443a8361055a))) (q (q (w 0x4bc55b8bd0855f 0xacc3a687ce8567 0x22741f3840d03b6 0x17ec21c869d0896) (w 0xbec30d8619055e 0xabe5c28875055a 0x1fb42fd86711001 0xe941d182531176)) (q (w 0x18742048997072a 0xbec30d86170c32 0xabc4278b8510ea 0x2e1443a83e7011a) (w 0xabe2848bf0811b 0x15dc349850917c5 0x2343fa8862891b 0xf9c495408d855a)))) (q (q (q (w 0x1c8c15f872a8923 0x186434f8b828c3b 0x186421c474d8c36 0x1fb412989bc8fdb) (w 0x2e1443a874d10c6 0x1d360468589055a 0x218a3f6c11718d9 0x11643fa889d0922)) (q (w 0x2342c4874d0896 0x2365c28875055a 0x1772156c555000d 0xce41b944918d2e) (w 0x22bc34c84fe8e9b 0x18145df44ff8c0a 0x200617289228feb 0x207e1cb83a10e69))) (q (q (w 0xdea47dc14106ed 0x1032495c3df024a 0x1a041ab49bd83da 0x1fd445a49f78ce2) (w 0x1b82046c08d1523 0x231a54bc59107ce 0x8a41a74ab78aae 0x2e0e089817095b7)) (q (w 0xd1a5c2c3df18dd 0x3cc12d4bd3845e 0x26a43974be981f6 0x185c30c865c98db) (w 0xdbc3d74c6f811a 0x136422c84fd113a 0x32662c88c9886df 0x23432f836f192d))))) (q (q (q (q (w 0x22d21b7c6170c32 0x58a27fc36f09fe 0x19bc3ad80d7024e 0x2d545d988af0b96) (w 0x16c42ab855d0b22 0x13f43d781eb0b66 0x1364352888b0c1a 0x185c30c808d0cbe)) (q (w 0x22d427f884f065e 0xdbc45a8c5706de 0x1a840aa89fe86df 0x16242c8889d09ff) (w 0x13f43d781eb0b62 0x1864046865f09b2 0x229c1b788630c2e 0x21d437288bb0dd2))) (q (q (w 0x1836198834686df 0x213e2c9863d0db5 0xdbe3e7836f18dd 0x218e35a84011711) (w 0x1df2445c579141d 0x52c4f548af8dee 0x229a4f5c50d0682 0x185c30c886306da)) (q (w 0x186432e836f011a 0x24a2431c08d0c2e 0x2bfc54849298d26 0x164444e86190c36) (w 0x7b432f84d90b62 0x185c30c86e3114e 0x218c32e88bb011a 0x23430b861906de)))) (q (q (q (w 0x95c379436f8f9e 0x232c1a542578e5e 0x4a409686fa8f9f 0x22ee2b089c690c7) (w 0x4bc0258049194d 0x97439587229523 0xfa41f187329713 0x315e1fb84229767)) (q (w 0xdaa4f1c11d13c5 0x18641b64c6f84a6 0xdb6453808d0c2e 0x13f42d881ef0f5d) (w 0x186432f836d09b2 0x2d6230bc08d0c2e 0xf8439747af8aba 0x265c13d8346914f))) (q (q (w 0x1fb41b7427b8812 0x2d661048b828fdb 0x250a64bc34113d1 0x1740e8494383de) (w 0x332e1298996994f 0x185a5dfc609177d 0xdb644e836d0b22 0x2344ac87ed1869)) (q (w 0xdb443a87f5116a 0x2bfc1b78bbf1072 0x186430d87f5116a 0x1b40968164811b) (w 0xdbe25d88f086db 0x119230bc5970a4a 0x11cc06884d1015e 0xdbe25c836e8c33)))))) (q (q (q (q (q (w 0xd3230dc6230d75 0x100a1a6c3cb0dce 0x1aea201c77b00f6 0xf9c36e46a98d52) (w 0x1fd62f8836a8fdb 0x183c30a8b8b10e5 0xedc152873e9073 0xe84118834e876f)) (q (w 0x186e1d4861a8e7f 0x11ba43ac6e31231 0x1fc3bf489d89f2 0x258e4b18438916b) (w 0x17fa354c39b0d51 0x2c741ba4aff84e2 0xad25dfc67b0d46 0xddc1f883f50446))) (q (q (w 0x19ba61ac08d06ea 0xd3a666c6150c26 0x1202668c22b0742 0x204c5d24cd38d56) (w 0x2bea66ac08d10ba 0x8ac2f24cd787d6 0xca421045e5865e 0x179611785e499b3)) (q (w 0x1b7a66dc0af00c9 0x214a66ec6ad06fa 0x177a66fc7db07a2 0xe7c3064ce18c4e) (w 0x338e1e884208c1b 0x2a3266accd510dd 0x189c48f839515b6 0x1b8c372886c99cb)))) (q (q (q (w 0x894111837299cf 0x2d865b0834899d3 0x33ae11583ad069d 0x211a06dc13101b5) (w 0x16c5da4ced8dc6 0x2ed634185da80b7 0x2aba677c6e310b5 0x18d41264aaf8262)) (q (w 0x6540c9840a99e3 0x235c3488aa68327 0xad20cac8491096 0x2344af42b5811a) (w 0x237604688dc92bf 0xbb2401c08d1005 0x23437e42ed811a 0x268e04689a28dfb))) (q (q (w 0xf021e2c08d0789 0x2344db43c1811a 0x287e0468a1e936f 0x289a4d0c08d1341) (w 0x2345184a27811a 0x29860468a609463 0x28f249dc08d1275 0x23453c4a3d811a)) (q (w 0x2a060468a8094f3 0x5a4c9c08d1325 0x2341af4017811a 0x29160468a4486bf) (w 0xc72498c08d1261 0x23400e431d811a 0x860468020803b 0xb5a57bc08d15ed))))) (q (q (q (q (w 0x2345ae42d7811a 0x2e960468ba496bb 0x31aa594c08d1651 0x2344874c6b811a) (w 0x30fe0468c3e921f 0x13d262fc08d18bd 0x23453b44f5811a 0x1b1e04686c694ef)) (q (w 0x1c42046c08d1361 0x1dfa4d8c03701aa 0x8143e34cf38272 0x5c3f04cf583fa) (w 0xdd402d81d699ef 0xce40a083f706e2 0x33e60a8837080b7 0xd7a1dac6f70769))) (q (q (w 0x33ee1e5869516be 0x33f600b80210f19 0x191451f4cff98be 0x340e13783151a03) (w 0x1e3a682c0210efd 0x341e00b8021003a 0x2ad410081f70f29 0x315e1928c56956b)) (q (w 0x31f2684c44b0a51 0x8143f24d0b865e 0x9844db4d0d83ee 0x8400e8cf69a1f) (w 0x8f431585dc99ef 0x88447488129a23 0x4940b848e9844a 0x8f431585de9a27)))) (q (q (q (w 0x5c01087769a2b 0x346648784229a2f 0x109420f83f1121d 0x2a044878a989a37) (w 0x243254ccd1b077e 0x19a41a3490d8ce2 0x5c00e8d049a3b 0xe5c1d087329a0b)) (q (w 0x34861d587d69a3f 0x348e0a8814b0ef1 0xd6a692c1e90f29 0x1f92693c2250442) (w 0x1e52694c1f303fe 0x248a695c1f303f6 0x7cc3eb4d2d8742 0x34c604487769a5f))) (q (q (w 0x32a699c3270529 0x6c40df83c5061a 0x32a69ac0990352 0x1a40b34d378162) (w 0xc3c18d82b480d3 0xad269dc2911a73 0x6c40d5809b0306 0x9044d54d3d878a)) (q (w 0xfec15a4d3f8d32 0x740114d4187fa 0x2d426a1c0170042 0x7468b4d458682) (w 0x33f600e8cfc9a2f 0x2d426a3c3f10569 0x293415a4d498672 0x1a2c4464a4d878a)))))))))) (q (q (q (q (q (w 0xb8412e4d4b96a2 0x1fc63f88aaf1a9b 0x208a6a7c20510b5 0x33e26a8c22114ba) (w 0xc5c46e4d5384ce 0x32b665684251aab 0xf3c1df890f14f1 0x351e1fa8d4694f3)) (q (w 0x355e0a581510f85 0xd1a6acc3fd1289 0x2b742044d5b8582 0x189c3488bb49abb) (w 0x1f443e48bb58a9e 0x2bc4128828e9abf 0x24fe49f8d4a9ac3 0x346c513830b143d))) (q (q (w 0x346e0a08c88944f 0x1be26a5c1410df9 0xb0c1da4d63825a 0x324e64989b69acb) (w 0x324611c8c9113ed 0x2702649c3391925 0x244699423d847a 0x34ce32285fa9383)) (q (w 0xd626b3c30f052d 0xcf408481811916 0xc3c13182949917 0x1e603c8aca9ad3) (w 0xad2565c6e30a9d 0x4e43c64d6b8c6a 0x35be09c87789adb 0x35c608883c106a9)))) (q (q (q (w 0x17ea6b9c06304ed 0x23f26bac6dd0c76 0xb6415a48fd8102 0xcec11c82b49aef) (w 0x1e26bcc35906aa 0x6040ea40798632 0x35ee09c87e08633 0x82311c6231041)) (q (w 0x329a2bec56d0afa 0xb8c36e4ca780c2 0x289e1078a269afb 0x177a6bfcd510ffd) (w 0x33da6c0c629087a 0x35726c1c56b0af6 0x4fc6794d5d87d2 0x11e4262846499e7))) (q (q (w 0x18ec21c4d8588ea 0x90c22185de9b0f 0x19c433e85e09b13 0x35b609f8d6c9b17) (w 0x36360a581510efd 0xdea457c8af0c49 0x13bc3324d8f87fa 0x364e0c281a89b23)) (q (w 0x36561108223051d 0x29fe227844d14fd 0x3426c3c44b1b0d 0x237468c4d978166) (w 0x32b41e783bf1a33 0x1bc4314cad83fa 0xcfc69982b49b33 0x1a7c6a0837b0d16))))) (q (q (w 0x3676015834e9b37 0xc943178d470839 0x186604886189b3f 0x2ff26d0c3c50d9d) (w 0x355420f4da38442 0x29e61028a79084a 0x179230ec61d04b9 0xba449845e5845a)) (q (w 0x369622a85fe9aab 0x1bd26d3c5551261 0x7ac63346f583d6 0x2e442b58cfe9b53) (w 0x353c51785c10b8a 0x19ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1182075622925584638699248678375628351238979588),(1,1491011),(3,436899747228819481),(4,139098758217861),(5,9224227824150620070045),(6,441397847553171511),(7,19949194611137382822494212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(24,15369732311),(27,548888),(28,125355601207437),(29,8523251546599468048471),(31,7342691439533838475398),(45,67102504256082619969831065),(52,144128933447737351),(60,6383334645811997974663),(70,1040433780048076967),(75,1108003719927685270),(90,1153051260939149481),(96,562985691240464413),(98,127007553347780),(105,7563957791726800871560),(109,26297162090371741957390355),(116,224307217989731),(117,292764215905853465),(128,127008761372838),(154,15369691157),(155,67074706038837),(173,436896998047211552),(181,761196308224704645),(188,84122707067025),(200,127005875388591),(201,418870503634346005),(202,76471790025018298937933876),(204,15504023716),(209,139103322128532),(259,51681207705638),(261,4564057206446336809721012212007047),(264,1040432130579267720),(267,5839020087),(268,15369732306),(269,1153060608197230779),(270,15053034108739421585474),(271,12148080787),(282,10773132750418941878276),(283,10773348923201055662084),(286,1139536614974136489),(294,810742502202318980),(295,1026915284316102788),(296,1026919682631049348),(299,17613609726801645310645872814238875652),(300,56628540252207),(301,144296838723706290810476723457673614475268),(302,10847144907794660253702),(303,10847144912193109417990),(313,819750800968704134),(314,1035923583082487942),(315,1035927981531652230),(317,19647332235249081842548777),(324,1008912431551160473),(332,1040456870329131143),(335,87971199107093),(337,127008022667411),(338,1806001728584532012),(342,995348849801830425),(343,139103322169540),(345,391851654649405465),(346,102266259734690),(363,815249400767201437),(373,1013431975909367965),(374,604184562976222496840935071894),(378,35737819324438),(396,8191210140627708829838),(398,869296994543485073),(405,8412539555860442194052),(422,76472970819353782246613160),(425,1157564205609951385),(426,103366241058964),(431,633901773084789917900367741088),(433,15369183379),(438,391835709247488007),(439,8389255239),(440,104465886920854),(444,99517413433477),(447,33539064520742),(448,14966300734),(454,981889732597473426),(456,134154513129620),(457,391848905400557593),(474,262462633392378466706752110620),(475,307041168638452088749129302044),(476,307041168527758110209454997532),(480,851279847053607069),(482,1139514621251829917),(489,9224371956933029675165),(505,135254628819094),(513,515041091276020755919761604672),(515,2398355981899418304541),(523,636364051456599911014700556424),(531,80273342496835),(532,13758922888),(535,990891435770577044),(536,887298196832829572),(537,896305396087570564),(538,950348591616016516),(539,124804368744580),(540,130857387475110),(552,1468229558850871302),(562,1035945575865442438),(573,76171329655755785660235924),(574,184724061036560),(576,15053020595190753755202),(578,923326993851793540),(580,932334193106534532),(582,139103322169477),(583,986377388634980484),(584,129757741858980),(585,119860593524899),(587,53332622811168),(594,1153060606586691772),(595,454892702778335252),(596,562985691106394148),(606,4058707082415199346758),(608,1153027620231151785),(609,100616052613255),(634,1013429776952729733),(635,10268885125),(639,14899929271),(643,1751949738842415122),(652,14765555860),(656,138005085651092),(663,122060220711062),(666,123709488226454),(672,1801492083522560018),(679,1153060609606852828),(680,1031423831812808851),(697,139102919516317),(702,1013431426018943123),(730,15436906537),(732,999917328669024391),(739,15101075613),(742,454893802491289620),(744,15436906723),(746,37782953708079925550268453),(751,129757741613220),(754,2150098843603716500108249126813702),(766,9334921796642577686697),(768,14942159953224739758086),(774,68723436593188),(779,68725315878991),(780,569517103277352646072947966097),(781,563017030409134125),(782,2150187976193350061137708989063174),(785,20771398479259925756917312190813782062),(786,1639370194458083372),(793,9335151505515361181892),(796,1135037413527748780),(800,1648378493358686254),(804,131407076245678),(852,68726725025851),(863,68726725247036),(867,981897982156251301),(872,1153060608667254972),(874,130857387319462),(886,1751936540138848260),(887,869298094457880736),(888,1769950938648330244),(889,1787965337157812228),(890,436871705521209361),(891,1751958533056086060),(892,1823994134176776196),(893,1842008532686258180),(894,74357940741665912989597844),(896,140754468380829),(899,968379483134885942),(900,53332421115933),(901,3318037),(902,454892702778163205),(903,1153060606787821713),(904,19949268380100378662846468),(905,292763116192899092),(906,1013431976714690720),(908,3318043),(909,3350817),(911,3252517),(914,3252519),(915,3285287),(916,252559716987521837668862312452),(917,1769972931565568044),(918,14352044320389790793794),(919,1783483730447679532),(920,14499618272979467206722),(921,1819512527466643500),(922,1842030525603495980),(925,2990417),(926,1099008066820137156),(927,454899300049461268),(928,1153045214430232721),(929,391843405828882440),(933,3350847),(934,1107989974220185766),(935,3252551),(936,3318087),(938,12876304794493026664514),(939,14942340130748496445506),(940,14610298737421724516418),(941,1787978535861379090),(942,292766964148019217),(943,1837518131762454546),(944,32039854998555396720312336),(946,1026940575633997924),(947,3219821),(948,3252585),(949,3318109),(950,1153060607593193645),(951,262472305979671133941301526556),(952,2515281262251981717995589676318748),(953,80273342496875),(955,756685010740740136),(956,1026900988382969956),(957,864771401797632064),(959,1134987379439861884),(960,423386199231766547),(963,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,684627416702812184),(971,824251651548455047),(972,657604719426961424),(977,139103590695108),(978,1153060604975915181),(983,563003284902903825),(986,896315842521899142),(992,73752592509750147162587270),(993,1008886589873487968),(999,3468379728164451172372),(1001,67103426624814251550908551),(1008,810728206269186100),(1014,67077591801911),(1016,88859811269309687924940806),(1018,4095641094161963606038),(1020,1013416029299212421),(1022,1153045214430617760),(1024,2251609936497372893390938420232236),(1025,1040435979809554582),(1026,1040449725516931225),(1027,69521167673649411661299865),(1028,7010555477762455486575),(1030,122060220211335),(1032,127008694296791),(1034,7382720599),(1036,60477300727830),(1037,30830486412040401280090116),(1038,7084373967159050666048),(1039,15089914069593136472110),(1040,262472003526792244406432153644),(1046,127008693756039),(1052,105561505751093),(1057,1139534411655708806),(1063,67077122302031),(1066,1107986124788383891),(1067,2150098844208105591415719610859524),(1073,15089828501747556081668),(1076,2150098844208105591415721020260358),(1082,139103322210464),(1085,15369633928),(1087,15369773192),(1089,73752887527039391577047177),(1091,7268841412844082880644),(1093,1013428127618302109),(1094,1040455772025577641),(1095,124809335308436),(1097,36876148667408660526800940),(1102,15101116612),(1107,119687567144360528807575596),(1111,32947139744644019507281964),(1114,9297848144166145523836),(1117,563003286043729945),(1118,1107989974220185750),(1119,8389378110),(1120,6308913214),(1121,113260906021007),(1122,391843406298685460),(1123,33551491928950896100589612),(1124,1013432525396541492),(1125,51682885394454),(1126,34088551882774),(1127,84122774044758),(1128,134154512662661),(1129,14094344325),(1130,270245118056046617),(1131,1067452076055625780),(1132,1134995625105686592),(1133,1139536614907412668),(1134,106115691282594),(1135,106113140965512),(1136,120960373399705),(1137,274854729019115366590001463342),(1138,140752589668572),(1139,689133215487361088),(1140,99516742271076),(1141,139104597352674),(1142,968378385771675798),(1143,127008023134358),(1144,8389509214),(1145,60479448473622),(1146,968383332164452484),(1147,134155184259277),(1148,8389509182),(1149,1107986125593821337),(1150,127004935749767),(1151,67076518060087),(1152,68725785501751),(1153,8449559153044570308740),(1154,125359358795872),(1155,15101116552),(1156,7010469897823791005838),(1157,84122639171612),(1158,135802303979668),(1159,869296994543542434),(1160,30240126828564),(1161,14765629588),(1162,35737819283488),(1163,2150168177918171692144604718940204),(1164,140752589652128),(1165,7382745139),(1166,756688860037414952),(1167,1153060608197492924),(1168,1153060608666992819),(1169,262470492037476332793191841836),(1170,134153036538003),(1171,1107986125593690175),(1172,139102986625172),(1173,9076622340864583655447),(1174,106115154387079),(1175,14905446628855839596585),(1176,633901773675207329297907171490),(1177,53332153073696),(1178,707149264204234888),(1179,139102315061396),(1180,13758939272),(1181,105015844151461),(1182,135254360342663),(1183,8523220013705227059332),(1184,1071983718196240553),(1185,436884902143926289),(1186,855784546259771542),(1187,869294245496037512),(1188,725165861937872960),(1189,11342733448),(1190,123709488152726),(1191,6510305342),(1192,116010759012502),(1193,6308741171),(1194,9445872500154973159629),(1195,1153060608801546416),(1196,127005405552775),(1197,1071980420332527792),(1198,1153052360450875589),(1199,9445746390018014355616),(1200,1153060608667254963),(1201,1040440376714575934),(1202,1153060606787821737),(1203,51682885484566),(1204,968374537145335958),(1205,118208439959606),(1206,106114214838408),(1207,127008023093384),(1208,32989040254996),(1209,563017030140657693),(1210,13758603412),(1211,720660063086346385),(1212,8389361724),(1213,13154000905),(1214,8389492796),(1215,15905824828),(1216,121508719468666),(1217,35737819299878),(1218,87971467567237),(1219,1008928926440472731),(1220,67707742001203571661652110),(1221,15369781412),(1222,53332153090118),(1223,2251609940124593083105291987853375),(1224,756688860038086696),(1225,1139514621721690274),(1226,32989040255012),(1227,34088551882790),(1228,67102467358087024095707278),(1229,6752237998240103989380),(1230,8389492828),(1231,35737819324454),(1232,9445868003702574022860),(1233,1153027619291414685),(1234,83015275585544),(1235,168797668150216573936684183442075429158916),(1236,14647012062339038109700),(1237,1098981675453816996),(1238,262470492037476332793527459884),(1239,99517749076101),(1240,1992356458997481521156),(1241,16040583290),(1242,9003042535651304448173),(1243,869298644079460514),(1244,1098977826827509908),(1245,51681409032214),(1246,436884902143983641),(1247,66497856775238581375606917),(1248,11342758033),(1249,864776896871931929),(1250,109407917236306),(1251,436900847075696665),(1252,67076719566910),(1253,609126650398519927660924878935),(1254,9224227824150620070042),(1255,81915763957782),(1256,30240126844950),(1257,1099004218327728261),(1258,47833453846550),(1259,53332488675360),(1260,238708374114467845),(1261,8117414157133615890579),(1262,68725651243059),(1263,563000534983155732),(1264,1107989974219931699),(1265,125908846616709),(1266,963862685744357416),(1267,9224480056518695641235),(1268,7748434238013413949587),(1269,12282208403),(1270,100615851262099),(1271,8523260544995784310824),(1272,720660062952030231),(1273,139102315061401),(1274,8117553784115428565140),(1275,135802303979684),(1276,170161456337575601869779096912309474443270),(1277,999887088206897294),(1278,1824002384541089808),(1279,135254830145686),(1280,125909249327237),(1281,92919471218836),(1282,83018967040070),(1283,292766963879641105),(1284,67626274054214),(1285,623995531359238162279860240532),(1286,8264789916147530276873),(1287,1013430876867526816),(1288,134154848600212),(1289,562985690770677785),(1290,9002835366219214913669),(1291,7674638264415596716168),(1292,9076811512392852299974),(1293,1108009218089869510),(1294,118210789040275),(1295,869298643609600157),(1296,9003038032051945513128),(1297,810733703222796349),(1298,824255500174696583),(1299,77379554359464781218594973),(1300,69521019978091384634785926),(1301,91819959591047),(1302,1153045214430601376),(1303,1153060607928934560),(1304,1153027620096721056),(1305,1153045214095081632),(1306,9076870067985174544455),(1307,126459139506230),(1308,87971199107205),(1309,13154549853),(1310,1153027620096721041),(1311,8781474434586324025489),(1312,262463237744553761983627837444),(1313,130855843766437),(1314,77378373745326065200660625),(1315,9224227824150620029085),(1316,103366240837765),(1317,1108012517094375535),(1318,626464157218722869561577939092),(1319,1153060609606852796),(1320,1108012517093875847),(1321,115461875736729),(1322,2028404386586195586886435954900998),(1323,124806717800596),(1324,118210654806169),(1325,9445795929613512597664),(1326,1139516820879220900),(1327,127008962699430),(1328,9445602261084834906272),(1329,1040432131183132807),(1330,9261364533069014925476),(1331,936845490254913671),(1332,1031423832416747653),(1333,1108016912255041711),(1334,1107986125795221654),(1335,1040435979809603759),(1336,1040435979809628310),(1337,999899734335553686),(1338,66497856797758229383905413),(1339,7121289985950399873177),(1340,9445872500153026683042),(1341,1008926177124515936),(1342,134155788370125),(1343,2150190460839210870385628521054212),(1344,1139516821281816738),(1345,1108012517093662791),(1346,1108016365720871110),(1347,127008693616775),(1348,9297978754048064987190),(1349,9298194926832661831741),(1350,77380587570812985120686244),(1351,1153045214564942031),(1352,391843405828792327),(1353,6752265019837868179496),(1354,6752319063033396625460),(1355,495449291163705399),(1356,77380587377132908953485472),(1357,9445872513898734125235),(1358,1098981675319574661),(1359,564567155771003225575670390932),(1360,1031430430090764457),(1361,563003286044024861),(1362,122060220588179),(1363,1099008066954502340),(1364,968371786755506323),(1365,118209647976595),(1366,1026926828717899792),(1367,47832917008403),(1368,34088551653395),(1369,118210453495989),(1370,88514981232656),(1371,2535576054278599099717986134999084),(1372,9445872510600199241915),(1373,1098999269451800733),(1374,134156258173157),(1375,16980263117),(1376,69821960097858387293913112),(1377,981897982156210240),(1378,3691388975),(1379,247725470047715335),(1380,7674638256169058181253),(1381,1139548160047980764),(1382,14899929223),(1383,16912310332),(1384,134155184259093),(1385,8389484636),(1386,562980193548083220),(1387,118211393142934),(1388,68725651243067),(1389,90713736257556),(1390,8187682863),(1391,6308634671),(1392,15369633990),(1393,15503966423),(1394,1098981675453816980),(1395,9298127387684947132540),(1396,30239858483222),(1397,563000535318634528),(1398,68725651284027),(1399,1157525168114368566),(1400,96768366002309),(1401,15101100168),(1402,1751951388109856789),(1403,1139516821214609553),(1404,876638),(1405,6308741179),(1406,6308765755),(1407,9076838540037124972679),(1408,15369142419),(1409,108864805675144),(1410,67076719501344),(1411,68723839295520),(1412,120960708944029),(1413,108312969494662),(1414,8412530531066719535204),(1415,8412530502476195242009),(1416,8412683654554367066212),(1417,8191322730618124664967),(1418,15503909014),(1419,35737349513248),(1420,2029367050631890780169),(1421,9297974246605583335548),(1422,12818792542),(1423,9445795929612170174575),(1424,67076719501374),(1425,7382483003),(1426,73752887527039390570430612),(1427,995374690807808016),(1428,8043748802220791185540),(1429,269902968788186869195566759980),(1430,1837529677708247086),(1431,119687567288493311217205314),(1432,130618134431408136),(1433,1108012517094252719),(1434,981902380337037398),(1435,1153027620096893104),(1436,125358687567913),(1437,12684599388),(1438,118211594346631),(1439,114362968227976),(1440,1648378493358686257),(1441,106115154485405),(1442,1819515279198765102),(1443,16040018014),(1444,127008023117960),(1445,9261364528668149719208),(1446,1013430876397756576),(1447,1108012515215138985),(1448,1040432131183288470),(1449,563017030140698653),(1450,14610298741271156064322),(1451,135255434059942),(1452,106113409425558),(1453,563003286043754525),(1454,106115355779234),(1455,134153036538019),(1456,626473226745202411854532853780),(1457,74357461301979076122427542),(1458,99515802632220),(1459,1098984424098521116),(1460,14765203589),(1461,14429888645),(1462,135254360342735),(1463,114362498031751),(1464,74357461319984127709347974),(1465,13960265861),(1466,1098993770954137747),(1467,120960239321221),(1468,391847256133115929),(1469,73752629344685452112052388),(1470,792726454291169289),(1471,463904850171019311),(1472,463906499438460975),(1473,87971467567254),(1474,100616455266367),(1475,9076653868811560542377),(1476,262474118076930293647676858374),(1477,563017030878896181),(1478,15369691343),(1479,515044718053547161499015979150),(1480,140752589545632),(1481,1035950524204638342),(1482,99516540985477),(1483,756688860172288040),(1484,9335178535360133865692),(1485,139103322013844),(1486,12839492372788973019164),(1487,1153051261006373040),(1488,64985961599428849659052072),(1489,855784546259615879),(1490,1139516820879065248),(1491,50780529785106249844555816),(1492,7895963121617574625312),(1493,7785255666367503343748),(1494,10738671751),(1495,10268844167),(1496,87971199090823),(1497,1819512527936544812),(1498,1153060608197492932),(1499,103366241173652),(1500,1099008066954502308),(1501,824251100920053800),(1502,135254360244374),(1503,1130504123730542686),(1504,815243901531111464),(1505,74357424264358147300638888),(1506,58337423119980733416595496),(1507,134155788320978),(1508,1153060608667295932),(1509,140753327890608),(1510,140752589668512),(1511,130857387212871),(1512,391858252256043033),(1513,454896551270432809),(1514,1108007568553951367),(1515,1153051260871901359),(1516,140753327743152),(1517,270246217769000985),(1518,75566940623003906559590578),(1519,35737819299862),(1520,35738154885168),(1521,134155184259205),(1522,292766964819140633),(1523,436899746758762521),(1524,144296838723706290810587421937615168020501),(1525,436878302859436054),(1526,436884899660742676),(1527,1040449725517054102),(1528,139103322128580),(1529,114362364010649),(1530,15033098307),(1531,262474119257666047147430658054),(1532,292768064666312729),(1533,1108016365720846543),(1534,1139544861513105572),(1535,14765236357),(1536,860283747437953188),(1537,99517749035161),(1538,436884902009823261),(1539,436884901674262557),(1540,103908211351584),(1541,98410317651988),(1542,15101255815),(1543,1013431976714305681),(1544,1013430876397371487),(1545,123709958095008),(1546,6510272579),(1547,130857387729111),(1548,12953264263),(1549,15369732244),(1550,127007553347720),(1551,15369650324),(1552,8191295734861366821014),(1553,1031423831812767891),(1554,1139548160517439645),(1555,139104597369061),(1556,106113140965524),(1557,135802303979653),(1558,562985691710398496),(1559,9445872506202152771741),(1560,9076766458802244731033),(1561,92919001432212),(1562,9076667379610442629270),(1563,77380587633871626241056925),(1564,563003285574262839),(1565,423386197419933718),(1566,3468379737510098706453),(1567,633901773380108981306104496285),(1568,68916815426303677304217637),(1569,127005338443912),(1570,16980304077),(1571,125908846813337),(1572,139102650605721),(1573,1108012517094137991),(1574,792728653515522181),(1575,1040435979809603750),(1576,13893140616),(1577,118211258417287),(1578,87971199082632),(1579,1153027619761234080),(1580,887308094182588581),(1581,981897982155882520),(1582,14430101639),(1583,123709689569415),(1584,121502545199136),(1585,127006747459719),(1586,423386197889835033),(1587,184665178586120209),(1588,134155183751315),(1589,633901773896676362166604251298),(1590,2150098843603716468584700197396484),(1591,91813382119446),(1592,563017030140600349),(1593,68725986730013),(1594,32039854998554296873140240),(1595,134155519803597),(1596,74357424264358147099312296),(1597,563000534513369133),(1598,391858251249369095),(1599,1468229559052197894),(1600,436896996973273110),(1601,131400028921943),(1602,87971198992517),(1603,125908847050900),(1604,123705327009940),(1605,846776246285287571),(1606,1031423832416788613),(1607,423386197419933721),(1608,9113506819064171118728),(1609,74356059200793093166407842),(1610,9076766473646994022553),(1611,7748456756011550802067),(1612,436896997308817433),(1613,3006791),(1614,4827785482278566801817606686490711),(1615,75318694191124),(1616,7748474781954932375699),(1617,292749920375586836),(1618,9335151506615073939625),(1619,999908529421893767),(1620,73753182891143742128226472),(1621,1139536614974202029),(1622,9445872482559229968537),(1623,15369691284),(1624,815248301188522150),(1625,53332488675408),(1626,549493036447842323),(1627,5903665252851260653701),(1628,68726859505751),(1629,110016861820443817507520556),(1630,423386199232012307),(1631,1130537661654139028),(1632,1040435979809628313),(1633,7674633757517434462344),(1634,87971199090835),(1635,87971199107219),(1636,67102725657544451289251975),(1637,91813382119477),(1638,7181320242),(1639,436884901674221593),(1640,292763115857453076),(1641,15053097165180512075842),(1642,9335079409979715223606),(1643,6308716599),(1644,9445602264933595349137),(1645,7305658333200229924999),(1646,6308732987),(1647,9334903781686459678748),(1648,139103590449316),(1649,77380587377136757713928349),(1650,77380587539282838314983444),(1651,141304223498304),(1652,135252682399907),(1653,238715522013962260),(1654,1157564204535513140),(1655,1157564204669730870),(1656,76473302878739515617616004),(1657,1134991228871409788),(1658,106113677393944),(1659,981897982156111924),(1660,104465886920839),(1661,77380587534764394274947232),(1662,981897982156128310),(1663,633901772974240064445312925750),(1664,8523220017554390302865),(1665,127005875363985),(1666,1135026966690889852),(1667,1035947774888738918),(1668,109407246106646),(1669,391858251249393671),(1670,106113677393948),(1671,58337644489923968843964578),(1672,1099004218327802025),(1673,87971199090711),(1674,125907236135081),(1675,981897982156013608),(1676,77378373736312819101745312),(1677,123707340300436),(1678,67623992074276),(1679,14905446628856040955950),(1680,6198808639032118452264),(1681,1026921330488934500),(1682,5756032705080064180249),(1683,134152566628500),(1684,88520954478620),(1685,88520953921552),(1686,17614096554156082120668584884350394414),(1687,756693258352263196),(1688,6198795139782940868648),(1689,1108012517094187174),(1690,344402312522002174164126464620489035808901),(1691,6494042131851214160008),(1692,102266461036706),(1693,6862949995027451101320),(1694,626464157218677832465591206033),(1695,1031427681043259561),(1696,105015642783906),(1697,981897982155915292),(1698,1040432130579153043),(1699,869299743725289634),(1700,1040432131384615062),(1701,74357940741665912989622420),(1702,10847144917140509089798),(1703,869294794445946934),(1704,869295345544487036),(1705,104465886945415),(1706,633901773675207330947912835234),(1707,1008906931979452512),(1708,100617059377302),(1709,490925348289396781),(1710,67074571862063),(1711,77379369905517797554552856),(1712,8412526042313049579686),(1713,122406949266701350246432772),(1714,269902967459890680502558244892),(1715,96218610172040),(1716,96218609942663),(1717,9335119980315284979874),(1718,819739254955474998),(1719,8412404431376664789092),(1720,6678505071188846551193),(1721,1035937327917416615),(1722,9076838540034976989246),(1723,102266125434927),(1724,73751411787511295856885908),(1725,6641517000300547833908),(1726,67074370428967),(1727,824258248550875200),(1728,15369609380),(1729,9335065932723052249140),(1730,1035945575193837702),(1731,127004733988935),(1732,129757741392005),(1733,135805055565988),(1734,1135007721545826428),(1735,9076622340865188479126),(1736,140753327726768),(1737,8117553768722064375948),(1738,11812544675),(1739,7674777876553801015432),(1740,123615875086315979421130761),(1741,8523220015354763034774),(1742,270245116042616837),(1743,633901773416831315076437057698),(1744,633901773896676362165463302301),(1745,1139544861513105571),(1746,1108012517094449318),(1747,633901773675063208062315937885),(1748,436871705521192977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2673120,get4 s2673120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2673120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc726d5c395069d 0x8045228423077e 0x353c5c84dad87ee 0x36c62cd8cfc9b5f) (w 0x33fe5178daf19fe 0x10e2675cceb10d1 0x366a6d7c4550c86 0xb3c0674db384de)) (q (w 0x330e0488cc2859f 0x10746dac62f11b9 0x190c3314db78d9a 0x36ee321865a9b73) (w 0x10e265bc089196d 0x33c42f04dbd85ce 0x1782678c6910bb6 0x17fa6dfc4430496))) (q (q (w 0x190c3634dc180be 0xc7c527865d0d5e 0x176c21e8c59079e 0x1a442e786270bba) (w 0x31663dc86090f92 0x1b1a6e1c3cf11b9 0x1abc5ae843d17b2 0x2282363c5dd0bb6)) (q (w 0x37164188bd98c12 0x1824409869117f9 0x2ff611082270fe6 0x24c4a5890f0529) (w 0x1a0c3634dc7811a 0x189c3488a4f0436 0x252e049894a8d8f 0x20926e4c6090f91)))) (q (q (q (w 0x32926e5c8490c12 0x252c3db4ca58d32 0x1edc36387c89b9b 0x37464a587f29b9f) (w 0x351a6e9c32d0321 0x9e45fe45fd8bfa 0x2efe3438bbe9bab 0x353a6ebc55513ad)) (q (w 0xc946ca4dd9825e 0x377627c89649bb7 0x35826efc3f719d1 0xd041b94d6184c2) (w 0x378e16c8cea9bc3 0x2b0a6f2c21b16b9 0x293c32e86af0c86 0x176c16682c5094a))) (q (q (w 0x189c2e785dd1952 0x181c43788710d22 0xa526f3c2790c12 0x10f43194de984c2) (w 0x36e62718db88c67 0x19146f5c4e30cb5 0x86c35782b51586 0x37b631387ff149e)) (q (w 0x196c32e84671b79 0x10f46f689930c8a 0x21c42e78cab0bb6 0x189c34a87ff0c0e) (w 0x32ae2718dba88cf 0x1b446ddc62f0569 0x1b3c34186b11666 0x18bc163865c9b7b))))) (q (q (q (q (w 0x285e18a8a169bdb 0x2fea6f7c59b002d 0x2c15a4bfb8c86 0x24645c88d828017) (w 0x37c60ef87e49b07 0x361a6f9c14106f5 0xf8c4634df584a6 0xad2463c6df0db6)) (q (w 0x37de34186b11666 0x16f26fcc6831951 0x200a6fdc4e10b42 0x1be468f4dfd9a82) (w 0x35ae3588d6a9bff 0x1b4c31a8d410015 0x37e66fc86ca8017 0xd1a48dc91b068d))) (q (q (w 0xcc44914e018bca 0x1b3c6b586d09c07 0xe141ed4d6b878a 0x363e1378d8e9c0b) (w 0x26fa703c22b068d 0xf42f0410f821e 0x110e044844302de 0x26ba4dfc69f1b1d)) (q (w 0xce46464d8f8672 0x35b60a08d6c991b 0x368a445c1f91115 0x1a646df4da3844e) (w 0x2cce34f8b329b7f 0x1c425b1c69d16c5 0x1ad40ca4711806e 0x206e215881a832b)))) (q (q (q (w 0x35e206dc33701b5 0x1a446b5433796be 0x1bf669386fc9ad7 0x2fda3e0c69b0f81) (w 0x10ac53f4bf78856 0x35e63728d9e94ff 0x379a3f8c0050fe1 0x1a44005446788ce)) (q (w 0x224e57c88928017 0x146a69ac0151a69 0x1a542c283590d1a 0x368a6cfc3d7023e) (w 0x141406d4da38d22 0x1e60fa807881b7 0x29e202dc1fd00b5 0xf140054a798dce))) (q (q (w 0x34d60fa8d348017 0x36c66fd8db10b79 0x16f62cd856b0b79 0x1b3c36886b11b75) (w 0xdea704c3c51b77 0x11da705c67b0d0e 0x326c3204e0d80fe 0x383e116834a9937)) (q (w 0x38460f381ed0f65 0xbf41808cdd0771 0x384e0f689bd0816 0x330a388c04f0e21) (w 0x34e46f44cc389fa 0x1a5457283c31326 0x38564c983369bd3 0x1ddc70bc6090ef1)))))) (q (q (q (q (q (w 0x20cc30288349c33 0x181c45148358b6a 0x181c3e54e1b9062 0x18243f34e1d8f72) (w 0x1fa2710c7d71c3f 0x38963eb8e238c0e 0x1b826e4cdc90f71 0x16444c682071bea)) (q (w 0x16f62de8764840f 0x389e2b5859b0b81 0x2172714c4e11699 0x38b64138e2b8c12) (w 0xdd2717c3e7040d 0x32a2718c67d0d16 0x38ce2e78bb9059a 0x212a71ac45d0865))) (q (q (w 0x228a71bc8490c0a 0xf7c3704e39920a 0x10e4345863b06f6 0x149c22581250bfe) (w 0x38ee2c8869f131a 0x38bc4c687110a4d 0x221c49f47118b22 0x38f62f48524927f)) (q (w 0x1f2a70ac6951c29 0x310a71fc7c90c0a 0x1f9a720ce150126 0x2ae415a4e438c0a) (w 0x205a722c6951326 0x10da723c8130c0a 0x392600e8021002e 0x392e34186750d9d)))) (q (q (q (w 0x35ea726c5971035 0x30041b94d7b827e 0x1b143648e4504c2 0x17842ef8d8b044e) (w 0xf5419c82410d22 0x1c2463a46c99a7e 0x263a600c4970b62 0x263e46086db160a)) (q (w 0x1f942c28d031c11 0x2c144494c758f52 0x58a727c6691a07 0x14344f44e518252) (w 0xdec13887770216 0x58a4f4cbbb0d3e 0x8cc42b4e53825a 0x149272ac73f069e))) (q (q (w 0x1d443ab8c7f0a7a 0x395e09685268ea3 0x14f63ab87510a7a 0x1f8272ccbb30815) (w 0x1b2a72dc1510296 0xf45cd4e5d8d5e 0x173c21f898b19e2 0x189c71988da9cbf)) (q (w 0x3986346819091b7 0x398e2b785811a2d 0x3996085850d126d 0x544733c07b19b5) (w 0x1eca734c27108ba 0x107c3c983d103ca 0x76c3db83f71b5a 0x30be2c28c2e9b5b))))) (q (q (q (q (w 0x338a735c6450cc5 0x351c4014ce38652 0x33c401e8a749cdb 0x173c2c2843f1316) (w 0x280401e851894eb 0x10547354e6f8892 0x13e448c8dbd1502 0x105637385770d3e)) (q (w 0x39c621083111261 0x39ce2078281069d 0x36f45fd862d0925 0x1abc3688e4b0d3e) (w 0x16445df4e758d9e 0x39cc1ca86cf1cef 0x58c09282ad0d26 0x1c3c6fe4e7982d2))) (q (q (w 0x58c3ce812509fa 0x1c3e73c87f71b52 0xe5c4978b171a3d 0x39cc09486f91cf3) (w 0xdb40b4816300e2 0x1c3c001883d10c2 0x1b3c16a86ca8e1f 0x1c2aa8e7b9cee)) (q (w 0x1a4c0b181251bfa 0x1c3e38787f3104e 0xdd473b83cf1535 0x49434f83f71006) (w 0x275c2aa8de702c6 0x36cc5404a9b8e1e 0x26326d9ce75079e 0x15546d94e7d8a06)))) (q (q (q (w 0x58c2d78db3824a 0x1fcc414869313ca 0x2a6e38785231536 0xe5466f8de31501) (w 0xdb43cf8a3d1bc7 0x20f43fd88611b52 0x2a6c0018853104e 0x7b46f3470f8e1e)) (q (w 0x39fe2c287d49537 0x3a06540826f1a01 0x1ad459383290842 0x39c2741c3f71cfe) (w 0xc4c2104e8587a2 0x3a02743c3d11c12 0x3a1c3ca8e710652 0x338c3cc4e7187ee))) (q (q (w 0x7c00a801b0faa 0x3a0c34983f71ce2 0x7840f581db1536 0xfdc2c28e849537) (w 0x20a43cd87d70d26 0x7b40ed8a9b0fe6 0x28f254dc1e103d6 0x214c3fd879f19be)) (q (w 0x7b40f581e11536 0x18bc612470f8e1e 0xdd41ec8687147b 0x1b4a54dc69f1006) (w 0x338e6fe83c50c5e 0x39c6112822306ed 0x3962740ce7719c5 0x2134420883f0df2))))))) (q (q (q (q (q (q (w 0x1b4c1ca8e858692 0xdd419686870c5e 0x3a2615b86930d3e 0xe5474286691391) (w 0xf7c73b862f0da6 0x375c6fe82b71d12 0x4a40b4807106da 0x58c0928e710d26)) (q (w 0xab441449c98d3e 0xa9c3498e80855b 0x27826ebc7f31bfa 0xe8c205834907be) (w 0x4941568dd70fae 0x2724412882902c6 0x56c2d842ad8d3e 0x1c3c37282ac9393))) (q (q (w 0x7d453a8e2c855b 0x39cc1ca83a30fb6 0x2bbc4f0c83d104e 0x209c6d481690f3e) (w 0xab638786b5055a 0x1ffc6fe82a71d01 0x147a53ac6930b0a 0x6c422083c51cc2)) (q (w 0x1dec6ebc099023a 0x1a4c53a81510296 0x270c3d087ff0b0a 0x29d60f581ed03b6) (w 0x3986138845d1ccd 0x206a733c32d06f5 0x1b9453a4e858976 0x20a253ac2ad0e1e)))) (q (q (q (w 0x29d45774e898dca 0x1ad438782ad03da 0x2ee411787c8855b 0x1b4c1ca82cd069e) (w 0x12dc48b470f8c5e 0x10344a786e105fa 0x1554387880307be 0x39dc2d785b1092e)) (q (w 0x1a4c3e680370b22 0x1c3e3dc87bf19a2 0x6c408e8e610f21 0x26c2c283d913da) (w 0x7bc6fe87b30f26 0x1edc38781db03ce 0x12ec400470f8f7e 0x14ac47985031182))) (q (q (w 0x164457e84970a4e 0x29d63e680371003 0xe541e28dd30691 0x161404c811d0362) (w 0x52c3d987930f22 0x76c0f381ef02a2 0x3344387812514ea 0x1ee43dd87b70f7e)) (q (w 0x351c1378e668e1f 0xe541e78a810692 0x1b9473a4a758d3e 0x164434985af0aaa) (w 0x1eec3db870f14ea 0x1e4c1fb8cd89ba7 0x39d42c287b303ca 0x1edc53a81db0d26))))) (q (q (q (q (w 0x1eec0928dd30dca 0x1c3e15687bd0e1e 0x1f242e78a4b11e5 0x232c225834b045e) (w 0x1a7c2c8870f0a56 0xab43dd87b90f7a 0x1be473c8e72855b 0x1f941d18e728e1f)) (q (w 0x292e2bb858510da 0xdd41ef82830819 0xe5434f86cf0d0e 0x1a4c5258de71ce6) (w 0x2f22141c169024a 0x25844934a4b8c5e 0x292c1ca82d50816 0x20a44188dfd0aee))) (q (q (w 0x1a7c0928e710506 0x229443e870e8507 0x4a403886e319ce 0x1c3e1418169025a) (w 0xa0c38786e31061 0x33b46c14283855a 0x5a4039879d0406 0xab41418825108e)) (q (w 0x1cc4f0879e8507 0x58c141882710a6 0x39c463a428382d2 0xbb2387c6930d3e) (w 0x1a1434383770c5e 0x1a7c5e48e4b0d9e 0x215a176c5770d26 0xf1430882fd0fbe)))) (q (q (q (w 0xf7c13786dd0812 0x19a4116837506ee 0xe541a4834f065a 0x7a40ef870f05da) (w 0x379c34f8e7119a2 0x32c3418a5085db 0x71467183210f86 0xa9c0d881ad023a)) (q (w 0x2a6c4f6809b07b2 0x1ea43f28dfd0b0a 0x1b8c349869f1ce2 0x76c0f4870f83be) (w 0xdb415682ed19ce 0x32a493c1250506 0x1a2c36982cb14a2 0x9c405783770d0e))) (q (q (w 0x6c408e87e10597 0x1f644f683d90136 0x77c2bb8dfd0f3a 0x1a4c41f884703d2) (w 0xab40928e71124e 0x249e34f828303b6 0x1f946ab85851bad 0x2786349880f0f52)) (q (w 0x6443178dd50569 0x2f2436786870d62 0x14a2525c5770d26 0x19b419988cb1c9a) (w 0x292c1ca83491537 0x379a525c9e10bce 0xab41768a4b03be 0x1cc1b6828303b6)))))) (q (q (q (q (q (w 0xbb6493816500e2 0x292e34f8e711bf9 0x1c3e03981db0e1d 0x16fc11785890f9d) (w 0x15dc72f84fb10de 0x31023e7c86d0f42 0x232c0d6834b013a 0x16fc2c4859b0386)) (q (w 0x210a0d6ce2909f6 0x6b43cc8015023a 0x6c20d6c5771cbe 0x6b2620c099023a) (w 0x397c3f341ad80e6 0x5440a581ac99a3 0xd24117839519a2 0x1c3c4f08a9b0696))) (q (q (w 0xab417687cf03be 0x1cc1b6828303b6 0x179c493816500e2 0x149c2808abe835b) (w 0x13ec2df85891192 0x6b4423879d0aee 0xab4493816500e6 0x1dda0d6c28303b6)) (q (w 0x26c0d8811d0596 0x1a7c6fe89ed07b2 0xb2e2bb86930fe6 0x6140df84f50199) (w 0x26408e80670352 0xb2c0928bbb02ca 0x77c2bb879b0fae 0x6b4414883103d2)))) (q (q (q (w 0x6b614181db055a 0x1e7c67785770e81 0x6b442d885303d2 0x6b6156828303b6) (w 0x1f0a0dfc80f1489 0x6fa141c9ed1882 0x1cc0dfc7a90dca 0x49453a883102d2)) (q (w 0x342165c847101e 0xbb605981d7098e 0x211c4078a75037d 0x24c41378e0a837f) (w 0x1b9427ac4210d9e 0x6fc0ee87e50b0a 0x49453a83f70596 0x211c40781ad0d26))) (q (q (w 0x66445041bf855a 0x2a6c1a58229045e 0xdb42f3816500e2 0x80450681688597) (w 0x211c16581bf03b6 0x6fe15681ad1062 0x1b3c27a82231c15 0x894111837a8597)) (q (w 0xb2e34f82cb14ea 0x1a4c27ac12507ee 0x1eaa387c6e70aee 0xd2c11787411cbe) (w 0x59403980711536 0x1b9c2bb85e70e1e 0x1b9c6c1470f86da 0x2f8a387c70f0e83))))) (q (q (q (q (w 0x15dc34986cf0d0a 0x12c40d47cf8dce 0x232c29484b9124f 0xe541a4866d0666) (w 0xb2c5dd80250f9e 0x1b9c27a85e707ee 0x13d40b286930aee 0x15dc349870f104a)) (q (w 0x6b40df82050dce 0xc2008de2837f 0x1092165c8610ff6 0x58a25cc41f1aaa) (w 0xb2c25c81db1bb2 0xdb434985770dce 0x209c41e87fb10b6 0x6b615681ad037e))) (q (q (w 0x6fe2bb86931ce9 0xd3c1178e5f0f91 0x1ee43dd82ad0f8e 0x1b8c0df42cb835a) (w 0x1f1c3de82cb072a 0x9420d6c1ad055a 0x6fe1478af105a2 0x366a156c2e90569)) (q (w 0x2392165c2691bba 0x38d20dcc9190372 0x1a341a0888d17c6 0x2846bb44f58d16) (w 0x6ac0d88d1f0306 0x1c3e012811d0df2 0x351c36682d1051d 0x2d441b886870826)))) (q (q (q (w 0x34b2209ca9904d2 0x23041a48b0507d2 0x125c33686670a06 0x1b362c88e3b15fa) (w 0x1f3e2b785811a85 0x39d46d789318b0a 0x161400387e4941b 0x24ac2054a458aaa)) (q (w 0x2df2495c1df1946 0x2a6e207816905f6 0x1b325bec80f18e9 0x164457c8e3b085a) (w 0x2a6a366c26903da 0x26cc2fd4adb95b6 0x1b4c34186a31c16 0x31d634f8d9b0c5e))) (q (q (w 0x7a40338d350f51 0x355c0b18165023a 0x29143f28c75024a 0x1b36366880f04d2) (w 0x24ae1d18c0b1255 0x1b3634f82690d9a 0x1ea41e283271a01 0x7b40f4880f0fca)) (q (w 0xe541a782291536 0x9a434f892b0d9a 0x199c281898e8d9b 0x7b42c884971c76) (w 0x1b344268841108e 0x2802366c2690bce 0x6b24c7c5cf0486 0x1b544e546cd8d9a)))))))) (q (q (q (q (q (q (q (w 0x1b6c1ef863b0872 0x164471d86671182 0x1b3443689cb8d3e 0x1b3634981ad04d2) (w 0x1b8c506c2691419 0x9a44958adb072a 0x89c6354a9b8d3e 0x26fc1ef8d750d06)) (q (w 0x2b6e134869f06f6 0xa442e186510871 0x14a403385890896 0xa4633681651196) (w 0x8a4148812515b5 0xd241a7832d0cd2 0x24ac2bb8a0d072a 0x22322e1c69f04d2))) (q (q (w 0x842328c4370866 0x52c3288d410476 0x1b8c2e14a0d82a2 0xb2a2e1ca9b03b6) (w 0x1b8c0dc86e30fee 0x37b2165c5c30aee 0x1a7c6cd837b1366 0x58c0ed82908b87)) (q (w 0x19a411485c3024a 0xe541a4834f065a 0x9a434f86e31b7a 0xb2c41f85770ffe) (w 0xa4634986cd035a 0x1cca165cd1f1ca9 0x150a2e1c399074e 0x150e2ca85030d56)))) (q (q (q (w 0xeb61ce83ad0e65 0x2d4453a86790825 0x2a640ed8163024a 0x272c42344138dca) (w 0x377c53c82690826 0xa460d6869f0522 0x18b455f86851731 0x1b8c27c8db10827)) (q (w 0x26f2366c5770d26 0xb2c5d9807505fe 0x1cfc37886f90dfe 0xb2c727870c8597) (w 0x2172165c1ed0e7e 0x179c2c882cb184e 0x5a434988610006 0x7b40b1812d0252))) (q (q (w 0x9e442986cd10b6 0x4a60d68291107a 0xb2e37385a919fd 0xb2a17fc16303b6) (w 0xb2e2d482ff1bb2 0x16146178db51d0d 0x76c0f087db0dca 0xb2c42d86930ff6)) (q (w 0xad45408ab885ff 0xc9433189650c8a 0x16bc26c855515de 0x216c2c882ff0b62) (w 0x1a4c09484010596 0x6b435a82910ff6 0x15dc0ed88748253 0xf7c0dc837a8523))))) (q (q (q (q (w 0x36f41ca84f50816 0x9a434f87b70dc6 0xa442bb86930f7a 0x4a43df81ad0252) (w 0xb2e13489ca8523 0x1ef217fc3310691 0x6b414887c70596 0x1a2c62742918252)) (q (w 0x112c31d83df0c06 0x149c29588f31182 0x1a4c20a44f58d3e 0xdcc4b28d468c07) (w 0x2b04499834109b2 0x1f1c37283251b5a 0x9a434f87b70c06 0x18ec51a85248c07))) (q (q (w 0xa42366c6e11182 0x6b409487bd0c06 0x21cc548861c8253 0x1d0c4b883ed07d6) (w 0x24441b3836905ea 0xaca0d6c12f065e 0x4bc40c863b179e 0xf9c148c12f18de)) (q (w 0x6b430ec83f0c07 0x6b609482790bce 0x1caa39fc5050e51 0x1ca43918505199a) (w 0x2a4415f837d04ba 0x1d0c4b882e10056 0xcbc4888b7906d2 0xb8609783610006)))) (q (q (q (w 0x30ec43acdf511e5 0x211c2c889339932 0x4bc0b181db0e82 0x9e417081ad12cb) (w 0xb820d6c5e70252 0x4bc19789111632 0x13ec60889ba9367 0x76c5f688470aee)) (q (w 0x20fa4ddc12f02c6 0x179c3a189b312ca 0x2094039879d1376 0x179c0d687431366) (w 0x42c4ed41ad8252 0x149c1f6873e92cb 0xd840018c651876 0x361c479473f825e))) (q (q (w 0xd3c15c840e9367 0x4bc49949bb8742 0xefc5ae49338b22 0x1e4447e87b893b7) (w 0x4cc098870f0bca 0xc0fc896505ea 0x8a43e687b706c2 0x1ecc2c28397072a)) (q (w 0x230471741318746 0x1f1c387c3e70b22 0x24444b881310f7e 0x6b43dd81290f7e) (w 0x33d41ca84b88263 0x1eec34987b712e2 0x4a42d486e70aee 0x316a098c131035a)))))) (q (q (q (q (q (w 0x17ec22a808d0c6e 0x1abc36d863b0bf2 0x392c33d86a30d62 0x365a31bc6cf0da2) (w 0x13643c983230122 0x1ecc62d81db03ca 0x15bc2c085af0b5a 0x1a4c31b85550b0a)) (q (w 0x1f22191c7c70b22 0x230410346378332 0x14429542078b22 0x23f609983690da3) (w 0x1cbc37c87250fe1 0x173410383ed0e66 0x6643e4870d11fa 0x25c415f859119ba))) (q (q (w 0x4c43e389110452 0x1f341b080030bce 0x4a40d687bb065e 0x1a4c2c28da08253) (w 0x99470487da8263 0x1f720d6c22304d2 0x15dc47247f183f2 0x34244464a358b12)) (q (w 0x1a2428d4a758a02 0x16143498e091666 0x29e642d880f0fca 0x4a407c80ef146a) (w 0x1a8c5a38c9c946b 0x1a8c58e86830d0e 0x2ae634282189537 0x366c09289b30a55)))) (q (q (q (w 0x1f5454d86cb0c5e 0x1a140d149b38fb6 0x15dc0fc89189583 0x15dc0d689b315b7) (w 0x29e4349812901f2 0x28d409480f901de 0x9bc09284f49367 0x740108430946b)) (q (w 0x111622484450926 0x6e40de827106e1 0x1f5447289191086 0x38220dec5770fb6) (w 0x2b6c0de4a7984de 0x6f609480ef01f2 0x1cc0f489a51495 0x16147048b7d054e))) (q (q (w 0x20c440787e510da 0x3e44d981bd10b6 0x6fa0dec6930252 0x38240d68627061e) (w 0x1fec3ed8585187e 0x4a407c82cb0d26 0xff409841ad837a 0x6fe2c88a9b0076)) (q (w 0x147c0a584410861 0x9bc0988685177e 0x1a4c2c881bf04e2 0x358c40041318b0a) (w 0xe542078301125e 0x1f7c5228afd1cea 0x1f6c3eb87dd1386 0x164457c86930b52))))) (q (q (q (q (w 0x20061118a78837f 0x189c71649b39396 0x16c432284d90cb6 0x1fec4298e0903da) (w 0x16440df85851366 0x3ec07c81ad0d26 0x6b60de812901e6 0x14920dec14b0ca1)) (q (w 0x366a0dfc42b085a 0x10ae1348c7507b2 0x110428f888f14e9 0x203c21581251aae) (w 0xa0a215c5850d26 0x27845258e6107b2 0x1f942c287a903ea 0xfa40968dfe8507))) (q (q (w 0x7a4206840f02ce 0x20c41418073060a 0x21f445287e50856 0x3bc67386e319de) (w 0x4a407980fb01f2 0x12ec49341ad835a 0x3ec0ae852b11e6 0x2e720aec59101e6)) (q (w 0x1d4c3ba8c7f1cfa 0x5740b3812d10c6 0x214c0f685b1000e 0x1ad416582838006) (w 0x164407d80f90bce 0x24bc5d989bc8857 0x4b452586f9056e 0x1f7c57e8167024a)))) (q (q (q (w 0x2be43eb87dd1386 0x494740442d8b22 0x5740f68167124f 0xb2420149e18bce) (w 0x6c44b28c41149a 0x16143d08ab509fa 0x249c37a4403878a 0x20a42c286930806)) (q (w 0x9bc216858513c2 0x179c0ae89cb0446 0x3cc07d80f901de 0x179c35a82830d26) (w 0x10ac2c880fb01f2 0x12e20aec129035a 0x337c2c281ad841e 0xa0e3fd87db10b6))) (q (q (w 0x1a4c3f287d50829 0xf442c28e748807 0x3e40ae86930806 0x4a407c82830252) (w 0xa0e349815d0802 0x16143678685126d 0x9bc540440387a2 0x1f543498e751396)) (q (w 0x76c0f58e828857 0x1f6c21585550b5e 0x1a4c14184030b22 0x57409480f901de) (w 0x366a0aec15d0dca 0x36f45cc82d50372 0x1a7c3fb82691582 0x1b474242838aee))))))) (q (q (q (q (q (q (w 0x100e0b3852b11e6 0xa0c215c8db1b95 0x20f4349812901de 0x292a141c15d0aee) (w 0x1c09285551cf6 0x3dc16588250806 0x4a42f387d901e2 0x7b42c8883d0d26)) (q (w 0x57441f8283108e 0x4a40778130885b 0xa0c423883d0fee 0x2eca098c42d02ba) (w 0x64c5258601056e 0x100c0038125025a 0x3c407b82cb104a 0x210442681290bce))) (q (q (w 0x33b40f68591107a 0x64e0ae883f0262 0x23cc25d85030ec1 0x164429586f50a4e) (w 0xec13789270507 0x384c2d8849707be 0x1f642c282cb104a 0x33b42c881ed0326)) (q (w 0x213435a883f0262 0x20f434987f71082 0xb2c423403b82ba 0x4c634987f7082a) (w 0x4c434985770855 0x16bc6d984028327 0x1fdc07880f703c2 0x4c441286e50d26)))) (q (q (q (w 0x2a6a098c5e70b22 0xf442c286cf1002 0x211c2c881310fb2 0x20f401d86e50326) (w 0xee094815d0d26 0x24cc4368ce715b5 0x4c609782f50fba 0x4c20aec12f1901)) (q (w 0xec094861d01f2 0x1b9c2bb85c08263 0x259422087c28327 0xf442c286930a3e) (w 0x76c2c481930fca 0x14040b38c990a56 0x114685804900a2 0xd8400182790e52))) (q (q (w 0xfb4197812f06d2 0x8ac000419396f2 0xd1c3f587d7045e 0xd84001839507a2) (w 0x1b9c0d64001865e 0x24cc68641ad87a2 0xfb41f58001083e 0x179c0c98b7907be)) (q (w 0x3ec07c803b01de 0x4c4372812901e6 0x30ec368873e8003 0x8143a04403825e) (w 0x10544998846882b 0x601d81310002 0x263eb800913d1 0x103c20583e3125d))))) (q (q (q (q (w 0x4c654887288077 0x165420ac5030a4d 0x19fc3448a508857 0x3bc421851b150e) (w 0x15dc34987b70252 0x3fa216c0010f8e 0xdc376861d8e0a 0x8a411786368da3)) (q (w 0x1cfe2828cbc8c6f 0x1d423a0c1f51a79 0xa1426d8d1f00d6 0x125c2d883e9081e) (w 0x7bc4a183050b5e 0x1b943df87410f26 0xdc2f385851002 0x164434987cd0f6e))) (q (q (w 0x94c16587b90c6e 0xd1a035c9cb04de 0x1c461d187110cda 0x1c42400c6e518b1) (w 0x1ac3d980fd01ea 0xb2c3dc863701de 0x4a416588010f7e 0x34ea035c0010f76)) (q (w 0x8a4331843908d6 0x2a041a3808d0c8a 0xc8c1ca83cf077e 0x23637287b7064a) (w 0x76c1898da70b5d 0xd1c1ca841f083a 0x1b9404687b90c6e 0x81c1ef83e70f7e)))) (q (q (q (w 0x164403587bd065e 0x1a4c3db842d0b52 0x149a035c0010f76 0x23636889b10a0a) (w 0x1b841298d871319 0xf9c2c889831182 0xfb412a89968253 0xefe09d8d448647)) (q (w 0x1f0a216c60910dd 0x332235c107022e 0x1a8c5b04637815e 0x72388c6df12a6) (w 0x2b1a24fc49f0992 0x15dc48c44c98266 0x1ac0ff88018dc6 0x249e15580a691b7))) (q (q (w 0x200a497c7351659 0x10441e78a81146a 0x26c60fe8ba49287 0x2a024f0c32f17a5) (w 0x27a6211842505de 0x2e8a51ac1070a35 0x351a526ca810822 0x294620e86650c5e)) (q (w 0x189c21f873d183d 0x3f4386473d8d26 0x15bc285851694eb 0x18144564a798d26) (w 0x255e4ab8a369523 0x38ca54dc09312d9 0x7dc25c4ab58c4e 0x2b42560c6930b0a)))))) (q (q (q (q (q (w 0x232c29383490a02 0x73c4c381d6958f 0x1bd2176c0b105da 0x8e41ab4987825e) (w 0x2b6e5bd85e295a3 0x36dc46e868715a1 0x2b461e583250982 0x93a1afc1fd06bd)) (q (w 0x2cdc54e87a51bca 0xf2c5688a5d0672 0x124c285868e8f4b 0x198258cc225044e) (w 0x231258ec62f058e 0x1f5c3dc80f903c2 0x1a4c2c28c36918b 0x2ed43578444965b))) (q (q (w 0x15bc62d4b478a9e 0x3e41b68cea96c3 0xf4454087e705b2 0x220440988ad072a) (w 0x2df607c87e696f7 0x33925dacab51c35 0x2efe349851f01de 0x15dc0d1868d085d)) (q (w 0x2f3e4078cac885f 0x38e2605ca811b75 0x237405c82f904ca 0x1b2c3168a7b0c8e) (w 0xc9428d86850a16 0x1a4c4078c0b054e 0x77466187a88d97 0x302c097816303b6)))) (q (q (q (w 0x358442d41dd901e 0x302c153832503ba 0x34cc71c41dd901e 0x392c33d87c304c6) (w 0xf44596811d0216 0x1b2c07781dd0fca 0x203c6058bcf0f8e 0x203c3498ad10d26)) (q (w 0x1b2e6dc8e3883bb 0x294619284e314a1 0x115404984e308ed 0x160453d4b2d9c72) (w 0x30465a38bcf8ade 0x8f469c8bd70569 0x8f631386830d62 0x2f5e1928bd71501))) (q (q (w 0x309e15383251ac1 0x2d1a61bc7250f09 0x374091423d847a 0x31661308a80987f) (w 0x10d2635c5850fc9 0x1db47224c6f8926 0x31d61f587328edb 0x2e3a560c3d11581)) (q (w 0x1f2a63fc2a7062a 0x20a264ec7e903c2 0x1fcc41288270f4a 0x7843ed4cbd8d26) (w 0x157e2af85b2999b 0x2eaa17ec2fd0819 0x334628d816f0a1a 0x25c456380ef024a))))) (q (q (q (q (w 0x1a4c5b484b9072a 0x23c6cb44b983fa 0x138c0f2879b0652 0x12e42aa8e630b5e) (w 0x2b043eb88c503fa 0x1dda462c5910fe6 0x250c5268a29146a 0x2e945b4841d1526)) (q (w 0x1a4c60583f50626 0x250e41488270fe6 0x12043b0806f0df5 0x3e40b48e511ca6) (w 0x16442d884970e12 0x250c0358834949b 0x23142c885af0aaa 0x2e924a1c829104a))) (q (q (w 0x2314413894303b6 0x231641487f3104a 0xfb407b85f10e51 0x58c61d88f300a2) (w 0x4bc64c81e118ca 0x1f5c39f835f0f72 0x23141a28701197a 0x20ac3f988290b22)) (q (w 0x250e5b48cd0918b 0x2b1e19480b3171d 0x164457c812f0505 0x4fc09c84308507) (w 0x31965b489430a32 0xcaa462c6091189 0x12e43e44cbd96d2 0x125c44088130506)))) (q (q (q (w 0x16442d785550b62 0x217440989b08507 0x7dc5be8da89363 0x1f245bd8421155a) (w 0xa0c42e83f51362 0x16bc2aa8c0b0626 0xa0e2c888130d26 0x160406880b30ec9)) (q (w 0xca427e808f0ade 0x7943e487ab0972 0x204c56087e703c2 0x76c66a81db0b22) (w 0xa0e43788330506 0x164437a8c011931 0x22b41af87c9025e 0xd7e41988811026))) (q (q (w 0x1a4c1af87a510b9 0xd7e38087e71026 0x21241af81db19f5 0x3714462886f0506) (w 0x12ec64d84508507 0xd944c685f105c6 0x4cc46086e112a6 0xd7e2c88c8107ce)) (q (w 0x1b0c2fa89e70eed 0x19943318b6904e2 0x1ac34f8e751396 0x103c17d88350d26) (w 0xd7c41383450746 0xd962c885b109b2 0x1f5c210c9b31069 0xd7c413869306ca))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c0898c6486cb 0x76c0f681e70f72 0xd963f9869306ca 0x16142d781e70fad) (w 0x18242c883650aaa 0x248c1d3875c86cb 0x17d60ad84b98ec2 0x1db465e82d90f72)) (q (w 0x16c42d784970aaa 0x1c043eb81e70e12 0x30543f98827104a 0x18242c88afd15f2) (w 0x31921b2c35f06ca 0xd9414146c39216 0x44c2c28c6486cb 0x79c3e487e70e03))) (q (q (w 0x204c34981db03da 0x103c18287608f4b 0x250a462c3a30e12 0x1f9a4d8c1f30226) (w 0x15540ad88c50842 0x16bc2d8849710ba 0x2204456869306be 0x10862c887a51066)) (q (w 0x16c424b87090be9 0x10e22fac59115fa 0x9bc34481510f82 0x20d459989bf0c8a) (w 0x217419c88130eda 0x3184210884906be 0xa0c1b287a50b22 0xbf61f482fc8507)))) (q (q (q (w 0x37e2141c2831b89 0xd9648f83cf0796 0x1992210c6270d26 0x7943cd832909d6) (w 0x10842aa8e630b5e 0x20a461787d70b22 0x3802332c2830c4e 0xcbc264873f07d6)) (q (w 0x132457d85e4918b 0xcbc39f88c5068e 0x296c54045e595f2 0x2b1c3cc48c583b6) (w 0x6c3ea849303ca 0xf3c462801f002a 0x76c2c0856f0b0a 0x1f540f28798918b))) (q (q (w 0x379400f80150036 0x1b6c31d86610652 0x189c4628a4f0d46 0x2e3a3eac5850b22) (w 0x73a462c0cf05a6 0xf6c70283898712 0x214c0a088c50642 0x26ce1a283950bca)) (q (w 0x1a8c15a8b1f0db5 0x26cc4f3ca4f0436 0x1efc3d080b318fe 0x1f7456189c303ca) (w 0x164431387d50ffe 0x16042b78585182a 0x189c1b247d583b6 0x16b426c87d486cb))))) (q (q (q (q (w 0x1f562aa85910b5e 0x189c1e58e331095 0x2ff41b287d50d8e 0x1a4c332860708ce) (w 0xbec33043658506 0x119e2d8840f09b2 0x13ac3c98d6d03ad 0xdea265c4cb098e)) (q (w 0xc543c9879f1ada 0x37cc3fd466585ce 0x19946b582230f6e 0x132c58e866107b6) (w 0x119c0ed81ed03de 0x1b6c47f83df0c76 0x112422285910dbe 0x25842008345177e))) (q (q (w 0x1a8c342867b0c4e 0xe542a786af0d62 0xd4428f4449923e 0x119e21f8693151a) (w 0x153c3428627104a 0x212a265c449123e 0x247c3498ab50c0e 0x1a1423384cb0892)) (q (w 0x1126313854f123e 0xf6c70281410711 0x23142f283210fb6 0x31fc4f38345072a) (w 0x1f3c3d98b270166 0x79c0f787d71cfe 0x16b42d784d903b6 0x1ad42c88007182a)))) (q (q (q (w 0x16142aa84010c4e 0x2312190c4490b02 0x264c05c84eb062a 0x1f6473f87cf164e) (w 0x275c0ed81e703de 0x16042c285550d6a 0x91c63f82b48173 0x2c9c56d84eb0166)) (q (w 0x7bc3ec8e7f0f9e 0x1a1c4eb81db03ce 0x2e4527821b0d06 0x15542c285810642) (w 0x1a4c35a83650892 0x2ed205cc2830c4e 0xa0c05c8693068a 0x86c23388468437))) (q (q (w 0xa0c313854f0d0a 0x191c6f5421b8172 0x86c5e78bb51326 0x203c14186270d26) (w 0x32ac70d421b8172 0x2e410d891f179e 0x1e4a05cc2830c4e 0x1b4210dc7b303ca)) (q (w 0x9c462742838e7e 0xd965af87f68643 0x125c5d9815b13f9 0xc04182840b0b62) (w 0x352a1c4c591081e 0x3a2405c43db8232 0x19fc1ed44498b52 0xcac60180410a3e)))))) (q (q (q (q (q (w 0x1fcc412891d0672 0xc0c3b04041904e 0xe8c207840b1766 0x56c3ab835f0082) (w 0x164438484970b62 0x79c41b882b0d26 0x15545d440418892 0x11240f385230082)) (q (w 0xfa456f89bc8083 0x20ac29189e50bea 0x65a233c1e7106e 0x9e07b8169004e) (w 0x112402084670f71 0xbb40418ba68083 0x209c1ef814113da 0x34207bcbe10812))) (q (q (w 0x27403b801d09d6 0x6c44b281850eee 0x1de08981ab021e 0x354119804f0da1) (w 0x23043888347131a 0x2094202895312ce 0xe5436283d701ee 0x1d04058831500ee)) (q (w 0x1a4c0ed81ef0f36 0x2e44f285850fe6 0x44c0ac85230b52 0x1a3400440778fae) (w 0x38bc1ef882713e6 0x1dc441a8503129e 0x125c2d785b102b6 0x20ac35a811300ee)))) (q (q (q (w 0x1f5c2248833106e 0x2629189e50082 0x13c30287511689 0x20544c6852707d2) (w 0x56c3b88503129e 0x7b400384970b62 0x1ad44f280090f72 0x20cc41b882b0a46)) (q (w 0x1dda004c0410892 0x1060fa8ac914ce 0x10b203bc7550acd 0x242d480b90dca) (w 0x1c603889d881ef 0x2d12087c6090011 0xf5c54f415b8a7a 0xe22202c585023e))) (q (q (w 0xd4a1c4c1e70746 0xe24424832b0882 0x3dc004835f10ba 0x43c2d480b9115a) (w 0x149c09289b08657 0x27242d780770a06 0x204c45686930d6a 0x1f9c2c285911102)) (q (w 0x3dc3d2810f0656 0xfa425c432b821e 0x1d84182840d07c6 0x7b42c887090b62) (w 0xd4e2c889c8860b 0xe260f68305860a 0xad413882450ef1 0x60c0c0837b137e))))) (q (q (q (q (w 0xe40d781b50366 0x21741aa869f0672 0xd7c08f83d7080a 0x1f9c2c2883500d6) (w 0x2419587c90712 0x220440988ad01ee 0xc042074009821e 0x79c24b4039874e)) (q (w 0x1e9424b41af8b22 0x43c07b85910012 0x1b6c17286408013 0x43e33388c101ef) (w 0x1494293804f17ed 0xcae0898518809f 0x1b943138abd10e1 0x2e422486070d26))) (q (q (w 0x16ba05cc0090b52 0x240a1c4c58b0ab2 0x15545b48bc7188e 0x1921d3c43f0b5e) (w 0xc5417643d784e2 0x1f5c0f383a6862b 0x101605c80090d26 0xe9e0048693074d)) (q (w 0xe9c0f38abd0fd1 0x2e434984050c0e 0x306a1d3c0090c4e 0x241d385850226) (w 0x1ee423387d6874f 0xc12202c3a70172 0x1f2c3f488b3035e 0x10fc2ed85cf110a)))) (q (q (q (w 0x1a4c2028e110c0e 0x2431383a70172 0x47c1ec824c8173 0x1a0c4478c25023a) (w 0x161421f8ce10bb6 0x2434986270172 0xbc36840098b22 0x6be34987008173)) (q (w 0x5ca182c1191bd1 0x1f721d3c519110e 0x2d20d7c7ff035e 0x1b9465640b58dca) (w 0x112621f8bf2880b 0x280c0ba81171ad9 0x1caa233c1db0126 0x160456144b987c2))) (q (q (w 0xeb406d86f88997 0x307206dc971031e 0x1a24319418f89ca 0x3ec07986fa875b) (w 0x12cc2ac89a689cb 0x16c42d784970a56 0x2cbc26e855e8a7b 0x1bc437f80750a7a)) (q (w 0x1d601480f10de6 0x2bda29ec6e515a1 0x2b0410d8cc31502 0x153e3db81db0dca) (w 0x17c440d80fb05c1 0x9e447980510976 0x4bc295873f0012 0x156621f847280a3))))))) (q (q (q (q (q (q (w 0x12c03a8505001d 0x58c293852b0052 0x1902007c1bf02ce 0x12e4a7881507d2) (w 0xf2c2fe86e50981 0x157e1208a5c80eb 0x25b423a82f31ae5 0x28dc4ab843f0126)) (q (w 0xbce19286e50bce 0x159e3728cad0011 0x2f5c6af84ef16c1 0x373c313843f016a) (w 0x1ad437285671c7e 0x246e686050bce 0x1dec53c801c8acf 0x10fc08b84e309de))) (q (q (w 0x21bc39e844906c6 0x181400485670f7e 0x179603587ca8acf 0xc943728d951959) (w 0x11d22fac0090bca 0x24c1b1843f1c6a 0x159c2fa45fd931e 0x11dc08789c48beb)) (q (w 0x13643a880930f12 0x23f42d885af092e 0x214c19785911392 0x17942fa8873107e) (w 0x159e00180090ace 0x14609780511875 0x13bc5a3856f19ed 0x235c36380b517ae)))) (q (q (q (w 0x181435a87f71c6e 0x18ec40a45f58dca 0x293426c80770cc6 0x2be42d885af092e) (w 0x17d4319c5911392 0x2435a83250dca 0x1422fac1590002 0xc2fa40518b22)) (q (w 0x3cc0c945f58ace 0xb8407780fb01f2 0x9e42fa885f1096 0x159c0ac80010012) (w 0x20fc02888528327 0x17f20c9c5670326 0x28da2b3c1990442 0x11222fac5e706be))) (q (q (w 0x164400485b109b2 0x1ef22fac1930bea 0x17d60c985f506be 0x4a22fec35f10bd) (w 0x142c51a4129865e 0x117422a8cfd0f1a 0x11e423b8b690876 0x16c42d784d90aaa)) (q (w 0x17f409485910126 0x17d42f280090d26 0x1c3c42541298326 0x17d40c98129107a) (w 0x20542f4898c8253 0x125c52680770a06 0x21842c88353000e 0x64c00186b502ba))))) (q (q (q (q (w 0x57441e45e58252 0x179609481930bca 0xf941b4813102cd 0xb8446680fb01e6) (w 0x217c425812f065e 0x56400085e50006 0x2413c81930252 0x90421f8ce08253)) (q (w 0x35a411f8d6e8263 0x24c70a81731ace 0x4c43e488130232 0x14f20c9c6050012) (w 0x1a4c098886f1026 0x5742f2c6050012 0x28da0c9c1290326 0x242f381930262))) (q (q (w 0xa2443841318252 0x252c72041938f96 0x14f43df42898232 0x1a4c0c982890f6e) (w 0x4c409480090b52 0x21c440b853c8327 0x2434989330beb 0x1fec29e88528c83)) (q (w 0x1a4c0c986410c8f 0x64e09881290012 0x64c098870f0bf9 0x1ef4144885e8bfb) (w 0x4c409480090bfa 0x43c025804e8bfb 0x125c09687510f12 0x1644003800f0b62)))) (q (q (q (w 0x574430800f86a6 0x1ad409881930bfa 0xd14001800904f2 0x17b4295404b8252) (w 0x27a454d404f9876 0x21ba094c3250dca 0x64e43881318c0a 0x64c09480511c7d)) (q (w 0x1460048e371c8e 0x2afc53c84e31585 0x10fc6d184490252 0x153e2a787be8bdb) (w 0x10fc2ed86890bda 0x76c02886270d26 0x13f43ca45ed8012 0x17f637280b5185e))) (q (q (w 0x1e8419384fd0c31 0x7840f5843f0bfa 0x148c02886270bda 0x17d2028c1db0012) (w 0x2434980510bca 0x30bc66640518096 0x28dc17986270f7a 0x1444298aef10be)) (q (w 0x14602580090d6a 0x30ea094cdcd0251 0x36c39480ef13e2 0x1cfc1f681af14ea) (w 0xcbc2c8820711fa 0x4a4439883f10de 0x2413c806b0126 0x179c02581db0006)))))) (q (q (q (q (q (w 0xa242a740db80a2 0x1ac2b380da8253 0x144004804b0252 0x1fec202885281b7) (w 0x24094806b01b6 0x191a06dc0510096 0x36c0ac80011266 0x6004869300a2)) (q (w 0x119c3de405186be 0x4004805103da 0xeb455f40018096 0x11d42628465003a) (w 0x1a4c049844914f2 0x192432e404b887e 0x9845408d7914a2 0x24c4b683250dca))) (q (q (w 0x40048e470326 0x14600485230096 0x76c2c881bf0c65 0xc943728ba51c6e) (w 0x391c0c98e3f00ea 0x14400080090d6a 0xdcc62c86c681b7 0x4a66d186e51a8e)) (q (w 0x6be2818e3d1029 0x16bc24b8a4d00ed 0x2a03bc5911392 0x270c3d085851986) (w 0x6bc03b81db03d6 0x21c441f87bf0b22 0x1a2c094886710e6 0x1b242ed867d0d06)))) (q (q (q (w 0x189c6d1843f1a2a 0x1a4c35a805101b6 0x132a005c0010012 0x1dec5858b6914f2) (w 0x36bc54d82110532 0x9a41df80930512 0x1db41878e6a80a3 0x1434086851a81b7)) (q (w 0x35240a881bc8253 0x1440358d8f1afe 0x24000800b0d6a 0x176c49f806a80a3) (w 0x173c4c78ca51b46 0x1a4c00580510c4e 0x942005c0010012 0x10c451287970636))) (q (q (w 0x2da41d38479020e 0x16bc2d8855509b2 0x119c0498e470b22 0xc14004800106c2) (w 0x391c00080090126 0x6f607c892a80a3 0x20540d783e902b5 0x16c424b8077129e)) (q (w 0xd4c57c8c15000e 0x7b435a8e370b22 0x1de00580511c7e 0x38544a281c714e5) (w 0xce4086814b01da 0x2046488d4082b7 0x8540ad87791aa6 0x19fc6cf8d8f1382))))) (q (q (q (q (w 0x99c5868e1482b7 0xdda0dfcd8f04c2 0x363c0df815b1a46 0x22cc007415b8672) (w 0xd140ad8605110a 0x14471f81ed00ee 0x9e42d486b51c8e 0x2c20080010012)) (q (w 0xae431d891a801f 0x136417d8bb30cbe 0x125c207840b0eae 0xe8c1c483530b62) (w 0x164457c8c1503ce 0x350472d8e3080a3 0x3bc6d5405180a2 0x1a0c349888f0da6))) (q (q (w 0x161452287b280ef 0x10da0adc5a900ee 0x35040858e3102a2 0x56c3ec8585111e) (w 0x33842ed822900a2 0x10fc0258d891a2a 0x2c00086930a46 0x240078da30c4e)) (q (w 0x34e4130828e8017 0x90469f83c31326 0x240078da30016 0x2400082cb0002) (w 0x35240a886508003 0x2d3c234851c8013 0x14340868de91c2a 0x363c34f86930012)))) (q (q (q (w 0x884113898a8013 0x1bb444486f68017 0xccc09682370e3a 0x26ec1a782dd0662) (w 0x103c205834902c6 0x5a2007c3a301f2 0x3e400780519b3a 0x470d400f8746)) (q (w 0x15dc55c8b9882b7 0x1a4c41a862702b6 0x6fe102882882b7 0x8462bb86930825) (w 0x170a10ac1171205 0x16423742898c02 0x10445c3429988f2 0xbce346867f1502))) (q (q (w 0x1e42182c2051231 0x13bc00b435f8242 0x37ec2de438989c6 0x1b8c2bb821109f2) (w 0xeb60008e390c0a 0xf0e096844f0a55 0x3a202c5050f01 0x8f4565400f83be)) (q (w 0x8f63718da30aee 0x148c11e804b0f8d 0x12e1d6815b0002 0xc9405a8b9f1821) (w 0x2d6436862719ce 0x3c3f2858500ed 0x33841148241108e 0x189c05a843f0bb6)))))))) (q (q (q (q (q (q (w 0x174c13c80010d26 0x56c1d6804b047a 0x37ec2cd8d06801f 0x15dc37188e50422) (w 0x3e00780011146 0x12e2358c690f85 0x397203bc3f11399 0x10e453d864d0c96)) (q (w 0x1174135893908ee 0x24c5e78b690096 0x12e6e28693165a 0xc940ee86cb179d) (w 0x46e2886d19ce 0x24301885a816b 0x12c3e3806b016a 0x3c000880f1b8a))) (q (q (w 0x1a2433f8c4a8003 0x1b8c27c80da8013 0x9a434f874c8097 0x246938842816b) (w 0x12a06dc6930346 0x15dc06d81190f6e 0x88c6d28b1881b7 0x1a24004843b1086)) (q (w 0x68c5cd867f0d0a 0x6e46a440098d26 0x15dc371804b0ff6 0x3c46d80008097) (w 0x10e422e87b482b7 0x1914217866305ce 0x2ff437184f90eda 0x4bc02541b98aee)))) (q (q (q (w 0x1b8c48c81db02c6 0x2407780db0aee 0x3c000815b0372 0x2606a86d08003) (w 0x3c2e7869311d5 0x1bdc39b40018002 0x7bc3ca400f860e 0x19ec6fb404b83ce)) (q (w 0x56e284893681b7 0x14b20dcc6431509 0x116445941dd8cee 0x5541ba423d8c0e) (w 0x184430a86dd07be 0x8f429b43ad8d42 0x162435083ad0d1a 0x8f641b8af902aa))) (q (q (w 0x14dc459844b0be5 0xdc4346825304d2 0x1a84309823d075a 0x184430a86dd07be) (w 0x218457c81550b12 0x1924521423d9136 0xeb6153848309de 0x2e2a12ac25504ad)) (q (w 0x15a42df42578c3e 0x85428b44138b36 0x30842df42158a32 0x1ba462b442f8b42) (w 0x9544d48368889f 0x119e19780f301f6 0x17ec2fc806304e5 0x19ec3408a4688d7))))) (q (q (q (q (w 0x14162b588e48997 0x14122a7c00110d5 0x181444c45058b32 0x202a2dec8970acf) (w 0x1b9c18245c38002 0x309c60545e58ad6 0x1a4c2bb86e700ea 0x17ce487841c8bdb)) (q (w 0x91c6a38de50839 0x354452e83cb0dce 0x15dc1a645f58d6a 0x2c5413a434d8bea) (w 0x53c61a8377054e 0x9d61a080190d42 0x9d42facb39105d 0x114c29642758002))) (q (q (w 0x123409181a28a5b 0x6b42fa848d8a12 0x413a86930aee 0x1ff424941ad869a) (w 0x15dc1e8820f094a 0x7c40582af091a 0xd340d6820f8dce 0x2a3a0d6c5e50002)) (q (w 0x15dc21042758b3a 0x8620d6c1ad0dce 0x1b9c2bb8a9905e6 0x1ac46a385f285e7) (w 0xbcc5e486cf0c6a 0x1794373855f041e 0x1a4c2bb81ad0002 0x6b440585ec85e7)))) (q (q (q (w 0x1d2179c2f30002 0x8203ac6b51aa2 0xdd42ce8411094a 0x12341a0814f154a) (w 0x1d41078a271532 0x1b9c17986a1055e 0x1d60d680010bca 0x6b620889451501)) (q (w 0x2272107c59d0a59 0x8400b84311652 0x1a8464a42f3803a 0x10c421a8bf0869b) (w 0x1ff42498021002e 0x1b9c2618a2f0aee 0x1d603a82130bca 0x11da0eec67103b9))) (q (q (w 0x53c2184411901a 0xec45ed442182ae 0x59c0148162891b 0x22409c87988053) (w 0x5dc0b88bb1011e 0x14b61fb88ec894b 0x6e634e84550371 0x2322afc3af1c0d)) (q (w 0x295c500408d8506 0x155c24042838496 0x2c142c88007092e 0x17960f687350d4a) (w 0x14441a0814f01d9 0x17ce574840c8bdb 0x59c19a80491481 0x17cc1b3836b0052)))))) (q (q (q (q (q (w 0x162447840299562 0x113e102844e8be7 0x8a433482570bbd 0x95e1d2834f0692) (w 0xa4c3cb80870ca1 0xcda1dfc3bf04d2 0x89c2ff4337936e 0x202c34e84590446)) (q (w 0x17f600088448beb 0x23e2300c3e70f19 0x288c4bc46138c76 0x18ce24e876e8c33) (w 0x204a320c3e71031 0x252c3bb86090332 0x5400f801b0442 0x181c6e84647902e))) (q (q (w 0x88424846478c8e 0x191c3db4491844e 0x1a4431385e28c8f 0x28b2113c2270442) (w 0x1a541b245e38aea 0xd6a326c7f70796 0x88400d822516ca 0x1fdc5b2835c8cc3)) (q (w 0x1a161f58b228ccb 0x28ca351c5830655 0x47c1ee46b1840a 0x894154836506b6) (w 0xd963fb82b10442 0xe541d283ab0cc9 0x1996110801b044a 0x300a362c5690b81)))) (q (q (q (w 0x2672112c221044a 0x7a463346c98c3e 0x140c2ca8e568d97 0x3e407985650df2) (w 0x2532368c76b01f6 0x1a6c28b46d38286 0x1bb60778a3a8db7 0x2f5237fc59d17a9)) (q (w 0x45c28e47018b32 0x4ec0a287868e23 0x1ca608c8bb68e3b 0x1d3603e80870f0d) (w 0x18da378c0f30de1 0x240c10c463780f6 0x8145c84751887e 0x307c21f89028eab))) (q (q (w 0x1dbe6e08b708edb 0x1dc62c18571002d 0x117e34e845f1431 0x103a3c0c69b16e9) (w 0x69a3cbc2c3057a 0xd3a072c0dd01ca 0x1e023d2c0f90762 0xe7c12a47818a1a)) (q (w 0x26542af80f301f6 0x95619783691222 0x13f422e807b08e5 0x11ce39a821c80f7) (w 0x1472254c32f0951 0x1a418347cf8a1a 0x1cac37c8739025a 0x103c20582dd0e66))))) (q (q (q (q (w 0x5ae01e816a8fab 0x1c4240dc4591139 0x15c428d47118882 0xbb41738cda9087) (w 0x16fa176c0af1312 0x1a6c09448618af2 0xf407084328253 0x22260448478910f)) (q (w 0x22c2447c607116d 0x18c46c848c18c12 0x235e03f87e0918b 0x120e241848b0b0d) (w 0x236e5948453002d 0x151426384a119ed 0x23b6153825091d7 0x15542b0890b0a35))) (q (q (w 0x24762b48cf69237 0x27fc2d188db0a65 0x247e0aa8509188a 0x2092495c0110245) (w 0x164445f49378c0e 0x23c45418524927f 0xc4c5408de4928b 0x25360c181a69297)) (q (w 0x206c408843b19ed 0x24724abc50908be 0x1a5c0188b8d18ee 0x247628489571c6e) (w 0x384298854b0d1d 0x18a455340e181ba 0x1164475846e92af 0x15542d948eb95c6)))) (w 0x15c43ec81e50062 0x13f4277879d19ee 0x25860188b8d09b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,1491011),(3,436899747228819481),(4,1033125767164584837124),(5,1876131),(6,441397847553171511),(7,32038674262801896899411984),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,2213753419977885687813),(20,2150098845719594947859730302967830),(24,15369732311),(27,548888),(28,292758717542432797),(29,14905446628855973748768),(31,7342691439533838475398),(32,62870636630565721706995752),(37,702640713217089569),(39,463922444504588310),(40,2213847997219260760069),(45,8191223664072585445529),(52,144128933447737351),(53,1139537711398584407),(56,238713322386694149),(58,139103321989303),(59,9224241334949502181530),(60,779215654804922503),(61,127006747533447),(70,28412966620526596182818820),(75,1108003719927685270),(90,1040435979809628329),(92,1365185175439622160390),(96,562985691240464413),(98,127007553347780),(105,7563957791726800871560),(109,9335183031809378451618),(112,609140252142318315476731732115),(114,6936696433976968110220),(116,224307217989731),(117,292764215905853465),(123,13503566157191332872255),(128,127008761372838),(135,1648373545019531342),(148,14765432979),(152,125357211312192),(154,15369691157),(155,67074706038837),(173,139102650605716),(174,436896996973273113),(181,761199057473577093),(188,84122707067025),(199,127007485730952),(200,127005875388591),(201,126459139588160),(202,9334935305786890158132),(204,15504023716),(209,139103322128532),(214,626455997522892336470261244054),(215,56631157809239),(220,127008962699471),(222,74355690162263947768733721),(223,1013402285940146216),(238,134705074331846),(259,1040384846075510839),(261,4564057206446336809721012212007047),(263,1108009217821393103),(264,16980385997),(266,73752924596177820873719961),(267,5839020087),(268,15369732306),(269,5756068777312087449624),(270,15053034108739421585474),(271,12148080787),(274,12148039833),(275,139103590449315),(282,10773132750418941878276),(283,10773348923201055662084),(286,7181353014),(294,810742502202318980),(295,1026915284316102788),(296,1026919682631049348),(298,2535563663694092707814497113546774),(299,8449491560009778503700),(300,56628540252207),(301,144296838723706290810476723457673614475268),(302,10847144907794660253702),(303,10847144912193109417990),(313,819750800968704134),(314,1153045214430683343),(315,1035927981531652230),(317,19647332235249081842548777),(321,125906229297285),(324,2150098845719558013830939430526982),(328,1040379346839592985),(332,13960249479),(335,87971199107093),(337,127008022667411),(338,1806001728584532012),(342,860289795288826018),(343,139103322169540),(345,391851654649405465),(346,102266259734690),(357,1040432130578718807),(359,62870636653088118829883534),(363,815249400767201437),(368,30830818381368988665061396),(373,1013431975909367965),(374,4543789646985221830500938738106503),(377,8302016736099391078562),(378,35737819324438),(382,35737282355232),(383,32989308690452),(386,140752589652161),(394,554661822141750711731071623304),(396,8191210140627708829838),(398,869296994543485073),(400,1040435979809603719),(401,30240126918697),(405,120959433679001),(411,73751596254952032952402068),(422,968389381894627481),(425,53332153065504),(426,103366241058964),(431,6678405983749633261592),(433,15369183379),(434,1135041259402190900),(438,391835709247488007),(439,8389255239),(440,104465886920854),(444,99517413433477),(447,33539064520742),(448,14966300734),(452,14631444613),(454,981889732597473426),(456,134154513129620),(457,391848905400557593),(467,66497672316802844511502468),(470,126457595928741),(474,262462633392378466706752110620),(475,307041168638452088749129302044),(476,307041168527758110209454997532),(479,8523220013705361375385),(480,851279847053607069),(481,463922444504342535),(482,1139514621251829917),(489,9224371956933029675165),(491,69822771817639228533178503),(493,9076897063191639769241),(505,135254628819094),(513,30831076779902308186267652),(514,51682885181459),(515,2398355981899418304541),(520,999917328736501895),(521,123709756670112),(522,51683154124822),(523,636364051456599911014700556424),(528,7932987261437885997188),(531,80273342496835),(532,13758922888),(533,6107619350),(534,125357210992681),(535,8302025738899525206166),(536,887298196832829572),(537,896305396087570564),(538,950348591616016516),(539,124804368744580),(540,130857387475110),(545,73752924623179625616556165),(546,125908712800453),(548,125908041408665),(551,123708011634857),(552,1468229558850871302),(559,1040455223410835663),(562,1035945575865442438),(563,65965089389670053909351535265074847765),(565,74357719596934550942761128),(569,2211045118801780238390740591689772),(573,76171329655755785660235924),(574,184724061036560),(576,15053020595190753755202),(577,1135030266232430748),(578,923326993851793540),(580,932334193106534532),(582,562980193548083225),(583,986377388634980484),(584,15839568035),(585,119860593524899),(587,53332622811168),(591,1076480171736342663),(594,87971199090704),(595,454892702778335252),(596,562985691240636452),(604,118780872779649556926545964),(606,4058707082415199346758),(608,1153027620231151785),(609,100616052613255),(612,391843407506776071),(613,1112493574183149725),(626,15089733919008555704326),(634,8523220012051395698710),(635,10268885125),(639,14899929271),(642,1153060607929049303),(643,1751949738842415122),(652,14765555860),(656,138005085651092),(662,968380035039117462),(663,122060220711062),(666,123709488226454),(670,9335151485721131688098),(672,1801492083522560018),(673,50583642497050),(679,139102583783488),(680,1031423831812808851),(684,125908041646216),(687,562979093835259945),(691,126458199318614),(697,139102919516317),(702,1013431426018943123),(730,15436906537),(732,999917328669024391),(734,126459139768406),(737,16980295843),(739,15101075613),(742,454893802491289620),(744,15436906723),(746,37782953708079925550268453),(751,129757741613220),(753,140752589529248),(754,20771337609743961784390298834861129753),(758,968374535534575763),(761,14966300782),(762,15503482966),(766,139102583685172),(768,6715272442052010844223),(769,1040379347040919577),(774,68723436593188),(777,16040042558),(779,68725315878991),(780,810733703223017537),(781,563017030409134125),(782,14314799515183727394820),(785,20771398479259925756917312190813782062),(786,1639370194458083372),(793,269902968640626434001976442908),(795,936836693155217543),(796,1135037413527748780),(800,60477502054422),(803,1335320),(804,131407076245678),(806,139101174259764),(808,69822218352273219801628804),(816,134152566628380),(818,1098967927665205309),(834,7382458423),(849,112713096470681),(852,68726725025851),(856,1153045214095081665),(863,68726725247036),(865,73752592293555922692112412),(866,1153045214564933792),(867,9445872502352050094242),(868,15905824860),(869,292756517445337105),(870,74357461319966529617059902),(872,8214613602077204696530230297436181),(873,123709488152729),(874,130857387319462),(877,120960373522613),(886,13154099221),(887,869298094457880736),(888,118779396986059571631013892),(889,1787965337157812228),(890,436871705521209361),(891,1751958533056086060),(892,1823994134176776196),(893,1842008532686258180),(894,9076897063191639670932),(895,9076811512392852299911),(896,9076811514592211124359),(899,968379483134885942),(900,53332421115933),(901,3318037),(902,454892702778163205),(903,1040384846075535415),(904,134154512703621),(905,292763116192899092),(906,1013431976714690720),(908,3318043),(909,3350817),(910,7896030706402270937174),(911,3252517),(914,3252519),(915,3285287),(916,103366241173657),(917,1769972931565568044),(918,14352044320389790793794),(919,1783483730447679532),(920,14499618272979467206722),(921,1819512527466643500),(922,1842030525603495980),(925,2990417),(926,16980418708),(927,51682885427219),(928,76472675441733133644497041),(929,391843405828882440),(933,3350847),(934,7895967656007152246870),(935,3252551),(936,1031445273027870852),(938,140752589545665),(939,14942340130748496445506),(940,14610298737421724516418),(941,1787978535861379090),(942,292766964148019217),(943,1837518131762454546),(944,32039854998555396720312336),(946,1026940575633997924),(947,3219821),(948,3252585),(949,3318109),(950,1031423281989845124),(951,74357461319984127709347991),(952,121509860581509),(953,80273342496875),(955,756685010740740136),(956,1026900988382969956),(957,864771401797632064),(959,1134987379439861884),(960,13154820243),(963,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,684627416702812184),(971,59927746158624),(972,657604719426961424),(977,139103590695108),(978,562979092895604761),(983,563003284902903825),(986,896315842521899142),(992,8117513257767505510534),(993,1008886589873487968),(999,134153573138579),(1001,67103426624814251550908551),(1002,1182057924753260983506807394971399410128404484),(1008,810728206269186100),(1014,67077591801911),(1016,1013415480079679516),(1018,4095641094161963606038),(1020,1013416029299212421),(1022,1153045214430617760),(1024,16980385952),(1025,1040435979809554582),(1026,1040449725516931225),(1027,69521167673649411661299865),(1028,7010555477762455486575),(1030,122060220211335),(1032,127008694296791),(1034,7382720599),(1036,60477300727830),(1037,127008694264004),(1038,7084373967159050666048),(1039,15089914069593136472110),(1040,262472003526792244406432153644),(1046,127008693756039),(1050,15436906664),(1052,105561505751093),(1057,1098998719695790228),(1063,67077122302031),(1066,1107986124788383891),(1067,2150098844208105591415719610859524),(1072,1013431975908999325),(1073,15089828501747556081668),(1076,2150098844208105591415721020260358),(1082,8522819148252306530326),(1085,15369633928),(1087,15369773192),(1089,73752887527039391577047177),(1091,7342610376390283010182),(1092,114362363879557),(1093,123709488234653),(1094,1040455772025577641),(1095,138553901154345),(1097,4501464972829403914284),(1102,15101116612),(1107,119687567144360528807575596),(1111,32947139744644019507281964),(1114,9297848144166145523836),(1117,563003286043729945),(1118,1107989974220185750),(1119,8389378110),(1120,138553766936617),(1121,113260906021007),(1122,140751247114413),(1123,302088502893881115386365616172),(1124,1013432525396541492),(1125,51682885394454),(1126,34088551882774),(1127,84122774044758),(1128,134154512662661),(1129,14094344325),(1130,270245118056046617),(1131,6641516997551970091060),(1132,1134995625105686592),(1133,981902929958592674),(1134,106115691282594),(1135,106113140965512),(1136,120960373399705),(1137,274854729019115366590001463342),(1138,140752589668572),(1139,689133215487361088),(1140,99516742271076),(1141,8523391175782116524084),(1142,1026919682832375940),(1143,127008023134358),(1144,8389509214),(1145,60479448473622),(1146,968383332164452484),(1147,134155184259277),(1148,8389509182),(1149,1107986125593821337),(1150,423386197420032007),(1151,67076518060087),(1152,68725785501751),(1153,8449559153044570308740),(1154,125359358795872),(1155,15101116552),(1156,7010469897823791005838),(1157,84122639171612),(1158,135802303979668),(1159,869296994543542434),(1160,30240126828564),(1161,14765629588),(1162,35737819283488),(1163,2150168177918171692144604718940204),(1164,140752589652128),(1165,73752223318122806643499060),(1166,123709488005172),(1167,1139545960084856994),(1168,1153060608666992819),(1169,262470492037476332793191841836),(1170,134153036538003),(1171,918837137985609860),(1172,139102986625172),(1173,6641530511650192507015),(1174,106115154387079),(1175,33551602663459632861003820),(1176,139103053660188),(1177,1040384846075453465),(1178,707149264204234888),(1179,98967321632820),(1180,13758939272),(1181,105015844151461),(1182,135254360342663),(1183,68725987008574),(1184,1071983718196240553),(1185,73752592293555922692915348),(1186,74357461319943989628690514),(1187,869294245496037512),(1188,725165861937872960),(1189,9445872502352050004130),(1190,6936818032816577216652),(1191,6510305342),(1192,116010759012502),(1193,6308741171),(1194,9445872500154973159629),(1195,1099005318041018564),(1196,127005405552775),(1197,1071980420332527792),(1198,1153052360450875589),(1199,9445746390018014355616),(1200,8449577174589904789556),(1201,1040440376714575934),(1202,990895282853224595),(1204,968374537145335958),(1205,118208439959606),(1206,106114214838408),(1207,127008023093384),(1208,32989040254996),(1209,563017030140657693),(1210,13758603412),(1211,720660063086346385),(1212,8389361724),(1213,13154000905),(1214,8389492796),(1215,15905824828),(1216,121508719468666),(1217,35737819299878),(1218,87971467567237),(1219,3579060193706555678737),(1220,67707742001203571661652110),(1221,15369781412),(1222,53332153090118),(1224,756688860038086696),(1225,1139514621721690274),(1226,32989040255012),(1227,34088551882790),(1228,67102467358087024095707278),(1229,6752237998240103989380),(1230,8389492828),(1231,35737819324454),(1232,9445868003702574022860),(1233,1153027619291414685),(1234,83015275585544),(1236,14647012062339038109700),(1237,1098981675453816996),(1238,262470492037476332793527459884),(1239,99517749076101),(1242,9003042535651304448173),(1243,869298644079460514),(1244,1098977826827509908),(1245,292763115857379348),(1246,436884902143983641),(1249,864776896871931929),(1251,436900847075696665),(1253,1040432130377392215),(1255,81915763957782),(1256,30240126844950),(1257,1099004218327728261),(1258,47833453846550),(1259,53332488675360),(1260,238708374114467845),(1261,1139516821281841314),(1262,68725651243059),(1263,563000534983155732),(1264,454896551404675113),(1265,125908846616709),(1266,963862685744357416),(1269,12282208403),(1270,100615851262099),(1271,8523260544995784310824),(1272,720660062952030231),(1273,139102315061401),(1274,8117553784115428565140),(1275,135802303979684),(1276,170161456337575601869779096912309474443270),(1277,999887088206897294),(1279,135254830145686),(1280,125909249327237),(1282,83018967040070),(1283,292766963879641105),(1284,67626274054214),(1285,623995531359238162279860240532),(1286,69822513563232643302219912),(1287,1013430876867526816),(1288,134154848600212),(1289,562985690770677785),(1290,9002835366219214913669),(1291,936844940499099784),(1293,1108009218089869510),(1294,118210789040275),(1295,869298643609600157),(1296,9003038032051945513128),(1297,810733703222796349),(1300,69521019978091384634785926),(1301,91819959591047),(1303,1153060607928934560),(1304,1153027620096721056),(1307,126459139506230),(1308,87971199107205),(1309,13154549853),(1310,1139548157296091293),(1311,8781474434586324025489),(1312,262463237744553761983627837444),(1315,9224227824150620029085),(1316,103366240837765),(1317,127005875339414),(1319,1153060609606852796),(1321,115461875736729),(1322,2028404386586195586886435954900998),(1324,118210654806169),(1327,127008962699430),(1328,9445602261084834906272),(1329,1040432131183132807),(1330,9261364533069014925476),(1331,936845490254913671),(1332,1031423832416747653),(1333,1108016912255041711),(1334,1107986125795221654),(1335,1040435979809603759),(1336,1040435979809628310),(1338,454892702778236933),(1339,7121289985950399873177),(1340,16980336836),(1341,1008926177124515936),(1342,134155788370125),(1343,262474421489161483201370275844),(1344,1139516821281816738),(1347,127008693616775),(1348,9297978754048064987190),(1349,9298194926832661831741),(1352,15301697639),(1353,6752265019837868179496),(1354,6752319063033396625460),(1355,495449291163705399),(1356,77380587377132908953485472),(1357,106114214838425),(1358,1098981675319574661),(1360,1031430430090764457),(1361,563003286044024861),(1362,122060220588179),(1363,1099008066954502340),(1364,968371786755506323),(1365,118209647976595),(1367,47832917008403),(1368,34088551653395),(1369,118210453495989),(1370,76473561142190686250369192),(1371,2535576054278599099717986134999084),(1373,1098999269451800733),(1375,16980263117),(1376,1153060605781098653),(1377,981897982156210240),(1378,3691388975),(1380,7674638256169058181253),(1382,14899929223),(1383,16912310332),(1385,8389484636),(1386,562980193548083220),(1387,118211393142934),(1388,68725651243067),(1390,8187682863),(1392,15369633990),(1393,15503966423),(1394,1098981675453816980),(1395,9298127387684947132540),(1397,563000535318634528),(1398,68725651284027),(1400,96768366002309),(1401,15101100168),(1402,1751951388109856789),(1404,876638),(1407,9076838540037124972679),(1408,15369142419),(1409,108864805675144),(1410,67076719501344),(1411,68723839295520),(1412,120960708944029),(1413,108312969494662),(1415,8412530502476195242009),(1416,8412683654554367066212),(1417,8191322730618124664967),(1418,15503909014),(1419,35737349513248),(1421,9297974246605583335548),(1424,67076719501374),(1426,73752887527039390570430612),(1429,269902968788186869195566759980),(1432,130618134431408136),(1433,127008761110703),(1434,981902380337037398),(1435,1153027620096893104),(1436,125358687567913),(1437,12684599388),(1438,118211594346631),(1439,114362968227976),(1440,1648378493358686257),(1441,106115154485405),(1444,127008023117960),(1445,9261364528668149719208),(1446,1013430876397756576),(1448,1040432131183288470),(1449,563017030140698653),(1450,14610298741271156064322),(1451,135255434059942),(1452,106113409425558),(1453,563003286043754525),(1454,106115355779234),(1457,8523395679381877997718),(1458,99515802632220),(1459,1098984424098521116),(1460,14765203589),(1461,14429888645),(1462,135254360342735),(1463,114362498031751),(1465,13960265861),(1467,120960239321221),(1468,391847256133115929),(1471,463904850171019311),(1472,463906499438460975),(1473,87971467567254),(1474,100616455266367),(1476,262474118076930293647676858374),(1477,563017030878896181),(1478,15369691343),(1480,140752589545632),(1481,1035950524204638342),(1482,99516540985477),(1483,756688860172288040),(1486,12839492372788973019164),(1488,64985961599428849659052072),(1489,855784546259615879),(1490,1139516820879065248),(1493,7785255666367503343748),(1494,10738671751),(1495,10268844167),(1496,87971199090823),(1497,1819512527936544812),(1500,1099008066954502308),(1501,824251100920053800),(1502,135254360244374),(1504,815243901531111464),(1505,74357424264358147300638888),(1506,58337423119980733416595496),(1509,140753327890608),(1510,140752589668512),(1512,391858252256043033),(1513,454896551270432809),(1514,1108007568553951367),(1516,125359358738473),(1518,75566940623003906559590578),(1519,35737819299862),(1520,35738154885168),(1521,134155184259205),(1522,292766964819140633),(1523,436899746758762521),(1524,144296838723706290810587421937615168020501),(1525,436878302859436054),(1526,436884899660742676),(1527,1040449725517054102),(1530,15033098307),(1532,292768064666312729),(1533,135255434215631),(1534,16979919011),(1535,14765236357),(1537,99517749035161),(1538,436884902009823261),(1539,436884901674262557),(1540,103908211351584),(1541,77380587606836832525205666),(1542,15101255815),(1543,1013431976714305681),(1545,123709958095008),(1546,6510272579),(1547,130857387729111),(1548,12953264263),(1549,15369732244),(1551,15369650324),(1553,1031423831812767891),(1554,1139548160517439645),(1556,106113140965524),(1557,135802303979653),(1558,562985691710398496),(1560,9076766458802244731033),(1561,92919001432212),(1563,3006759),(1564,563003285574262839),(1565,423386197419933718),(1566,3468379737510098706453),(1567,6641530511650326749316),(1568,8117414157133615865989),(1569,127005338443912),(1570,16980304077),(1572,139102650605721),(1574,792728653515522181),(1575,1040435979809603750),(1576,13893140616),(1577,118211258417287),(1578,87971199082632),(1581,981897982155882520),(1582,14430101639),(1583,123709689569415),(1585,127006747459719),(1586,9003001988959463219348),(1588,134155183751315),(1589,1139533865858891804),(1590,2150098843603716468584700197396484),(1591,65894242622850078675615876),(1592,563017030140600349),(1593,68725986730013),(1594,14905446627756126617644),(1595,134155519803597),(1596,74357424264358147099312296),(1597,563000534513369133),(1598,391858251249369095),(1601,131400028921943),(1602,87971198992517),(1603,125908847050900),(1604,123705327009940),(1605,846776246285287571),(1606,1031424932129742981),(1607,423386197419933721),(1609,74356059200793093166407842),(1611,7748456756011550802067),(1612,436896997308817433),(1614,8486204919017993150497),(1615,75318694191124),(1616,7748474781954932375699),(1617,292749920375586836),(1619,999908529421893767),(1620,73753182891143742128226472),(1623,15369691284),(1624,815248301188522150),(1625,53332488675408),(1626,549493036447842323),(1627,720662262310944901),(1628,68726859505751),(1629,110016861820443817507520556),(1631,1130537661654139028),(1632,1040435979809628313),(1634,87971199090835),(1635,87971199107219),(1636,67102725657544451289251975),(1637,91813382119477),(1639,436884901674221593),(1641,15053097165180512075842),(1643,6308716599),(1646,6308732987),(1652,135252682399907),(1656,76473007717332334281031812),(1657,1134991228871409788),(1658,106113677393944),(1659,981897982156111924),(1660,104465886920839),(1665,36876001070938071840948256),(1666,1135026966690889852),(1667,1035947774888738918),(1671,58337644489923968843964578),(1672,1099004218327802025),(1673,87971199090711),(1675,981897982156013608),(1676,77378373736312819101745312),(1677,123707340300436),(1678,67623992074276),(1679,14905446628856040955950),(1680,6198808639032118452264),(1682,5756032705080064180249),(1684,88520954478620),(1685,88520953921552),(1687,756693258352263196),(1688,6198795139782940868648),(1689,1108012517094187174),(1691,6494042131851214160008),(1692,102266461036706),(1695,1031427681043259561),(1696,105015642783906),(1697,981897982155915292),(1699,869299743725289634),(1700,1040432131384615062),(1702,10847144917140509089798),(1703,869294794445946934),(1705,104465886945415),(1707,1008906931979452512),(1708,100617059377302),(1709,490925348289396781),(1710,67074571862063),(1712,68915524037109542349537449),(1714,269902967459890680502558244892),(1718,84122774044726),(1719,8412404431376664789092),(1720,6678505071188846551193),(1725,810732055700734004),(1726,67074370428967),(1728,15369609380),(1730,1035945575193837702),(1733,135805055565988),(1734,1135007721545826428),(1735,100617462030469),(1737,8117553768722064375948),(1740,123615875086315979421130761),(1741,8523220015354763034774),(1748,436871705521192977),(1751,15503843494),(1756,140752992198832),(1759,125909249466501),(1761,1139516821416157346),(1762,125359359328352),(1763,8523265059048020844697),(1764,125355601100824),(1765,125356406538292),(1766,11342733336),(1768,10939998248),(1773,12953395363),(1776,1107989974220062867),(1783,1013432525530955909),(1784,8264843959344669401113),(1790,1040432130780577942),(1791,2150098845719558045365482201071620),(1793,2150158270771006118239079124811820),(1798,114362498097287),(1799,238718270792957957),(1800,702645111263600673),(1803,1026900988382969897),(1804,1026913083816198276),(1805,126458870956128),(1806,126455112728600),(1807,125354794885148),(1808,125355601133596),(1809,126454306512924),(1810,126455112761372),(1811,1153060607929049248),(1812,123709823770784),(1813,125356539822121),(1816,124807321936022),(1819,126459139489844),(1820,126459139850336),(1823,126459139260440),(1825,125354795393052),(1827,15436906659),(1828,124809201172684),(1829,1153060608063275196),(1832,391830761445163027),(1834,2150185501824687082370019671310342),(1836,14905446628855973773344),(1841,1139532215585407016),(1842,16979828883),(1844,127005875118215),(1846,8523265057398753345686),(1847,125909249785989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2673120 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec3ce81eb02d1 0x11e422480670122 0x10fc65780ef12c2 0x23ac4258607104a) (w 0x59a224c43f0062 0x2443dd879d03d6 0x4945a480670126 0x33da475c50911de)) (q (w 0x23ac27784c70b46 0x112471b8dcb15c6 0x112448e88468893 0x155401e851e8893) (w 0x187c315899d049a 0x65455385e110a2 0x173c2f386970ba6 0x23ae17d865e832b))) (q (q (w 0x24760aa86a10a6d 0x33da236c46d0a31 0x2586250856909c2 0x211c2aa84d91965) (w 0x2586224884512c2 0x1bc061802d02d1 0x30e3158aa6805b 0x252a315c4490bf9)) (q (w 0x2245d5494b8dca 0x28e05184ae92cf 0x28aa07bc0f70dbd 0x1f44b6498f83fa) (w 0x118c5f7498f931e 0x20422b8558934f 0xa6c66e8cba8ab3 0x242c49a49b18d4a)))) (q (q (q (w 0x1a7429849358fb2 0x26fe2ba8cf69367 0xfba0c3c1871551 0xb9466e89230752) (w 0x1d2435286df11e2 0x1ba42f147498eae 0xf4e2b883d29383 0x154a495c0191255)) (q (w 0x364a01fc517007e 0x62455449c58ae2 0x273671885da9393 0x2c524dfc569137d) (w 0xf5a4f3c4410842 0x1bc21ebc07f08ba 0x50c46f46f181f6 0xe1416382ac93d3))) (q (q (w 0x3ec0158910855b 0x13c431b49d993b2 0xdec46181ce89e3 0x1f8a31bc33f0306) (w 0x2114461c7c501f2 0x2246000889093fb 0x280e34f845d15fd 0x29c250cc38515c9)) (q (w 0x1a640718a1901ce 0x2b9406e8a7081cf 0x39c347838b071e 0x1a6419c85cf0d3e) (w 0x177416a89aa81cf 0x173c13782b5048e 0xe3e073801f0d32 0xe3c19c80dd06ed))))) (q (q (q (q (w 0xb541ae4a198d3e 0xb5634c82470bba 0x286416a8a6b0569 0x7c073838f0bf6) (w 0x39e19c85cf0d3e 0x92c2f08a010861 0x17ec2fc82710866 0x2c07386990b9e)) (q (w 0x192c23742d58d3e 0x36fc21f84330bb6 0x173c00582d51406 0x2bfa073c0e70d32) (w 0x26d216ac69f08c6 0xe3e34c8d47136e 0x111634b84450bb5 0x147428b85711255))) (q (q (w 0x1a5c4e644638a16 0x14ec47145dd887e 0x1b7c36e82df097e 0x127435a8acf0812) (w 0xe944bc86a51716 0x41c0c480ec85bf 0x10ec2188d170a1a 0x45c24445f98882)) (q (w 0x15d468b49b5820e 0x275c41849cd8ad2 0x15543cd81e3139a 0x34c250cc51902f2) (w 0x34bc3eb816f13da 0xd042fc49ed9322 0x264450c84410862 0x272c41845f993da)))) (q (q (q (w 0x17e458a882f105a 0x1ee458a882f1b5e 0xcfc49d4a198c8e 0x2d441b88295144b) (w 0xd7a1dfc3bf0126 0x1a6c1ed435f821a 0x130c0dd837087b7 0x7420ddc27107ae)) (q (w 0x2ec0c5889d0b4e 0x23c219848f0862 0x28e40838113136a 0x6ec58a817102ea) (w 0x2ee6fe82ab054e 0xdd20c5ca070f31 0x41c1a080ed036a 0xe940c541b58a1a))) (q (q (w 0x2ec67b81db03f6 0x1224247848507b6 0x5c205dc4f70d3e 0x2ea0c5c107036a) (w 0x2ee34f818b0376 0x30e34b843f0185 0x10fc06188890499 0x7fc209418b8332)) (q (w 0x10cc2188474836b 0xaae21d84288377 0x56432381410175 0xefe13483be8177) (w 0x19d43448c8908f5 0x27b42458bfb031a 0x20bc13885f91322 0x2c5405d83bf1432)))))) (q (q (q (q (q (w 0x191c0a086b50d3e 0x126449140bb82b2 0x103c20586c105ba 0x35921ebcaeb15da) (w 0x3e459843db86fa 0x169e0fe841a8987 0x19941d2869b0fed 0x199634b8bdc8bf3)) (q (w 0x1b061b38d4d06d1 0xea420482bd0d75 0x22fc17288f08813 0x26d60c181d49113) (w 0x1c72330c69b0cc1 0x1a6c492471d8292 0x13fe2cf84fe924b 0x61a443c221110d))) (q (q (w 0x4641af41878686 0xa0e09082828687 0x1c021afc1550a59 0x19cc5a5452d8a1e) (w 0xf4e28583d28e03 0x1b1a1c7c3f5071d 0x1a4455a43f58dca 0x27b63728c0a8d8f)) (q (w 0xf6a503c6e51581 0x184449743db8c1e 0x28661538d60925f 0x852179c49305e5) (w 0x2be43a442158d2e 0xf5e56983d68e93 0x22c2513c10b1225 0x32c2515c8b70c0a)))) (q (q (q (w 0x2d41f88d47121e 0x25f21f8cddb04d2 0x10f44ab4a2d872a 0x17ec173846a92af) (w 0x16540d7446b8cbe 0x28ce1d4875c835f 0x28d645886091075 0x135a4aec95d1341)) (q (w 0x5ec2a149a189ce 0x12042ca80f682f7 0x26522a1ccd30f16 0x28e61d7897d0582) (w 0x10cc21a834d0f19 0x1a9c29d86bc869b 0x29431884ae8a77 0x290e6a38372895f))) (q (q (w 0xd5246ac3b111a9 0x29945274a45822a 0x13c604e84f0949b 0x217a527c10b18d1) (w 0x444c4a518d42 0x12dc25a88f094af 0xcfc68882b4896f 0xf146124a5b8d16)) (q (w 0x69c15681d494bb 0x20ea4fdc9fb0302 0x166c3624a658002 0x29ce2bc8c0e8d8b) (w 0x1ec24afc95f15e5 0x15e45ff407380e6 0x6142b685529507 0x142c2b482188adb))))) (q (q (q (q (w 0x2a84487828e950b 0x17c44794a8d8482 0x2a7e1f88a2a951f 0x108a553c08b1899) (w 0x1cc0b44aad864a 0x22445a407389fa 0xcec69c8296916b 0x33cc043823f135e)) (q (w 0x2c024d7cc331046 0x2143bf824d021a 0x10fc03d80c30332 0x20ec30388b7146a) (w 0x13f451a843f08f2 0x14dc48e876e80f7 0x216287869d0b46 0x1dfc285803d183d))) (q (q (w 0x11d4271845d1a0a 0x6641b188b508f2 0x143e34b8957087e 0x15c43f780f900e5) (w 0xf41258c8710a2 0x138c682850b0332 0x2192039c69712ae 0x1cc12680e7130e)) (q (w 0x66427c88a903d6 0x1f4403d87b10186 0x20ec30388b70a1e 0x142c3324073946a) (w 0xad4682833f0d66 0x208c34f8b3317f6 0x1a5c4ab80c30b9e 0x1ec4c387b08a6f)))) (q (q (q (w 0x14dc432850f0fa2 0x28d441d8607116e 0x2a140628d0480f7 0x255c039807b1152) (w 0x22dc51a8697087e 0x1dba039c83b0c0e 0x11642e78b150a6e 0x22dc039889f0d3a)) (q (w 0x1ce41d8a350c0e 0x1ee285856911c1 0x3162ba81191225 0x143e08c89af00e5) (w 0x5da29bc33912d1 0x164444446b38226 0x15e45ff87508edf 0x22d622e8b6e8ea3))) (q (q (w 0x1462470c9d506cd 0x9b415a4447888e 0x5446a0837b0c6e 0x18de5358c7884db) (w 0x1a2448180351315 0x261e3cb897c92d3 0x125c2f285570e92 0x2c1c3b78b050b5e)) (q (w 0x17962c886a503da 0x1e242c886a501ed 0x21044268b050eae 0x15742ab86a50bce) (w 0x16bc0ac806b10a2 0xf6c35e47898b22 0x20921edc6a5133a 0x1c9c0af825f050a))))))) (q (q (q (q (q (q (w 0x1d1c2958045125a 0xdbc3f082bb057e 0x1d2462083b507de 0x2104426839506fa) (w 0x22fc0ed883f06c2 0xa121bec7d913d6 0x1c9c16082bd04be 0xfbc3a287470e56)) (q (w 0x372c34b8bb884bf 0xa1641282850452 0x1ce43b386090c49 0xa1412989ca876b) (w 0x97c14d83b50612 0xdbc295812d02be 0x15741be897d0c3e 0x22fc1ed85550aae))) (q (q (w 0x7840f5879d0ede 0x17943c485e70b22 0x2144426884106c2 0xb2c412815900d6) (w 0xf6c2ab855d11c6 0x78465c876f117e 0x21342c885e50f12 0x21442f383611082)) (q (w 0xc120afc15900d6 0x8646e5425f8dd2 0x9a436a837a850b 0x14ac2808125050a) (w 0xdbc30b83df0c76 0x214434f88bf11e2 0x26fc2cb815900d6 0xf4c51142858962)))) (q (q (q (w 0x12543108cf712fa 0x113c41f8bb30eae 0x1b7415b88490b12 0xad452d88f1102a) (w 0x1b54699863b0c86 0x1a1c33c868b067e 0x1a7c420884d0fee 0x214413482850d4a)) (q (w 0x145a14dc15900d6 0x1f8429484410a02 0xdec19081250296 0x112c31d86dd07be) (w 0x9a434f888d0bf6 0x8d424d85d8860b 0x1c7c31080250d72 0x1cbc410814b0fc2))) (q (q (w 0xf8c1f4837b0642 0x1a7c420884d07be 0x2fe211ac6a50c36 0xc2641f87d91446) (w 0xc244f58be30fc1 0x1b7431d894108ba 0xc1434485c9046a 0x224c14d826904f2)) (q (w 0x20fc14288490c36 0x1ac42886a50bce 0x19ac502432182b2 0x1b741ef823506f6) (w 0x22342fd844b0c76 0x186c44983210cea 0x1a9434f85e71092 0x21441348279050a))))) (q (q (q (q (w 0x20fc14d815900d6 0x1a5c2e78304846b 0x1ac42886a5046a 0x8d6227829b02b2) (w 0x224a14dc25f108d 0x16fc42485890c36 0x13e435281f90ea2 0xfa42398892860b)) (q (w 0xe44be86bd07c6 0x1f64511830903be 0x209414d883f060a 0x179c420884d046a) (w 0x56403588510d4a 0x372a01cc847050a 0x2fec22a85cf1282 0xe44df86430d3e))) (q (q (w 0x250201cc15f108e 0x17cc5b1415f88b2 0x554315845910a2 0x2114134815f0c76) (w 0x297c424415f8072 0x32a41248bb8846b 0x19dc28886290fc2 0x6e4042891d19ee)) (q (w 0x23c42c485cf05aa 0x8d42fb862b10a2 0xe4422863b1092 0x21144248c1702be) (w 0x57c41286090072 0x39b40618dca8073 0x306a042c2790fee 0x372c08b818b12c2)))) (q (q (q (w 0x1eec13c8085152a 0x2ec41f40858072 0x11242fe8851010a 0x1eea042c0390f76) (w 0xefc01c80c38282 0xe43dd8085104a 0x15845f340398fee 0x17742aa86c8810b)) (q (w 0x214401c8e370432 0x18620afc4490bfa 0xf7c0af418b8aaa 0x17f442886a50dba) (w 0x62c2df415f8892 0xc243dd418b90c2 0x16240c581ff03f2 0x17f44288401117e))) (q (q (w 0x186c424418b8892 0x156c2b18219122e 0x1f6451189790aaa 0x21443528841109a) (w 0x9b20dcc4490bfa 0x10ec2788679095e 0x10bc3f088c918ee 0x27ac0fc8bff10c2)) (q (w 0xf7c36c81b90af2 0x18fc31e84f90316 0xe442587f702be 0x24d465b88d682bf) (w 0x6e64f587d903e6 0x21041b085e50f76 0x164455187d9109a 0x11242fe8851108a)))))) (q (q (q (q (q (w 0x31dc4648860846b 0x19c43ec81f909f2 0x9b611a884702be 0xfa415e8821118d) (w 0x21341848a1307c6 0x63435284011082 0x57c33888f6850b 0x9b41d589790aaa)) (q (w 0x17f44288235108e 0x2324609415f8892 0xa143dd81ff02be 0x25f42aa855b0ac6) (w 0x211c13683ab12f2 0x211401c884b046a 0x57e22485fd10a2 0x2a5408b8c1f1c6d))) (q (q (w 0x25e2136c15f0072 0x1f645118ca30dda 0x17f442884411506 0x5440a587e10892) (w 0x57c092826d0f76 0x30e2f280c284db 0x21440af826d108e 0x213422488450bfa)) (q (w 0x1f620afc3611082 0xf5c2d941b98372 0xa162b083ab04db 0xa6e71b84f915c1) (w 0xa6a16ac3df0315 0x211409285290896 0xe40af85010a12 0x440458a288537)))) (q (q (q (w 0x1f8402b8950860b 0x143401c87f7060a 0xdd2182c29b02be 0xa6c346867f05aa) (w 0x142c28687e118be 0x11046c2429b82be 0xc1414d82d58022 0xa6e0af85090072)) (q (w 0xd84420884d0185 0x14242fe8851108a 0x8d414d884702be 0x1ae2061c29b108e) (w 0x57e2ae85ad0932 0x299a0dcc1410371 0x24da11ac32909fa 0x212c01287e1125a))) (q (q (w 0x27ac061883f0072 0x18ac42885610fb2 0x1494333884e8537 0xa6c37d8a7f0902) (w 0x210442683c3080a 0x155c2ae80391096 0x21442b081b90f76 0x1d220dcc5910c56)) (q (w 0x1a940af86bd035e 0x212c1b08841096e 0x16b431588510072 0x21120d7c1b90b22) (w 0x20fa0d7c1af0892 0x181c41280c3089e 0x6bc42380391096 0x30e1f286f68073))))) (q (q (q (q (w 0x164433f85011289 0x10fc2e78845032a 0x181c6e584491096 0x211c412862b10a2) (w 0x20f449987ba832b 0x5ac6bd41af8072 0x24c0fe88df052e 0x1c3c41f8195035e)) (q (w 0x11244228039107a 0x1c3c41f8325108e 0x11244228039107a 0x23b20b5c195108e) (w 0x361413b8441087e 0xc944c78a9b052e 0x13a0d7c0930072 0x212c0d787bb025e))) (q (q (w 0x20fc2c8819502d6 0x214422488451872 0xe441e88470c56 0x5ae2ab88e2809f) (w 0x62a0cac1e70509 0x20f41f3804f09f2 0x13a01cc83f0072 0x26fa0c5c03904be)) (q (w 0x13c01c86e90eaa 0x105c4db40398316 0x62e194841a809f 0x1a544a58a2116b9) (w 0x159a0d7c3250796 0x251c53b83bb1b8e 0x6e6192880b0126 0x1544120874d052d)))) (q (q (q (w 0x6e619281b9112e 0x9de5178e271669 0x2cd214dc9b70071 0xe2182c56b0af6) (w 0x27f44b843098796 0x202c4db8a1f0072 0x2cd2190c39502b2 0x17042e2856909ce)) (q (w 0x434611437d8bc6 0x2a3414b80570efe 0x904550890f0506 0x2c6a1dac0011046) (w 0x1a6c4db8337124a 0x11a43e743379046 0x22c21c877f0f6a 0xcdc62182650c8a))) (q (q (w 0x1a6c515832512b2 0xcde00083b51046 0x23744db824706a9 0x49c12d43b587f2) (w 0x14b437f801c877f 0xf6e371895487af 0x105e33b867f0df9 0x229a217c0ef12e1)) (q (w 0x1c2c07f8aaf07ca 0xbc11b87210e3e 0x23647e808c846f 0x50c0f9842f02e1) (w 0xe94602442f874a 0x10ca217c42f0fce 0x1b4c0838117181a 0x50c21788a11912)))))))) (q (q (q (q (q (q (q (w 0x4fc6b7442f9026 0xad417687788893 0x204c48481830302 0x113e04d844903ea) (w 0x3b2239cc3910b9 0xad43bc850b070e 0x2cc05880af0eca 0xad21c3c813039e)) (q (w 0x2c43b283d30716 0x26c40980b30396 0x5443bc41cb813a 0x94c647438b93d6) (w 0x287c1de831d05f2 0x320c409815d10de 0x1f242c480011162 0x7541c5885d0892))) (q (q (w 0x2640d283870396 0x2740cf81f50136 0x166c2d0876482bb 0x54c0a68778863b) (w 0x22840ae8897077b 0xe1c0e581d5063a 0x26404e809b03ea 0x1d920aec19f034a)) (q (w 0x22c20d2c5a50b46 0x225c00081cb9872 0xe1e18e88a1034a 0x22821e9c1ed0815) (w 0x21bc1ca83d314e6 0xe1c0e884490f92 0x21bc42e83ff0162 0xf7c46e8d41070a)))) (q (q (q (w 0x7d4409819f02ba 0x57604c809d0136 0x194064c0c909ad 0x75c23082ef05ee) (w 0x1de40c28153003a 0x2640fa89650356 0x2740d280b102ba 0x6841de81d0833f)) (q (w 0x2740fa81a5033e 0x11ca0cfc0b10132 0x22840e883858716 0x16142bc81a11162) (w 0x2a5c17d88088343 0x13a41054387999e 0x82c1c388a08417 0x15402f87c910ba))) (q (q (w 0x740e084490716 0x2c40d089650ef2 0x27404c815d03ea 0x16406441c1830a) (w 0x19426280d08193 0xbbc17b82e90192 0x61400e81c103ae 0x6844b281ab0ef2)) (q (w 0x57404c809d03ea 0x1960cf88970162 0xe2c3e4838710b9 0xba417382ed089e) (w 0x225c058809903ea 0x15c44fa40c99142 0x31c02b82f88343 0x2c40e381c305da))))) (q (q (q (q (w 0x15c51f84728383 0x32406840c7818e 0x6ac2c288b1018e 0x67c44b80b10382) (w 0x131c269831d1142 0x7d40ae81a10eca 0x72a063c065013a 0x27ac4b2885d0b0a)) (q (w 0xc7445080c70ef2 0x7d40cf889700ca 0x1960ae8099013a 0x30e444b81871621) (w 0x26d40e88d4110ba 0x11ca063c1831026 0x73a064c8131a82 0x69444b80c9070a))) (q (q (w 0x15e445888a1018e 0xad40c181ab0b0a 0x26404d881300ca 0x5740d087650166) (w 0x62a032c09d03ea 0x2374063c15d03ea 0x204c04d806510de 0xbd4063886e80cb)) (q (w 0x73c092838b10ba 0x47c01c819d03ea 0x1940858779015e 0x49446640c78132) (w 0xe40ce81f503a2 0x42c3bc80af023e 0x21741ef809900ca 0x26c40980c71a82)))) (q (q (q (w 0x6941c988968193 0x3504437885d0192 0x1f2401c80c711ba 0x204c0328113023e) (w 0x22c2032c09d0136 0xe541e2855512f2 0x2c408581a70352 0x60403281f51026)) (q (w 0x128426387648137 0x6a41568545019e 0x7440858813034e 0x60403281f50136) (w 0x276274857c8137 0x21ba063c3f9143d 0x27445080c707a6 0x27ec0d48395019e))) (q (q (w 0x73406e80e50f92 0xf7c04d84490392 0x60403281f51026 0xf9c1ca83d28137) (w 0x2cc2d081d4813b 0x6a404e88a10afa 0x52c06e87c910ba 0x60403281f50892)) (q (w 0x160c3b2409d8136 0x73c05981d30a8a 0x6a2063c1f50302 0x7d404e80c70216) (w 0x27604d818100ca 0x6a42a284a10ec9 0x73c06780dd098e 0x287c058831103aa)))))) (q (q (q (q (q (w 0x7d4409809d10de 0x26e04d818100ca 0x60404d810b034d 0x11d2032c06503ea) (w 0x269a04dc45913ce 0xce4601409d828e 0x3262f88c98818f 0x2dfa072c59b0ad9)) (q (w 0xe7c56c415d87da 0x62e1178254830f 0x11ba0cec5751225 0x343c546419f88ae) (w 0x15844ee41a99a7e 0x73a0e0c8d50762 0x32d20e1c1d309aa 0x12ac31c41c78666))) (q (q (w 0x72e18f88c48393 0x17120e6c57504bd 0x2e446f741cf840a 0x13e437482050b8a) (w 0x10cc23741d5839a 0x124c00e80210862 0x10fc4ae420b89f2 0x171426984cd113a)) (q (w 0x1d627c86e900ea 0x8be02b805506e1 0x1d6105820500e9 0x75403a856904bd) (w 0x2d0c01c4075839a 0x25f4160834e839b 0x181444b41d5875e 0x2acc2c885bc8417)))) (q (q (q (w 0x9566ed83f10352 0x126426f873b0c49 0x3bc4ce85b31b52 0x1a641ca83b315ca) (w 0x2f1458786bd0ba6 0x271c2c8859304aa 0x956352803903c2 0xba61e481f70ddd)) (q (w 0x6a41748e430fd1 0xbb61928ddb07e2 0x132c5e142ef8072 0xf24174831316ba) (w 0x1a645b38e2507ee 0xc4601c82f781ce 0x1c045234385906a 0xfdc19c82e916ba))) (q (q (w 0x64467489b71c42 0xfdc18883850d3e 0xe419c825505de 0x9542b08e2084ab) (w 0xfba174c0391686 0xbdc17442ef9362 0xe412a856105da 0x227c19b807284ab)) (q (w 0x1cc0d48a9e85d3 0x1ce01c82551046 0x38fa12ac50f0fa1 0x3872176cdc907e2) (w 0xe43db80e70352 0x2912176c03905da 0x13c2d34245848a 0x7f419484fd011e))))) (q (q (q (q (w 0x1e6c30387ac809f 0xc94127831103ca 0x106c4fb8c2b063e 0xe41fb88bd1676) (w 0x15542b086c2849f 0x93c2d742f783fa 0x7f4530804f1982 0x19c41b8822305ee)) (q (w 0xe417683f7117a 0x16440dc805a809f 0xbb4559804f0b12 0x95417681410072) (w 0x28ea027c03900e6 0xe5435e84410242 0xfc471c405b8d4a 0x6e634c8dc500e7))) (q (q (w 0x6e419c805b1539 0xd64649821e80b7 0xce402d87c301ba 0x290c02f81b9101e) (w 0x1f0a02dc339101e 0x2a9c040835501ba 0xf1c18f89470472 0x3740dc8358843f)) (q (w 0xe3c6e241b98672 0xce43e1805f06e6 0x1a646e24223901e 0x87c0dc8223153a) (w 0x16e19c805b078e 0x6a670d81a91c71 0x16c34f8039101e 0x1a7c0d4405b8072)))) (q (q (q (w 0xe3c03941a9901e 0xe3c6e2880f117a 0x16c40781a9117a 0xe403a804f1152) (w 0xf2c0d78b36809f 0xe4027864d0dca 0x16e6ed8bfc809f 0x2252039c0330911)) (q (w 0x1a8448f41a98002 0xfdc2608834835f 0x1da0dcc3f50dca 0xc7c5ae88030366) (w 0x1de3728ba5083a 0x72c68b86090ec9 0x1a0c35780db17f6 0x13040dc869f00ee))) (q (q (w 0x1de1fa86e507ee 0x1a2c17c81b706f5 0x1a7c599864504de 0x225a06dc313174a) (w 0x36c41a41b38002 0x36e03b8a8107ee 0x197433e868b0c6d 0x1a4431386c71952)) (q (w 0x1b94027834501b6 0x2a0418983cf07ee 0x30fc39e40db80ee 0x98450c8a9b15e2) (w 0xc4c06d8a99035a 0xd1403b83d11502 0x16e02d86e5009e 0xfba03bc55d156d))))))) (q (q (q (q (q (q (w 0xea06dc72b0e8a 0x316a01dc2fd1a3e 0x19a45c541ad8b46 0xb1c166828e836f) (w 0x54e0a989a68373 0x1cd20e5c0451ca9 0x6dc1a4421f8752 0x88e27d88b4836f)) (q (w 0x2d6a127cb0f0071 0x13e44af426f83ca 0x1bf45318b64859b 0x14ec14242ed8672) (w 0xbde2c58414850b 0xbe600b8771088d 0x11d421c849f08ed 0x4941298b628623))) (q (q (w 0x1b4a18fc2f5133e 0xcbc13d433788b2 0x2b5a1bdc3a504f7 0x142c42143858286) (w 0xe2e1f3837a870f 0x31ba1c7c0570871 0x348441d43b3802e 0x15402f8310877b)) (q (w 0xc461de882880bf 0xef643583ab0fc5 0x34406682c90155 0x33600e83b28157) (w 0x10c2164c5930b59 0x145c5f1855301be 0xf2e1d886ba8767 0xf3e1d78d5b0d75)))) (q (q (q (w 0x25c41f8c4670e5d 0xcbc1b080030abe 0x10562cf889687eb 0x30b2223c579149d) (w 0x77c692444987ce 0x30e1f080c2889f 0x146a22bc58517fd 0x1abc2b78693007e)) (q (w 0xf261e48038807f 0x1b144e08b911a2d 0x11920dfc401037e 0x18843ac4461994e) (w 0x3f463e86f314aa 0x1afc33386a701ea 0xec463d86bd12e2 0x12cc50440f5865e))) (q (q (w 0x3f61d880f50d7a 0x25d2239c1431851 0x6040e144998226 0x32dc03f8d170eee) (w 0x126e089816f12ea 0x32fa24fca9d0071 0x1ba40df44ab8ce6 0x12ce5718834837f)) (q (w 0x326417744c7971a 0x18142f487450efa 0x155c47187310e5a 0x1dbc65c85af092e) (w 0xc6402042ef917e 0x7ac3cd83290166 0x22ec17787d703b6 0x279453288bf07be))))) (q (q (q (q (w 0x20ac3dc84c7105e 0x6fc4188401106e 0x2dca18cc4e30962 0x4945cb852b0896) (w 0x1f5c0f2879a8897 0x112c0eb849b0166 0x238a0ebc1db0916 0x125e29582f70bd2)) (q (w 0x126c2d785610fad 0x125c09281fd03ae 0x1dbc45f815f07be 0x20ac53286a51972) (w 0x138c258848b106e 0x20c441789e50632 0x2dcc5d041d7837e 0x75c22985b90a5e))) (q (q (w 0x16940ebc4e30632 0xca40c080408633 0x7ac092879b0386 0x125c1ef87d703b6) (w 0x57c45f88bb05de 0x29943528cb90ede 0x12c420088371056 0x20bc0eb858909c6)) (q (w 0x70e0df88310632 0x3834225899102e1 0x20bc0e187b903fa 0x75c2c484cd0632) (w 0x114c1c241c389c6 0x14bc0a6877683af 0x107a177cb6b159a 0x248a18cc42313b6)))) (q (q (q (w 0x27943b7815f19ba 0xb0c41b882b105e 0xe1635286b90d7a 0x112e45f89ad0e91) (w 0x174c22585890965 0xb0c41b882b1656 0xf461f89fe892f 0x15c44c88bc10cfa)) (q (w 0xc465785db0bbe 0x20cc5668697087e 0x57c3108d170b12 0x70c1c28497092a) (w 0x20c435c861f0d7a 0x1f5a1c2c6a5037e 0x7ac0f287b90d46 0x10ec395876308fa))) (q (q (w 0x16bc2d68cdd05ca 0x16344a78d1711e2 0xb0c0e188370a72 0x6fc41886b90d7a) (w 0x12dc16441e58d4a 0x6fc41881e5070a 0x1e6c194804083cb 0x10ec19587b903d6)) (q (w 0x1060df883109de 0x1ddc0f582350f35 0x684089811d0f72 0x20c44b280411a2e) (w 0xb260fb81c3037e 0x1ee45b48b9716b1 0x197c27e879b03d6 0x287c35d83130c3e)))))) (q (q (q (q (q (w 0x23c431d82c9072a 0x1a943f98593160a 0x7942b087d70aaa 0x1dda164c1bf1062) (w 0x19e403f818501da 0x250c0b78d170cee 0xcac0898b970876 0x3b20b7c7f316d2)) (q (w 0x3b60858a4f0cf2 0x6844e283cd014d 0x20ba053c48703ee 0x26a44318827167a) (w 0x3bc0b4816300de 0x8d43cd81eb014e 0x142c0c280ed0eee 0x155c16484810eb2))) (q (q (w 0x1ee441b855d1056 0x15843eb81f702de 0x7942aa81bf1062 0x116c4c440ed8386) (w 0x5a4033847100ba 0x1043bb80ef11ba 0x10ec5138975095e 0x1fcc0768d1709de)) (q (w 0x1f5c0fb816f0f72 0x15540df88310ac2 0x273a076c1c303ca 0x1ee451389750082) (w 0x15843eb81f702de 0x7942aa81bf1062 0x112c4b840418386 0x58c01c85ab03aa)))) (q (q (q (w 0x15742ab80ef023e 0x1aec2eb899485cb 0x20cc34d83950072 0xb9460f83870342) (w 0x209c0208d170a16 0x20ac07681251776 0x1ee416486a5106e 0x15843eb81f702de)) (q (w 0x7942aa81bf1062 0x15843eb8bff0386 0x6fc41881e50aaa 0x168c56683b28083) (w 0x31144948d170d5e 0x398c349882f0a12 0x3b63f9883b14ca 0x2c52020c1c30082))) (q (q (w 0x53429741bf82aa 0x7964c38bb28387 0x85449c845d1069 0x14644c8811900fe) (w 0x3ac3eb42158876 0x264408580390f72 0xb2650e88271782 0xe9408fc11f0071)) (q (w 0xb9641486b50622 0xe2189c4f307b5 0xe944ef41118222 0xe162d28d168657) (w 0xd2219ec33d0071 0x103c16e89bb1c06 0x155c2d743cd8816 0x11f600088b887b7))))) (q (q (q (q (w 0x125e0ef80f91375 0x103c5c582b91a39 0x2c5224dc3a10f2e 0x8e401c44af828e) (w 0xd5e1ab80388473 0xe21adc35b0071 0x22f401c437986f2 0xd661ac80388967)) (q (w 0xe21ddc3bb0071 0x46401c43c7878e 0xd761ae80388233 0x48a1aac3550071) (w 0x1a6c01c4123868a 0x46e08d80388997 0xe2084c1090071 0x43401c4105820a))) (q (q (w 0x45608a8038821b 0xe2090c1210071 0x1a6401c44d38d2a 0x8fe11f803889ab) (w 0xe219cc3390071 0x90401c433b8676 0x91e12380388483 0x932125c24b0071)) (q (w 0xd14128424d868a 0xd461a8803884a3 0xe21eac3d50071 0x1bf401c44d79356) (w 0xf061e0803889bf 0xe2274ca490071 0x296401c44f194a6 0x14a64dc80388a23)))) (q (q (q (w 0xe2296ca0b0071 0x29b401c453b9326 0x154e53480388aa3 0xe22b6caab0071) (w 0x234c01c457d9106 0xb5e16b80388b27 0xe22d3cb650071 0x2c2401c45b9972a)) (q (w 0x170659280388b7b 0xe22e9c3451205 0x1f0401c45d996d6 0x178e6c780388bbb) (w 0xe22f2c9f70071 0x29c401c45e9991a 0x17de6a480388be7 0xe22fdcc8b0071))) (q (q (w 0x243401c45fd9a7e 0x189647480388c33 0x33c2314cd710071 0x36fc01c462b868a) (w 0x193639480388c6f 0xe205ac0b50071 0xa0c01c453d8a7a 0x89611280388507)) (q (w 0x1aa32ec6610071 0xd1461f406b868a 0x4a609480388cc3 0xe2333c6db0071) (w 0x249401c46878f02 0x118e1a284628d1b 0x24aa1a1c3430071 0x39c01c4691868a))))))))) (q (q (q (q (q (q (q (q (w 0x1ee03d803881cf 0xe229bc5370071 0xd144b4450f8a1e 0x1a6652280388d2b) (w 0xe234dca150071 0x95401c40c7818e 0xba6174803884ab 0xe2176c2ed0071)) (q (w 0xed401c4417882e 0x9161228038876b 0xe21a2c3450ed9 0x2aec01c40c5818a) (w 0xe617780388d47 0x35e57a80d70c39 0xbbe18286e71721 0x9da182c5cf13a5))) (q (q (w 0x81437382ef0ffa 0xbbe2aa825e84ef 0x1e1a30ec9a902c9 0xc8235fc1510296) (w 0x814211842507f2 0xc9403a88590dd2 0x227c1ef83808643 0x84c4008aad06fa)) (q (w 0xc843e2437d8dd2 0x31b2190c82f06fa 0xda619783690646 0xda21bec0fb1c1d) (w 0x8b4115899707d6 0x3d62b080f48457 0x3d42c780fd0b59 0xc2b086bd0c2a)))) (q (q (q (w 0x87a07ac3b106c2 0x3c472840fd8736 0x1bcc096816081e3 0x5fa04ac095017e) (w 0x2540cb819b0a7e 0x1ccc39783330e32 0xeac5098a330692 0x21c204ac0f903be)) (q (w 0x58630280bf8892 0x28ac0b0844910dd 0x16fc01f86e903b6 0x15a42cc812911ca) (w 0x10ec22d88db091e 0x2bcc23b8a371c8e 0x13e4284887f1692 0x3ac44587e682c3))) (q (q (w 0x1ac2075c42f0f92 0x3ae075886f0dd2 0x65e0948aa510ba 0x17643bc880d02c1) (w 0x22c40cb885d01d6 0x13e401888e50dc6 0xc4291841509fe 0x2ffc085848481d7)) (q (w 0x65e30287e882c3 0x16fc37481db017d 0x217c2cc84f911ca 0xfc45b84ff1022) (w 0x14241eb8a1b0bba 0xfe4088599102e 0xecc406845b120d 0xfc338867b0a36))))) (q (q (q (q (w 0x14244088599102e 0x374208878e807f 0x114c5bb86710a36 0x13842ce845f041e) (w 0x283a05fc5090a6a 0x66e17a8871040a 0x66c092859f13fd 0x199c27684ff10be)) (q (w 0x142463b86710876 0x2fc01f82f28337 0x10ec40d819b007f 0x1814075403f807e) (w 0xc945e5403f807e 0x53429a40bf8dd2 0xfc2ba85690042 0x11c4406807281d7))) (q (q (w 0x234424440738a26 0x114c0ee850900e6 0x13e42ce8c0d1c8e 0x142422f803f01d6) (w 0x15a42ba82f3171a 0x15ec46d403f807e 0xec435e40738ad6 0x21d429540eb8d4a)) (q (w 0xa4436c819b9876 0x6e427441dd825e 0x5446a08a0d0ca2 0x9a42fb80b50296) (w 0x15d42b48ac2816b 0x19c4340835a8373 0x87e19c8806841f 0xc1c05684dd0059)))) (q (q (q (w 0x1cdc3818b550df6 0xb6283875b0ebe 0x177a056cb051245 0xe2423c422d8482) (w 0xc646e18a3085e7 0x44c60f43198dca 0x16bc2c7828486d3 0x20bc41883110fae)) (q (w 0x2c4b3887a850b 0x12842c3438186c6 0xec42b089de8737 0x128c26280cc8767) (w 0x10fc34b85db08ea 0x2c4b3850b0d12 0x10ca1c0c38106c6 0xf5e23c846f00fe))) (q (q (w 0xfe63f1840710d5 0x275c3f2840711cd 0x76c14a82fb07f2 0x2a6c0ec846107be) (w 0x13e42aa836909e2 0x128400e85490a8a 0x1a5c38883d709c6 0xe0410c800b06c6)) (q (w 0x116c02e806300c2 0x10fc03f8c6308ea 0x16cc0ed846080bb 0x116c02e80619c36) (w 0x318c23a85450a92 0x13642aa807f003a 0x138c27c82190942 0xd8c34b871107ae)))))) (q (q (q (q (q (w 0x17621f83810016 0x11d42c380930c55 0x174219848f086e 0x1c441eb84a109f2) (w 0xe0427883690432 0x10fc34b800b06c6 0x3924313844480bb 0x7ac2d941d98b0e)) (q (w 0x1f4210cc7b30f2a 0x1f1a1b1c7b10986 0xda63f287a90986 0x1740e0821b0b65) (w 0x864033805d06c6 0x138c0ec856f06d2 0x136425084f909fa 0x10fc23a846f00ce))) (q (q (w 0x1f6a10cc55500ba 0x1a7c48888650766 0x307c07788870cca 0x8a42c3850b0a8e) (w 0x120c232819912ae 0x86434b85230002 0xd7c3ed43638b52 0x177c34582291222)) (q (w 0x1a5c4ce861f0bb6 0x3bc12b87dd0aaa 0x2e3449887ef195e 0x25ec0b44257887e) (w 0x3bc1d9435f8b66 0x311453c81d886d3 0xd7a1c0cb8d087e 0xe043e883b383c2)))) (q (q (q (w 0x32bc077825706d2 0x16a42aa805d087e 0x1f8c1d987c484af 0x10fc1b182571186) (w 0x6a212bc55500ba 0x8a43d243638aee 0x120c232819906d3 0x17445487e50f8e)) (q (w 0xece12b83630432 0x198c1ebc5bb03a1 0xa2c26684d1099e 0x198412680df0042) (w 0x307c01a82d10246 0x19f433f8d8b0bb6 0x13e402e843f0d2e 0xa2e43f8575150a))) (q (q (w 0x2fec01a80210865 0xfe600585cf0332 0xf5c2e281db02d1 0x374077806709f2) (w 0x2c2198b0101be 0xfe423284d11726 0x21fc54285750516 0x307a06fc2190766)) (q (w 0x10fc04580330d2a 0x3bc1d889de8517 0x37c58087d10f66 0xecc43f828b0866) (w 0x155402e800b06c6 0xf2a06fc2570432 0x19f42ed86a50c3e 0xd8e21f869713fe))))) (q (q (q (q (w 0x15142c383691b01 0x32bc145866106c6 0x1f1c3f283811152 0x95c06f803f00ba) (w 0x32bc06e836286d3 0x195c14b8e1a86c7 0xd8c247803d0bbe 0xda423c839b0a8a)) (q (w 0x11641c088a90fca 0x95c06f8caf007e 0xf610c843f0016 0x20453e887f0b0d) (w 0x307c39e83450d12 0xf4008869108c6 0xf602e843f0d2e 0x1a242868e6f0245))) (q (q (w 0x1a5c01e85170a32 0x7201ec05d087e 0x10d453e808118a2 0x293c344850b0ba6) (w 0x1a5c005851713c6 0x156206fc03d087e 0x3342e9843509c6 0x86621f800b0a1a)) (q (w 0x67e00e84e3033d 0x13f43cc81eb06bd 0x10cc3c887c308de 0x86460f80ef0216) (w 0x15e42aa805d0016 0x37c2c18571033e 0xbca10cc43f007a 0x37c2b882190516)))) (q (q (q (w 0x122201ec43f007a 0x1a24066819f0c6e 0x47c4ba8c1f070e 0xf434386970016) (w 0x13e40ec40df887e 0x122421a846f0cce 0x1a1c0058433090a 0x76606f843f007a)) (q (w 0x7640cf84ef0531 0x67e01e8283087e 0x2a1424584d900c1 0x173c14c85490aaa) (w 0xa0c247867d17aa 0x199c2a286870016 0x67c285843f007a 0x8b432b829480c3))) (q (q (w 0xa6402c806300c2 0x1a1c0058283091e 0x16621f803d033e 0x38740b481db03a1) (w 0x173c2a480ef00ba 0x142c60f86670a8a 0x14c02a808100ce 0x67c247805908ea)) (q (w 0xf4343800b0506 0xe3c6314053887e 0x10944e1405588ba 0x387470d85b303b6) (w 0x195c325865300aa 0x262c2ed824106a2 0x155414c84d900a6 0x142c2478c1f0cce))))))) (q (q (q (q (q (q (w 0x37c141819f150a 0x1a5c005803d0d0e 0x332029c05d087e 0x100a02ac50d0a16) (w 0x4bc6478c99151e 0x18607d80598b22 0x23ca031c63b11d5 0xa1441d40cd8b22)) (q (w 0x20a43eb81e71056 0x63441d85611062 0x13e443040df8b52 0x7660298834833f) (w 0x79420542198bce 0x16840fc871483cb 0x156c3ab422d8af2 0x76c35e81e50ac6))) (q (q (w 0x2994352882b106e 0x1044148311169a 0xfc417800109ce 0x95e11687d70962) (w 0x104141c31112f1 0xfc4178a650002 0x8b612b8555045a 0x3bc17281cb023d)) (q (w 0x2a0c0ce88330eee 0x222441389eb00a6 0x13cc175858911fe 0x8b441588371a2e) (w 0xfc4178a650d4a 0x67a0e5c0411052 0x72e0fc81cb0b36 0x2c1c3ea817f004d)))) (q (q (q (w 0x79420787190606 0x80c3dc879b01e2 0x20dc29c841303fe 0xc443eb8a651056) (w 0x72c01f882f0002 0x199a013c0411052 0x185c33685010692 0x1af40f2855b0eae)) (q (w 0x67421d80ef0d4a 0x20dc0138d17092a 0x8b44e68a651056 0x20bc00083110fae) (w 0x10441481cb007e 0x85468b402789f2 0x76c0ef84130f72 0x72c3eb822d139a))) (q (q (w 0x9c27c80411052 0x149c09783ee804f 0x238c2a185030e96 0x1c10c816a81e3) (w 0x20dc1b780411052 0x57c3b78cb91056 0x1a9401388310b22 0xd4c471416b94ca)) (q (w 0x20ac41b81ed0432 0x16440af876f1972 0x20a20bfca650d4a 0x140c0bf81cb8082) (w 0x9c418816b131a 0x37c697817082d7 0x20c408c80010802 0x5ac3dc8523004e))))) (q (q (q (q (w 0x2a4c2f4883482ff 0x1f5c16b8a6f02fe 0x3504000840101be 0x46426583390a52) (w 0x20c40b587b9104e 0x37e3f98523004e 0x73435289730fad 0x19341ca80df1052)) (q (w 0x20c453288270672 0x37e0b587b9004e 0x299406f8c390395 0x20ca06fc0271062) (w 0x20dc48b861b1836 0x25e42ab855502be 0x1dbc06f86a5074a 0x20ac53280271062))) (q (q (w 0x5fc258816e82ff 0x72c1d289790aaa 0x299429181f313ca 0x44c06f80271062) (w 0x31cc0b587b90fae 0x9c4188a6501be 0x5ae58a81d881bf 0x155c15e8b070159)) (q (w 0x7b46ae840f0aba 0x1a941d289791716 0x5be2c683da815b 0x9c41880ad0395) (w 0xe120bfc8371056 0x35c2ea41cd8b46 0x5aa06bc3470466 0x35c19788270292)))) (q (q (q (w 0x155428d86971066 0x1ee43eb81130a12 0xd3a06bc0df105e 0x20cc4be80d70bae) (w 0x14242aa851b0d2e 0x20c463987d70226 0x20bc0bf87b9004e 0xe940e540d781be)) (q (w 0x1af206bc0d702d7 0x35e35280d702d6 0x1a8410f814905d9 0x2c2a0b5c4cb0a12) (w 0x23fc2c48b130ada 0x1a944bc839506ba 0x164c3bb417f8d02 0x20bc2848147027a))) (q (q (w 0x34bc0bf413d81be 0x5ac413813d012e 0x14440c683871a2e 0xe4401388311236) (w 0x37c41785090232 0xa0c41480d70996 0x35c265891b0d6a 0x20bc28480271062)) (q (w 0x16f209ec04101be 0x5ae06f882f0b06 0x5ac0e688db0071 0x35c06f882f0fe6) (w 0xe42b885bc8073 0xe606b80df105e 0x16cc0ca84b51545 0x35e2b086bd0d4e)))))) (q (q (q (q (q (w 0x7b401c87d70622 0x4f43dc80411052 0x1ad401388311056 0xf441068c40804f) (w 0x73426340398b0a 0x20ec7318509157e 0x4f606f882f004e 0x2b3422982c90eed)) (q (w 0x24a45f181cd01da 0x10455f8829027a 0x1424013883b0d26 0xbfa013c0df105e) (w 0xae44ca4041872e 0x103403186dc81bf 0x265c02688cc80c7 0x3b62aa8978809b))) (q (q (w 0x134c31a82471499 0x4f6184822711ba 0x12e20b5c57704bd 0x1b04466872307ca) (w 0x16197800501aa 0x3561f68d7d132d 0x5fe03886f90075 0x1edc07380b51b91)) (q (w 0x6560298e3e816b 0x12dc31e85970979 0x73630d8bb28397 0x65205ac0b50329) (w 0xb7c05a41958bce 0x1efc1ef8037032a 0xf9c16f420d87ee 0xfb451c8c74842b)))) (q (q (q (w 0x9dc604886a8433 0x18145fd8a56843f 0x1b3c33d86af166a 0x8440ed821f1c96) (w 0x1a4c2bb88971232 0x84602988590dc6 0x79407e8add162d 0x1ebc0b787570902)) (q (w 0x11c207ec6a503de 0xa5c01341e58712 0x8b65ae8422843f 0xd62119c3c906a9) (w 0x9a12bc6750d16 0xf1c12242418482 0x97e2fa81ba848b 0x385a125c24b0d31))) (q (q (w 0xa0e0fe80271762 0x88411c832514ed 0x19542ed428586aa 0xed42188a77083e) (w 0xa0c5d884d5048e 0x884142825703fa 0x91e0fe8cc506aa 0x193c32a846b1069)) (q (w 0x5040fe841f0cb2 0x13a446e8a7702da 0x7f412382450496 0x88414282570c32) (w 0x2374116422186aa 0x3462116c6090c4a 0xf1c11680271bb6 0x8b60fe82210776))))) (q (q (q (q (w 0x155411284cb18c9 0x1064184850f1676 0x9a110c221045a 0x464110407d80fa) (w 0x89602e885c8443 0x9a116c293004d 0xa8c12f424592da 0x182401342478a46)) (q (w 0x16942d18a7a8497 0xf8c180873484bf 0xbf440f840b081e 0xa1625f892e8507) (w 0xa2e33489530fda 0x102c24b82dd10ad 0x5a40b1840f008e 0x22149c0f90746))) (q (q (w 0xa5e0268009805e 0x9841e04299919a 0xaf619c8ce906e6 0xb263e181e70045) (w 0xb767088df10f8d 0x14a2172c1191a35 0x15c6a083770ce2 0x1f92117c339045e)) (q (w 0x18a402587a903c6 0x20c01a820f0aa2 0x191c0ed811502da 0x20e0a082e502b2) (w 0x105c1178c970f85 0x564323811102da 0x78c4bb87a8822b 0x50404181150fca)))) (q (q (q (w 0xb22175c2e503b6 0x1ea41758105175e 0x76c08a87e503c6 0x416041814105ca) (w 0x12a08ac1e71215 0x4540ed816d011e 0x1e62025c141020a 0x12c4bb822f192e)) (q (w 0x7bc08a816d082e 0x56432381db020a 0x762025c0830282 0x5445d14083857a) (w 0x147c10783fd1616 0x47c32e82d713d6 0x19c40c683390af2 0xff4041408f8cfe))) (q (q (w 0x197416b83590322 0x63419c84cb023e 0x7b43d44083811e 0x7bc3e3408f8f26) (w 0x298c70d410583d2 0xde42fd87c300f2 0x12cc2a88d410782 0x32a03cc80f0672)) (q (w 0x178c05882e70afa 0x35041b984cb05ae 0x46c2a983790132 0x203c19c80791aae) (w 0x154c34d883480f3 0x19c419c8d570236 0xf042fe40b18d3e 0x2c471c8e1b1ab2)))))))) (q (q (q (q (q (q (w 0x7b440780790d3e 0x20c082808f016a 0x135a03cc04b03b6 0x27c26580cf1276) (w 0xe340e885a11a86 0x6c6a081510032 0xb3a00cc0af07f6 0x15c1bb85e5058a)) (q (w 0xce400c84870156 0x6c6a081510022 0xb4c0674011815e 0x2bc27d8011058e) (w 0xb740ed81df089e 0x12c03c801b1a82 0x388a008c04b016a 0x354c01380b503be))) (q (q (w 0xce40a88a630022 0x8a008c04b00f2 0xf7200cc14b0bc6 0x14a430c80231942) (w 0x19c433f85a70bc6 0x6619c80190966 0x15e20086b51c4a 0x9c02b80e71c3d)) (q (w 0x4420086b50032 0x1f8a00cc07903be 0x55425940578002 0x643f780570d42) (w 0x14b200cc1df00f2 0x13fc02b84cb0b4e 0x100419c81df0032 0x44025807905ba)))) (q (q (q (w 0x6aa008c04b016a 0x216200cc1810212 0x24c0dd404b8002 0x20e2fa8e4680f3) (w 0x92a005c00b0861 0x2c3bc8639017e 0x10ec21882a902d6 0x25426584d6811f)) (q (w 0x2c1c3cc802307ba 0x1dcc0ed820303f2 0xac41548b0b084e 0x1ad4323803f0f0e) (w 0x256218808f0ffe 0x27e2098e290925 0x76c04a860100c5 0x25e42aa8d5d013e))) (q (q (w 0x1ffc2fc84f90d4a 0xaa435a8639011e 0x208a031c43b0862 0xfc3c380630002) (w 0x25fc24840638862 0x1ffc000877f0bf2 0x23c01f87870862 0x20c218406380c6)) (q (w 0x10c46e6824a811f 0x5bc48b40958ef2 0xb2c3fd409f960a 0x391c30480271266) (w 0x10c43bc808f012a 0x2e00580630f86 0x148c00582270105 0x18e3bf85c30efe))))) (q (q (q (q (w 0x56400581231421 0x9c3d1824e811f 0x1b9400584370982 0x1dfc184816b0f86) (w 0x4f41278026812b 0x23c04a86e50a7a 0x1f0c34980630016 0x1dfc000878702d6)) (q (w 0x23e3bf8063140e 0x1e8c03180791c31 0x2c21b808f18b6 0x18c242848f0912) (w 0x3bc38940798efe 0xd345088023065e 0x1a4c031800b1892 0x23e03c877b0efe))) (q (q (w 0x1dfc04780010f0d 0x18c21a800b09e2 0x256000877e811f 0x28440778c9f0375) (w 0x23c3c881ed0d26 0x1dec15787c300c6 0x1e1c3bf800b00f2 0x24c428f4063812a)) (q (w 0x1e634980ef01f2 0x97a047c1550d7d 0x132c1b240958b3e 0x2be10082348157) (w 0x192058c11d05f1 0x132c35140138026 0x2d630788ae80cb 0x238a05fc0e301c1)))) (q (q (q (w 0xf9c1e940cb8c22 0x3861d281b6819f 0x72a071c6a51ab9 0xc5c0134105889a) (w 0x45618d80268213 0x9a08dc23b004d 0xc2c013413d8472 0x5b619280268297)) (q (w 0x9a0b7c327004d 0xc3c0134191850e 0x6ee1868026836f 0x9a048c091004d) (w 0x21c01340938126 0x2060408026810f 0x9a0e5c23f004d 0x98c01341d184c2))) (q (q (w 0x83e132802683b3 0x9a113c26b004d 0x90c013422f84d2 0x22e0458026846b) (w 0x9a11cc267004d 0xa34013423b851e 0x9e14a8026847f 0x932121c27904e5)) (q (w 0x2be4225424b84f2 0x97e15d8028849b 0x1782130c40d0816 0x92a120c4d50482) (w 0x98e2f085db05a2 0x11d2132c22f0bfd 0x3bc0b442678126 0x269429942699422)))))) (q (q (q (q (q (w 0x10cc00582690ce2 0x2445814269886a 0x11d4033826884d7 0x1e44135879903d6) (w 0x2c44e8a7b04ce 0x122424784850866 0x9ae02e886e84d3 0x99a139c6970bc1)) (q (w 0x9e60058dd10866 0xa1e30480530ef1 0x1a7c132427984f2 0x9a4029808284cb) (w 0x9a614380838a46 0xa361fb822f06e1 0xdc420d81d1143d 0xd840aa83f712d6))) (q (q (w 0x15540758062851f 0x171c09180230a32 0xcaa075c2790016 0x8c28c80f90aaa) (w 0x1e4400580630246 0xa56075877b04f2 0x2d472a83c31125 0xcc407186171042)) (q (w 0xb0435b849d0cda 0xcac0708349069e 0xa542bc851901de 0x109c075877b074a) (w 0x9e43c8800b0ee6 0x3ae134878700c6 0x7a60f48a331cb1 0x1cac09688cb079d)))) (q (q (q (w 0x1641f787450de2 0x22fc3b786a501f6 0x75406d40598b22 0xa1c02c8911052b) (w 0x164445f876f0c1a 0x9a43c380eb0f86 0x1dcc03182790f22 0x175c4be4059884e)) (q (w 0x9cc3bc841b072a 0xf7c21b800b02da 0x1e1c2c881f7117e 0x18c0e0802304d2) (w 0x9e43c880eb0f86 0x1dec02c82870452 0x18c3b98427015a 0x9e43c880eb0f86))) (q (q (w 0x3e56e800e8047 0xdac19a82e30515 0x1ba40e7405986ce 0x1f0c3bd858909f2) (w 0x4bc49986030336 0x9e43c882690f0e 0x994055843281d7 0x1e3c075878d009e)) (q (w 0x1ad421b82870c0a 0x3c2031c02300c6 0x32640af8cd70976 0x30e449f876f1972) (w 0x162055c6a50b22 0x1a941f387ed0c36 0x18e031877880b3 0x8c03182870481))))) (q (q (q (q (w 0x1eaa005c00b086e 0xd2a009c7e70026 0xae07d81650056 0x1fba031c22f047d) (w 0x54453140eb837a 0x8bc22e85ff0d16 0x22c451586090d3e 0x36341bb416580a6)) (q (w 0x73e34f800b0682 0x6f44548a830fdd 0x13da0dec69f1396 0x6f443b42418282) (w 0x72c12282410fa2 0x27ac0754035806a 0x24c01340eb90ee 0x28ac01a81ce837b))) (q (q (w 0x227c02988b10c12 0x22c4304823a806b 0xd520e7c03500a6 0xddc15680dd01d6) (w 0x5b434f8823189e 0x4540db82b5067e 0x24c11640eb9046 0x1dfc045822c84cb)) (q (w 0x73c13287d101d6 0x22c43048a2b006a 0x22c573403580a6 0x11644f38b1508ea) (w 0x18245158823006a 0x351a01ac0531162 0x3ae1168c4f0236 0xa4a0e7c6a11861)))) (w 0x14607c83a300a2 0xd611781650069 0xad20b2c1df00a1 0x134c115036e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,2150187977402165231815292388286483),(3,436899747228819481),(4,1365185175439756402694),(5,9798992004),(6,441397847553171511),(7,36876148469225535628967952),(8,100609676443681),(9,1026901535856230416),(11,119860593524869),(12,8117414157133615882292),(14,119860593524871),(16,119860593524883),(17,80273342496821),(19,96768164429864),(20,2150098845719594947859730302967830),(21,238718269719232517),(22,5323576950973422798139926983815027356026694195856521159655430),(24,15369732311),(26,1135034111972311080),(27,548888),(28,1139516819134095493),(29,14905446628855503986720),(30,1876021),(31,1843415),(32,35738087759892),(37,139102583701558),(38,34088551882759),(39,12953509940),(40,32038969482768517775466521),(41,229),(42,14161658060),(43,139102583488540),(44,4612145441119079424022),(45,16980123831),(46,1876121),(47,1040451373978804359),(48,29319661106850702196678677),(49,8523220017553651859496),(50,120960373202996),(52,144128933447737351),(53,1139537709519003701),(56,238713322386694149),(57,9335065932723656384674),(58,15101075639),(59,309518561313305554164122075180),(60,76472306650985532246663189),(61,123709756219444),(62,84121834545192),(64,9195020328),(65,968354193227153448),(66,563003285104205849),(67,84121834528808),(69,9195003944),(70,232759023551595153349777989636),(71,100615448461398),(72,9731907624),(73,10268778536),(74,122609976574048),(75,1108003719927685270),(77,1040449723704819848),(78,1040449725516685447),(79,170161456337580558466008478801594526564384),(81,71334740861516989099909253),(83,8080543185334462185604),(85,309517050119137544431699681305),(86,37782843009586240235675673),(87,12953198727),(88,119860593139845),(90,4021840609816753848364),(92,1365185175439622160390),(93,1040432129505206337),(95,74357940935341591244218515),(96,562985691240464413),(97,14352044306644888641580),(98,123708816695348),(99,100616321048628),(100,33551491960482140067782681),(101,33551455035463848864268334),(102,60479649800214),(103,436884902009823257),(105,7563957791726800871560),(106,67073900716079),(107,37782510828580774923730973),(109,32038895686787773938122796),(111,270246217769164845),(112,563009331411722260),(113,68723839303727),(114,1126023616599310493),(115,127008962437172),(116,224307217989731),(117,4685714518613624060664059165450280),(118,14832083004),(120,10140349687329487015520707910450800744136339472409),(122,37782510923150869070675997),(123,1648384540672770126),(126,37782843009592837372649489),(128,127008761372838),(130,68726389661775),(132,106114751766568),(134,10000425012),(135,1648373545019531342),(136,86321931657268),(138,11879686184),(140,10268876852),(141,95118829854760),(143,10537312308),(144,10000310324),(145,5756068780064155664437),(148,14765154356),(152,125357211312192),(154,15369691157),(155,67074706038837),(158,95118829191208),(165,106114751782952),(169,127008023134343),(173,139102650605716),(174,56628540227631),(175,563017030140936269),(176,8117490719426792824966),(178,3911007016939516305433),(181,16980385985),(182,12953460776),(183,11879456808),(188,84122707067025),(189,85232664893616318113349650),(191,2150098845719262843409411208265734),(195,68725651234869),(197,2535563674272599466825920662413334),(199,127007485730952),(200,97317987590184),(201,126459139588160),(202,10201391128),(203,126454307004444),(204,15504023716),(205,1040383196808011798),(206,15101173908),(207,123709957603485),(208,986391683225854100),(209,139103322128532),(210,1026943325017047140),(212,139103255052384),(214,8228216244057733791768),(215,139102650818722),(217,139103523487844),(218,123709756670105),(219,11879702568),(220,1013431426019229760),(221,97318524297256),(222,96768164569128),(223,15503909047),(224,563003283292266521),(225,122060220711059),(227,549493036447866899),(228,1135037413527888044),(229,90718635196456),(230,122106120016593409467228223),(231,968374537145335961),(232,100617059360808),(234,68723033874452),(235,14430101657),(236,96218475716648),(238,1040392542656847897),(242,981893583572369541),(244,122106119944513272689139729),(259,1040384846075510839),(261,125358687707222),(262,860288144343277592),(263,127005338427432),(264,1139534415145648214),(266,4612145421877625937973),(267,5839020087),(268,14905532219789083598901),(269,5756068777312087449624),(270,15053034108739421585474),(271,96768030212136),(272,12953264180),(273,127008693690503),(274,100065826603062),(275,127004801294376),(277,262463237633904821090837110809),(278,91270472073256),(279,127005875298344),(281,869284898573287476),(282,125905155432488),(283,144296340689155804304038070802436505927701),(284,100616522227752),(285,96768164659240),(286,7181353014),(287,792724804889280552),(288,12282175621),(289,819750800901324841),(290,106114013265960),(291,8523364120095464931460),(293,774709854475821097),(294,309513422898871268334912380972),(295,8412152194057900466201),(296,1026915284114505781),(298,138546787024920),(299,124807187431476),(300,56628540252207),(301,144296838723706290810476723457673614475268),(302,10847144907794660253702),(303,17613609744134922034277388468646780950),(304,262463238002880242657853120534),(305,73752924623199415415775273),(306,91270472212520),(307,108864805740584),(308,102266460979240),(309,105563384741952),(310,2535541388632694783153534759567392),(311,563003286043729937),(314,1153045214430683343),(315,1139534415145738326),(316,84122438516868),(317,2398355985748178935849),(321,15089914069592599502880),(322,4095636603756207259692),(324,2150098845719558013830939430526982),(326,1040437629076815912),(327,64986884071754269598130216),(328,1040379346839592985),(330,2535563663089924968437507982475284),(331,153521189556928375632842383381),(332,18740379584585983353618453),(333,869298643609600052),(335,87971199107093),(337,127008022667411),(338,1806001728584532012),(341,1679496),(345,391851654649405465),(346,102266259734690),(358,1153045213020946568),(362,126458199605381),(363,801736402056486964),(366,1008892088639037473),(367,4612145421877625995317),(368,30830818381368988665061396),(372,1135024766794563636),(375,15101075549),(378,35737819324438),(379,53332421566486),(383,32989308690452),(386,1099005318040682629),(388,139101174472756),(393,139103322226893),(394,554661822141750711731071623304),(396,139101174251680),(398,1026944425065545828),(399,69823657405496337778532405),(400,1013427576855248936),(401,30240126918697),(411,127008694263961),(412,12282388532),(413,12550823988),(414,12013690932),(417,81922609283096),(425,53332153065504),(426,103365100077108),(427,1098981675118133300),(428,1098981675118002228),(429,1098976176620339252),(438,391835709247488007),(439,8389255239),(440,104465886920854),(445,4611978786491718869033),(446,238718270792998917),(447,33539064520742),(452,14631444613),(453,562985691240636457),(456,134154513129620),(457,391848905400557593),(467,66497672316802844511502468),(470,126457595928741),(475,307041168638452088749129302044),(476,307041168527758110209454997532),(478,7896071240446439505981),(479,144296838723706290810476723457673614516228),(481,463922444504342535),(482,1139514621251829917),(484,106115556941876),(486,17614096554156082120668584334258864148),(490,139100905906228),(493,563003286044237856),(504,17613609726801645568909298694829056021),(505,135254628819094),(506,2535563661880814667870792604524569),(513,30831076779902308186267652),(514,51682885181459),(516,563017027993190445),(521,123709756670112),(522,1026944425064693846),(528,7932987261437885997188),(532,13758922888),(533,6107619350),(534,125357210992681),(540,130857387475110),(545,73752924623179625616556165),(547,134155519369363),(552,1468229558850871302),(555,16979828869),(563,65965089389670053909351535265074847765),(566,120960306020489),(569,118210453250196),(573,76171329655755785660235924),(574,8322375767),(576,15053020595190753755202),(580,932334193106534532),(582,562980193548083225),(588,13758603417),(589,562985691106353184),(591,1098981675117879348),(594,87971199090704),(595,454892702778335252),(596,562985691240636452),(597,138003474841748),(599,127008022667399),(603,8389271631),(612,391843407506776071),(613,2007092),(617,16980549684),(619,1098981675453677620),(623,9076897063189559279668),(626,15089733919008555704326),(634,8523220012051395698710),(642,1153060607929049303),(656,138005085651092),(660,1098976177224319028),(662,623995531359238160629116338228),(663,122060220711062),(667,968374536339898420),(669,1139514621251829812),(672,1801492083522560018),(679,139102583783488),(687,562979093835259945),(691,126458199318614),(694,118208037281844),(697,139102919516317),(723,81922609283100),(730,15436906537),(732,87971198967860),(736,73752887513514847591628852),(742,454893802491289620),(744,15436906723),(748,14429495348),(758,968374535534575763),(761,1040435979809374260),(769,1040379347040919577),(774,68723436593188),(777,16040042558),(779,68725315878991),(780,135802303709236),(781,563017030409134125),(782,119988322814681399993368580),(785,20771398479259925756917312190813782062),(793,269902968640626434001976442908),(800,60477502054422),(804,131407076245678),(816,5756068781163868618805),(834,7382458423),(835,13154541620),(838,12617670708),(852,68726725025851),(857,87971467567240),(864,88859811125191751070040070),(866,140752589643936),(869,292756517445337105),(870,74357461319966529617059902),(872,8214613602077204696530230297436181),(873,123709488152729),(889,1787965337157812228),(890,436871705521209361),(891,1751958533056086060),(892,1823994134176776196),(893,1842008532686258180),(899,968379483134885942),(900,53332421115933),(902,454892702778163205),(908,3318043),(909,3350817),(910,824242854582845526),(914,3252519),(917,1769972931565568044),(919,1783483730447679532),(922,1842030525603495980),(927,51682885427219),(928,76472675441733133644497041),(929,391843405828882440),(935,3252551),(941,1787978535861379090),(942,292766964148019217),(944,32039854998555396720312336),(946,1026940575633997924),(948,3252585),(949,3318109),(951,68725987008559),(952,121509860581509),(953,80273342496875),(971,59927746158624),(978,562979092895604761),(993,1008886589873487968),(1001,67103426624814251550908551),(1014,67077591801911),(1016,1013415480079679516),(1018,4095641094161963606038),(1020,1013416029299212421),(1026,1040449725516931225),(1036,60477300727830),(1038,7084373967159050666048),(1040,262472003526792244406432153644),(1046,127008693756039),(1052,105561505751093),(1063,67077122302031),(1066,1107986124788383891),(1076,2150098844208105591415721020260358),(1092,8389378095),(1095,138553901154345),(1096,8322211907),(1097,4501464972829403914284),(1119,8389378110),(1120,138553766936617),(1121,7895909108658213396501),(1126,34088551882774),(1127,84122774044758),(1130,562979093835128857),(1132,1134995625105686592),(1133,981902929958592674),(1134,106115691282594),(1135,106113140965512),(1136,391851654649405462),(1139,689133215487361088),(1143,127008023134358),(1146,968383332164452484),(1148,8389509182),(1149,1107986125593821337),(1150,423386197420032007),(1151,67076518060087),(1152,68725785501751),(1154,125359358795872),(1155,15101116552),(1160,30240126828564),(1162,35737819283488),(1168,1153060608666992819),(1169,262470492037476332793191841836),(1171,918837137985609860),(1172,139102986625172),(1175,4095636594410358423596),(1176,139103053660188),(1180,13758939272),(1182,135254360342663),(1188,725165861937872960),(1190,6936818032816577216652),(1191,6510305342),(1192,116010759012502),(1197,1071980420332527792),(1201,1040440376714575934),(1202,990895282853224595),(1203,950348592085876873),(1207,127008023093384),(1208,32989040254996),(1212,8389361724),(1214,8389492796),(1216,121508719468666),(1217,35737819299878),(1218,87971467567237),(1226,32989040255012),(1228,67102467358087024095707278),(1229,6752237998240103989380),(1230,8389492828),(1231,35737819324454),(1232,8781663611061588770958),(1233,1153027619291414685),(1235,1040449725516660871),(1236,14647012062339038109700),(1238,262470492037476332793527459884),(1241,1040453574143393942),(1245,292763115857379348),(1246,436884902143983641),(1248,123708817023136),(1249,864776896871931929),(1252,986406527840714899),(1253,1040432130377392215),(1256,30240126844950),(1259,53332488675360),(1260,247727118711201797),(1264,454896551404675113),(1267,1040449724644516002),(1268,118210453250184),(1269,12282208403),(1270,9335151500565344010402),(1271,8523260544995784310824),(1272,720660062952030231),(1273,139102315061401),(1276,170161456337575601869779096912309474443270),(1280,125909249327237),(1281,127008761110663),(1283,139101174251677),(1287,1013430876867526816),(1289,562985690770677785),(1291,936844940499099784),(1294,118210789040275),(1295,869298643609600157),(1298,860288146155643045),(1301,138553902006396),(1302,12684599404),(1307,126459139506230),(1308,68723168157741),(1310,1139548157296091293),(1312,262463237744553761983627837444),(1317,127005875339414),(1319,134155183825043),(1320,1112515566226948150),(1323,139103657705574),(1326,9335178530957926088861),(1327,127008962699430),(1338,454892702778236933),(1341,1008926177124515936),(1342,134155788370125),(1343,262474421489161483201370275844),(1345,15100780677),(1347,127008693616775),(1348,9297978754048064987190),(1349,9298194926832661831741),(1352,15301697639),(1361,563003286044024861),(1364,968371786755506323),(1367,47832917008403),(1368,34088551653395),(1378,3691388975),(1380,7674638256169058181253),(1382,14899929223),(1383,16912310332),(1385,8389484636),(1386,562980193548083220),(1393,15503966423),(1401,15101100168),(1404,876638),(1410,67076719501344),(1411,68723839295520),(1413,108312969494662),(1418,15503909014),(1424,67076719501374),(1436,125358687567913),(1438,118211594346631),(1439,114362968227976),(1440,1648378493358686257),(1449,563017030140698653),(1450,14610298741271156064322),(1451,135255434059942),(1453,563003286043754525),(1460,14765203589),(1462,135254360342735),(1468,391847256133115929),(1472,463906499438460975),(1473,87971467567254),(1474,100616455266367),(1476,262474118076930293647676858374),(1477,563017030878896181),(1486,12839492372788973019164),(1494,10738671751),(1496,87971199090823),(1497,1819512527936544812),(1502,135254360244374),(1510,140752589668512),(1512,391858252256043033),(1513,454896551270432809),(1516,125359358738473),(1519,35737819299862),(1520,35738154885168),(1521,134155184259205),(1522,292766964819140633),(1524,144296838723706290810587421937615168020501),(1525,436878302859436054),(1526,436884899660742676),(1530,15033098307),(1533,135255434215631),(1535,14765236357),(1539,436884901674262557),(1546,6510272579),(1548,12953264263),(1549,15369732244),(1563,3006759),(1564,563003285574262839),(1565,423386197419933718),(1566,3468379737510098706453),(1570,16980304077),(1575,1040435979809603750),(1577,118211258417287),(1578,87971199082632),(1581,981897982155882520),(1582,14430101639),(1586,9003001988959463219348),(1589,1139533865858891804),(1592,563017030140600349),(1593,68725986730013),(1597,563000534513369133),(1602,87971198992517),(1612,436896997308817433),(1614,8486204919017993150497),(1625,53332488675408),(1627,720662262310944901),(1628,68726859505751),(1635,87971199107219),(1636,67102725657544451289251975),(1637,91813382119477),(1639,436884901674221593),(1643,6308716599),(1658,106113677393944),(1660,104465886920839),(1665,36876001070938071840948256),(1667,1035947774888738918),(1673,87971199090711),(1677,123707340300436),(1684,88520954478620),(1685,88520953921552),(1689,1108012517094187174),(1691,6494042131851214160008),(1696,105015642783906),(1703,869294794445946934),(1707,1008906931979452512),(1718,84122774044726),(1728,15369609380),(1740,123615875086315979421130761),(1741,8523220015354763034774),(1748,436871705521192977),(1751,15503843494),(1756,140752992198832),(1776,1107989974220062867),(1791,2150098845719558045365482201071620),(1812,123709823770784),(1813,125356539822121),(1820,126459139850336),(1823,126459139260440),(1825,125354795393052),(1842,16979828883),(1844,127005875118215),(1846,8523265057398753345686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2673120 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ca139c3a512e1 0x17bc4e84233823e 0xa1e335812f17a2 0x2a145c0870ff1) (w 0xa4e62a8175028a 0x1f42154c13b198d 0x1ac52b42ad8002 0x1a2c36642af8a46)) (q (w 0x4941b8837707be 0xac634f822f09ea 0xaf62b4857518b5 0xb0607983330695) (w 0xb162ec86870f85 0x153434785150bd9 0x17441a088db0a96 0x279c29887c3177a))) (q (q (w 0x203c220843b0842 0xb1e2848b3d0d42 0x6aa164c77117fd 0xb2e1ca83a51292) (w 0x4e609f81390015 0x4fe22e82270871 0x2802063c1cb018d 0xd62167c5cf046a)) (q (w 0xb46265851b1302 0x239a162c2c70589 0xeb412542c78126 0x38e411782448497) (w 0x3aa169c8a10c12 0x52c12882b5067e 0x8bc013822d0212 0x2014117895081d7)))) (q (q (q (w 0xcfc13442518292 0x10a20e7c1cf004e 0x32141494269887a 0x2cf402982c48527) (w 0x132c26f42c58a12 0xddc512802685cb 0x45410f42eb86e2 0x8ee08a823a85db)) (q (w 0xbce2f3805d1c71 0x1f0c16982350459 0x228c11781450276 0x2e1416f414585e6) (w 0x8d6451822f10fa 0x8bc34f833911f5 0x9a169c2f31146 0x203c0a28e6d0212))) (q (q (w 0x8d443688a3045e 0x6a445482f305a6 0x4ec42a41458a46 0x51403e80870016) (w 0xbcc451869f045e 0xb7c1fb886c828b 0xddc1ef8339046b 0x6a4454887d06e2)) (q (w 0xb4e451869f0a46 0x228c0a280e717b1 0x18240a242f985e6 0x1f0c1248304828b) (w 0x51445086790682 0x50416982711496 0x8d20a2c2f31146 0x5040a2837507be))))) (q (q (q (q (w 0xbcc451869f10fa 0xbe429181a91152 0x1b0409282c68283 0x1cbc39281458c12) (w 0x28e445286a501aa 0x2284197887d042a 0x148c0d488a900ba 0x8d6179814110b6)) (q (w 0x1a94310882101ed 0xad2124c7350f16 0x60c050841b0296 0xb2c0d887c307be) (w 0x134264811312ca 0xec411a87e5008a 0x1ae44be8555072a 0x2284452880f0492))) (q (q (w 0x3541978a3900ba 0x85443681fd0d4a 0x6a445482f310fa 0x8d60a0885b0a46) (w 0xdbc29581330289 0x1cbc39282350b2e 0x28e402e88a1114a 0x85435280d5065e)) (q (w 0x22a40a0885b10fa 0x51617985230352 0x165c557804d13f1 0x51466b83eb073e) (w 0x1a94452887d065e 0x6a4454814110b6 0x188406541458a46 0x1a943f682a10d52)))) (q (q (q (w 0x1fb4071892e846b 0x9261f386a50812 0x165c3528409125d 0x2c05b8a7a84e3) (w 0x60c15a80a1014a 0x640d881ab030a 0x332421c4019901e 0x60c0e2800b0fa6)) (q (w 0x2864cc8181030a 0x69c1ff84ad124d 0x9405e80a103a6 0x120438d86fb03e2) (w 0x642aa899d0c42 0x103409281331332 0x9c416c8ac500b2 0xeac3f28d290222))) (q (q (w 0x18ec11a8249072a 0x2abc2c485950b2e 0x21b41f388ff0fda 0x17445081450442) (w 0xbcc451814110b6 0x564452887d0d4a 0x6629181a91152 0xbfa050c22f004d)) (q (w 0xbac11640a5873e 0xfa431f88f8816f 0x4462c883c2817b 0x8fa099c0531c71) (w 0x8e4122411b8236 0x14c51541418102 0x7400b800a828b 0x1b142d080178042)))))) (q (q (q (q (q (w 0x8a00ec9c10b8a 0x135a010c07d010e 0x55c29b4023827a 0xf54011407d8472) (w 0x6444a402389a6 0x60e41c88b882af 0x5a0c2c9bb077d 0x13e450740b38166)) (q (w 0x29405a80e0834f 0x126c2d58c7a81c3 0xbc1978237011a 0xbb20d4c2730952) (w 0x36640b441ab827a 0xb3448341b182c6 0x1f1a0e2c0930426 0x83c01341f182ae))) (q (q (w 0x30c382420f836e 0x1401780ff0532 0x44c4f840058462 0x2442061c25313a2) (w 0x39c45040ff84fa 0x39e30386091146 0x8b642982210f79 0x1ae2118c32f0abd)) (q (w 0x1f2211ac6bd0586 0x1cba11bc86f0442 0xea420742498c3a 0xe941fa42718602) (w 0x2fb213ec3e507c2 0x7b41978b81030a 0xa662b78016830b 0x61206bc3ab01ad)))) (q (q (q (w 0x7b44ec8971072e 0x5400d800a830b 0x1444294015803e 0x35a00dc0030fb6) (w 0x77c00d401f83ce 0x26a44e8401b8fb6 0x35e13e837a80a3 0xe4208bc11704f1)) (q (w 0x79e26585090232 0x198213cc0930555 0x22c250846d02c2 0x2c5423a846f00be) (w 0x17e00a843b08b2 0x3e58380fd001d 0x7d406980b301a1 0x540fe83188167))) (q (q (w 0x2cc275801681a3 0x8f2059c16f01a6 0x34e30a86110fda 0xf9c13d804d1bfd) (w 0x50c0ba41618646 0x7d4059416f83e6 0x5c2e880be8167 0x48c04b8c450062)) (q (w 0xdd205fc5090cc2 0x546a082b5067e 0x9ee2d180168247 0xc4c2828275002d) (w 0x6ec69b42758dc6 0x2f8c4f380be8377 0x1a4c28489290a2e 0x281a05fc0150d42))))) (q (q (q (q (w 0x7dc147427d802a 0x4240a58122851f 0xa3e350828f02aa 0xa862c18571002d) (w 0x1cba08dc08b0235 0x26a4161c39f075e 0x122c22981e4858f 0x796164808b0882)) (q (w 0x2cf45b682c90015 0xb2e28486a113d6 0xad2166c3f3002d 0x5446e42b5802a) (w 0xbae00a89a285a7 0xa6a176c0150789 0x5450f429b802a 0xbe600a853a85e7))) (q (q (w 0x122217ec0151335 0x5416b42ff802a 0xc0600a88da85af 0x366a181c0151a81) (w 0x544f64305802a 0xc3600a87408617 0xe9a187c01518c9 0x544b34311802a)) (q (w 0xc5e00a89e68627 0x6ba18cc01514b9 0x5403941af802a 0xc6e00a88f480e7) (w 0x26a0e7c015039d 0x54075409b802a 0x87c5858af2802b 0x82075c00b0116)))) (q (q (q (w 0x237c239821f820e 0x24c4f443258286 0x18c408a865e864f 0x73c0e881230c92) (w 0x1a840eb81430126 0x3604044824a8247 0xb4c20f41cf84d2 0xbb44a682b48497)) (q (w 0x42412541bb8376 0xbfa084c2eb03ee 0xe2c45b424b98ba 0x19cc290426990be) (w 0x71e0e3825a85db 0x96e0fb82f30835 0x7637484f90039 0xbca034c1eb00d1))) (q (q (w 0xbfe27e81a1142e 0x1a944bc86330d75 0x2a0c4f5800a8657 0x4240a582f2867f) (w 0x41c08b410985d6 0x45e1fe8314820f 0x5da0a5c5850619 0x1ba40e24177820e)) (q (w 0x346c10f8292838b 0x4ec01042eb83fe 0x4ee0f180c08043 0x22c20f1c32d11a9) (w 0x22aa179c7d100ba 0x1ef2186c7cb00ba 0x155c0c340c18182 0xac17b8a7e830f))))))) (q (q (q (q (q (q (w 0x1014197812f1932 0x20400542f78b22 0x544005408b8116 0xc56209801682a3) (w 0x164406680c91875 0x33607188688193 0x2652196c58b07b5 0x2e619783490172)) (q (w 0xb821a0c0530f91 0x2e24028406180c2 0x1461b080030e5e 0x2b141a2c04d1711) (w 0xf9c4cf80d3122a 0x1c5a1a5c1ed0726 0x1634466817d1352 0x1ab466b83eb0706))) (q (q (w 0x265401783610006 0xcbc1a480f301f2 0xa360aa828c82fb 0x22da1a6c17d07e9) (w 0x15c3f7434f94ae 0xd4634e8a5080af 0x58213bc27710d5 0x1f6a0b0c2f5024e)) (q (w 0x217a146c7e9051a 0x294124428f851e 0x9de13b889e8493 0x2a00dc01b10a5) (w 0xd4432435d9cca 0xd7e11789ca806b 0x148c1a7806110ca 0x150423f810e86c7)))) (q (q (q (w 0x2d5407b410f8eb6 0xa3c43840f78f0a 0x22fa147c8990fd2 0x29406d88f9050a) (w 0x78c62740db83aa 0x96c45187e5045e 0x78e1fb82d90ede 0xa163088cb91149)) (q (w 0x20e400180ad10b5 0xb3c6ab43658802 0xadc30d83051142 0x1b444518bb3045e) (w 0x100441c82df015a 0x2e2c1d28979093a 0xb3e1c983650d4a 0x5f213ac57704e9))) (q (q (w 0xcbc5f44369873e 0xcbc5c083be86eb 0xdee00088a886f3 0x21da025c04b10c9) (w 0x37c5f043818a9e 0xa5c1b340df8742 0xa5e19783eb0c1a 0xd2214cc5810531)) (q (w 0x2252198c331073a 0xd144cf427784ee 0x16c42c434587ce 0x244059436790d6) (w 0x2b8c62280948167 0x21c402d885e8707 0x15544944385916e 0x280a1c3c5af01de))))) (q (q (q (q (w 0x46c18c800b0d06 0x8bc15381150c5e 0xe2431680a2822b 0x110403c850b00aa) (w 0x2874045809a80f3 0xc442887908b2 0x8fc1f68cca8137 0x26a403382290e5e)) (q (w 0x29d40b481631222 0x1fa464e80f90662 0x228c029827d1156 0xe14197816d02d6) (w 0x28e45b809b10e2 0x794732824b002d 0x5943f48573188a 0x28e04d88b70146))) (q (q (w 0x27441298a5f0349 0x5ae1c381628237 0x16942d1805f002d 0x28e051805f95c6) (w 0x5f61a5839702f9 0x2b8c092858902d5 0x16244b1416b962a 0xf9c4cf831f04a6)) (q (w 0x2be42c48ae2834b 0x142051c0a31166 0xa64095830b05b2 0x36e41988beb14ea) (w 0x9f40b687e31186 0xcbc02988970dca 0x1a4c43588991136 0x8fe051889f06ce)))) (q (q (q (w 0x494047807902c5 0x27ac5ab8115060a 0x1f8c117869f0b0a 0x7b40be816510b2) (w 0x226444d809b047e 0x2a1a03cc0a3113e 0x111c00581158116 0x5943f186931506)) (q (w 0x225444c889b0136 0x28c44f807904ee 0x16240cf805680f3 0x4bc0cd80f911b2) (w 0xd3c1b1837b05c2 0x1d402540a38a46 0xd8c1bd88770146 0x45419f40a38a46))) (q (q (w 0x594025805713d6 0xd8c1bd80a30726 0x148c1a7889108fa 0x1e603c82af0147) (w 0x45648882bf12e1 0x3bc07c815b0fd1 0x217c0d788b682b7 0x17c45b815b022a)) (q (w 0xa343ee417d80f2 0x37c13e886a847f 0x1ac03c81151186 0x6ea146c17d069e) (w 0x27ac0058099023a 0x1e9c0488e6903ea 0xadc0b2875d0fc6 0x21641b383a1053a)))))) (q (q (q (q (q (w 0x1ac04d828d00d6 0x1e60be834f00f2 0x5f403c80a3113d 0x244413f822a80f3) (w 0xd8400188b302b6 0xcbc1be81608133 0x2f4a051c3610006 0x46c57c8cd7076e)) (q (w 0xe0c092858917d6 0xcbc58a8ae3188a 0x46e03c80990646 0x26408d84590349) (w 0x56c08a409980f2 0x24a42d289308237 0x3bc07c811d95c6 0x26604c811b022a))) (q (q (w 0x46e04c81af10bd 0x1f6c01c893d0015 0x3740d785090f3e 0x1bd45f5811d0e0e) (w 0x145a01ccb15024a 0xe41c140dd98d6 0x4760f6816a8073 0x216c0b2831701b9)) (q (w 0xfc349811d10fa 0x376291823d0a12 0x1b5c2d88b9d0b5d 0x3a44de866f0d56) (w 0xb0406c84a70502 0x5a4023817f0666 0x1dac141816502c6 0xe2023c1ed0076)))) (q (q (q (w 0xd4403c811b01ba 0x16c43740398132 0x2fac3f7405b90ba 0x22a42d1800b0162) (w 0x54c5b68125029a 0x142458a803f15c6 0xe601c88b70d3a 0x244444b82290331)) (q (w 0x9f446140998b9a 0x28c035886b0132 0xd3c035889b00f2 0x1ac1b340998072) (w 0x28e04c8039069e 0x292c25583d91479 0x59c00581250882 0x114036858513d6))) (q (q (w 0x1c407780f30df2 0xd3c0f680470076 0x21e444d81650fc6 0x1b2c11187a68077) (w 0x15fc3498a4f0016 0x226c0b287e31506 0x2fec02a404790f2 0x3bc0d1819d0d12)) (q (w 0xec44a869f008e 0x1e404c88590146 0xe601c834f00d6 0x1e401dc0531181) (w 0x3fc3a140398072 0x2902023c12f13a2 0x454095812713b2 0x3e45f581e10662))))) (q (q (q (q (w 0x1f9a036c3610006 0x1b4302886f04fa 0x14c548832f02ba 0x1c60d787da80db) (w 0x1b4029860500b5 0x25c14c405b8072 0x6345f580bf024a 0x8f2036c6a10a12)) (q (w 0xe5c1bc407988fa 0xf9c17a80df0816 0x27641b0800301a6 0x217204cc52303da) (w 0x3994018800b167a 0x1424038858508ae 0xc604c81650c0a 0x2cf4038845706b9))) (q (q (w 0x1424018800300da 0xe402d809900f2 0x16e02988968063 0xc401c80010c0a) (w 0xe841cb83748063 0xcbc5c083610006 0xae41f0837480db 0x1b4207840b132a)) (q (w 0xd8400181ed030a 0x4ca036c32f1702 0x1e62f38071807e 0x228204cc00104ed) (w 0xc403c40a3826a 0x14c0d940318072 0xc601c86050062 0x51203cc03f10f1)))) (q (q (q (w 0xc601880390bce 0x96c04581d1004d 0x2a01cc3f713d6 0x80419480af1592) (w 0x1fa402f87e2815f 0x22cc02f889a8163 0x26a402489d0817f 0xb0c05280510492)) (q (w 0x1c3430540d992e2 0x2fc16180d90ed2 0x25c419781d50136 0x36601886a501aa) (w 0x2c402f810910d5 0xe60b6803881bb 0x17c43580e990b2 0x70406c828f0162))) (q (q (w 0x8fc3f140d98062 0x4262d2827a81ff 0x6040a685a303a5 0x7943d680830166) (w 0xbfc05940838202 0x20c43587a70122 0x2c4087866f0b92 0x94c024816703b6)) (q (w 0x1a43c183df13a2 0x1cbc022804d0256 0x2fc028872b054a 0x28e419780f30382) (w 0x3ec35280d506d2 0x11601880d901de 0x37402f80e90dd5 0x1ad4022828f01fe)))))))) (q (q (q (q (q (q (q (w 0x11601881c10b52 0xd4a028c0a50529 0x1a62c8836f187a 0x1a4065818701e1) (w 0x32e445f815f00a2 0xa1403085910ede 0x1a942d48045182a 0x305404d40458062)) (q (w 0x1142008839015a 0x26a40b140458062 0x1861b0800313b2 0x1eac3f384fd015d) (w 0x14c009c86f0026 0x1cbc03081eb0c0a 0xd8400181c106ea 0xda451c832f02ba))) (q (q (w 0x2594566877280c3 0x15541ca858917fe 0x2b3c57c87eb03ee 0x18444d883915a6) (w 0x28da030c1c10d6a 0xe443540838bce 0x14c72180830596 0xc402280610382)) (q (w 0x1f7c165887880c3 0x7042d48365015a 0x1b4041c4011072 0xc403084011072) (w 0x155c4bc4061808a 0x139437984810586 0x57c17b805101f6 0x16440568405117e)))) (q (q (q (w 0x305442782850ede 0x1462d486a50222 0x116018804500c2 0x18644a832110d5) (w 0x1b6451805f1129 0xbb402a80e5002d 0x1562bc819d1c52 0xfc036409b83f2)) (q (w 0x182056c04500c2 0x11405685e700e2 0x216c0b681e280c3 0x353c5e6407190da) (w 0x872056c0750dd2 0x1e844bc897d0362 0x76c3f882030762 0x27bc6d781b90b7e))) (q (q (w 0x13e4056887110ce 0x22242c4859700e2 0x72038c2e101b6 0x1f72056c0751a9e) (w 0x68202ac7f100aa 0x228400b8621145a 0x228c3f280531b5e 0x743ee40af892a)) (q (w 0x59c0ed80af033e 0x20842c482530092 0xfb420189d11712 0x2de40978a3907d6) (w 0x3e407d80ef042e 0xe442d404980e2 0x15201cc86d0fca 0x3e40248039015a))))) (q (q (q (q (w 0x114018807101de 0xac0e3403980c2 0xa1c12c8a3907d6 0xcbc10b8b79025e) (w 0x179c099402b8d4a 0x14c05681928093 0xe401580490bce 0xae022803100c2)) (q (w 0x229401cc2050039 0xae022802b10e6 0x1142024c16d12b5 0x140c2158525025a) (w 0x73202ac47f0b2a 0x1f7c3f382df0da2 0x100441c8c1b0136 0x25f424e85550d4a))) (q (q (w 0x18607783a512f2 0x1d4c3ba80550ac9 0x18402081d50e6a 0x127407184011072) (w 0x1c61d2897912fa 0x208433686171125 0xf8c16781d50692 0x100441c887d05be)) (q (w 0x25f424e80e30d4a 0x18a056c3a512f2 0x2214114816900ce 0x1e940ef801b05f6) (w 0x63407c8a1302ca 0x20e41c980ad00e2 0xc4022802b0802 0x306c04d8e428037)))) (q (q (q (w 0x25e4031c0ef0aaa 0x2d2038c0f9074a 0x2f402081d50c0a 0xe944bc897d093a) (w 0x7a405987a88083 0x21f419586d10a72 0x10407c80710fca 0x25e44be8105093a)) (q (w 0x6c2008839074a 0x6e018802b008a 0x3bc01f809b1185 0x181403640418036) (w 0x11402088950146 0xaac18a40418036 0x42c714808b09f2 0x1f8c2bc809b03f2))) (q (q (w 0x8f40b2406d807e 0x1e403683a512e2 0xc401580410036 0x9cc165885a80db) (w 0x21f444a81650fca 0xac022806d114a 0x6e020801b0062 0x6c01f860900b5)) (q (w 0x10623382c28057 0x22540b282cb0fc9 0x35c1b2808310fa 0x6fc42e404581a6) (w 0x14c59c86090b6a 0x62c16389e080b7 0x102036c32f06fa 0x22846d4834d06d2)))))) (q (q (q (q (q (w 0x1a9409b806d0026 0x4e51c8323091a 0x14c00986091159 0x2f62009c04500b6) (w 0x4c00d404180a6 0x332009c0310056 0x1d4437402b874a 0x382022c05310ba)) (q (w 0x18c030405b83aa 0x38c0b2849d00b6 0x1141d289791716 0x1162d486a50c12) (w 0x16e30480531101 0xc8c51c83eb07e1 0x16c0228b79008e 0x20e41778ad2808b))) (q (q (w 0x7540154045808a 0x114018402b86da 0x2282022c0130036 0x14406d405b80a6) (w 0xac304805b0ede 0x152015c285008e 0x57c07b80cb0e9e 0x32e42c8805100d2)) (q (w 0xac02086a50ede 0x4c0228bf5050a 0x38fa009c01b0062 0x1f14009805300be) (w 0x70c005401b8026 0x110418085a518ba 0x24a428e856f0532 0x2a015c6930a12)))) (q (q (q (w 0x22c5798a870882 0x8bc1068de08063 0xaac00b40418d3e 0x1e4c2098091031e) (w 0x13e4060813b03b6 0x1f4401880410f7a 0x106009801b00d6 0x26a00eccf50039)) (q (w 0x1efc02087b30216 0x4c3e38031003a 0xe540fb89648083 0x32cc00580b90aaa) (w 0x24bc37c84b7004a 0x23f466b82190f7e 0xcbc61c873f1472 0x18ec09f835f0f7a))) (q (q (w 0x1ecc3b78cb90dbe 0x1a94020859118e2 0x1f442f387cd006e 0x6e009801b00d6) (w 0x6c3e580130329 0x18241a0401b8026 0x1c72009c0130036 0x1a7c04980b70482)) (q (w 0x96009801b845e 0x106451803f1131 0x8544354025804a 0xdc0ab8859038a) (w 0x116009802502b2 0x227a023c09515c5 0x11c0ab8211008a 0x104009802504f2))))) (q (q (q (q (w 0x11540da8016804b 0x24c27c890704f2 0x9400980190026 0x5c410f81748083) (w 0x2b543ee40458026 0x11e00980ef0226 0x62028c29f04e5 0x156009802505d6)) (q (w 0xd3c0ff813900a1 0xb5442f80130a46 0x9400c85230082 0x14602a80130126) (w 0x84c14581390089 0x64020805110e2 0x216200cc013004a 0x91a00dc0130036))) (q (q (w 0x116425782670882 0x4c00d80258126 0x7cc6b681708037 0x15543ed8b690226) (w 0x12c1d2897918e6 0x4c00d852306be 0x6a200dc5e70032 0x14009815901ea)) (q (w 0x56425480f504e6 0xd22002c0190026 0x4c0ac83470012 0x1e9c089814a8013) (w 0x26ca020c01300ae 0x10444f40518a12 0x1b840f7858900a2 0xb6416d82e3081a)))) (q (q (q (w 0x34c0048397068a 0x301c06f8983009a 0x179c00c88cd024a 0xb7c00d83e7065e) (w 0x179c0098159006e 0xf9c103801b07ce 0x2600d85e70032 0xbc00981590119)) (q (w 0x6e1978349068e 0x30ea017c2090d65 0x1f745c481f31a26 0x11c07a876f1472) (w 0x23f4000801310ee 0x164466b8af9065e 0x30640bb40418032 0x1040fe8093008f))) (q (q (w 0x1062f380090026 0x24c05b824105f9 0x1044f788530d3e 0x1292026c0130012) (w 0x2d6c0ed8c19020e 0x5401787db04de 0x642c8805d0126 0x13400980410bce)) (q (w 0xbe0008041006a 0x24009802510d5 0x233c5c14035805e 0x106009802f010e) (w 0x4c02080c3004d 0x1f8a013c03502da 0xbc0fe8027064a 0x646388013006a))))))) (q (q (q (q (q (q (w 0x25a013c6a50bce 0x41c28d82990286 0x1a4c284869d013a 0x24009887710d6) (w 0x4a01ac027005e 0x7f4023404181a2 0x94020889e808f 0xbc0098027006a)) (q (w 0x21ac1288852804f 0x24c00a8858806b 0x9c01a805d004a 0x260098009005e) (w 0x560a181d70599 0x12012c4591272 0x2445b88711166 0xa4c0108044800b))) (q (q (w 0x3bc18840218026 0x15542ae8b69079a 0x4c0ac803704da 0x136c6954027874a) (w 0x60c013858f0b62 0x56401b801f065a 0x840ed80930002 0x41c0b940218026)) (q (w 0x93438c817a804f 0x335c10c884f00ee 0x1451c873f0036 0x32e40098159006e) (w 0x28dc2c886a50dbe 0x1644638818302be 0x1635280010012 0x4e42df851302e1)))) (q (q (q (w 0x9e427c831d03fe 0x24c30282d515e6 0x17400281570032 0x24c02380130012) (w 0x400481450026 0x240108192800b 0x55a00cc01300ba 0x4c002801905d6)) (q (w 0xb5417e80268033 0x2400c80930282 0x40a28013000a 0x17410540058012) (w 0x2400288990026 0x217c10a8870800b 0x660098159006e 0x51402e89f30fcd))) (q (q (w 0x1400480130a12 0x24e200dcc070c0a 0x5c468381030636 0x15cc04981d7196e) (w 0x22dc3f4814303e6 0x240098c070036 0x1cc0d3401b800a 0xfc00481328043)) (q (w 0x28da00dc01b000a 0x4c004802780ba 0x1814135401b8036 0x4c004802f90e2) (w 0x17ac47c401b8036 0x244cf801907ce 0x2400980270036 0x660048013005e))))) (q (q (q (q (w 0x6400283270025 0x5427781228033 0x1400980090d42 0x1fc00940058032) (w 0x14244d3830c8013 0x14303860902b2 0x9a200cc013028e 0x1fa200dc0050c0e)) (q (w 0x9e451885f180e 0xbe04482a30015 0x5c40ff81f3004e 0x181c009814302e6) (w 0x9201ac0050032 0x4c0b780270d3a 0x9a012c0050c0e 0xcc017800b0206))) (q (q (w 0x143038013004a 0x8400d40198032 0x640ff86d3066e 0x314a00cc013006a) (w 0x73c2da40098012 0x25ba00dc0050026 0x54004801b005e 0x2600c80130d42)) (q (w 0x54477867714f9 0x21c42e7869d0286 0x1824303800910de 0x29a004c0050026) (w 0xb24089801702f2 0x311401540198932 0x98c23489e88037 0x19f42d184430a5e)))) (q (q (q (w 0x73c00a80170ce2 0x240fe8143000a 0x142da801303ae 0x5418989388013) (w 0x1a74151845911de 0x2600981430012 0x4c0ac82970149 0x9602e81b28043)) (q (w 0xaa45d889850015 0x4a013c2090226 0x143048009004a 0x4c02e8896804b) (w 0xae00286090012 0x9ac49784b10031 0x8541188021024a 0x16d430380370336))) (q (q (w 0x1f9c3b78cb90b22 0x94179802b18e6 0x182401e801302b2 0x2ec1354019800a) (w 0x1f9c00c8225004e 0x182401282f318e6 0xf42da801302b2 0x741354019800a)) (q (w 0x182401282f30716 0x640ab8159000a 0x16d200ec0130012 0x1d4135803d0176) (w 0x640ab801d044a 0x4c0ac802505e6 0x1600286090012 0x33a004c14905c9)))))) (q (q (q (q (q (w 0x4bc66783e704be 0x30e43df401383da 0xcf4086835a8033 0x2c8400789bc803b) (w 0xc1f381ed0812 0x8ca007c6a506c2 0x3240554021800a 0x9609783610006)) (q (w 0x9200ec0050039 0x22012c5a9050a 0x2600286a10232 0x9e2b187970169) (w 0xae002803f0589 0x1942b6824b0541 0x21aa017c0050a12 0xce00287c50442))) (q (q (w 0xb9c4d085b70cc5 0x11546d7824305e2 0xd632184e7105a 0xd6a01bc00506ad) (w 0x141ac403d800a 0x11600283548083 0x432023c005023d 0x14090404d800a)) (q (w 0x156002833c80a3 0x132a02bc00509a5 0x1419c405b800a 0x17e002833a80bb) (w 0x137a030c0050611 0x1414d4063800a 0x1a6002852880cb 0xbe2035c0050a59)))) (q (q (q (w 0x141dc406d800a 0x1ce002824e80e3 0x16e203bc00505ad 0x1424f4079800a) (w 0x20e00285c080ff 0x17ca043c0050bb1 0x1430c4089800a 0x25e0028128811b)) (q (w 0xd0a04ec0050d19 0x1412a40a3800a 0x29e00282e8814b 0x169a027c005009d) (w 0x1406240ab800a 0x1ee002807a815b 0xf22057c0050231 0x1411040b1800a))) (q (q (w 0x2d600282568167 0x4205bc0050395 0x1409e4011800a 0x8e00280228173) (w 0xb4205dc0050355 0x1403e40bd800a 0x2fe00280c680fb 0x8b2060c005046d)) (q (w 0x1407340c3800a 0x1600281e6818b 0x1e409c8cc70015 0x31e0ff8079975a) (w 0x2a064c05f0569 0x6b2065c087159a 0x13405180cb18ba 0x20a066c01b188a))))) (q (q (q (q (w 0x140a180150d02 0x16029805b015e 0x21c0174015819a 0x1a945a987b3005f) (w 0x560028015014a 0x2a405b84410085 0x2ec0f981fb0272 0x24c13c807902e6)) (q (w 0x225c3048043815e 0x5602980150f8a 0x5443580050f7d 0x49458a8144802b) (w 0x1cc069800f04c2 0x1e602983e703da 0x311402681090195 0x1e603c801b8036))) (q (q (w 0xa24183806f02d1 0x1bdc09589a90e6e 0xaec1cc80290e5e 0x24542058ac501a6) (w 0x7c432402987ce 0xc017801b0fb6 0x1be00a800300f2 0x14c0f680730059)) (q (w 0x97461b8b40805b 0x2c14016800d0b96 0x1ab41bf868519ae 0x253c09582bb00e2) (w 0x9842058ab1158a 0xf9c00789bd0052 0x1bc42c88971136 0x54001807303da)))) (q (q (q (w 0xbc3ee400d80a6 0x23e431d865a801f 0x136430f8621135a 0x1c240428235133a) (w 0x1a94582800f0ac2 0x21cc00d86eb10ee 0x270a007c05310de 0x214c435800f005e)) (q (w 0x360018015001a 0x24ba007c01b1151 0x240447c84bf0c0a 0x2b1415d800f160e) (w 0x22841f3840d0816 0xbc16e400f80a6 0x22544368005001e 0x2a002c00d10b6))) (q (q (w 0x3602d809d00fe 0x1a8403e80a300c5 0x5543e4860900b6 0x2a007c0530012) (w 0x1f4031804d00a2 0x1a8402d800f00e6 0xf2007c05302aa 0x5602d8051016e)) (q (w 0x159a007c00f0009 0x2fc38e80630d3e 0x14c057889700b6 0xa602988970c12) (w 0x74411c806d0019 0x174011830306e2 0x22c0fa8116801b 0x3f44f580770f4e))))))))) (q (q (q (q (q (q (w 0x1a9400f8b050fc6 0x54047800d113e 0x21e401487c500e6 0xd8411e805d001e) (w 0x3602980050022 0x2c026814f00c5 0x16c02e807d002a 0xac44a400f8d42)) (q (w 0x1efa006c005001a 0x21ac004800f00e6 0x14c002800d10da 0x7dc169841a800b) (w 0x34cc71f40098162 0x2c02f82b503b2 0x274020808d016a 0x8405880b9016e))) (q (q (w 0x14c02d80b3008e 0x5b4372841c801b 0x2dc022400f80c2 0x274051800b003f) (w 0x2cc06680a48047 0xae0a98e3e8053 0x2c23d80551391 0xac284805b0146)) (q (w 0x14c35a8509010e 0x36059800d0052 0x16c400b84d9167d 0x32c2c485a50b46) (w 0x5e043808b0636 0x134554818908f5 0x1fbc0f0801700aa 0xa6284801b005e)))) (q (q (q (w 0x2605c816d0011 0x7e0058051003d 0x14006805b0051 0x1f9c0a981968053) (w 0x15405e402b80a6 0xbc01580ab0016 0xae28486a5010e 0x5a004c0090041)) (q (w 0x7844bc8395013a 0x34014802b0ac2 0xaac04a400d800a 0x2f200bc081159a) (w 0x2c02a8021809a 0x2e2848087002e 0x2a00bc09d003d 0x3400d88a90d4a))) (q (q (w 0x3630480c08017 0x14c002840100e6 0x14c0058bd90016 0x20411382448017) (w 0x18bc49080368037 0x1b9400782d30172 0x216a007c06100ae 0x26b4309401f809e)) (q (w 0x5b430f86210cbe 0x1c2426c86b9046a 0x7840428561160a 0x227c00486a50fc6) (w 0x2254039889b10f2 0x10040058033112e 0x1cc0078053000a 0x10040058033112a))))) (q (q (q (q (w 0x2162014c053000a 0x2c0028029009e 0x1400080a4800b 0xa602981308017) (w 0x83c05d80c900ed 0x10c00c402b8126 0xe0200cc0050016 0xc291847d0026)) (q (w 0x1400c802506c2 0x7440db81bc8007 0x2174009c05d00ee 0x18143f387c900a6) (w 0x6602985911546 0x4e009802b10bd 0x174117806b189d 0x2bc00987db0fd2))) (q (q (w 0x164455186b500b6 0xae05b82648027 0x1a7c02e820d06e5 0x4c3e587bd045e) (w 0xac40e40138032 0x21c4117869f06ee 0x1efc429805d0052 0xc002800b0026)) (q (w 0x7441fe83708017 0x179c00081448027 0xa611c8cf88033 0x12c00c82b1069d) (w 0x1400185910a46 0x181430d8d028033 0x1644429885d03da 0x1d82015c0530d4a)))) (q (q (q (w 0x1c2d880fd0aae 0x57c5fa8285160a 0x1a94002859103da 0xc0c05c823a800f) (w 0x1c0c9822f189e 0x2c001802b00ba 0xe0298019000a 0x1e00280010075)) (q (w 0xa005c00110ed 0x9c404f4007800e 0x1644352815f0ede 0x660028bf5050a) (w 0x30e400c80111c55 0x10b200cc053000a 0xc003801900a6 0x148c00780a68007))) (q (q (w 0x44474007800a 0xab42c8812f0336 0x13c02540018166 0xc29180070002) (w 0x24410d4001800a 0x8c03289d7041e 0x1ecc2b08e3f0036 0x9402980b30012)) (q (w 0x1e0018001000a 0x3e200804f0185 0x661ca801b002d 0x1f6c0f0856113ad) (w 0x1c0078009009e 0x1e00080050006 0x1c00184010019 0x4002802500a6)))))) (q (q (q (q (q (w 0x14c0278e2a8003 0x60018001000e 0xe02981b31161 0x1e000837b0009) (w 0x190447087f500b1 0x2284006c12f07ce 0x4436852303e2 0x228a007c053000a)) (q (w 0xf7c4918089020a 0x102c07185630ab6 0x1dc3f283ab12f2 0x21f400a8d570026) (w 0x2284352861b114a 0x1c0088b0700ba 0x14c002800110da 0x1c007885b018a))) (q (q (w 0x4482400f8002 0x158c311402380a6 0x21f4450897912fa 0x14c0028001114a) (w 0x66c34283ed0032 0x8c45181dd0522 0x4bc00780090fca 0x1429181f1000e)) (q (w 0x445086090002 0x3c000801f00a6 0x420a82748003 0x14c4588053112e) (w 0x142918002800b 0x401f88968007 0xfc000400580a6 0x14c02187c8800f)))) (q (q (q (w 0xc3c01a87648013 0x1ec057805b015a 0x181c455805303fe 0x400487c906c2) (w 0x346c42e400980a6 0x43e480af0012 0xcd4497400980a6 0x2f7c2cb82e30be2)) (q (w 0xacc3f6840906d6 0x1a941f3812f1202 0x1600180050012 0x25f2004c0470135) (w 0x2c1c1d58979004e 0xc002885d0022 0x544009400580a6 0x17400a807713d6))) (q (q (w 0xeac0718004801f 0x243f340038006 0xe02980010006 0x4001803910dd) (w 0xfc3e2400380a6 0xc30480430002 0x41b08210800b 0x2f92009c007113e)) (q (w 0xc422387e3077a 0x1814304889900b6 0x4c00180050002 0x5a009c00710d6) (w 0x2264322801b00ca 0x13e430286090092 0x1c00080130006 0x19c17d80a08027))))) (q (q (q (q (w 0x4940088167081a 0x8bc1b983df06ee 0x226400ac05d0d3e 0xc00286050c12) (w 0x1c435801310b2 0x1c009885900ea 0x31c00040058002 0x36bc0c8865e800f)) (q (w 0x1a415e81c90c86 0x1540268097003a 0x1ad402d84f90062 0x1c02982ad1c7e) (w 0xd3a003c0050002 0xdac15985f10c06 0x12c09783e71032 0x3400240138a46))) (q (q (w 0x3b404b400d8006 0x28dc00480311512 0x400986b5001a 0xa004c053000a) (w 0x4c00a834f0c0a 0x3aa006c0050a46 0xf7c17d80970052 0x25e4205840f0aaa)) (q (w 0x4400a800f1516 0xc00086050012 0x2a004c00d0d6a 0x148c2d48099014e) (w 0x15428680208017 0x401c81930062 0x2c02986a50012 0x1c00280010012)))) (w 0x430480028003 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h106 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2673120 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u79 Z811 79),Z1606,(R Z2645 u116 116)⟩,⟨⟨(R u100 Z177 100),Z4087,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1001,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121)⟩,⟨(R Z484 u42 42),Z1193,Z2064,Z3375⟩,⟨(R u79 Z645 79),(R u21 Z1456 21),(R u106 Z2372 106),Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z862 65) 85),Z1656,Z2770⟩,⟨⟨Z290,Z4133,Z290,Z290⟩,(R u21 Z1050 21),(R u101 Z1933 101),(R u121 Z3041 121)⟩,⟨(R u106 Z505 106),(R u120 Z1224 120),(R (R u106 Z2169 106) u108 108),Z3495⟩,⟨Z706,Z1511,(R u79 Z2417 79),Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R u106 (R u100 Z1753 100) 106),(R Z2829 u56 56)⟩,⟨Z366,(R u21 Z1083 21),(R u37 Z1974 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z544 79),(R u121 Z1277 121),(R u37 Z2287 37),Z3603⟩,⟨(R u79 Z762 79),Z1532,(R Z2484 u108 108),Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,Z967,Z1809,(R u120 Z2909 120)⟩,⟨(R u65 Z440 65),(R u21 Z1140 21),(R u100 Z2042 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z586 u28 28) u140 140),Z1341,Z2345,Z3689⟩,⟨Z790,Z1554,(R Z2591 u116 116),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3997,(R u1 Z11 1),(R u1 Z11 1)⟩,Z815,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R u100 Z182 100),Z4091,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1018,(R u101 Z1894 101),(R u121 Z2942 121)⟩,⟨Z491,(R Z1206 u56 56),(R u121 (R u106 Z2093 106) 121),Z3417⟩,⟨(R u79 Z657 79),(R u85 Z1481 85),Z2382,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120)⟩,⟨⟨(R Z297 u69 69),Z4139,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨Z516,(R u120 Z1228 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3505⟩,⟨Z719,Z1515,Z2435,Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,Z928,(R u106 Z1758 106),(R Z2858 u127 127)⟩,⟨Z392,(R u85 Z1105 85),(R u101 Z1987 101),Z3204⟩,⟨Z548,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3611⟩,⟨(R u79 Z767 79),Z1538,Z2488,Z3932⟩⟩,⟨⟨⟨Z146,Z4066,Z146,Z146⟩,Z971,(R u100 Z1848 100),(R u57 Z2925 57)⟩,⟨(R u65 Z449 65),(R u85 Z1157 85),Z2046,(R u120 Z3310 120)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2356 106),Z3701⟩,⟨Z794,(R u63 Z1562 63),(R u52 Z2600 52),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1635,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4099,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1038 u116 116),(R u101 Z1901 101),(R u121 Z2977 121)⟩,⟨Z497,Z1216,(R u121 Z2106 121),Z3424⟩,⟨Z683,(R u85 Z1490 85),(R u63 Z2388 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120)⟩,⟨⟨(R u79 Z334 79),Z4146,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1069 85),Z1958,(R u121 Z3138 121)⟩,⟨Z528,(R u57 Z1242 57),(R Z2219 u108 108),Z3522⟩,⟨Z723,Z1519,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,Z934,(R Z1788 u36 36),(R u120 Z2895 120)⟩,⟨Z404,(R u85 Z1109 85),(R u101 Z1997 101),Z3208⟩,⟨(R u79 Z555 79),Z1331,(R u101 Z2322 101),Z3649⟩,⟨(R u79 Z772 79),Z1542,Z2537,Z3938⟩⟩,⟨⟨⟨Z155,Z4072,Z155,Z155⟩,Z982,(R (R u100 Z1866 100) u108 108),(R u121 Z2930 121)⟩,⟨Z460,(R u85 Z1167 85),(R u100 Z2050 100),Z3319⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1388 u92 92),(R u106 Z2362 106),Z3746⟩,⟨(R Z799 u15 15),Z1580,Z2613,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z836 1) 21),Z1648,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u21 Z1045 21),(R u37 Z1908 37),(R u121 Z2981 121)⟩,⟨(R u106 Z501 106),Z1220,(R (R u106 Z2165 106) u108 108),Z3447⟩,⟨(R Z693 u142 142),Z1503,Z2409,Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,Z920,Z1712,Z2804⟩,⟨⟨(R u79 Z346 79),Z4158,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z539 79),(R u121 Z1265 121),Z2276,Z3546⟩,⟨(R u79 Z757 79),Z1525,Z2476,Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,Z954,(R u100 Z1799 100),(R u120 Z2905 120)⟩,⟨(R u1 Z421 1),Z1129,Z2011,(R u63 Z3231 63)⟩,⟨Z565,(R Z1337 u92 92),Z2333,Z3665⟩,⟨(R u79 Z776 79),Z1546,(R (R Z2566 u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨Z173,Z4083,Z173,Z173⟩,Z989,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2934 121)⟩,⟨Z471,Z1180,(R u120 (R u100 Z2054 100) 120),Z3325⟩,⟨Z618,(R Z1392 u92 92),(R u106 Z2368 106),Z3774⟩,⟨(R u79 Z807 79),(R u79 Z1587 79),(R Z2641 u116 116),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u79 Z812 79),Z1609,Z2646⟩,⟨⟨Z178,Z4088,Z178,Z178⟩,(R u52 Z1008 52),(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨Z486,Z1196,(R u57 Z2076 57),Z3385⟩,⟨(R u79 Z647 79),(R Z1470 u157 157),(R u106 Z2373 106),Z3820⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z868 65) 85),(R Z1657 u92 92),Z2771⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,(R u21 Z1053 21),(R u101 Z1934 101),Z3105⟩,⟨Z506,Z1225,Z2170,Z3500⟩,⟨Z707,Z1512,(R u79 Z2421 79),Z3904⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,Z925,(R u100 Z1754 100),(R u120 Z2838 120)⟩,⟨(R Z375 u136 136),(R u21 Z1085 21),(R Z1983 u167 167),Z3193⟩,⟨(R u79 Z545 79),(R u121 Z1280 121),(R Z2299 u173 173),Z3606⟩,⟨(R u79 Z763 79),Z1533,Z2485,Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,Z968,Z1811,(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u65 Z441 65),(R u21 Z1142 21),(R u120 (R u100 Z2043 100) 120),(R u120 Z3304 120)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1353,Z2349,Z3690⟩,⟨Z791,(R u63 Z1557 63),Z2592,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,Z816,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨⟨(R u100 Z183 100),Z4092,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1027,(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨(R u106 Z492 106),Z1213,(R u121 (R u106 Z2096 106) 121),Z3418⟩,⟨(R Z669 u69 69),(R u85 Z1482 85),Z2383,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,Z894,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120)⟩,⟨⟨(R Z298 u69 69),Z4141,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z520,Z1229,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517⟩,⟨Z720,Z1516,Z2439,Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,Z929,Z1765,(R u120 Z2888 120)⟩,⟨Z400,(R u85 Z1106 85),(R u101 Z1988 101),Z3205⟩,⟨(R u79 Z550 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3612⟩,⟨(R u79 Z768 79),Z1539,(R u57 Z2490 57),Z3933⟩⟩,⟨⟨⟨Z147,Z4069,Z147,Z147⟩,Z972,(R u100 Z1851 100),(R u57 Z2926 57)⟩,⟨(R u65 Z450 65),(R u85 Z1158 85),(R u120 Z2047 120),(R (R Z3313 u124 124) u127 127)⟩,⟨Z596,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2358,Z3703⟩,⟨Z795,(R u63 Z1566 63),(R u52 Z2601 52),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1640,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 Z187 100),Z4100,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1039 u92 92) u116 116),(R u101 (R Z1904 u69 69) 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u106 Z498 106),(R u120 Z1217 120),(R u106 Z2161 106),Z3425⟩,⟨Z684,Z1496,(R u63 Z2390 63),Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R u101 (R u65 Z1698 65) 101),Z2796⟩,⟨⟨(R u79 Z335 79),Z4148,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨Z532,(R u57 Z1245 57),(R Z2220 u108 108),Z3524⟩,⟨(R u79 Z751 79),Z1520,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4050,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,(R u100 Z1796 100),(R u120 Z2899 120)⟩,⟨Z405,(R u85 Z1110 85),(R u101 Z1998 101),Z3209⟩,⟨(R u79 Z556 79),Z1334,Z2325,Z3651⟩,⟨(R u79 Z773 79),Z1543,Z2541,Z3941⟩⟩,⟨⟨⟨Z158,Z4073,Z158,Z158⟩,Z983,(R (R u100 Z1867 100) u116 116),(R u121 Z2931 121)⟩,⟨Z462,(R u85 Z1168 85),(R u120 Z2051 120),Z3321⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1389 u92 92),Z2365,Z3747⟩,⟨(R u79 Z804 79),(R u79 Z1582 79),(R (R Z2620 u59 59) u179 179),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1653 u92 92),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z287,Z4127,Z287,Z287⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z502,(R u120 Z1221 120),(R (R u106 Z2166 106) u108 108),Z3475⟩,⟨(R Z697 u142 142),Z1504,(R u79 Z2412 79),Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u106 (R u100 Z1749 100) 106),Z2806⟩,⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z541,(R u121 Z1268 121),(R u37 Z2278 37),Z3598⟩,⟨(R u79 Z758 79),Z1527,Z2477,Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,Z956,(R u100 Z1800 100),(R u120 (R Z2906 u116 116) 120)⟩,⟨(R Z429 u137 137),(R u21 Z1130 21),Z2020,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z566,(R Z1338 u92 92),Z2339,Z3666⟩,⟨Z777,Z1547,(R Z2588 u116 116),Z3945⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4084,(R u100 Z174 100),(R u100 Z174 100)⟩,Z990,(R u37 Z1874 37),(R u121 Z2935 121)⟩,⟨Z473,Z1182,(R u100 Z2055 100),Z3327⟩,⟨(R (R Z639 u5 5) u15 15),Z1393,Z2369,Z3795⟩,⟨(R u79 Z808 79),(R u79 Z1591 79),(R Z2642 u116 116),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u79 Z813 79),Z1614,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u100 Z180 100),Z4089,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨Z488,Z1199,(R u57 Z2080 57),Z3412⟩,⟨(R u79 Z648 79),(R u85 Z1475 85),(R u106 Z2374 106),Z3821⟩⟩,⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R u85 (R u65 Z873 65) 85),(R Z1658 u92 92),(R Z2776 u56 56)⟩,⟨⟨Z293,Z4135,Z293,Z293⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z512,(R u120 Z1226 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3501⟩,⟨Z714,Z1513,(R u79 Z2426 79),Z3905⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,Z926,(R u106 Z1755 106),(R u120 Z2839 120)⟩,⟨Z386,(R u85 Z1103 85),(R u101 Z1985 101),Z3199⟩,⟨Z546,Z1288,(R u101 Z2304 101),Z3608⟩,⟨(R u79 Z764 79),Z1536,(R Z2486 u108 108),Z3930⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z969,Z1817,(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u65 Z443 65),(R u21 Z1144 21),(R u100 Z2044 100),(R u120 Z3305 120)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2351 u42 42),Z3694⟩,⟨Z792,Z1558,(R Z2593 u116 116),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3999,(R u1 Z16 1),(R u1 Z16 1)⟩,Z817,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2700⟩,⟨⟨Z184,Z4093,Z184,Z184⟩,(R Z1036 u92 92),(R u101 Z1896 101),(R u121 Z2944 121)⟩,⟨(R u106 Z495 106),Z1214,(R u121 (R u106 Z2100 106) 121),Z3420⟩,⟨Z671,(R u85 Z1487 85),(R u63 Z2385 63),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R u1 Z40 1),(R u1 Z40 1)⟩,Z897,(R u37 (R u1 Z1677 1) 37),(R u120 Z2793 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4142,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1064 85),(R u101 Z1940 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z521,Z1235,(R Z2217 u108 108),Z3519⟩,⟨Z721,Z1517,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z930,Z1782,(R u120 Z2893 120)⟩,⟨Z401,(R u85 Z1107 85),(R u101 Z1995 101),Z3206⟩,⟨(R u79 Z551 79),(R (R Z1313 u58 58) u154 154),(R u101 Z2317 101),Z3613⟩,⟨(R u79 Z769 79),Z1540,Z2511,Z3934⟩⟩,⟨⟨⟨Z149,Z4070,Z149,Z149⟩,Z979,(R u100 Z1857 100),(R u57 Z2928 57)⟩,⟨Z455,(R u85 Z1159 85),(R u100 Z2048 100),Z3317⟩,⟨(R Z612 u92 92),Z1384,Z2359,Z3706⟩,⟨Z796,(R u63 Z1571 63),(R u52 Z2604 52),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z829,Z1646,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z258,Z4124,Z258,Z258⟩,(R (R Z1040 u92 92) u116 116),Z1905,(R u121 Z2979 121)⟩,⟨Z499,(R u120 Z1218 120),(R u106 Z2163 106),Z3427⟩,⟨Z690,Z1500,(R u63 Z2394 63),Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,(R u101 (R u65 Z1703 65) 101),Z2797⟩,⟨⟨(R u79 Z343 79),Z4149,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z3158⟩,⟨(R Z533 u15 15),(R u57 Z1248 57),(R Z2221 u108 108),Z3525⟩,⟨(R u79 Z753 79),Z1521,Z2463,Z3920⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4051,(R u65 Z116 65),(R u65 Z116 65)⟩,Z941,(R u100 Z1797 100),(R u120 Z2900 120)⟩,⟨(R u1 Z408 1),(R u85 Z1111 85),(R u101 Z1999 101),Z3210⟩,⟨(R u79 Z557 79),(R Z1335 u92 92),Z2329,Z3661⟩,⟨(R u79 Z774 79),Z1544,Z2548,Z3942⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4074,(R Z164 u36 36),(R Z164 u36 36)⟩,Z985,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2932 121)⟩,⟨Z465,(R u85 Z1169 85),Z2052,Z3322⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1390 u92 92),(R u106 Z2366 106),Z3749⟩,⟨(R u79 Z805 79),Z1584,Z2633,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1654 u92 92),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z288,Z4128,Z288,Z288⟩,(R u21 Z1048 21),(R u37 Z1913 37),(R u121 Z3039 121)⟩,⟨(R u106 Z503 106),Z1222,(R (R u106 Z2167 106) u108 108),Z3488⟩,⟨Z702,Z1506,Z2413,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u100 Z1750 100),(R u63 Z2823 63)⟩,⟨Z353,(R u21 Z1080 21),(R u37 Z1971 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z542,(R u121 Z1271 121),(R u37 Z2281 37),Z3601⟩,⟨(R u79 Z760 79),Z1529,(R Z2482 u108 108),Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,Z959,(R u100 Z1801 100),(R u120 (R Z2907 u116 116) 120)⟩,⟨(R u65 Z434 65),(R u21 Z1131 21),Z2026,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z567,Z1339,Z2343,Z3668⟩,⟨Z788,Z1550,(R Z2589 u116 116),Z3946⟩⟩,⟨⟨⟨Z175,Z4085,Z175,Z175⟩,Z992,(R u37 Z1875 37),(R u121 Z2936 121)⟩,⟨Z476,Z1187,(R u120 (R u100 Z2056 100) 120),Z3328⟩,⟨(R (R Z640 u5 5) u15 15),(R u21 Z1449 21),Z2370,Z3810⟩,⟨(R u79 Z809 79),(R u79 Z1596 79),(R Z2643 u116 116),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3992,(R u1 Z10 1),(R u1 Z10 1)⟩,Z814,(R (R Z1627 u28 28) u160 160),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z181,Z4090,Z181,Z181⟩,Z1016,(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨(R u106 Z489 106),(R Z1205 u56 56),(R Z2086 u42 42),Z3415⟩,⟨(R u79 Z656 79),(R u85 Z1478 85),Z2379,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4018,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R u65 Z875 65) 85),Z1659,(R u120 Z2790 120)⟩,⟨⟨(R Z296 u69 69),Z4136,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨Z515,(R u120 Z1227 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3503⟩,⟨Z718,Z1514,(R Z2429 u127 127),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,Z927,(R u106 Z1756 106),(R u120 Z2842 120)⟩,⟨Z391,(R u85 Z1104 85),(R u101 Z1986 101),Z3200⟩,⟨Z547,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3610⟩,⟨(R u79 Z766 79),Z1537,(R Z2487 u108 108),Z3931⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z970,(R u100 Z1845 100),(R u57 Z2924 57)⟩,⟨(R u65 Z447 65),(R u85 Z1156 85),(R u120 Z2045 120),Z3306⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2354 u42 42),Z3697⟩,⟨Z793,(R u63 Z1560 63),Z2594,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z819,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z185 100),Z4094,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1898 101),(R u121 Z2945 121)⟩,⟨Z496,(R u120 Z1215 120),(R u121 Z2102 121),Z3422⟩,⟨Z674,(R u85 Z1488 85),Z2387,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,Z898,(R u37 (R u1 Z1678 1) 37),(R u120 Z2794 120)⟩,⟨⟨(R u79 Z331 79),Z4143,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1068 85),Z1957,(R u121 Z3137 121)⟩,⟨Z522,(R u57 Z1239 57),(R Z2218 u108 108),Z3521⟩,⟨Z722,Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z932,Z1785,(R u120 Z2894 120)⟩,⟨Z403,(R u85 Z1108 85),(R u101 Z1996 101),Z3207⟩,⟨Z554,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3645⟩,⟨(R u79 Z771 79),Z1541,(R u121 Z2516 121),Z3935⟩⟩,⟨⟨⟨Z152,Z4071,Z152,Z152⟩,Z980,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z459,(R u85 Z1166 85),(R u120 (R u100 Z2049 100) 120),Z3318⟩,⟨(R Z613 u108 108),Z1387,(R u106 Z2361 106),Z3742⟩,⟨Z797,(R Z1574 u15 15),Z2610,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z830,Z1647,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4125,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1907 37),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R u106 Z500 106),Z1219,(R (R u106 Z2164 106) u108 108),Z3445⟩,⟨(R Z692 u142 142),Z1501,(R u63 Z2399 63),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z906,(R u101 (R u65 Z1704 65) 101),Z2799⟩,⟨⟨(R u79 Z344 79),Z4152,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1076,(R u37 Z1961 37),Z3166⟩,⟨(R Z534 u15 15),(R u57 Z1251 57),Z2222,Z3545⟩,⟨(R u79 Z755 79),Z1524,Z2464,Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,Z944,(R u100 Z1798 100),(R u120 Z2901 120)⟩,⟨(R u1 Z415 1),(R u85 Z1112 85),Z2009,(R u63 Z3227 63)⟩,⟨Z558,(R Z1336 u92 92),Z2332,Z3663⟩,⟨(R u79 Z775 79),Z1545,(R u52 Z2554 52),Z3943⟩⟩,⟨⟨⟨Z172,Z4077,Z172,Z172⟩,Z988,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2933 121)⟩,⟨Z470,(R u85 Z1170 85),(R u120 Z2053 120),Z3323⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1391 u92 92),(R u106 Z2367 106),Z3756⟩,⟨(R u79 Z806 79),(R u79 Z1585 79),Z2639,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z849 1) 21),(R Z1655 u92 92),Z2753⟩,⟨⟨Z289,Z4131,Z289,Z289⟩,(R u21 Z1049 21),(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨(R u106 Z504 106),(R u120 Z1223 120),(R u106 Z2168 106),Z3491⟩,⟨Z705,Z1507,(R u79 Z2415 79),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,Z923,(R u106 (R u100 Z1752 100) 106),(R u63 Z2824 63)⟩,⟨Z365,(R u21 Z1081 21),(R u37 Z1972 37),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u79 Z543 79),(R u121 Z1274 121),(R u37 Z2285 37),Z3602⟩,⟨(R u79 Z761 79),Z1530,(R Z2483 u108 108),Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,Z1808,(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u65 Z437 65),(R u21 Z1133 21),(R (R Z2034 u36 36) u56 56),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z570,(R Z1340 u92 92),Z2344,Z3670⟩,⟨Z789,Z1553,(R Z2590 u116 116),Z3947⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4086,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u52 Z993 52),(R u37 Z1879 37),(R u121 Z2937 121)⟩,⟨(R Z481 u42 42),Z1190,(R u120 Z2057 120),Z3352⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1452 21),Z2371,Z3811⟩,⟨(R u79 Z810 79),(R Z1601 u127 127),(R Z2644 u116 116),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
