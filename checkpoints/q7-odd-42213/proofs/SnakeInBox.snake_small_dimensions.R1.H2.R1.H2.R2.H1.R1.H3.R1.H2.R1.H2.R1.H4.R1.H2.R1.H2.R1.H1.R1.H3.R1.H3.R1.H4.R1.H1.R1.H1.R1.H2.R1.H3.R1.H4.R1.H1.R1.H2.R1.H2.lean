import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2518449 : Store4 := (node (node (node (node (node (lf 286725) (lf 68723570860061) (lf 1958123) (lf 10603749406)) (node (lf 7674638256168252850312) (lf 127008023109831) (lf 2023635) (lf 14362894422)) (node (lf 8191210140627843104910) (lf 16175079633) (lf 3350935) (lf 8191210140627843104910)) (node (lf 1053944579064430754) (lf 122610245099679) (lf 3457381) (lf 1053944579064430754))) (node (node (lf 2483200005) (lf 34638307647519) (lf 139104396091597) (lf 1597475)) (node (lf 10537312389) (lf 1695949) (lf 8523833403) (lf 16913031292)) (node (lf 15100813469) (lf 1605780) (lf 3195179) (lf 15100813469)) (node (lf 7449485359) (lf 1859683) (lf 3482023) (lf 7449485359))) (node (node (lf 11208302727) (lf 2105533) (lf 110621361578709332567638062) (lf 983075)) (node (lf 14429642887) (lf 15906480325) (lf 140754468946108) (lf 131956428636256)) (node (lf 3557072901) (lf 16846151899) (lf 3473719) (lf 3557072901)) (node (lf 7583703057) (lf 13208364209916567371814) (lf 3391869) (lf 7583703057))) (node (node (lf 1122437) (lf 1876165) (lf 13577312605488242360368) (lf 983092)) (node (lf 981871590655615122) (lf 8781650092566125265038) (lf 141304359002337) (lf 16107044971)) (node (lf 3288653861) (lf 69825364451415) (lf 3244363) (lf 3288653861)) (node (lf 1387141674136125460) (lf 8121032807) (lf 10469408796) (lf 1387141674136125460)))) (node (node (node (lf 1106053) (lf 68723570745373) (lf 68727060930661) (lf 125354929586206)) (node (lf 10134659219) (lf 13356277897) (lf 1859795) (lf 15302418532)) (node (lf 53328528793629) (lf 5839151123) (lf 3383707) (lf 53328528793629)) (node (lf 4094009381) (lf 140202699579551) (lf 3424615) (lf 4094009381))) (node (node (lf 13221568645) (lf 11732412989545260630046) (lf 8855504637150434525356) (lf 14362632278)) (node (lf 1237015) (lf 1794255) (lf 16980598971) (lf 125358687682646)) (node (lf 1335331) (lf 47834326425623) (lf 3326251) (lf 1335331)) (node (lf 4228243471) (lf 1876069) (lf 3539315) (lf 4228243471))) (node (node (lf 11208417415) (lf 1597507) (lf 132507192058031) (lf 17046683683)) (node (lf 1220745) (lf 1695823) (lf 69827243663455) (lf 126459138850916)) (node (lf 55528894275589) (lf 1126021967331868826) (lf 3178813) (lf 55528894275589)) (node (lf 11879686289) (lf 9076870068535266394310) (lf 3539325) (lf 11879686289))) (node (node (lf 112711552966797) (lf 15369543813) (lf 9445818464107210014928) (lf 1597494)) (node (lf 51131384569883) (lf 53331750395921) (lf 17249067233) (lf 16912449643)) (node (lf 1333122667527847944) (lf 69825364353055) (lf 3539287) (lf 1333122667527847944)) (node (lf 1396149973036711974) (lf 8121098345) (lf 117658213859356) (lf 1396149973036711974)))) (node (node (node (lf 1335431) (lf 16980091067) (lf 68727060930605) (lf 10604183582)) (node (lf 7748434236364146507923) (lf 127557309087940) (lf 17114783959) (lf 1925187)) (node (lf 123705863954589) (lf 1728659) (lf 3277077) (lf 123705863954589)) (node (lf 15906250925) (lf 1843297) (lf 3309933) (lf 15906250925))) (node (node (lf 13221666949) (lf 12819226783) (lf 69826572574823) (lf 15302156388)) (node (lf 30238650327047) (lf 5436448837) (lf 68727732019261) (lf 131955757547606)) (node (lf 811043) (lf 999917328870719638) (lf 3391797) (lf 811043)) (node (lf 16040583343) (lf 13134568226422339960868) (lf 3424633) (lf 16040583343))) (node (node (lf 1122313) (lf 811075) (lf 140203773452463) (lf 1597492)) (node (lf 50029859676187) (lf 6375989319) (lf 1720444884026638398) (lf 138553766936676)) (node (lf 3691372583) (lf 68725718491165) (lf 3227973) (lf 3691372583)) (node (lf 3691421747) (lf 9076870068535266164902) (lf 3441023) (lf 3691421747))) (node (node (lf 87420906365063) (lf 12027664488512300269574) (lf 9445818464106941382832) (lf 15435874358)) (node (lf 720662262378037388) (lf 14027448465) (lf 17248952545) (lf 16107110512)) (node (lf 10994736881380318609442) (lf 123710025195679) (lf 3318163) (lf 10994736881380318609442)) (node (lf 8254906427) (lf 16175145189) (lf 15771861020) (lf 8254906427)))) (node (node (node (lf 873787397950718084) (lf 1564735) (lf 110016824868412175078228012) (lf 1335348)) (node (lf 1243008891726479364) (lf 127557309087880) (lf 8523849851) (lf 16107724912)) (node (lf 10805829777) (lf 1720516) (lf 3408169) (lf 10805829777)) (node (lf 15906349229) (lf 123709957996704) (lf 3375473) (lf 15906349229))) (node (node (lf 4764803079) (lf 140200551768223) (lf 69826572574767) (lf 1335403)) (node (lf 10671546515) (lf 7315497029) (lf 1711436586065559612) (lf 125359358771296)) (node (lf 1859747) (lf 9076798001593970114710) (lf 3522869) (lf 1859747)) (node (lf 3288719377) (lf 1062975421309026468) (lf 3539321) (lf 3288719377))) (node (node (lf 9731907719) (lf 1613893) (lf 9372022478413690945710) (lf 15435874356)) (node (lf 120407060603027) (lf 16040730831) (lf 9445881521099197104318) (lf 131956831289446)) (node (lf 6912532487) (lf 69825498701911) (lf 3162439) (lf 6912532487)) (node (lf 3691405331) (lf 66527500755045) (lf 123154966773776) (lf 3691405331))) (node (node (lf 96217938911367) (lf 13893165191) (lf 811059) (lf 983094)) (node (lf 86441664369572614550798358) (lf 16174948557) (lf 3252619) (lf 17046683768)) (node (lf 1433763) (lf 140202833862863) (lf 3309923) (lf 1433763)) (node (lf 9224227824150620029082) (lf 909419) (lf 10603487262) (lf 9224227824150620029082))))) (node (node (node (node (lf 286727) (lf 33538661785629) (lf 1925347) (lf 13087522846)) (node (lf 7674638256168252833928) (lf 127008023044231) (lf 2023603) (lf 15033172035)) (node (lf 8191210140627843072142) (lf 15101206673) (lf 3391749) (lf 8191210140627843072142)) (node (lf 3288703013) (lf 140202699612319) (lf 3539301) (lf 3288703013))) (node (node (lf 4630683653) (lf 69823216672815) (lf 139104396091565) (lf 1335363)) (node (lf 1286293) (lf 1794253) (lf 8255135803) (lf 17046683715)) (node (lf 15100813469) (lf 1761367) (lf 3244331) (lf 15100813469)) (node (lf 4228243495) (lf 6913040483) (lf 3539313) (lf 4228243495))) (node (node (lf 13355786375) (lf 2105521) (lf 110621361574202983892762670) (lf 1335416)) (node (lf 118208171532435) (lf 13758931085) (lf 139105000063164) (lf 15033368672)) (node (lf 6778429477) (lf 14967070875) (lf 3506487) (lf 6778429477)) (node (lf 11216124826914795126800) (lf 13208337187768711561254) (lf 3416479) (lf 11216124826914795126800))) (node (node (lf 1187977) (lf 1613957) (lf 13577312604388730732592) (lf 16912449588)) (node (lf 981886983818403986) (lf 1712209) (lf 17249067261) (lf 16108052592)) (node (lf 3288653833) (lf 69825364451359) (lf 3293515) (lf 3288653833)) (node (lf 1387137825643986964) (lf 66528037642341) (lf 10469425180) (lf 1387137825643986964)))) (node (node (node (lf 1335429) (lf 11658617006051033448476) (lf 62129722662989) (lf 126454441230366)) (node (lf 10403094675) (lf 14027382921) (lf 1859763) (lf 15435874371)) (node (lf 53328528777233) (lf 6107586579) (lf 3178761) (lf 53328528777233)) (node (lf 7315365933) (lf 140202699514015) (lf 3457383) (lf 7315365933))) (node (node (lf 11074117765) (lf 11732696719070832476190) (lf 9298240007368015970476) (lf 15033172003)) (node (lf 30238650327059) (lf 1794243) (lf 17114816731) (lf 126458199326806)) (node (lf 303139) (lf 12617996332616565440534) (lf 3457327) (lf 303139)) (node (lf 7449600047) (lf 13134568226422340206660) (lf 3252619) (lf 7449600047))) (node (node (lf 13355901063) (lf 565315) (lf 140203907735759) (lf 17046986878)) (node (lf 87970997764232) (lf 5436465223) (lf 1720444884832075870) (lf 15772450916)) (node (lf 94569074278532) (lf 53332555816989) (lf 3277117) (lf 94569074278532)) (node (lf 16174686381) (lf 9076870068535266394278) (lf 3359103) (lf 16174686381))) (node (node (lf 918828891648401540) (lf 1630279) (lf 9445818464107210014896) (lf 14362001462)) (node (lf 33537319477269) (lf 62128917192721) (lf 141304224686305) (lf 16913358972)) (node (lf 1333122667527831560) (lf 105785658228184424664121374) (lf 3211609) (lf 1333122667527831560)) (node (lf 1396149973036711958) (lf 132506789404901) (lf 123155772080156) (lf 1396149973036711958)))) (node (node (node (lf 1597575) (lf 12684992669) (lf 68726792429645) (lf 138549069316126)) (node (lf 1220629) (lf 114362498449544) (lf 16577781975) (lf 1597547)) (node (lf 10805829777) (lf 14698602707) (lf 3277079) (lf 10805829777)) (node (lf 12684992677) (lf 53332690051153) (lf 3211631) (lf 12684992677))) (node (node (lf 13221798021) (lf 17114325167) (lf 62129856897103) (lf 15435874339)) (node (lf 47832447049751) (lf 6241787981) (lf 68726792364093) (lf 14362280022)) (node (lf 1351843) (lf 1108007568553951382) (lf 3424565) (lf 1351843)) (node (lf 16040452239) (lf 1062977070778040516) (lf 3449251) (lf 16040452239))) (node (node (lf 1140924423) (lf 1614019) (lf 9372026984762366017742) (lf 14362001460)) (node (lf 87421711769747) (lf 7449731143) (lf 9445881521099734106334) (lf 139653278580836)) (node (lf 6912598055) (lf 12839366271999406604316) (lf 3260741) (lf 6912598055)) (node (lf 3959857203) (lf 9076870067985174806694) (lf 3539327) (lf 3959857203))) (node (node (lf 113809185431687) (lf 12027736546106338197510) (lf 9445818463007429755056) (lf 876598)) (node (lf 846764701413228692) (lf 132506252353743) (lf 3162371) (lf 138554572243056)) (node (lf 1433773) (lf 123710025162959) (lf 3375457) (lf 1433773)) (node (lf 94905178124558541550665754) (lf 131957033582820) (lf 131951865233436) (lf 94905178124558541550665754)))) (node (node (node (lf 1089541) (lf 34638576148511) (lf 139104396091621) (lf 442403)) (node (lf 10537312403) (lf 127557309071496) (lf 8389615707) (lf 983107)) (node (lf 15100813471) (lf 1720468) (lf 3457321) (lf 15100813471)) (node (lf 15906218125) (lf 140752589668512) (lf 3408241) (lf 15906218125))) (node (node (lf 2617434119) (lf 1564849) (lf 69826438291535) (lf 1925283)) (node (lf 14429642899) (lf 14027432133) (lf 1711436585126035516) (lf 126458870415456)) (node (lf 1351717) (lf 8120967255) (lf 3359031) (lf 1351717)) (node (lf 7583703087) (lf 1062977070777794724) (lf 3187075) (lf 7583703087))) (node (node (lf 9731907719) (lf 1459208065340948484) (lf 1974385) (lf 876596)) (node (lf 102815008776339) (lf 16040845519) (lf 9445881518900173848766) (lf 15436021862)) (node (lf 56628540203047) (lf 53332690001951) (lf 3342663) (lf 56628540203047)) (node (lf 12550824083) (lf 7047274597) (lf 9664659472) (lf 12550824083))) (node (node (lf 113810124955783) (lf 15503909063) (lf 1666398938913718322) (lf 16912449590)) (node (lf 86441664369572614550765582) (lf 14027432081) (lf 3260675) (lf 139654889193596)) (node (lf 1532079) (lf 123710025097375) (lf 3375461) (lf 1532079)) (node (lf 1548349) (lf 876643) (lf 10940039198) (lf 1548349))))) (node (node (node (node (lf 286739) (lf 68723570810925) (lf 2056427) (lf 117658348077086)) (node (lf 1543675923) (lf 8486466157489704943750) (lf 2056419) (lf 15033983072)) (node (lf 8191210140077751713934) (lf 1728595) (lf 3416479) (lf 8191210140077751713934)) (node (lf 4094042157) (lf 140202699579599) (lf 3359079) (lf 4094042157))) (node (node (lf 78582687194285503361908741) (lf 69823216672799) (lf 139104127590605) (lf 1597603)) (node (lf 1220741) (lf 1925325) (lf 17114833147) (lf 17047249022)) (node (lf 1319057) (lf 5839052823) (lf 3260715) (lf 1319057)) (node (lf 3154436111) (lf 106993846205060452603936802) (lf 3359091) (lf 3154436111))) (node (node (lf 10134610055) (lf 2105505) (lf 140203907735783) (lf 16912449571)) (node (lf 118208171532423) (lf 15906480269) (lf 140754468831420) (lf 138553498501216)) (node (lf 6778298373) (lf 14698569883) (lf 3522871) (lf 6778298373)) (node (lf 11879702673) (lf 13208364209916567142438) (lf 3441021) (lf 11879702673))) (node (node (lf 86321394720901) (lf 15369543813) (lf 132507192107217) (lf 17046683700)) (node (lf 33537319477275) (lf 62128917192783) (lf 141304358904033) (lf 983147)) (node (lf 1333122667527847972) (lf 69825364418639) (lf 3342667) (lf 1333122667527847972)) (node (lf 11363464594523139899412) (lf 7584161893) (lf 10469531676) (lf 11363464594523139899412)))) (node (node (node (lf 1597573) (lf 11658900734477227884572) (lf 62129722662957) (lf 15771877406)) (node (lf 12013707411) (lf 15637995657) (lf 1126035161941164210) (lf 15436636262)) (node (lf 10805829789) (lf 1761491) (lf 3490067) (lf 10805829789)) (node (lf 11879686309) (lf 9371954918371161129118) (lf 3539303) (lf 11879686309))) (node (node (lf 13221601413) (lf 12819325087) (lf 9298226494919463764140) (lf 15033720928)) (node (lf 47830836371475) (lf 1925339) (lf 17114816699) (lf 14362173526)) (node (lf 319523) (lf 122609976533143) (lf 3178801) (lf 319523)) (node (lf 91277957943850287122137102) (lf 13134568226422340206628) (lf 3375481) (lf 91277957943850287122137102))) (node (node (lf 13356032135) (lf 581699) (lf 140203907735727) (lf 442420)) (node (lf 17044376608787) (lf 6376005711) (lf 1720444884832075838) (lf 131956697071716)) (node (lf 1026915284114751620) (lf 68725718605853) (lf 3162431) (lf 1026915284114751620)) (node (lf 16174686353) (lf 8781695141208057757862) (lf 3383707) (lf 16174686353))) (node (node (lf 918828892453707908) (lf 56630687948871) (lf 8892402629997261095088) (lf 15033172022)) (node (lf 51131384569877) (lf 15101206735) (lf 17249050865) (lf 17046683755)) (node (lf 385059) (lf 123710025195735) (lf 3178845) (lf 385059)) (node (lf 1396146124410372118) (lf 15638257893) (lf 125354795368476) (lf 1396146124410372118)))) (node (node (node (lf 1335443) (lf 16980091053) (lf 68726792429613) (lf 139648580960286)) (node (lf 29139004465171) (lf 1044949476048404616) (lf 25233924200) (lf 1925315)) (node (lf 1319071) (lf 14430134419) (lf 3490079) (lf 1319071)) (node (lf 11611185293) (lf 12986944728738600452128) (lf 3285391) (lf 11611185293))) (node (node (lf 1105927) (lf 17114325151) (lf 62129856897071) (lf 15436374118)) (node (lf 47832446984199) (lf 7315529805) (lf 1711436586065690716) (lf 138552827412566)) (node (lf 1368227) (lf 1108003719927611542) (lf 3473717) (lf 1368227)) (node (lf 8781505959783715618958) (lf 1062977070778040484) (lf 3473785) (lf 8781505959783715618958))) (node (node (lf 1140924421) (lf 1630403) (lf 8855513644349823500462) (lf 15033172020)) (node (lf 102815008792731) (lf 14027448519) (lf 9445881521099734106302) (lf 15435915366)) (node (lf 3691307015) (lf 1826911) (lf 3293509) (lf 3691307015)) (node (lf 3557187603) (lf 1908841) (lf 9664102416) (lf 3557187603))) (node (node (lf 96217938927759) (lf 14430101703) (lf 1007715) (lf 1925174)) (node (lf 846764701413179532) (lf 123709085573265) (lf 3187075) (lf 139654083887216)) (node (lf 1417379) (lf 140202833862871) (lf 3514795) (lf 1417379)) (node (lf 12819341499) (lf 1925227) (lf 10469965852) (lf 12819341499)))) (node (node (node (lf 1409359877) (lf 69823216705591) (lf 132507057823949) (lf 1335350)) (node (lf 1220755) (lf 647235) (lf 8389615675) (lf 1597560)) (node (lf 10805813393) (lf 14094467220) (lf 3522857) (lf 10805813393)) (node (lf 3288719399) (lf 1153045214564843680) (lf 3441009) (lf 3288719399))) (node (node (lf 4764917767) (lf 2105535) (lf 69826438291503) (lf 16107044899)) (node (lf 10671546503) (lf 15906513101) (lf 140754468946156) (lf 15033262176)) (node (lf 3557138469) (lf 23086235734) (lf 3408183) (lf 3557138469)) (node (lf 3288702993) (lf 1892455) (lf 3219847) (lf 3288702993))) (node (node (lf 1122439) (lf 1679557) (lf 13577312605488510992464) (lf 1925172)) (node (lf 120407194820755) (lf 14966972559) (lf 9408965512754617893054) (lf 138553901154406)) (node (lf 127005338427527) (lf 69825498701903) (lf 3162443) (lf 127005338427527)) (node (lf 102266595197074) (lf 66528037642343) (lf 10469269532) (lf 102266595197074))) (node (node (lf 7674566190327676371080) (lf 14430036103) (lf 2056439) (lf 17046683702)) (node (lf 7010483411371519295630) (lf 132506252353741) (lf 3293443) (lf 7010483411371519295630)) (node (lf 1925295) (lf 140202833862815) (lf 3391845) (lf 1925295)) (node (lf 33539064504349) (lf 1007723) (lf 10603626526) (lf 33539064504349))))) (node (node (node (node (lf 9518817198302440767492) (lf 68723570810909) (lf 1941613) (lf 123155906297886)) (node (lf 82814444134824463330082835) (lf 14027382981) (lf 2056403) (lf 15301640259)) (node (lf 1318945) (lf 6107619411) (lf 3547567) (lf 1318945)) (node (lf 7315267629) (lf 122609976598687) (lf 3408231) (lf 7315267629))) (node (node (lf 11074084997) (lf 69823216607263) (lf 139104127590573) (lf 14362001443)) (node (lf 10537312389) (lf 1695939) (lf 16980599003) (lf 123159664394326)) (node (lf 1843361) (lf 52232641470487) (lf 3309867) (lf 1843361)) (node (lf 7449468967) (lf 15504023779) (lf 3391859) (lf 7449468967))) (node (node (lf 13355835527) (lf 1153025970829394080) (lf 132507192058063) (lf 16912769148)) (node (lf 1237141) (lf 1062963875027648652) (lf 2089087) (lf 139653010145376)) (node (lf 55528894341157) (lf 16846119067) (lf 3391803) (lf 55528894341157)) (node (lf 16174686383) (lf 13208364209366475784230) (lf 3473789) (lf 16174686383))) (node (node (lf 95118293082253) (lf 15369609413) (lf 132507057856689) (lf 548918)) (node (lf 33537051025429) (lf 62128917192781) (lf 17249067249) (lf 1925240)) (node (lf 1333122666856742920) (lf 69825364418591) (lf 3408215) (lf 1333122666856742920)) (node (lf 1387141674136010772) (lf 8121032805) (lf 13087506460) (lf 1387141674136010772)))) (node (node (node (lf 1204359) (lf 12685107357) (lf 68727060930637) (lf 131951999451166)) (node (lf 14161240211) (lf 15637979273) (lf 17114783975) (lf 876611)) (node (lf 10805829789) (lf 1794259) (lf 3178773) (lf 10805829789)) (node (lf 11879686285) (lf 9371950412022486253726) (lf 3178861) (lf 11879686285))) (node (node (lf 11074183301) (lf 17114325179) (lf 1957999) (lf 15301640227)) (node (lf 47832446984211) (lf 1053962173398220994) (lf 2072701) (lf 15772336214)) (node (lf 417827) (lf 1108007568553951430) (lf 3375413) (lf 417827)) (node (lf 16040452263) (lf 13134550210374361710628) (lf 3408249) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 680003) (lf 132507191861423) (lf 548916)) (node (lf 32437673631771) (lf 7449747535) (lf 1720444884831944766) (lf 15301804132)) (node (lf 1368103) (lf 68725987057693) (lf 3277119) (lf 1368103)) (node (lf 1080961229026328720) (lf 9076843046387410583718) (lf 3408255) (lf 1080961229026328720))) (node (node (lf 25840603766799) (lf 56630687883271) (lf 9445818464107209818288) (lf 15301640246)) (node (lf 6936696433977169445004) (lf 16174948559) (lf 17249050849) (lf 17047576702)) (node (lf 483363) (lf 140202833862875) (lf 3211615) (lf 483363)) (node (lf 4228358203) (lf 16175145191) (lf 126454307012636) (lf 4228358203)))) (node (node (node (lf 1597587) (lf 16980091037) (lf 110016824881924623630434348) (lf 426019)) (node (lf 29139004465157) (lf 127556637982856) (lf 2056315) (lf 16107044931)) (node (lf 15100813471) (lf 14698569875) (lf 3375401) (lf 15100813471)) (node (lf 15906218149) (lf 140752589668560) (lf 3342703) (lf 15906218149))) (node (node (lf 1543577607) (lf 140200551866527) (lf 69826572574799) (lf 1925155)) (node (lf 10256777031044682629126) (lf 5436448781) (lf 1711436586065690684) (lf 139652339056726)) (node (lf 1466531) (lf 1108007568553853078) (lf 3506485) (lf 1466531)) (node (lf 1450033) (lf 1044961022799544484) (lf 3506553) (lf 1450033))) (node (node (lf 1188959098322862084) (lf 1728707) (lf 9372026984762365821102) (lf 15301640244)) (node (lf 120407194837147) (lf 14966989007) (lf 9445881521099733975230) (lf 15772467302)) (node (lf 6912663591) (lf 69825498701915) (lf 3342661) (lf 6912663591)) (node (lf 3959873587) (lf 62129454243941) (lf 117657408552976) (lf 3959873587))) (node (node (lf 113810124972175) (lf 15503843527) (lf 1007667) (lf 16107044918)) (node (lf 1302559) (lf 15101206733) (lf 3227907) (lf 16912449656)) (node (lf 1925293) (lf 123710025162911) (lf 3539297) (lf 1925293)) (node (lf 12685107355) (lf 893035) (lf 138548935098396) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 69823216705567) (lf 132507057823917) (lf 548899)) (node (lf 10537312403) (lf 12175328519692063703106) (lf 8523833435) (lf 16912449603)) (node (lf 1319069) (lf 14094467220) (lf 3162411) (lf 1319069)) (node (lf 4228259887) (lf 140752589553824) (lf 3457393) (lf 4228259887))) (node (node (lf 10134560903) (lf 1548465) (lf 110620845065368920025317422) (lf 16107462768)) (node (lf 14429708439) (lf 14027432077) (lf 1153060609606910140) (lf 15772418144)) (node (lf 6778363941) (lf 14967070931) (lf 3424567) (lf 6778363941)) (node (lf 7583703085) (lf 13208364209916567371846) (lf 3375485) (lf 7583703085))) (node (node (lf 9731907717) (lf 15369609413) (lf 13577312605488510992432) (lf 16107044916)) (node (lf 837756402579759250) (lf 16040714383) (lf 141304359002353) (lf 139653412798566)) (node (lf 95668720124038) (lf 69825498701855) (lf 3195211) (lf 95668720124038)) (node (lf 1387141674136125476) (lf 7584161895) (lf 10940022812) (lf 1387141674136125476))) (node (node (lf 7674638247921714299016) (lf 15503777927) (lf 2023651) (lf 14362001475)) (node (lf 8191210140627843104918) (lf 123709085556881) (lf 3326211) (lf 8191210140627843104918)) (node (lf 1925307) (lf 140202699612375) (lf 3424613) (lf 1925307)) (node (lf 68723570860085) (lf 1941739) (lf 10603642910) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf6335833b0cd9 0x133a37fc1fb0985 0x1c0e11287018932 0x8be11782330301) (w 0x15f2382c4e9073d 0xb0c035457d8b86 0x12441c2832e8e0f 0xf0c23c81ec8e13)) (q (w 0x1c362e6853a8e17 0x1702387c35f0e05 0x5440f447118b86 0x13e429181710446) (w 0x1fa389c00709ee 0x1ce157806d00e6 0x1fe240848709a5 0x1c56267847703d5))) (q (q (w 0x12f438bc4870635 0x1c6e0e881ea8e33 0x129425e471d8166 0x1c8624883328e3f) (w 0x17342e54723817e 0x2e405e80188e4b 0xcc424083368e4f 0xcde1b982750663)) (q (w 0x602394c2630639 0x16b2395c22d0462 0x13022e5c5cb0b9a 0x1842396c4a509c6) (w 0x181a397c6c30236 0xe5a398c127022a 0x129426047338602 0x14242d2847a8e6b)))) (q (q (q (w 0x1cde274839a8b4b 0x1182299c5b30a65 0x138c37c473987ba 0x1c34297473b8dee) (w 0x9ec19a473d83d2 0x1d061bb83328e7f 0xc623a1c3810691 0x129425f474584ba)) (q (w 0x1d2613e83308e8f 0x6960d481a503d1 0x7a20d4c25d0641 0xc041cf453b8a76) (w 0x1d360e881e28e97 0x158a3a7c41b0989 0x5c414f85270ae2 0x1d4e13e80188ea3))) (q (q (w 0x14a23aac1fb0981 0x1d32294c1710a02 0x170c2d7473d8e7a 0xc3418d47578a62) (w 0x1cf60e8873c8eb3 0x1c8a3adc479075d 0x43406543898712 0x1d7605185e08e47)) (q (w 0x1d7e14b82bb0531 0x623b0c5c30a61 0xcd234ec6430d3a 0x49c32a476384fa) (w 0x1d4e12a87528ecb 0x13123b3c1270d4d 0x17342c24769880e 0x133a3b6c57b0ed7))))) (q (q (q (q (w 0x149c0b8476f893e 0xc5c06c83488a4f 0x17ec301801881b3 0x2fc06080bb062f) (w 0x1a0439386048c07 0x1712301c6030c52 0x16cc2e245338a66 0x14ce29984b88e4f)) (q (w 0x32a3b8c34f0971 0x42c1ca477380c6 0x1dd6134831c8217 0x14623bbc30d0665) (w 0x15a23bcc5310b86 0x15a62a2832b0a0e 0x77a3bdc261076d 0x14ce103834f0a66))) (q (q (w 0x14fa3bec4a509a5 0x13da29fc5d10b66 0x1dfe00385230b56 0xecc1db81970855) (w 0x14142e084b88f03 0x1e160e881de8f07 0xeca3c3c0d70691 0x7440f44789884a)) (q (w 0x1e360a183ae8f17 0x59227fc50109fd 0x102433b45018286 0x644234478f8cde) (w 0x646234842d08e2 0x1a234c4ad0301 0x14ea256c4f909ee 0xaf421644f78a12)))) (q (q (q (w 0x165a27cc46b08e2 0x141c28e45098a52 0x14ee28385448a3b 0x5c2283c5070a71) (w 0x148c0b845398efe 0x151623a83aa8a47 0x167a2b0c561053d 0xe0c3c3459f8b42)) (q (w 0x15f428c477f8956 0x1e4e23b84ce8f23 0x13ce27a84f3000d 0x11a227ac5a10a35) (w 0x129426a4469880a 0x1e560e881ec8a37 0x7843cbc4770971 0x141628285310b82))) (q (q (w 0x3ca02fc05f00f9 0x102425a453181ae 0x104410284b68b83 0x17e032805e8f33) (w 0x1e6e1db82c10769 0xc723cec2590641 0x11e41d6479f861a 0x11aa3d1c1e30f43)) (q (w 0x132a3d2c471057a 0xc0423747a78862 0x33c06887508f53 0x1eae2d985d081a3) (w 0xcba3d6c373065d 0x38a3d7c31306da 0x84c0c047b1861e 0x16cc2ce420f841e)))))) (q (q (q (q (q (w 0x88c1b087508b3b 0xb3415a8411043a 0x118422f84cd0996 0x17342d985990ba2) (w 0x55c1e285850b12 0x1c0a2c2c4310932 0xbdc1cf45cd86ce 0x15fe2d9857e8ba3)) (q (w 0x162a2c4c7ab0b11 0x16ce1e1858b8b42 0x1eae17983730739 0x16023d9c409096d) (w 0x1c9c2d845818b42 0x1ed606a80f28e4f 0xf3a3dbc41b097d 0x124c1e947b98086))) (q (q (w 0x13fe27f80068f77 0xcc23dec36d0661 0xf9c36647bf86ea 0x7042ed47c187d2) (w 0x1f161ea829a8f87 0xa623e3c3a30781 0x16742d847c984fe 0x16c6218845e8b3b)) (q (w 0x13523e5c3a30785 0xfbc14c47cd88d2 0x8440c047cf8602 0xe9c1e447d1842a) (w 0x1f5621783d28fa7 0xc823e7c27f0f9d 0x12141dc47d784c2 0x8dc26b47d9897a)))) (q (q (q (w 0x136a234c4690302 0x1c1a26cc4d908fa 0x4dc0ee44db805a 0x1166200845883bb) (w 0xa12229c40108a5 0x100422a428584aa 0x57e09a815e88ab 0x10a222bc40108ad)) (q (w 0xffc215442987fe 0x10b61ff842c8857 0x52a0a6c1330299 0xfdc20c414b8266) (w 0x105e1fb84168833 0x9ca138c24d04e1 0xfe42204273849a 0x96e125825a8883))) (q (q (w 0x10fa221c3f90885 0xfec1d2443f87f2 0x17e08e805e874b 0x1612039c01300e5) (w 0x4ac389411d87be 0x13f627e80068b0b 0x92003c4fb000d 0x143404340258a06)) (q (w 0x13ee28f8170810f 0x5c2281c52102e1 0x14ac0d641718a4a 0x7ce2a381f2835b) (w 0xa7a286c55d053d 0x158c14f451f8abe 0xa7e2b2829e8a43 0x11ea1d2c5790749))))) (q (q (q (q (w 0x16a423d45258b4e 0x962e1802488f7 0x14920f9c5c303e5 0x16840d645258b86) (w 0x14562ba8514835b 0x1532043c575010d 0x16ec2ac452b8b76 0x13ee2dd84fa8a8f)) (q (w 0x140a286c5bb0a19 0x16f428f45038b7a 0x15362d585508a3f 0x1a2a8c5950aa5) (w 0x16540b840078b2a 0x154e2b8855482e3 0x148227ec57109f9 0x1a5400c45218ae2))) (q (q (w 0xa9e15380188aab 0x6212bc2570031 0x188400c425384a6 0x157634980188ab3) (w 0x62124c2490031 0xaac00c425584aa 0x157e34480188557 0x622b1c6a10031)) (q (w 0x1a6400c45658d4a 0x15d634080188ae3 0x622bcc6690031 0x1a1400c45958d1a) (w 0x169e32880188b43 0xaba00cc5e70031 0x18941574017802e 0x3600682ae8b53)))) (q (q (q (w 0x16a2009c013055d 0x18ec2aa42af8c76 0x156609485588aab 0x9222aec6390ab9) (w 0x4c41d242498c46 0x157e318855e874b 0x15922b1c6470ac5 0x18fc2b845658c96)) (q (w 0x15d631485748ae3 0x16522bcc61d0af1 0x18b42d045958c6a 0x169e30c85a68b43) (w 0x1ca00cc5df0031 0x50c3d140738012 0x16ae0a183b08b53 0x16ee0a1875b03bd))) (q (q (w 0x95a2dec05d0f9d 0xc6c190831104c6 0x7540e985388b87 0x79c0f081410bcf) (w 0xfc4130829a8c3b 0x15f42dd46218602 0x5c34e45bb8ec2 0x1896373800d0026)) (q (w 0x15fc328c7a103bd 0x12dc2e485c50a0e 0x15fe0a183e50812 0x17342e9853b03d5) (w 0x171605981d1044a 0x17361b783790025 0x19a621481990981 0xc6c19082c1090e))))))) (q (q (q (q (q (q (w 0x89438e46818e32 0x12543ab81e08d0b 0x10c432c468983a2 0xf8c36c468d8cbe) (w 0x19a425e469387b2 0x16762ce84628cd3 0x11d429a85810759 0x50c1f2857f03be)) (q (w 0xbec04146958812 0x1a6612c831e8107 0x15fe2bf84770d29 0x1c441d684750969) (w 0x9ec1e946958afa 0x56429c46a18926 0x129426b46a582a6 0x7240e281808e0f))) (q (q (w 0x10c40ab83c0838b 0xb9c14f47138746 0x121c19a42e585ca 0x1c660ab87c685cf) (w 0x1d6e18a80c30121 0x106629085910831 0x16461f483e50d9d 0x1d1a3d0c4910e0d)) (q (w 0x55c1e147a3880e 0x8941af84d08f9f 0x1f7613c82928fb7 0x7a2384c2750e11) (w 0x5540f647df88ee 0x3400985648fc3 0x8d412347e38dde 0x1f9e21883be8fcb)))) (q (q (q (w 0x87c26747e98746 0xfdc1fc845c8fd7 0x4c41d6862e8fdb 0x9ec2f747ef8256) (w 0x1d2606287488fe3 0x15cc29d87250e29 0x12643d945738aee 0x82e2a4820a8fe7)) (q (w 0xcc2062c0c50ec5 0x6842664549870e 0x138c3a347f5833e 0x1fde08787e48e8f) (w 0x67c0ce87df0fe9 0x1f9627387e48fbf 0x70e0e184fb0a59 0xcba296c0230761))) (q (q (w 0x105a3fcc49304f6 0x13fc2ab4417830e 0x92c011855784b6 0x1ff626f877c8ff7) (w 0x1e823ffc3fb0759 0x67c0f4480189be 0x4b409581669007 0x201e08c87e4900b)) (q (w 0x104c15885450969 0x202601e83c28a8b 0x6860d0819d0f8d 0x2022405c5810b69) (w 0x111423848098076 0x14b60a2852c901b 0x203e33d84ed0ced 0x204634f84ed0d2d))))) (q (q (q (q (w 0x204e1fe83f90995 0x136240ac4750995 0x9ec1e44817888a 0xe861d083ac9033) (w 0x1ffa40dc4070979 0xcc12947ff87ee 0x207601081668067 0xcc2019c1330065)) (q (w 0x2a440fc26b06aa 0x208e25084cc9043 0x1352412c01704a9 0x4c2ba4827845e) (w 0x20a63578017001a 0x162638c858909a1 0x1f3207dc51501f5 0x139c0e581c7045e))) (q (q (w 0x20ae24383188f9b 0x55c1d7879102cd 0x46412347918746 0x1c6416983c2905b) (w 0x20be0ab83a307b6 0x1f341f784450f49 0xc72418c4e7088a 0xc343fc483384ba)) (q (w 0xbbc17c86248ff3 0x20de25484be906b 0xf2a019c0130065 0x14ec2c64839890a) (w 0xd741ab85209077 0xd7627b851686af 0x13de37780170fc5 0x118a290c0930eb1)))) (q (q (q (w 0x71c0c047e38812 0xa0c19a41cb8396 0x9d413e8824907b 0x5c0098570904b) (w 0x9ec198483f8dc6 0xa6401482909083 0x21160d884549087 0x132a423c31504ad)) (q (w 0x142422048498932 0xb2c1df444182b6 0xdfc1974509859e 0x21361ec84949097) (w 0xe720a6c2610299 0x106c25e484f85da 0x123c22287cc90a3 0x1d0605f874090a7))) (q (q (w 0x11ca3dcc0410f71 0x1f542684855883a 0x12643c185ce8fab 0x1e0e1a782070e02) (w 0x95a42bc4e30a35 0x10c4268485980ba 0x536131814c90b7 0xc8242ec3a70769)) (q (w 0x85c396485f829a 0x218e186831890c3 0xeb2432c2610631 0x7a2433c3a307ae) (w 0x16b2434c12d025e 0x98c18c486b8e1a 0x13640d9810290db 0x21c6131832090df)))))) (q (q (q (q (q (w 0x21ce24a880b0755 0x21d6128824b07c6 0x21d243bc3030731 0xcec33f48798812) (w 0x21f613b83c890f7 0x134a43fc3e7075d 0xe22440c48f088a 0xb8c1cc4389861a)) (q (w 0x221624988189107 0xa619080290195 0x221e00b800d0491 0xcd2444c2610639) (w 0x50c43f488b8926 0x125243fc2510496 0x1264292888d8b5e 0x22460cb814a911f))) (q (q (w 0x18843bd83b300c2 0x1a2c34383a704c2 0xfa41f083e70d2e 0x124c39f462187aa) (w 0x224e10b84c08e7f 0x225627888790d2d 0x225e225838b09b1 0x109c2528215097d)) (q (w 0x21c605288709133 0x29419082630491 0x125c2d2489b8492 0x160a44ec251049e) (w 0x44c3b9489f8a0e 0x22860a181de8ee7 0x228e045808f0635 0x226a452c52f03c1)))) (q (q (q (w 0x12c199489b9146 0x14542a148a3865e 0xeae25883aa8a2b 0x4a453c2db08ad) (w 0x12419a48a985ae 0xb8c1aa83969157 0x134c42284d6915b 0x211613083b289af)) (q (w 0xc82457c1d103c1 0x9843cf48b18126 0x22d61c380129167 0x38a45bc30d0e89) (w 0xc6a1a3c4a9068e 0x22d407048b98146 0x9f445b83310686 0x91406540e1801e))) (q (q (w 0x30445c80e0848b 0x81c0f040e1861a 0x38634880e0916b 0x226a45dc4870981) (w 0xd1418d40e181c2 0x1a6c070887a868b 0xd0c08d839a81c3 0x13040fb80e301be)) (q (w 0xd1c070868309de 0x22a206fc89b001e 0x12f41cf839b0582 0x7de02e80ca8237) (w 0xc8424384ef0235 0x48405183450636 0x1a0c06f889b0d22 0x14540f540df81c2))))) (q (q (q (q (w 0x49c1cd40f981f2 0x24c444411b89de 0xd1e1bb8748868b 0x1d842d786210929) (w 0x17940e8820703c2 0x145604980a30c9e 0x1c141cd82f70b99 0x193c2e286a309d2)) (q (w 0x30405e867f0c02 0x49c34885150196 0xbdc1cc451580ba 0x37c28a869e8c43) (w 0x226c34d80e10d06 0xc3443240df8cce 0x1dac2d6849481c3 0x226e186873e8a2b))) (q (q (w 0x20da443c013110d 0x1a4444348378836 0x221e18888888d23 0x1362454c37b0731) (w 0x223a45ec2d705b2 0xe62447c251049e 0x1a1245fc2ed024e 0x19fc2b4c0b30ad2)) (q (w 0xde41b986010d46 0x93445f835506f6 0x15a245fc64f049e 0x3f22b4c24f049a) (w 0x2f41498047047a 0x2741cf824900ba 0x6a417b825d014a 0x37c08b83710d22)))) (q (q (q (w 0x1742460c667117e 0xdbc34884e9024e 0x230430085690d46 0xd5433388bf0c9e) (w 0xdb445b86908ad3 0x199c45f85690cfe 0xc6424384bc8ad3 0x179215dc2bb057a)) (q (w 0x14bc0f082070146 0x125c18d85a50126 0x944127830f0692 0xbf444a83969183) (w 0x1a2244ac8790d2e 0xbdc3e2c05d0f8a 0x28c12b85e5040e 0xc841888093014a))) (q (q (w 0x225434382670e8a 0x15a431188c10d22 0x199c32781d1117e 0x46c34f45e581be) (w 0xa4a2b4c5690bca 0x45c1c745e580c2 0xe3e2b4869a822f 0x11aa2b4c3150e7d)) (q (w 0xa6244ac47305b2 0x2ec12448bf84ee 0x51c22048c18182 0xebc24e87cb077e) (w 0x16b42be85250ed6 0xf6424a888f0b5e 0x187c127829d049a 0x21e4128824b0d1e)))))))) (q (q (q (q (q (q (q (w 0x51e33381d10d36 0x1c22125c0a50ee9 0x1d8c124424f861a 0x1d64052809d1182) (w 0x51c3434249861a 0x124c18c868b04c2 0x1a7c327830d0492 0x1a6c1c7868310f6)) (q (w 0xe3c19d8682828f 0x15f443f42498d36 0x2a40f6429d8d36 0x1a6a1dfc14f0e7e) (w 0x12241df444190fe 0xf5413d83c907a2 0x19fc249866703a2 0x14f434d84950492))) (q (q (w 0x1d0c30043bf8b5e 0x1a8c34887db0626 0xefc2178445088e 0xe3c34180df0842) (w 0xa742e782490cfe 0x744220857b113a 0x1a6a06fc667028e 0x2134345438f90ea)) (q (w 0x16bc1c7869701be 0x37e34d8407053a 0x12f4049889d1149 0x13140fd830d0636) (w 0x51c257845b1022 0x199c0e882490cfe 0x1484344429d81be 0x1a6c124867f03f6)))) (q (q (q (w 0x16b444e84c30cce 0x51c0e8869b092a 0xa7434b83e30cce 0x1a1c327869b01be) (w 0x924070867e81bf 0xc4c19940df81be 0xedc44883b2828f 0xc8214ec4890493)) (q (w 0xe3e18c829d014a 0x118a1dfc09d110d 0x1c7a220c4c3080e 0xdd426944e189c2) (w 0x94412687e68a43 0x6560ca814a849b 0x211a06dc0db03f1 0x124c19883330506))) (q (q (w 0x173e24783c883f3 0x180610e82230ea1 0x5361d981930299 0x187e17682f70025) (w 0x12f40cc81f50301 0x3441f41f58982 0x179c0f046678dc6 0x1244189884a8bcf)) (q (w 0x1a2e05e87228d0f 0x1264347c2070ee1 0x2d605a87e08d23 0x115234fc52709fa) (w 0x9ca0d9c1b305be 0x1742ac42738596 0xb7e21883c08597 0x115627a85b50929))))) (q (q (q (q (w 0x1922351c30108d9 0x1f2c31947438932 0x1d8e096826b04f6 0x15623b8c86b0929) (w 0x1dd60068013002e 0x1f6e222848f0a35 0x15623f0c4070dfd 0xe9c40c47e7862a)) (q (w 0x206629f84cc9023 0xb7e098812d05bd 0x4a41fc53b03d9 0x202c3f7484785b6) (w 0x111427c480b892a 0x81c2ee484b89ce 0x24c05181e5109b 0x79630b812b025e))) (q (q (w 0xebc1d6841304b5 0x21d6098812b0002 0x154443a83e70c81 0x81c0f180990a22) (w 0x4ac0028001025e 0x77c3b0857d0c2e 0x4ac09788890c5e 0x7963b081e50c2e)) (q (w 0x4bc0988525060a 0x107c27388268a23 0x111413083a70766 0x18cc317863d091e) (w 0x19041f083e707d2 0x192424b86370252 0x8aa292c3d50932 0x14ac43481ed0166)))) (q (q (q (w 0x14ec04c850f0c36 0x77c10384950b72 0x4097812d03c6 0x5bc0b6812b000a) (w 0x190429284990c2e 0x18ba000c7610a22 0x16130863d07c6 0x32a0b6c3e90929)) (q (w 0x107c0a580a5004e 0xe9c130877b0766 0xf841f386330c5e 0x5b431e849507aa) (w 0x2a42fc81150c82 0x4b430d81ed0166 0x42d7853d025e 0x5be19d862a8003))) (q (q (w 0x8ae2dc850703bd 0x10a2288c1fb0ed1 0x77a214c2c50336 0x24c3ce45258eaa) (w 0x15463b0888c8a57 0xaec1bd83710ee9 0x5bc31b839f0736 0x19040008645022a)) (q (w 0x4b40f680b30bf2 0x13bc0b74755825e 0x1d5432080010c8a 0x13ac002832082df) (w 0x191424a833b0c56 0xc6a002c6410002 0x24c0fd80051176 0x1d842d6874d03be)))))) (q (q (q (q (q (w 0x4bc0b7853d0e1a 0x185c00086450256 0x1616b839e8003 0x18ca000c0010c35) (w 0x1dd20b7c62f07b2 0x18414b47558c6e 0x2ec2b4476984ca 0x1d7c18988468ad3)) (q (w 0x3043dc873f0662 0xf243b485690ab2 0x18dc24983a704f6 0xb7a3bac0010c4e) (w 0x1a1c2d686490ed6 0x1d7c16b8013092a 0x9f402e83310532 0x431386370182))) (q (q (w 0x19043ba863307ba 0xf7428a82de8f3b 0x145432042df8c82 0x1da43f38334904f) (w 0x4b441383c304d6 0x1e7432083dd0262 0x18cc16f86490922 0x1f9e00086270eea)) (q (w 0x1da42a0826b0b65 0x2ec30d855903da 0xf743ce87e70152 0x4bc09687750c66) (w 0x190400086270262 0x16e428e88048b67 0x1d7c3b4c49500a2 0x1a1c3be83850eaa)))) (q (q (q (w 0x4b43e38763085e 0x19042d9862f07c6 0x189c16f86490922 0x7ec3d147638002) (w 0x141c2be81df0fde 0x19243b1858d0b0e 0x185c095812f05be 0x19042d9862f07c6)) (q (w 0x4b402881668ec7 0x7b430d479d8256 0x1e8e097812d0152 0xcc418982d70ea9) (w 0xa643af87a30e7e 0x9ec29d851d0f3a 0xb2a3cec0010c4e 0xebc12c829700c2))) (q (q (w 0x9ec2b4879d0b06 0x18bc1f187630c66 0x189c098812b0b66 0xb2e31e86410002) (w 0x11ac23982d908b1 0xf9c3ba862e8b67 0x1dc432047638c82 0x4543b480ca8eeb)) (q (w 0x19242fcc2250bf2 0x1dd443482190fb6 0x15440f147698c82 0x1d8c3b480930aa3) (w 0xb2c30b812b025e 0x15423b4c6410c36 0x190430b812b025e 0x1d5421087468aa3))))) (q (q (q (q (w 0x1134225837f0fa2 0x18dc094851b0f42 0x17e2210c0010c4e 0x1082225c64107c2) (w 0x86422586490922 0x154404980010c4e 0x1e2a210c64107c2 0x18cc1f084210ee2)) (q (w 0x1904096861b0ed2 0x1ca2165c2cb0c2e 0x43138421861a 0x4bc3b081e30126) (w 0x156429e812b0c2e 0x112e06080bb0f46 0xb2e00086270596 0x189a28dc80b0c81))) (q (q (w 0x1e8c2a8c0011136 0x189c22585508ab3 0x141c292444b8002 0x185c095812f0b72) (w 0xb2c1ea8495094a 0x18cc16f86490c82 0x9c216fc63d0896 0xf042c782d30a8e)) (q (w 0xebc15c84170786 0x18bc28d863302ca 0x15f43b583f107de 0x16e42d785ad0a3a) (w 0x4ac001812d092a 0xf5432080010262 0x191416f845b0596 0x226c444816e8007)))) (q (q (q (w 0x12543d1830d0146 0x5be32080010c4e 0x14cc29e85af0bba 0x185c095812f03ca) (w 0x9c60008627061a 0x16b40ef816f1099 0xf1c2c6876b0a0e 0x4b43d1833504d6)) (q (w 0x189c098812b025e 0x7920b7c6170002 0x7960008627061a 0x10bc1ea87cd0f49) (w 0x9ac0b787550786 0x1c24390833506fe 0x18dc094812d0922 0x4313830d0262))) (q (q (w 0x156431987a30b0e 0x1d0c00181e50a7a 0x1d52094c00304e2 0xe6c1cf836d05fa) (w 0x18ac00086270f56 0x4a431581270252 0x18cc1ee84948003 0x79429e85af0ab2)) (q (w 0x190400180010c7a 0xf843b186328003 0x912001c64107aa 0x2014028853b0f46) (w 0x141c0f180930a3a 0x190400084950b72 0xc0958617025e 0xe12883a48003))))))) (q (q (q (q (q (q (w 0x1f6a094c4e31131 0xf643e5412b89be 0x4be0e68806825b 0x1fa2098c3df0e25) (w 0xfdc20c416f87ae 0x916247883083cb 0x1e42128c3db0b11 0x11fc1e8427187b6)) (q (w 0xf6c38c42cb879a 0x916152824485a7 0x1b22152c2b30a89 0x1e3216fc3e107ce) (w 0x5c01943a58746 0xf1e21480f48067 0x7bc04288090a71 0x5940f181df033e))) (q (q (w 0x1474283878b03da 0x40ab81d10a76 0x5940c281de833f 0x74428e8507033e) (w 0xd740b2419f82ae 0x55c1ed81a10356 0x21427e41a185a6 0xebc0f680231012)) (q (w 0x1d842be870d03c6 0x37c0e885190a2e 0x55c1ed81430746 0x740f1435d8002) (w 0x37c0e88507033e 0x7c15c825a833f 0x67c2c183af075a 0x149c2a9835d02ce)))) (q (q (q (w 0x6841d1815707b6 0xb4c1fc814303a2 0xc2c23d41a18002 0x153412d430b8946) (w 0xd7615c825b8ac2 0x6841ae830b0aad 0xebc1d682b9030e 0x20bc06f819f0b06)) (q (w 0xe40b282d307f2 0x55c1ed83c302ce 0x78a01cc0010746 0x227c1d741498292) (w 0xb4c35d418783c6 0x48c1cf42d38cda 0xdaa185c4f10602 0x38a1aec51f0ade))) (q (q (w 0x38e0818105021a 0x41605781d903d9 0x16a2002c0050735 0x10c198436b8afa) (w 0x172c24a403f807e 0x1d421e6c7030087 0xebc1d682b9081a 0x9ec3d743af8002)) (q (w 0xd8426543d18926 0xd943a843d7893e 0x3421b0c00106c2 0x408e40d18002) (w 0x105e000861c823b 0x13ca20cc0010d49 0x400344298002 0x112e00084fe800f))))) (q (q (q (q (w 0x13f223dc0010959 0x4293449f8002 0x12b600085288947 0x13ea279c0010a45) (w 0x428144fb8002 0x5c6000817089fb 0x70a27fc0010ea1 0x43fd41c38002)) (q (w 0x146e00086008a07 0x1a7a28fc0010bcd 0x98c14b40018002 0x14961f688108a47) (w 0x11b2293c1430d51 0x142a0c6c197031a 0x4c2d0450b8852 0x14a635f8017001a))) (q (q (w 0x10f411188190f15 0x50c0f1453982b6 0x66c0cc80f48a8b 0x23e04787b08333) (w 0xd4e286856d06a5 0x10dc26582cd08b9 0x16d42cf85ad0e4a 0x98e13185e4859b)) (q (w 0x100c1ff83ed1089 0x151e1f386cb0a1b 0x7aa2a6c3eb0795 0x55c3c545518ee2) (w 0x100c1ff88448aa7 0x5aa2acc3f10aaf 0xfc41d9456188aa 0x15be13083b88adb)))) (q (q (q (w 0x5922c4c40307fe 0xf7c33a815708aa 0x101425e44558dce 0x4ec22a458f87fe) (w 0x156437181b70b12 0x104427f44558d96 0x49418187048ab3 0x73e0be8177039e)) (q (w 0x1afc0e781270e95 0x135424886af0676 0x1014200823b0dce 0x55c0b441cf8486) (w 0x8740c581a082d3 0x1d840e8855303be 0xeb428b876b0e1a 0xe8c0a185190afa))) (q (q (w 0xc0e0b2818b87b6 0x19d228bc18b0ce9 0x50c28b816502ae 0x73c37783db036e) (w 0x1b9a0e7c65d08aa 0x155c36544558676 0x5ac3bc81de8a2f 0x13522abc14303a2)) (q (w 0x126425a45cb891e 0x179e24788568bbb 0x3c025804701c5 0x2e44388254801f) (w 0x1d3402880930196 0x16e428e850702d6 0x151c3658143092a 0x197437386750a1a)))))) (q (q (q (q (q (w 0x1b5c0db863b022a 0x1714375404b839e 0x172c26286750dde 0x10042028243047e) (w 0x73c36b823b07fe 0x1abc025860d0cba 0x12e0e786d704f6 0x12a007c00f0c19)) (q (w 0x12e0e786d704fe 0x24c1e984810635 0x50c0b2874d029e 0x16e4365851d0a0e) (w 0x19d42a384950a1a 0x100c200865d0dce 0x12c0e786d7036e 0x126024815e8097))) (q (q (w 0xc6018808b04a9 0x14ec392879303d1 0x145a071c5b90b5a 0x1244290416b87b2) (w 0xc0a0e7c401080a 0x9561ed81570286 0x15a181c33b0d5d 0x2fc19840578a16)) (q (w 0x143607184948a17 0x22aa071c15701c5 0x1db40d04517809a 0x8140ff814310ce) (w 0x12da290c4090afe 0x4ec0f345478932 0x18060b083c08bf3 0x77a30bc02f0295)))) (q (q (q (w 0x9bc096461b83a6 0x55423d412d82b2 0x13bc2c7426f89e6 0x187624c87a68b1f) (w 0x103c25a82b308b9 0x16d42cf85af0e22 0xddc381860c8567 0x1f5c36544b586aa)) (q (w 0x1a240ef80930286 0x74424a85b90a0e 0x189e33a865d0dce 0x136c2aa80590d15) (w 0x3cc07a80d3005a 0x17c40bb80a30642 0x183431381fb040e 0x163c37581270b8a))) (q (q (w 0x1832016c6750cba 0x2a405f81eb044a 0xe6414580ca80b3 0x49c37386890126) (w 0x894007428b8662 0x155436b85530432 0x18ec050809b03f2 0x16419882ad02fe)) (q (w 0xa241dd400f83a2 0x4ec0a186cb051a 0x1b5a0bfc33107fe 0x5fc0b381571082) (w 0x147400780cb00a2 0x16e429d81d100b2 0x17c4373865d092a 0x12d402c828b040e))))) (q (q (q (q (w 0x19d40e8802d0d5e 0x16e42d6853b0e4a 0x49c2c786eb092a 0x3e37386bf0cba) (w 0x86411a871d0c19 0x55c05981ec805b 0x172c1be86d70c1a 0x1004202802d09b2)) (q (w 0xb633a81d109d2 0x16b40b687a90dc5 0xffc200802d0e1a 0x197427486e70096) (w 0xb600786ef0d7e 0xb435784e9039d 0x3e35f800f0dde 0x10041f486a30dc5))) (q (q (w 0x1afc373804b07fe 0xf02007c00f07aa 0x10c43d3802d88ea 0x10a428780988097) (w 0x5fe22a800e8133 0x137436b832d07a5 0x7b437781570922 0x1014054804900b2)) (q (w 0x19d4201817d0802 0x55c35086d680b3 0x5f62018401029e 0x50c1d1819f02cd) (w 0x73e44486cb033f 0x52c0a185890d95 0x5dc04980a50e9a 0x141c3b581cf0cba)))) (q (q (q (w 0x16e42d6817d0a3a 0x1cfc36b84950cea 0xc34373865d07ea 0x1620bbc17f0d5e) (w 0x19d405481eb0432 0x5dc33a81d10ee2 0x1b9c32e817f0d5e 0x1b9c181800e80b3)) (q (w 0xf540b586d7110a 0x100420186e700b2 0x16622e86e0801f 0x5ae10681710a95) (w 0xa420bbc4eb0e95 0x20720bec3ef0602 0xfec2d2417f803a 0x6e427941cf87fa))) (q (q (w 0xa2e25087ea841b 0xa360e8813d0b09 0x133a156c071009d 0x592181c4a103de) (w 0xe9c2e7432d830a 0x16921bec3eb088a 0x6f410640038006 0x67402b8166841b)) (q (w 0x37c23d84f3041a 0x6760ff861a80af 0x37c20c805702c9 0x7a40f885a480af) (w 0x7ec2fc87d8841b 0x6521fac41b0e9e 0x1b1a015c3b90056 0x79a0cac4e309de))))))))) (q (q (q (q (q (q (q (q (w 0x21a1fdc13d0406 0x11142e543fd815e 0xe9c222854c87ff 0x55c1e24401891e) (w 0x33405680868807 0x1954275865e810f 0x13242188002815b 0x336213814a8007)) (q (w 0x602117c00f045d 0x3c0394181801e 0x1016007872a80e7 0x1e0220cc00f09f1) (w 0x3c1074429801e 0x6460078190841f 0x11a222ac00f0fa1 0x3c0064469801e))) (q (q (w 0x71600781c4801b 0x5a009c00f0025 0x3c2e64017801e 0x72e00781ca88f7) (w 0x209225ac00f10a5 0x3c0fa44c9801e 0x136e007861e83eb 0x212a019c00f0065)) (q (w 0x75c106400f801e 0x110c0dd846283af 0x6dc0b2420d88ba 0x342d344438276) (w 0x82e27d820a89d7 0x146c27f821b06b9 0x5c009859486bb 0x139c36044f3801a)))) (q (q (q (w 0x4c27544f989d2 0xe8c1d644fb802e 0x146e11c81808a1f 0x40a0c8c4450321) (w 0x123c11b84d90366 0x21ba0d9c4690302 0x10bc26c42398472 0x6ce11c81b288d3)) (q (w 0x168211cc4090761 0x40a1d8c09b0142 0x10e422f44d98432 0x153617784588a97) (w 0x1a722aac1cb048d 0x18922c2c0b9017a 0x113c237437b86f6 0x11be1c18624889f))) (q (q (w 0xaf41cf8117072d 0x19a425e82a10546 0x16263fa854a822f 0x163e21a815b0781) (w 0xeba207c40f0ab1 0x85c2f043af88ea 0x16960d384cc8ab3 0xeea2e6c2cb0db5)) (q (w 0x11ba1ddc41d04be 0x10dc27f446f8716 0x3c606b80f08b9f 0x6260f7818902d5) (w 0xa320f7c76b0071 0x14740f7428d8282 0x50c1d685830af6 0x8ba0f7c1d10746))))) (q (q (q (q (w 0x1c340eb41298252 0x135416d870683af 0xfec20b457b894a 0x79c28885a88be3) (w 0x16a622382ca8a23 0x52a2fcc423045d 0x111c23841938326 0x183603c818088e3)) (q (w 0x133c21c8437075d 0xeda1d7c28b09a2 0x11aa066c3b3019a 0x12d4222812b0bf2) (w 0x134602e869c886f 0x72c12f88950065 0xce1da83b3094e 0xca2fcc3e70d71))) (q (q (w 0x106c3db8837090a 0x114622885e68067 0x1b622f3c3e70cad 0x1c94025461b87d2) (w 0xfbc21b461f8ed6 0x8541178450886f 0xfc4019422f88aa 0x1b341ee86c88067)) (q (w 0x189e41b81ca88a3 0x1e222d4c2770b51 0xbbc238462b84be 0x108e211818088e3) (w 0x3d406b80690c49 0x184268406981e6 0x18be223887c89a3 0x146a287c3db0a1d)))) (q (q (q (w 0xfac42e4237846e 0x10e621c85ce8a37 0x173e25e82bd0cd1 0xeda319c13d03bd) (w 0x18413280cb005e 0x14962498524876f 0x16a21ddc3f10775 0xf6c1d245a987de)) (q (w 0x18be1f7862e874b 0x5a22d8c3dd0b61 0x7641fe416987c2 0x21e184808683b3) (w 0x7ba1fec3f7081d 0x50c01c41ef87b6 0x76618481d88073 0x130426284a90845))) (q (q (w 0x103e25381168613 0x108e3b584f50071 0xdea31bc53f0e39 0x17414c437b86e2) (w 0x18f606b80fe8c77 0xdbc23d801709d5 0x19061f086ba89d7 0x22a2322c3e90d81)) (q (w 0x53428d464985da 0xf6431a414d874e 0x1a4c228451b8c62 0x18fc1f1863088a3) (w 0x197c1ee86588cbb 0x1a2e1b786668ceb 0x50c3b0857d0a21 0xdae3b0836a8a23)))))) (q (q (q (q (q (w 0x217a349c4a70cd1 0xecc0668197005e 0x8bc396402f8ef6 0x17441bd839a819b) (w 0x1b0c277872f0c22 0x1a8603b81028d3f 0x1a8e1d383ed0ef5 0x1dc08182d70101)) (q (w 0x109413383b88d4b 0x129c3a286248d5f 0x80c25146bf890e 0x74c0f046cb83fa) (w 0x4c00b825283a7 0x99e1348267055e 0x37c0e8813d0001 0x36606c80168003))) (q (q (w 0x1e2a04cc0df0131 0x170a36bc22302a2 0x2942d045c383ee 0x1c403e46e3813a) (w 0x133c19380028dcf 0x874250882303d6 0x2d4392828d093e 0x94c18c400383a2)) (q (w 0xabc375c257064f 0x1bbe009800d002e 0x1ae420381430ca1 0x1a62328c851097a) (w 0x14442dd86998126 0x16ec29581e68e0f 0x25404b849e8a57 0x74445045bb8d96)))) (q (q (q (w 0x39c3b085448d97 0xb2a073c0f90a7a 0x27418d415d82ba 0x1c4e02e87dc8597) (w 0x140a0a4c0970291 0xc620eac1e703aa 0x2742b84503861e 0x151404b80388e33)) (q (w 0x15043b084f50b16 0x532395c1d10a7a 0x1cbe20d814d87d6 0x16aa3a1c0930a21) (w 0x1cac2a946998d32 0x141c0bf85448ea3 0x7bc28785830a3a 0x55c0e883db0286))) (q (q (w 0x1d560fd84be83df 0x19423b1c12702ed 0x16e42838707090e 0x16aa328c5af0afa) (w 0x101c18f870784b2 0x7ec26084c5090e 0x15f428880930ca2 0x74433646518b5e)) (q (w 0x2d42dd476983be 0x1db60e886d70e9a 0xfd618f809307e9 0xc7e1dc8617063d) (w 0x84422a81cb089d 0x185e12b8318889f 0x225a184c4550611 0x9842814775846a))))) (q (q (q (q (w 0x1c7c21285290ef3 0x1c4c37147818d8e 0x22f424082611112 0x18b409487810af6) (w 0x49c38241298d8e 0x1c4e25285cf0af7 0xabc00680170c2d 0x46c1b7847b04ce)) (q (w 0xc9a23dc4e1084a 0x27415d82af0026 0xe7c2078487014a 0x45e09381170d02) (w 0xe7c15d87790ccd 0x49c00242bb824e 0x103e1768396864f 0x95a08bc327022d))) (q (q (w 0x55c0cf44e1855e 0x754450419f8a3a 0xae4203874703f6 0x50c09683a5075a) (w 0x15f42dc85070746 0x12542d6876b0b5e 0x50c3ff819e825b 0x2f405c825283ab)) (q (w 0xae643885c30642 0xae2096c12d0d75 0xfbc23843ad8146 0x1254328865488e3) (w 0x185e19d86b90bf2 0xfd2328c86b0aa5 0x12542dc850704c2 0x121c19d872f0c82)))) (q (q (q (w 0xcec32a861710a2 0x14421fac6170e9e 0x8a2288c57d0d32 0x7c642d87a703e2) (w 0x1302114c4971035 0x55c30f46179056 0x5c60b8854e8d33 0x18b4117812d0ca9)) (q (w 0xfd419d86450d72 0x4a619d86c70252 0x16c2096c1430ed1 0x16b439287a70452) (w 0xc7a114c5b50b3e 0x12f4242848704c2 0x1a8a18fc5b1080e 0x19b22a7c8710296))) (q (q (w 0x23c1a2472f8d0a 0xd5423c810103c2 0x1da40b0861f0782 0x181c20280750232) (w 0xc7c0e085d90e5e 0x8442a786bb0862 0x16d42cf876b0a76 0x141c2d6812d0d72)) (q (w 0x85c32a84950b72 0x4a410a862d08aa 0xfd432286c103f6 0x56422540758676) (w 0xfec0b28095012e 0xad414f81e5027a 0x10c42d883d708c2 0x1c942dc85070a3a))))))) (q (q (q (q (q (q (w 0x12542da859f0b5a 0x1d439a86c6811f 0x144432a41018676 0x13142608407090e) (w 0x1ae424a85af00ea 0x4661fa833b0c8a 0x8642ec882d0c0d 0x13340db81c106ce)) (q (w 0x1aec218831f0f4e 0x130421384970a9e 0xfd419d86c1098a 0x1c942cf810100ea) (w 0x191424a85ad0b6a 0x1d608c83f50676 0xf1c26184871171 0x40610b80a3023e))) (q (q (w 0x7c208cc8130dd9 0x1c9430f885b0346 0xbe130802e8253 0x4b626581ab087d) (w 0x796051811f0b85 0xeb20f8c0a30641 0x29438c4215821a 0xfdc1fc8058842f)) (q (w 0xa7e18882ca80b3 0xfd215ac00d04ad 0x11ea165c4ed0ec6 0x6fc0b8431f864e) (w 0x8a409481530942 0x16b4392861f0f4e 0x1a043a186588253 0x10c416941718d92)))) (q (q (q (w 0x16b43b586c1032a 0xf8419d8075092a 0xb4e19d86b90596 0xd9428484750f4d) (w 0x1c943b5808f08c2 0x12542da859f0b5a 0xb8c039408f8862 0x101c212842708ba)) (q (w 0x17642f881fb0986 0x23c0db81c10376 0x1af434184af0862 0x141c01a85eb0752) (w 0x12542da859f0b72 0x24c243805d032a 0x21940f885a10caa 0xefc19d88710fae))) (q (q (w 0xf8416982610a06 0xcec16586c100ea 0x23e187877e80e7 0x45e2778713022d) (w 0xb4e16580730646 0x167c11488ad08c1 0xaea114c4310b6a 0x13da15dc4ef064e)) (q (w 0x18041144345864e 0x1dac0f381e108f2 0x12542dc85ad0a0e 0x8a424a43678862) (w 0xadc15880248453 0x21c28484ff00ae 0x58c23b84750942 0x1e9c094815902c2))))) (q (q (q (q (w 0xd5408c86990096 0xf5c22e82e3072e 0x14743b587250b3e 0x16bc2d685b70b6a) (w 0x6fc21880df0b72 0x156424a82290376 0x109418f834506ce 0x185c25e81fb080e)) (q (w 0x121c130850307c2 0xaec3eb809310ca 0xb4c03982cb09de 0x16bc2778170804b) (w 0x1aec165861b092a 0x13ca025c33b004a 0x13bc25e8425064e 0x219424382610a06))) (q (q (w 0xcec01286bb0096 0xbbc17c800c804b 0x15e12686968097 0x2282039c3790d15) (w 0x141c33681d10eda 0x50c24a85b90a76 0x195419d86bd0d06 0xcec35c81010bd6)) (q (w 0x1d40ca807509da 0x1d619d85f90676 0x1d41918763022d 0x21e042809880eb) (w 0x941f683a7005d 0x16ec450402580ea 0x1dbc1d7402f8a8a 0x128410e84ce80eb)))) (q (q (q (w 0x45e39384948203 0x632094c4470fa5 0x5cc15082f908b2 0x5860a8826e82b3) (w 0x1f5a067c0cf03e5 0xdc41cc41638126 0x5ce130838e82e3 0x63620483e508bd)) (q (w 0xf2c1e4804d02bd 0xc0443285ce82bf 0x6561cb830f094e 0x4de09b81390919) (w 0x18a20cac36d0329 0xdcc20741f3804a 0x9361b9884e8453 0x13cc12984c902f9))) (q (q (w 0x4c00b800d0cce 0x1acc1f386a882fb 0x9c60a1827084df 0x9340ca85d10ddd) (w 0xb9a126c4ef024e 0xcfc1c642a188fa 0x36a15bc331066a 0x18ca06dc4a90422)) (q (w 0x126c1fe4211840a 0x4e41e742bb893a 0x18a4249827b026a 0xe141bf84fa8597) (w 0xb9e012865285a7 0x4d609c81350f75 0x4de252830d026d 0xc7e24c80430999)))))) (q (q (q (q (q (w 0x18c209ac27b0269 0x124409b43458d46 0x4cc1ea877a826f 0x4cc35743678272) (w 0xe14157438d8272 0x137c3db439786fe 0x51c15743ad894a 0x146a1d7c3970922)) (q (w 0x1dea1b3c3bd06ce 0xef609c813307e2 0x100c21883c78ae2 0x44005801504d6) (w 0xfd613383188797 0xf2c1988381070e 0xd9c1c4864b061a 0x4400a800b0d3a))) (q (q (w 0x28c45a80188713 0x4400580150126 0xfde0ea855e8797 0x4400580151166) (w 0xf2e1e5857d06ce 0x38e112835f01c5 0x17ec301838907ed 0x16b42be876b01c6)) (q (w 0x192c24a85b90b5e 0x9343168367026e 0x2c00a80250aea 0x1dac1e540e38022) (w 0x16e42d785ad0a0e 0x4de0e88367092a 0x12521c4c0e30c8e 0xaba1e5c3670ca2)))) (q (q (q (w 0xe6c1bc836f0ba2 0x13c43a543f789d2 0xd5430e857107f3 0x49c008800b002a) (w 0xacc1eb835c87fb 0x18fc218861d0f32 0x1c941fe839b09e2 0x12542d785ad0e22)) (q (w 0x192c24c83cb0a72 0x18b41b3812707ee 0x191c1c486290676 0x190c31c862301c6) (w 0x44005857881c7 0x38e30c80e3002a 0x4de09b833b0c51 0x100c1e082d11029))) (q (q (w 0x1dac392843b02ae 0x15e407184950b5a 0x54005869d07c2 0x4dc32342d18022) (w 0x1efc1d7862d071a 0xb24135826d0aea 0x7b405482d10aca 0x169c0e885b90a76)) (q (w 0x20bc318869d02ae 0x2c2bc85ad0ed6 0x4de07180150022 0x4dc1e28433078d) (w 0x16b43b5882f0c62 0x1a741f0815701c6 0x2c00880150af2 0x5434e83e1092a))))) (q (q (q (q (w 0xe72071c00b0022 0x1e6a09bc4e906ea 0xed421581390266 0x5d609c813302ea) (w 0x208a168c2070afd 0x7c42ef435d843a 0x169c2af857f040e 0x5407186350d46)) (q (w 0x191c09980110016 0x1fe41cb88a686cf 0x15d431a825d026a 0x2c00a833b01c6) (w 0x190c0bcc1790022 0x1fe21b3c45b06ce 0x22dc157813505b6 0x15d407185030c6a))) (q (q (w 0xd9c34e802502f2 0x44005801508b6 0x16ac12c81f0826b 0x5e62be840907d2) (w 0x74429784230a69 0xf540ba865c86cf 0x2c1f4869c82eb 0x5d21c4c011002a)) (q (w 0x54005869d08b6 0x101c2b741758022 0x1c443d984b70c62 0x4e409984950b5e) (w 0x5d4323864b0932 0x54005869d004a 0x5e41a2438d8022 0x12542d781330c6a)))) (q (q (q (w 0x5d41c682070bbe 0x1a7401286470b4e 0x5e600580150022 0xd843fa88830e71) (w 0x10c430e82b306aa 0x167c2ef812302f2 0x81410381ff0e4a 0x12541c685ad0b6a)) (q (w 0x188c325849902ea 0x169c09a862d0c72 0x2c34e80250c8e 0xfda091c011002a) (w 0x5d609a862d024e 0x8942a841238246 0x1ddc054857903a2 0x5e61868741062e))) (q (q (w 0xd5418bc3cd062d 0x5e618681790e82 0xc5e1aa8377062d 0x191c24981790af1) (w 0x18b4071824d0c6a 0x15d41c485a7026a 0x1a740ba864b0246 0x48e00880150016)) (q (w 0x4d61ee8431063d 0x1baa0bac3df0d31 0xcec34e41798246 0x8242c484fe868b) (w 0x8061a8834d0402 0x228a1a6c3731145 0x49c39b435186da 0x52c01382948713)))))))) (q (q (q (q (q (q (q (w 0x10a41d98197057a 0xb3410087b2804f 0x1c4420484990bba 0x167c2d687250b5e) (w 0x340bc41978b6a 0x136c00b82018cce 0x16c373429585ee 0x1c443cb88a080b7)) (q (w 0x11d425c42cd8ec2 0x4a61408128871b 0x51a1cbc1570f29 0xb6c197439d8702) (w 0x1eb216dc4930792 0x61a197c4930502 0x51a1d7c1430746 0x11d41d543b386da))) (q (q (w 0xf1e05d83348757 0xf2626482750019 0xbd617f82f509f5 0x169a014c0a10051) (w 0xe5217fc0c10176 0xbf427d43cb8ae6 0xe6c1cf836d05e6 0x8a611484fa85e7)) (q (w 0x10342d8818310cd 0x9ec0b786588307 0x112420c416f84d6 0x215217ec20f0426) (w 0x1154313439f85f2 0x1d9417943df838e 0xd0424642f38caa 0xc6c044808d0666)))) (q (q (q (w 0x2361d38493061a 0xbfa094c4930251 0x3842f343f790e2 0x115c0bd81dc87fb) (w 0xd0416983d3091a 0xc3428b88a30506 0x169a0bdc2a30926 0xc34046817b0496)) (q (w 0x5ee18683f5074e 0x5ec14083ed05b5 0xc720bdc3a7061a 0xc3404e808d04ce) (w 0x23441e82aa811b 0x1864134826705fe 0xe3a046c493061a 0xfac094808d07d6))) (q (q (w 0xb4c390408d82f6 0x5ee28585fc8253 0x5ea0eec4e71101 0x42a0bdc35506be) (w 0x55c286410b85d6 0x17f4133c2250497 0xff427d838104d3 0x1994330864d04ba)) (q (w 0xd5416b84910632 0x1cfc19883350cb2 0x1cfa155c30d07ee 0xe1c27d42db85fe) (w 0x2b40ca42ff8702 0x65633082e70caa 0xd0633083fd05cd 0xb9a1c7c4ed07bd))))) (q (q (q (q (w 0xb4a1efc66101c2 0x6bc1e742d3916e 0x124c13d83a707da 0xa4a0d7c45308ae) (w 0x14540b743cf80ba 0xf7c32b834105ce 0x4a645b812882df 0xb9a1fac06110b1)) (q (w 0xb9a206c661061a 0xb9a207c661116e 0xcc220cc661049a 0x19a2211c0bf05fe) (w 0x116c1ef84cf092e 0x108c2fe8043044a 0x106432a834102f6 0x1c2433286190792))) (q (q (w 0x198420682e709f6 0x116c1ef86930c9a 0x10e33082e7116e 0x1a34326822504a1) (w 0x195c17382db0cb2 0xd7c206845b07be 0x198402184e30cca 0xaac13184190caa)) (q (w 0x169a128c66105ce 0x21c41efc759013a 0xb9c128840d84fa 0x5bc33242518cc2) (w 0x10e330804309c6 0x198417388b70845 0x10e02182510bfa 0xb9a0b7c4910ff9)))) (q (q (q (w 0x8a2128c661081a 0x10c0568195081e 0x2b633082e70caa 0x20040d8861903e9) (w 0x137c25282e702de 0x198433280430cbe 0x1984173866505a6 0x1964133864c8087)) (q (w 0x108c0bd82db0bfa 0xb9c18688b710da 0x198402182510682 0x4b42674043815a) (w 0x4b6141888a815b 0x9a20b7c4ed0611 0xf54332866105fe 0x18ec248835504ba))) (q (q (w 0x196419a83310526 0x17416d80c10556 0xc34004827d0c9a 0x2403083de8013) (w 0x27400485a682f7 0xfdc0944009814a 0x10c3314129861a 0x16b43928701032b)) (q (w 0x19340948665044a 0x45400480ca83eb 0x5ec1aa81f50bfa 0x261fe849507ee) (w 0x169c0f4804709b1 0xf0c052809d08f2 0x9ac08a81570196 0x16e429d864d02f6)))))) (q (q (q (q (q (w 0xff424a85ad0ed6 0xccc24986590662 0x261fb830d0012 0xd7c32a84f105e5) (w 0x125400485fd03ea 0x26094866507fa 0x7d62f0875d0e45 0x1a3434c881f0805)) (q (w 0x65c32b808d0cb2 0x5ec32d864f03ea 0x1934004865f07ee 0x199424a85ad0ed6) (w 0xcca046c3fd0252 0xc7c1aa868d0926 0x2342fe82250e06 0x193424a85ad0e4a))) (q (q (w 0x19941fe83f7061a 0x19840ca80090252 0xc6401883488013 0x23625584d68063) (w 0x7da094c4e7102d 0xbec02d417b8182 0xae01582c680b7 0x7d609183bd0c7d)) (q (w 0x18fa0bcc1790ae1 0xafc01541f78246 0xa9a114c2c50586 0xa6a128c09d014a) (w 0xfc41da426785f2 0x18fc09c81330836 0x6ac42441238246 0xf8430d41338e02)))) (q (q (q (w 0x9a627387748273 0x36a09bc127026d 0xc4c1a840db845a 0xa0e1f8839e845b) (w 0x10da153c315078d 0x13b401942ab89c6 0xe60e880388067 0x113a0d9c1f70365)) (q (w 0xabc0be42bf89da 0xabe1ed83ae82fb 0x67a0eac3db03a9 0xf8c0cb419f87b6) (w 0x92e1f0824a832f 0x1cca03ac7ff00e9 0x8241a942c389e2 0x592104c5dd0a8e))) (q (q (w 0x3042d042c79006 0x740c342d38176 0x1e140b38367003e 0xe8c0e881570316) (w 0x6ac1e2401d8286 0x43431e41a38346 0xe20d5c383021b 0x1dac38542db8b16)) (q (w 0xb9e2dc85ad0a76 0x1d32179c33b0d89 0x203217fc7850b76 0x984013430989ce) (w 0x1c52013c3a70d46 0xe8c4394313844a 0xa7c2d3431587b2 0x66c162842c853f))))) (q (q (q (q (w 0x4ce1ac81328337 0xd0619d80090ca5 0xd0432a43518cc2 0x126c12d83aa86a7) (w 0x1a542e084bb028a 0x1c442be840907ca 0x65c181820a828b 0x21dc32a425b8fe6)) (q (w 0xe7e0e085d506aa 0xeae32a87650731 0xd541d583930289 0xa94171864f0cb6) (w 0xf942be81950e22 0x4fc12c8238828b 0xc0c2f0820b03e2 0x19943f981970a96))) (q (q (w 0xd0432a87650e0a 0x118c16782e3028a 0x1c44392859f031a 0x16bc2d685b50afa) (w 0xf94327865b02da 0x4fe0ca86610812 0x1c141c4836f05e9 0xe7c12d4145824a)) (q (w 0xd4432a81450cca 0x16bc2d687110e4a 0x6fc2ea812502da 0x198409f81c10376) (w 0x4fe0ca864f0cb6 0x51621a81530781 0x137209fc13f0cad 0xd4c33041978686)))) (q (q (q (w 0x8e627685548417 0xfe2013c3ed004d 0x96e10583910eca 0x13a41c4832709d5) (w 0x15ec10582f70416 0x232152c6650416 0x9c09f408d8552 0x654257825b0cbe)) (q (w 0xd942088208804f 0x24329836107ae 0x82c1c8864f0cb6 0x88c10e84990566) (w 0x21242d78711063e 0x19d424a85ad0e4a 0xa9412d868d0cbe 0x9c004c6610c9a))) (q (q (w 0x2fc0654027832a 0x9fc438829e827f 0x243314027804e 0x14ca004c0270086) (w 0x147416340278932 0x12fa021c1510a76 0x81c4574195857e 0xeec22182828413)) (q (w 0xe9c1f5815e8417 0xe2212dc48f088a 0xd34009428386de 0x2740bc422d845a) (w 0xa9620485aa853f 0x199a096c0c10259 0x232154c073109e 0x29c39442bf86fe))))))) (q (q (q (q (q (q (w 0xb1e12c83a4814f 0x11ac23981b10a99 0x107c2d941b18476 0x8c611d84050462) (w 0x1a22167c23f05f9 0xdc43c342f5840e 0x1ddc241875a85fb 0x27e061809f01a6)) (q (w 0x1d2404f80a702f1 0x1f7c0d6409f861a 0x88c0d2843d02b6 0x4e400e86cc814f) (w 0x30e44d86d91166 0x30c04983e10d11 0x56e05f889b0db2 0x28c38d80a90185))) (q (q (w 0x1e0c2e985f30a76 0x183c112835f0e1e 0x1bcc19d86b102b6 0x30443881788187) (w 0x85c0d4415b8176 0xcd41bf827d0792 0x12440fb815b0e42 0xcec358415b861a)) (q (w 0x30c37a815b034b 0x1c1c19040c38de2 0xb24333415b8966 0xd5c30780ad0a62) (w 0x6b634b86e10e1e 0xc0e19d824f0d61 0x3cc1a187f90349 0x6b437a83030cce)))) (q (q (q (w 0x56c34a84b10826 0x12b40cf85970db2 0x10c3b587250946 0x50c24a85b90b5a) (w 0x74437083a90f82 0x8140ff81fb0de2 0x17cc08f80a30352 0x15f437980c3040e)) (q (w 0x69645981a4835b 0x1b343e081ad1119 0x17cc37880a3034a 0x30e37980c3040e) (w 0x15a413d83cf02f1 0x85c2108178834b 0xe920d6c0c10176 0x96424a85af0afa))) (q (q (w 0x22cc3cf86cd08a2 0xc0e0d6889b0db2 0x114418a87e10d11 0x1b6412c82610d9a) (w 0xb5c33343158126 0xa8418a85030526 0x85c02e827d0662 0x22dc0d6889b0606)) (q (w 0x51a181c0250d62 0x30a18ac49106fe 0x199a061c6f10606 0x124427c82f7057e) (w 0xc8209bc6c1026e 0xdb41cc8287042e 0xf3215fc27d024e 0xd541bb860f0272))))) (q (q (q (q (w 0x1bd415f83c90c42 0x9ec13a86f3026e 0x1b0409381f7049a 0xa1c0b88666826f) (w 0x28c0f881a90c92 0x1a2413f84508273 0xa1c1908093042e 0x17cc103877902e2)) (q (w 0x49c32441718272 0x24c3e28216850f 0x199c17b825d0642 0x17cc1038171050e) (w 0x1bd42e2860f0272 0x4e601286f3024e 0x13e42e880730711 0x49c09b86b10272))) (q (q (w 0x1f0434440738d82 0x24c05185f3040e 0x1ef209bc1f70572 0x183c2e286b1035a) (w 0x49c08d86f3026e 0x46e14186f50ef2 0x1ac401285c50de5 0x46c1b8836d0c1e)) (q (w 0xaa208dc2830dea 0x4de36084f90ba2 0x171435881ad066d 0x13bc37982870c1e) (w 0x85a002c127000a 0x974149832100ba 0x1bd4002866705ee 0x49c039811b026e)))) (q (q (q (w 0x2437880c30d82 0xb7407e40058cee 0x104149407381fe 0x45c2a34041809a) (w 0xfbc13d8842809b 0x9d41b982e08187 0x136103804c822f 0x1ed208dc3ef0595)) (q (w 0x43c0e381cb041e 0x87c11384fe826f 0x5c601286aa8273 0x143a0d6c0250d4d) (w 0x15f401286a90a4e 0xb7c0b884950b5e 0x72e01286a882e3 0x56a0fbc3830c79))) (q (q (w 0x15f434a836b0126 0x1d84295415b8286 0x50c0c3420f8286 0x2d4017418783a2) (w 0x37c29d85070086 0x6a2017c14303a2 0x2fc2a442178146 0x89e3dc87c8843f)) (q (w 0xbdc17684db0569 0xa1e00684e08507 0x20403e818f00d9 0x5c009820080db) (w 0x63e0098286802f 0x21b41a4808b04a5 0xac4231408b8632 0x124404642018b56)))))) (q (q (q (q (q (w 0x129c018831a811b 0xa1e15186928063 0x87a154c38b0d41 0x84c035421f84ea) (w 0xa8c087853101e2 0x3c601286e880d7 0x4e2087c25b0d55 0x128a09cc36906c6)) (q (w 0x144c05b821b0442 0xa52003c007093e 0xd6430f40b785da 0x9ec2f281a48427) (w 0x2940c983b8834b 0x64e18c83210912 0x5f60be845b002d 0x182a10dc36d0585))) (q (q (w 0x13411287f1013e 0x1b7c274808c809b 0x16e429d871b009a 0x114436c8409092a) (w 0xc405486dd0436 0x8b43d781470012 0x1b6c07086c9061a 0xf44338836d0c6a)) (q (w 0x9f406083308063 0xc423e831b0116 0xc341e8836d0c6a 0xc7c12686dc8063) (w 0x45c11283d5085e 0xfc022860b0532 0xc6c0448595068e 0x1b6c36f82630ce2)))) (q (q (q (w 0xbb41b9832f04ea 0xfe186824f066e 0x1d1401f803102f9 0x1ef40094031861a) (w 0x94c060827d066e 0x21c404e80e30632 0xc6c45b8031061a 0x11e43e74013861a)) (q (w 0x16b429d876b03d2 0x1d5c36540318b72 0x12ac1bf84d2807f 0x18429140458922) (w 0xc60ab8030809b 0x1dac10c84690805 0x7b2044c5ad0062 0x15b2045c1550162))) (q (q (w 0xe92046c25f083a 0xe200fc167003e 0x7442a283a50046 0x9bc08786b08047) (w 0x17a201cc3e907c2 0x27e04980a30412 0x1252058c1d10cd5 0x149c13781fb0456)) (q (w 0x53c25a84010fca 0x18a42a981e90d56 0x125401f86a881c3 0x7ec3d283d507d6) (w 0x11141c187e51052 0x139c3148129096a 0x20a201fc269046a 0xf404483830416))))) (q (q (q (q (w 0x5fc042813d000e 0x1ab40fd868903be 0x38413484e70cfe 0x55c29d87950162) (w 0x16bc2be80230d52 0x1dac2dc851d0a0e 0x1aac1f084950b5a 0x4543598009007e)) (q (w 0x8240fb85e8807b 0x1c1dd80851052 0x84402a80530276 0x6dc35a816902ca) (w 0x4bc3f283ad0bae 0x8c05486a9007a 0x15f43b580e10f2a 0x16b429d851d0a0e))) (q (q (w 0xf8424a85b90b5e 0x1ab401f86ab02ae 0x8d435982690cfe 0x19ac08a80090162) (w 0x5fc09e8006807b 0xfe0e8868903be 0x175c1088055000d 0x6dc0e686b502d2)) (q (w 0xfc0fd8247075a 0x22c01180ab0d52 0x15f43b585530f2a 0x16b429d851d0a0e) (w 0xf8424a85b90b5e 0x139c33f86ad02ae 0x101c0a6403f83a2 0x1c440ef84b70a4e)))) (q (q (q (w 0x7ec2dc85af0a0e 0x1e9445e882880ab 0x15424a83d50612 0x91c35a84970956) (w 0x12d4222812b0b96 0x139c314803f0d56 0xfbc235403f83a2 0xbfc04c852d080e)) (q (w 0x96c35485270a8a 0x1aac0558151088a 0x154c04581eb03d2 0x16bc29d85070afa) (w 0x8cc01c84950b72 0x74401f82190476 0x139c33f86ad0012 0x1acc335803d0c0a))) (w 0x7f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509734987502575441508606129532452868),(1,37728467801991923714179786448426318347388615540740),(2,1966192),(3,17614015394803177156301048845757890564),(4,52),(6,119860593524869),(7,631425591254555267487008948396),(9,1843415),(11,131956026753228),(12,702641815212294172),(14,38387232159458098867003445),(15,7221270710839123410200206422343685),(17,886472673890805450350734532661),(18,16979533911),(19,38388006895661207953637405),(20,87971467542661),(21,8707894651364350468292),(22,13208422760010325221414),(23,1072088114392736784462169677853),(24,13909313462567795408951),(25,1139543212245352610),(28,9408803343577761259606),(30,1148550410493222998),(31,1148550410493231190),(32,114362363994247),(33,15975348772433643823140),(34,1153061708313092311),(36,11678310551),(37,132505782591621),(38,15570878597),(43,13208949690512576405571),(44,1657456611449176144),(45,7563885733582201782407),(47,936835043887792261),(52,510088122082392673695246221432),(53,8080390062947131588740),(54,515044717463179285298995593348),(57,7637807818416556556438),(58,520010609877152226476819235011253307211807),(63,1153061708313116883),(65,7563957791725995524232),(67,126113435359428612),(69,1396146124410314759),(70,132506520928461),(71,140202430685341),(79,93095183987895063867220021),(83,1052364497245899770231578312751),(86,945896811412547764048678862926),(90,1396163716932059143),(91,131956496613585),(97,1085494518219407493),(98,1108003719927292039),(102,140204712976546),(103,1032478867289171909012273487901),(104,2150128559605231334346751075393563),(108,9224371949235441213587),(109,1139513522008613011),(111,67),(113,1335399),(115,3467903368067434568561540783340404414104182806),(120,68177841971287),(124,232751467765222564116929134614),(125,129660762420795607546511374),(128,1720444882952609847),(130,1396163716931960851),(133,106389641527148872808505361),(134,8191340761509711290518),(140,210023767433310),(141,132506654629974),(142,21104030014092485154287791127778484272),(145,16980418723),(148,1148550411634589886),(149,1148557009375518910),(150,127008023134343),(152,13208440776058035019831),(153,14093884498192760496175),(154,4686036011203685048382),(155,8892127869733161902228),(156,314468810017930061362114166815),(159,968361891486400648),(162,13208377720715449483311),(164,11363649242107862032389),(165,11544076420),(172,76775681921134051743604901),(173,126035128867289459990175797),(174,8781695141206178521223),(175,9076870068535266394286),(176,262463237744594294381683556356),(177,1875989),(181,37480611392548597035008028),(182,25233924209),(183,139104395575458),(184,76473044619837572599611445),(185,1900773),(186,15237582624166085640247),(187,139104395993248),(188,131951194325124),(189,118208238616711),(191,1333122666856620037),(192,102266259734690),(193,911231467998003576728762228781),(195,31435797993673398440861716),(196,37480611401557445557133340),(197,10957937993567776989237),(198,13577366650333441073200),(199,981900731069595794),(200,5192928284126082183797983338430668),(201,129757741613245),(202,633901773896662860164956283042),(203,77078245480485829578571931),(204,1067448230181314708),(205,138554371768461),(206,1387177408666705956),(207,130879428319478576329449525),(208,108202661339683947196882988),(209,13208337187766832455727),(210,1080990918592037060),(212,1679508),(213,9408825870374541697174),(214,1139533865389334624),(215,9372026984762030350542),(216,77380624486822979772924095),(217,633902377990552182424838856854),(225,33853833920188962826453008),(226,102266460979345),(229,1139536064412590180),(231,227056332455986),(233,1387141674538803220),(234,130879429445378483172073525),(235,15237452002731508555814),(236,15827698258648691277843),(238,1148555360108077278),(242,10872922262),(247,486445391383289909),(248,1605789),(249,139102583545977),(250,1876131),(252,8523395679379461947524),(256,7464808181607925276031403849850928),(260,11363757329598631878676),(262,7464832944337904382841233200513102),(263,1878058225996628021),(264,1387177408264028205),(265,1022576860013929463193937829926),(266,10872938653),(267,1679517),(271,14430101663),(275,9076843046387410665607),(276,125909249663117),(279,1148557008704086178),(280,5192925804921125558695575288037535),(283,1148522919883980959),(284,76473450277056119081025696),(290,1148550411634450594),(292,1044961022799544452),(293,4686017986908295512119),(294,16980386007),(295,17114521807),(296,113810326331526),(297,887298196832829572),(298,4685936921012873895984),(299,950348591616016516),(301,1148550411634647214),(307,1085495067304034440),(308,140203907473567),(311,125358687723606),(312,3800484180133618819080),(313,1468229559052197894),(321,8302016733900568805522),(322,1035945575865442438),(323,1153060608935755995),(325,1720444882952609823),(326,51510160965148391581760664216128339974),(334,1044961021792911492),(335,131951395651716),(336,138003139313814),(338,107599010140684363212816437),(339,135254360244371),(340,77076658808251026444042385),(341,1148557009375518882),(342,59847953106111429574983815),(343,3800484180133484576788),(345,113945870734198511432958029),(347,628947897159989211547749826710),(348,89071180570772),(349,37783470270965980770877486),(353,16175079646),(355,1603389776152272949),(358,15385147562958699069493),(359,5192920853160968421677525428879517),(360,563012082606710813),(361,1008924524165496928),(365,128459289270472276514873348),(367,126459139006569),(370,123314603042287727034376258),(371,113945095885355379520225302),(377,1135030259722166359),(378,37783396443427600794361876),(382,9224385467181551575197),(383,6247244621162348395399592877989894),(388,9408924972660920287408),(389,16175079581),(393,115463853326531619520241686),(394,140202431144086),(395,306291186820306705427460282050743223779383),(403,17181712591),(406,10920940899535425945636),(408,122060220711062),(411,123709488226454),(418,657599221734318167),(427,122408425186410819356295234),(430,1720444884026351671),(432,2576128491667288936085707345477676),(435,11400551763843150684164),(445,1013432525396369528),(446,1148550411634647238),(454,1711436584522055740),(455,1139543212245262498),(459,1396172513025105942),(462,1108005919286091926),(464,13135104156977221902372),(466,1603338098971279413),(472,1008892638194090080),(473,1108009218089869462),(475,8560320698771452379269),(477,132506520756388),(479,1876115),(484,981902929958592674),(485,2576106208444534829790038247866390),(488,127008694296791),(506,116009349562505),(508,16175079584),(509,1387137825308385300),(511,9445881521099398504638),(513,13208364209916567142455),(523,6247244621162532862840330510303238),(540,2576145827664243249198766473297964),(544,911200342696349283335164002352),(554,139100905914530),(567,1148540514217484408),(568,1153054011261837488),(591,1823994134176776196),(593,1819512527466643500),(598,1842030525603495980),(602,1148550411634221218),(616,9799016568),(634,3481897),(638,1769972931565568044),(640,10920940921526195453990),(641,1794244),(642,15385147558008749203476),(643,3547445),(647,1603340847884836900),(654,3547433),(655,51177427936563469212387987540404125700),(656,4612194981816908046389),(658,130857387729111),(659,1026938368556441637),(660,1008926177124515936),(664,8080520668986331078804),(665,37783433305389451108974621),(669,3547447),(671,3137847),(674,1387164214124494868),(681,1396172513494884405),(683,31435797822529465640943624),(686,80273342496875),(687,1026900988382969956),(688,544992732737994760),(689,1134987379439861884),(690,1143994578694602878),(692,15503909011),(698,963850593599782998),(700,80273342496822),(701,17114603728),(702,3416421),(703,563012082606768181),(704,3481957),(706,87421308928120),(711,108203030288100962167349295),(712,15301746793),(718,13909353997715502661680),(719,3481969),(720,1008886589873487968),(722,14093884496541143916583),(724,132506654990502),(733,262463237855265752723526688774),(734,132506655137927),(738,4686035992508094652447),(741,9445881521099197178046),(742,8781695123062088728678),(744,140752589529248),(760,6247244621162532862840329503670278),(764,1026943868463816800),(774,6862963503626974257287),(784,123709957972128),(786,119860593524856),(789,1139538264443338957),(791,1108018014988288207),(795,14130597807717649653791),(797,127557309087879),(800,1035951067718557792),(804,123708950970527),(834,11437553330685045284895),(835,140202431144134),(836,4464580473187998277652),(839,14020088513049399828509),(840,14020097521897922011165),(846,80273342496888),(847,139096274763806),(850,512564606734553706001419346056),(863,139105066926200),(869,1387164214594297909),(875,1396185707164639279),(881,123155302629472),(885,89070240841860),(887,14631420108),(894,123159664599094),(895,139105000063037),(896,1720444885033271358),(897,14093884498192558907423),(899,13134969048988400787509),(902,3383607),(903,14093884498192760234015),(904,3416445),(907,2056340),(909,1396149973036736534),(910,11437373172956055117855),(911,140754603188460),(914,3383679),(917,11474338740137988890653),(918,17114833084),(920,10805313566),(922,140754603188412),(925,141295700902008),(926,2287643992259098345492),(927,127008023134358),(931,140204713017532),(932,122060220391559),(934,1387138925356941332),(936,3800484176835083935773),(937,968383332164452484),(938,1153060609606910013),(940,1761428),(943,127557107761288),(947,117658549485654),(949,3383655),(952,20871848040),(953,87421241950353),(958,9445881522749001547998),(962,1387141674270367780),(965,1396149973036736550),(967,1080989263283986486),(970,1396146124611698710),(972,14020088513050473570349),(975,14430011540),(978,9445818464106941358256),(979,14093884496544566927454),(992,131956697145449),(993,79172891189297),(999,13208337187768711561271),(1002,7748489604918071411913246125047870),(1003,1876116),(1009,111225787599528250737033264),(1010,9408924948467973095583),(1014,1657386792460812368),(1019,9445881487010175377565),(1031,141295566585910),(1033,210015244607582),(1040,118203875909655),(1044,981902380337037398),(1049,14094540948),(1050,132505782591608),(1052,9261373541367982907558),(1053,2941239),(1055,1950088878576943126),(1056,127008492937366),(1057,127557309087877),(1072,17114833053),(1073,1761476),(1074,1876178),(1078,1720453),(1080,133),(1089,123709957603409),(1097,140754468946077),(1101,15503909014),(1105,1108007568553951367),(1111,1387141674270367764),(1112,1605653),(1115,1761485),(1118,1153061706366836926),(1119,1044962121103302792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518449,get4 s2518449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x96c0a8852705fd 0x1ab410c823303d2 0x15633581d10cfe 0x172c35a84970d1d) (w 0x1c4404580550256 0x16e42d7853b0a0e 0x19ac27381d1092a 0xf43028009088a)) (q (w 0x47c2f487670d66 0x5040034055807e 0x88405582ff027a 0x141c2a987950116) (w 0x74424a85b90a76 0x15435581570012 0xf4302867f0d5a 0x19ac01f811f0bd2))) (q (q (w 0x12ac414403d8d66 0x113413b85cb0f4a 0x1aac1be8233038e 0xf541f0826f0072) (w 0x1ac435984e7007a 0x1bdc0e0811c8073 0x1acc36d86790bb6 0x9443eb403d8dca)) (q (w 0x7d41fa829304f2 0x12da01fc261077e 0x1a240f0867b08ee 0x178c103867a80ab) (w 0x4140d18000810b 0x55c01881fd0113 0x14ec35a86dd0bee 0x5042d6876b0b72)))) (q (q (q (w 0x55c04480308133 0x27c0ff82070bde 0x1d340a081cf0132 0x24c182808503a2) (w 0x16e4283853b061a 0x1c4402a85ad0ed6 0x12542dc85af0a0e 0xf437c40318126)) (q (w 0x37c093857b00fa 0x141c4578678807b 0x1b0c1a784bb0b92 0x17d437b8207007a) (w 0x101c21280050062 0x1f5c01581f10126 0xa1402380090452 0xfb4135803f031e))) (q (q (w 0xa6c14983d507e2 0xc34187848904c2 0xae1df81f507ea 0x118c21a81bf082d) (w 0x171c283859f08ba 0x1b9406f84bb0b92 0x161c23a87ce8063 0x19e40e885050a66)) (q (w 0xee409d834f040e 0x81c1a78031080e 0x1b0c2fa86db0de2 0x95c1f880350dee) (w 0x98404980a5053a 0xac14182e30912 0xf61df830f03ea 0x161c23a858f0575))))) (q (q (q (q (w 0x19e40e885050a66 0xee409d834f040e 0xc401e840704da 0x81c1a783ed0db6) (w 0x1bdc36185f50de2 0x37c130817307e2 0xc3435982e30912 0x95c01a87d70126)) (q (w 0xc3c015828310e2 0x9840f881f5077e 0x3616a800c8063 0xc601883d502e5) (w 0x51201ec2f30d69 0xfec0f0841708f2 0x16e42d685070ed6 0x17ac35e816d040e))) (q (q (w 0x147a01fc6bb0d82 0x4f40a08479028a 0x17a202ac1e703c2 0x141c02a82070676) (w 0x12542d6876b0b72 0x81c1a7850480ab 0x17bc02a85f280fb 0x16d42cf805900fa)) (q (w 0xb8c01f84950b5e 0xfc41f68035007a 0x7c412b809307aa 0x98443887d702e6) (w 0xac141830d01be 0xc41df830f03ea 0xa74315800c8063 0x130a006c489052e)))) (q (q (q (w 0x63c15e803d8326 0xf201fc30f090e 0x7042ce403d890e 0x9435885d7092a) (w 0x84c0ab867880ab 0x1be439d877c80b3 0x704231859900b2 0x1b0c37886db0bb6)) (q (w 0xf420380550d66 0xfc16c82f105ae 0x341ea83f107da 0x12041308031095e) (w 0xa0c17183f5061a 0xefc18781f50056 0x63a006c8650012 0x1732015c311061e))) (q (q (w 0x6c2018c14f02ae 0xd7c145403d847a 0x1e2c01d871a807f 0x15603d804e8077) (w 0xc9c0bb8287002d 0x13bc09385d1001a 0x1662988624802f 0x1c3439285a50f15)) (q (w 0x1a24335407b8446 0x1f601c83e903f6 0x1c7c203816302e1 0x138c314822f00fa) (w 0x38c31a407d8e5a 0x26641d87ce8113 0x1b3a058c00d0d71 0x3433740e1801a)))))) (q (q (q (q (q (w 0x41600686d281c7 0xf4a087c2f50d89 0x8cc24283390092 0xa0409481dd00fe) (w 0x139c2478445070a 0x12412285288093 0x18b42738445008a 0x57c0a183a0808b)) (q (w 0x1c6c29e857d0bf2 0xfbc23584070012 0x139c24784450752 0x1b0c10c862d096a) (w 0x8d430380b30466 0x11633680450d4e 0x8cc022825b0d71 0xc2445e8528808b))) (q (q (w 0x12ac31684b50f4a 0x1114247804509aa 0x2c2022c3ef09ce 0x7ec33686c7003a) (w 0x115422486bb0012 0x115422486410c5a 0x1d7c29440498c5a 0x122419f83f50c5e)) (q (w 0x14a203fc3ef0c5a 0x150a08bc3870702 0xd6c38e80b301f6 0x19412080f481f7) (w 0x4ae35f84c0823b 0x17a2010c021010d 0x22dc2944087804a 0x4ee012866a825f)))) (q (q (q (w 0x220a2c1f504a5 0x12542bc85b9005e 0xc2c00c869d07ce 0x15740bc81450abe) (w 0x22200cc0130aea 0x22612981790236 0x22400c83450b41 0x1a7443181f28033)) (q (w 0x22637585630032 0x36a05bc301016d 0xddc08b40db83b6 0xce0918032822f) (w 0x65200ec3db0039 0x504000411b89da 0x48e12082ce8003 0x1a0a2c40b0401))) (q (q (w 0xc5c044400781be 0x51e0ad820e8113 0x16e428388b10a89 0x64006855f092a) (w 0x157a00cc57903a2 0x6600c83e7001a 0x220a6c12707f1 0xdd42b240198032)) (q (w 0x89438d40898112 0x6600c869c82a3 0x620adc409028d 0x6bc16c82271086) (w 0x124c29283ed074e 0x544336415f84f6 0x226c0a8c7710152 0x5420b1c6c107d2))))) (q (q (q (q (w 0xadc13286b907ce 0x30c03082ef052e 0x9ec24980f7098e 0x7e20a8c16307de) (w 0x544169873f00fe 0x124c13d856902c6 0x92c35d407f8c5a 0x19b4112835500fe)) (q (w 0x58e43186a682a3 0x1254360815b0b5d 0x5b2022c3e7008a 0x5961f3815b0b5e) (w 0x15f43b580230cd9 0x16bc2d6851d0a0e 0x1aec1f384950b72 0x1b1400686b9008a))) (q (q (w 0xb9c24a4023835a 0x1aec33683e102ae 0xc54135827b0152 0xc943e740458d0e) (w 0x55c386876b03da 0xe8c0e886cb0a5e 0x8c361416987b6 0x93c022812e8047)) (q (w 0x8e00486c30046 0x1dac2e4838d0f9d 0x58a022c52f0a0e 0xd7427e412f84ba) (w 0x167c21880a70306 0x1cfc05f8606814f 0x1c9405386bb00fe 0x16b42da853b0afa)))) (q (q (q (w 0x74424a85b90b5e 0xcf435c856b0cda 0x2435e830d001a 0x1b041f486c70646) (w 0x45a053c0230d86 0x1b1c0a88607025e 0x1b0c00483230046 0x4be060827d0662)) (q (w 0x210c05f839d0095 0x124c1f786070032 0x1b1c03f856904f6 0x29c36180090046) (w 0x1cc409f404b825e 0x894125407f8c0e 0x1b0c33680230d8e 0xcc41aa804b0d76))) (q (q (w 0x9c209fc04d05a6 0xa4402886b904b2 0x45c17c875f011a 0xa9c23f813f0c0e) (w 0x13416985a10662 0x4bc004866d014e 0xb6a026c04b0d76 0x154c39e854102fe)) (q (w 0x144371807f044a 0x1ae40a1818b02ce 0x1b1c1ea83f102ae 0x2433680a70046) (w 0x23602586bb025e 0xf641d180990aa5 0x1b0c33680b10012 0x134135804b0d76))))))) (q (q (q (q (q (q (w 0xa241244099811a 0x2c6030808d009a 0xeec08bc1590295 0x2c423f839d0792) (w 0x12c053862d00c2 0x181c05f808d009a 0x8c3638099044a 0x124235404d8cda)) (q (w 0x13b4019841b071e 0x24c1d885eb021e 0x24316804d00fe 0xf84046812f014e) (w 0x8c3638099044a 0x1b0c02586bb0cda 0x59c028807e8093 0x1ae40a1818b0dc6))) (q (q (w 0x8941f081570092 0x4bc02586bb0132 0x2401186c70cda 0x16a429440498d86) (w 0x67c30386bb00d6 0x6a4380866d044a 0x104c0a785eb06c2 0x1c940b3819d040e)) (q (w 0x141c10781470ed6 0x16b40de81b90a3a 0x12542b085b90b5e 0x50c2ec86e30d82) (w 0x174030816507ce 0x1af4341805100c6 0x6b436286c70012 0x1a9c00686b90046)))) (q (q (q (w 0x62025c6c30092 0x2e405e804d90e2 0x43c2f5407f8196 0x12c03f80930146) (w 0x1a9c2e287310c0e 0x1b1c02481ad0d8a 0xf9c00486c30046 0x19b4361800d0d72)) (q (w 0x97c1f882668047 0x12e2b4815e8093 0x34c06a860d0031 0x140203fc0ff0206) (w 0x2360dd818d034e 0x12fa04cc1ff03a5 0x29e232844908aa 0x14040b380530385))) (q (q (w 0x7f417f809502c2 0x50c2a280430406 0x141c0a4851d0d96 0x4400c405383a2) (w 0x154a005c0150016 0x19ec3098011844a 0x1bba00ac6fb0dba 0x17441cd837906de)) (q (w 0x6ac15486ee8163 0x10c17f40b98226 0x12542dc850703a2 0x5040bf874c8087) (w 0xe5c0ab80ab000e 0x22c283851d0aa6 0x1a05ec53b03a2 0x7441084007806e))))) (q (q (q (q (w 0xb0437f88ae806f 0x43e41983190126 0xccc05d886d0031 0x2ee248830d1146) (w 0x1bba089c0a50031 0xe141bf812f916e 0x15a402640bb8176 0x2f2026c30d025a)) (q (w 0x6240f1413f806e 0x8dc03f414183c2 0x19e005806500ce 0xc3404e812d0031) (w 0x4b605185ec80ff 0x61a0a5c00d0da1 0x1b7c33e86d30746 0x5662bf86ce82a3))) (q (q (w 0x19e40e882af01c1 0x24c03f82590db6 0xc3418d886d0632 0x57e1a1862480ff) (w 0x1bba0b0c39d0ddd 0x6020b1c3370766 0x2c22a416d8016 0x5ce00581c482e3)) (q (w 0x12d20bbc00b0489 0x2c155417d8016 0x33600580cc82ff 0x8520b7c00b02dd) (w 0x2c15c41818016 0x61e00581e48307 0x8e20c4c00b07e9 0x2c118418b8016)))) (q (q (q (w 0x4de0058136831b 0x48a08dc00b0235 0x2c3a941238016 0x2e00580a6831f) (w 0x382053c1d10a89 0x18408b419385a2 0x1261f880490776 0x1d2030c35f0795)) (q (w 0x14f429d857d0ba6 0x894030407583d6 0x1e003816680c3 0x23628c859b0119) (w 0x111c224806902d9 0x20d406a819b08da 0xfbc29880f301ea 0x9e402a4069801a))) (q (q (w 0x7040b8844080ab 0x176c03c86bf05d6 0x9fc156804f00aa 0x60c2c2809d0d3a) (w 0x3436783e510e2 0x1f0c2ab404f822a 0x1b3c1f2805100c6 0x894027861080ab)) (q (w 0x1e406686f880f3 0x7b436d814f00aa 0x1c342cf839703d6 0x744365852f0a6a) (w 0x1bdc00686cf0de2 0x11c00c40798cf2 0x112404e81b50062 0x5bc4388183047e)))))) (q (q (q (q (q (w 0x18442d481150256 0x7b41898219029e 0x1c3439283ef03d6 0x1b2c00e852f0db6) (w 0x19e400686cf03a2 0xc603f86b306b2 0x19e41cb872b01c1 0x21840bf85f50db6)) (q (w 0x1e427680310df2 0x340ac40318dee 0x1e601880478de2 0x8d40bb846f0251) (w 0x85c0518058819b 0x1be401385f50246 0x342578115019a 0x9e1f7867903a2))) (q (q (w 0x1114247883907fd 0x184438786f909ce 0x53c10c85a9004e 0x1c941f781ed03d6) (w 0x5a429786db0e1a 0x50c33c81d10d96 0x1fc359800d0d9e 0x13a013c03100f2)) (q (w 0x1b3c0e08501029e 0x57a018c00d0b22 0x1a9408180fd05f6 0x1e2c0db82190102) (w 0x1c4156814f0a02 0x1b6c13f80310bb6 0x164436781150262 0x101c38f4031801a)))) (q (q (q (w 0x1660e082eb08c6 0x189438f82c500b5 0xa1c02c85db0552 0xc437c873b046a) (w 0x32c04e80a502f2 0x2a4378859100aa 0x9c0598611022a 0x14bc3b5870d0d66)) (q (w 0x1b2c29a859f09ea 0x1fc37b800d0d9e 0x2c0ae40558cf2 0x18ec41a84a702de) (w 0x274052801904fe 0x60a005c3ef0196 0x2e08a800b0192 0x55c1ed801f06cd))) (q (q (w 0x154276800b0db6 0x1b2c29a84f50b02 0x1bdc00686cf0286 0x19e405986110152) (w 0x2e03f86b3004e 0x7e0e482430365 0x1a2023c0470015 0x7414786db0246)) (q (w 0x28c09b86cf0196 0xd3c2fa800d03e2 0x7625781150cf2 0x1ec3c281010001) (w 0x16fc29d85070e4a 0x126400e84b90b92 0x1fc35986e506b2 0x23c31240018cf2))))) (q (q (q (q (w 0x761a785f5042e 0x11636583db0089 0x105419481d70341 0xe8c022852f0b0e) (w 0x55c36582cd03de 0x7406686db01c2 0x2bc00086f904d2 0x19e405986110152)) (q (w 0x2c023807f0d66 0x14fc36b4001804e 0x1cec39a400b8266 0x166a00ec6f90dee) (w 0x1b3c2c887e302b6 0x9e17581c1001a 0x7c04140458bb6 0x8d408a80b900ce))) (q (q (w 0x3540b9401f80c6 0x47403287f701de 0x45400f80c70b0a 0x7410385f5008a) (w 0xd641ad86f90c22 0x7ec03f86b306aa 0x10e200fc6f10002 0x42c0a284610696)) (q (w 0x1161f281c105d6 0x1a7438684f50061 0x161404e852f0a6a 0x3b443881830a8a) (w 0x16340e881150002 0x17d433c802f0b46 0x1b3c1f286e50302 0x1fc37b86b3001a)))) (q (q (q (w 0x1dcc018829e808f 0x128c24f801b0b0a 0x13d40ec86d7016a 0x14bc29a85370e1a) (w 0x74407280eb0a8a 0x1142ed80630b1a 0xbc2bb85830b46 0x7f410183e50cf2)) (q (w 0x17d400686cf0002 0x1acc00f86f70302 0x1a6c37286f100fe 0xc606381828037) (w 0x1c4020825d00d9 0x1dcc04e80a50d3a 0xe5402782e30062 0x176c03180470036))) (q (q (w 0x45400f869b008a 0x1b6c2d185830aee 0x1b94017858d0342 0x19e410186f107ca) (w 0x7f4359800d0d9e 0x1fc37b81810bea 0x40fd801d0002 0xbc402f85848037)) (q (w 0x176c312877300ee 0x28c10b80270a62 0x17d408a86f103f6 0x6e000801b040e) (w 0x89403080e901f1 0x1d200ec1d10166 0x19e40e880b3044a 0x1a6c37c85910286)))))))) (q (q (q (q (q (q (q (w 0x184400f86b30de2 0x1fc00686cf0036 0x7ec37b872d004f 0x1c5c0cb40318002) (w 0x10bc164862501e6 0x123c263845d041a 0xc1c19540418db6 0x165c02082e504e6)) (q (w 0x1c7425682190ab6 0x159c2cd808d0116 0x1024290815b0a7a 0x28c10b86cf0b22) (w 0x7ec372869b001a 0x8140ff801f0de2 0xc410385f5023e 0x2cc0e880270002))) (q (q (w 0x1fc359801b0c22 0x1bc068401b8cf2 0x7407c80fb05d2 0x176c05982250406) (w 0x47c09286110bea 0x1b9434d8107022a 0x6c276812b0592 0xd6437b800103f6)) (q (w 0x74403f86b30df2 0x119c45f86da803b 0x6dc268811b04aa 0x62c12380db0952) (w 0x4ac17780330d9e 0x11c43a886da803f 0x4ac00f82190476 0x7aa00fc0330d9e)))) (q (q (q (w 0x2cc112810901ce 0x1b3c276801f0c22 0x40fd86f70066 0x1acc37c83590036) (w 0x7600e81d100fe 0x7e05187171125 0x7c2fa801d0cf1 0x7637b801b09da)) (q (w 0x101c36d81ef0cf1 0x1b3c00e874702fe 0x40fd86f70066 0x20ec1cb401d8036) (w 0x53c41f401f8342 0x1b6c05685a90ba6 0xb240e8845b003e 0x18bc147803c804f))) (q (q (w 0x120c245819b063a 0xc4404880ef00e6 0x2a406584d101a6 0x1b3c2988625004e) (w 0x47c00680a3042e 0x12bc00d81fb0df2 0x12641ac82070bea 0x1be400584ad0b2e)) (q (w 0x1b94102807f0d66 0x2e000801d03fe 0x184411286370e1d 0x7403f86b30016) (w 0x1f92005c6790df2 0x6642354027826e 0xfbc222817d001e 0x1844059801f0db6))))) (q (q (q (q (w 0x3405186cf004e 0x47c27386790d66 0x8142fa800b00fe 0x74257820703fe) (w 0x600081fb0036 0x2c2005c09d0225 0x534361400f89d2 0x64c378401b8002)) (q (w 0x7434f86f6803b 0x762fa800101ee 0x171400fc0170ded 0x4361801d0c22) (w 0x19e403f86b30df2 0x161411e810c803b 0x90407940278142 0xe6405b80d7004e))) (q (q (w 0x436181210736 0x400f86c2804f 0x9c10b837a803f 0x19e400f85c50c22) (w 0x1b0c03f86b30df2 0x6e00d801d0002 0x1b0c00ec127001d 0x78a000c01b0002)) (q (w 0x1b2200dc1df0b76 0x5042a9401f801a 0x21c2fb402783a2 0xce00b86b48063) (w 0x1ada01ec0250df5 0x2ec33e40398072 0x2ec35a40418cd6 0x2ec30a40458df6)))) (q (q (q (w 0x2ec36340478c0a 0x4ec33d404f8d4e 0x7ac01d802080ab 0x860e8821d033a) (w 0x1b1a019c0330d4d 0x11401980bb002e 0x1b4c05d86a8802f 0x16607886ac808b)) (q (w 0xca02dc2c70631 0xb4265405f804a 0x1bba016c43d02a6 0x192438b802b05fa) (w 0x4e43d3402b8352 0x1dac392879900ae 0x16bc2d682b30e22 0x10c41ee8135092a))) (q (q (w 0x15e24c800108b6 0x17b4015c1110055 0x1cc41fc40618c12 0xe5c410840280c7) (w 0x93433d406582ea 0x1a619d800080cf 0x1b605f821f02c1 0x33a037c6fd0001)) (q (w 0x2ac14684a103fa 0x89404581eb0086 0x14ec2d780df03a2 0x1c600084950b72) (w 0x7e1f083e7003d 0x1aec33680110c0d 0x28c0bd4011809e 0x1c42f6404f823e)))))) (q (q (q (q (q (w 0x9641d2866f0c12 0x1c401340738f3e 0x16e4283853b0e1e 0x1d52013c5ad0e4a) (w 0x17c42038015101e 0x178c0a1850f0d22 0x1d605d80df0cde 0x1d40ea80270c11)) (q (w 0x15f428380730126 0x14ec00885af0e22 0xa8401a83230b72 0x1c94016800d0232) (w 0x2ec24a85ad0ed6 0x9f4060833106aa 0x9e22d804f0002 0x9c02281d50081))) (q (q (w 0x16bc2be85b90646 0x424a85ad0ed6 0x13c2f74027801a 0x182c36f867100e2) (w 0xcc41aa8119004e 0x16b4392827d0182 0x9e00080bb092a 0xb61d281750cdd)) (q (w 0x182c33880710bdd 0xc6c0498151005a 0xa5c12c830d030e 0x34013800507e6) (w 0x9f419883550232 0x16bc2be80c100ba 0x2ec24a85ad0e4a 0x89430440278002)))) (q (q (q (w 0x16e429d855303aa 0x16b43b585af0afa 0x964005879e805b 0x34016866f074a) (w 0x424a85af0afa 0x16e429d8064805b 0x424a85ad0ed6 0xcb43c240358862)) (q (w 0x10405e8157027a 0xc8c01686ed008e 0x12542dc85070a3a 0x1582016c0010176) (w 0x5ac065818500a2 0xa3400c87850136 0x2a4055811f0052 0x1b5c18985ef0076))) (q (q (w 0xfc3878071044a 0x1b7c33886d506be 0x44013802d0c16 0x141c29d832301be) (w 0x12542d687250b72 0x4602680010176 0x11f406c4027829a 0xa419b8163031e)) (q (w 0xd5405486210662 0x89438185ef0e36 0xd430586d500e2 0x1409385ad0e4a) (w 0x16e429d8015004e 0x93400080bb092a 0x15c33840298022 0x1401486730bfe))))) (q (q (q (q (w 0x16e429d8015004e 0x93400080bb092a 0x4fc02040298022 0xa437680470dbe) (w 0x141c29d8323002a 0x405d84950b72 0x22200ac011049a 0x416185bd0186)) (q (w 0xa61e880b70ad2 0x1cfc1aa84890fa9 0x1c6c0a780a91082 0xb613d84930f16) (w 0x89430482a50c25 0x12c0d28259005a 0x16e429d8029000a 0x16b439285af0afa))) (q (q (w 0x93400080bb092a 0x4400a83d1016e 0x19bc3c78706805b 0x19c013804b034a) (w 0x12542d7857d005a 0xf4405b80010176 0xa92013c011002a 0x12c0d2804504b2)) (q (w 0x5c0208029000a 0x541e880b7004e 0x16bc2be80110722 0x405d8323092a) (w 0x460268001003e 0x28c377877300d5 0x52a00ac21710e2 0x24c3778545021e)))) (q (q (q (w 0x1d240bd847d0702 0x4410f8115018a 0x1d6200bc30d03a2 0x16e428380170016) (w 0x17bc0ea85ec802f 0x3400a80170d22 0x16e4008821f017e 0x1dac2d787110afa)) (q (w 0x8f40c640158b5a 0x1d2400c80dd01fe 0x1bbc23f8381076e 0x2ec02483f100da) (w 0x4410f8115017e 0x400a8494802f 0x87c281812e8033 0x19c41d282590022))) (q (q (w 0x15f400b80190cde 0x6600084950b5e 0x19b435d81d50d71 0x15f42dc80170032) (w 0x12542d6876b0b5e 0x5435d40198002 0x140008495006a 0xc3402d80e2802b)) (q (w 0x424a85af0afa 0x5600c80150ce2 0x1040ea800d0089 0x16e419180150dbe) (w 0x16b43b585af0afa 0x226c00080bb092a 0x4e0098011017e 0xfa4002801705bd))))))) (q (q (q (q (q (w 0x6243af40158002 0x15a413d873f00da 0x2fc1ea80150926 0x184a008c0130022) (w 0x440008605004a 0xc405481868027 0x14ec11280710e36 0x4402c84950b72)) (q (w 0x1f435b40158002 0x5400bc0690d6a 0x72a00ac0010022 0x1c3ca4019801a) (w 0x80c04a803b02aa 0x1b2c05381490036 0x6040e585e90286 0x4400080df001a))) (q (q (w 0x744283851d0a76 0x14ec36b80690d6a 0x4402c84950b72 0x5c00a80130002) (w 0x1e000801100aa 0x4401880a30055 0xbc0a540158002 0x1643428013002a)) (q (w 0x44019805f0046 0x424a85b90a76 0x4c00e803c8027 0x15400380230066) (w 0x1aa2003c0010022 0x2009c011001a 0x1c3c01c801302ca 0x12542d687250022)))) (q (q (q (w 0x8404c40158002 0x20a416480ac802f 0x7ec209853106ae 0x7543658165028e) (w 0x37c00682170d52 0x16b4392876b0afa 0x128c2f48499013e 0x1a4400b84fd0b26)) (q (w 0x14ec36b85af0e22 0x141c01b80110d5a 0x181400084950b72 0x1aa200bc011002a) (w 0x6e008800d02b6 0x181408a80170072 0x12542d78011002a 0x17a200ac0690002))) (q (q (w 0x1aa435880530616 0x16e406f800d0036 0x8c00084950b5e 0x5e00886ad002a) (w 0x54011814d0009 0x340968060800b 0x25404b80028037 0x16b406f82090086)) (q (w 0x74400080b50a0e 0x1a1400d85b90a76 0x16bc0ad85b90a76 0xd5444140038046) (w 0x1400188130fda 0x16d42cf85ad0e4a 0x8c0938001092a 0x1a001c017002a))))) (q (q (q (w 0x3c0824005800a 0x140ad8003024e 0x5401184950b5e 0x1bc001c0070002) (w 0x21410740058022 0x16bc00280e30616 0x1c2578001092a 0x38a002c0030cee)) (q (w 0x1c001800502b6 0xe00084950b5e 0xc1f380110031 0xf9c00940058002) (w 0x1a4003c0010006 0x462728190801f 0x4408285c500c5 0x16f4180800b0352))) (q (w 0xf5400687c105be 0xc1f380050296 0x3c01180070002 0x400183e701c6) (w 0x12 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h76 h92 h96 h100 h106 h110 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2518449 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1510,(R u101 (R u85 Z2742 85) 101),Z3967⟩,⟨Z404,Z1808,(R u121 Z2937 121),Z4084⟩,⟨Z774,(R u100 Z2054 100),Z3328,Z774⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2421,Z3780,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1570,Z2793,Z3990⟩,⟨(R u76 Z496 76),(R u101 Z1889 101),(R u57 Z3118 57),Z4100⟩,⟨(R u76 Z816 76),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3519,(R u76 Z816 76)⟩,⟨(R u21 Z1133 21),Z2488,Z3830,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u92 Z1645 92) 96),Z2830,(R Z4011 u124 124)⟩,⟨(R u76 Z547 76),(R u101 Z1937 101),(R (R Z3207 u110 110) u122 122),Z4137⟩,⟨(R u20 Z897 20),(R u101 Z2316 101),Z3577,(R u20 Z897 20)⟩,⟨(R u20 Z1201 20),(R Z2616 u59 59),Z3874,(R u20 Z1201 20)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u106 (R u100 Z1752 100) 106),(R Z2884 u64 64),(R (R Z4047 u90 90) u124 124)⟩,⟨(R Z666 u69 69),Z2009,Z3293,Z4154⟩,⟨(R u20 Z990 20),Z2394,Z3665,(R u20 Z990 20)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u20 Z2656 20),(R Z3944 u90 90),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1520,Z2764,Z3973⟩,⟨(R u65 Z434 65),(R u100 Z1848 100),(R u121 Z2942 121),Z4088⟩,⟨Z781,(R u57 Z2080 57),Z3341,Z781⟩,⟨(R u21 Z1081 21),Z2427,Z3787,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1574 u32 32),Z2802,Z3998⟩,⟨Z512,(R u101 Z1895 101),(R u121 Z3138 121),Z4125⟩,⟨Z830,Z2185,Z3525,Z830⟩,⟨(R u21 Z1143 21),Z2541,Z3841,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1659,Z2839,Z4015⟩,⟨(R u92 (R u76 Z605 76) 92),Z1958,Z3225,Z4141⟩,⟨Z903,(R Z2325 u110 110),Z3598,Z903⟩,⟨(R u96 Z1222 96),Z2641,Z3879,(R u96 Z1222 96)⟩⟩,⟨⟨Z293,(R u106 Z1758 106),Z2906,(R Z4052 u91 91)⟩,⟨Z681,Z2026,(R u96 Z3300 96),Z4158⟩,⟨(R (R u20 Z1014 20) u28 28),Z2402,Z3724,(R (R u20 Z1014 20) u28 28)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u20 Z2665 20),Z3951,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1530 96),Z2768,(R Z3978 u124 124)⟩,⟨Z455,(R (R u100 Z1865 100) u108 108),(R u121 Z3037 121),Z4092⟩,⟨Z807,(R u121 (R u106 Z2100 106) 121),Z3417,Z807⟩,⟨(R u85 Z1106 85),Z2435,Z3816,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1587 96),Z2811,Z4002⟩,⟨Z529,(R u37 Z1906 37),Z3167,Z4129⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2218 u108 108),Z3564,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1170 85),(R Z2567 u58 58),Z3860,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1678 1) 37),Z2850,(R Z4037 u90 90)⟩,⟨Z622,(R u37 Z1969 37),(R (R Z3236 u59 59) u64 64),Z4146⟩,⟨(R u20 Z941 20),Z2349,Z3635,(R u20 Z941 20)⟩,⟨(R u57 Z1239 57),Z2645,Z3883,(R u57 Z1239 57)⟩⟩,⟨⟨Z331,(R Z1787 u36 36),Z2910,(R Z4058 u91 91)⟩,⟨(R Z719 u110 110),(R u100 Z2044 100),(R u96 Z3310 96),(R Z4162 u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2412,Z3756,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u21 Z1462 21),(R u100 Z2685 100),Z3956,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1553,Z2778,(R Z3984 u90 90)⟩,⟨(R (R Z481 u12 12) u42 42),(R (R u100 Z1869 100) u108 108),(R u57 Z3106 57),Z4096⟩,⟨(R u96 Z811 96),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3509,(R u96 Z811 96)⟩,⟨(R u85 Z1111 85),(R (R Z2483 u108 108) u110 110),Z3826,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1599,Z2815,Z4007⟩,⟨(R u76 Z539 76),(R u37 Z1911 37),(R (R Z3181 u58 58) u64 64),Z4133⟩,⟨(R u85 (R u65 Z875 65) 85),Z2222,Z3570,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u20 Z1188 20),(R Z2592 u122 122),Z3864,(R u20 Z1188 20)⟩⟩,⟨⟨(R u76 Z172 76),Z1712,Z2858,(R Z4043 u90 90)⟩,⟨Z651,(R u101 Z1987 101),Z3261,Z4150⟩,⟨(R u20 Z946 20),Z2388,Z3642,(R u20 Z946 20)⟩,⟨(R u57 Z1251 57),Z2649,Z3909,(R u57 Z1251 57)⟩⟩,⟨⟨Z343,(R u100 Z1798 100),(R u57 Z2927 57),(R (R Z4062 u91 91) u124 124)⟩,⟨Z747,(R u100 Z2049 100),Z3322,(R Z4166 u124 124)⟩,⟨(R u85 Z1065 85),Z2416,Z3773,(R u85 Z1065 85)⟩,⟨Z1496,(R u37 (R u21 Z2716 21) 37),Z3961,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1517,(R u101 (R u85 Z2745 85) 101),Z3968⟩,⟨Z405,Z1811,(R u121 Z2938 121),Z4085⟩,⟨Z775,(R u100 Z2055 100),Z3330,Z775⟩,⟨(R u21 Z1077 21),Z2424,Z3783,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1571,Z2794,Z3991⟩,⟨(R u106 (R u76 Z498 76) 106),(R u101 Z1891 101),(R u57 Z3124 57),Z4101⟩,⟨(R u96 Z819 96),Z2170,Z3521,(R u96 Z819 96)⟩,⟨(R u21 Z1140 21),(R u57 Z2490 57),Z3832,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1650 92) 96),Z2832,(R Z4012 u124 124)⟩,⟨Z551,(R u101 Z1938 101),(R (R Z3209 u110 110) u122 122),(R Z4138 u124 124)⟩,⟨(R u20 Z898 20),(R u101 Z2317 101),Z3578,(R u20 Z898 20)⟩,⟨(R Z1206 u32 32),(R Z2618 u59 59),Z3875,(R Z1206 u32 32)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u106 (R u100 Z1753 100) 106),(R Z2885 u64 64),(R Z4048 u90 90)⟩,⟨(R Z669 u69 69),Z2011,(R u96 Z3294 96),Z4155⟩,⟨(R u20 Z995 20),Z2398,Z3668,(R u20 Z995 20)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2658,(R Z3945 u91 91),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1521 u32 32),Z2765,Z3974⟩,⟨(R u65 Z437 65),(R u100 Z1851 100),(R u121 Z2943 121),Z4089⟩,⟨Z792,(R u57 Z2083 57),Z3351,Z792⟩,⟨(R u21 Z1085 21),Z2428,Z3789,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1577 u32 32),Z2803,Z3999⟩,⟨Z524,(R u101 Z1898 101),(R u121 Z3143 121),Z4126⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2196 u59 59),Z3540,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1144 21),(R Z2562 u58 58),Z3854,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1666 1) 37),Z2840,Z4016⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 Z1959 37),(R (R Z3232 u59 59) u64 64),Z4143⟩,⟨(R (R Z930 u84 84) u90 90),Z2333,Z3602,(R (R Z930 u84 84) u90 90)⟩,⟨(R u96 Z1223 96),Z2642,Z3880,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1765,Z2907,(R Z4055 u91 91)⟩,⟨Z683,Z2031,Z3304,Z4159⟩,⟨(R (R u20 Z1015 20) u28 28),Z2406,Z3726,(R (R u20 Z1015 20) u28 28)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2674,Z3952,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1540 96),Z2770,Z3979⟩,⟨Z459,(R (R u100 Z1866 100) u108 108),(R u121 Z3039 121),Z4093⟩,⟨(R u76 Z808 76),(R u121 Z2102 121),Z3427,(R u76 Z808 76)⟩,⟨(R u85 Z1107 85),Z2437,Z3820,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1588 96),Z2812,Z4003⟩,⟨Z531,(R u37 Z1907 37),Z3178,(R Z4130 u124 124)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2219 u108 108),Z3566,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1171 85),(R Z2588 u122 122),Z3861,(R u85 Z1171 85)⟩⟩,⟨⟨(R u20 Z147 20),(R u101 (R u65 Z1692 65) 101),Z2853,(R Z4040 u90 90)⟩,⟨Z645,(R u37 Z1970 37),Z3258,Z4147⟩,⟨(R u20 Z943 20),(R Z2351 u42 42),Z3637,(R u20 Z943 20)⟩,⟨(R u57 Z1242 57),Z2646,Z3886,(R u57 Z1242 57)⟩⟩,⟨⟨Z333,(R Z1788 u36 36),Z2911,(R Z4059 u91 91)⟩,⟨(R Z720 u110 110),Z2045,Z3317,Z4163⟩,⟨(R u85 Z1060 85),Z2413,Z3758,(R u85 Z1060 85)⟩,⟨Z1470,(R (R Z2695 u84 84) u124 124),Z3957,Z1470⟩⟩⟩,⟨⟨⟨Z35,Z1565,Z2790,(R Z3985 u91 91)⟩,⟨(R u76 Z486 76),(R (R u100 Z1870 100) u108 108),(R u57 Z3111 57),(R Z4097 u124 124)⟩,⟨(R u96 Z813 96),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3512,(R u96 Z813 96)⟩,⟨(R u85 Z1112 85),(R (R Z2484 u108 108) u110 110),Z3827,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1637 92) 96),Z2823,Z4008⟩,⟨(R u76 Z542 76),(R u101 Z1932 101),(R (R Z3184 u58 58) u64 64),Z4134⟩,⟨Z883,(R u44 Z2229 44),Z3572,Z883⟩,⟨(R u20 Z1189 20),(R Z2593 u122 122),Z3866,(R u20 Z1189 20)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1734 u36 36) u42 42),Z2859,(R Z4044 u90 90)⟩,⟨Z656,(R u101 Z1998 101),Z3262,(R Z4151 u124 124)⟩,⟨Z954,Z2389,Z3651,Z954⟩,⟨(R u121 Z1280 121),(R u20 Z2651 20),(R Z3915 u124 124),(R u121 Z1280 121)⟩⟩,⟨⟨Z344,(R u100 Z1799 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4063 u91 91)⟩,⟨Z749,(R u100 Z2050 100),Z3323,Z4167⟩,⟨(R u85 Z1066 85),Z2417,Z3775,(R u85 Z1066 85)⟩,⟨Z1500,(R u37 (R u21 Z2719 21) 37),Z3962,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1518,(R u101 (R u85 Z2746 85) 101),Z3971⟩,⟨(R u1 Z408 1),Z1817,(R u121 Z2939 121),Z4086⟩,⟨Z776,Z2064,Z3331,Z776⟩,⟨(R u21 Z1078 21),Z2425,Z3784,(R u21 Z1078 21)⟩⟩,⟨⟨Z61,Z1572,Z2796,Z3992⟩,⟨(R u106 (R u76 Z500 76) 106),(R u101 Z1892 101),(R u121 Z3132 121),Z4102⟩,⟨(R u96 (R u76 Z820 76) 96),(R u44 Z2179 44),Z3522,(R u96 (R u76 Z820 76) 96)⟩,⟨(R u21 Z1141 21),Z2511,Z3833,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1651 92) 96),Z2837,Z4013⟩,⟨Z556,(R u101 Z1941 101),(R (R Z3210 u110 110) u122 122),Z4139⟩,⟨(R u20 Z899 20),(R u101 Z2320 101),Z3579,(R u20 Z899 20)⟩,⟨(R u96 Z1216 96),(R Z2619 u59 59),Z3876,(R u96 Z1216 96)⟩⟩,⟨⟨Z284,(R u100 Z1754 100),Z2888,(R Z4049 u90 90)⟩,⟨Z674,Z2019,Z3298,(R Z4156 u124 124)⟩,⟨(R (R u20 Z1011 20) u28 28),Z2399,Z3670,(R (R u20 Z1011 20) u28 28)⟩,⟨(R Z1313 u58 58),(R u20 Z2660 20),Z3947,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1524 u32 32),Z2766,Z3976⟩,⟨(R u65 Z440 65),(R u100 Z1854 100),(R (R u121 Z2945 121) u122 122),Z4090⟩,⟨(R u76 Z804 76),(R u121 (R u106 Z2093 106) 121),Z3408,(R u76 Z804 76)⟩,⟨(R u85 Z1103 85),Z2432,Z3792,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1582 96),Z2804,Z4000⟩,⟨Z525,(R u101 Z1901 101),(R u121 Z3144 121),Z4127⟩,⟨(R u21 (R u1 Z842 1) 21),Z2214,Z3545,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1154,(R Z2563 u58 58),Z3858,Z1154⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1672 1) 37),Z2841,(R (R Z4034 u90 90) u91 91)⟩,⟨Z619,(R u37 Z1960 37),(R (R Z3233 u59 59) u64 64),Z4144⟩,⟨(R Z932 u84 84),Z2339,Z3606,(R Z932 u84 84)⟩,⟨(R u96 Z1228 96),Z2643,Z3881,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z298 u69 69),Z1782,Z2908,(R Z4056 u91 91)⟩,⟨Z690,(R u100 Z2042 100),(R u96 Z3305 96),Z4160⟩,⟨(R u21 Z1049 21),Z2409,Z3742,(R u21 Z1049 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u100 Z2676 100),Z3953,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1541 96),Z2771,Z3980⟩,⟨Z465,(R u100 Z1867 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4094⟩,⟨(R u96 (R u76 Z809 76) 96),(R u121 Z2106 121),Z3465,(R u96 (R u76 Z809 76) 96)⟩,⟨(R u85 Z1108 85),(R Z2459 u64 64),Z3823,(R u85 Z1108 85)⟩⟩,⟨⟨Z88,(R u96 Z1589 96),Z2813,Z4004⟩,⟨Z532,(R u37 Z1908 37),(R (R Z3179 u58 58) u64 64),Z4131⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2220 u108 108),Z3568,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1180,(R Z2589 u122 122),Z3862,Z1180⟩⟩,⟨⟨(R u20 Z153 20),(R u101 (R u65 Z1698 65) 101),Z2855,(R Z4041 u90 90)⟩,⟨Z647,(R u101 Z1985 101),Z3259,Z4148⟩,⟨(R u20 Z944 20),Z2382,Z3639,(R u20 Z944 20)⟩,⟨(R u57 Z1245 57),Z2647,(R Z3901 u90 90),(R u57 Z1245 57)⟩⟩,⟨⟨Z334,(R u100 Z1796 100),(R u57 Z2923 57),(R Z4060 u91 91)⟩,⟨(R Z723 u110 110),Z2046,Z3318,Z4164⟩,⟨(R u85 Z1061 85),Z2414,Z3763,(R u85 Z1061 85)⟩,⟨(R u85 Z1475 85),Z2700,(R Z3958 u124 124),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1566,Z2791,(R Z3986 u91 91)⟩,⟨(R u106 (R u76 Z489 76) 106),(R u37 Z1878 37),(R u57 Z3112 57),(R Z4098 u124 124)⟩,⟨(R u76 Z814 76),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3515,(R u76 Z814 76)⟩,⟨(R u21 Z1130 21),(R Z2486 u108 108),Z3828,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u92 Z1639 92) 96),Z2824,Z4009⟩,⟨(R u76 Z543 76),(R u101 Z1934 101),(R (R Z3205 u110 110) u122 122),Z4135⟩,⟨(R u20 Z894 20),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3574,(R u20 Z894 20)⟩,⟨(R u20 Z1194 20),Z2594,Z3868,(R u20 Z1194 20)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u106 (R u100 Z1749 100) 106),(R Z2880 u64 64),(R Z4045 u90 90)⟩,⟨Z657,(R u101 Z1999 101),Z3263,Z4152⟩,⟨Z981,Z2390,Z3661,Z981⟩,⟨(R (R Z1282 u90 90) u91 91),Z2652,Z3941,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨Z401,(R u100 Z1800 100),(R u121 Z2935 121),(R Z4064 u91 91)⟩,⟨Z771,Z2051,Z3325,Z771⟩,⟨(R u85 Z1068 85),Z2418,Z3776,(R u85 Z1068 85)⟩,⟨Z1506,(R u37 (R u21 Z2720 21) 37),(R Z3964 u90 90),Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1519,Z2753,Z3972⟩,⟨Z429,(R u100 Z1845 100),(R u121 Z2940 121),Z4087⟩,⟨Z777,(R u57 Z2076 57),Z3339,Z777⟩,⟨(R u21 Z1080 21),Z2426,Z3786,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1573,Z2797,Z3997⟩,⟨(R u106 Z503 106),(R u101 Z1894 101),(R u121 Z3137 121),Z4124⟩,⟨(R u96 (R u76 Z822 76) 96),Z2183,Z3524,(R u96 (R u76 Z822 76) 96)⟩,⟨(R u21 Z1142 21),(R u121 Z2516 121),Z3835,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1656 96),Z2838,Z4014⟩,⟨(R u92 (R u76 Z594 76) 92),(R Z1957 u110 110),Z3211,Z4140⟩,⟨Z901,(R u101 Z2322 101),Z3591,Z901⟩,⟨(R u96 Z1217 96),(R Z2620 u59 59),Z3877,(R u96 Z1217 96)⟩⟩,⟨⟨Z287,(R u106 Z1755 106),Z2898,(R Z4051 u91 91)⟩,⟨Z677,Z2025,(R u96 Z3299 96),(R Z4157 u124 124)⟩,⟨(R (R u20 Z1013 20) u28 28),Z2401,Z3718,(R (R u20 Z1013 20) u28 28)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u20 Z2662 20),Z3948,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1529 96),Z2767,Z3977⟩,⟨(R u65 Z450 65),(R u100 Z1860 100),(R u121 Z3036 121),Z4091⟩,⟨(R u96 Z806 96),(R u121 (R u106 Z2096 106) 121),Z3412,(R u96 Z806 96)⟩,⟨(R u85 Z1105 85),Z2434,Z3810,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1583 96),Z2806,Z4001⟩,⟨Z528,(R u101 (R Z1904 u69 69) 101),Z3158,Z4128⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2217 u108 108),Z3563,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1168 85),(R Z2565 u58 58),Z3859,(R u85 Z1168 85)⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1677 1) 37),Z2842,(R Z4036 u90 90)⟩,⟨Z621,(R u37 Z1961 37),(R (R Z3234 u59 59) u64 64),(R Z4145 u124 124)⟩,⟨Z936,Z2345,Z3610,Z936⟩,⟨(R Z1231 u84 84),Z2644,Z3882,(R Z1231 u84 84)⟩⟩,⟨⟨Z308,Z1785,Z2909,(R Z4057 u91 91)⟩,⟨Z718,(R u100 Z2043 100),(R u96 Z3306 96),Z4161⟩,⟨(R u21 Z1053 21),Z2411,Z3752,(R u21 Z1053 21)⟩,⟨(R u21 Z1449 21),(R u100 Z2679 100),Z3954,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1542 96),Z2777,(R Z3983 u90 90)⟩,⟨Z476,(R (R u100 Z1868 100) u108 108),Z3105,Z4095⟩,⟨(R u76 Z810 76),(R u121 Z2109 121),Z3508,(R u76 Z810 76)⟩,⟨(R u85 Z1109 85),(R (R Z2482 u108 108) u110 110),Z3825,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1595,Z2814,Z4006⟩,⟨(R Z534 u12 12),(R u37 Z1909 37),(R (R Z3180 u58 58) u64 64),Z4132⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2221 u108 108),Z3569,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1182,(R Z2591 u122 122),Z3863,Z1182⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u101 (R u65 Z1703 65) 101),Z2856,(R Z4042 u90 90)⟩,⟨Z648,(R u101 Z1986 101),Z3260,Z4149⟩,⟨(R u20 Z945 20),Z2385,Z3641,(R u20 Z945 20)⟩,⟨(R u57 Z1248 57),Z2648,Z3908,(R u57 Z1248 57)⟩⟩,⟨⟨Z335,(R u100 Z1797 100),(R u57 Z2925 57),(R Z4061 u91 91)⟩,⟨Z724,(R u100 Z2048 100),Z3321,(R Z4165 u124 124)⟩,⟨(R u85 Z1064 85),Z2415,Z3764,(R u85 Z1064 85)⟩,⟨(R u85 Z1481 85),(R u37 (R u21 Z2710 21) 37),Z3959,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1569,Z2792,Z3989⟩,⟨(R u106 Z492 106),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4099⟩,⟨(R u96 (R u76 Z815 76) 96),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3517,(R u96 (R u76 Z815 76) 96)⟩,⟨(R u21 Z1131 21),(R (R Z2487 u108 108) u110 110),Z3829,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u92 Z1643 92) 96),Z2829,Z4010⟩,⟨(R u76 Z545 76),(R u101 Z1935 101),(R Z3206 u122 122),Z4136⟩,⟨(R u20 Z896 20),(R u101 Z2313 101),Z3575,(R u20 Z896 20)⟩,⟨(R u20 Z1195 20),(R Z2615 u59 59),Z3873,(R u20 Z1195 20)⟩⟩,⟨⟨(R u76 Z178 76),(R u100 Z1750 100),(R Z2881 u64 64),(R Z4046 u90 90)⟩,⟨(R Z665 u69 69),(R u101 Z2000 101),Z3292,Z4153⟩,⟨(R (R Z983 u84 84) u91 91),Z2392,Z3663,(R (R Z983 u84 84) u91 91)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u20 Z2654 20),Z3942,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z402,(R u100 Z1801 100),(R u121 Z2936 121),Z4083⟩,⟨Z773,Z2052,Z3327,Z773⟩,⟨(R u85 Z1073 85),Z2420,Z3778,(R u85 Z1073 85)⟩,⟨Z1507,(R u101 (R u85 Z2736 85) 101),(R Z3965 u91 91),Z1507⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
