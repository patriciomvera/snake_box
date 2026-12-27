import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116560312827956) (lf 286725) (lf 286725)) (lf 7315365933) (lf 7315497029) (lf 8389599329)) (node (node (lf 87420906365063) (lf 126458065109076) (lf 87420906365063) (lf 87420906365063)) (lf 1499191) (lf 188022327394326) (lf 3309875)) (node (lf 2214780937) (lf 139100905971885) (lf 1099008066820260036) (lf 3473761)) (node (lf 125906229469349) (lf 125908377247941) (lf 15973613744) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 14027448519) (lf 3482023)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711688373) (lf 1117015867454570708) (lf 3211583)) (node (lf 4093878299) (lf 106115691372719) (lf 9076870067985174806694) (lf 3244397)) (node (lf 88858040197222780681601030) (lf 98531217785703672605851654) (lf 2023635) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 12396644407632502292496) (lf 3424537)) (node (lf 434205) (lf 12819325107) (lf 138553499156636) (lf 3342663)) (node (lf 6509830175) (lf 4362575905) (lf 1958123) (lf 3473785)) (node (lf 57727112241161) (lf 12101532526851584983048) (lf 16443547861) (lf 12214255651))) (node (node (node (lf 4899282953) (lf 16643981379) (lf 4899282953) (lf 4899282953)) (lf 3691421747) (lf 6107619411) (lf 3424553)) (node (lf 3691175943) (lf 68723570810925) (lf 1843409) (lf 3375445)) (node (lf 123708011454621) (lf 1728707) (lf 1957999) (lf 105562780467216)) (node (lf 483373) (lf 630851) (lf 136905708437720) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 15906513101) (lf 211114555015232)) (node (node (lf 113811198713999) (lf 138552693194836) (lf 113811198713999) (lf 113811198713999)) (lf 1396146124410372118) (lf 9076770979996205891734) (lf 3506485)) (node (lf 32437673631771) (lf 1564735) (lf 9003074083391570215076) (lf 3375461)) (node (lf 125906229436549) (lf 8412634141899923931268) (lf 1007667) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 138550679928886) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 1695943) (lf 3490055)) (node (node (lf 188435) (lf 136354743648356) (lf 188435) (lf 188435)) (lf 1116998272919437480) (lf 16980386005) (lf 3375425)) (node (lf 10551681742394114621454) (lf 12953575583) (lf 66527500755017) (lf 3285391)) (node (lf 127005875314855) (lf 127008023060679) (lf 2056371) (lf 109961766567966))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 11215908654132681342992) (lf 14027448465) (lf 3244315)) (node (lf 696373) (lf 16845856923) (lf 1843407) (lf 3457353)) (node (lf 6509830173) (lf 12953575585) (lf 68726792429645) (lf 3219847)) (node (lf 10920940888539839889416) (lf 119311039013063) (lf 16712130791) (lf 14227767331))) (node (node (node (lf 110512261111943) (lf 116561655005256) (lf 110512261111943) (lf 110512261111943)) (lf 3691405331) (lf 14295916691) (lf 3162411)) (node (lf 47832447049751) (lf 106115557187741) (lf 123709622460577) (lf 3539285)) (node (lf 417827) (lf 55531042054213) (lf 16040911023) (lf 116557896908816)) (node (lf 10994736881380318609442) (lf 745539) (lf 8255135803) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 1679501) (lf 3195139)) (node (node (lf 44533509529617) (lf 14362173526) (lf 44533509529617) (lf 44533509529617)) (lf 9076653868811560468630) (lf 123709622509769) (lf 3424567)) (node (lf 10404369013426366930962) (lf 34638576148511) (lf 13208364209916567371814) (lf 3539301)) (node (lf 1368103) (lf 56630151028807) (lf 1666398938913718322) (lf 125354795368476))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 1712209) (lf 3211535)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 16980385949) (lf 3547567)) (node (lf 10671579279) (lf 105015642808479) (lf 66527500738601) (lf 3359091)) (node (lf 819750800968704134) (lf 7896134315035445444742) (lf 9224480056518695862450) (lf 125354929586206))) (node (node (node (lf 2751537159) (lf 15033983072) (lf 2751537159) (lf 2751537159)) (lf 11879686313) (lf 15101206729) (lf 3490079)) (node (lf 10182981059645553131524) (lf 35738222026781) (lf 14430101663) (lf 3195211)) (node (lf 6509830161) (lf 869299194305052832) (lf 16980484325) (lf 3539325)) (node (lf 11879653543) (lf 119311039013001) (lf 2023639) (lf 15435874339))) (node (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 186922681647172) (lf 3309867)) (node (lf 118209782145171) (lf 139100906021021) (lf 1053968771944571074) (lf 3490135)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 16040911055) (lf 126453501706256)) (node (lf 1925295) (lf 1679555) (lf 2072701) (lf 15771959336)))) (node (node (node (node (lf 303109) (lf 109963377180726) (lf 303109) (lf 303109)) (lf 3288719375) (lf 7449747535) (lf 3293443)) (node (node (lf 82209907429036952849055752) (lf 125359358771296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953510057) (lf 136904298930389) (lf 3522875)) (node (lf 102265185861787) (lf 11732412989545260630046) (lf 1108016365720846534) (lf 3506535)) (node (lf 56628540153895) (lf 56630687948871) (lf 2007251) (lf 138548935098396))) (node (node (node (lf 4765048839) (lf 126456722931776) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 44535388905489) (lf 3277077)) (node (node (lf 434195) (lf 16912449643) (lf 434195) (lf 434195)) (lf 94905178124558541550665754) (lf 16980222109) (lf 3293509)) (node (lf 35736342749213) (lf 7084410014100092207262) (lf 909419) (lf 3252619)) (node (lf 1384489) (lf 44535120453641) (lf 16712114357) (lf 136350046027806))) (node (node (node (lf 4899020805) (lf 15436636262) (lf 4899020805) (lf 4899020805)) (lf 11879653521) (lf 1728595) (lf 3211559)) (node (lf 5838659603) (lf 68723839311925) (lf 1843297) (lf 3178833)) (node (lf 106113677910161) (lf 680003) (lf 16980484269) (lf 86871082516496)) (node (lf 11879653513) (lf 972888033719779464) (lf 16577650871) (lf 98967321215016))) (node (node (node (lf 1171471) (lf 138551887888456) (lf 1171471) (lf 1171471)) (lf 1387141674136125476) (lf 1761367) (lf 3244337)) (node (lf 819742003734659206) (lf 106115557073053) (lf 13134550210374361710628) (lf 3490139)) (node (lf 55528894341157) (lf 125907840344261) (lf 15973843152) (lf 86871887822876)) (node (lf 3288703013) (lf 128656686547138) (lf 16980549869) (lf 105565196386356))))) (node (node (node (node (node (lf 286727) (lf 117659824472116) (lf 286727) (lf 286727)) (lf 11879686309) (lf 5167947789) (lf 8389599297)) (node (node (lf 96216999387271) (lf 14227955796) (lf 96216999387271) (lf 96216999387271)) (lf 34638307581975) (lf 1540278906820018198) (lf 3375413)) (node (lf 270345) (lf 139100905971869) (lf 1099008066820260004) (lf 3490145)) (node (lf 125905424130181) (lf 125907840311429) (lf 15839396016) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 1712335) (lf 3514795)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711590057) (lf 1117015867454570696) (lf 3244351)) (node (lf 12684861595) (lf 12953575607) (lf 66527500755045) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 2023603) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 13422362691) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 14027448521) (lf 3473689)) (node (lf 696349) (lf 12819325083) (lf 15101255887) (lf 3375433)) (node (lf 53330676293663) (lf 11806208975238779502624) (lf 1925347) (lf 3506553)) (node (lf 26940786647049) (lf 12101532530700077023240) (lf 16443547829) (lf 12885426211))) (node (node (node (lf 79791760605864921497911300) (lf 16644595832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959857203) (lf 5839151123) (lf 3457321)) (node (lf 5838659591) (lf 95509714830349899919622172) (lf 1843361) (lf 3391829)) (node (lf 1008911880453079184) (lf 1859779) (lf 1648378493627121710) (lf 9664225296)) (node (lf 385059) (lf 745549) (lf 2056315) (lf 109962437656616)))) (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 1679557) (lf 211114554818624)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036613654) (lf 123709622509781) (lf 3522869)) (node (lf 50029859659795) (lf 35738356244535) (lf 1099008066820014244) (lf 3391845)) (node (lf 810742502202318980) (lf 8412670172895966150788) (lf 811091) (lf 116558702215196))) (node (node (node (lf 882795696314450053) (lf 12885450816) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819243183) (lf 16040714439) (lf 3178761)) (node (node (lf 221203) (lf 138553766936676) (lf 221203) (lf 221203)) (lf 136351657132200) (lf 15101239453) (lf 3440961)) (node (lf 10551816850933027127318) (lf 105015911309471) (lf 66527500754985) (lf 3309935)) (node (lf 127004935774343) (lf 127007083520135) (lf 1859795) (lf 116558836432926))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 14027432137) (lf 3359007)) (node (lf 3557007365) (lf 9224227824150620029082) (lf 15101190303) (lf 3490121)) (node (lf 53328528777233) (lf 12953559217) (lf 68726792429613) (lf 3391869)) (node (lf 10920940892388331929608) (lf 114912455614601) (lf 16712130775) (lf 14362001443))) (node (node (node (lf 110510650499205) (lf 117661166649416) (lf 110510650499205) (lf 110510650499205)) (lf 92484965266054652776169490) (lf 14430134419) (lf 3195179)) (node (lf 47832446984199) (lf 139101174472891) (lf 1859683) (lf 3359063)) (node (lf 811043) (lf 55530236715013) (lf 1958095) (lf 117657408552976)) (node (lf 1433773) (lf 876635) (lf 2072827) (lf 125355600674856)))) (node (node (node (node (lf 106662426886276) (lf 105565330604086) (lf 106662426886276) (lf 106662426886276)) (lf 1433647) (lf 15906480269) (lf 3227907)) (node (node (lf 82208726765350394861289480) (lf 15772336214) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12953510069) (lf 136904298930391) (lf 3473719)) (node (lf 87421711769747) (lf 34638307647519) (lf 13208337187768711561254) (lf 3359079)) (node (lf 30239724216359) (lf 56630687899719) (lf 2023669) (lf 126454307012636))) (node (node (node (lf 4764852231) (lf 117660629778496) (lf 4764852231) (lf 4764852231)) (lf 16040452263) (lf 53331750412361) (lf 3293455)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 16980287693) (lf 3178821)) (node (lf 7010483411371519295630) (lf 12819292335) (lf 57731139051561) (lf 3391859)) (node (lf 1035923583082487942) (lf 8486466157489704943750) (lf 16980582645) (lf 126454441230366))) (node (node (node (lf 4899020807) (lf 15301640259) (lf 4899020807) (lf 4899020807)) (lf 12953460909) (lf 14027399313) (lf 3522847)) (node (lf 1237015) (lf 68723839311931) (lf 1761439) (lf 3244363)) (node (lf 6510092321) (lf 1597507) (lf 15906676941) (lf 3383707)) (node (lf 11342766217) (lf 972891882211819716) (lf 2023607) (lf 1925155))) (node (node (node (lf 95118293082253) (lf 13422649416) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 14564368595) (lf 3326251)) (node (lf 100615985488007) (lf 106115557138605) (lf 1876069) (lf 3539287)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 16040911023) (lf 15771762704)) (node (lf 1925307) (lf 1925325) (lf 8389615677) (lf 136350717116456)))) (node (node (node (node (lf 565253) (lf 116560447045686) (lf 565253) (lf 565253)) (lf 7449485359) (lf 5436465167) (lf 3326211)) (node (node (lf 97317584773257) (lf 126458870415456) (lf 97317584773257) (lf 97317584773257)) (lf 16711688375) (lf 136903762026697) (lf 3244349)) (node (lf 102265051635858) (lf 106115691405495) (lf 1108016365720846502) (lf 3539303)) (node (lf 56627600613383) (lf 56630151012359) (lf 2007219) (lf 10603487262))) (node (node (node (lf 79187223900077411688054791) (lf 12885778496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 35737416622121) (lf 53331750395921) (lf 3277079)) (node (node (lf 696339) (lf 16913358972) (lf 696339) (lf 696339)) (lf 12819341499) (lf 138553499222220) (lf 3342661)) (node (lf 53328528793629) (lf 1581121) (lf 876643) (lf 3375481)) (node (lf 26940786663461) (lf 57729796874249) (lf 16980549861) (lf 138549069316126))) (node (node (node (lf 2751602697) (lf 876611) (lf 2751602697) (lf 2751602697)) (lf 12953460881) (lf 5839167571) (lf 3309863)) (node (lf 2080563207) (lf 35738221912093) (lf 6510223393) (lf 3211601)) (node (lf 123705863954577) (lf 811075) (lf 15906480301) (lf 92368640737296)) (node (lf 792726454291169416) (lf 972891882211819656) (lf 2039929) (lf 100066832859176))) (node (node (node (lf 43432789794823) (lf 117661971955796) (lf 43432789794823) (lf 43432789794823)) (lf 12685058213) (lf 188022327492678) (lf 3309873)) (node (lf 963857191810515078) (lf 139101174472877) (lf 13134568224772871192612) (lf 3318163)) (node (lf 88255274378863047984037892) (lf 125908377215173) (lf 15973843120) (lf 10469269532)) (node (lf 4094042157) (lf 1679437) (lf 16980484285) (lf 12080144436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 14027432133) (lf 8389402689)) (node (node (lf 96217938927759) (lf 15772319828) (lf 96217938927759) (lf 96217938927759)) (lf 1396149973036711974) (lf 119311441748167) (lf 3391797)) (node (lf 153933775552520) (lf 139100905906333) (lf 1062975421309026468) (lf 3514795)) (node (lf 99517413499013) (lf 125908377182341) (lf 1007715) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 15772074038) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 16040730831) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711688361) (lf 1558312547387064346) (lf 3277119)) (node (lf 846764701413228684) (lf 106115691307167) (lf 57731273498697) (lf 3211631)) (node (lf 88859811120685952352403462) (lf 127007486189767) (lf 2056419) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 114912858284177) (lf 3490073)) (node (lf 434181) (lf 16845889723) (lf 1843415) (lf 3408201)) (node (lf 2214830097) (lf 12953575613) (lf 2056427) (lf 3539321)) (node (lf 10920688686960707141640) (lf 12101532530700077006856) (lf 16443416757) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 16912449603) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 6107586579) (lf 3506473)) (node (lf 5838921751) (lf 95509714816837451367415836) (lf 15101272273) (lf 3473749)) (node (lf 303139) (lf 1613893) (lf 1958119) (lf 13087408144)) (node (lf 483375) (lf 647235) (lf 8389615707) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 15906480325) (lf 3162371)) (node (node (lf 927837191354310790) (lf 125358687682646) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819292327) (lf 119311441764553) (lf 3359031)) (node (lf 50031738740763) (lf 35738356211759) (lf 1892455) (lf 3457381)) (node (lf 1026915284316102788) (lf 1630279) (lf 811059) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 1958095) (lf 3178765)) (node (node (lf 679955) (lf 15435915366) (lf 679955) (lf 679955)) (lf 136352328237224) (lf 16980385997) (lf 3506497)) (node (lf 10551816850933027127310) (lf 12819325111) (lf 57731273269289) (lf 3342703)) (node (lf 127005875364007) (lf 127008023109831) (lf 1859763) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 12953460911) (lf 15101206733) (lf 3408159)) (node (lf 5704687645) (lf 1548349) (lf 1843359) (lf 3539273)) (node (lf 53330676293661) (lf 12953559201) (lf 13429720636300764741676) (lf 3416479)) (node (lf 10920940892388331913224) (lf 119311039013061) (lf 16712130743) (lf 15033172003))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 12282405043) (lf 963886882651390098) (lf 3244331)) (node (lf 84023517546408279781031942) (lf 103916399665309) (lf 6913040483) (lf 3408215)) (node (lf 1351717) (lf 55531042086981) (lf 1958063) (lf 123154966773776)) (node (lf 1532077) (lf 12175328519692063703106) (lf 16980598971) (lf 126455112319016)))) (node (node (node (node (lf 73733) (lf 12214362166) (lf 73733) (lf 73733)) (lf 3288719399) (lf 1695823) (lf 3252619)) (node (node (lf 82209907356971112272592904) (lf 136353804124246) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12282405033) (lf 136903762043081) (lf 3506487)) (node (lf 102815008792731) (lf 11732417495893935570990) (lf 127008828350631) (lf 3408231)) (node (lf 56628003282983) (lf 47833655336967) (lf 2056437) (lf 10469859356))) (node (node (node (lf 2617434119) (lf 123158187999296) (lf 2617434119) (lf 2617434119)) (lf 16040452239) (lf 53331750412305) (lf 3490065)) (node (node (lf 945853788618670227) (lf 16643981419) (lf 945853788618670227) (lf 945853788618670227)) (lf 4228341787) (lf 14295867549) (lf 3195205)) (node (lf 1318945) (lf 12819292319) (lf 66527500509225) (lf 3506547)) (node (lf 1035927981128999046) (lf 1646665) (lf 16712114405) (lf 10604077086))) (node (node (node (lf 40134925950983) (lf 15302418532) (lf 40134925950983) (lf 40134925950983)) (lf 11879686289) (lf 15101206673) (lf 3227941)) (node (lf 2080563219) (lf 68723570860085) (lf 1695903) (lf 3293515)) (node (lf 88521357631633) (lf 565315) (lf 15906676909) (lf 3211649)) (node (lf 11879653541) (lf 7969930299079227113608) (lf 16577781975) (lf 16643981347))) (node (node (node (lf 112710479126669) (lf 15772221512) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 14564368581) (lf 3178801)) (node (lf 118209782210711) (lf 106115557138589) (lf 13134568226422340206660) (lf 3359067)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 16040960209) (lf 136349106503696)) (node (lf 128655344124076) (lf 1695939) (lf 1711436586065690684) (lf 138549740404776)))) (node (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 7449731143) (lf 3350935)) (node (node (lf 6493974569610265067656) (lf 15033262176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711606441) (lf 136904298930377) (lf 3326269)) (node (lf 102265185853586) (lf 106115691405471) (lf 1108012517094375590) (lf 3178861)) (node (lf 56628540203047) (lf 56630687883271) (lf 2056439) (lf 92369580261406))) (node (node (node (lf 9597689991) (lf 15772155968) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 53331750363153) (lf 3375385)) (node (node (lf 5704687635) (lf 138555109113976) (lf 5704687635) (lf 5704687635)) (lf 12685107355) (lf 123159531061404) (lf 3211591)) (node (lf 2214846481) (lf 35738356162593) (lf 1007723) (lf 3408249)) (node (lf 22542605918217) (lf 12101532530700077023300) (lf 16980549845) (lf 11274616867))) (node (node (node (lf 4899086345) (lf 1925187) (lf 4899086345) (lf 4899086345)) (lf 7084346957107568115856) (lf 6107603027) (lf 3375401)) (node (lf 3691241495) (lf 68723839311917) (lf 193520556703776) (lf 3244369)) (node (lf 123708011454623) (lf 1614019) (lf 139104127590573) (lf 98965710602256)) (node (lf 385069) (lf 972891882211803272) (lf 25233924200) (lf 105564391079976))) (node (node (node (lf 9961593105863934074886) (lf 123159530176596) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16443154597) (lf 188022327492630) (lf 3326257)) (node (lf 270359) (lf 139101174472861) (lf 13134568226422339960868) (lf 3375457)) (node (lf 88255274414894044026257412) (lf 117111478853765) (lf 130857723101360) (lf 92369446043676)) (node (lf 7315267629) (lf 5436448837) (lf 1139548161054703804) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 1712333) (lf 8120967233)) (node (node (lf 113810124972175) (lf 136353669906516) (lf 113810124972175) (lf 113810124972175)) (lf 1396149973036711958) (lf 14564384967) (lf 3473717)) (node (lf 1269787) (lf 7084401006900703232156) (lf 1099004218327990436) (lf 3539297)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 1007699) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 136351656640566) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 14027448463) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 15772450916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105565331554472) (lf 15101239501) (lf 3350935)) (node (lf 1302559) (lf 12953575599) (lf 57731273498665) (lf 3260783)) (node (lf 127005338443943) (lf 113812943986823) (lf 2056403) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (lf 11215841098488869093392) (lf 15101206735) (lf 3522841)) (node (lf 696325) (lf 12550824091) (lf 15101255839) (lf 3424585)) (node (lf 4362346525) (lf 12953575601) (lf 1941613) (lf 3187075)) (node (lf 10920940892388331929636) (lf 114912455614661) (lf 2040055) (lf 13422362659))) (node (node (node (lf 110510650499207) (lf 16913031292) (lf 110510650499207) (lf 110510650499207)) (lf 3959873587) (lf 14430150867) (lf 3522857)) (node (lf 47832446984211) (lf 106115557187765) (lf 15101272225) (lf 3490133)) (node (lf 319523) (lf 55530505183301) (lf 16040911055) (lf 109960827043856)) (node (lf 876603) (lf 745551) (lf 8389615675) (lf 117659019165736)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 1941709) (lf 3187075)) (node (node (lf 44531361898505) (lf 126458199326806) (lf 44531361898505) (lf 44531361898505)) (lf 12282290327) (lf 136903762043093) (lf 3408183)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 13208364209916567371846) (lf 3506533)) (node (lf 1026919682362613892) (lf 47834058006599) (lf 679987) (lf 123155772080156))) (node (node (node (lf 2617319431) (lf 109964048269376) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 1695887) (lf 3244301)) (node (node (lf 1812127763) (lf 15772467302) (lf 1812127763) (lf 1812127763)) (lf 136352328220840) (lf 15101173917) (lf 3522881)) (node (lf 10551816850933027094542) (lf 12819325087) (lf 66527500738633) (lf 3482023)) (node (lf 127005875298439) (lf 127008023044231) (lf 1728691) (lf 123155906297886))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 14027432081) (lf 3440927)) (node (lf 5704687621) (lf 35738222026805) (lf 1761487) (lf 3162443)) (node (lf 4362346513) (lf 12953460897) (lf 13429788191944845393964) (lf 3506557)) (node (lf 97318121824421) (lf 114912455598217) (lf 2023655) (lf 15301640227))) (node (node (node (lf 9887797121271134789636) (lf 125357748158536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12550840499) (lf 1744981) (lf 3260715)) (node (lf 100615985488019) (lf 139100906021045) (lf 15504023779) (lf 3473751)) (node (lf 29140078370853) (lf 55531042021381) (lf 16040714415) (lf 125353990062096)) (node (lf 1925293) (lf 1695949) (lf 2056379) (lf 11275165736)))) (node (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 5436465223) (lf 3260675)) (node (node (lf 82209907429036952849072136) (lf 138552827412566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16711606453) (lf 123709622493385) (lf 3522871)) (node (lf 86871888846994) (lf 11732417495893935505438) (lf 131407143297191) (lf 3457383)) (node (lf 30239321546759) (lf 56629748359175) (lf 2007267) (lf 136349911810076))) (node (node (node (lf 4764917767) (lf 125357211287616) (lf 4764917767) (lf 4764917767)) (lf 8781505959783715618958) (lf 53331750395977) (lf 3522833)) (node (node (lf 237587) (lf 16644923512) (lf 237587) (lf 237587)) (lf 3959840795) (lf 16980287645) (lf 3227973)) (node (lf 2214846493) (lf 12819226783) (lf 893035) (lf 3539315)) (node (lf 1035927981531652230) (lf 40136939708425) (lf 16712114389) (lf 15771877406))) (node (node (node (lf 2751537157) (lf 15435874371) (lf 2751537157) (lf 2751537157)) (lf 12953460905) (lf 8265082710607389065360) (lf 3309861)) (node (lf 3691175955) (lf 35738221977645) (lf 123159665295518) (lf 3342667)) (node (lf 106113677910173) (lf 581699) (lf 16980484301) (lf 3309953)) (node (lf 97318121808009) (lf 936859236700815496) (lf 16577781943) (lf 16912449571))) (node (node (node (lf 918828892453707908) (lf 136352864600136) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094074917) (lf 1098997070630109380) (lf 3211569)) (node (lf 118209782145159) (lf 139101174472885) (lf 13134568226422340206628) (lf 3391835)) (node (lf 55528088969221) (lf 117111747322053) (lf 16040960177) (lf 138548129792016)) (node (lf 1417261) (lf 1925327) (lf 16980599021) (lf 100067638165556)))) (node (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 3154436111) (lf 5302181903) (lf 3416479)) (node (node (lf 7674566190327676371080) (lf 15772418144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953493673) (lf 1008925627905638600) (lf 3162431)) (node (lf 1286173) (lf 12953575611) (lf 1108016365720617126) (lf 3195245)) (node (lf 56628540137479) (lf 98530627489893313900199942) (lf 2023651) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 35737416605737) (lf 12396576851988690042896) (lf 3408153)) (node (lf 237573) (lf 16845873339) (lf 138553499222172) (lf 3260743)) (node (lf 4362346527) (lf 4362592305) (lf 1941739) (lf 3449251)) (node (lf 26940786663433) (lf 12101424440460528091144) (lf 16980549813) (lf 12080021539))) (node (node (node (lf 40134926016521) (lf 1925315) (lf 40134926016521) (lf 40134926016521)) (lf 1466419) (lf 5704933395) (lf 3408169)) (node (lf 5838725143) (lf 68723839311901) (lf 1843417) (lf 3342673)) (node (lf 106113677893777) (lf 1630403) (lf 9298226494919463764140) (lf 100065222246416)) (node (lf 368675) (lf 647245) (lf 16712130777) (lf 11274838056))) (node (node (node (lf 9961593105864873598982) (lf 125358553464916) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1098981675319574692) (lf 1540278906820018198) (lf 3277107)) (node (lf 188425) (lf 103915996946589) (lf 130307497681061) (lf 3440993)) (node (lf 125905692598437) (lf 125907571875973) (lf 130857723101360) (lf 98966515908636)) (node (lf 4094009381) (lf 7315529805) (lf 137455464202430) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f245fc39308f5 0xc9c0fa48c188b6 0x1d3438548c3863e 0x189c3758480918b) (w 0x2326082863d118f 0x1b0c465c7530dd5 0x144c2c682888d87 0x188c38b8695119b)) (q (w 0x120437786f10c42 0xe4c29681990c43 0x23463a9868c919f 0x1d343a548d38c7a) (w 0x14142cb850a8e97 0x168c2d6851a8a0b 0x2356465863c8a17 0xa1a46bc58f08f9))) (q (q (w 0x236e07488d984c2 0x11fa46ec1130249 0x238622d88df81d2 0x1202471c37d08ed) (w 0x154440348e581be 0x154443f48e79022 0x16fc45e48e99112 0xc940fa48eb8b72)) (q (w 0x13b4287431d863a 0x1ffc24d8800864b 0x126c41848ed901e 0x1b82477c83f105e) (w 0x8da478c6eb0ea6 0x1cc42c848f38ada 0x16cc2f047318c4e 0x23de2db85e091eb)))) (q (q (q (w 0x1bba47cc5c90bc1 0x17fa47dc7170e5e 0x175c2f583230aca 0x23f63d087b30f76) (w 0x140247fc74d0dc5 0x1c1438149018aa2 0x17f2356c6ad0e07 0x148c44c49038bd6)) (q (w 0x241e22883da920b 0xa12484c8851185 0xa12111c223043e 0x16cc408490b8d1a) (w 0x16a42fe490d8b72 0x221a488c59b121f 0x2002489c5b30b7a 0x1b5248ac5bf0b7a))) (q (q (w 0x7a41f686710df6 0x15042b681f4922f 0x17f42bd82eb05f6 0x246e2b6857a9233) (w 0x1874339491d8aa2 0x1d3439e467383d2 0x15640fa491f8d0a 0xf6a490c32d0666)) (q (w 0x1a12491c3d9080a 0x218c00946858e9a 0x1b9c382868890c7 0x1c3439786e4924b) (w 0xcb619681f4924f 0x1b9a47ac5c711e9 0x1d4c38946e78e0a 0x19c633881e89253))))) (q (q (q (q (w 0x24ae214840b07f1 0x1aaa3d3c7a70025 0x141a330c6610e7e 0x126c2f046ab86f6) (w 0x1bfc39f86c6925b 0x24be0e885808d8f 0x1602348c73f0d21 0x184a498c1b10452)) (q (w 0x1433689338e72 0xbbc18081f4926b 0x1449986d2926f 0x98413c493387da) (w 0x1b8c3a686c49273 0x24f613082849277 0x24fe178830503e9 0x186a4a0c17509f1))) (q (q (w 0x9c405a461b8c3a 0x11c42c584f4816b 0x187630f86e30e16 0x9cc2d8461f8d8a) (w 0x1c2e38286f08dc7 0x251623d89438d2a 0x13e24a3c175038d 0x16024a4c1750a66)) (q (w 0x25361d8894b8792 0xa8c15286050ff1 0x13411781b1129f 0x20dc1b4882e92a3) (w 0x2556302881292a7 0x17824a8c0c912a1 0x154c28049578b6a 0x256e15287da92b3)))) (q (q (q (w 0x24c24aec45b08f5 0x127c1e480c9129e 0x17fc2ca85e1090e 0x13426c85c912a2) (w 0xfe2498c46f0a2e 0x16042bd84210ab6 0x156c2bc494f86be 0x7d4243849f0792)) (q (w 0x16542f783f90bc2 0xa342ff84290a8a 0x254623784d906be 0x257e2c082070af1) (w 0x172449881ad12a1 0x16542f049318a2e 0x17824a8c5ff090e 0x12024b0c5b7091e))) (q (q (w 0x10a426b49639286 0x15e44af855e92cb 0x22144a781f492cf 0x25a64a585e10b6e) (w 0xcbc21483b103a2 0xd7c11781b112ca 0x25ae23c804d09b2 0x25b611481d10361)) (q (w 0x16541d885e11296 0xd7c4b585ff0852 0x15e24b5c479009a 0x17844b482070792) (w 0x16542f783b103ea 0xd7c2ff84290a8a 0x25a61e4895e840f 0x25ac0d6828d040d)))))) (q (q (q (q (q (w 0x145c02685c908f2 0x181441842079262 0xa340d882a512d7 0x16542db85ff045e) (w 0x17bc0fa496f809a 0x126c21483b092e3 0x25bc2f0848710f6 0x17241af8931040e)) (q (w 0xa22103c517009a 0x98424089319286 0x10842c0496f81ca 0xd7c4a583b112e7) (w 0x25de06f88c892eb 0x25e63b181550f09 0x1b2a4bdc2390b01 0x25f633286cb8e0a))) (q (q (w 0x11c2323c6250c8d 0x30c3bf497f86d2 0x185430980049303 0x1856313890a8c27) (w 0x157a485c5b50a01 0x260e2bd85810812 0x4124c2c5330781 0x1844c2498780b6)) (q (w 0x1ffc1b48806930b 0x262e339872c9313 0x263641083691031 0x263e3be80610f11) (w 0x72c333c6250ccd 0x189434b49918d9a 0x264e0d381f48d2f 0x7a2312c6250d15)))) (q (q (q (w 0x19b40f4468b926a 0x24d62c682848cdb 0xfb24cac0610781 0xb9c0fa46d38da6) (w 0xbfc17681f485cf 0x266641e8783132f 0x16cc4cdc4870bc1 0x6c42f686e2933b)) (q (w 0x257c11481d103ea 0x17244ce499f8b02 0x7444a78982933b 0x2544117828d0362) (w 0x1342e4899d1176 0x16d44cd499d8a2e 0x154428149a18b92 0x26764d0899c9347))) (q (q (w 0x26862ab84070af1 0x1b224d2c8c50cbd 0x269e32186c98e5e 0x9fa4d4c0c91301) (w 0x157428149ab84be 0x26be06e828a935b 0xfe40268407133d 0x54c0a487829363)) (q (w 0x2676103899c9367 0x124dac8d30209 0x22aa306c60f0c1a 0x183e2da890d02ea) (w 0x2924dbc2a11081 0x30c3cc815508a6 0x8a43dd88790eee 0xc3c030805b0462))))) (q (q (q (q (w 0xa8c42087f50362 0x188c34a828b0542 0x20a4072847f0de2 0x116c0268191071a) (w 0x54c4db4623809e 0x189c31e86f1820a 0x188c072847f0dd6 0x116c1c682971052)) (q (w 0x198a311c99d112e 0x1bae32186638e5e 0x188c4dbc0c91021 0x26e646a847e8c47) (w 0x394130893108fd 0x26f619185fe9377 0x1202486c0c91219 0x15144b849bf81a6))) (q (q (w 0x270602d876a92e3 0x4124e1c36508e1 0x81c31149c581c2 0x25de0a089768c47) (w 0xa2a320c73f0c81 0x5b40e2473f861e 0x271e2f585fe838b 0x145c026896d0b01)) (q (w 0x16cc2f0849f0792 0x11bc4ce85c90c46 0xa344e3499d89b2 0x188c28b899d1393) (w 0xa6c40e46238b92 0x8bc4e3499d9066 0x273606f87a09397 0x21ec4e7c49b0761)))) (q (q (q (w 0x145c4e549d186be 0x25d42f049cb8b92 0x11cc4cf497588f2 0x27240d8499f8842) (w 0x172428b804d1396 0x7442d989749393 0x172428b804d1392 0xea424d887a92eb)) (q (w 0xeb424289b09393 0x13641af8885093e 0x267a242c5150a2e 0x121424789d11126) (w 0x145c02689751392 0x17242f086230a2a 0x98414444858b66 0x11fc2c782888a2b))) (q (q (w 0x267e1c2850692eb 0x4124d8c5c912c1 0x81c44449c980c2 0x5d429981c8840f) (w 0x189c34682889397 0x81a346c0dd0c4f 0x28a103c4850c46 0x269c082448580e6)) (q (w 0x269e03089ca8c47 0xd7c2f08961139d 0x172410384290b6e 0x1d4c32e4207809a) (w 0xb2416385b0939f 0x22e118808a8593 0xb9a4e8c94308fd 0x25342f042e785e6))))))) (q (q (q (q (q (q (w 0x25442ff85950852 0x25b41af81b1045e 0x253c4b8494d809a 0x7cc4c149d38a8a) (w 0xce42d985b503da 0x17fc24e84cd0bc2 0xa944e984290762 0x17244b6894d034e)) (q (w 0x274e026835f0a2e 0x207c445896f1009 0xa8c1c6819113a6 0x172428b8207129a) (w 0x2756064887c93a7 0x274c4b084c5100a 0x145c2e4894d0546 0x25a41d8494d840e))) (q (q (w 0x16544b884290bc2 0x6b414689510bfe 0x1341af85c9129a 0x25f41e045178a2e) (w 0x253603083690396 0x13da4a8c667038d 0x10242bd49698b1a 0x26d44d744098b02)) (q (w 0xe9424f497d81ba 0x1840e549d3875a 0x2766061878093af 0x14724edc0850149) (w 0xf124eec5c909de 0x11ac244493b9276 0x1d9a4efc5d901e2 0x20024f0c06100b6)))) (q (q (q (w 0x27962db89e39352 0xba617482f903e9 0x1ad24f3c3650a11 0x23ec23f46b58e92) (w 0x27ae2c5851293d3 0xf024f6c45107b9 0x13bc28d46c38d86 0x249e49384f493df)) (q (w 0x1c5a4f8c5470bf9 0x273c38947178e5e 0x273e47884708e27 0x11fa386c72f0e19) (w 0x232c39d472f93d6 0x45416549f38902 0x14d4295887093eb 0x27e62a885fc93ef))) (q (q (w 0x17fa4fdc0430a39 0x173c29089fd8b4a 0x28062b2852093ff 0x1da501c4510b01) (w 0x186c00240778826 0x28160cc88b08c37 0x281e27785d50a39 0x26f62ca85931379)) (q (w 0xcb2040c0810149 0x15842ff432d8666 0x282e27685109413 0x1aba15fc2bf0b61) (w 0x13b428946af8d62 0x17fa507c393141b 0x11404e4a1192e2 0xde42804a138082))))) (q (q (q (q (w 0xbac0fa4a158aa6 0x13bc28c4a1785f6 0x194e35886529433 0x286e3dd80e91051) (w 0x28763d980e91045 0x82601282090319 0xeca022c0450115 0xd8c278408b86be)) (q (w 0xec61af83b08767 0xe2a236c36108d9 0xd741c3438b86ba 0xe261ae8388870f) (w 0x2582278c53f0abd 0x16cc307455f8b96 0x153e29b854e8c1f 0x6822a6c5370a99))) (q (q (w 0x59c0d241a182ce 0x68e0b381a2834b 0xdd2135c16904d5 0xd541b9437586aa) (w 0xe7e1ab839e86e7 0xe821d1c3570745 0x14e42b143a186ae 0xdc61aa83708ac7)) (q (w 0x5f20bdc16502f5 0x1704355417d82ca 0x25862dd89ac8d57 0x283a4cfc5c1133d) (w 0x3a439f49ad8a4a 0x24ae1ae892a941f 0x25324a7c1ef129d 0x16e44f2494d8a66)))) (q (q (q (w 0x186630c800493cb 0x12308c6110009 0x18a401d40058c2e 0x185e33481e88077) (w 0x7a2314c66b03d1 0x19fc13541e98cde 0x9ae340826a8cd3 0xfb215cc6990571)) (q (w 0x1b441f6466b8d9e 0x19fe36a83ec8cdf 0x12921f6c6d707d9 0x1bdc25246818dea) (w 0x129637c84a48d33 0x1642367c7330b21 0x1cd42c846d18e6e 0x192e3a9864a8b23))) (q (q (w 0x1a62340c7530d01 0x1d3436746998e9a 0x18d638286348d9f 0x1942322c7050c89) (w 0x1c1401d46518e0a 0x129638284a48077 0xae231bc6b10c6d 0x1d1c34f42b98d62)) (q (w 0x185e3a386168d3f 0x1c7a335c7470cd5 0x1d2430846b18e92 0x18a63a486288c23) (w 0x1952337c7490cdd 0x1ce435b46558e72 0x1b5639487268d6f 0x1235fc7290d7d)))))) (q (q (q (q (q (w 0x1ca40f440058e52 0x18ce37d863283d3 0x186235cc6fb0d71 0x1bec33f46198df6) (w 0x1a76353869c8cff 0x4a33ec6a70cf9 0xfd400946a790be 0xd861b0801287eb)) (q (w 0x4a1aec35d0025 0xd4c00946d78f8a 0xd7e1af801286a7 0x4a1b1c3630025) (w 0x1f8400943f187e2 0x1bde42a80128deb 0x4a37cc8450025 0x20b400946fb9092))) (q (q (w 0x1c7e43380128e0b 0x4a393c84d0025 0x21640094729902e 0x1cd642880128e67) (w 0x4a39bc7fd0025 0x1e1c00947398eca 0x4600883f88027 0xfe2005c00b07f1)) (q (w 0xdec1ee400f801e 0x840c643f988a2 0x3c00888628e8f 0xa1a3a4c8b70016) (w 0x14723a6c30f01d2 0x1a5c14347538bae 0x154c22685788ecb 0x1f16264800e8f0f)))) (q (q (q (w 0x14dc0fe8401122d 0x20223f0c4f709f2 0x15ea3fec7ff0726 0xc3c40c48178aca) (w 0x14bc403482d8f52 0x14bc43c48458ffe 0x69c4b848499156 0x205c2ff851b0aaa)) (q (w 0x69e27785cf0aca 0x13bc2b281a90a35 0x83c05341a98ba6 0x21460698488909b) (w 0x24ca42ac6b306e1 0xa1a42cc45f08ba 0x66c345485f92d2 0x13c0534195832a))) (q (q (w 0x6e40b68209039a 0x245e06b861290cf 0x282a057c0af021d 0x9bc4fa410f8332) (w 0x41414181ca92d3 0x5dc133868a8507 0x71a50fc1c9050a 0xa0a510c16702ca)) (q (w 0x18ea141c6670c8e 0x186a511c0ed000a 0x41406380bb01c2 0x15c028861a944b) (w 0xa1a513c0bb144a 0x28ae06b8a2984d2 0x240a516c293104d 0x214c27a8a2f8a8e))))) (q (q (q (q (w 0x1e82518c35506b6 0x1d22519c3230652 0x17444e38a35885a 0x28e62c78286946f) (w 0x41231cc0050c71 0x5dc1b84a3b81ba 0x144a51ec4f509ee 0x103c51b4a3f8332)) (q (w 0x103c3a44a379206 0x1d22521c9031483 0x2dc30c44d189a2 0x3c0088704948b) (w 0x4040e44a478016 0x59c0b481650512 0xf12080c6670d2e 0xa22524c06106d2))) (q (q (w 0x1ac0534a4b832e 0x19c0404a4d80e2 0x293e19483508103 0x5244d982930f01) (w 0x14406d810494a3 0x5ac27b87ce94a7 0x38448b4a5582ca 0x57c0ab8758922f)) (q (w 0x295e06e82868eb3 0x184a52cc6530255 0x1a9252dc0c70176 0x7a6159831703d2) (w 0x238a352c30906a1 0xd5423848e38b8a 0x15644814a5d86b2 0x9fc13682ac94bf)))) (q (q (q (w 0x298e2ac88c294c3 0x293a532c0c30f05 0x1ac433b4a6782ae 0x7f41ff82490a9e) (w 0x19ac38e854e94d3 0x12dc3d54a6b8a6e 0x92430b867494db 0x29c600d84fc94df)) (q (w 0x1ad4337835b1479 0xa12539c43f0db6 0x13d427e858d0376 0x1cf446287450d2e) (w 0x29de0fe854e94eb 0x6c1b8861b0d75 0x16fc5174a7986aa 0x14ec51e4a7b85ee))) (q (q (w 0x1ad43588a7714e6 0xa2253ec43f0db6 0x191c34b8105037e 0x29c60bb8a7094ff) (w 0x29fc06b80e10c22 0x29dc52a8a3d0b1a 0x1b6c1f486b50d62 0x23143a2843f14fa)) (q (w 0xd544c246b18e7a 0x5b44d54a7d86ae 0x2a0e29d84f69503 0x2a162a08233126d) (w 0xbd41498a4f0f41 0x85c10a828a950f 0x59c0b281c89513 0x11744bf843e9517)))))))) (q (q (q (q (q (q (q (w 0x15241b6861c951b 0x2a460ac8a4e951f 0x35406d81770c25 0x10fc03081050392) (w 0x36e33586d30db2 0x1e8a068c63901a1 0xdc289463989a6 0x86c10a8a0a8cd7)) (q (w 0x18440708a7e8db3 0x924537867704ce 0x2a5638687409527 0x2a5e27685dd09ee) (w 0x186a54cc2931055 0x70c0bb81050152 0xbdc17a87989537 0xd601a866a953b))) (q (q (w 0xd6c4328a7b09e9 0x1cf42ee466b86aa 0x19143a185dc953f 0x41432387449543) (w 0x2a9606e8aa38bba 0x294609a8a8714a1 0x288a47ec4d311f9 0x70c08280350152)) (q (w 0x13d427b83550036 0x1b6426e8a6914aa 0x191c46289290e06 0x1d1439e873b0e86) (w 0x294447e84ed0bba 0x143a511c2390c72 0x1b5435f8563073e 0x10f421a80ed0c76)))) (q (q (q (w 0x41426e80350152 0x1d0c32389290e06 0x13b42ee87450e76 0x288c02d823d11fa) (w 0x3b611c863914a2 0x1eec31dca6d0ef1 0x1afe54e83510652 0x7f40fc831710bd)) (q (w 0x1a8c33c824903c2 0x12dc41846d59512 0x4d435f88411366 0x1a7c33a46bf8292) (w 0x7e41338249062e 0x65c14581c90512 0x2a2436a8a5b0206 0x40435f80fd14ba))) (q (q (w 0x199c34b823902a2 0x163453484f68203 0x41453f8a890386 0x271a081c6470d2e) (w 0x1edc3d988c30aca 0x174426987bb0ceb 0x9240fb81f9152e 0x1eea34fc63914d2)) (q (w 0x9fc2df86bf89a6 0xa140e4825f02da 0x2a7434f8217042a 0x19dc07f80c30c72) (w 0x1a5c0638a5d0c22 0x35c07088ff0cce 0x1d1439e88c50206 0xff41b8469f8bba))))) (q (q (q (q (w 0x1ede1ff8a768dab 0x1c8435d86d509fa 0x1ac242fc6130c36 0x70c42f83e507c2) (w 0x1cf4462806100ae 0x26ac14248fd8bba 0x184c33c8249042e 0x5b40fc81bb02ee)) (q (w 0x174426986749357 0x6c29d8a9303ee 0x66453484fd09ee 0xbdc4d581c9042a) (w 0x1a5c31c86bf0b7e 0x40c06b80e10cce 0x181c300873d118a 0x1ac233ac5dd0e8a))) (q (q (w 0x19d41f283e114fa 0x1d0c365869f11fa 0x40408180d701c2 0x1d1439e88c511fe) (w 0x19d630386010bba 0x1a7e0f18a6914a9 0x231430086070cea 0x298a33ac5dd0e7a)) (q (w 0x23f648186b18a7e 0x1ecc4d5c5650b01 0x1cb42b1810f09a6 0x23fc11c8a5d144e) (w 0xad434c4a239516 0x14ec30983ed0cda 0x5dc54d85850b16 0x29ec27e8a7509ea)))) (q (q (q (w 0x29e431c86bf0cd6 0x2a2c07080d71446 0x10f421a843b020a 0x19d402d8241047a) (w 0x1c0c08084dd0862 0x199c47f88c51252 0x1cf439d87430c8e 0x181c07685dd0e8a)) (q (w 0x44409640ed8c02 0x7841f3841b062a 0xff41b48249087e 0x2a32080ca690c3a) (w 0x4b408883e707c6 0x4040f282170432 0x1a8c32486790dba 0x294c05d80c30c26))) (q (q (w 0x40647f8a5d018e 0x694088c0610391 0x9240fc8a9710be 0x184c30886790cb2) (w 0x1a0406d412d94d2 0x13f42c2853b07fa 0x70c0df841b09ee 0x2ac06a81050252)) (q (w 0x29c4529812d015a 0x29f453940ab94d2 0xf9442d83e107d2 0x208a055ca690156) (w 0x24dc13f40ad9356 0xa4c420883d0b7e 0x5b405680d584da 0x1b6409780ff0392)))))) (q (q (q (q (q (w 0x84c10b82150432 0x10c434f81010156 0x24a4365870309ba 0x191c3338653118a) (w 0x1d1439e873b0e86 0x2ae0a082390bba 0x20ac2df82f71461 0xbdc48140ad90ca)) (q (w 0x19dc12440db8b7e 0x15b419989c68203 0x35606a82931082 0x2c00780110e51) (w 0x240c20784cf0253 0x204c41285bf05ee 0x2484481412d9052 0x9ec13e8841107a))) (q (q (w 0x6fe13682910526 0x70e33187410bb9 0x6fc0c8827d8392 0x41406980d502da) (w 0x504550812d0bb2 0x1f0a055c0ab00b6 0x16c08140d58526 0x1c0c08284dd0207)) (q (w 0x1cf43a18647118a 0x2ac06e85dd0e8a 0x181c30080ed0282 0x29dc33987228157) (w 0xa4c31c40ed8a6e 0x86409741bf825a 0x17144444219842e 0x15941d48518856b)))) (q (q (q (w 0xcce03083c2862b 0xf0a1f0c5371505 0x2a406843e58866 0x106e014835c87d3) (w 0x271221ac43d0789 0x640e4443b80a2 0x4400786f68cd7 0x271c21686758016)) (q (w 0x240c2ab85591186 0x22ac2df82f70ba2 0x20dc33cc8a70c02 0x732055c0ab0c0e) (w 0xad234cc17700ae 0x159428f42b58b7e 0xa4c096469f8ba2 0x7d4041871e8d47))) (q (q (w 0x9fc45d826f04e2 0x219c05280a700e6 0x57c229825b149a 0x13c54e87990eee) (w 0x9340fa408380b6 0x217e41e8a4690b7 0x1872433c33b0d45 0x2102490c3fd07fe)) (q (w 0x230a4e2c6070c02 0x57c053835100e6 0x96c45d8a9d0f32 0x16c061877708a6) (w 0x24ca511c105009e 0x117c49084330072 0x11c452483c108ba 0x199c47f86cb0396))))) (q (q (q (q (w 0x1843a2873d0e86 0x187452e853706d2 0x24861b4873d11fe 0x14de29b853b09e9) (w 0x18e2513c0dd0511 0x20c43c4a318c0e 0x291c269863a948f 0x3fc144463b856a)) (q (w 0x153c51e8a478b1a 0x28f61ef81c702e2 0x28f40de8a2f09f9 0x1a5c15a86bf05ee) (w 0x1b5438e873d118a 0x14405b860d0d66 0x17743a286671442 0x6f45234a2f80ae))) (q (q (w 0x10fc1ff84fd09ea 0x1b6c35986d5145e 0x18ec05b86110c1a 0x1c0c51080ad09ba) (w 0x1d0c34b8667118a 0x1a8c2ee87450e7a 0xffe02b805100b6 0x133c005800f0f4d)) (q (w 0x17f429f840f09a6 0xbdc13f85a904e2 0x199c0e6816d0d7e 0x28c41ff85dd0e8a) (w 0xffe30082b50c0e 0x20c425984cf10bd 0x289a31dc607138a 0x1302517c1c71502)))) (q (q (q (w 0x47c518c4770816 0x21e40418467091a 0x1a7a041c2b51112 0x3c008873306be) (w 0x133c29f840f0016 0x28bc0c881991206 0x41404182f7147b 0x1d1434b86470cce)) (q (w 0x18ec35180dd0bba 0xad430384d907fe 0x28043d940838c02 0xd9423b848709a6) (w 0x12f421983a3130a 0x16bc2fe840f09ba 0x9fc2d185a90b5a 0x47c35e86bf05ee))) (q (q (w 0x5b40c881990c22 0x72c51580ad07d2 0x4145108699039a 0x231436587030876) (w 0x1a5c32386670506 0x17743a2873d0e86 0xad413a84d9037e 0x2a9409640ad80c2)) (q (w 0x18431d80ad0526 0x2ac30386010106 0x2b638b87408107 0x4b62df830114bd) (w 0x24dc0dfc40f1205 0x271c267856d10be 0xad62e885bf107a 0x4b415a832d0559))))))) (q (q (q (q (q (q (w 0x6e430389c5107a 0x3c00887a6856b 0x134c29f840f0016 0xbdc2df8903099e) (w 0x288c43c43018d7e 0xfa42df8a3c87d3 0xc0406e80c3153a 0x199c0638a211242)) (q (w 0x17743a286970c8e 0x20c15a860110ce 0x180418040838156 0x20e15a80830282) (w 0x20c055c607106d 0x2aa041c0830cf2 0x14c433c80830a62 0x15b449b40838106))) (q (q (w 0x8ec11f86708157 0x15a40d6851a856b 0x20c30388328603 0x2c007872687d3) (w 0x4121ffc8930022 0x13543d680dd0206 0x231438184dd07fe 0x1d1439e87430c8e)) (q (w 0x14c4149881d0bba 0xbdc481840f0676 0x28ba081c8970b7e 0x1d140cc86970cce) (w 0x174c2ee888f103a 0x15ac3d685ff0b9e 0x103c08183ff09aa 0x17ac09689031186)))) (q (q (q (w 0x180444b85bf05ee 0xfa444685311126 0x96c53341038106 0x20cc3d6876b05ea) (w 0x54c0a081510f1a 0x20e04181030292 0x40e0418605107d 0xcb44e380ab146d)) (q (w 0x23ac45e88b7025a 0x6440e440ab8bb2 0x16be333829107d3 0xab231dc45d08e1) (w 0x12e43a440ab8156 0x225408180aa8cf3 0x72a055c0830372 0x22c40cc810f0e26))) (q (q (w 0x17d2081c5610aca 0x7e40fd84f70b0a 0x1a8e3a588c503fa 0x19dc095810d0cdd) (w 0x1a8c53782490622 0x137421e8433086e 0x190432586ff0432 0x374082863f0c7a)) (q (w 0x86638184dc821b 0x434325c4d30f71 0xcec43088b50faa 0x21dc03088a90a66) (w 0x2842086c293104e 0x1a8e129824d1186 0x10c42bf84cf1481 0x1a8c32086ff09ba))))) (q (q (q (q (w 0x22dc2e885330206 0x41406e864a8207 0x184454810d0206 0x40e149882710ee) (w 0xbdc09688c3146d 0x22dc08188bd11d6 0x40e0558083112a 0x722086c36b0781)) (q (w 0x13b40cc84f9134a 0x219e0cc81c88c97 0xa2a490c0c30f2d 0x5641a849b5936a) (w 0x10742894a0184b6 0x6642768527021e 0x9a4189868a9423 0x374513828b04ce))) (q (q (w 0x28be2b284089447 0x5c40e381fd09ed 0x1a5c33388c51446 0x164238ac71b0e2a) (w 0x11942f2810b094a 0x184433788bd04d2 0xe7c2bf86bd0aae 0x43c2898a110ac2)) (q (w 0x218445a87d50e2a 0x149c0cc84ed07f6 0x96c51788b10217 0x15c028805b0eea) (w 0x28ba252c44b076a 0xea2c8c5650d46 0x5dc085807b0736 0x199c0e581c90472)))) (q (q (q (w 0x374508871b0e32 0x5c44c5403b8332 0x72413383130ac6 0x198c513828b021e) (w 0x18f432188d11252 0xec03dc19901ba 0x164445881050a4e 0x1d2406e844b094a)) (q (w 0x209c26984cf0f72 0x22d43ea85d10526 0x20c44a88a9116e 0xee08183b50156) (w 0x1372055c41709b9 0x112c3a441038862 0x12d43a4410b8886 0x129620380a28737))) (q (q (w 0x113c05181310249 0x96c17a84d100ea 0x1e5c41f87b90eea 0x5240a9814102a2) (w 0x20c44a803b026a 0x11dc20583888077 0x4c62f685fc8107 0x28aa268c0110df1)) (q (w 0x3c26846bd91a6 0x30c4c784b90016 0x181443c8875099e 0x1840dc855f10d2) (w 0x1346030882f0076 0x222238ac60510f1 0xcfc0e5498b8c0a 0x18724c7c6430cc6)))))) (q (q (q (q (q (w 0x15642fe461d8a8e 0x296a511c1f5126e 0x3c20d4a2b94a6 0x102c00583888837) (w 0x12e4094438988ee 0x18144148825099e 0x157c40d80c30f02 0x4a601d82971026)) (q (w 0x245c30986bd0209 0x10dc31d867e8d7b 0x72c52482b50866 0x190c47f86630d92) (w 0x19fe1b485330c7e 0x1b341d184331491 0x5c44a682830c96 0x245c360866d067e))) (q (q (w 0x41421d80c7144a 0x1edc524467f8cfe 0x1a4c46286c909ea 0x19b413382850d1e) (w 0x192c0bb86bd0e42 0x3841b4853309da 0x185432e47b7936a 0x19b40e582670c2b)) (q (w 0x5dc35e81710f6e 0x3841b485330c96 0x19841a147b7936a 0x8ec17281cb0cc3) (w 0x1af434d87b703ca 0x14cc325817702e2 0xb964da80e106d2 0x192e36288ff14b9)))) (q (q (q (w 0x5ac54589a509f1 0x1b1c26e469b82ca 0x134c3d546bd9492 0x119c24784768d8f) (w 0x1b1a3dbc30f0d8e 0x26964da80dd0abe 0x1ede1b285b90f6e 0x2142517c4d31059)) (q (w 0x19144c28105071a 0x72c14186650d9a 0x1b1c2998467091e 0x172c187833f145e) (w 0x134c3d442838502 0x1edc14189a4867f 0x134c3d842838076 0x1eda428c30f0f6f))) (q (q (w 0xa0c42889b501ba 0x1ede4cd869e8507 0x6642af85cb1102 0xec2dc82830322) (w 0xa0c2af88308507 0xa0e09484d10076 0xe8c53b861f1309 0x14cc1b486c10e46)) (q (w 0x1ed626987b48c3f 0x1e924bec30f12f9 0xc3433f499b89a6 0xda4299869b0616) (w 0x72c11f8a1e8cff 0x292436686970cce 0xda4299869b0866 0x10dc38084dc934b))))) (q (q (q (q (w 0x25344c2861f0d92 0x187e36083690746 0x2694524823b1321 0x35c299861f0866) (w 0x72211dc9b501c2 0x186c32181770cc6 0x35c070823b144a 0x181433f82e5136a)) (q (w 0xda4299869b0186 0x14cc21986bc8477 0x187e21b84dc85cb 0x1c0430f885908e1) (w 0x261436286c911fe 0x289436082e50746 0xda4299869b018e 0x9d411d81970332))) (q (q (w 0x11c4063885885cb 0xf1430f84338866 0x190447f86c90dfe 0x65c172863f0c86) (w 0xda4299869b0476 0x9d419f87b51336 0x172c3db88708477 0x14dc21983c485cb)) (q (w 0xda42998a7d0c3e 0x231436486ff05ca 0x6440cc819711fe 0x18fc321864102ce) (w 0xc3c06e8105136a 0x229211dc5b90476 0x26d40c881990f6e 0x214426987b101ba)))) (q (q (q (w 0xec2e585b90476 0x159430e85788477 0x105c218807b1072 0x190c36483c1078a) (w 0x18e406e81050c7e 0x254c299883b0f86 0xa0c11d8837105e 0x41203dc4d10252)) (q (w 0x8ee0e581298dd6 0x18f2141c25310b5 0x4b446142e58d1a 0xec150807a8867) (w 0x5040a9863880f7 0x14de46284f489a3 0xec03d82a109a1 0x9fc104812480f7))) (q (q (w 0x187e137827e8c3b 0x1906491838b07b1 0x147428c82330361 0xece2a183b28467) (w 0x8e1ed802307a5 0x27c233fc38b07a5 0x16e42f0468d859a 0x1ec35ec4950b96)) (q (w 0x259428f407b8076 0x6440cc888f0aca 0x1eb406e830f136a 0x171c030815309b2) (w 0x7d419785fe8dd7 0x1bfe12a824f12e2 0x17fa380c56b12cd 0x181444b47b58ada))))))))) (q (q (q (q (q (q (q (q (w 0xffa428c07b0f6f 0x1bac42884d50966 0x21ac4198297103a 0x1ec26c849f0076) (w 0xec2e385b90bc2 0x93c04280a28dd7 0x15b419b85fe90a3 0x1ec3db883290b7)) (q (w 0x1bfe37f85808f6f 0xf5a4a6c5c70bc1 0x18740c6809b0052 0x97413782c304fe) (w 0x160411584291446 0xffc221856b138e 0x17ac44984b90606 0x1e3204dc5b9025a))) (q (q (w 0x21ec04d861d8186 0x6e42e385e10936 0x1bac03d803b0b72 0x3743d6409b8f6e) (w 0xec150809a8dd7 0xe8e36083a28f6f 0x13d221ac05d0869 0xd9e1b389538a92)) (q (w 0xa1a4b2ca5d108d 0x4ba4c8c0dd061e 0x76a4d2c0dd061e 0x67c14449f1809e) (w 0x19b430c8917143f 0x105c2874a258ce2 0x1c942b144198832 0x29400f80a2945f)))) (q (q (q (w 0xc562e88314803f 0x146a39fc0dd0e7d 0x145e2e385190a2e 0x11da51bc4290115) (w 0x174c4e34a3d8b6e 0x291e2aa88c29483 0x29462e785650d45 0xf02529c5490be9)) (q (w 0x27ea52ac39306d2 0x154c2c149fb8082 0x297e2a8890294b7 0x298e3f185290fd9) (w 0xdce30686b306e5 0x22fa534c073014d 0x61c28148bf93d6 0x81c28d49eb8aaa))) (q (q (w 0x13bc48542078a32 0x29ce233848894db 0x15fa53ac4950fc5 0xe4c2404a7b8862) (w 0x1724277820694ff 0x120447d850e9503 0x2a1e22885829507 0xa1207bc0f714e5)) (q (w 0x11fa142c16702d2 0x1743b14a7381ca 0x10c422a83bf151b 0x28ea549c35506ae) (w 0x1d8c3d2805b027a 0x2174141825b022a 0x2a9e468873a9537 0x2192554c0c9108d))))) (q (q (q (q (w 0x3243fd4aab8c0a 0x1fea557c2a1155b 0x1843ef4ab18546 0x20aa559c2a3020a) (w 0xd5c5394ab58c0a 0xa843fd4ab786b2 0x2aee14f87de9573 0x2af6465873b0bb9)) (q (w 0x1e1255fca731095 0x11444214ac18182 0xd641ab88de9587 0x15c41d2851891bf) (w 0x1bca563c5cf158b 0x237c0748a5994b2 0x2b26303884e91bf 0x120a565c60310c9))) (q (q (w 0x120e1ac835714b2 0xd4a52cc8f114b9 0x111c566c0110016 0x27e2567c85d080e) (w 0xbd408d49f98b76 0x2a5427c4ad1857a 0x2a563ef85310bba 0x62a54fc8c5153d)) (q (w 0x44c3c24ad38416 0xd6c1ab8a3e95ab 0x14c455e8a7295af 0x213c52f88530f6e) (w 0x9c43ef811b0962 0xd5c13f829f04de 0xbdc2df881506b2 0x214c14f8a9495b3)))) (q (q (q (w 0x5b454ac35b06aa 0x2b761bd847695b7 0xbdc56c8a5f15b5 0x29444d54ad98b7e) (w 0x210c42b8adb88a2 0x1cec2ee85350a56 0x13144258a731196 0x6043ef8601109e)) (q (w 0x20541ac885d06ae 0x5b454a8ad910ca 0x24a456b8aba952b 0x214c29185dd0e76) (w 0x1b2c53e8aba95bf 0x214c29785dd0e86 0x180456d884e95c3 0x2b844218adf10ae))) (q (q (w 0x46256fc86510ba 0x9fc15e82f5099a 0xa0c5688a6695c3 0x9bc138811b023a) (w 0x170c300884f15c2 0x2b644328a9515be 0x213a54ac81510ba 0x2192568c6010956)) (q (w 0x1fec5608ad1096e 0x8c33f4ac1952a 0x1fec5608aa88cff 0xbec2fe4a95952a) (w 0x15742dd85eb1583 0x30425b87848abb 0x2b0a568c0c9108e 0x2b2c4154a939526)))))) (q (q (q (q (q (w 0x1d943794ac3952a 0x2b5656a87a48ecb 0x12c456cc0c30f09 0x12a4570c84715bf) (w 0x20ac561cac91586 0x13540054a95952a 0x45c15e81bf15c7 0x2b962d9885d0236)) (q (w 0x2a573c353096e 0xf741ec8421080e 0xd6c1aa894095d3 0x25464a8871095d7) (w 0x1f7c04d89cf156d 0xc0c13f82a30312 0xd541ac80c90ff6 0x216a04dcae50b66))) (q (q (w 0x2b962e389cf8bd6 0x2b9c423809b06a5 0x26e40a8a9510c2 0x211c04d8adf109d) (w 0x26e54a886115ce 0x46c42e84b915c5 0xd4c04d82c7023a 0x1fec25b8aa88137)) (q (w 0x2a54430809b0542 0xb1e06087fa8237 0x26c08d87850542 0x1fea04dca9510c2) (w 0x4208dc2a115a2 0x17f2568c85d099e 0x2b8e2d98adf881e 0x2b462d98adf15a1)))) (q (q (q (w 0x2b7e18784d50f49 0x5360a1814d15a9 0x2acc25e849b1085 0x1a5c14382610ff6) (w 0x29cc37980e50c8e 0x53446f87a50226 0x41c1ac8357109e 0x2b8c00888f515be)) (q (w 0x1264570414d90ba 0x2b4442588f5029a 0x295a08dc11b1056 0x17ac08d414d84c2) (w 0x1fec57289368237 0x1e1408c885d0182 0x1e1208cc123057a 0x48e17e82f7058e))) (q (q (w 0x205404d81190235 0x11da04dca9510c2 0xa8441541198816 0x213c06087fb0c0a) (w 0x2aaa08dc8650f0a 0x17fa52bc84f0136 0xa1c1848aab885a 0x29cc13086f30d2e)) (q (w 0xa8400580e50ff6 0x169c23384b51096 0x21741ab84770b42 0x1f7a568c5b706b2) (w 0x1bbc3648a7d054a 0x2b561ac835714e6 0x1fec36288c515d5 0x1f7c3db8533130a))))) (q (q (q (q (w 0xd541ab8ad5054a 0xe141be884310a6 0xd4c52b882b15a2 0x2a54430809b0236) (w 0x212a1bec84f102a 0x215a362c84315aa 0x1f7c1d8819913ba 0x171c2ff82a5085a)) (q (w 0x1b3c0c883090bc6 0xd6c13089bb050e 0x1bcc34b86ed01ca 0x212c1ab835914e6) (w 0x1b1636288531572 0xdf4247849b156a 0x218404d884f10ca 0x20aa1bec815152a))) (q (q (w 0x504241830f0d8a 0x123c24d884b01ca 0x178c5554483909e 0x237c37683090d9e) (w 0x171c267884b14e6 0xd6c1ac83570282 0x133c42545e384c2 0x178a362c30f11be)) (q (w 0x50436245e3820e 0x178c3fd82a11056 0x1e9424181190022 0x46c1be80b30226) (w 0x41c40a885d0b6e 0x213c04d8a9510c2 0x4662968ad68227 0x20aa08dc1531055)))) (q (q (q (w 0x2ab21bec605155e 0x178e3ef84838546 0x211c432837d109d 0x26c0898a9510c2) (w 0x1b844658ab68137 0xdf6423811394ba 0x212c187894511b5 0xd5c26684c50f4a)) (q (w 0x124c55f46c586b2 0x259246fc35906ae 0x16dc55449458932 0x21842e389dd8bc2) (w 0x2aa2557ca9514af 0x26c3fd8aaf0932 0x2512554ca9510c2 0x237e46f86ed11fe))) (q (q (w 0x25162dc85c70bc2 0x2aa2557c4930bc1 0x2a54430809b128a 0x1ec427409b902a) (w 0x1ee55684790926 0x1b8449481190bc5 0x17822f1c84314ba 0x194434a49458b32)) (q (w 0x2aa6187812b152b 0x266c06e873f027e 0x2aa44c84ab98332 0x213c0a9899b01ba) (w 0x1f7c55882610d8a 0x1fea362c1071572 0x266e2e582a113ba 0x123c24a85e3108d))))))) (q (q (q (q (q (q (w 0x178e362882b1336 0x1782362c5cb0bc1 0x178c40a499b892a 0x1f7c0d5869e8bc7) (w 0x248c211800e9553 0x248e020849507b6 0x13bc558c5650a31 0x248c421853310a6)) (q (w 0x172c42e81ab0fbe 0x172c5574ab9875e 0xebc55c869e955f 0x1b162cb86c48d3f) (w 0x123c423807b1551 0x1ee27783af0d8a 0x1b162e589450911 0x211c030864b0781))) (q (q (w 0xd541ab86c5091e 0x6ac49187df1086 0x1a7c03d851d0092 0x21742f18857075e) (w 0x2572024c5cb0136 0xd5c2db884714b2 0x1ee024884b129a 0x46a2f1c37d1095)) (q (w 0x259208dcab30542 0x192e53986ed11fe 0x1d8c2b28a930dfd 0x20ac09f814f0f4a) (w 0x172442e82a11566 0x1b24379864701ca 0xd5c1ac8a730dde 0x210a34fc49d1086)))) (q (q (q (w 0x213c2f1849b0236 0x29cc37986470d3e 0x212c1ac835701ca 0x178e2b285168237) (w 0x145a34fc5651501 0x1b162b285ff0b4a 0x1bcc34b82870612 0x1fec13080e514e6)) (q (w 0x212c1ac83570236 0x2054024807b0b92 0x17f413d85028237 0x257602e8104928b) (w 0x217408b84af0f89 0x2ada52cc84f001a 0x133452c4a938e16 0xdf252cc09b109e))) (q (q (w 0x26ea554c94d0b6e 0xa943fd87df0332 0x26ee1ac83570542 0xd5c03d849b0c95) (w 0x2054024884b06b2 0x464549871880f7 0x1d8c12c85808c97 0x143c218843d0ac2)) (q (w 0xd6c1aa8357077a 0x54c07281048e33 0x191c1dd89bb1056 0x1b2438b87190de6) (w 0x2ad21ddcab70dde 0x160c2a888651376 0x2a3612c8a8c9377 0x1d8c2278449001d))))) (q (q (q (q (w 0xefc54689bb00ba 0x1c6429288530776 0x2adc37786c90e2e 0x1ec421864b0fbe) (w 0x26c1aa885d06ae 0x215c40a80491096 0x2b72024ca590236 0x15dc1a8407b8b82)) (q (w 0x1354259800e8237 0xefe29a85dc8777 0x180443284b7022d 0x192c1dd88648c97) (w 0xeee006885d0c02 0x217425c84cf001d 0x44c425860110ca 0x26c1dd884715b2))) (q (q (w 0xeee40a804910c2 0x192e0958a95050d 0x1260248ac310c1 0x95c3238a9b0fbd) (w 0xd5c53983510de6 0xaf616182bd06b2 0x47415e84c51095 0x34266811702c2)) (q (w 0xeec42780491056 0x2192024c8150136 0x160a04dc6030952 0x3c56742bd84ae) (w 0x1c6629885dc8777 0x1cf447f809b12c9 0x25c446182ca8137 0x94c14182e704de)))) (q (q (q (w 0x126024885d049a 0x10b44ddc00f1599 0x21742c18581081e 0x126270804914b3) (w 0x138642e89371595 0x2194098c5510261 0x92c0fa84e10c06 0x13862e1885d04a2)) (q (w 0x101c223885d0775 0xeec2708a588777 0x15e2270c0491056 0x21942a88a598aca) (w 0x1774295860310ae 0xeec27087df0136 0x2b32024c0491056 0x219425684c90f8a))) (q (q (w 0x26ea04dc85d0c06 0x129c23d884b0986 0x1cec47f88cb12ca 0xa7c3ef87190e7a) (w 0x124429809b1056 0x1261ac885d06ae 0x15fa04dc85d1375 0x13bc28343bb8456)) (q (w 0x211c0248aac89c3 0x12416349658956 0x2532024c9650f0a 0x16dc4a642c78b72) (w 0x1fec0248a5692cb 0x237c0248861058e 0x12640a804910c2 0x147246fc2d904f1)))))) (q (q (q (q (q (w 0xea42e582331246 0x12542e589dc8467 0xdf235ec6bd0ff6 0x1af442588150936) (w 0x205435e884b1552 0x1af62f589f886fb 0x248e2278075014d 0x25e412c84d50136)) (q (w 0x13c02e87850ec6 0x264408280c10f4a 0x984152882b02a6 0x1a5c07282a30ff6) (w 0x210c55b86f30c8e 0x2054024884f06fa 0x215c34f88528ec7 0x1d8c3ef811914fa))) (q (q (w 0x2adc37786c90e2e 0x213c1be8843102a 0xc0c4fc47638092 0x1a7c42b47858bd6) (w 0x297437089290232 0x213c40a87630f6e 0x2ab41be88430092 0x1d8c425855f108e)) (q (w 0x1d8c2af884a8233 0xdf4241884686fb 0x2aea08cc1190fbe 0x44c17b8a5f0f6e) (w 0x219406487fb0b7e 0x12442788150c02 0x2b22089c11910c2 0xdf608c88610092)))) (q (q (q (w 0x44e1be81131055 0x11ec29185370dd9 0x17442e7884b10ae 0x26c461856b138e) (w 0x12cc2a3855910a6 0xd5c2f5890313f2 0xd6c1aa835910ba 0x26e2de811910c2)) (q (w 0x211a1adc4430b01 0x15ea04dc1130136 0x26a089c583084a 0x180441588650246) (w 0x4644308049109e 0x2184024884f0c0e 0x15bc2bd40498232 0x4662b585788137))) (q (q (w 0x15fa091c56b0b01 0x16ac280437d8846 0x141c5698500884b 0x1412241c5990b56) (w 0x8842b145378aaa 0x15541288a868b33 0x1e962b089c68ec7 0x20562e983350521)) (q (w 0xf4c011840d0715 0xfbc22387008047 0x214e46b82888e03 0x3c00580110df5) (w 0xcbc4b44857910a 0x7d44b8899710bb 0x22a4b4c255049e 0xf4c1ee842b0086))))) (q (q (q (q (w 0x26ee2e7851892f3 0x26b41c981bd0781 0x1b8e2eb86e293bb 0x159428fc5cf0a3d) (w 0x23de24c88f694af 0xa452fc40b070d 0x15442808a7d8a06 0x2a4e014818a951b)) (q (w 0x68254ac3030f05 0x68628785130442 0x2a6e05e80cf0c35 0xa1a520c32d1481) (w 0x23440728aa991ae 0x105c1d04aad9196 0x1a5438588c09567 0x1f2c0728289156b))) (q (q (w 0xb1c24d84950f92 0x5a40b382970f82 0x5940b488de858f 0x236c0748ab491bf) (w 0x26b447d8480956f 0x18143e64ab98726 0x27a64f485129577 0x2afe030839312ed)) (q (w 0x4460b281670221 0x125c561c6010f99 0x2b2e1b484f89593 0x442566c6030fa9) (w 0x6b44f741c38386 0x2b3e56d87cc93df 0x1b5a568c4f90f9d 0x13243e280110016)))) (q (q (q (w 0x180c3e687d7095a 0xa5c3ea87d30c0e 0x2a9c14440d581aa 0x5a40b38ad38bba) (w 0x3c00886d695ab 0x30c3bd46d78016 0x12a43e44ad78962 0xa7c3de4ad795ae)) (q (w 0x1d14333811115b3 0x3941444adb8bba 0x2b7e15087c295bb 0x266a498c93108f9) (w 0xc243d2499b8b96 0x24a414285110b8e 0x1840e4865d11a2 0x1f4416387c70a5a))) (q (q (w 0x1ef40b5816502ce 0xa1606a87c10546 0x1e6a3d2c18712c1 0x1f1c030897d09a6) (w 0x54c0b387cb092a 0xa8c3de82a10f86 0x3543e08ad70f9a 0x16fc14285c90bc2)) (q (w 0x18416387c6850b 0xa2434a8645020a 0x1f0c0a9828501ca 0x1f040b481670542) (w 0x1ef456b87cd01aa 0x39456a42858546 0x119c246807a858f 0x27e43db87bc8f37)))))))) (q (q (q (q (q (q (q (w 0x181c3e182f7053e 0xa143ea8ad70f9a 0x1c643e749618bd6 0xbdc14f89f90f7a) (w 0x1f342f586070f86 0xa24468873b15ae 0xa143ea896101ca 0x5a40b380d50f82)) (q (w 0x25862e789c6850b 0x16e45574ad58aca 0x1f5c15087c31576 0x23043e44abb850a) (w 0x1a5438585c711ee 0x2aec3e580e50512 0x5a40b380d50f82 0xa1430287d69577))) (q (q (w 0x2aee56f8abb0f9a 0x2b3614287d7159a 0x2aec3ea853515b1 0x1f0a56bcacd0f86) (w 0x2b6a56ccacd053e 0x1f5456687c315ae 0xc543e34adb9576 0x13c34d4adf95b6)) (q (w 0x11441e9890706ca 0xec29887cd0922 0x1ef456f84ef0f9e 0x2b6c3e383a915b2) (w 0xee55d87d508f2 0x1f5406a82c70f81 0x1f2c56b80d59576 0x1804567403b8076)))) (q (q (q (w 0x1f5c55d87d50fa6 0x1f1c56687c3050a 0x15944c1403b8076 0x1a6e29585dc850b) (w 0xec3e88ad90f7a 0x92256bcabb0faa 0x10741cf86c10cfa 0x2a2c288851300b6)) (q (w 0x1cec33389291442 0xc0b38ad70e8a 0x3540f181df02d6 0x2b643de852b159a) (w 0x2aec3ea803b0fa2 0x2b643de852b0386 0xec3e88abb0faa 0x13dc2a483708007))) (q (q (w 0x5ac0b2800109f2 0xc46f87be8003 0x1f3c564807a8077 0x1f2435a800101ab) (w 0x5ac3678459118a 0x1b5a000c7c702d2 0x1f1a0e1c7d3096a 0x35629a853101aa)) (q (w 0x78c0ef80010201 0x72402d8a210222 0x3542ee87450cce 0x1b3c22c829b0faa) (w 0x59c3e4816902d6 0x1f0c14c87bd02ca 0x2b42000c6850076 0x126c51e807b06ca))))) (q (q (q (q (w 0x1ef2080c16b02ca 0x4043e38111054a 0x1a4c33182c70faa 0x5a40b380e50512) (w 0x69c52388168203 0x14bc3e887cf04ae 0x1f4c15287d50a52 0x2a042b381c28223)) (q (w 0x1f442e488f70f9a 0x14d429687cf0faa 0x44608887bd0a66 0x1f3c29388f90fa1) (w 0x1f542db849b00f6 0x12ac3e640d581aa 0x1ef415287d50c02 0x40408887c701aa))) (q (q (w 0x43e080c10ef6 0x1b3c22c803b0f86 0xc3df816b02d2 0x646286850f92) (w 0x253201dc56b06b5 0x4062db80d58936 0x5940b485f304f1 0x1a1400080030f7e)) (q (w 0x1f1c56787d08003 0x177429a852b0c02 0xa6414d87bd0faa 0x23dc3e641118fa6) (w 0x180c3ea85cd0c0a 0x1cf43e481110f86 0x2b743e041118002 0x1a3c0b481670222)))) (q (q (q (w 0x12742f040018002 0x1efc06480008223 0x3243df40018006 0x12dc3bd41658006) (w 0x1f2400187bf0182 0x4001c7d702ca 0x59e23a8a6c8003 0x27ba0b4c56d142d)) (q (w 0x9cc4fa416b8bae 0x77e2cb85e28387 0x1f2c0b2855f0f91 0xa41c341658002) (w 0x140c28084b903c7 0x13143e542c78b76 0x1f540018ac30002 0x16cc481400182ca))) (q (q (w 0x59624b83f88007 0x282a1adc5231419 0x96c548439f8a46 0x81e2e4820687f3) (w 0x3da098c5bb0261 0x148c54b40f78bb2 0x176609f89a488b3 0x29222f9c3f70e01)) (q (w 0x16f452146b58a66 0x16462e785908d9f 0x43a36bc5bf1445 0xfcc2c8410f8a4e) (w 0x14ac29888a48b23 0x1dee27689408e03 0x1ef600080bf1489 0x298a20dc0110835)))))) (q (q (q (q (q (w 0x2a7c3bd47bf93ee 0x23fc4bf47c18a46 0x2a401a868a8f87 0x71c13c82170566) (w 0x199c312893d0512 0x40cc82610d2e 0x71c0fd82788567 0x98433386250566)) (q (w 0x18540e341fb8332 0x66429386d9044a 0x2a430c42b3821e 0x13e4144801b006a) (w 0x197c32e88c511a2 0x13b4140804904c2 0x40cc852702ea 0x12400a81fa8037))) (q (q (w 0x117c36840a98502 0x29dc30c83710bca 0x1f8400b83b70802 0x2a438884f909ee) (w 0x6c0e481c70062 0x19c430b86b90e3a 0x144c50882810092 0xacc27681990a4e)) (q (w 0x43c29c817504c2 0x1194368401b8002 0x216436841fb8bd2 0x29ac35b85e706e2) (w 0xace00084010da6 0x1b44306845d10a9 0x6c15985e903f6 0x13dc1db840103fa)))) (q (q (q (w 0x124054871109f2 0x43c29c8a110502 0x144c0e48031038e 0x427681990a4e) (w 0xace49d847083f7 0x7221dbc45b06d2 0xdca22fc19b00a2 0x9542c143738002)) (q (w 0x159c10344658ab2 0xa240cc883910be 0x185625c825f0b5a 0x159c1eb895f0e8d) (w 0xb1a30bc44313a6 0x27e42f085a5092a 0x20cc3db85cb0aa2 0xa8c3ee83030b66))) (q (q (w 0x1a2e2588835096e 0x15bc1e6c3cd0af1 0x7d42f0890b058e 0x27e40c3859d0b4a) (w 0xc0c2d985510262 0x15840878838858f 0x17dc2f085790c2e 0x20dc3ee85b30b3a)) (q (w 0xecc2d845f78886 0x11b42ef86170d6f 0x634004802115d2 0xd942fb85fd0ab2) (w 0x20dc4bf8471105e 0x1c5c30a827f058e 0x1bb4377869711fe 0x116c07288c10de6))))) (q (q (q (q (w 0x16cc41e868b08f2 0x204c15187dd0606 0x20d425b8831052e 0xb1e25c885f0962) (w 0x1b2438689dd09f1 0x25fc37086e51252 0x217a2efc4ed08b6 0x64428f85670966)) (q (w 0x18f446888cb10a6 0x23240828839071a 0xb1c4d98061119e 0x20cc07284a9106a) (w 0x17de14b88130abe 0x185646888cb10a5 0x1ec0c685fb04fd 0x1d8421584650af2))) (q (q (w 0x414027805b07b6 0x110c0cc86150c7a 0x172442f88e31072 0x178425985a10b46) (w 0x1f742fb882f11de 0x26cc23785b30bb6 0x3942548835058e 0xa5c409855f1066)) (q (w 0x30c41844658546 0xb1e163878308ca 0xe4c23180d908fd 0x17de46a88c088cb) (w 0x86c10b89350a21 0x13b41c9850e8c2f 0x19d645386748d17 0xa1a35cc0d908f9)))) (q (q (q (w 0x1b4606e85dd154e 0x11ec06c83991265 0x11fa3a3c0011182 0xdcc23847c78726) (w 0x39c13482888f93 0x1f360fc817c8f97 0x1c643e7c6150e75 0x2af446047d181ca)) (q (w 0x2c00887388fa7 0x11f239cc773001e 0x1b041d0477381be 0x37c09f81048fab) (w 0x65600081948faf 0x18323f0c0010fc1 0x4002460d8002 0x18460008610800b))) (q (q (w 0x186a429c00110b1 0x4309461b8002 0x186600086188c27 0x19ca338c0010ce1) (w 0x433646738002 0x18a600086288cdb 0x29ba15ac0010569 0x451548558002)) (q (w 0x34600080d090b3 0x3b246ac00114f1 0x40f440ed8002 0x237e000891683d3) (w 0x2a6a48bc0011449 0x5d43f340018002 0x80c2be4933911a 0x183431549358416))))))) (q (q (q (q (q (q (w 0x186432b493b80c6 0x3c39a417b82f6 0x250644f80110016 0x26962ab844b0af1) (w 0x14424eec15f06a1 0x1a5c49482890b1a 0x160a4f7c7450e76 0x283622889f78aa2)) (q (w 0x1e2a0b4c169138d 0x28860648a118182 0x6613c801902f5 0x5ee13080e5050d) (w 0x15e2511c2570fe1 0x289629f854108a2 0x14fc2a285bb0bf9 0x14040f185029457))) (q (q (w 0x29162a1853f07e6 0xec2523c6011281 0x13428c4a498086 0x66449e4a638a36) (w 0x288e2958a2294d7 0x2a4a537c199135d 0x16d448585030542 0x29e62a1853f03de)) (q (w 0x7341e2816d13cd 0x1d143a186670d96 0x10f42a1853f077e 0x4124f3c8b700be) (w 0x279c43a4a8b827a 0x289425d49e786f6 0x12ee51583f3148a 0x28ae2a1853f0a01)))) (q (q (q (w 0x122c07b89df0d4d 0xe341c9882507fe 0x1b2c0e583c10332 0x17743a287430cce) (w 0x21d402f83f707e6 0x279c1bd8385113e 0xd2c25d8a2b06ca 0x96c39c87f10472)) (q (w 0x22dc51183f307ee 0x15142ff40f794f2 0xd1c07b85930a82 0x171c2ff40f7914e) (w 0xfde0cc87d087e7 0x17442e98893104a 0xfcc45b87f10bfe 0x3dc2a28541068e))) (q (q (w 0x122e0cc81ca81ef 0x3da25dc95109ed 0x173c2ff40f784ae 0xd1c07b88af0d4f) (w 0x185207bc5450a82 0x186c3ea47f181ca 0xa441c689be8fab 0x1402412c5d70a42)) (q (w 0x11f2453c5031526 0x11542bc495181ce 0x1504103889f137f 0x26fa4efc5430a7e) (w 0x9744dfc53f0a82 0x279e07b81f103de 0x22dc4f38607113d 0x7bc12e883d13be))))) (q (q (q (q (w 0x29ca4efc1f101ee 0x173c28d49e79472 0x288c0e889de9447 0x9fa2a1c5430a82) (w 0x232c23d49df83aa 0x1774442845b0e76 0x131444983930952 0x227c51288750a52)) (q (w 0x20f430186071176 0x150e2a188af01ee 0xc1c25b80c91109 0x7bc00182a3101a) (w 0x203607b853f03e6 0x22ec07b86051079 0x20362a188b7101a 0x17fc266829d0671))) (q (q (w 0x15042a2880d113e 0x171c07b81f303e2 0x6520f9c543116e 0x1dea406c26304ca) (w 0xe4c45f487586d2 0xe74075872e910b 0xd0c35684dc8e5f 0x8e429f8003059a)) (q (w 0x17fc18480f7107a 0x15162a085450b8e 0x54c2a286051175 0x150c45b85790862) (w 0x7cc12e89bf113e 0x14fc0f8854103de 0x73207bc0f7107a 0x24a444241ef80c2)))) (q (q (q (w 0x19cc39641f19196 0x150e0b6827883e7 0x282a2a2c52d0bbd 0x15ea2efc9470e26) (w 0x3de07b853f0a82 0x196a29fc8cb0f8d 0x11c20d0c1a10c32 0x5d413c454188b6)) (q (w 0x1ab6184817a8ce7 0xdd2131c26304f1 0xda431d43758d76 0x5c411f81cc907b) (w 0x5dc1b784f8847f 0x66c1ce835a86df 0x19b40cb86128337 0x364071861a910b))) (q (q (w 0xc401789749127 0x175c290403181ca 0x3a446b874c913f 0x1cbe0cf872e915f) (w 0x22de10e82250a21 0x5d427680a90391 0x186c1ce847e8153 0x12c445948bb9126)) (q (w 0x25d644d88bf8f26 0x1cc415bc2b70d01 0x31c27687470bd2 0x11c22f4c45b1196) (w 0x17a40ca436d86da 0x230407f823f0396 0x65605d80c71196 0x17a63c088150ef1)))))) (q (q (w 0x14f40f386690e61 0xd6c20e856283cf 0x29dc22c81bb1416 0x22ec36c87230e5a) (w 0x1cec49488cb14ba 0x23fc1b680bb018e 0x6ee22d85dd0e7a 0x116c00281e70e8d)) (q (w 0x1144250453d9196 0x1fd2334c3d907ae 0x199c0ca46818c06 0x297429e83eb0e8a) (w 0x31c494819b0176 0x13b439e88ff06da 0x116c2ee873b04ea 0x32b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842018981268332550),(1,139104932954300),(2,1805979735667294212),(5,128656686547077),(7,128656686547079),(8,128656686547091),(9,702641815212294172),(12,51177306242105847302383458256748167174),(13,886396201694690895436865437737),(15,7674638256168252850309),(17,71637267500358471861739718),(24,12618969110134265028615),(26,13208337187768711176199),(29,13893181616),(34,113260906021007),(36,1491011),(59,1067447680156934276),(61,1031443076219551945),(64,62871559003799854343397511),(65,73752887684684622807498884),(69,1035945575865442438),(77,129756265054383),(84,589428548463732511108972005697780283940902),(85,1585320400450543648),(86,3088743),(87,10404368998033204142103),(90,945855437886111891),(104,25389877416327517323706372),(106,136905573966025),(109,139104060186805),(118,37480722140567033904218156),(123,235),(128,16711852233),(129,193528073035808),(133,136353469243512),(134,99135754586070623149162501),(135,13208364209366676987945),(136,1121531563521876169),(137,15839387824),(140,15839396047),(141,8818611126460476784800),(145,13960339632),(148,163279624388616),(150,16980025517),(152,139103590383803),(166,1396149973036736543),(178,1031448024021803144),(179,9187541525228378857685),(180,9335160515461180276925),(181,1071983720276615343),(189,1396163717401862197),(190,10773348927599370608644),(202,246384540333821339356514459869448480620585),(205,108203325431501441642864647),(208,487301631484059930168359232224634370834436),(209,10847144907794660253702),(210,10847144912193109417990),(211,1040457420756091049),(212,127008962437289),(221,2515318403778185988766924282404905),(223,139104597156028),(225,75564874335441879613825181),(226,10921215611965601529864),(239,16712114407),(241,954875284611965093),(243,1022659368979730199605074624530),(244,32038895686789422668677150),(247,10920940906132697063460),(248,15237479035876024066086),(249,1652879341253935148),(253,59488956659663841706005026728650768388),(259,1121527164602957921),(260,125355601207437),(268,235851754373152),(273,1396146124410445839),(281,616564870247980526487073112232),(285,31433842382079912250097672),(287,89464348029149190027550728),(305,1387141674538803236),(309,14905230450026009223186),(318,4464580462741496823816),(321,128655813984433),(322,9298212982471313981612),(345,31435207625812043975131144),(346,14905446628855839596585),(347,15237560094071911309363),(348,130870721258093759498174490),(350,129756332302505),(351,74357940935336641697374386),(355,1139547607808778304),(356,9076897086833086128283),(370,1265541735216627743),(371,1053948428361834670),(372,1053948428361777309),(384,1108012517094252719),(394,127008761372873),(398,1053948428495978655),(402,13208364209916567396422),(406,128655679742124),(409,12101532530700077023273),(415,118210922348574),(425,80273342496835),(429,13208413748962578186278),(430,108311694327940),(431,109411205955716),(432,116008275722372),(433,124804368744580),(435,107599010100150317097787465),(438,1531279404348096589),(439,107598235323386772274356229),(440,11953868503918762827780),(441,247610980104290664207699984388),(442,15052993570294320373764),(446,130857723093168),(451,954875284611965060),(452,604185469744401222200643403976),(453,1026937276964839556),(461,1117009819401953400),(463,13208413752811003355174),(464,12027736546106405347334),(465,15053002578593220976646),(472,963883583378350214),(473,15436906723),(475,31435797944143150066507784),(477,1071986467646464175),(479,206716306792489),(486,1071986468250525893),(496,1603340298196131876),(498,99135754568059523376398344),(500,10921224649951181832200),(502,15053020595190753755202),(504,112709740839044),(505,137455665529022),(506,113809252466820),(507,4464575992130506776617),(508,106115489849489),(511,117661570269270),(516,15973589168),(524,13208337187768711651407),(525,1053955576194179237),(530,1099008066820137156),(537,1139539361538760885),(538,12101532540045925842961),(541,1261038134985228295),(556,544994935452770340),(559,10920940922624901677063),(562,1540287703248609299),(566,117661972979858),(577,8449559153044570308740),(578,62870636653085369849487502),(581,89464348038150891925479432),(594,7563957791725995540620),(605,267426484283635801780595769380),(616,118210385682465),(624,1099005318040944804),(632,1135037413527748780),(642,129757741613220),(645,130857387319462),(650,1396146124611698710),(651,136905171460322),(655,130857387475110),(667,125907236135076),(670,37726159635387299315964970111592738426963691094020),(671,15237474523479968129046),(672,186922815889476),(673,1387199398966370354),(674,31133566489239492303028265),(678,1639370194458083372),(679,1639378441399271468),(686,139103590424749),(687,16711868629),(689,201218077605934),(712,15503827137),(716,201218077605927),(727,71949455215093599784251209269962375176),(748,1288065231247106062),(751,272378244514577812723161440294),(753,16711999714),(756,53803323994527478711566364),(761,138553767764175),(763,154487222870038),(774,1751936540138848260),(775,1121531005711491109),(776,1769950938648330244),(777,1787965337157812228),(778,1860034478551121942),(779,886458763716739078921877053478),(780,1823994134176776196),(781,1842008532686258180),(782,117658213859413),(783,1098981675722252452),(784,31435871731111196889497622),(785,180871810433032),(786,3547445),(787,1860016886029533206),(788,1769972931565568044),(793,3318031),(794,3514641),(795,3547409),(796,118210385412126),(797,186923084324932),(800,68916741666347340694356100),(802,3514649),(803,3547417),(805,18740379571072435893780502),(808,3514655),(809,3547423),(810,3252517),(816,10957658747848140128288),(817,3481897),(819,3547433),(820,74961296977444191730172040),(821,10920940888539839660037),(822,1783483730447679532),(823,14499618272979467206722),(824,1819512527466643500),(825,11363649245956354228265),(826,125358151663716),(828,1139547058992291960),(830,3350833),(831,68916741666351189388239046),(832,1134999473194803240),(834,3416373),(837,108202919607636520111628361),(838,1139548161053663293),(840,3449143),(843,3547447),(844,10920940921525859852293),(845,206716307038249),(846,3350845),(847,136904701681761),(849,1108016365921902769),(850,869298093987987519),(851,137454927274174),(853,1031448573777617060),(854,1396220893684228149),(855,3547457),(856,139104127295679),(858,12101519022650443767849),(859,75566940623003356736667826),(860,188022327492627),(862,16980418748),(863,138552894521374),(865,12654934849062871531528),(866,136905708331198),(867,118211727753246),(868,3481929),(869,3514697),(871,9335169511116435325048),(872,4464580474287509880863),(873,14610298737421724516418),(874,11953868506667541897220),(875,9335178529859219923118),(881,75566866777478066511241399),(883,3514709),(885,963857187447693335),(888,693322593513742443997657481224),(890,756685010740740136),(891,1026900988382969956),(892,900800198816596040),(893,954843394345042004),(895,9076870069633233969297),(896,1035953266741813289),(897,3514721),(898,864771401797632064),(901,3514711),(902,3481957),(905,2941225),(906,1135017063770292289),(907,3481959),(908,206716307021865),(911,1134987379439861884),(915,963850593599782998),(916,819735405523927094),(919,108211478896886720403791879),(920,1860053722890649650),(921,1035908187637710950),(922,1008886589873487968),(923,810728206269186100),(924,113263389048848),(927,1396151622304055327),(932,136353267941496),(933,3416445),(934,11437373174605322534943),(937,1040455772025577638),(940,869283249304879120),(945,1031448023216267433),(946,1544768760739938326),(953,188022327492639),(957,107598235332395619655786537),(962,139103590326429),(963,130857253478605),(973,125908511531209),(978,1139536614974202029),(979,711649014467035166),(986,137455463809199),(987,1026920227353051177),(990,222655534047238),(991,1035937876733272169),(992,4464575992129231691817),(993,1878056575655624777),(994,128657961615495),(995,12618036865013211799574),(996,56494218272293882227500336080090087428),(997,1396163716931960851),(998,10773348927599706152964),(999,1697904891965784086),(1000,4464566977232523042854),(1001,544992735355641878),(1002,252563344724350999821138575364),(1003,1261055728781877256),(1008,484579372508127609298420768501293839138852),(1016,227054990057510),(1022,8486403092793753395252),(1030,2150190453584401461496005454520324),(1034,824256599485046934),(1035,15839584432),(1042,6937173413731375992851509940633687),(1046,7379517371482253041727),(1054,1531279404750774345),(1058,8412616116501197168692),(1060,9298185943824139755625),(1062,71636529450430094686429320),(1064,7674633752569565028492),(1065,262468981064678267941168398340),(1066,32038895664264827462058000),(1067,116562058641492),(1068,119996218156275477900427295),(1069,137455463686303),(1070,9224218816401206665373),(1071,113263389442112),(1073,1116972980930379896),(1075,89464348038150891455676424),(1082,881444743842984925567394422825),(1090,17613609726801645310645872814238875652),(1097,1842020080779714564),(1103,8781690634857772146854),(1107,73753182891143742128226472),(1111,12618969110134936494111),(1115,13208337187768711503919),(1117,1012738319093439253098075930628),(1119,1035951617675673628),(1120,188022327517206),(1121,128655814025388),(1122,3416421),(1123,227054990180374),(1124,391851652635869192),(1125,3383639),(1126,886458763716739087168616841238),(1127,3800421132487614603286),(1128,3383607),(1129,2547993),(1130,3099395317541934088198),(1131,188022327238678),(1132,1396149973036736534),(1133,11437373172956055117855),(1134,6936696435076882391180),(1135,1787965339640979460),(1136,12617964806318856790047),(1137,7969952822025367494789),(1138,188022327394335),(1139,1067452076055625780),(1140,1067469668241670228),(1141,134702322122872),(1142,8006697641899207491636),(1143,8006751685094735937600),(1144,2810197),(1145,855780697969049742),(1146,16980582616),(1147,136905708282069),(1148,136905574113496),(1149,2941271),(1150,1139544859096899772),(1151,3416405),(1152,1139544861513105604),(1153,139104597409980),(1154,8412724170455587283040),(1155,1013428676904665224),(1156,954869236693827668),(1157,1121526064957112516),(1158,136905640345685),(1159,1139544861982556339),(1160,139104060145843),(1161,139104663568468),(1162,139104663273524),(1163,421967749342159459622661963987299036446724),(1164,9335178535360133603504),(1165,15839133871),(1166,139103590285487),(1167,3088693),(1168,136349911810133),(1169,7563957791726800871560),(1170,2793781),(1171,12581165904211053658180),(1172,3383655),(1173,15705104581),(1174,1121531563521777865),(1175,130855843733671),(1176,3210102794234831880214),(1177,8412679160296561352741),(1178,130855843766437),(1179,1139539361270243502),(1180,1387141674270367780),(1181,178283314408939000453610389508),(1182,1396149973036736550),(1183,1139539361270186141),(1184,123159128408160),(1185,2810167),(1186,76473782561670216896233653),(1187,89464348029142593159110694),(1188,107598124629397786098835497),(1189,1071976021816303792),(1190,16712106200),(1191,130855239811245),(1192,1540278906819895315),(1193,107599010100150317097787460),(1194,864791192402665526),(1195,136905708314840),(1196,1099004218328064196),(1197,1121502422301589544),(1198,1261048029985816593),(1199,15973613741),(1200,139104194715838),(1201,170979897163798),(1202,16711876821),(1203,9298230998519091167436),(1204,8633891475346074869905),(1205,954868682508214356),(1206,100067437764742),(1207,391851654179627046),(1208,16845750444),(1209,130855776870576),(1210,1035896090862026780),(1211,436896997308620808),(1212,72241804197143180798927044),(1213,15973613617),(1214,2398324448454615752712),(1215,1531279404348096585),(1216,98966516178996),(1217,9298230998519090905260),(1218,12101519016052702871593),(1219,1261030437799772177),(1220,8412616116498780954676),(1221,1135023660840157249),(1222,8412616117598292582454),(1223,84930876043463644256976904),(1224,1396151622304153631),(1225,8634116660276118233255),(1226,12101532526851584983081),(1227,1053946228801650845),(1228,7084401004151520624668),(1229,136905573982409),(1230,1121513960731312182),(1231,1031448573777313925),(1232,16980492493),(1233,1139544861513105572),(1234,139104194502857),(1235,10920927395334150496294),(1236,12080873557),(1237,15503851696),(1238,13208332683068834390054),(1239,1396149973036613663),(1240,136904701567189),(1241,105563586043937),(1242,2287643984012358369288),(1243,138550545711189),(1244,1265559329550417942),(1245,130857387704518),(1246,134706147893431),(1248,963849490866184201),(1249,186930197864530),(1250,138551350992993),(1251,139104731644094),(1252,1261048030589878294),(1253,89464237222577360865640456),(1254,819741999438938135),(1255,139104731127967),(1256,1400667318371532822),(1257,8523404687681584226503),(1258,123159530176565),(1259,10920940906132697063462),(1260,100066027806774),(1261,62870636662092569238446216),(1262,7121298999746992775313),(1263,9002857884217955983529),(1264,109960826789897),(1265,116560313417780),(1266,136905640607796),(1267,103374594950228149008785430),(1268,257522661627167870579594543126),(1269,1099004218327867565),(1270,1013428676904648840),(1271,113945317250806005604073494),(1272,792726454291169289),(1273,207263780880406),(1274,75564874335441879278280861),(1275,139103590547632),(1276,139105000005820),(1277,1108012517093875847),(1278,135255903985854),(1279,1071983718196297894),(1280,869299194304913553),(1281,130856984846512),(1282,9150620954448621805607),(1283,1040457422433992870),(1284,137455463809135),(1285,13208364209916567396390),(1286,1139536614907257008),(1287,11437373174605322436639),(1288,116558702215221),(1289,6494006103054195196039),(1290,1099004218328064201),(1291,1139539361538744494),(1292,1108016365720871110),(1293,9297978755151536250903),(1294,8486322015906839584791),(1295,11437445226701466550279),(1296,14228357173),(1299,1396146124410372127),(1300,1396149973036482579),(1302,1116998822607650870),(1303,215511728767022),(1304,76171329655754686350377116),(1305,106115690315806),(1306,136355482534008),(1307,126458200121478),(1309,1261038134381240328),(1310,1121515068766961860),(1311,108202698242201285109932073),(1312,1139541563313414316),(1313,9335169528158865555576),(1315,1008919579919884409),(1316,963883583378350217),(1317,11437229051169969717255),(1318,62871559003799854209179781),(1319,869298093987987615),(1320,128658364178609),(1321,14020088513049668460604),(1322,812120101643003631273360564232),(1323,15503769766),(1324,15839584464),(1325,125908041703600),(1327,116561655931012),(1328,74962403692009473789198500),(1329,1108016365720846471),(1330,105563585945664),(1331,869298093987979421),(1332,62870636653085369849487496),(1333,11437445230550093045801),(1334,1121526065091354820),(1335,11437445230550092947487),(1336,13134568226422339739653),(1337,1540278906820018231),(1338,9187455948035270967336),(1339,1639378441399271473),(1341,130857722839121),(1342,73753182891143744275939525),(1343,1540287703248609302),(1344,1121527164602982497),(1345,33249297426094277419122710),(1346,1139542110049312935),(1347,129757473218736),(1348,1396146124343336982),(1349,1261024939570503688),(1350,9335151505515361239240),(1351,15385147564608570695757),(1354,9334917296341484306460),(1356,100617461194816),(1358,869298644079050780),(1360,18858582120),(1361,544992731664138248),(1362,4464580470437675524104),(1363,3088695),(1364,12618969110134735167510),(1365,137455463948478),(1366,227054990114871),(1367,136905574064343),(1368,135255434215622),(1369,12027736547755672788998),(1370,170979897286678),(1371,3210116308882340356127),(1372,3800484190580187119638),(1375,3800466176181677662239),(1376,9335178535360133603501),(1378,1108012517094449353),(1379,127008761307337),(1381,107598235323386772274618404),(1385,4464580470438883541014),(1386,16980435134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ea1f5c06114a9 0x1eea0cac1950c06 0xcd456a41bb899a 0x12c43c087790db3) (w 0x226a0ddc8bf0376 0x207c3d788a30db2 0x30c3e980df0376 0x79e29d81e68377)) (q (w 0x181c0ca86030375 0xfb441e83a0832b 0x1a020ddc61b0d82 0x30c3be87e90962) (w 0x23020cac607032a 0x232c0ca83a181ca 0x21020cac5dd0e76 0x1e0a29dc8290526))) (q (q (w 0x2a52340c7810526 0xadc13546d985ee 0xfa440a426b8b12 0x1e8c530826d02da) (w 0x10c401142b79026 0x207c40c84dd1206 0x12c425082b70526 0x176c2df86d90d02)) (q (w 0x199c279847908de 0x34c3a187030e8a 0x116c23d838d0fa6 0xade2ee873b1196) (w 0x14ec2f2826b0e61 0x30c07e80ff056e 0xdbc1b686190a7a 0x9d422d84ed07d6)))) (q (q (q (w 0x231447f873b032a 0x17743a186cb0e7a 0x1f4c06f80e301b2 0x73410a81a484d7) (w 0x2acc26e42b78392 0x1e04258881f12fe 0x16fc36c8a610526 0x1cf447f81950bb6)) (q (w 0x232c23d87430e06 0x224c36080fd0186 0xadc0b6845b0e76 0x36406386110cb2) (w 0x1f4c071826b01fe 0xfa62ee87450cce 0x137441a84af10bd 0xfe43af43eb8d02))) (q (q (w 0xbd429ec2930f42 0x107c04a868107d6 0x6ec0378415082e 0x5c41f4853b151e) (w 0x196431681e7056e 0x3fc308860d000a 0x9ac06180c701fa 0x11ec06c80e301be)) (q (w 0x65413a845b0fa6 0x23fc3a286370cce 0x1c0c39d88cb0e7a 0x207a002c5dd0e86) (w 0x7320ddc7810962 0xe40e441e780b6 0x9ae071805108fe 0x1221f4c2931051))))) (q (q (q (q (w 0x1a8418b43eb9532 0xe8400243178c52 0x177439d88cb07d6 0xa4c3ed4005832a) (w 0x140ca87dd07d7 0x177439d88cb0742 0x20843c28780800b 0x1eec1368814832b)) (q (w 0x133441a43a19052 0x1f2423883fd09ba 0x1c0c39e88ff0726 0x116c23d83570e86) (w 0x69223fc73b1196 0x1f340be81cb03ba 0x11fc3d142b7856e 0x196430c8657056e))) (q (q (w 0x116c23d83570c22 0x1d14333873b1196 0xd0a23fc2750bba 0x7840ee81ff0632) (w 0x1eba0bec7cd02fa 0x9b42f488150962 0x180c1d04195832a 0x5f40e48191032a)) (q (w 0x1a8432b847f0c0e 0x3f407f86110c32 0x1413a80c3018e 0x34c3a286670d5e) (w 0x37c07180d901ca 0x116c23d83570fa6 0x5f62ee873b1196 0x9d43e680990a79)))) (q (q (q (w 0x2543ac83508133 0x73410a823900fe 0x28cc17a80990392 0x11c41fe84030d02) (w 0xadc1c983990f92 0x186431886590cae 0x31c07e80ff0c22 0xd5c0be833b0186)) (q (w 0x39406c80e301be 0x9d422d87d308f6 0x1d1431b8667000a 0x1cec465873d11fe) (w 0x5843d740058bba 0x1f340e5407f82ae 0x3941f540958392 0x1e7426687e88133))) (q (q (w 0x37c04c87dd0c0e 0x13343ce4005800a 0x232c00288c08133 0xd42002c5dd0e76) (w 0x18043fa417d84b6 0x1e7c2668804832b 0x786266879e83bb 0x1f4c06f80c903b9)) (q (w 0x10c41e941ff800a 0x18ec26e83651312 0x224c05583ec842b 0xd5c063880b01fa) (w 0x1d0c381845b08f6 0x1f4c2ee873b1196 0x23fc279821506da 0x11e426c84a10e7a)))))) (q (q (q (q (q (w 0x3f41c6846f0bb6 0x1c0c22d847b0fa6 0x177439d88cb0e86 0x13741fe83728157) (w 0x2ac15b839308e2 0x184430c86590cae 0x199c06380fd01fe 0x1c0c39e88ff0e8a)) (q (w 0x38c06c80e50e86 0x116c23d83570fa6 0x3242ee873b1196 0x36630088108157) (w 0x2ae0ff80050155 0x1405580c90fb1 0x2ae22883d2800b 0x147207fc2670ce1))) (q (q (w 0x5433541ff835e 0x8f611e866c842b 0xade2b284ef1375 0x290218cc5d30521) (w 0x3dc19643a181ee 0x8f21f5c319065b 0x1544282423d8482 0x98e16a82628483)) (q (w 0x100e2dd85fb0a11 0x43a090c1210685 0xca456a447b8ac6 0x1a9a23fc8090f3e) (w 0x10042a645098aca 0x13bc2b2851a8a3b 0x1541e0453b8b9e 0x10ac2bc4055872a)))) (q (q (q (w 0x39e0738a288783 0x186c00e80170391 0x14ec459453d8f96 0x1fe22a6c1910332) (w 0x13bc280447f88fe 0x17a607b88c28bcb 0x24aa0fac0f703e9 0x3dc18e462d81ee)) (q (w 0x18c607b8982863b 0x265a31dc0f7127d 0x3dc173465781ee 0xba607b82e885cf) (w 0x285a335c0f712cd 0x3dc49b468181ee 0x2e07b800a8d43 0x42007c0f7001d))) (q (q (w 0x3dc3e2401181ee 0x1a8e07b86a28db3 0xe2236bc0f70dad 0x3dc141438981ee) (w 0x1bfe07b86fe8507 0x2942219c0f70865 0x3dc119474781ee 0x1d6607b89688467)) (q (w 0xa1220dc0f70835 0x3dc4c9428581ee 0x3de07b81688ebf 0x5a62f382670e61) (w 0x1cc60b68239038d 0x19c23cec00b0e6d 0x44394430d861a 0x4438f47c58016))))) (q (q (q (q (w 0x4400787328f93 0xa5440947cb8016 0x20562b085808f9b 0x1f363e6829f0009) (w 0x1f1a449c0c90ff1 0x5743bc48bf91e2 0x280a461c07f0f1e 0x15542f448f18ada)) (q (w 0x44007879c9257 0x14de0bf8536926f 0x26a249fc2cd0be9 0x25a640289678962) (w 0x1bd600580110de9 0x1fda4c1c4ed09ed 0x3243cf49898192 0xae038802a9327))) (q (q (w 0x19aa038c2950009 0x3c3e449978aca 0xcbc0fa47c98016 0x201250bc337137f) (w 0x15b43504a238192 0xc942cc835a944b 0xd6e27684f8864b 0x20d22ccc0c9100d)) (q (w 0x6042704a298c06 0x9440fa44e18b86 0x28e60ed8a2b8496 0x1f343fb82990ff1) (w 0x3243038005800a 0x290607287d28f9b 0xfa440847cd8f9a 0x271c21684d6948b)))) (q (q (q (w 0x29562b6858094a3 0x17f42c1822d0d41 0x16fc2ab844b134a 0x298626a885e94bb) (w 0x1a84515856d0afd 0x155c2fe840705de 0x4a53cc5bf0bd6 0x2a460058011001e)) (q (w 0x12549c0750715 0x15cc4e340059482 0x37c0ee4a958b9e 0x20a406181ba83bb) (w 0x1f4c0ee80710c06 0x1652080050f9a 0x20d2038c4d51281 0x120ddc7e90532))) (q (q (w 0x5e413c40058192 0x9442bd41dd85ae 0x3c37a42d78aca 0x1f1600787c48deb) (w 0x68a18dc31b03e9 0x17b40fa41a3843a 0xc6e190831a8f9b 0x1cd2190c8e70af5)) (q (w 0x186a077c0ef01e6 0xdb23e9c0bb018e 0x23ec4d6436d91fe 0x30c3c748fb8f8e) (w 0x2a5e06187789483 0x1d2254cc5690a35 0x217254dc4af0be6 0x1d2242ec1f512e2))))))) (q (q (q (q (q (q (w 0x2aee2648a9f895e 0x15fa55ec0e91181 0x17ec1258ac38ade 0x12c44904ac98d42) (w 0x116c45f897e959b 0x2b3e3e983ec917f 0x11c2568c4af0021 0x1b0c5394927924e)) (q (w 0x2b5e2ac80028d87 0xa8c0028295104d 0x14fe29f863c95b3 0x25fa56dc4471591) (w 0x2b344504add8dce 0xe3452b88b0959b 0x2aec4504adf8322 0x2b8e0028ae19242))) (q (q (w 0x2b962b6824b1405 0x2b9e2a983790a09 0x14302829f107d 0x1b8446588c095d3) (w 0x1d22575c45b12fe 0x1e144904aed89aa 0x2bc6214802295df 0xc0c481810b0e92)) (q (w 0x22a4575892110ee 0x29e425080e515de 0x23ac26c847908de 0x2b645718ae9117a) (w 0x1fe256cc2a3000a 0x15b43184ae3854a 0x2bbe17482f915d3 0x1e7656886d90f39)))) (q (q (q (w 0x18144028af3895e 0x181440285f31352 0x137c4a64af59022 0x18144028af50b6a) (w 0x203c40882a50ff2 0x178a57acad9000a 0x259c57a4af789de 0x17ec2bd4af995b2)) (q (w 0xbc431d8a2b0ada 0x28dc1d3800e95f7 0x1374027843107ae 0x232c32386fd020a) (w 0x249c1b288c10de6 0x2bec2fe81bf0a8e 0xa743fb80e508b6 0x253424f85eb100a))) (q (q (w 0x11e4002880f0b66 0x201c40484ed08de 0x274c19784d695fb 0x5b40c883d71472) (w 0x13dc145804f0862 0x1c2434b810509ba 0xd94379863d0dfa 0xc2449388c1155a)) (q (w 0x178c56a854709d6 0x26a457d8afd0bfa 0x1fdc072845b100e 0x127c2f58805053a) (w 0x1440785b3129a 0xc8257ec46f08f2 0xbc431d8a2b0ada 0x13cc4fc89810be2))))) (q (q (q (q (w 0x20140a985eb15fa 0x2b8c56c8af515f2 0xc860028ad9101e 0xf641ee84210115) (w 0x164c2cf85069303 0x2b8e1878ab695b3 0x7a6144821d03d1 0xa4257ac6051179)) (q (w 0xee426e43318662 0x2be622585828773 0xf5a57ec0c90641 0x1d3257fc04f071a) (w 0x226a470c8e11286 0x181444c49438c0a 0x2c0e2da894c9603 0x2302582c0870149))) (q (q (w 0x12c445047658eca 0xc2e185830c960f 0x173c2b98337138d 0xcde1968a50861b) (w 0xbc431d8a2b0135 0x4c451581129613 0x1d24584c5511612 0x95c4fb4b0b8972)) (q (w 0x2a6654c81f493ef 0x2532586c49f0bc1 0x171c0884b0f893e 0x2c4e26a87c49623) (w 0x7ea58ac4b910bd 0x940924b179252 0x1c243338b16804b 0x13b40ba84f70e22)))) (q (q (q (w 0x17a45284b1784c2 0x2c6e2ae85e89633 0x17fa58ec34501ed 0x1e4c34085e90ae6) (w 0x2c7e2f582fb05fa 0x1fe2555c5eb1555 0x5444c34b21858e 0x2c8e1298582930f)) (q (w 0x191c592c9870eb9 0x23043bf86f302be 0x2c9e3fb80e50186 0x178424f84530b05) (w 0x96c22988149653 0x1ffc4c3875d0a22 0x24c4467863d0b1a 0x1f6407281990c2a))) (q (q (w 0x39446086ef0e2e 0x116c15088090fee 0x140c25681e2902b 0x1f620f1c55114da) (w 0xa6c3ed4a6d8542 0x13c218884c9657 0x41426e83470bd2 0x11fc093814114a2)) (q (w 0x191c37e89870eba 0x2c9c23e86f31196 0x136422d84790542 0x16cc2fe80e50502) (w 0x205223fc50d0bd6 0x32423f828115fa 0xbf417b89a8902b 0x1fda40ac815109b)))))) (q (q (q (q (q (w 0x2054593c2a10536 0x2bf40648a6d0192 0xa844b448158b8e 0x2056064881512d3) (w 0xe82536c0c30ef9 0xc1631d83050ada 0x205457ec0c91641 0x2cb62b3851e902b)) (q (w 0x1c020838b07ad 0x30c58f847e965f 0x202459382a50fb2 0x96c594447f8542) (w 0x1d7423f852711ce 0x23043798647130e 0x3243ec8b2701ca 0x11e423782a1054a))) (q (q (w 0x136440a85b30be2 0x2c7e151889288ff 0x206223fc47f15f9 0x25a257ec81f093a) (w 0x1f724b4c47f0192 0x20bc2998b1f963e 0x13bc2d981e29653 0x1274594883708de)) (q (w 0x205423f85e1106a 0x2c7a0f1c9690b66 0x20bc0f188390a5a 0x17844b48835093a) (w 0x171c40a85b308fe 0x11fe47e8ad483c7 0xa0a40ac5670b01 0x290a47ec35113ea)))) (q (q (q (w 0x258455585730d02 0x15ce2dd855d0bd2 0x258627785bb1519 0x147a2b9c5cf0ae5) (w 0x1ac42bd49698452 0x1ac63a3856515aa 0xdfe1bf81890a0d 0xde420d84430b05)) (q (w 0x106e28185010506 0x290e3f485311131 0x106a546c5bb1345 0x16ec4fc81310b4a) (w 0xa0c48d441b8aa2 0x15444fc82eb0d02 0x246e3f685eb0e02 0x25863df89610fd5))) (q (q (w 0x15440c18a5f0a01 0x60e2dd84ef1346 0x22a24d1c6fd0205 0x1faa52fc5270836) (w 0x1faa58fc7e30836 0x37c3dc4b29923a 0x78c35888b09663 0x2cd614f87f29667)) (q (w 0x1a0417d85e91529 0x2cde1fc8774952b 0x78c59cc0c9101d 0x72402783d49677) (w 0xd940b6838d088a 0x11c413f85130eea 0x97c2c68717130e 0x1bbc31e865d0dc2))))) (q (q (q (q (w 0x66446086151262 0x1d2445084a101ca 0x248414984b1104e 0x297c22d847908de) (w 0x2cec2df8903081e 0xa7c40743d583c6 0x78c1ea87f30192 0x213459981e310ee)) (q (w 0x6e4358891a87ab 0x1be2222c0050a56 0x297e008800b001e 0x2c7c35885231235) (w 0x32435888089237 0x166258fc0050a46 0xa7c58f85eb13f2 0xf5422280051236))) (q (q (w 0x60c40443d5909a 0x3945754183908a 0x21160988282888b 0x22a42b988cf1161) (w 0x209c59a80e5088a 0xf540f18b390526 0x14a40648182888b 0x14297853512c2)) (q (w 0x11bc1ea83b5088a 0x14d42978961053e 0xf541da8445000a 0xe94596418388de) (w 0xb5e2ac82d687ab 0xf52222c1831125 0x217c2218567125e 0x15ce06187830972)))) (q (q (q (w 0x1f7240ac4431029 0x148c41788390ae6 0x20fc00285310a5e 0x15e22b9c1e30306) (w 0x7d442f85690886 0x25a2426c5510262 0x15a42bc857b078e 0x14041bc884d0d42)) (q (w 0x20bc41c84ef0f4a 0x15442df85350a56 0x2a141e78a38878f 0x92c417857b0b06) (w 0x20e435082ef0a52 0x140c2d284ef13f2 0xf1c3ee81810482 0x142b988370aa2))) (q (q (w 0x16fc0f18183107e 0x15941d04183888a 0xc342ac89be83c7 0x16021e3c00315aa) (w 0xf2452b43cf849e 0x15ea222c95f051a 0x276a2b9c559040a 0x70c0fa424f849e)) (q (w 0xcdc2f58335139e 0x12f400185590b9a 0x25340df849d054e 0x11e423780c90ffe) (w 0x70e2d981830676 0x26a2426c5271305 0xcec0e182a7060a 0xcec15741c38306)))))))) (q (q (q (q (q (q (q (w 0x28d41d0491b8306 0x258648185590aae 0x160a0e1c1c31235 0x51c3c7491b8406) (w 0x240c42d863a92d3 0x260e2a885bb0bd6 0x26fe45382030a05 0x147a4edc5cd1619)) (q (w 0xc040fa4a398322 0x242a2f6c5a50bda 0x16cc4fc85a514fa 0x259c4ed4a7d8aa2) (w 0xa9c23785b308f2 0x70c1da81830676 0x2b7622d8adc950b 0xef4413838d113d))) (q (q (w 0x251c21b81910326 0x1c8c33682b50a9e 0x9ac00086130c32 0x1d2446586c90ace) (w 0x12e44bf86e10dca 0x1e5c05e80cf0be2 0x13ac332845b019a 0x14cc27e88751162)) (q (w 0x163413c82cf03ba 0x1a241b4870f1292 0x5d445a886115ba 0x3343cb8b070306) (w 0x435e88a88003 0x33418287968003 0x2a1440787f30002 0x60c19d82a90386)))) (q (q (q (w 0xa3428f4001950a 0x33e26a8a5e817b 0x4120e1c30f03c1 0x6b419841dd80a2) (w 0x5be0b7827884d7 0x11b2135c5d704d5 0x9cc37182cb0166 0xaa62d981be8167)) (q (w 0x442167c5270ef5 0x170c1bf41118b6a 0xc062eb83008663 0x3b21acc35910a5) (w 0x11843b940ed83fa 0xd561aa837286ff 0x1f521b9c52b0915 0x195c42e435786ae))) (q (q (w 0x10de0ce8616877b 0x2c5a27ec5270bbd 0x5d40fd45df8a4e 0x185e292868a83f7) (w 0x2bba2a2c3690a89 0x2cbc4b6468985fa 0x110c1d2803b07aa 0x253424f83c709ae)) (q (w 0x295a1e3c2a90b66 0x1a84117822b1296 0x159456a849f078e 0x2c4a1e3c5b3129a) (w 0x1b5a345c5eb14ba 0x15444a2432f865e 0x110c2b785808dc7 0x24a433181fa8adf))))) (q (q (q (q (w 0x16742d482908e1f 0x7d42d287a48b3b 0x8b4350813113f2 0x28941d047738af2) (w 0x1dee09685bf12c2 0x17ac186832f15a9 0x1dec0728826861b 0x189e313863c865f)) (q (w 0xf5440a82290361 0x1dce3b98a0c8fab 0x2a013c0270715 0xf5a429c0070faa) (w 0x274c1ea87d50082 0x1f5622188530716 0x249c13f8547121d 0x11bc1b2838b0052))) (q (q (w 0x21d60cc88fa90bb 0x16fc2378479161d 0x41402783d6913f 0x110c37986470852) (w 0x149c3e2847d10ba 0x297418180df09da 0x20840a987a11046 0xa5c34583c713b2)) (q (w 0x116c2378479113e 0x1a2e2df81830bd6 0x4b42e389cf0779 0x634004846c90bb) (w 0x1d9412f827f0b62 0xc0c42e8a510612 0x16fc2f5846f08f2 0x12f23b2c12d0b8e)))) (q (q (q (w 0x1d942f5889f94ba 0x11e41e383b301ca 0x23ee345828108de 0x23e41d980e50ec9) (w 0x16fc23c846f093e 0x1e4443a8792921f 0x243c06180e50f12 0x1a2c47d849f11f2)) (q (w 0x16fc22d846f08f2 0x127c2b683cc8d17 0x9ec2f086d70a0a 0x11bc2a889f905de) (w 0xf362e385bf0bd6 0x1a2e00084790d16 0x273c35082a9019d 0xeca067c5c70f52))) (q (q (w 0x11bc23c8765078e 0x3943be83cd0fb6 0x11e414b87db0186 0xab21d9c68b0002) (w 0x40c1833b0ef6 0x14ea1d9c3b30d17 0x227a3b2cad5045e 0x226a43ac5eb0f0a)) (q (w 0x1bcc34b8a6f078e 0x29443d783091182 0x11e452080e510ba 0x1fa440f85c708de) (w 0x41d988a1052e 0x13bc2b88516878f 0xf1c23c83cc8a2f 0xece1d988a10002)))))) (q (q (q (q (q (w 0xf1e34a870b08f9 0xf1c50784cd152d 0x30c07287930332 0x23e21e3c18308b6) (w 0x27641e385b309be 0x42588a6d052e 0x48409540018766 0x1a5446886510d52)) (q (w 0x434541218272 0xaa426a89368003 0x26a400080c915f6 0x18c04784dc8767) (w 0x1764017860d0c56 0x1a5c32987d7141e 0x2ab4379863d0dfa 0xa744c4830f08fa))) (q (q (w 0x60c0a981b908b6 0x37c05d80c71446 0x43fd83b31326 0x23d2017c3b50192) (w 0x11e40178063893e 0xa8c4d484b108de 0x23e59c802f8002 0x19e4481810b15e1)) (q (w 0x248425083030f0a 0xbc43b846f08f2 0x2482047c08f0b7e 0xcbc57588a91616) (w 0xbc00080c9101e 0xbc5664001811e 0x1fb2000c00109b2 0xbe38087eb0a46)))) (q (q (q (w 0x23e3f4852b1135 0x2b543df8875005d 0xab4002812d065a 0x176c0c1833b055e) (w 0x78a197c46f0002 0x4002802f025a 0x1e942f686e283c7 0xece2df85d709de)) (q (w 0xecc3df84510ee5 0xabc00281e30aa2 0x176c0c1833b055a 0x17f20f1c32f0002) (w 0x15642b9851b0b2e 0x2b542b2832d051a 0x15e2157c5d70bd6 0x27e422886a10ada))) (q (q (w 0xcbe2a885eb10ea 0xece00086070305 0xcb21aac3fd06a9 0x1eba16bcad505ae) (w 0x207c4d28ae300e2 0x14bc2b282d710da 0x181c00288051132 0xf1e000818303c6)) (q (w 0x443d38ab70e6d 0x13343e286d90016 0x11342ab8578879b 0x132418482d7079a) (w 0x78c1e38ad50aca 0x201c2918808878f 0xff6482889a879b 0x3241e645718c0e))))) (q (q (q (q (w 0xf1e0008005078e 0xecc48183051481 0xf361e385510b76 0xd9413c892508e1) (w 0x16ec546850102da 0x3343c745738aa2 0x15cc2cf89830bb3 0x207c4818261059a)) (q (w 0x16ec22d83cd0766 0x17621e6c3c70aa2 0x16ec1d98903060a 0x1eba1e3c3c70aa2) (w 0xf1c1d9881f15c6 0x20121d9c183079a 0x40c183b30c0e 0x10b43e543b392ce))) (q (q (w 0xf1e0968a790742 0x29e41d0842d0ce9 0xb5c09683c70a46 0xf1e18687a085af) (w 0x135c02783a50cd1 0x18f437081051386 0x2ab4072813f10da 0x226440f87af0a5e)) (q (w 0x116c23784790c0e 0x40c180050bb6 0x2b5418483b3061a 0x140f183b305ae) (w 0x60c00285710002 0x148c3c841838002 0x28ac48e86a085af 0x2a342d289f905de)))) (q (q (q (w 0x78c0c183b30302 0x14bc29188708307 0x21bc29488a4861b 0x443d3430d861a) (w 0xd8c1af89ba879b 0x132436c80110016 0xecc0f1856514f2 0xb5c4ba45718306)) (q (w 0x30c26c85f10962 0x60c00080050ae2 0x4400583628003 0x27e456d82d7801e) (w 0x60454684ad0b4a 0x78c1d981830002 0x60e47b886c8003 0x1e3a0f1c4b10f15))) (q (q (w 0x12cc37a43b3896e 0x15ce1918aaa8ae3 0x1aaa2ecc4ad10ad 0x12cc3a445ed89de) (w 0x194e2598a908c57 0x12a40f14669896e 0xb4416d867083c7 0x11fe54a847e85a3)) (q (w 0xd7233cc5c91259 0xe141c0800f0022 0x14c1ca88c8870b 0x77607181dc8d17) (w 0x2572380c0e30d15 0x126447c4737829e 0x1e1607289cc8ee7 0x24da3d2c3ef09ad))))))) (q (q (q (q (q (q (w 0x118c4a847a78966 0x227e0758a4a90bb 0x15ca47dc2610ce5 0x24a400d45738ba6) (w 0xdec212807a920b 0x9fa212c5bd0aa2 0x99446a490f831a 0x100448182cd04f2)) (q (w 0x5d422c819b0a8e 0x1d1431280010f82 0x14ac2ee873b1252 0x24760cc861484cb) (w 0x198c38b80cb03f5 0x1e5a065c2610d26 0x249e25b89258182 0x1e442a3827708b1))) (q (q (w 0x17ac16689f91206 0x1544089865284ef 0xc440bc89168227 0x24a45568279116e) (w 0x1d1439d86970c4a 0x1e4429184ed0bba 0x9dc06280b90226 0x16f406087950ef2)) (q (w 0xa0425b804904c2 0x3043c9411384ae 0x304089877c82f3 0x289a089c4b702f2) (w 0x6643bc85dd154e 0x5e413080c10a56 0x23ca089c4b70226 0x6645694179810a)))) (q (q (q (w 0x15c213bc2610a56 0x27e433a479589aa 0x1e0a479c4b30bd6 0x1e024a2c0c1096e) (w 0x25262e989478182 0xbee17d85e901ee 0x15642f4894914a1 0x16f423c82fb1206)) (q (w 0x137217dc4d9096e 0x135a4a4c5fb14f6 0x25462fd894b86fa 0xdf62fd820506f9) (w 0xaaa4b0c4290761 0x3a448e496784ea 0x260e2b6895092eb 0x264e26c84790d02))) (q (q (w 0x264a089c11305f5 0x260a17dc2eb0506 0x260e17586810506 0x44e2de847f0225) (w 0x264e25b80c10ca5 0x249c08989bb89aa 0x3a44f985dc8227 0x273607282769387)) (q (w 0x44e08986071289 0x98407489630e99 0x44e08989268e9b 0x249e23c83b50945) (w 0x2516126856f09ad 0x1f64082825713e1 0x5b43a2827f0c8e 0x148c1fb84590bba))))) (q (q (q (q (w 0x156414f890e92c7 0x5044b149d39206 0x6dc4e9879f11ce 0xb2c08b8009001a) (w 0x128c3c2894503ea 0x17c42f48a510b46 0x17ac4fc847908fe 0xa0448185590a8e)) (q (w 0x45c165496389b2 0x274c4a2800903ea 0x249c4b1880910e2 0x17a452885a308fe) (w 0x240c2ac85eb13f2 0x1162493c47909b2 0x20844a2c27f02da 0x258e2d187f71046))) (q (q (w 0x17a452885d3124e 0x240c4fc85470ab2 0x12dc2f584d905f6 0xbee23c85bd08fe) (w 0x249e38c89750e75 0x249c3ec82570b01 0x239c49b856b0846 0x240c25985f10f3e)) (q (w 0x11e42de84d91306 0x21bc47189d291cf 0x1e144a287eb119e 0x16842d188e7053e) (w 0x17ac4fc85e914a2 0x260c48185590a8e 0xa042de847909b2 0x29c4030835691cf)))) (q (q (q (w 0x10ec082848110ba 0x1cec32388c51196 0xbc38c87450e7a 0xa7c09d84150fda) (w 0x1e4c50e88a50f96 0x12dc47388090f66 0x17ac4fc847f0966 0x13644c189030a8e)) (q (w 0x239e14085bd08f2 0x27e423f85d312c5 0x2c6448185470bd6 0x260c481855911ce) (w 0x13642de847905f6 0x11e44a842fb8226 0x249c3ee824b0ada 0x2aa2473c6a10f46))) (q (q (w 0x1d1439d86971196 0x254618489278bba 0x239e3fc84d911cd 0x15b44b1c4230af1) (w 0x20dc259885f0aa2 0x239e3fc86a111ce 0x205a493c531124d 0x2b5411585fb8bf6)) (q (w 0x1fe435088e71072 0x25162d1894491cf 0x148c4a28951138d 0x16f4481854701d2) (w 0x15ac2f589f9106e 0x251625987f910be 0x249c3ee892f0a3d 0x2b5418484290846)))))) (q (q (q (q (q (w 0x217c2b589451072 0x3a447389f9106e 0x239e3d184b30bd6 0x239c40985d3066d) (w 0x11e417d87f9025a 0xbee303811309b2 0xcde26a82f7126d 0x14f435d86d509b9)) (q (w 0x1c0c27a872f135a 0x199c46288cb1252 0x1cec3a181770d2e 0x1c6422c87450e7a) (w 0x148c14080490332 0xa4c39444f589da 0x52c14f879509ea 0x1f2c49b80110016))) (q (q (w 0x194c2a38739001e 0xcdc48183f911e6 0x4259847f09aa 0x17720a5c4b70b7a) (w 0x3944c3433793de 0xbec089814a89eb 0x52c2598a608297 0x1ef20a5c60705f6)) (q (w 0x1d5c4ba863d0876 0x11fc30487f31162 0x16f42f8833b053e 0x209c25b879710c2) (w 0x18cc15a42fb8ef6 0x42420f803300fa 0x914095812f0902 0x1a541a186510e16)))) (q (q (q (w 0x6644ba8a0f0d52 0x22ba019c30f01d2 0x252203ec8d11196 0xcc4588ad50456) (w 0xb3435082130ada 0x12dc3cb813b116a 0x20fc3f9807d0dfa 0x107e3dc877b104e)) (q (w 0xcc2b182db03e5 0x4ac0978109044e 0x1a5438b8651021e 0x3a40cc8a0f0d26) (w 0x8bc19c4033861e 0x7ce2d6826f0a42 0x1dd4050896d14ad 0x214c0108877087a))) (q (q (w 0x9fc104818d000e 0x10bc21481f30862 0xcc45885cf15aa 0x10542b588a909ba) (w 0x1bf420f86cf13f2 0x22d42de87f300fa 0x12dc3cb87b90276 0x209c09684b30bd6)) (q (w 0xce41f880f0ef6 0x110c4658a7f10ed 0x18ac4a48ac90dfa 0x28ac25b87970276) (w 0x1dec41380e905de 0x1a843dc80330ada 0x17ec45841f3901e 0x203c1778a2b03e6))))) (q (q (q (q (w 0x9bc4ef41f38066 0x137421885811456 0x4ec2de8aad0dfa 0x209c18784b70f2e) (w 0x203c367856b0ef6 0xbec41f803303e6 0x12dc3cb87b90276 0xce0a58113101e)) (q (w 0xcc0a584b315d9 0x2c7456b85e88067 0x135c55581138b8e 0xcc2e384d908f2) (w 0x1564102857e8277 0xce411585808297 0xaec0a58307060a 0x15ac21185c71556))) (q (q (w 0x4ec153414b9326 0x264c2e38aab065a 0x4ec0a580030ab2 0xb0435b41f38066) (w 0x92c0e8833914ae 0xa744a6858108e6 0x108c0a589f903e6 0x264c2b58aab0852)) (q (w 0xcc2e385eb0b7a 0x15ac1be414b8276 0xaec2598307126e 0xcb42ac84b70006) (w 0x24dc218812283e7 0x1743ae825909ba 0x1bf44a687d711da 0x1fdc153807d0c7a)))) (q (q (q (w 0x1fe40a18a5103e6 0x12cc09d814b0f3e 0x13642de800108f2 0x4ee01985c70bb6) (w 0x50e0f581ed0671 0x12cc26a89bb126d 0x199c10a413b8276 0x5d42ef884d0e22)) (q (w 0x25da0a5c1990a4e 0x2afc40c41eb80c2 0x1a3433941f38f42 0x272a102c2610296) (w 0xf0a104c9ad0e26 0x15440b342158c46 0x1c487416791f2 0x16f411786a10362))) (q (q (w 0x158c20a86f4844f 0x2ae411087bd0e56 0x124072868b1506 0x13b429283930502) (w 0x8ac59442bb8fd6 0x27e42b886a11556 0x233c3be82bb09e6 0x26cc25985c70bd6)) (q (w 0xaee15080e5096e 0x48409581090569 0x1a5402886510f7a 0x33c187873f136a) (w 0x1f8c43987890332 0x26cc2e3892d0576 0x12407282c7096e 0x33e14085bd0542))))))))) (q (q (q (q (q (q (q (q (w 0x89c52b84290ae1 0x1fb42f18ad50b5a 0x1f2a084c281025a 0x4862e38ad51556) (w 0x18f409083091559 0x12cc0848061020a 0xa8407284b71366 0x9ec23a85048213)) (q (w 0x16f42a889f9129a 0x10a452f41218bd6 0x15942d682270a3e 0x42443885e315aa) (w 0x171c496812d0966 0x48406782810b7a 0x1f6c58981f2819f 0x89c52b4109852e))) (q (q (w 0xf1c4bb85ad071a 0x206403085e315aa 0x42414b87db1046 0x4b44968121019e) (w 0x33e2de85c70966 0x426082898f1369 0x33e01980cf0275 0x4ea090c2a1058d)) (q (w 0xce01980cf0546 0x12dc067c0c10f1d 0x12a4095c033100a 0x1a041418ac28277) (w 0xdf41d041f385d6 0x1843eb42278ad6 0x226c1fb881e8577 0x1fa42de847f0526)))) (q (q (q (w 0x6644d642c19132 0x15ac1d082ac85b7 0x12cc09682c11282 0xb06019813b1142) (w 0x9fc0c3809b03e9 0x4c42d484b31282 0x16f417b89f9108a 0x11243b6409b8aa2)) (q (w 0xd0c11c82450afe 0xc3c50788d10d52 0x66426a87af0272 0x1d94113889b103e) (w 0xb3435089410ada 0x26c41a84b31206 0x1fa43c782c10aa2 0x4ec25b80330b7a))) (q (q (w 0x5dc1b584f88137 0x26a09cc5330263 0x2054436409b8952 0x4ee44c852f07fa) (w 0x4aa0bbc0c11009 0x19c2095c09b053e 0x163413387e103f2 0xc3c4c8837f0686)) (q (w 0x84c26a82d10f5e 0x10540a3889d109e 0x7542118580844f 0x1a8436b826f04fe) (w 0x41401887bd044e 0x1a5c32388c51196 0x1d1439e873b0d5e 0x51c2f5884f0bba))))) (q (q (q (q (w 0x4b41d0881f01ca 0x7441ea40318ad6 0x14bc1fe813b10da 0x1e3c4a081770062) (w 0x4ac41a84b3096e 0x228404d85bd1132 0x12cc4a040318066 0x26c2b589628137)) (q (w 0x12a401980310aa2 0x4ae07286208063 0xe4c095412d8332 0x18f43eb413b8332) (w 0x66444d4227955a 0xc409081768583 0x10a428f41218066 0x6440cc889b0ace))) (q (q (w 0xcc07280610212 0x5de019817685a3 0x51c16887e90546 0x12dc3c7809b0062) (w 0xa5c40242d18066 0x484168881f0182 0xcc25b878f0062 0x2012090c03310da)) (q (w 0xb463c780c10546 0xbae24d85bd1299 0xeca090c0310242 0x14cc3f482a302ee) (w 0x5de09080310066 0x1fa429681671135 0x2c2404d41678b7a 0x22640b382d102ce)))) (q (q (q (w 0x484018803302ee 0x484175886c8243 0xc625480310066 0x81458e85d31035) (w 0x1d142a386250bfa 0x17ac0ba83bf08b2 0x2b438c40338fca 0x2004149881b05b6)) (q (w 0x1f9423f88810066 0x26f2019c0310002 0xb6c30b881b0ac2 0x206c46d87aa8243) (w 0x2b544de83090652 0x24a409088810aca 0xefc3a2873b0d2e 0x43f28033122a))) (q (q (w 0x39424040338062 0x59e39d81219196 0xe4c29781778bba 0x181c418847f1102) (w 0x206a102c0310002 0x20c401982050532 0x81601880010c0e 0x271c19489c30f55)) (q (w 0x1cec49486170ac2 0x14bc01880010bba 0x1ac444042d18726 0x164c14c881b05a2) (w 0x181c4188033040a 0x215a019c0010062 0x44c58e8aab0552 0x23e2102c8870b8e)))))) (q (q (q (q (q (w 0x11e403142d1893e 0x21fc43e8033110e 0xce000803110d2 0xcc16dc4c90bb1) (w 0xa9a019c0310002 0xe344f342eb84ea 0x18f428f88d11196 0x3944da81050322)) (q (w 0xbee14b880085df 0xefc0cc81f10e75 0x2c742e9881b03e3 0x17ac23f89f91102) (w 0x16ec30385351062 0x401888690066 0x4ee296813a860f 0x21a423c82d11102))) (q (q (w 0x11e44ed881b0002 0xc1c44380330b76 0x4018887d0fca 0x95c2f5891885a3) (w 0x17c4303883111d2 0x221a183c5bb09e6 0x221a19cc307054a 0x21f4168830700c6)) (q (w 0xcc018800108f2 0x1764223811885a3 0xc400085f111d2 0xce168803309e6) (w 0x2a633381990151 0x22043f283f710fd 0x46601880010d62 0x1da418c80d3130d)))) (q (q (q (w 0x135c50583f90322 0x1d1439d86471252 0x1584132859b0bba 0xa4c58e89c71002) (w 0x206c2e985730646 0x14c435888810232 0x21f401983b508f2 0x4018887f0fca)) (q (w 0x4660008031040a 0x3da102c7d510ad 0x21d420d88a70b3e 0x17c4474855d1636) (w 0xcc08c85bb09e6 0xf3a07bc0310002 0x187c36b41198ada 0xe2c01481190d42))) (q (q (w 0x29743b4845307ae 0xa9c027805b071a 0x6640728109025a 0x17ac41880330502) (w 0xc443f87e50a4e 0xc1450841098002 0x99600080310233 0x15641968aab10ad)) (q (w 0x200413280030552 0x171c084881b052e 0x812084c0010062 0x22041578565134a) (w 0x23d40a989130212 0x21f43038033110e 0xc400080f71062 0x200408c82a68213))))) (q (q (q (q (w 0x17ac084832f13f2 0xc4000803301ee 0x42617e8a1081ef 0x76c1ec80290c81) (w 0xd4409a8105009e 0xe3418481910212 0x3940b3817b0512 0x1d1434b86470942)) (q (w 0x220413085230bba 0x95c35888011036 0x11e4443829f0532 0xc443f80f70066) (w 0xce407b82a50002 0x3dc018800110fa 0x76c34185428053 0x1eac11783d100fa))) (q (q (w 0x15b44e789c70b02 0xb34178863b1456 0x3043c582610b8e 0x200414e881b11ea) (w 0x181c44380330546 0x21f407b80291062 0x49203ec0310002 0xb0c21483d7004e)) (q (w 0x96451581d902c6 0x110c01d84d51556 0x1e2c03e82a910ae 0xa8c40085c70182) (w 0x181c07b88870066 0x443e80291062 0x1f44fc40278062 0x1eaa013c5eb004e)))) (q (q (q (w 0xb6c0134029899a 0xcb2013c0310002 0x13543e5403192be 0x5d41f080a88067) (w 0x2a611c86a480fb 0x22b207bc5610c2d 0x28ba084c5390c2e 0x185c4d6866f0442)) (q (w 0xe4c0b341098212 0x31405c861a8233 0x8161bd83d682c7 0x88641c8523106d) (w 0x99641b852f105d 0xf4a161c3931329 0xa42168c3dd0086 0x112c00540f381e6))) (q (q (w 0x16408642f18886 0x38c1ce8480821b 0xc1e23186b8860b 0x6861c984650341) (w 0x76a079c1af01e5 0x7d44fd850b045a 0x9c4137835d0ebe 0x24a40d0422d8b46)) (q (w 0xe7446441a19196 0x7d2071c0e300a2 0x17bc1808519129e 0x15943a386a70b4a) (w 0x441af43018646 0xdae0ef894c8673 0x23d21bec5b71259 0x159c50c438b892a))))))) (q (q (q (q (q (q (w 0xece0c988848743 0x3141d988df0511 0x6c21e3c2610172 0xf3e28d8519009a) (w 0x200a1e8c04d0521 0x78a1eac8010002 0x16c54541e38182 0xffc000885687b3)) (q (w 0x1056226893687c3 0x2aa07cc4c701f1 0x3e4244441b8922 0x107e00a810481f3) (w 0x10be0cf839d0255 0x11ce2298255014d 0x122615b804d0a75 0x1c120b7c2e102dd))) (q (q (w 0x440d44918c0e 0x19840e644a1903a 0x203202fc24500be 0x1c2411f86730262) (w 0x1494276865d0d06 0x73614e87e48263 0x18410488c70261 0x211c16c829d0fca)) (q (w 0xb6c44483931106 0xa6c41842db90fe 0x232216dc2db0a17 0xb6c17d45218726) (w 0xb6c06f802885b7 0x14e62e686c485b7 0x159422a82550b01 0xb6409f805f0ed2)))) (q (q (q (w 0xc24191832d1062 0x13343d581750a66 0xbec01388890a72 0xb6c440829d0fca) (w 0x77c4ed405f90fe 0x1da40af878a85b7 0x11e41da82da85f7 0x3dc2ff42db9102)) (q (w 0x34c098859d1252 0x9c444852105b2 0xcd414d883102a6 0x25dc10487ab0322) (w 0xa5c40081cd00c2 0x17c43e82db0726 0x21fc2e68883108e 0x3de3db87e680bf))) (q (q (w 0x200a098c4cf126d 0x1aec1b841cd804e 0x1a0c38786868413 0x10dc48b42db84c2) (w 0x2ec0638618886f 0x14f601388bc8a73 0x18422a1c0dd130d 0x5ec068455d8172)) (q (w 0x39e140804901ce 0x12bc25584c910ad 0x16402981a08acf 0xe861d683a08343) (w 0x12ea2cec5b711f1 0x120a25dc19909da 0x109c04e45a386f6 0x168c03d4427814e))))) (q (q (q (q (w 0xbc617883dc8b47 0x14c0cf86270209 0x177e03088668bb3 0x272a2fdc0611545) (w 0x2a094c0610252 0x171423b4617896a 0xb541d9447788d2 0x2ae24b80aa8c3f)) (q (w 0xa1a0f7c53503dd 0x156c57c41e983d2 0x188e1f784c08c43 0x189e2118407126d) (w 0x157c40180271021 0x18ce20481308c57 0x20044d484b90261 0x4c6408862b07aa))) (q (q (w 0x2c9a315c4b9126d 0x122e1a882390916 0x28ea20ac4470829 0x29bc3cf463b826e) (w 0x255a320c3090652 0x19fa328c4930b96 0x24da329c3d30816 0xc9c3da4661894e)) (q (w 0x171c4fe82068cff 0x1a2e1748350840f 0x2bca346c2670765 0x189c2c046b18992) (w 0x24da313c5650e8e 0x1a2a35bc4430896 0x1d742ff825b0ada 0x18f434b89870c82)))) (q (q (q (w 0x39446086150de6 0x20040cc88050b8e 0x202409d87ff0202 0x2c9c40186b10c4e) (w 0x1a2e40782a50fb2 0x24dc2b6862112e1 0x17bc141803b0b02 0x57c31e8b248d73)) (q (w 0x1adc35c868b0c2a 0x202409d81990ffe 0x39435888050c4e 0x200c1528b270fb2) (w 0x12543ff4627901e 0x16d428885e10a5a 0x43c51388070b1a 0x17fc2b085651012))) (q (q (w 0x18f418488d11252 0x37402d8987136a 0x55c0af879f0eba 0x131440285c7026a) (w 0x122a345c80f0c4e 0xba42b288090a5a 0xc2433185ff0ada 0x1844e489b50c86)) (q (w 0x37426288050282 0x171c31384d30f3e 0x43a245c68b101e 0x234449486411412) (w 0x29c54983dc821f 0x13c12d8453149a 0x18f44c381050eba 0x20242da8807021e)))))) (q (q (q (q (q (w 0x12542af836b129a 0x504345848b0ffe 0x1e7c06e84c5100a 0x203c2e3862709a6) (w 0x15943a38632821f 0xe5c00e86188917 0x21542898671086a 0x72c2c6826903f2)) (q (w 0x198c36482890bbe 0xc4418988d11252 0x14b44da863d0c86 0x266c3ff80611392) (w 0x3740cc810f0b2a 0x202419d880b0ff6 0x134c3cf81410916 0x203c31384c5100a))) (q (q (w 0x1f6200ec80f164e 0x76407801d054a 0x203a087c5b70cf1 0x10d600e89e30abe) (w 0x122e400801d1351 0x15941778309040d 0x1f64030813b1012 0x10d440182a5164e)) (q (w 0x20140a4846f11da 0x122c00e877f0932 0x27944a64435901e 0x764078435003a) (w 0x296a180c5d70601 0x1a0442244358896 0x17541d0448b849a 0x144e2a985e48743)))) (q (q (q (w 0x14c30945d5870a 0x12241d845e580b2 0xd450f4627856e 0x18ac3d389e2806b) (w 0x18ce12d89dc8c57 0x36623c81cd01b1 0x736063835908e1 0x81603483a70409)) (q (w 0x1572238c15112b9 0x114099455d818a 0x11613981150522 0x200c099c0c10f19) (w 0x10844bd81ca8c83 0x14ec2b283b10322 0x422210c2b70912 0x5c1b841098a1a))) (q (q (w 0x170c27789ea802f 0x2d614780b48cf3 0xa3e0088a150761 0x170c27787530856) (w 0x42345c46b001a 0x140c2068387158a 0x175c059827b0a0e 0x169c00485c309de)) (q (w 0x146a004c46b08d2 0x175c004828d0d16 0x3c4147400989de 0x1d4c28d82910856) (w 0x242d882c5001a 0x170c2eb84ef04da 0x175c00482c9016a 0x7d2004c5c309de))))) (q (q (q (q (w 0x170c27781ad13d6 0x83413f40b38012 0x2a642e181870a06 0x13bc2eb80090166) (w 0x11b415f400984da 0x140c2aa827f03ea 0x222a059c5c30312 0x2cc1af40b58c0a)) (q (w 0x146c28c816b035e 0x2413684ef0bae 0x170c4f540b38aca 0x141c4cf835c81e3) (w 0x14640d7835f0312 0x242e184ef0a36 0x2ce2b285d70166 0x7fa0b5c35f1561))) (q (q (w 0x2ac20d6c5d7075e 0x2a0d7c4ef0bae 0xd7c0c485070706 0x13bc0d680090b86) (w 0x2605981af075a 0x1de2059c5d701e5 0x43f340f3827e 0xe1428041ad8fca)) (q (w 0x444a41af8b82 0x129c37a41ff910e 0xa3e30288a0841b 0x2fe05f81dd0c25) (w 0x68e14381a30511 0xa2a15fc4a70e91 0xb1622d80e513a2 0x26a164c5b311f1)))) (q (q (q (w 0x1334038409b8952 0xe0e2da895880e3 0x7ea161c52d0585 0x14b42ef41fb84c2) (w 0xebe2dd86e2875b 0x1f2206c5270975 0x3842ec407d8a4e 0x68603081a088d7)) (q (w 0x11b643c85291165 0x12ee45985231155 0x14063cc8ae50cad 0x14043018ae51331) (w 0x4061827f053e 0x13bc19880f1045a 0x8b62e1818109c2 0x11444d581cf0a75))) (q (q (w 0x1f144b78936839f 0x14ec563838d0322 0x8b427781a9056e 0x144a0d4c1cf15ce) (w 0xd7c15b41cf86f2 0x44007800b045b 0x144e2778ac709c3 0x15f428d8229079d)) (q (w 0x154c0e785930aca 0x6a427784510a26 0x13842a98a588353 0x11440d485d7158a) (w 0xa7c4d441a989de 0x1429580c30efa 0x9bc07881f48453 0x170c0c0827f0b5a)))))))) (q (q (q (q (q (q (w 0x2b9406189b70a02 0x1406459852b0fea 0x144e41c852b0fb9 0x75657381d50869) (w 0x6a400280010a01 0x95c30188928a03 0x24da28ccae70302 0xec42f829f0192)) (q (w 0x146e2808603086a 0x95c30184c910bd 0x146628d85010a32 0x8a426484af0de9) (w 0x6a43f686030fba 0x1dc2114c5190a02 0x10d4323825b07b2 0x23043d987cb0de6))) (q (q (w 0x180c28984cd0992 0x6e4295882301ca 0x14040d480050452 0x15e426f89788453) (w 0x1f2c280c3790aa6 0x6a422884790992 0x80c57386f48a27 0x257c543856b04a2)) (q (w 0xc6228cc4510aaa 0x3ec1eb827303a6 0x2c51b835d03ea 0x132426686d90022) (w 0x14ac28c845103aa 0x140437a41d395ca 0x1464264832d03a6 0x8a40d4845108f2)))) (q (q (q (w 0x6a600285130a56 0x74e0d480010be5 0x5840eac68906a1 0x33414f88088453) (w 0x156c2f482290f26 0x6a401782570b06 0x74c3e58451000a 0x148c14f859883a7)) (q (w 0x6a4002802f03a6 0xbc3018220805f 0x6a400080050976 0x22ac29887f4805f) (w 0x8863a389aa83a7 0x1594335840f0af1 0xbc0d484510002 0x13842978674805f))) (q (q (w 0x257c223844d14be 0x2c1c341a98aca 0x14dc2c18447089a 0x1efc18682510aaa) (w 0x180c41c41a98352 0x1f2c2268a5b04ae 0x180c41742299166 0x297c2268a5b04ae)) (q (w 0x4002852910f2 0x1efc1868229005e 0x8a60178001000a 0x18c43a3860304c9) (w 0x8a42b286271092 0x6a400084790992 0xbe2378005005e 0x6a643c85350fe9))))) (q (q (q (q (w 0x8a608280e10fa5 0x14e11480530fa5 0x20ca114c1f909ed 0x99641f8831005e) (w 0x1b4a186c13b10d9 0x1914385885906fe 0xc663478695151e 0x1fd21bfc027111d)) (q (w 0x73c3e44387804e 0x14ec11883ce89c3 0x22cc2e7856509de 0x8c60dc852b03a6) (w 0x2aba280c0c91111 0x23ac4db45138c1e 0x14662db88890bb6 0x1e6228dc2a3136d))) (q (q (w 0x12644a6452f8956 0x164e28c88890afb 0x164a28cc5191621 0x89a28dc7f50a36) (w 0x1eec113c30f00c2 0x2b2a2c9c51b099a 0x8fc0b8865f118a 0xa2c2c682670766)) (q (w 0x189a2ccc533050e 0x129c3e445178a2e 0x25922ebc4c90b77 0x2abc44b45d98932) (w 0x16c0a7823a8bbf 0x21e42c985de8c1f 0x1764444890d0a32 0x131e26387ba8a33)))) (q (q (q (w 0x144c1d6459381ba 0x164c14486930cc6 0x225c150881104c2 0x66428c88410276) (w 0x3140fd45138a36 0x7ee34987170cc6 0xa222c9c2a10261 0x164c13085df83f6)) (q (w 0x146442081111156 0x144c43c851b0332 0xa2413085928ceb 0x146c0cc85191082) (w 0x26dc03d88888d17 0xa8440881fb1156 0x146c33a85a10d16 0x21e424e85191082))) (q (q (w 0x131c44b45138a26 0x131e28980e501ba 0x2222289c5010b25 0x21042c980c90b3a) (w 0x131e26388b30a32 0x210426384990a25 0xa5c09844c78a32 0x32426385139052)) (q (w 0x2044060852e8a33 0x20a428c8889052e 0x24a446644c7898e 0x1a6c3a2873b0d2e) (w 0x241a28cc52b0332 0x5443bb451b809e 0x13f60cc84fc8a5f 0x22f2239c07308e5)))))) (q (q (q (q (q (w 0x29122c9c4c7005e 0x114c0d4459d81ca 0x57c12d8231014a 0x1fd44c387770526) (w 0x191c082804f053e 0x1e642ce88c10de6 0x228c06480c3136e 0x228c4e280050b26)) (q (w 0x1f22118c8bd0b26 0xba42b6859d8812 0x280412d84d50ceb 0x21040a887770652) (w 0x1eec0a4879902a6 0x164c45182310282 0x205c49581a68463 0x1a7c45141a784ae))) (q (q (w 0xcb2345c2310b26 0x1bc2222c565088a 0x5ec14581310382 0x230431e86f30d2e) (w 0x111441480e5155a 0xdac2b282070612 0x1a2c455853310f2 0x1fd411885931146)) (q (w 0x1a2e55a828a8383 0xa5c414819901ca 0xde41c1469f8462 0x1eec2d284d50f92) (w 0x1a7c184830f0bfe 0x20a415088410b8e 0xef234fc231052e 0x1e6457384350406)))) (q (q (q (w 0x1cfa358c0c30f92 0x1eea35bc0e5156a 0x15ac2b686b70d62 0x210441481990d3e) (w 0x26dc11882a1052e 0x14b4455869f90f2 0x1fd40e088b30a4e 0x1bfc3d2866a8383)) (q (w 0x178c2b284ef0d63 0x1ddc47c849f08a6 0x2304379864709ea 0x228c237847901ca) (w 0x26dc47587f50b26 0x8c445985c90bb6 0x1ade27a87768b27 0x164c3fa813b0d3d))) (q (q (w 0x10360b8840c8d3f 0x5c427b8a77038d 0x186445b87230ce2 0x1c5c063828b0c36) (w 0x1974384869706da 0x1bb4377826904ce 0x230449886150de6 0x10bc34f88ab09da)) (q (w 0x116c43288b901ca 0x1fd42c981990382 0xe7407589e88383 0x8c40e0851281d7) (w 0x71e2b282068383 0x7041b6c275136d 0x32415181308383 0x225a0e0c2310382))))) (q (q (q (q (w 0x2b1c3e44231862a 0x22242e081cf09de 0x1fd429588b30382 0x13bc11881d30352) (w 0x74c0d4852b1166 0x170427041a98fea 0xe9444b81c11112 0x9720e9c2b70752)) (q (w 0xdbc1ac422b8456 0x976258878c8463 0x7e454480910491 0x14c0cb81cb0392) (w 0xfb430988df0cfa 0x1ad44c284170da6 0x23fc54786cb107a 0x1d0c34b86470cce))) (q (q (w 0x207438c87450e7a 0x225c15088950526 0x212c3db888b0962 0xda429984f31122) (w 0x200c05d80c700c2 0x20cc061878d0192 0xad41d989d680a7 0xad622082b28123)) (q (w 0x2ec03080fd0b31 0x117415a4315818e 0x37405783e707c6 0xda41228315020a) (w 0x1b7c06186470d2e 0x2ec30986490fa6 0x199c11f830b018e 0x2be29c853300c2)))) (q (q (q (w 0x1eb43ac84551355 0x53c09f888f0ed6 0x2bc4eb83430332 0x2442f382670572) (w 0x1edc44588910616 0x1abc27980c91006 0x14cc0308667047e 0x30c3c680c70176)) (q (w 0x2252057c84b0a72 0xad640e82970c06 0x2be0648803015e 0x2bc16980910569) (w 0x200c448884b0a72 0x184333823f0192 0x24606380bb0a66 0x65c145833d13ad))) (q (q (w 0xa5c40e80e10876 0x14cc0488603112a 0x191c34b80c91006 0x30c12e40918cce) (w 0x222c0488897015f 0x13cc06488030f6e 0x1edc258888a8123 0x32406188030f1a)) (q (w 0x8c2070c89709e6 0x25fc299858b06ce 0x1ad44c28417006e 0x24436686e90e22) (w 0x3841b4889100a6 0x6f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,139104932954300),(2,66527433515093),(4,127008962437301),(5,13826097285),(7,13826097287),(8,13826097299),(9,702641815212294172),(11,11953868503918762827785),(12,51177306242105847302383458256748167174),(13,886396201694690895436865437737),(14,106114952658996),(15,7674638256168252850309),(17,71637267500358471861739718),(18,6936718953624775114885),(19,2072663),(20,123709285892126),(21,7231862353554427674757),(23,123703179010133),(24,130855843913911),(25,126457528705126),(26,886458763716739102561779728391),(27,64681257979041852273532951),(29,13893181616),(34,40877939517238254298639882952757133456),(36,1491011),(41,64681257979041852273721385),(42,99135754523020228232028167),(47,75264044941172009836642377),(49,9335174020763913715912),(56,13691510880),(59,1067447680156934276),(61,1031443076219551945),(62,1072164286016540534145626316841),(63,869283249305419806),(64,62871559003799854343397511),(65,73752887684684622807498884),(69,1035945575865442438),(71,8486511172590022500448),(72,1072120755279118359914915307561),(74,6004316231099598000573751083728900),(76,123706332741662),(77,139102516789344),(84,869298092913451057),(85,1013427027637223620),(86,3088743),(87,1139534415144861781),(89,8523251546600273862791),(90,1008923972664475713),(94,1071983718196306103),(95,983009019209995691255138590738),(101,93997782959210404992327709),(103,123155772080181),(104,25389877416327517323706372),(106,136905573966025),(108,810714459890442292),(109,139104060186805),(112,7895764965432591294505),(113,463918593126694919),(115,767549121592844646420557381636),(117,257522661627167870578587910151),(118,4575283464424686755886),(119,8264965591174996852832),(120,125909249466541),(121,711654507393851420),(123,8412679167448890220630),(124,4990029900805916650421184577552518),(127,14905446623357811671084),(128,16711852233),(129,193528073035808),(132,7261357684284088551168453196193858),(133,136353469243512),(134,12101532542244949114885),(135,136904701550793),(136,1121531562515243209),(137,139104932602047),(140,1697913690206576695),(141,8818611126460476784800),(144,227054990180407),(145,13960339632),(148,30528070408617471045271574),(149,3837386685926659776550),(150,3837386685926659776553),(152,136901278269492),(153,117658213859381),(156,13134536697924534214661),(157,463918595274367017),(161,864796144030818462),(165,3984960646211910934569),(166,1396149973036736543),(177,224854557499398),(178,1031448024021803144),(179,207263780880439),(180,15237573608719084118071),(181,9076838540033634910340),(183,11363757328498919055401),(187,544992735355519031),(188,7010555477762455625873),(189,1396163717401862197),(190,869299194304921745),(193,9187586551327100764232),(202,1134999473195065384),(205,108203325431501441642864647),(208,8376892688969767052955846305038345),(209,767611684168060962188527058950),(210,10847144912193109417990),(211,127008962519209),(212,1134999473396588649),(214,1139528367697362984),(215,1062975421309165774),(221,1008906928287907880),(223,139104597156028),(224,138546787311701),(225,8301845516840581128244),(226,10921215611965601529864),(227,136904701362273),(230,102762605759835960655773702),(231,1099005318041018569),(233,1135034115059949692),(234,8412584596805055152285),(238,1261055727171272711),(239,16712114407),(240,123707138146334),(241,139103321096245),(243,10920940892388331913233),(244,6287809439765410196378456122703894),(245,3579060203604106616863),(247,10921017467326362361892),(248,36573843430028459395964969),(249,9335115465172194959549),(250,12483674284),(253,11474338740137988890665),(255,1139547059529613432),(258,69218862422775455957721223),(259,1121527164602663009),(260,15052921508301967499268),(262,1013427027972522024),(266,31435023117833409923301384),(268,235851754373152),(272,15503851713),(273,1396146124410445839),(275,3210062267336079253535),(276,107598382910851810972803117),(277,7084410009151618744464),(278,1040457417802956932),(281,75264155684704446714396840),(285,31433842382079912250097672),(286,14610298719827592028177),(287,89464348029149190027550728),(288,139103590449316),(295,7674633752569565028488),(305,1387177408666705956),(306,9150598488138068787264),(309,8523220018653901873302),(315,4464575966839457521686),(318,4464580462741496823816),(321,12953534641),(322,1135034114992636076),(327,1117015861279785025),(340,139104932700348),(343,16980435127),(345,31435207625812043975131144),(347,15504023750),(349,10330568534581466963999),(350,129756332302505),(351,1117016416941883512),(352,8486511133003174191143),(353,12101528030948740333609),(354,3210116313280856645670),(355,1139547607808778304),(356,139104932913368),(359,13134545706772720951337),(360,972891882211803271),(363,15235399884),(365,93393320049403090404974596),(370,1265541735216627743),(371,106115557138606),(372,106115557081245),(373,105565331456053),(375,71939609054679745840807944),(376,972888033585070213),(381,7822288770497255800848),(384,15503728823),(386,188023401275399),(387,22951944211),(389,14905446628856175190060),(390,67707225059972261620408361),(395,32038895686787773401235486),(396,3467936037169352932579636176921313463501062175),(397,106115691372716),(398,106115691282591),(400,761165517469425716),(402,906280312082334367367880622150),(406,12819292332),(407,1139536614034841781),(408,1031448572972146821),(409,12101532530700077023273),(411,36574064795469738422878230),(412,927853686780117124),(415,118210922348574),(425,80273342496835),(426,30226134187202777844858884),(427,30830486416546749686530052),(429,13134550211474074664996),(430,108311694327940),(431,109411205955716),(432,116008275722372),(433,124804368744580),(435,107599010100150317097787465),(437,16711999704),(438,138546787295285),(440,11953868503918762827780),(441,89464975227449398050234376),(442,15052993570294320373764),(446,136905708183753),(447,139103657705574),(449,1121522216464916676),(450,125908377256133),(451,92367298945064),(452,73752887684684622807548104),(453,139104932782281),(461,1117009819401953400),(463,13208413752811003355174),(464,127008962699471),(465,15053002578593220976646),(470,10920936402533539455012),(471,1139548160047988917),(472,963883583378350214),(473,2150098843603716459575852614696964),(475,31435797944143150066507784),(476,12986944717192318681097),(477,1071986467646464175),(478,815247201609703581),(479,206716306792489),(480,129756332417223),(483,8052884167513039545321917522477097),(486,7600977379562731110430),(487,74357719596934550942761128),(488,74356280566225577106915463),(490,1139528367697461300),(492,1261030437732663313),(496,1139528367697674444),(498,99135754568059523376398344),(500,1135013221117165622),(501,824256599887757462),(504,112709740839044),(505,137455665529022),(506,113809252466820),(507,4464575992130506776617),(508,106115489849489),(510,8486529217774857560160),(511,117661570269270),(513,9335083949869669785764),(516,15973589168),(518,32644797613767974040477737),(522,123709085351988),(524,13208337187768711651407),(525,1013428127148851396),(527,153933775552517),(528,732930327172600533612495183880),(530,1139536614303375561),(531,7637744768020833730696),(535,468430991934283783),(537,139101174489269),(538,125907840344240),(539,32704555895081730669069113375939151433695290867716),(541,1261038134985228295),(546,1040450824424644791),(556,544994935452770340),(559,10920940922624901677063),(562,1540287703248609299),(565,3800358072196891148295),(566,9298194951023394496617),(568,1261061226876813329),(569,7416370328338242347144),(571,972894630655205523),(573,906280311418238056168472035369),(575,139104597369025),(577,8449559153044570308740),(578,62870636653085369849487502),(580,15504023687),(581,139103590424753),(584,7084207323526202335329),(592,1139528367697477686),(594,7563957791725995540620),(605,9298194966416557285481),(611,138555177050236),(616,118210385682465),(632,1135037413527748780),(634,10330613578273650974737),(638,33249260523575288963399721),(640,138552693194805),(642,129757741613220),(644,16779108542),(645,1121512867729408064),(650,1396146124611698710),(651,1121523316177944776),(652,4464575975085928947734),(653,1013428676904665097),(654,1639370194458026028),(655,130857387475110),(656,3800421132486070943752),(663,1134986279256858657),(667,125907236135081),(668,222656809418758),(669,15504023718),(670,136347764326487),(671,10367534088020646502422),(672,186922815889476),(673,10330613560680525324305),(674,3800484190580992712745),(678,9298190405637694103591),(679,1639378441399271468),(686,216058464477190),(687,16711868629),(689,201218077605934),(691,15100780628),(695,113812943798447),(696,1139527817538895912),(697,139102114029751),(702,136905574064341),(712,15503827137),(718,1135037961806938236),(721,69218973125754596407705732),(727,71949455215093599784251209269962375176),(733,1135030815451365500),(746,9003051565392561029325),(747,138553566339196),(748,16711950549),(751,255046175499114172394724704278),(753,16711999714),(754,1787969188669833225),(756,12953575596),(758,1040457422299799716),(761,138553767764175),(763,154487222870038),(765,4464580480333884162070),(774,1751936540138848260),(775,31434469602905265436540945),(776,1769950938648330244),(777,1787965337157812228),(778,1860034478551121942),(779,117111814070405),(780,1823994134176776196),(781,1842008532686258180),(782,117658213859413),(783,170158797070203461017491916287379673071620),(784,112713432170669),(785,138553499181212),(786,3547445),(787,1040457422366949576),(788,1769972931565568044),(789,139102046814260),(790,1630405),(792,1135037963283333292),(793,869299194304897169),(794,3514641),(795,3547409),(796,118210385412126),(797,1261038134314115080),(800,117659825045590),(802,3514649),(803,3547417),(805,18740379571072435893780502),(808,136904567431383),(809,8412688191693260398790),(810,3252517),(811,103915996954781),(816,1013427027972620340),(817,3481897),(819,3547433),(820,139102516789276),(821,1135037963283595468),(822,1783483730447679532),(823,14499618272979467206722),(824,1819512527466643500),(825,11363649245956354228265),(826,76169927563578650085531772),(828,127008962420909),(831,137455463833775),(832,139101174472878),(834,3416373),(836,1026926830597570717),(837,3210116308882340233238),(838,2150098842696874520912291057254404),(840,3449143),(843,3547447),(844,10920940921525859852293),(845,206716307038249),(846,3350845),(848,139100905971886),(849,135255903707313),(850,869298093987987519),(851,137454927274174),(853,1031448573777617060),(854,1396220893684228149),(855,3547457),(856,623996137519415081203855392913),(858,12101519022650443767849),(859,693322589639669468495813730345),(862,16980418748),(863,138552894521374),(865,257517825333530544712203034632),(867,118211727753246),(868,3481929),(869,3514697),(872,4464580474287509880863),(874,11953868506667541897220),(875,1139548157161939118),(876,15101165703),(883,3514709),(885,963857187447693335),(890,113263389245480),(891,1026900988382969956),(892,900800198816596040),(893,954843394345042004),(895,1108016364176793745),(896,47833655017479),(897,3514721),(898,864771401797632064),(901,3514711),(902,3481957),(906,1135017063770292289),(907,3481959),(908,206716307021865),(911,1134987379439861884),(915,963850593599782998),(916,819735405523927094),(920,10921269719486788083750),(921,1035908187637710950),(922,1008886589873487968),(923,1261048032200409105),(927,1396151622304055327),(931,15503728817),(932,136353267941496),(933,3416445),(934,3210048756537197240351),(940,815248850004713617),(945,1031448023216267433),(953,1121530463137833173),(957,1139547057448984696),(962,100066162040855),(963,130857253478605),(973,125908511531209),(974,8301962686854803464244),(978,123159665287326),(986,137455463809199),(987,1026920227353051177),(990,222655534047238),(992,4464575992129231691817),(993,1878056575655624777),(994,113263389360182),(995,12618036865013211799574),(996,138552291197052),(997,126457663291494),(998,139105066664108),(999,1697904891965784086),(1000,4464566977232523042854),(1001,224855832674310),(1003,1261055728781877256),(1016,227054990057510),(1022,8486403092793753395252),(1034,127007486189744),(1035,15839584432),(1042,6937173413731375992851509940633687),(1046,7379517371482253041727),(1054,1531279404750774345),(1060,9298185943824139755625),(1062,13134568225872583925796),(1064,7674633752569565028492),(1066,32038895664264827462058000),(1067,116562058641492),(1069,137455463686303),(1070,188022327271443),(1071,113263389442112),(1073,1116972980930379896),(1103,11437373169107428777991),(1115,13208337187768711503919),(1117,1012738319093439253098075930628),(1119,3800484190580992712726),(1120,188022327517206),(1121,869283245211238428),(1122,3416421),(1124,391851652635869192),(1125,3383639),(1128,3383607),(1129,2547993),(1130,3099395317541934088198),(1131,188022327238678),(1132,1396149973036736534),(1133,11437373172956055117855),(1134,6936696435076882391180),(1135,1787965339640979460),(1136,26297272838398426908868639),(1137,7969952822025367494789),(1138,188022327394335),(1140,1067469668241670228),(1142,8006697641899207491636),(1143,8006751685094735937600),(1144,123708548448431),(1146,16980582616),(1147,136905708282069),(1148,136905574113496),(1149,11363649245956488470569),(1150,619028357324096065914090545309),(1151,3416405),(1152,1139544861513105604),(1153,139104597409980),(1154,1022569606016082725675769102377),(1155,1013428676904665224),(1156,954869236693827668),(1157,1121526064957112516),(1160,139104060145843),(1163,421967749342159459622661963987299036446724),(1165,129756332138661),(1166,15237474523478155927574),(1167,3088693),(1168,136349911810133),(1169,7563957791726800871560),(1170,136349911810101),(1172,3383655),(1175,130855843733671),(1176,3210102794234831880214),(1177,8412679160296561352741),(1178,130855843766437),(1180,1387141674270367780),(1181,178283314408939000453610389508),(1182,1396149973036736550),(1183,1711471770639220844),(1184,123159128408160),(1185,1035951067986968641),(1187,100066027552821),(1189,8781713151757471056030),(1190,16712106200),(1193,107599010100150317097787460),(1194,864791192402665526),(1195,136905708314840),(1197,1121502422301589544),(1199,15973613741),(1200,117661167575174),(1203,136351657033781),(1204,1008892084880941089),(1205,954868682508214356),(1207,391851654179627046),(1208,16845750444),(1209,130855776870576),(1210,15237474523478155927583),(1211,436896997308620808),(1212,72241804197143180798927044),(1214,2398324448454615752712),(1215,1531279404348096585),(1216,69521204585161854402232454),(1218,12101519016052702871593),(1219,1261061224729329681),(1220,100067638419510),(1221,1135023660840157249),(1222,8412616117598292582454),(1224,1396151622304153631),(1227,1135034114992898252),(1229,136905573982409),(1230,1121513960731312182),(1232,16980492493),(1233,226513421869088),(1235,10920927395334150496294),(1236,12080873557),(1237,15503851696),(1238,13208332683068834390054),(1239,1396149973036613663),(1240,136904701567189),(1241,105563586043937),(1242,2287643984012358369288),(1244,1265559329550417942),(1247,73753182891143742128267432),(1248,963849490866184201),(1250,138551350992993),(1251,139104731644094),(1252,1261048030589878294),(1254,4464575984431777882153),(1258,123159530176565),(1259,10920940906132697063462),(1260,100066027806774),(1264,109960826789897),(1266,136905640607796),(1267,103374594950228149008785430),(1270,1013428676904648840),(1274,75564874335441879278280861),(1275,1139536613766340777),(1276,139105000005820),(1279,1071983718196297894),(1280,869299194304913553),(1281,130856984846512),(1282,9150620954448621805607),(1283,1040457422433992870),(1287,11437373174605322436639),(1288,116558702215221),(1289,6494006103054195196039),(1290,1099004218328064201),(1291,12819202207),(1293,9297978755151536250903),(1296,14228357173),(1297,123157382692949),(1299,1396146124410372127),(1300,1008911878036856928),(1302,1116998822607650870),(1303,215511728767022),(1304,76171329655754686350377116),(1305,106115690315806),(1306,136355482534008),(1307,126458200121478),(1308,130857387474983),(1309,1261038134381240328),(1310,1121515068766961860),(1311,108202698242201285109932073),(1312,123155772080213),(1313,8412724196295184293984),(1314,1135013217291386932),(1315,1008919579919884409),(1316,963883583378350217),(1319,869298093987987615),(1321,14020088513049668460604),(1322,13960085679),(1323,15503769766),(1325,125908041703600),(1327,113263389507656),(1328,112163072237632),(1329,1108016365720846471),(1330,105563585945664),(1331,869298093987979421),(1332,62870636653085369849487496),(1333,11437445230550093045801),(1334,92369446412328),(1335,11437445230550092947487),(1337,1540278906820018231),(1338,9187455948035270967336),(1339,1639378441399271473),(1342,9335174023512558469308),(1344,1121527164602982497),(1345,33249297426094277419122710),(1347,129757473218736),(1351,15385147564608570695757),(1352,113263389147164),(1357,9298276031216628244600),(1358,869298644079050780),(1359,1117016416471720056),(1360,18858582120),(1361,544992731664138248),(1362,4464580470437675524104),(1363,3088695),(1365,139104731390142),(1366,227054990114871),(1367,136905574064343),(1369,12027736547755672788998),(1370,170979897286678),(1373,136354542624888),(1374,1540278907021221919),(1375,3800466176181677662239),(1376,9335178535360133603501),(1377,1062963875161702575),(1378,1108012517094449353),(1383,32039855016569795229794310),(1384,123708883837075),(1386,16980435134),(1388,135805055565988),(1391,1116958685131235367),(1392,136347495694421),(1394,123708548440233),(1395,125907840344228),(1396,1135032462235525292),(1398,136353133355128),(1401,1013423177936904244),(1402,1135043453593067585),(1403,16711999717),(1406,9187455929888497270838),(1407,936859236565573641),(1408,1026943868732211265),(1409,16711983320),(1410,62871780364728738858016904),(1416,136905574064329),(1418,1139523968308584512),(1421,139103590424767),(1422,139104731275453),(1424,1139547607807819828),(1425,129756332302509),(1429,1121502421362065448),(1432,1116979577060253719),(1435,9150454358652784410640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b41cb8367159d 0x8c63e983a2832f 0x9761b3858b12fd 0x11040a782450475) (w 0xe412e866f0db6 0x20f420b81970462 0x1ba438886b5130a 0xdc04887b70d9a)) (q (w 0x32440180e100a6 0x13cc448884b00c2 0x70201bc3690a66 0x200c40083d50c0a) (w 0x83c20984f08073 0x2462e688f680a7 0x235201cc46f0071 0x4fc0f040e183ba))) (q (q (w 0x23b401c8804832f 0x1fe43ff8495093a 0x1a9a01cc5db003a 0x15942d284150062) (w 0xe3c1f240318bc6 0x201426f836a8463 0x176c00e87f90c0a 0x70c162425d8262)) (q (w 0x1fdc1da825d0ffa 0x181440288f71002 0x743fc81310b8e 0xe3428d42b58bb6) (w 0x65c0e182c5136a 0x200415a87ff093a 0x20143fb80e511ee 0x743fc85c70c0a)))) (q (q (q (w 0x279a15ac1310bb6 0x2a1a15cc8d11196 0x1144483802303b2 0x14343fe849d0222) (w 0x24ba011c38d0bb2 0xdac2b28a5709ca 0x171c1c680231012 0x296c2b5879c8047)) (q (w 0x1d7412c84550b02 0x30c403877f0e6e 0x743fc83210a4a 0x202432380e50bb6) (w 0x8c53986f304ba 0x1fdc2ec880108b6 0xb74121834283b3 0x24ec14382670ce2))) (q (q (w 0x107c0e185390176 0x6740ec8197020a 0x191c12e8809033e 0x1bcc15a86af0d2e) (w 0x1fdc072802314e6 0x1fe409887fb1016 0x116c0dc85db003a 0x8e14e85d91002)) (q (w 0x78406f89b90fad 0x1fe41da87fd08b6 0x1f6403085db003a 0x173447b88010046) (w 0x176c00e82a70062 0x2bcc4f240318046 0x178408885f10be6 0xa9c09880390b9a))))) (q (q (q (q (w 0x1ffc2ed801d0046 0x131440140238062 0x19c2011c0230063 0x181409840398a72) (w 0x743fc8023100a 0x84355401d8bb6 0x202011c5ab0906 0x203a040c25b08a6)) (q (w 0x366402801d01b2 0x180440884cf0c55 0x200c402801d101e 0x83c03b40d981b2) (w 0x364264866080ef 0x203c01780308263 0x3640988801003a 0xc62268a5a803b))) (q (q (w 0x36602e813d1545 0x21ea098c1f30bf9 0x72057c4a9015e 0x70e14f81978192) (w 0x720ecc4c907fd 0x129c0ec41e1819a 0x90e30e887a83e7 0x90c25785f307fd)) (q (w 0x10d20f9c0af03e6 0x6641ff8ae70e62 0x14ac3a286670992 0x1144110888f0d36) (w 0x334174878c8487 0x1d8c00e85e906a2 0x1f9c14f825715ca 0x29bc3d642438486)))) (q (q (q (w 0x187212ec3090652 0x9741a882ab05ea 0x108444783730472 0x17743a286970cce) (w 0x70c3f3853500c2 0xa042ed824310d6 0x122450189608487 0xaae2b28747056e)) (q (w 0x173c2b284ef079d 0xb161498196856b 0x1902121c243103a 0x259a169c2930956) (w 0x27041b943158bb6 0x72190c23904b6 0xc541a8833d85ce 0x20743a286670642))) (q (q (w 0x21ec3f382d30d36 0x90e155888f0486 0x90c12b803107fd 0xffa018c56d0ad6) (w 0xc601884c90f0e 0x223c5378aa70d35 0x90e40e87e7056a 0x115429480d90ed5)) (q (w 0x1d8c447858310d6 0x155406e8243034e 0x17a440e87ad0506 0xc9c1918329063e) (w 0x20cc0f980310612 0xc605788970c06 0x205c44785230da1 0xa0c19487ad0612)))))) (q (q (q (q (q (w 0x156458d888d063e 0x10cc00e82610bd2 0x1eda0d3c323103a 0x21ea0f9c2f713f2) (w 0x3342018423070a 0x1e342cf816d0afe 0xbf458e89390ada 0x122c4fc82cd0d02)) (q (w 0x24a403e888d0aa2 0x1cf439d8625118a 0x7cc00e85dd0e8a 0x2b54447852b0bd6) (w 0x1dac33381e680fb 0x24cc11c825b0e8a 0x744fc83510bba 0x20742e98293163a))) (q (q (w 0x17ac3f3852b00fa 0x79e0d38ad5111e 0x95c1a882fd0c81 0x225c0d381e7053e) (w 0x222c30386011066 0x12a443d40318062 0xc40b0861c834f 0x17e44a541a7834e)) (q (w 0x11fc2b287470652 0x36c0cb41e795aa 0x70c3f3424390f6 0x90c2ac85e900fa) (w 0x1f60d3887b1116 0xa7c0e1c0c10039 0x90e03e84b70f1a 0x1f9c0a581f30039)))) (q (q (q (w 0x151c2a8888d0486 0x223c2f584230262 0x16f40d3888b03ce 0x1f603e84b307fe) (w 0x135c0ab82930c81 0x69c03e881d0ae6 0x1144110407d8062 0x1804271888a8263)) (q (w 0xc6018807d112e 0x225a03ec29f0039 0x181c4458603095a 0x222c0ec80311066) (w 0xc601888330c0e 0x19020d3c2f70039 0x21ea0ecc2e705d2 0x100407041e7806e))) (q (q (w 0x17ea070c4f909ee 0x1fc439d41f381ca 0x90e0cc85dd0443 0x162c14481bd01c1) (w 0x37402d8aa281c3 0x55c0af87bb0eee 0x1afc44b429f826a 0x16c55180e501ba)) (q (w 0xaae3bb88a302a2 0x13e435d83df06e1 0x6f42c5861b06ae 0xfdc23e885d0902) (w 0x14403080e50fa2 0x5f415541bd80ae 0x6a43cc829f153a 0x1dda0bec7f507d2))))) (q (q (q (q (w 0x150c027887908e6 0x50455081051392 0x17a419487bb01ba 0x228c0be8799053e) (w 0x12ac0d487f507d2 0x66419b417d8f32 0x129c26187c8853f 0x11e43cd87b68557)) (q (w 0x231446581bc856b 0x22ac38c873d0e76 0x7cc551887903a6 0x3740d487f510ca) (w 0x90e1218896837b 0x2a844e482b510f1 0xad415588a2856b 0x22ca155c7bb01ba))) (q (q (w 0xaac44b8243037a 0x1fd423787bb026e 0x6f60be83e90352 0x382155c5bb0996) (w 0x2314465847d0b1e 0x1cec05b86970c8e 0x1c6455187450e7a 0x7cc43c81d31156)) (q (w 0x22cc15588a30292 0x11bc44b824301ca 0x5f41f481a90fea 0x38409386be81c3) (w 0x37435f40e1837a 0x38415088bc82fb 0x6a6013886a81c3 0x1a320dec4cf0e91)))) (q (q (q (w 0x70444441f384d2 0xa8400e4243912e 0x271c08d80028557 0xe2e38113163a) (w 0x13d208dc1990bbd 0x6643b4828911a6 0x71c1a8888104b6 0x1cc3b442b581ca)) (q (w 0x1e2c0838987024a 0x504060864b0c8a 0xca40bd87ab0d2a 0x1f9415a83090bd2) (w 0x41e0728261054a 0x1da4174845314a9 0x191406089870f16 0x22040cc82890d2a))) (q (q (w 0x41c1a58345038e 0x1f9440d826101ca 0xa6c15280c910f6 0xad60138828820f) (w 0x41e1558101020d 0xb4e2cd859511f9 0x13f4173c0c91035 0xb942a142f78472)) (q (w 0x1ec4130819905cb 0x96c17b88210ede 0x112c064885685ef 0x134c2b082f70b06) (w 0x16544ab855f07e6 0x12542e585e1099e 0xbf60fd8a6a85ef 0x32443f431585ce))))))) (q (q (q (q (q (q (w 0xbdc1848315063f 0x172c4ab855f0536 0x52c1734315892a 0xc542a3831f0643) (w 0x172c24a89570abe 0x32444043158536 0x165c119855f062a 0xa6c2e584950bc2)) (q (w 0x3243f24315854a 0x41c2af8315068b 0x21a2083c2ab054a 0xd5e2db83158192) (w 0xd66434855f10d5 0x297a1b7c577137d 0x1a8c2c084090846 0x3043c443738b8e))) (q (q (w 0x1ea21d1c2e9073b 0x3043c489f505ca 0xdbc3b389710b5a 0xd4412d82530506) (w 0x15b43f1826104ea 0x27842278a5e85cb 0x50406e8583136a 0xca42f487a90aaa)) (q (w 0xe8c1728309068e 0x6641b9856d0ad6 0x20644378af710e2 0xb963f183570536) (w 0x21c417486a505f9 0x4ba17ec5650ada 0x50406e809d00f2 0xca42f487a900e6)))) (q (q (q (w 0x21c203cc25b0612 0xb342f1867305b6 0x1e41f983510b4a 0xbf4130804f00ae) (w 0x13cc0ea405784b6 0x1ea40a08a3a80f3 0x96c02b80790652 0x13d419f886a80af)) (q (w 0x26bc3d440798a86 0xecc1a883f90612 0x98c16680b9018a 0x1a14348867302de) (w 0x96c02b864d0c9e 0x21cc42180790ece 0x135a02bc17504c2 0x157c52780798846))) (q (q (w 0x6c43887471356 0x5bc1318869059a 0x1a1449480c90ce6 0x136402b863f0c7a) (w 0xb941ce817504c2 0x41c14d88190fc6 0xc5200dc2a50556 0x21e202bc86b0abe)) (q (w 0xe083801b0006 0x16dc440823310f5 0x172c447401b8b2e 0x6e00d88f90bc2) (w 0x2763f2855f0fcd 0x18b451b804313d9 0x1144581865306d6 0x2752083c9d5098a))))) (q (q (q (q (w 0x41e18a8107093a 0x41c2db857d10d9 0x41c08082ab0006 0x15a001c2ab0006) (w 0x6640fd828901ca 0x21b202bc86f04c2 0xdac0e389ab09d2 0xa943f1805710e2)) (q (w 0x41e0b0839c80af 0x4be06484f506b1 0x2bdc4388199144d 0x1d9c097863d11a2) (w 0x984060878902be 0x1ea40ab839c825f 0x15c083886d025e 0xa6c1a783491032))) (q (q (w 0x15e00182a50fc6 0x191406084f505f5 0x22040cc82890d2a 0x206c13080e515ee) (w 0x27541be829b0192 0x21ea083c11106fa 0xd14083812f8192 0x16d41be85e1092a)) (q (w 0x41e00180570b8e 0x220409881c710f9 0x21f427a876883ab 0x3043c5816102be) (w 0x6640ea42db8c7a 0x23440bd82890612 0x98407280c905b6 0xb9c0018057025e)))) (q (q (q (w 0xb6e0b0894683ab 0xc84172c54705ed 0x208441182db103e 0xb940a542db8692) (w 0x6a172c349063e 0x11e4172801b8192 0x134c3d742e5892a 0x151c5138a8705ef)) (q (w 0x664130814b03f6 0xbf6060879085f7 0x6c17d889902c2 0x12541a7847905ca) (w 0x17842cb823305b6 0x15c0ea85cb092a 0xa6c1a281070006 0xaac15280570202))) (q (q (w 0x6e130811a8007 0xb2a02bc3a707a5 0x41e0fa85e912e2 0x15fa08dc2930039) (w 0x26a450841d5881e 0x94c3104233803a 0x46c2578a208597 0xbc3c542db894e)) (q (w 0xbc42b42e58f1a 0xc5626482fb87fe 0x132454882930385 0xa4e26283150956) (w 0xc56447802f1101 0x72149c2db0525 0x9c44542db8dae 0xd6c2008016863f)))))) (q (q (q (q (q (w 0x100446a401788b2 0x181415088128643 0xd1e26388a2867f 0x20c202fc05f10d1) (w 0x2f4103434f8192 0x81e3db801c817b 0x21e43dd81411391 0x47608e812486af)) (q (w 0x10c406f813f0429 0x1ebc2998061071a 0xcd44368a5712be 0x1a9c222828d065a) (w 0xdac2f185650b4a 0x85613a8a22824b 0x494445855f13a9 0x226440f829b106a))) (q (q (w 0xa743f4412595ee 0x72092c81f024a 0x207c092828d852e 0x17e02f887a824b) (w 0x178c2b285a50d4d 0xdbe14b819686b3 0x23dc57b80c900bd 0x49414b801d0b92)) (q (w 0xe8e24e836a86e7 0x494262812506e6 0xe8e1d1812486e7 0x49447b89891035) (w 0x17d21d3c3730b92 0xd9c2a485850682 0xe3c3e986df0882 0x1d3c4c286b500aa)))) (q (q (q (w 0x1b9437386c90e1a 0x1244bf814f0a66 0x87c049405588b6 0x10e44eb806f034a) (w 0x265a037c061048a 0xe3c037844107f6 0x18dc364823f130a 0x1ba437284310cce)) (q (w 0x1b7c317897f076e 0x14e43e986130cb6 0x14cc286805503ba 0x2ec03080c308b6) (w 0x1560248821018e 0x131c02a87c30c7d 0x1f6c40e84a108b6 0xa841518aaf1026))) (q (q (w 0x20644c683a70b72 0x206c57b88210746 0x172409288f706e6 0x1be064820680ab) (w 0xdac0378479093d 0x2bdc02a84d91036 0x28e40944093876a 0x5044bb80df071a)) (q (w 0x71c15380611466 0x6e457b88210aca 0x2072092c05504ea 0x24e04981250abe) (w 0x154049833f0039 0x24e02a895512b6 0xc409860500a9 0x49615a80938126))))) (q (q (q (q (w 0x1f140d2c1d10811 0x159426784870a3e 0x123c40d806f0fb6 0x20a41648125103a) (w 0x1be57b80550126 0x1ba049c1a50a3d 0x18144774125853a 0x87e302834e834b)) (q (w 0x215a15ac2af00dd 0xabc280433f8972 0x740ef88f9091e 0x21e21a0c06f052e) (w 0x25dc3dd41a98352 0x71c05e8335071a 0x1fd444b80610aca 0x1541a081a9056a))) (q (q (w 0x90a15ac06f024a 0xad41be8495055e 0x1bc0ef88f90b92 0x154302899c855f) (w 0x123c10f42b5855e 0xa6c47c8055056a 0xa5c00e82af03be 0xcd40e3429780de)) (q (w 0x181403780550f46 0xabc037829b00aa 0x15430282ae856b 0xe340f5882e855f) (w 0x15940e380bd088a 0x49402a82af0fba 0x1bc0ef829b11f2 0x7202ac2b5052e)))) (q (q (q (w 0x16e447c406f8546 0x496138827e817b 0x159412c840914c1 0x50c31841df8ec2) (w 0x145c2b281c704b2 0xa043b081df004e 0x71a0efc47900aa 0x154151801d0d5a)) (q (w 0x11c431e88d103d7 0x154072882f03be 0x23bc064806e83bf 0xdac2ed81df076a) (w 0x20e30b808283bf 0x1c0c24083b905dd 0x1a5443c83090e16 0x7ac0878565038e))) (q (q (w 0x39423c86050486 0x9c0ef815300aa 0x16dc3b9410f854a 0xa1c0f9828a83bf) (w 0x720f5c2810092 0xb8430f40bd817a 0x16020f9c2810092 0x5b449c42978892)) (q (w 0x257c50b87a4855f 0x39437542b58cd6 0xdce00583608683 0x22321d1c0f71115) (w 0x114c35841e783ce 0xea61848358874f 0x1f9426682270f55 0x124c434887b0546)))))))) (q (q (q (q (q (q (q (w 0x154418887d093a 0x27a1d9c0bd003a 0x15e44af822b00a6 0x139427380471356) (w 0x159424f8a490762 0xf2415a409f8852 0x64428f809f093a 0x230437986970516)) (q (w 0xea457b856506b2 0x15407284790be2 0xecc00e82a3017a 0x20d42498832813f) (w 0xad609f89b48457 0x1ebc030819101ba 0x134c3f4886d14ae 0x1542498495090e))) (q (q (w 0x12740f3886a8763 0x2bdc1d8888b0fce 0x27c11581e78752 0x27e00e82a3017a) (w 0xd1c01381e7058d 0x2f400e82a3013e 0x1c422786fe813f 0x4fc0a787af0eda)) (q (w 0x1842b283a905de 0x742e482a30fd2 0x123c445849b10da 0x2f404f8499106a) (w 0x27e00e82a100aa 0x3741ab41e7838e 0x2724556863c8457 0x1c2c42e42c781ca)))) (q (q (q (w 0x11bc07380d10d2a 0xbbc380849f00b2 0xed4140804908f2 0x34630287f480b3) (w 0xe8c26786f50972 0x743ee815300b2 0xc2408f84d9017a 0x154155806f03ce)) (q (w 0x16604f856515ee 0x29843b087590811 0x54c0a081510f46 0x159402c87b7058e) (w 0xc2404f801d15ee 0x16602a82ab03ce 0xbba073c00f06e5 0x71a0f3c0550aca))) (q (q (w 0x26cc03081e70612 0x79e04f82ab00b2 0x79c3ee8605070d 0x3da0f3c09f0556) (w 0x27c00e81e70a2e 0x2bdc3db41e7876a 0x27c00e81e708f2 0x1df406187e4858f)) (q (w 0x2f40f3848f058e 0x6a202cc06f00b2 0x1eda0d4c49b091e 0x6a43f28889004e) (w 0x23bc037860515ee 0x27c05e801d0bb6 0x29d20f3c0590006 0x2f400e80f70f6e))))) (q (q (q (q (w 0x1f3207bc059013e 0x2a0433c83af0ad2 0x415180f709de 0x3de0f3809f003a) (w 0xa8e121849510f1 0x16423780f70c0a 0x79e04f81e7017a 0x18f427a83a70ec1)) (q (w 0x15940e38309155a 0x20cc03787dd15ee 0x3dc0f3882f092a 0x2f402a85c90006) (w 0x16602c809f09b2 0x27e24d848f10d5 0x27c434849510f5 0xa8c24d8878813f))) (q (q (w 0x9c064809e817b 0xc41940f780b2 0x164013813283cf 0x2bc24f42a3896e) (w 0x9c07b83b50546 0xa8e064805881ef 0x8ce13a833f0465 0x3dc24782a3099e)) (q (w 0x79a07bc2c900b2 0x23ba0f3c88b0c0a 0x152c18582c78006 0x1acc529837109f6) (w 0xa2430c860d03e6 0x1c343a8817b113e 0x1a0c343862511a2 0x98414080490bb6)))) (q (q (q (w 0x161c24d888302ea 0x3942c58463018a 0x3dc05e82a3013e 0x16402a83b506d6) (w 0x9e416c82c68593 0x2f413085db0592 0xa8c02c817501ee 0xb1e02a83b506d6)) (q (w 0x39402c82611261 0xed41b582a3013e 0x11f2164c2c700aa 0x7cc47d86831196) (w 0xb1c16480c50172 0xa8c04f888301ca 0xdac05e849b00aa 0x27e02c83b501ee))) (q (q (w 0x2754064810f0fc9 0x125424e81e6858f 0xed407b836b017a 0x126c24e8059058e) (w 0x21fa04fc09f06d6 0xdac24d82a315ee 0xc417409f813e 0x3dc1518888817b)) (q (w 0x11bc10f41e79362 0x20c210fc1e700b2 0x79c302821f1362 0x4a405c81f2843f) (w 0x23ea0f9c0dd0282 0x7ce31f81f30d0a 0xb1e4d882a310fd 0xa8c164c2a50fc9)))))) (q (q (q (q (q (w 0x7cc4e442ef9362 0x7ce06e8141018a 0xc06488830d8e 0x15402c82c705de) (w 0x87c57b89b103ce 0xa8c4d8887c83cf 0x87c249836a843f 0x4bc02c41e783ce)) (q (w 0x1f9a0efc1df03ce 0xca415287ad03e6 0x1543028833038e 0x224407b889700b2) (w 0x27c43581df1116 0x77e0f38af7111a 0xa0402483c70cd9 0x39446882890326))) (q (q (w 0x79e130816f04c2 0x16020f9c2c91061 0xa9c351832900f2 0x13640878565038e) (w 0x16413a82810b92 0x1e60ef847900aa 0x24c31880710285 0x3dc14082a503a2)) (q (w 0x27c23c851700f2 0x12041c68a570aca 0xc240bd86950e16 0x154072805906b2) (w 0x14c509407983be 0x15ec272842308ae 0x1d1c1a485810812 0x8bc03c82a70362)))) (q (q (q (w 0x1c2c240838d14ae 0xd64184817b0d2a 0xa0428b836b0aca 0x27c07b805904ea) (w 0x77c02a80e508f2 0x16617a801c80ab 0x11e404e82a1032d 0x21404484d680f3)) (q (w 0x18cc174856d046e 0x5ec14483090322 0xaac12d80e504c2 0x1a5c32384710eb6) (w 0x1fb41c984810de6 0x1f9c072800300aa 0xa840e140898fd2 0xd12044c0890efa))) (q (q (w 0xaac04485c711ee 0x29b203cc0791656 0x133c2b84089823e 0x1e43f986010fea) (w 0x1f9c30083868127 0x1f9403c87f30126 0x133c37a40898112 0x12dc0d684b90127)) (q (w 0x1e43f9877d032a 0xa0c53340898112 0x3de264820c813f 0x362087c0890fd2) (w 0x67c01c40d981ba 0x13143f34039833a 0x43c0a1c7e5005e 0x2243f480790fe6))))) (q (q (q (q (w 0x43e01787e48113 0x1fca07bc0f70285 0x43e24e8497021e 0x1f944a685b9032d) (w 0x27623c809c8287 0x124c04e846f0285 0x171c47b8142813b 0xd0c0fe85f48287)) (q (w 0x1624133803905ba 0x4fc470830f141e 0x1d2c37986970d5e 0x116c1c98a730dda) (w 0x1f743f787df0132 0x1f9402a87ed00f2 0xdbc3ed40398fce 0x12643f187e50072))) (q (q (w 0x9c3fa8143021e 0x1f7201cc09d0fce 0x3dc3f940898112 0x181c04440398072) (w 0x17fa044c0390fd2 0x78204cc56d0776 0x101c3be80990d42 0x155c15487e50972)) (q (w 0x1fcc2f585cb0966 0x27601387e70112 0x27401380930fcd 0x1fcc03c87dd01a2) (w 0xe601c87e90112 0x175203cc2710039 0xbfc00e40898b82 0x2760c2801c8127)))) (q (q (q (w 0x72068c2f30039 0x16e400e40f784fe 0x50e2df801c821f 0x720c2c5c50039) (w 0xa5400e41958b86 0x6b6136801c832f 0x720d8c26f0039 0x60400e41c385da)) (q (w 0x61e0c3801c8303 0x62a0c4c1890039 0x9d40c7418b84ea 0x71e13d801c831f) (w 0x720efc3030039 0x1a8400e41e18cae 0x87e516801c841b 0x120a117c8e30039))) (q (q (w 0x1d6400e423784ea 0x9be1de801c84db 0x72138c77b0039 0xcbc00e427b8662) (w 0xa5623b801c84ff 0x72004c0090039 0x9d401140f181e2 0x496092801c8047)) (q (w 0x168a06dc0db0039 0x38400e427584ea 0x221c02a8880803b 0xa861d6800281c3) (w 0x32409984b710f5 0x1a1c33182a08547 0xffc58e82a88543 0xcec4ce825d1556))))))) (q (q (q (q (q (q (w 0x15444782a50fce 0x2c7435e425d8b8e 0x171c12e81fb111a 0x1f9c19d899d0556) (w 0x7ee02a888f054a 0x223c15282a10fcd 0x97619d899d00aa 0xa862c184050a09)) (q (w 0xffc0e585530472 0xc26a852d00c2 0x1eb412e816d1266 0x1a1c4688663144e) (w 0x66415582610d06 0xa943f3833b133a 0xffa12ec055111e 0x76426a856d0812))) (q (q (w 0x1e340ab830906a2 0x76611c82ab0182 0xd42150c5530541 0x144418e8585127e) (w 0x160c2b085470aaa 0x14b40cc84310b02 0x223c15287e70006 0x3043c6815700aa)) (q (w 0x267415581fb112e 0x1c5c347874b0676 0x179c2fa42a78d26 0x86c1a8866d059a) (w 0x13ac2aa8511063a 0xd9428e85070a0a 0x1b2438b82a7078a 0x29ac34786930e96)))) (q (q (q (w 0x5cc46f872103b2 0x664425889102da 0x154447852d02de 0xa943f3800300c2) (w 0x3043c6834102ae 0x9840fd889704ba 0x13cc19d899d0556 0x10da0ecc2390b6a)) (q (w 0x197406288d11252 0x22440ec8263075a 0x98412e816f1096 0x14b415581fb112e) (w 0x223c15287e70006 0xcec4ce80d700aa 0x88c21e809683b3 0x280448b888b0ed6))) (q (q (w 0xb3406280fd11ee 0x98c064827910f6 0x9740b7884b1122 0xd040fd889704c2) (w 0xc24332863501ae 0x72c32e88d1127a 0x664001852d00c2 0xa943f3833b133a)) (q (w 0x25e1558055111e 0x154c24f83850a09 0x5b426a83ff099a 0xed44ab81d9012e) (w 0xcec4ce83410006 0x241432e40978b8e 0x223449989a704c6 0x1f9c130816f0332))))) (q (q (q (q (w 0x84c1748a6681af 0x11c40a088550f5a 0x224447b888b020a 0x8e4060878d02de) (w 0x18434986630396 0x1914064887b0a5a 0x66413082890d2a 0x225c12e80d7012e)) (q (w 0x223c19d899d03f6 0x1f9c00182ab00aa 0xe5c19940fd854a 0x1eb433b82a70c22) (w 0x11c405c81410492 0x3f444581e5020a 0x8e443d85c711ee 0xeb40e580c902e6))) (q (q (w 0x1a5433186c90c8a 0x35c04b82890d26 0x212c001852d00c2 0x5bc02a888f0332) (w 0xcec4ce826104ba 0xa943f381fb112e 0x2c1e640978556 0x6c42d840d7801e)) (q (w 0x70c07b40fd8bde 0x9c57a41738362 0x72e0878aae8387 0x3b20ecc1fd0451) (w 0x29ac0a582170562 0x21fc27e81f50196 0x1e2c2b0856d01b6 0x271c2ab89f91102)))) (q (q (q (w 0x17ac56a8b1d0972 0x23ea065c3fb1112 0x180406540db923e 0x1314267887d10ae) (w 0xaaa065c5d11212 0x15444080dd0036 0xa2446989c881db 0x21f406e82610282)) (q (w 0x3b443f86510556 0xc15287e50332 0x702076c0551102 0x129c42f414b8002) (w 0x79617287968383 0x4760f682f90239 0x153c171869d0e45 0x7ee2d08a3c83db))) (q (q (w 0x22520fec0971065 0x2e41904097812e 0x148c06484f706b6 0xc404b421389da) (w 0x15440d740979066 0x110c0d7c4c105ae 0xdec1e9840708a2 0x22c0e784c0842f)) (q (w 0x11e4013821b8c46 0x88e26c82170b82 0x88c114c79b0061 0x926254831e8447) (w 0x92410b85c10435 0x168403d421b8446 0x2b1401083388447 0x88c51b84ef0bda)))))) (q (q (q (q (q (w 0x85c10d8165094e 0x1b4011807a8437 0x1e6c10d402386f6 0xfbc0e7808a80db) (w 0x62c0eb8a028437 0x8c311842b126a 0xdec4c0808b0796 0x6ba111c79b042e)) (q (w 0x86c11183a5057e 0x1e6c03685c1042e 0x1e6c0368895004e 0x1b42f68a3680db) (w 0xdf2036c79b042e 0x1b6036837b03f6 0x1a450a81650981 0x1ec21282750b56))) (q (q (w 0x1b62e0806d000e 0x8dc1b084430409 0x5961bd846901ce 0x15e007844300ad) (w 0x1b425a816500f5 0x1b401182f080db 0x9ec1fa402386f6 0x1ec2d580e700ae)) (q (w 0xdec0118295096a 0xf4c22881ae80db 0xa541af83f107ea 0x1b6036837b0046) (w 0x15e02b844b05a1 0x1ee13d85ab045d 0x1ec1bd805700d9 0x180441440238046)))) (q (q (q (w 0x1e141a0881c80af 0x180400e89c480db 0x1ee30087c8803b 0xc20b2c44b0886) (w 0x12340b281fb804e 0x12dc0d741658046 0x39e23480e6835f 0x112c22181651281)) (q (w 0xea0b2c023092e 0x228c301883504ae 0x8c24b848d063e 0xec3518834840b) (w 0xc7c451856b0c06 0x85e0118497091a 0x20d2111c2570869 0x25042a98603057a))) (q (q (w 0xc7c4518165040a 0x8160118497091a 0x62c010842907ad 0x8140b2837b0aaa) (w 0x841e083d6845f 0x2c8c0c5423786f6 0x20d40b2822f046e 0xc7c45182050c06)) (q (w 0x8be0118497091a 0x8c24b84b5019d 0x8bc01184971282 0x10401f8290819f) (w 0xcb42ff403f87ae 0x273440f89410ad6 0x141444d85a50aaa 0x2b642f68ae70d56))))) (q (q (q (q (w 0x1234445837b019e 0x8c24b82050fd2 0x169450a89408083 0x12e02583d0819f) (w 0xc7c451811b1451 0x1040118497091a 0x1a6c0cc8220845f 0x16c2110c7e91136)) (q (w 0x9ec073835f00f2 0x13bc0e78489056e 0x207c10b80cf0442 0x123444585c1045e) (w 0x1041028023092e 0x15540c385048083 0x146457f827c80f3 0x226c04780e50332))) (q (q (w 0x174c2e7816d103e 0x222c0b2804115b2 0x125c10287e9091a 0x22ca020c37b0046) (w 0x180400e81d3139a 0x7602080270072 0x12cc2bc842d035d 0x33e01184970aa2)) (q (w 0x8c246801d0061 0x16942cf85fe803b 0x17a44e240e78ad6 0x1041bd801d0a6e) (w 0xb5c0738229004e 0xaf44e240e795ce 0x1040b280e709fe 0x39e1148027003a)))) (q (q (q (w 0x271412b803b0f91 0x8a401380410c02 0x17040738a15003a 0x88c01d807a803b) (w 0x5944fb82570082 0x8c24681fa80f7 0x1ee020807b138a 0xcb42ff856b05ad)) (q (w 0x14142aa80570b4a 0x2b6457382410d56 0x39e00e804106f6 0xf5c10d84290015) (w 0x17040c580070042 0x8c0b2848d06f6 0x246a010c07b01ce 0x39c0b280210aaa))) (q (q (w 0x10408d89c48043 0x860b280cf0042 0x840b280cf00ad 0xfa00ec041003a) (w 0x2b6403c832d0096 0x8635585ad06f6 0x228430285e9107d 0x126c1bd8079092e)) (q (w 0x18f201fc023003a 0x1da020c4f50fe2 0x11c05080a502be 0x1dd412d806707ae) (w 0x1f43f981990082 0x123444a84971142 0x17b4458837b0a0a 0x8c24d8827000e))))))))) (q (q (q (q (q (q (q (q (w 0xed401081a5003a 0x7424b88a108de 0x692003c0230936 0x74450846f076a) (w 0x8601184970936 0x12e09280590981 0x10411a801f0ee9 0xd341a581990b02)) (q (w 0x1f407b87f3067a 0x46c413804b10c6 0x22842e080070042 0x22c457385f1092e) (w 0x123400e88950bda 0x1aac2d680230936 0x2b6401f85fe800f 0x1c28285750b4a))) (q (q (w 0xa3a003c37b0d56 0x8c24b849b003a 0x8608d883e803f 0x8c24d801d003e) (w 0x1062f481a4807f 0x22c02380770141 0xf5c4d585830076 0x4143ba804f04b6)) (q (w 0x11e44a80e509ea 0x6440cc853b1161 0x11c31e87f10097 0x11e44a811f0292) (w 0xe343f882b71409 0x16c4c388c90c7a 0x394319877502a2 0x11c3cb805900af)))) (q (q (q (w 0x1040c4801f107e 0x209c00381810fe6 0x22541bd8079007e 0x7424b88a1091a) (w 0xed423780230936 0x1c1c0a88102803f 0x114c3ba89870c8e 0x1c0c087f3003e)) (q (w 0x225401f882701ca 0x125c24d88a1091a 0x225429e8023003a 0x8c246849b003a) (w 0x7e0138894800f 0x8c246849b003a 0xba41268ac2807f 0x12d40858749034a))) (q (q (w 0xed427f80c10f2e 0x22f424b88a108de 0x8c24d801d007e 0x69445e4041800e) (w 0xba4126856e808f 0x11c49280778e92 0xed42e08041142a 0xfc24b88a108de)) (q (w 0x1c011849b003a 0x69403b84c08083 0x11bc1da804115ce 0xfc45e84971142) (w 0x106011849b003a 0x20fc2f48a350bfd 0x14142d285550c0a 0xdec56c8ae70d56))))) (q (q (q (q (w 0xfc45e84971142 0x11e011849b003a 0x1554101810b0b05 0x8c24d801d008e) (w 0x1fcc02b8826808f 0xec35182570ba6 0x249425a87490ad6 0x125c45080470bd2)) (q (w 0x74003848d112a 0x69402080230936 0x11bc1da803f117a 0x126c00e84971142) (w 0x7740b140078046 0x8e0c380f6803b 0x21a201fc1f91271 0x32444340418276))) (q (q (w 0x15e1528038808f 0x1de3a480550f95 0x82203cc07d0071 0xc4446d407b8c36) (w 0x22e0cb803880fb 0x207c40d802f1039 0x11d413f849e8143 0x1414281859f0bc2)) (q (w 0x222c10385510b66 0x9fa067c2a3015e 0x222c10380e7800e 0x29f2081c2a3015e) (w 0x13540d7410b838e 0x1cfc3d6810b0966 0x21ac1d6865d11a2 0x664067816d0206)))) (q (q (q (w 0xa8c103828d103a 0x2bc4458055111e 0x33e0378038815f 0xe403784b70265) (w 0xe4037812f015e 0x6fa057c1fd015e 0xe2081c143034e 0x60401c411f84ae)) (q (w 0x9b4534826e824b 0x180439a412f849e 0x58e259800e8267 0x1594313874712e5) (w 0x10244a04165856e 0x62626789408303 0x69626785911281 0x10244d584231281))) (q (q (w 0x18520d3c5650e8e 0x269c08d40e981d2 0x71e1298210835f 0x2b020e7c5e906a1) (w 0x15444741d38ab2 0x80e26a861683f7 0x51c09f84cd0ef1 0x132425780d6840b)) (q (w 0x35e10284cd027e 0x23c00284b510f9 0x134c45089411116 0x1ebc14684d5032e) (w 0x4fc0a980d70f1e 0xdc435408f828e 0x3ec25786d8806f 0x132456840d7899a)))))) (q (q (q (q (q (w 0x51c07940d781ae 0x131426680d701e7 0x54c09f87ae81af 0x21f207ac0f501f7) (w 0x3bc52180050406 0x1540a988a11116 0x3ec0cb80f50012 0x25a2077c08f01ae)) (q (w 0x35c07780f582a6 0x3cc26680f481af 0xbc25587aa81df 0x4fc3dc84c50f5a) (w 0x3bc04784cd00aa 0x14269803681e7 0x102c015887d00d6 0x237439a809d096a))) (q (q (w 0x13540398a431282 0x54c3b688a11132 0x9ac13781e1029e 0x3cc07d83350166) (w 0x15409a81ad01de 0x35c0cb80390012 0xbc3b4402b811e 0x1db2047c76b0eea)) (q (w 0x51c3cb409d82a6 0x35e25587808167 0x1ed40fa80c101f9 0x17a401387270ba2) (w 0x17ac25b81d30026 0x1c7c2de836106c6 0x3ce303886281df 0x3ca07ac0270e3d)))) (q (q (q (w 0x1c1425487350abe 0x3d4393871f01de 0x3ce06486fa81df 0x124c07c40f581de) (w 0xe414682070e6a 0xd841af85cb00de 0xfd41f8871f07c2 0x3d407786fb0296)) (q (w 0x3e601380ae80df 0x20204ec14f0139 0xfbc044408182b2 0x3ae0cf80ea8113) (w 0x1120cbc20103d9 0x148c19240458656 0x55e0ab82d2835b 0xe20e9c2510071))) (q (q (w 0xa6401c41ed853a 0x80e12c80388403 0xe2102c24b0071 0x75c01c41d183a2) (w 0x196032803883af 0xe2034c0690071 0x5fc01c41ab8356 0xe60ed803882ff)) (q (w 0x6ca0dac1b90369 0x6e40c641b38372 0x62e0dc818a831b 0xab20c7c1b9031d) (w 0x6e44b341db8372 0x6e60dc82ea8413 0x3f416d867f0921 0x50c1b185d10bd6))))) (q (q (q (q (w 0xfd41f0836101ea 0x218c38f83f101de 0x131439a406f80de 0xfd41f0806f01fb) (w 0x1be077871f07e2 0x1ba077c11b0e09 0x50c1ae83631202 0x1804037c71f01ea)) (q (w 0x1be420d8a4681eb 0x65409285068423 0x14a415b8732842f 0x88630287048437) (w 0x88e2e5849512ad 0x1ba114c0570441 0x180c431422f8c0a 0x1bc1178735155e))) (q (q (w 0x46c394422f832a 0x6445038733075a 0x141c0b6835f0392 0x1841ae8363032a) (w 0x218a0e4c22f0e0a 0xadc15587330d36 0x1c140e486630e82 0x62a0e4c35f045e)) (q (w 0x16d448585070416 0x1bc2628a468317 0x62c43183f507e2 0x62e0e4836306ba) (w 0x1bc300822910c5 0xd7c10d818b8316 0x1bc1ae821101fa 0x7261fa83f106be)))) (q (q (q (w 0x1bc0c5852d0451 0xfd4328894100ee 0x218c11186f907e2 0x3d439a40778392) (w 0x1de03b87268317 0x1bea0b5c36302d5 0x218a0e4c0c90abe 0x3d607e81c901ea)) (q (w 0x4e25580c10025 0xa6c39440fd8316 0xc39980570276 0x1c1407e886300aa) (w 0x5aa07ac0f50e4e 0x181407a40fd8b9e 0x4e009873500de 0x3ca07ac02f0265))) (q (q (w 0x28dc1e940138026 0x1541ae8451093a 0x4ec146872881e7 0x3cc37c801302d7) (w 0x62e02a873308f2 0x1bdc39480e5117d 0x1be40c58217051a 0x4c1b1835d01e6)) (q (w 0x3ce23c80550e66 0x5ac0c5c013019d 0x5ae02a87330026 0x1cd40b580030441) (w 0x1be2079c06f01e6 0x43c0c5813b01aa 0x1bec02a87330026 0x4c14640f381e6))))))) (q (q (q (q (q (q (w 0x3ce43180f30e52 0x1da0b5c18b10c5 0x72c39a407781e6 0x1c9c03b816b040e) (w 0x1de009886301e6 0x1bc077c60301dd 0x1e2079c0770026 0x1314099416b80c2)) (q (w 0x1da0c5c06f00ee 0x62c393806f01ea 0x148c07e873281eb 0xe4c09041c980ee) (w 0x118445d872c8243 0xe4c4948109035a 0x1064084c8cb08ca 0x43409081a10786))) (q (q (w 0x23141a9839306ce 0x1d0c36589290e7a 0x1cec07e873309da 0x1c9c03781c90bba) (w 0x4ca07ec0770316 0x1bec1ae838d0156 0x1bc07e86f901ea 0x7242ee816700ee)) (q (w 0x2ae03b818b0e4e 0x1bc05580ef0e51 0x1be37b80770026 0x1ca409d822d0e65) (w 0x1c10b86f901e6 0x1c9c07a86fb00de 0xd741b180130316 0x1774056839e80df)))) (q (q (q (w 0x64407440779156 0x47c10080391052 0xfdc0ba8a448157 0x271400b816d0156) (w 0xc14183861b0d76 0x504551804f002a 0x22ac06f814b10ca 0x1cec465873d118a)) (q (w 0x1c28684bb0bba 0x5623c824310f2 0x5e0e9817f0071 0x22b2055c18501ed) (w 0x7d2056c8b500aa 0x2392077c1d3040a 0x3ce43b88950726 0x3d62a983810a09))) (q (q (w 0x232207ec11f0b05 0x28a086c4cd1662 0x1ea01ec0a7007a 0x1ee29881ef0d32) (w 0x20d2051c6030375 0x2502090c603034e 0x147a099c4cf096a 0xe20bfc3ab0356)) (q (w 0x1c436418b82da 0x20d40d2889a8343 0xff429481a0834b 0x133c04d41ad9136) (w 0x15944d089408137 0x484451831f099e 0xf7424383d68377 0xde421a8ae703ae))))) (q (q (q (q (w 0x14ac1fe81890896 0x6ec44d852910da 0x21f410a80788393 0x9c4518121035a) (w 0x4840e480308243 0x72418f4121906a 0x48609086031146 0x48429581bb1135)) (q (w 0x6b606480788243 0x62618f81030311 0x13b413080350ab9 0x1cec49487450d2e) (w 0x27e444c81890bba 0x6943058b1d0eaa 0x48442785eb0ba2 0xd618f85f10676))) (q (q (w 0x46c4ea809b063d 0x2c7201ac035103e 0x4cc3c741898ba2 0x46c064887d0182) (w 0x12340b5886c8267 0x2a8c520887d1462 0x4dc2ca85a701ba 0x134c3c7867f0f5e)) (q (w 0x207c2e88059067a 0x133c0c0416b8266 0x1e3c174824d0ada 0xe20b5c16b0182) (w 0x245c0c0c2e1055e 0x2a8c18880b9009e 0x8741a8813500fe 0x314184811f0322)))) (q (q (q (w 0x213c46c82770a2a 0x3043c78697113a 0x9842ee87450c4a 0x69606e82f680ff) (w 0x6ee0d3889b00fe 0x4d420f843b0c21 0x1a8c2b183510e4a 0x107411282690612)) (q (w 0xa7c144828b0ac2 0x1d1432386970a32 0x6940e4c1990bba 0x226c42781bb00f2) (w 0x1db20d2c5d1034e 0x4cc40f41bb8c66 0x4ce451816b034a 0x230c26a8045013d))) (q (q (w 0x16c55180df0f5e 0x3043c786330eda 0x174c100811b0646 0x1ebc4fa878e808b) (w 0x25c4139813d028a 0x93414182530eda 0xc8c09a835104b6 0x1e3c02d81ba813f)) (q (w 0x11406980c11546 0xc8c08d8201013e 0x1e448e873a808b 0x207c072807f0bba) (w 0x1160d3889b008a 0x3040688ae90679 0xfdc08f86890f1e 0xe4c43680071132)))))) (q (q (q (q (q (w 0x69c44d85dd02ce 0x228c022800510fa 0x1fc051881e80ff 0x48445181331116) (w 0x68444c409f806a 0x235c24086730726 0x1c425a878e8147 0x28c06f87af0182)) (q (w 0x114166800510fa 0x1cec46587450c4a 0x222c0d3889b0d36 0x1fc40f809f0236) (w 0xd445181331116 0x101c04c40058242 0x17ac2ab81bf041a 0x12e44a040358286))) (q (q (w 0x228c18f878f099e 0xc7c04d887d019a 0xd44a040459146 0xc7c26785d1008a) (w 0x1441a86031146 0x174401a885e800b 0x20c2022c189099e 0x1e0c42f84b3019a)) (q (w 0x1140c484cf162a 0x3343c1407f8d7a 0x12cc01a88310133 0x133c58a85d110be) (w 0x1e040cb80da8137 0x1e4c1f584590d36 0x2b5415880b10366 0x71c2f481f5020e)))) (q (q (q (w 0x1e44037818f02ea 0xfec2f5867f01fa 0x101c48881030972 0x40c06685570822) (w 0x27c065881a813f 0x2b5405881b307d6 0x63c0e385e9020e 0x2444203841101fa)) (q (w 0x1fc25985570206 0x17ac33f818900de 0x1bc008809b0ba2 0x12e4510407f899e) (w 0x1fc267800b0966 0x181c30080270062 0xd4005409b800a 0x1fc26785d10136))) (q (q (w 0x181c30080270062 0x2c8c083407f800a 0x12e44888117080e 0x17ac33f84d30aae) (w 0x133c00781890ba2 0x9c018807f001a 0x133c2ab800e801b 0x133c58a80988137)) (q (w 0x27e26781628133 0x50c022809b1205 0x3404f88310132 0x181c013803100fe) (w 0x14ac0e4400d800a 0x1e410384891166 0x46c02c882901ba 0x1eec2e8814b10ca))))) (q (q (q (q (w 0x116237824309a6 0x11203fc409001d 0x271423784bf06da 0x1160028601001a) (w 0x26601c816d0425 0x64403b856100fd 0x177439e88c50132 0xec03483b5005a)) (q (w 0x1a64558523023e 0x1e203bc56502fd 0x1c03b88b300d2 0x6440be851480d3) (w 0x36435f40779052 0xc24319407f8eee 0x1eec06c814d0eee 0x304166879914ce))) (q (q (w 0x1d1431286971272 0x1fa04cc5290bba 0x2640b6803900ca 0x1a5c08c803100ee) (w 0x8042ee88290e8a 0x21e4294811f00f2 0x18044e2888900d2 0x82c021803880cb)) (q (w 0x6ac142857b14ae 0x19445985650912 0x10e4e28601023e 0x298c204842305ad) (w 0x1d1c2e785651356 0x1c74062860c80cb 0x1a605c807b14ee 0x11641fd87450cce)))) (q (q (q (w 0x5d43e0800f0d36 0x21941fb88290236 0x3141ba4077805a 0xccc16184db003a) (w 0x191c365801d8726 0x3c3a2874307f6 0x1354295811b077e 0x1ec0f8882880f7)) (q (w 0x1dc455800710f2 0x1eec35f84d5012e 0x222443289c50c0e 0x1de021852b0c02) (w 0x3a03dcabf012d 0x3043cc84cf096a 0x2a94414407f9112 0x504030807f0236))) (q (q (w 0x21e403d88790a56 0x22cc44488ab000e 0x1004034407f80ca 0x5d43a284590cce) (w 0x11e410387c10d36 0xb6279802d10ca 0xb404b807b0029 0x194459807700fe)) (q (w 0x180430380450086 0xb6002800d138a 0x10e4128191035d 0xd5c26a80831461) (w 0x16a4021882901ca 0x1a9c2ca85a50b4e 0x10e4558565076a 0xc8c1948a1b06ad)))))))) (q (q (q (q (q (q (w 0x191c33388cb0086 0x5942ee87450e76 0x176c1da84a30a6a 0x4e411881088087) (w 0x1cec3a188c50d96 0x22ac2ee84ed0e7a 0x116030853510ca 0x191c365801d0235)) (q (w 0x13cc1df87450e86 0x13543e483fb008a 0x4ec55f88290f76 0x219429a80431166) (w 0x271430380971112 0x760028601001a 0xfec021c0b911a9 0x135408d87c90f82))) (q (q (w 0xfdc0cd87bb1052 0x177439d8929002a 0x21e400388ab0a62 0x1adc41440159112) (w 0x1644335830108a6 0x191c00a88b30aca 0x22ac29885dd0e8a 0x25c00e8879000e)) (q (w 0x3444489c50c0e 0x1f2200ac0050c02 0x117c021401d8b22 0x11643a284010cce) (w 0x81c0ba869b0f82 0x22cc455853108f2 0x21e400384cf003a 0x49c115401d9112)))) (q (q (q (w 0xed43a286470d7e 0x1f22021c8b30d36 0x3042678799096a 0x10e02188290236) (w 0x2a8a022c1910251 0x37429a80610282 0x10c18088290d7e 0x180400a8889003a)) (q (w 0x56002800d138a 0x14ac0cc817d066d 0x762b085651166 0x7435184cf0b39) (w 0x7623782430ba2 0x5400e82c51051 0x1400689c50c02 0x12ec003846c802b))) (q (q (w 0x37435f8030803b 0x42021c60101ca 0x212425d811d102a 0x15ec2048555041e) (w 0x6dc00b84ba80cb 0x41402780650aca 0x30436886450f32 0xd2446c87bb0d2a)) (q (w 0xc242f48329064e 0x8044148261023e 0x1c10988aa802f 0x1ddc0b6805d10f2) (w 0x231417486330072 0x1cf43cc804f033e 0x17740608aa3066e 0x159445981b7003a))))) (q (q (q (q (w 0x20a408f85610ada 0x108c3e4401d8402 0x5c00e85810812 0x19d41fc4017823e) (w 0x5043cc87bb09aa 0x10c00b81490a5e 0x222408f82011052 0x27140168015035a)) (q (w 0x1e40028601001a 0x1400689c5002a 0xc4006c4c5000b 0x74c2c14015804e) (w 0x180c13240178aaa 0x142ed800d0486 0x1314121401d802a 0x175c3018015000a))) (q (q (w 0x563018015000a 0x5426481c10039 0x4ec4144015800a 0x3c009401d9166) (w 0x48a009c00b0022 0x14a40bb402d888e 0x28401788690726 0x13640068031062a)) (q (w 0x13240094043800a 0x1402184a7000a 0x79a009c01500f2 0x129c3e2406580fa) (w 0x297a034c0050086 0x1f2c00284c90276 0x1a425380050992 0x4c00280430992)))) (q (q (q (w 0x1ba009c00d0062 0x2e008800f0016 0x2c226855b0afd 0xa0c22681d4801f) (w 0x142426485ef0016 0x5400280130aca 0x94c264800e8023 0x1400a80110bd2)) (q (w 0x2a007c0130aca 0x4e2648011894e 0x3a021c4c90015 0x3e00280150526) (w 0xbea034c4cb0015 0x5417481cf0596 0x11442c0856d0076 0x28840078005098a))) (q (q (w 0x28203bc015023e 0x4c41498315139a 0x1314018801300ee 0x3c00a800509b2) (w 0x1dc0b08a2080ef 0x2a03bc005002a 0xec2c0897906ee 0x125c2288131023e)) (q (w 0x540028077098a 0xa4c1044077801e 0x5400285db00ee 0x1a6a03bc01500f2) (w 0x4c444081990f9e 0xc4050802f01ca 0x136403b8293001a 0x4c00a800f000a)))))) (q (q (q (w 0x21c0054005800a 0xa84016800a801b 0x133c005400f824a 0x207a016c4af002b) (w 0xd4005402f8c0a 0x7440074031899e 0xc4c33640358a76 0x8a03bc1eb0622)) (q (w 0xc5a011c1950126 0x1ee145828904ce 0x5ba03fc5d10061 0x1e1c005408384c2) (w 0x3405240878aca 0x2a006c1551246 0x80c491800d0892 0x2243a4400d82aa))) (q (q (w 0x80441340898742 0x543a384088127 0x12dc44340158aca 0x2a04cc9250192) (w 0xb84336409b896a 0x10d40de409f85aa 0x249425a81bc8143 0x3b43d540a3808e)) (w 0x32e2af80a28163 0xb9c26980c90161 0x2c605180cb0536 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,16711688264),(2,121),(3,15369674953),(4,127008962437172),(5,1687756),(6,716158662146588712),(7,1031448021537554472),(8,15101239502),(9,1843413),(10,15503909057),(11,125908041441320),(12,51177306242105847302383458256748167174),(13,3800484172986658922518),(14,76170812957718852141654057),(15,139104865665144),(16,1116993320955412532),(17,1031422182813835316),(18,6936718953624775114885),(19,2072663),(20,123709285892126),(21,100609676443681),(22,15101255837),(23,1008906380478259254),(24,139104731455540),(25,126457528705126),(26,1040457423103885352),(27,7896107239004271452201),(28,792724804889280552),(29,13893181616),(30,7674638256168252833927),(31,11363464595622852960301),(32,64080447601123426092638249),(33,1843404),(34,50476379540005569981317142),(35,136353669906485),(36,1491011),(37,9150616450848994435111),(41,138554371768461),(42,2040039),(43,16711688232),(44,106115556941876),(47,75264044950195159594098772),(49,9335174020763913715912),(50,68627683591982260999249256668574588959),(52,15101165727),(54,117659959279639),(55,9798992004),(56,13691510880),(59,8032601757908981983470255819898884),(60,12952436776),(61,6287809439765188794913876024213526),(62,11437373171306787676191),(63,16980303924),(64,905329638645047431),(65,11363757329598632009769),(67,127008962781390),(68,9150625517982371717240),(69,12281348136),(71,9150598488138068394000),(72,136904298897591),(73,1116998818513469480),(74,6004316231099598000573751083728900),(75,14362001472),(76,139104864895029),(77,14295875741),(78,123154966519841),(79,14610384314609596538926),(80,9150616503085595754616),(81,136353871233077),(84,869298092913451057),(85,959370086669647924),(86,8053940326),(87,139104932773974),(88,118210452979765),(89,1116978477548445729),(90,1008923972664475713),(94,136902620020800),(95,983009019209995691255138590738),(103,16710533160),(106,136905573966025),(107,1013427026360975388),(112,116556286443604),(113,463918593126694919),(115,139103590490164),(116,1860034478551121951),(117,31435871780660140451487751),(119,12483698728),(120,125909249400884),(121,103372308125991633848950815),(122,125908377247908),(123,1098981675118133300),(124,16980582614),(125,123155906043937),(127,14905446623357811671084),(128,16711852233),(133,76473745600614878980382772),(134,74961702391419966868160520),(135,16712114228),(136,1121531562515243209),(137,139104932602047),(141,12953509940),(143,12953460776),(146,125905154768936),(149,3837386685926659776550),(150,3837386685926659776553),(151,62870046294222966287826996),(152,127008694149313),(157,463918595274367017),(165,8322211925),(171,9039773895311985205405),(178,1040457422366900417),(180,15237573608719084118071),(185,1098981124422737972),(188,7010555477762455625873),(189,1396163717401862197),(192,6247417962993982535807871184379944),(193,9187586551327100764232),(194,16443416628),(195,125905692565556),(197,792724803009445925),(198,1026915284114505769),(202,16443547700),(209,767611684168060962188527058950),(212,1121515618522071112),(216,12550823988),(218,1035927981061619753),(220,105565330513961),(222,136353871921272),(225,1116958684795822145),(226,10921215611965601529864),(230,102762605759835960655773702),(231,869298093988085920),(236,13134550210374361554989),(237,136352328237097),(238,1261055727171272711),(239,139100905775156),(240,103915527053364),(241,139103321096245),(242,9150598488138068492316),(243,8377397775155182643885397886017577),(244,6287809439765410196378456122703894),(246,16711606312),(249,1121512861085466664),(250,12483674284),(253,136903559790678),(254,136903559659584),(255,1139547059529613432),(256,12953509928),(257,11879456808),(259,1026874047126208553),(260,136351656091689),(268,235851754373152),(271,1116998818513469492),(273,136904567349449),(275,3210062267336079253535),(281,1139527267782393909),(285,31433842382079912250097672),(286,14610298719827592028177),(287,89464348029149190027550728),(289,138552828133500),(295,7674633752569565028488),(305,1387177408666705956),(306,9150598488138068787264),(311,783720903834050612),(312,1139547057448484916),(321,12953534641),(322,1135034114992636076),(326,16711606324),(327,1117015861279785025),(331,130855776682129),(341,16711688244),(345,31435207625812043975131144),(346,19647332212721736380235784),(348,15237402456538739040278),(349,10330568534581466963999),(351,1117016416941883512),(352,8486511133003174191143),(359,13134545706772720951337),(371,116560446799925),(372,106115557081245),(382,125354795368501),(384,15503728823),(386,188023401275399),(389,14905446628856175190060),(390,67707225059972261620408361),(396,3467936037169352932579636176921313463501062175),(397,106115691372716),(414,106115557081140),(416,117658347823127),(419,138555176222816),(423,116561117970485),(426,30226134187202777844858884),(446,136905708183753),(447,139103657705574),(449,1121522216464916676),(450,125908377256133),(452,73752887684684622807548104),(453,139104932782281),(461,1117009819401953400),(462,109961632350261),(470,10920936402533539455012),(492,1261030437732663313),(508,106115489849489),(518,32644797613767974040477737),(527,153933775552517),(531,7637744768020833730696),(535,468430991934283783),(565,3800358072196891148295),(573,906280311418238056168472035369),(578,62870636653085369849487502),(594,7563957791725995540620),(611,138555177050236),(616,118210385682465),(634,10330613578273650974737),(642,129757741613220),(644,16779108542),(645,1121512867729408064),(656,3800421132486070943752),(668,222656809418758),(671,10367534088020646502422),(672,186922815889476),(673,10330613560680525324305),(674,3800484190580992712745),(678,9298190405637694103591),(686,216058464477190),(687,16711868629),(691,15100780628),(702,136905574064341),(712,15503827137),(727,71949455215093599784251209269962375176),(748,16711950549),(754,1787969188669833225),(756,12953575596),(761,138553767764175),(763,154487222870038),(775,31434469602905265436540945),(777,1787965337157812228),(778,1860034478551121942),(780,1823994134176776196),(781,1842008532686258180),(786,3547445),(787,1040457422366949576),(788,1769972931565568044),(790,1630405),(793,869299194304897169),(796,118210385412126),(797,1261038134314115080),(802,3514649),(803,3547417),(808,136904567431383),(810,3252517),(817,3481897),(820,139102516789276),(834,3416373),(837,3210116308882340233238),(843,3547447),(863,138552894521374),(865,257517825333530544712203034632),(874,11953868506667541897220),(896,47833655017479),(897,3514721),(901,3514711),(906,1135017063770292289),(907,3481959),(923,1261048032200409105),(931,15503728817),(934,3210048756537197240351),(990,222655534047238),(995,12618036865013211799574),(1003,1261055728781877256),(1016,227054990057510),(1046,7379517371482253041727),(1062,13134568225872583925796),(1064,7674633752569565028492),(1069,137455463686303),(1115,13208337187768711503919),(1119,3800484190580992712726),(1122,3416421),(1124,391851652635869192),(1125,3383639),(1128,3383607),(1130,3099395317541934088198),(1134,6936696435076882391180),(1138,188022327394335),(1140,1067469668241670228),(1144,123708548448431),(1146,16980582616),(1147,136905708282069),(1149,11363649245956488470569),(1151,3416405),(1163,421967749342159459622661963987299036446724),(1168,136349911810133),(1170,136349911810101),(1172,3383655),(1180,1387141674270367780),(1185,1035951067986968641),(1190,16712106200),(1193,107599010100150317097787460),(1194,864791192402665526),(1205,954868682508214356),(1207,391851654179627046),(1210,15237474523478155927583),(1211,436896997308620808),(1214,2398324448454615752712),(1219,1261061224729329681),(1221,1135023660840157249),(1224,1396151622304153631),(1229,136905573982409),(1233,226513421869088),(1237,15503851696),(1238,13208332683068834390054),(1242,2287643984012358369288),(1252,1261048030589878294),(1258,123159530176565),(1260,100066027806774),(1270,1013428676904648840),(1279,1071983718196297894),(1290,1099004218328064201),(1303,215511728767022),(1304,76171329655754686350377116),(1307,126458200121478),(1311,108202698242201285109932073),(1312,123155772080213),(1328,112163072237632),(1330,105563585945664),(1331,869298093987979421),(1335,11437445230550092947487),(1342,9335174023512558469308),(1345,33249297426094277419122710),(1351,15385147564608570695757),(1357,9298276031216628244600),(1359,1117016416471720056),(1365,139104731390142),(1366,227054990114871),(1367,136905574064343),(1369,12027736547755672788998),(1370,170979897286678),(1373,136354542624888),(1374,1540278907021221919),(1375,3800466176181677662239),(1391,1116958685131235367),(1392,136347495694421),(1395,125907840344228),(1398,136353133355128),(1402,1135043453593067585),(1406,9187455929888497270838),(1408,1026943868732211265),(1409,16711983320),(1410,62871780364728738858016904),(1416,136905574064329),(1424,1139547607807819828),(1435,9150454358652784410640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x32e581848f069d 0x123c2db84cf0711 0x2c4065834f08ce 0x181445940b18146) (w 0x336064898a8197 0x33426780c90465 0x2c605180b10abe 0x2c42af84c513a9)) (q (w 0xc1a740b18146 0x28c058855f076a 0x2c42af838b019a 0x13142af89d50146) (w 0xe6c3cb40a38146 0x2492058c4d50182 0x11a066c8a10956 0x135404d40b18162))) (q (q (w 0x245c0c088bc81a3 0x67402780b9096e 0x25bc4bb80c50322 0x22d4430826100fa) (w 0x22541c980b10f72 0x24c41f811f0146 0x221c41f80c10f2e 0x1a5c31280c9157e)) (q (w 0x1ee445880f30de6 0x28c43b88950162 0x68c10c869480fb 0x26ac218855d0cb2) (w 0x218441382610e02 0x2c43dc814101be 0x28c44a850d10ee 0x80403e883f023e)))) (q (q (q (w 0x23440324093907e 0x27fc02288a880cb 0x209c0b285650646 0x18f41c6868500ca) (w 0x1844e489770c7e 0x1f401388bd0126 0x37c41f88b510ee 0x225405887b90282)) (q (w 0xec04d40458146 0x32406088870f2e 0xee41f811f008a 0x2134182854911a9) (w 0x18f446288cb059e 0xba203ec1750c7e 0x96c319857f046a 0x29403980530636))) (q (q (w 0x114c12d815f014e 0x4141ec804f0eea 0x1e5c25b88bd00fa 0x6c41380b90182) (w 0x32444380071152 0x50406f883f1162 0x28c44a80b10f72 0x6e01d8045076a)) (q (w 0x6c18082090075 0x6e02380cd107e 0xee06484ab110d 0x6e00d809915e9) (w 0x2282021c4af0085 0x6e492801b0076 0x2bb201dc4ab1141 0xf404640458b22))))) (q (q (q (q (w 0x208a01ec073090a 0x225a023c05501ca 0xa6c4114053815e 0x21fa046c0551072) (w 0x20ca049c49d1606 0x26600d80a300ae 0x2642e388f70169 0x6c051887b00a6)) (q (w 0x6c05181fc8133 0x6c0298605014b 0xa040dc40a78146 0x2bc048881c815f) (w 0x29c44580a50676 0x264051801b10f6 0xdfc45940918192 0x26600d80550146))) (q (q (w 0x6c05180f91051 0x28c07c8840814b 0x29e00d80570036 0x3e202bc0570035) (w 0x2982057c01b0146 0x304058c783096a 0x24e4101818a816b 0x6743128761013e)) (q (w 0x13c02e85e50322 0x23944bb896f0de6 0xe4c05c80b50f46 0x20d441c883b1026) (w 0x7b40f9804900ae 0x29c00d809100aa 0x20bc0808830813f 0x27e00d809f0006)))) (q (q (q (w 0x27c02b85d91061 0x1dda02bc0c90036 0x2324027805d001a 0x1eea04fc39301ca) (w 0x1e640a9809f0e9a 0x3041c980af068e 0x15c048801b0132 0x18e03188888133)) (q (w 0x6c2db81a91299 0x27c07c8888813f 0x26600d80a30132 0x91a04fc60500ad) (w 0x1cdc00c89ad033a 0x18f434187170686 0x5ec15c86930d52 0x11ac1c980e50616))) (q (q (w 0x343b6401984c2 0x36464804f00ba 0x1aa413c81f90685 0xc3c34788d10d0a) (w 0x6400687af1322 0x11ac2ae86190cee 0x2e406280e504c2 0xe4c060878f113a)) (q (w 0x2c2b58296801b 0x3404e8203096a 0x30404f889b0f1e 0x6c02a80910092) (w 0x21b2006c05705b2 0x342e3837d0c0a 0x21f2006c0570036 0x2642f8800d1316)))))) (q (q (q (q (q (w 0x1814052800d80ae 0x3602b800d103e 0xd0a04cc5d90035 0xae43548683007e) (w 0xfc1878028807f 0x157430c86770032 0x98423580c50172 0xe4c44182d901ca)) (q (w 0x16042b5800a8033 0x1da425784550406 0x3043c58019029e 0x78c1a380991102) (w 0x6c02a804900ae 0x66048800d09b2 0x6c05180f9098d 0x13451b4029801a))) (q (q (w 0x13c11c83db0072 0x24e43eb834302da 0x234434286450d52 0x2644187868f0d2a) (w 0x15405184cd0f56 0x15c16c809104c2 0x21a4228801b093a 0x3400c80290132)) (q (w 0x51c2b3878a8033 0x3402b80990032 0x6404c881a8033 0x32400d81ed001a) (w 0x22042558792801b 0x6644d80c90182 0x35a014c4a700d1 0xe601487a1026e)))) (q (q (q (w 0x6e201fc0030371 0xcc26b404d8676 0x15408984b31556 0x229407a800a8067) (w 0x98c47d84d502da 0x1940f381e90f66 0x18f434288d10106 0x11c456800d0c7e)) (q (w 0x15441182610122 0x1d425240578036 0x1354174800b010a 0x50412d87b314ce) (w 0x13d44e48771026a 0x74060879300ae 0x11c06488810066 0x28c41c85c71046))) (q (q (w 0x244006801b00aa 0x26c3c0403389b2 0x2afc3d084d50182 0x11e048800d0276) (w 0x15e00583850705 0xcc09d804705cd 0x64019c00d0122 0x207a00cc01b00aa)) (q (w 0x6409d82e70bb2 0x34048801b0066 0xce302801c8033 0xfc006804d0031) (w 0x23200cc00d0036 0xfe00d80190502 0x6a023c37d10e1 0x412026c0190536))))) (q (q (q (q (w 0x60a032c0b900fa 0x2c43d14069800e 0x2440068abf009a 0x6c00c850b0182) (w 0x176441a403f807e 0x64285803f0536 0xdf4418403f8036 0x173401f8003105e)) (q (w 0xfe064801b0032 0x3043c984b70195 0x220400d8055007e 0x19a2026c01b00aa) (w 0x1f63bc879909aa 0x1f425b80d10f75 0x1343028abf0182 0x18c048800d007e))) (q (q (w 0xfc00d80a30c0a 0x226a026c4d9076a 0x6c02a88810bb2 0x16bc38d4063809a) (w 0x1584541850f01a6 0x13ac07a85ff02da 0x15c00585a50b5a 0x17643d7833509aa)) (q (w 0x10c17e40578b9a 0xe4c29680571132 0x3400c806100c6 0x10e00d804d0122) (w 0x15e06f813f1191 0x34030803f0086 0x10e04880630726 0x13402184cd10f9)))) (q (q (q (w 0x1f402b87aa80fb 0x34030803f0086 0x10e04880630726 0x1354014809b0f1d) (w 0x6405184f300be 0x13402180c1076a 0x12ac3bc407d8036 0x17c03e80570f5e)) (q (w 0x28c02184f30182 0xed401f80190036 0xe4c006804d00c2 0x10e064809100c6) (w 0x11e02a80471101 0x3043c484b70e29 0x642e6804306fa 0x90a026c01b007e))) (q (q (w 0x28c02680af0c0a 0x12ac1ce404d807e 0x1734021837d10da 0x15e026801b0032) (w 0x18e09f80df00c9 0x13c4f6862d07b5 0x90c26687ab00c6 0x1274228809311ea)) (q (w 0x13402b886910fa 0x3404880a3008e 0xfc00d80190b9a 0x3600280c90086) (w 0x189a00cc4b30015 0x17cc008401b8992 0x2b9c0054011800e 0x10e2648086807f))))))) (q (q (q (q (q (q (w 0x1cc12a84270135 0x1360068078808f 0x22f202bc00d019d 0x1fa031c0050abe) (w 0x18e0318065801a 0x7e00288bd003e 0x7a039c13b1161 0xa3400e407d80ae)) (q (w 0x14c02a800710f2 0x3403e8063003e 0x7c03180f8803b 0x5b4055401d803a) (w 0x6c458401f84be 0xa1c0c980fe8037 0x181400e40638516 0x1f403c883e80fb))) (q (q (w 0x1e600680051142 0x20fa041c07d1141 0x132415f4085809a 0x1e60028079010f) (w 0x11f2021c0431161 0xa04024861308c6 0x12ac041408d81ca 0x7c1d64083800a)) (q (w 0x190c46886630512 0x41400681990c7a 0x134c3dc80dd0282 0x16425588a100c2) (w 0x22c200fc00d0f2e 0x20c41f801f002a 0x1c3cb887700f2 0xe445174015800a)))) (q (q (q (w 0x7e451f85110c52 0x198c14483ad0b1a 0xc4c18888d11252 0x26d411d863d0c86) (w 0x134c3dc80dd0c76 0x540a48061116a 0x1c43b852d0332 0x22c200ac079000a)) (q (w 0x1444a80150112 0x5426288a0802b 0x76a00ac005112a 0x22c423c828102ca) (w 0x21dc03c80150276 0xa3a00ac005000e 0x740028895098a 0x5400288270042))) (q (q (w 0x184086401f801a 0x21dc00f839300f2 0xac00488b1000e 0x1f44508015104e) (w 0x46a004c00d000a 0x24010401f801a 0x340028015104e 0x242478b028013)) (q (w 0x865818008802b 0x8424c807d1115 0x25a010c0150012 0x20d200ac021002a) (w 0x22010c00d0556 0x1a2015c00d019e 0x171c00e813b0c0a 0x250c00480150056))))) (q (q (q (q (w 0x2402a801d0bb2 0x742ec802e80d3 0x20e200ec00900d2 0x2f4015813b0556) (w 0x340048055000e 0x204a003c01d002a 0x2400e80070556 0xa340044007801a)) (q (w 0xa32003c00d000e 0x16b40114009801a 0x4ba00ac00d01e2 0x225200ec00d02aa) (w 0x18140a588bd00fe 0x221c026883f0047 0x221a015c00d000e 0x3400280070046))) (q (q (w 0x1dd41fc87b88047 0x712034c1510282 0x6f43218ae70cc6 0x96c3ba805b0a86) (w 0x1ee4050804b0472 0x18cc3ba407989a6 0x18f400a89870bd2 0x1e444a80e50c2a)) (q (w 0x1e600680590096 0x18cc3ba843d09b9 0x26d432383090e0e 0x134c3dc80dd1392) (w 0x21dc030805900d2 0x594039407d801a 0x1e443b807d112a 0xac011883f0096)))) (q (q (q (w 0x221c4908005104e 0x2a011c005000e 0x340ca8a1509aa 0x1c07388888017) (w 0x88c029402b801a 0xae011802b0296 0x77c282840b0979 0x23a44448a7d0216)) (q (w 0x3400384d909e6 0x3403f88788097 0x15344be86be80e7 0x15c039806100fe) (w 0x12c0a5805302a6 0x2c84420404b801a 0x12e00682ab0096 0x20a453e81df13b1))) (q (q (w 0x1c015804b1036 0x25aa015c00d0046 0x169442d404b800e 0x2e006800b04de) (w 0x2ec2a0835509b9 0x38c37086fd018e 0x2c3d1814101d2 0x20cc53285c7002a)) (q (w 0x20e402b81990446 0x154279804b0c0a 0xc4aa83b50006 0x560158023076a) (w 0x8a025c00d0555 0x1da039c00d019e 0xeb404a81f90caa 0x190c06388d10cc6)))))) (q (q (q (q (q (w 0x3744e4823b0c7a 0x34296819900c2 0x4ec41984d10c72 0x20c441d883900e6) (w 0x1542798605017a 0x8c00a804b0056 0xac0258955000e 0x52c02940158046)) (q (w 0x19c035806e8047 0x14e00288868057 0x43a033c00d01ed 0x340c2406b801a) (w 0x1ce006819480df 0x61a03cc00d0361 0x340f0407d801a 0x20e006833c80ff))) (q (q (w 0x81a044c00d043d 0x341384091801a 0x16600680588127 0x49204ac00d02e5) (w 0x340454099801a 0x3e006800e8117 0xd2018c00d0061 0x14450400d801a)) (q (w 0x1ebc07d897c806b 0x21b403084d30137 0x20d402b81991336 0x15444d80730096) (w 0x27600a80051142 0x2c26a807d007d 0x1a2c2e3830f0f5e 0x15c0cc813b10da)))) (q (q (q (w 0x15444d80c30f1e 0x1c00a887d01ca 0x228404e888b0042 0x3a005c015000a) (w 0x264039809501de 0x1c00288871242 0x19440ed800b0ca2 0x21ea01fc33b0016)) (q (w 0x23c40fa40418082 0x254228801701de 0x15c44380c303ca 0x5e04c800700e6) (w 0x1cdc3ba8203001d 0x22c43e386f30c8e 0x21dc072845b001a 0x5c02b8887112a))) (q (q (w 0x2aec0f2400d800e 0x2c4400388870186 0x4ec00d400f80e6 0x1eb200bc89510ee) (w 0x1eb41878341056a 0x223c0308199099a 0x29ba00dc05510d6 0x13343d4882d156a)) (q (w 0x39400380410276 0x133411387b280e7 0x15400d807310e2 0x14006800f002e) (w 0x212006c00b007e 0x1314005400f800a 0x225409d88768037 0x20e402a8264807f))))) (q (q (q (q (w 0x1f606181e480e7 0x171c09d81110179 0x25c003826500ae 0x221c54f8920810b) (w 0x13409d80030992 0x25c0058005010a 0x216003801b001a 0x10e1da80030085)) (q (w 0x10c026804b002d 0x6c002808500e6 0x2e0058007001a 0x1e84036853f0575) (w 0x204c22d84cd103a 0x208c025881d15fa 0x15432880571606 0x206c40f8005104e))) (q (q (w 0x2e00a80070016 0x36418804b110d 0x56121802303fd 0x5200bc1fb1129) (w 0x244434015800a 0x19445e401b800a 0x1414780050087 0x24005404d898a)) (q (w 0x1455d4065809a 0x181457040739242 0x1c0298015000a 0x1e005800900ca) (w 0x1400ac01f107d 0x2c00480070016 0x2e0ec8246800f 0x632032c0070121)))) (q (q (q (w 0x144544025804a 0x23fc54781cc810b 0x1c0128066812b 0xa0c1298079022a) (w 0x1640ae815706a2 0x19e2fb8104804b 0x14603380510a71 0x15409d804b1071)) (q (w 0x1e6003808480cf 0x225200cc4d50031 0x22f401380050086 0x2163028043800a) (w 0x136002804d1129 0x181445085f10021 0x2a6a008c0050086 0x1e5c04288a1000e))) (q (q (w 0x17c400880530186 0x2a008c0050086 0xb7c3de83430cf6 0x1c2439b84ab0f2e) (w 0xae445086a90c7a 0x12409f830f0c0a 0x14c217804309da 0x4ac0ce80e5117e)) (q (w 0x21dc292804d0726 0x1441380790022 0x53c02e85208017 0x54c01d80b28087) (w 0xafc0278b048077 0x1154101852102b6 0x1dd401d81c31142 0x14c00587b90086)))))))) (q (q (q (q (q (q (w 0x3940088877117e 0x1e40268005104e 0xc457a400b8116 0x22c42e784c5006a) (w 0x4600288950016 0x2282018c0050386 0xee00280310026 0x7fc0618a9b0f2d)) (q (w 0xc4450803b01c2 0x2c002801108f2 0x15c0078057000e 0xa2c45b807a8017) (w 0x72007c00b0332 0x183a008c4530056 0x20a00ec00b048a 0xae1fc8159049e))) (q (q (w 0x70a018c0650015 0x73a01dc0310202 0x13c0af825b008e 0x39427a81050eea) (w 0x10e005805900d2 0x1fc44ba8adf11c9 0x10c31e80479196 0x2c08080d10f72)) (q (w 0x13600382848087 0x22c442689750e11 0x7dc2a58171009a 0x1c00588a90be2) (w 0x10fc2938952809b 0x162c55986d5082e 0x1c0c472847d09ba 0x1a3c34a88c50e16)))) (q (q (q (w 0x39445a804d00ee 0x22a436e877504b6 0x1ee2026c0070016 0x1b04304804d0056) (w 0x2fc30d87570d76 0x2dc3de804f08a6 0x77420f81050eea 0x1e5c0a480e509ea)) (q (w 0x2c080883f0086 0x10e023800a8057 0x3c0ec854b0819 0x114458852709da) (w 0x9c45e80430f72 0x18f446288d11252 0xec41f802b0c7e 0x22d4018804901ca))) (q (q (w 0x1c00581011152 0x3e0028101104e 0x3c015c0d51141 0x22f2007c06f000a) (w 0x1430281010126 0x40400a403b801e 0x5401d802a802b 0x3e037800f000a)) (q (w 0x1c00580270121 0x21b405e8715002b 0x4c007800510ee 0x140048086801f) (w 0x14c07c898a804f 0x266c418849d10fa 0x21a40358003129a 0x242007c00f00a6))))) (q (q (q (q (w 0xae003800b0386 0x24401580550065 0x2c003800f0067 0x26c02a82c08077) (w 0xec023c81f1142 0xee005800f00c2 0x18401d8015008d 0x56005800f000a)) (q (w 0xce00580070065 0x134c44d813b1115 0xcc40f88a100aa 0x3c00280150032) (w 0x2445040158016 0xcc004802a8067 0x27fa00ac015000a 0x3a455681910612))) (q (q (w 0x1594082838d0c7a 0x1ee4458814112ee 0x11e40368827007e 0x19c005402b8016) (w 0x1e8455f88228067 0xac00580550066 0xce00583b500c2 0x34428485a71461)) (q (w 0x20fc25188b10652 0x11e40378827007e 0x6600580190062 0x2c409813b1071) (w 0xcc00c80550096 0x6600283b50062 0x1400c80211141 0x20fa00cc015001e)))) (q (q (q (w 0x64002801f0012 0x4ec0484015802a 0x1407080070016 0x7e23c80908033) (w 0x21f400c881b00be 0x3c1da801500a6 0x25f200ac00b000e 0x2c0cc8061027e)) (q (w 0x6401487ac8033 0x5e262881d002e 0x15f400582270f71 0x1b200cc4cd00de) (w 0xe441185210052 0x5c00c882700aa 0x2c0308005098a 0x206c2628040802f))) (q (q (w 0xed400b800501c2 0x3e0058015001e 0x6c00780270029 0x14006400f801e) (w 0x3600780150026 0x2c00380910069 0x4e237800c801f 0x1fa00ac41111b9)) (q (w 0x5603a801510a2 0x228441f81c3001d 0x55400a4017800a 0x1454d40118022) (w 0x131400b4015800e 0x29bc1cc83188033 0x2c0068527025a 0x140ff80148037)))))) (q (q (q (q (q (w 0x6400b89210026 0x21b200ac00d000a 0x5e003800b0122 0x226c40f81990135) (w 0x1c005809100c2 0x266c00b805509a6 0x54004847900d6 0x5c00f8834802f)) (q (w 0x1ac557800b000e 0x2c040114017802a 0x1c0068015002e 0x1ebc187801a8033) (w 0x3200fc89d01f6 0x112c00840219482 0x7c00e80710eda 0x1814445802101ca))) (q (q (w 0x5c01185270332 0x5400480490032 0x1544a1800d0016 0x3400a80170046) (w 0x5c0118009005e 0xc3200ec00d002a 0x8c00c80370c0a 0x2c00e8015002e)) (q (w 0x8c02a8943001a 0x660068015002e 0x208440e85451031 0x7400a80170012) (w 0x1c005800d0032 0x5c01180551286 0x11ea00cc00d002a 0x14418987170e56)))) (q (q (q (w 0x2af40a0801b0dde 0x149c096839901ca 0x23200ec00d0016 0x232c0b4823d018e) (w 0x16c0a8863d0476 0x2c072845b09ea 0x44530401f801a 0x1e8c00f876108a6)) (q (w 0x10bc0cc8a65003a 0x20ec41580091026 0x20bc41a84ed0a4e 0x20e441b80230a8a) (w 0x5c419801500aa 0x1c005800d0032 0x223458880368023 0x4400a801700d6))) (q (q (w 0x66003800d0016 0x229409d8b1110dd 0x4400a806b00aa 0x8600580070032) (w 0x4400a806b1621 0x2c2a2800c804f 0x20b409f801a8053 0x9c43984cd0f52)) (q (w 0xa414080490022 0x5c01180190042 0x18a008c00d002a 0x1a3c32f823f0616) (w 0xe3c1ca8619012a 0x18436180bb018e 0x116c01183690a66 0x841408049002e))))) (q (q (q (q (w 0x4407285db015a 0x340058019002a 0x6c01388708037 0x4600a80550022) (w 0x4400a80091041 0x2c00c8545000e 0x2440c4019801a 0x5400880270032)) (q (w 0x6400488228033 0x2600a80550022 0x20dc0148027105d 0x20cc00a80551072) (w 0x2600380170012 0x2254007802d1241 0x241da8003000a 0x5e40414011801a))) (q (q (w 0xca41fc825b036a 0x7c3dc87750102 0x14341408049003a 0x52c00288b50332) (w 0x13b422d852701d6 0xed4001801100f2 0x56006800b0012 0x73c19385f30079)) (q (w 0x584228825b0c66 0x1e004800700b2 0x4f411d80a91369 0x1ee4003808f00b6) (w 0x11e403c85270332 0x58400880e50002 0x1400a88a100b2 0x2c00483b50006)))) (q (q (q (w 0x92000c00d0026 0x5445080010652 0x241da8003000a 0x54450807d0016) (w 0xc002801108f2 0x340098009076a 0x50402189a28003 0x1ee4450800f0b02)) (q (w 0x11409887470aca 0xc00080051162 0x22000c009076a 0x2cdc01540038096) (w 0x1e5c1598059087a 0x14cc03080c308b6 0x21dc450800f06d2 0x14000828100f2))) (q (w 0x12c005800d0012 0x1403940018012 0x6001800d0002 0x400480050111) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h116 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u109 := (R u111 (R u110 (R u101 Z2304 101) 110) 111)
  have u46 := (R u110 Z2329 110)
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4039,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u64 Z3276 64)⟩,⟨⟨Z331,Z4117,Z331,Z331⟩,Z1341,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3560⟩,⟨(R u12 Z570 12),Z1544,(R Z2588 u116 116),Z3761⟩,⟨Z924,Z1755,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3945⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z3335⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,(R u92 Z1433 92),(R Z2272 u76 76),Z3608⟩,⟨(R u10 Z677 10),Z1584,Z2646,Z3813⟩,⟨Z957,Z1788,(R u121 Z2937 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R Z2035 u56 56),Z3434⟩,⟨(R u12 (R u10 Z471 10) 12),(R u85 Z1484 85),(R u110 (R Z2379 u109 109) 110),Z3651⟩,⟨(R u12 Z784 12),(R u64 Z1622 64),(R u101 (R u85 Z2742 85) 101),Z3862⟩,⟨Z999,(R Z1842 u44 44),(R u121 Z2980 121),Z3985⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4097,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 Z1239 57),(R u57 Z2076 57),Z3510⟩,⟨(R u12 Z520 12),Z1518,(R u111 (R u110 Z2463 110) 111),Z3707⟩,⟨Z819,(R u101 (R u65 Z1703 65) 101),Z2806,Z3903⟩,⟨(R u21 Z1046 21),(R u37 Z1874 37),(R (R Z3099 u116 116) u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R (R Z1365 u28 28) u59 59),Z2220,Z3569⟩,⟨Z621,Z1553,Z2592,Z3775⟩,⟨Z929,Z1761,(R u57 Z2925 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u111 (R u101 Z1995 101) 111),Z3347⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4145,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u92 Z1442 92),(R u110 Z2367 110),Z3614⟩,⟨(R Z746 u47 47),(R u127 Z1589 127),Z2655,Z3823⟩,⟨Z971,Z1799,(R u121 Z2941 121),Z3969⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u56 56),(R u120 Z2047 120),Z3445⟩,⟨(R u12 (R u10 Z475 10) 12),(R u85 Z1493 85),(R u127 (R u111 Z2416 111) 127),Z3656⟩,⟨(R u12 Z790 12),(R u92 Z1638 92),Z2770,Z3868⟩,⟨(R Z1013 u28 28),Z1849,(R u121 Z3027 121),Z3995⟩⟩,⟨⟨⟨Z177,Z4103,Z177,Z177⟩,(R u57 Z1251 57),(R u121 Z2100 121),Z3517⟩,⟨Z531,Z1529,Z2479,Z3715⟩,⟨(R u21 (R u1 Z847 1) 21),Z1726,(R u120 Z2839 120),Z3907⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1882 37),(R u57 Z3124 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R u110 (R u101 Z1940 101) 110),Z3319⟩,⟨⟨Z373,Z4127,Z373,Z373⟩,Z1393,Z2254,Z3575⟩,⟨(R Z643 u5 5),Z1565,(R Z2616 u59 59),Z3783⟩,⟨Z936,Z1771,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z2011,Z3384⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,(R u110 Z2371 110),Z3620⟩,⟨(R u111 Z765 111),Z1596,Z2662,Z3833⟩,⟨(R Z983 u81 81),Z1813,(R u121 Z2945 121),Z3973⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4086,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1221 120),(R u120 Z2054 120),Z3465⟩,⟨(R u10 Z484 10),Z1503,(R u111 Z2426 111),Z3663⟩,⟨(R u12 Z795 12),(R Z1656 u128 128),(R u120 Z2790 120),Z3879⟩,⟨(R u92 Z1020 92),Z1862,(R u127 (R u121 Z3037 121) 127),Z4003⟩⟩,⟨⟨⟨Z284,Z4107,Z284,Z284⟩,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3524⟩,⟨Z554,Z1536,(R Z2537 u81 81),Z3722⟩,⟨Z896,Z1734,(R u127 Z2849 127),Z3911⟩,⟨(R u85 Z1068 85),(R u101 Z1890 101),Z3158,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4053,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1132 21),(R u37 Z1961 37),Z3325⟩,⟨⟨Z379,Z4133,Z379,Z379⟩,(R u92 Z1425 92),Z2261,Z3596⟩,⟨(R (R Z668 u69 69) u109 109),(R Z1579 u63 63),(R Z2641 u116 116),Z3791⟩,⟨Z945,Z1782,(R u121 Z2933 121),Z3959⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2024,Z3417⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4158,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1470,(R u110 Z2375 110),Z3639⟩,⟨Z780,Z1600,(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨Z989,Z1825,(R u121 Z2976 121),Z3978⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4090,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u120 Z1227 120),Z2064,Z3500⟩,⟨(R u12 Z516 12),Z1513,Z2435,Z3689⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),(R u120 Z2794 120),Z3897⟩,⟨(R u92 Z1032 92),(R Z1868 u116 116),(R u121 Z3041 121),Z4017⟩⟩,⟨⟨⟨Z300,Z4112,Z300,Z300⟩,(R (R Z1310 u28 28) u58 58),Z2170,Z3547⟩,⟨(R Z559 u76 76),Z1540,(R Z2565 u58 58),Z3739⟩,⟨Z901,Z1750,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3940⟩,⟨(R u21 Z1077 21),(R (R u101 (R Z1904 u69 69) 101) u109 109),(R u110 Z3201 110),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4040,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R u64 Z3277 64)⟩,⟨⟨Z332,Z4118,Z332,Z332⟩,Z1358,(R (R Z2196 u47 47) u59 59),Z3563⟩,⟨(R u12 (R u10 Z576 10) 12),Z1545,(R Z2589 u116 116),Z3762⟩,⟨Z925,Z1757,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R u111 (R u101 Z1986 101) 111),Z3337⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R u92 Z1435 92),(R Z2274 u76 76),Z3609⟩,⟨(R u110 Z707 110),(R u127 Z1586 127),Z2649,Z3817⟩,⟨Z959,Z1791,(R u121 Z2938 121),Z3966⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,(R u120 Z2043 120),Z3436⟩,⟨(R u12 (R u10 Z472 10) 12),(R u85 Z1487 85),(R u111 Z2413 111),Z3652⟩,⟨Z787,(R Z1627 u28 28),(R u101 (R u85 Z2745 85) 101),Z3863⟩,⟨Z1001,(R Z1843 u44 44),(R u121 Z2981 121),Z3987⟩⟩,⟨⟨⟨Z164,Z4098,Z164,Z164⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z3512⟩,⟨(R u12 Z521 12),Z1524,(R u111 (R u110 Z2465 110) 111),Z3708⟩,⟨(R Z828 u76 76),(R u101 (R u65 Z1704 65) 101),(R (R Z2830 u56 56) u63 63),Z3904⟩,⟨(R u21 Z1049 21),(R u37 Z1875 37),Z3105,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u110 (R u101 Z1936 101) 110),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1366 u28 28) u59 59),Z2250,Z3570⟩,⟨Z631,Z1554,(R Z2593 u116 116),Z3776⟩,⟨(R Z930 u81 81),Z1763,(R u57 Z2926 57),Z3950⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4065,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z3351⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4146,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u92 (R Z1444 u76 76) 92),(R u110 Z2368 110),Z3616⟩,⟨(R Z747 u47 47),Z1591,Z2656,Z3824⟩,⟨Z972,Z1801,(R u121 Z2942 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1215 120),(R u120 Z2049 120),Z3460⟩,⟨(R u10 Z476 10),Z1496,(R u111 Z2417 111),Z3658⟩,⟨Z792,(R u92 Z1643 92),Z2771,Z3874⟩,⟨(R Z1014 u28 28),Z1851,(R u121 Z3028 121),Z3997⟩⟩,⟨⟨⟨Z180,Z4104,Z180,Z180⟩,Z1256,(R u121 Z2106 121),Z3519⟩,⟨Z532,Z1530,Z2488,Z3716⟩,⟨(R u21 (R u1 Z849 1) 21),Z1728,(R u127 (R u120 Z2840 120) 127),Z3908⟩,⟨(R u85 Z1060 85),(R u37 Z1885 37),(R u127 (R u121 Z3132 121) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4050,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1129,(R u101 Z1941 101),Z3321⟩,⟨⟨Z374,Z4128,Z374,Z374⟩,(R u92 Z1421 92),Z2255,Z3577⟩,⟨Z645,Z1570,(R Z2618 u59 59),Z3784⟩,⟨Z941,Z1773,(R u121 Z2930 121),Z3954⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4069,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1168 85),Z2016,Z3388⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),(R u110 Z2372 110),Z3632⟩,⟨Z771,(R u127 Z1597 127),Z2663,Z3835⟩,⟨(R Z985 u81 81),Z1817,(R u121 Z2973 121),Z3974⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4087,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1223 120),(R u120 Z2056 120),Z3467⟩,⟨Z512,Z1504,(R u127 (R u111 Z2427 111) 127),Z3665⟩,⟨(R u12 Z796 12),Z1659,(R u120 Z2791 120),Z3881⟩,⟨(R u92 Z1023 92),(R Z1865 u116 116),(R u127 (R u121 Z3038 121) 127),Z4006⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R u121 Z1274 121),(R u110 Z2144 110),Z3525⟩,⟨Z555,Z1537,Z2541,Z3724⟩,⟨Z897,Z1735,(R u127 Z2850 127),Z3913⟩,⟨(R u85 Z1073 85),(R u101 Z1892 101),(R u64 Z3162 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4054,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1133 21),(R u37 Z1962 37),Z3327⟩,⟨⟨Z396,Z4134,Z396,Z396⟩,(R u92 Z1427 92),Z2263,Z3601⟩,⟨(R (R Z669 u69 69) u109 109),Z1580,(R Z2642 u116 116),Z3792⟩,⟨Z946,Z1784,(R u121 Z2934 121),Z3961⟩⟩,⟨⟨⟨Z113,Z4073,Z113,Z113⟩,Z1187,Z2026,Z3427⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4159,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,(R u85 Z1475 85),(R u110 (R Z2376 u109 109) 110),Z3641⟩,⟨Z781,Z1606,(R u37 (R u21 Z2719 21) 37),Z3858⟩,⟨Z990,Z1837,(R u121 Z2977 121),Z3979⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4091,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1228 120),(R u57 Z2067 57),Z3505⟩,⟨(R u12 Z517 12),Z1514,(R u64 Z2455 64),Z3690⟩,⟨Z812,(R u37 (R u1 Z1678 1) 37),(R u120 Z2795 120),Z3900⟩,⟨(R Z1038 u116 116),(R Z1869 u116 116),Z3052,Z4018⟩⟩,⟨⟨⟨Z318,Z4114,Z318,Z318⟩,(R u92 Z1325 92),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3550⟩,⟨(R Z560 u76 76),Z1541,(R Z2566 u58 58),Z3756⟩,⟨Z906,Z1752,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3941⟩,⟨(R u21 Z1078 21),Z1905,(R u110 Z3204 110),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u64 Z3280 64)⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,(R (R Z1363 u28 28) u59 59),Z2198,Z3564⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1546,(R Z2590 u116 116),Z3763⟩,⟨Z926,Z1758,(R u57 Z2923 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z3339⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,(R u92 Z1438 92),(R (R Z2299 u46 46) u47 47),Z3610⟩,⟨(R Z718 u74 74),Z1587,Z2650,Z3820⟩,⟨Z962,Z1797,(R u121 Z2939 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,Z2044,Z3437⟩,⟨(R u12 (R u10 Z473 10) 12),(R u85 Z1488 85),(R u127 (R u111 Z2414 111) 127),Z3653⟩,⟨(R u12 Z788 12),(R u92 Z1633 92),(R u101 (R u85 Z2746 85) 101),Z3864⟩,⟨(R Z1010 u28 28),(R Z1844 u44 44),(R u121 Z2982 121),Z3990⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,(R u57 Z1245 57),(R u57 Z2083 57),Z3514⟩,⟨(R u12 Z522 12),Z1525,(R u111 Z2466 111),Z3712⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R u127 (R u120 Z2837 120) 127),Z3905⟩,⟨(R u21 Z1050 21),(R u37 Z1878 37),(R u57 Z3111 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1937 101),Z3317⟩,⟨⟨(R Z352 u69 69),Z4125,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 Z1372 92),Z2251,Z3572⟩,⟨Z634,Z1558,Z2594,Z3780⟩,⟨(R Z932 u81 81),Z1765,(R u57 Z2927 57),Z3951⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,(R u85 Z1159 85),(R u111 (R u101 Z1998 101) 111),Z3372⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4148,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u92 (R Z1445 u76 76) 92),(R u110 Z2369 110),Z3618⟩,⟨(R Z748 u47 47),(R u127 Z1592 127),Z2657,Z3825⟩,⟨Z980,Z1808,(R u121 Z2943 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1217 120),(R u120 Z2051 120),Z3462⟩,⟨(R u10 Z478 10),Z1500,(R u127 (R u111 Z2418 111) 127),Z3660⟩,⟨Z793,(R u92 Z1644 92),(R Z2776 u56 56),Z3875⟩,⟨(R Z1015 u28 28),Z1855,(R u121 Z3029 121),Z3999⟩⟩,⟨⟨⟨Z183,Z4105,Z183,Z183⟩,(R u121 Z1265 121),(R Z2112 u109 109),Z3521⟩,⟨Z538,Z1532,(R u57 Z2490 57),Z3718⟩,⟨Z883,Z1729,(R u127 (R u120 Z2841 120) 127),Z3909⟩,⟨(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4051,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1130 21),Z1958,Z3322⟩,⟨⟨Z375,Z4130,Z375,Z375⟩,(R u92 Z1422 92),Z2257,Z3578⟩,⟨Z647,(R Z1575 u63 63),Z2636,Z3786⟩,⟨Z943,Z1774,(R u121 Z2931 121),Z3955⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1171 85),Z2020,Z3397⟩,⟨⟨(R Z455 u74 74),Z4156,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u21 Z1461 21),(R u110 Z2373 110),Z3633⟩,⟨Z777,(R u127 Z1598 127),Z2667,Z3840⟩,⟨(R Z986 u81 81),Z1818,(R u121 Z2974 121),Z3975⟩⟩,⟨⟨⟨Z151,Z4088,Z151,Z151⟩,(R u120 Z1224 120),(R u120 Z2057 120),Z3491⟩,⟨(R u12 Z513 12),Z1507,(R u127 (R u111 Z2428 111) 127),Z3668⟩,⟨Z805,(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z3888⟩,⟨(R u92 Z1026 92),Z1866,(R u121 Z3039 121),Z4011⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,Z1288,(R u110 Z2154 110),Z3545⟩,⟨Z557,Z1538,(R Z2562 u58 58),Z3733⟩,⟨Z898,Z1737,(R u120 Z2888 120),Z3915⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),(R (R Z3183 u46 46) u58 58),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R u37 Z1970 37),Z3328⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R u92 Z1429 92),Z2266,Z3604⟩,⟨(R (R Z670 u69 69) u109 109),Z1582,(R Z2644 u116 116),Z3810⟩,⟨Z954,Z1785,(R u121 Z2935 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,Z2029,Z3432⟩,⟨⟨(R u10 Z469 10),Z4165,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u85 Z1481 85),(R u110 (R Z2377 u109 109) 110),Z3644⟩,⟨(R u12 Z782 12),Z1614,(R u37 (R u21 Z2720 21) 37),Z3859⟩,⟨Z992,(R Z1839 u44 44),(R u121 Z2978 121),Z3981⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4092,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1229,(R u57 Z2070 57),Z3508⟩,⟨(R u12 Z518 12),Z1515,(R (R (R Z2457 u44 44) u46 46) u47 47),Z3691⟩,⟨Z813,(R u101 (R u65 Z1692 65) 101),Z2797,Z3901⟩,⟨(R u21 Z1044 21),(R Z1870 u116 116),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4019⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4115,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1329 92),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3551⟩,⟨(R u12 (R u10 Z566 10) 12),Z1542,(R Z2567 u58 58),Z3758⟩,⟨Z908,Z1753,(R u120 (R Z2908 u116 116) 120),Z3943⟩,⟨(R u21 Z1080 21),(R u37 Z1906 37),(R Z3206 u128 128),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u110 (R u101 Z1933 101) 110),(R u64 Z3283 64)⟩,⟨⟨Z335,Z4121,Z335,Z335⟩,(R (R Z1364 u28 28) u59 59),(R u111 Z2201 111),Z3568⟩,⟨Z618,Z1547,(R Z2591 u116 116),Z3764⟩,⟨Z927,Z1760,(R u57 Z2924 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),(R u101 Z1988 101),Z3341⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,(R u92 (R Z1441 u76 76) 92),(R u110 Z2366 110),Z3613⟩,⟨Z724,(R u127 Z1588 127),Z2651,Z3822⟩,⟨Z969,Z1798,(R u121 Z2940 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u56 56),(R u120 Z2045 120),Z3439⟩,⟨(R u12 (R u10 Z474 10) 12),(R u85 Z1490 85),(R u111 Z2415 111),Z3654⟩,⟨(R u12 Z789 12),(R u92 Z1637 92),Z2753,Z3866⟩,⟨(R Z1011 u28 28),Z1845,(R u127 (R u121 Z3026 121) 127),Z3993⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,(R u57 Z1248 57),(R u121 Z2093 121),Z3515⟩,⟨Z528,Z1527,(R u111 Z2468 111),Z3713⟩,⟨(R u21 (R u1 Z842 1) 21),Z1724,(R u120 Z2838 120),Z3906⟩,⟨(R u21 Z1057 21),(R u37 Z1879 37),(R u57 Z3112 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R u110 (R u101 Z1939 101) 110),Z3318⟩,⟨⟨Z360,Z4126,Z360,Z360⟩,(R u92 Z1375 92),Z2252,Z3574⟩,⟨(R Z640 u5 5),Z1559,(R Z2615 u59 59),Z3782⟩,⟨(R Z933 u81 81),Z1770,(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4067,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R u111 (R u101 Z1999 101) 111),Z3375⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 (R Z1446 u76 76) 92),(R u110 Z2370 110),Z3619⟩,⟨(R Z749 u47 47),(R u127 Z1595 127),Z2661,Z3830⟩,⟨Z982,Z1811,(R u121 Z2944 121),Z3972⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u120 Z1218 120),(R u120 Z2053 120),Z3463⟩,⟨(R u10 Z479 10),Z1501,(R u127 (R u111 Z2425 111) 127),Z3661⟩,⟨(R u12 Z794 12),(R u92 Z1649 92),(R Z2777 u56 56),Z3878⟩,⟨Z1016,Z1857,(R u127 (R u121 Z3036 121) 127),Z4001⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4106,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1268 121),Z2117,Z3522⟩,⟨Z550,Z1533,(R u121 Z2516 121),Z3721⟩,⟨Z894,Z1732,(R u120 Z2842 120),Z3910⟩,⟨(R u85 Z1064 85),(R u101 Z1889 101),(R u127 (R u121 Z3144 121) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u37 Z1959 37),Z3323⟩,⟨⟨Z378,Z4131,Z378,Z378⟩,(R u92 Z1424 92),Z2260,Z3579⟩,⟨(R (R Z666 u69 69) u109 109),(R Z1577 u63 63),Z2639,Z3789⟩,⟨Z944,Z1775,(R u121 Z2932 121),Z3958⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4071,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1180,Z2022,Z3399⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4157,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u21 Z1464 21),(R u110 Z2374 110),Z3635⟩,⟨(R u12 Z778 12),(R u127 Z1599 127),(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨(R Z988 u81 81),Z1822,(R u121 Z2975 121),Z3976⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4089,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1226 120),Z2059,Z3495⟩,⟨(R u12 Z515 12),Z1511,(R u111 (R Z2430 u109 109) 111),Z3670⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R u120 Z2793 120),Z3891⟩,⟨Z1027,(R Z1867 u116 116),(R u121 Z3040 121),Z4013⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4111,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u10 Z1305 10),(R Z2167 u74 74),Z3546⟩,⟨Z558,Z1539,(R Z2563 u58 58),Z3735⟩,⟨Z899,Z1749,(R u120 Z2889 120),Z3916⟩,⟨Z1076,(R u101 Z1896 101),(R u110 Z3192 110),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1141 21),(R u37 Z1971 37),Z3331⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R u92 Z1431 92),(R Z2271 u76 76),Z3606⟩,⟨Z671,(R u127 Z1583 127),(R Z2645 u116 116),Z3811⟩,⟨Z956,Z1787,(R u121 Z2936 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1193,(R Z2034 u56 56),Z3433⟩,⟨(R u12 (R u10 Z470 10) 12),(R u85 Z1482 85),(R u110 (R Z2378 u109 109) 110),Z3647⟩,⟨(R u12 Z783 12),(R u64 Z1615 64),(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨Z995,(R Z1840 u44 44),(R u121 Z2979 121),Z3983⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,Z1235,(R u57 Z2074 57),Z3509⟩,⟨(R u12 Z519 12),Z1516,(R u111 (R u110 Z2462 110) 111),Z3696⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),Z2804,Z3902⟩,⟨(R u21 Z1045 21),(R u37 Z1873 37),(R u92 Z3088 92),Z4020⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4116,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1339 u74 74),(R (R Z2194 u44 44) u59 59),Z3559⟩,⟨(R u12 (R u10 Z567 10) 12),Z1543,Z2574,Z3760⟩,⟨Z922,Z1754,(R (R u120 Z2909 120) u128 128),Z3944⟩,⟨(R u21 Z1081 21),(R u37 Z1908 37),(R (R u127 Z3259 127) u128 128),Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
