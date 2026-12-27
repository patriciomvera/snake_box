import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2711604 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 98966247473176) (lf 548869) (lf 548869)) (lf 417827) (lf 963883583311200390) (lf 17114718383)) (node (node (lf 92918464454789) (lf 126455112319016) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 15101206735) (lf 17249050873)) (node (node (lf 83418980840616371454885892) (lf 138552827412566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363464594523139899412) (lf 68725718605909) (lf 3309873)) (node (lf 10537361555) (lf 139100906021045) (lf 1585320401457348640) (lf 3440993))) (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 125906229469349) (lf 1679555) (lf 1007667)) (node (node (lf 1171471) (lf 16644472884) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 1531274456545771588) (lf 3490053)) (node (node (lf 117110136283269) (lf 15772467302) (lf 117110136283269) (lf 117110136283269)) (lf 30239992635415) (lf 123709890977949) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 8523341871) (lf 59930162274341) (lf 3309933))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 96218610196615) (lf 14832771277) (lf 16711884985)) (node (node (lf 6493974569610265067656) (lf 14228676692) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449600047) (lf 1540282755446358086) (lf 3277079)) (node (lf 10268893319) (lf 136901614280857) (lf 9298167940976811278492) (lf 3162443)) (node (lf 12819062927) (lf 1597507) (lf 843817) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 14027448519) (lf 140754468831420)) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (lf 97318524493969) (lf 1117015867454570708) (lf 3227941)) (node (lf 1261025489527685128) (lf 104466222637210) (lf 140202833862871) (lf 3408215)) (node (lf 53328528744465) (lf 117111747289221) (lf 16980484325) (lf 100065222246416)))) (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 4765294601) (lf 140203773255855)) (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (lf 1532067) (lf 123709085556881) (lf 1157564759124410592)) (node (node (lf 99516339626131) (lf 15033262176) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 53332555767837) (lf 3391797)) (node (lf 12550627475) (lf 139100905971869) (lf 141302345490649) (lf 3539297))) (node (node (node (lf 1409392645) (lf 13087506460) (lf 1409392645) (lf 1409392645)) (lf 125906229436549) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (lf 12684992653) (lf 1531274456545656852) (lf 3457287)) (node (node (lf 47830433718291) (lf 2031723) (lf 47830433718291) (lf 47830433718291)) (lf 1396146124410372118) (lf 123709890928845) (lf 3408193)) (node (lf 103914386186381) (lf 12819325111) (lf 15839568036) (lf 3309935))) (node (node (node (lf 1543577607) (lf 548899) (lf 1543577607) (lf 1543577607)) (lf 127004935774343) (lf 13758931085) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 12617996332616565440534) (lf 3473689)) (node (lf 118207768879239) (lf 1116994424628740248) (lf 69825498701915) (lf 3293515)) (node (lf 999887088542466190) (lf 811075) (lf 893035) (lf 3539325))) (node (node (node (lf 1677795335) (lf 16912449571) (lf 1677795335) (lf 1677795335)) (lf 6789194545579406164104) (lf 16040845519) (lf 2089087)) (node (node (lf 15944596496389) (lf 126458065109076) (lf 15944596496389) (lf 15944596496389)) (lf 11879686313) (lf 1794139) (lf 3309863)) (node (lf 119307280507017) (lf 8389107771) (lf 17114603743) (lf 3539287)) (node (lf 10805813401) (lf 1026932878448541828) (lf 16980484269) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 663621) (lf 140753462198480)) (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (lf 3288703013) (lf 5839167571) (lf 3227907)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524836) (lf 68725718556749) (lf 3359031)) (node (lf 1286173) (lf 1135011022429913244) (lf 9445746397716005191840) (lf 3391845))) (node (node (node (lf 78582687194285503361908741) (lf 125354795368476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368103) (lf 6241787981) (lf 2039991)) (node (node (lf 13892968591) (lf 125356540198966) (lf 13892968591) (lf 13892968591)) (lf 1433647) (lf 121510330671253) (lf 3244303)) (node (node (lf 47832446984211) (lf 17046683755) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974313) (lf 123709890863261) (lf 3522881)) (node (lf 121508719763613) (lf 17114325167) (lf 7449927751) (lf 3391859))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 1695823) (lf 2072701)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715618958) (lf 119311441764505) (lf 3195163)) (node (lf 14429642887) (lf 4094124083) (lf 69825364451415) (lf 3178833)) (node (lf 999903581216882830) (lf 5704884293) (lf 1941739) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802173576) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 46730922074117) (lf 138552693194836) (lf 46730922074117) (lf 46730922074117)) (lf 3959857203) (lf 14967087323) (lf 3244331)) (node (lf 7969714099905612644488) (lf 8389107765) (lf 17114587351) (lf 3277149)) (node (lf 15100813465) (lf 6912860231) (lf 69826438291535) (lf 15771762704)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 745549) (lf 140753461969072)) (node (node (lf 112711552868493) (lf 125356405981236) (lf 112711552868493) (lf 112711552868493)) (lf 7315234853) (lf 5839151123) (lf 3326211)) (node (node (lf 117110136316053) (lf 16644866148) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 51131384569877) (lf 4228341815) (lf 6913040483) (lf 3309929))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 7315497029) (lf 1892567)) (node (node (lf 82208726765350394861289480) (lf 16644489270) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228243495) (lf 120960574849172) (lf 3227925)) (node (node (lf 10256777044238822162438) (lf 139654889193596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136901614297257) (lf 139103053717661) (lf 3408201)) (node (lf 8117414157133615939724) (lf 175926021685280) (lf 13208364209366475784230) (lf 3449251))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 22542605918217) (lf 6375989319) (lf 1711436585126035516)) (node (node (lf 84672462880915) (lf 2031811) (lf 84672462880915) (lf 84672462880915)) (lf 3288703017) (lf 136904298930389) (lf 3490077)) (node (lf 13745439023113) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3473749)) (node (lf 2214830097) (lf 55531042086981) (lf 68726792429613) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 116559507521576) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 5436448785) (lf 141304359002337)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 92484965266054652776169490) (lf 1810525) (lf 3457327)) (node (lf 7969822190145161560200) (lf 68723570810925) (lf 53332690051105) (lf 3293535)) (node (lf 123705863938193) (lf 56630687883271) (lf 17114718439) (lf 85772107743256))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 811043) (lf 1035941177349128326) (lf 16040714415)) (node (node (lf 92919001325701) (lf 11275165736) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 123709085573265) (lf 141304224751841)) (node (node (lf 86321931657363) (lf 139652339056726) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125476) (lf 68725718605853) (lf 3326257)) (node (lf 12550643867) (lf 139100906021021) (lf 12986944728738600452128) (lf 3473761))) (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 1794253) (lf 811091)) (node (node (lf 1215997189231337478) (lf 138550545711156) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12684992677) (lf 1531274456545771540) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 16644882534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 139103053766869) (lf 3162431)) (node (lf 85837127663781805736230924) (lf 69823216705591) (lf 13134568224772871192612) (lf 3342701))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 15906513101) (lf 141303956054201)) (node (node (lf 7674566190327676371080) (lf 14362001475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91277957943850287122137102) (lf 1540282755446358038) (lf 3375385)) (node (lf 12282175639) (lf 136901614182553) (lf 9298154428528259072156) (lf 3195211)) (node (lf 14966546575) (lf 565315) (lf 827433) (lf 3416479))) (node (node (node (lf 1122313) (lf 1925283) (lf 1122313) (lf 1122313)) (lf 101716705222821) (lf 14966989007) (lf 140754468700348)) (node (node (lf 29139004465171) (lf 117661971955796) (lf 29139004465171) (lf 29139004465171)) (lf 11879702697) (lf 1008925627905638552) (lf 3309861)) (node (lf 1261025489527668744) (lf 1548349) (lf 15101321431) (lf 3424599)) (node (lf 6509830169) (lf 125907840311429) (lf 15906676941) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 663623) (lf 9372022478413690945710)) (node (node (lf 42333143965709) (lf 139649252048936) (lf 42333143965709) (lf 42333143965709)) (lf 1925307) (lf 14027432081) (lf 3162371)) (node (node (lf 117108525670547) (lf 15772418144) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447589) (lf 68725987057741) (lf 3424565)) (node (lf 14698111123) (lf 139100905906333) (lf 123709890961617) (lf 3195235))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (lf 6641602578041397330052) (lf 1794243) (lf 2089209)) (node (node (lf 13892722831) (lf 116560447045686) (lf 13892722831) (lf 13892722831)) (lf 15906349229) (lf 121510599237829) (lf 3211529)) (node (node (lf 30238247673863) (lf 2031851) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 139103322218709) (lf 3440961)) (node (lf 121506572230797) (lf 17114325179) (lf 15369535652) (lf 3342703))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 15906611405) (lf 8389615675)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 999917878962077846) (lf 3490073)) (node (lf 12282159251) (lf 1116994424628641944) (lf 53332690001999) (lf 3342667)) (node (lf 999903581619568790) (lf 1614019) (lf 909419) (lf 3359103))) (node (node (node (lf 13745036271621) (lf 16912769148) (lf 13745036271621) (lf 13745036271621)) (lf 828759099802173604) (lf 14966972559) (lf 1720444884832075870)) (node (node (lf 29139004497941) (lf 14227955796) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 6376104027) (lf 3326247)) (node (lf 119309428007063) (lf 68723570860085) (lf 14967070935) (lf 3391835)) (node (lf 10805813393) (lf 1026937276495052932) (lf 139104127590573) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 10201423896) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 565257) (lf 140753462198448)) (node (node (lf 112709673787525) (lf 116560312827956) (lf 112709673787525) (lf 112709673787525)) (lf 4094042157) (lf 6107603027) (lf 3252619)) (node (node (lf 117108525703317) (lf 126459138850916) (lf 117108525703317) (lf 117108525703317)) (lf 103366442524820) (lf 68725718556701) (lf 3408183)) (node (lf 33537051025429) (lf 1135011022429847708) (lf 9445746397716005126304) (lf 3457381))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 7315529805) (lf 2089191)) (node (node (lf 927837190414786694) (lf 126456051843126) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 120960776315076) (lf 3457297)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974297) (lf 139103322218653) (lf 3547567)) (node (lf 6936696433977169445004) (lf 1144019321196298414) (lf 7449927719) (lf 3506547))) (node (node (node (lf 79187223900077411688054791) (lf 14362001443) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8486322024707295297670) (lf 5436465223) (lf 1711436586065690716)) (node (node (lf 10134659219) (lf 876611) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 136904298930391) (lf 3293467)) (node (lf 14429905047) (lf 8254890043) (lf 69825364418639) (lf 3375445)) (node (lf 1318945) (lf 6778626117) (lf 1958123) (lf 3506559))) (node (node (node (lf 1677860873) (lf 100066832859176) (lf 1677860873) (lf 1677860873)) (lf 828759099802157192) (lf 6510223439) (lf 1153061708313116862)) (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 14832853147) (lf 3260715)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 17114587343) (lf 3293533)) (node (lf 15100813457) (lf 6912925767) (lf 69826438291503) (lf 16644177936)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 745551) (lf 140753327751344)) (node (node (lf 112710479093893) (lf 126455917625396) (lf 112710479093893) (lf 112710479093893)) (lf 7315365933) (lf 1744981) (lf 3350935)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 85835946946058649289785356) (lf 8523341883) (lf 106993846205060452603936802) (lf 3342697))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 7315628109) (lf 1892535)) (node (node (lf 82209907356971112272592904) (lf 138550679928886) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3154436111) (lf 990910679573102740) (lf 3277077)) (node (lf 10268893331) (lf 136901614297241) (lf 139103053652125) (lf 3424585)) (node (lf 8117414157133615890572) (lf 1441185969645944864) (lf 130857387475110) (lf 3187075))) (node (node (node (lf 13355835527) (lf 15301640227) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 7449731143) (lf 141304224522429)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 3288702993) (lf 123709622493337) (lf 3522845)) (node (lf 18143619751945) (lf 12819341499) (lf 140202833862875) (lf 3490133)) (node (lf 53328528777233) (lf 55531042021381) (lf 68726792233005) (lf 10939924496))) (node (node (node (lf 92918464454791) (lf 117659019165736) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 53331750395921) (lf 17249067257)) (node (node (lf 46732801122309) (lf 14362173526) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 53332555817045) (lf 3178801)) (node (lf 1269787) (lf 68723570810909) (lf 53332689952801) (lf 3318163)) (node (lf 123705863905425) (lf 118211393151111) (lf 16040911055) (lf 10200834072))))) (node (node (node (node (node (lf 548871) (lf 10201096216) (lf 548871) (lf 548871)) (lf 1351843) (lf 1035945575395639430) (lf 140203773452495)) (node (node (lf 92919001391241) (lf 15771959336) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 14027448465) (lf 17249050849)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125460) (lf 53332555767885) (lf 3309875)) (node (lf 14698127515) (lf 103915996946589) (lf 1585320401457250336) (lf 3490145))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 1925325) (lf 811059)) (node (node (lf 1216014783430647814) (lf 139650057355316) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11611185293) (lf 1531270608053633044) (lf 3547567)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 1396149973036711974) (lf 121510733455517) (lf 3350935)) (node (lf 103914654638235) (lf 69823216672815) (lf 130307497435301) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 12214255651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707719) (lf 14832738501) (lf 140754200232120)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 1540278906820018198) (lf 3408153)) (node (lf 14429659287) (lf 833265998702641304) (lf 1826911) (lf 3244363)) (node (lf 14966513807) (lf 581699) (lf 197918938923048) (lf 3441021))) (node (node (node (lf 13745036271623) (lf 2031651) (lf 13745036271623) (lf 13745036271623)) (lf 97318121808009) (lf 16040730831) (lf 139104060407996)) (node (node (lf 46731190509587) (lf 123159530176596) (lf 46731190509587) (lf 46731190509587)) (lf 11879702673) (lf 1117012018962530456) (lf 3211559)) (node (lf 88520954929301) (lf 4094124085) (lf 140202833862863) (lf 3473751)) (node (lf 6509830161) (lf 125908377182341) (lf 15906676909) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 5436399625) (lf 17248936173)) (node (node (lf 9887797121271134814221) (lf 100067638165556) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1053944579064430754) (lf 15101206673) (lf 3187075)) (node (node (lf 117110136283283) (lf 16644833376) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 53332555702301) (lf 3506485)) (node (lf 14698373275) (lf 851282596235411612) (lf 9445746397716005191888) (lf 3228003))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 8412490009117514285188) (lf 1053962173398220994) (lf 2040039)) (node (node (lf 11745222791) (lf 117659958689846) (lf 11745222791) (lf 11745222791)) (lf 15906218125) (lf 121510599237781) (lf 3293453)) (node (node (lf 47830433718279) (lf 16912449643) (lf 47830433718279) (lf 47830433718279)) (lf 11437260579116744491030) (lf 123709890928797) (lf 3473729)) (node (lf 121508719730843) (lf 12819292335) (lf 129757741613220) (lf 3482023))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 8486322024707362447522) (lf 15906480269) (lf 8523833435)) (node (node (lf 1812111379) (lf 15302418532) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 123709622509781) (lf 3522841)) (node (lf 14429642899) (lf 1116994424494424216) (lf 69825498701911) (lf 3391821)) (node (lf 999903581619568782) (lf 1630403) (lf 876643) (lf 3383707))) (node (node (node (lf 22541666164741) (lf 17046683683) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 16040714383) (lf 1720444884832075838)) (node (node (lf 46731190542357) (lf 15772319828) (lf 46731190542357) (lf 46731190542357)) (lf 11879653521) (lf 8255135771) (lf 3162411)) (node (lf 119309428007049) (lf 4094074925) (lf 17114587355) (lf 3490139)) (node (lf 15100813469) (lf 1630279) (lf 9298226494919463764140) (lf 125353990062096)))) (node (node (node (node (lf 1335431) (lf 15771828248) (lf 1335431) (lf 1335431)) (lf 88255274414894044227608610) (lf 663561) (lf 130857723101360)) (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 5704933395) (lf 3260675)) (node (node (lf 99516071190661) (lf 15301697636) (lf 99516071190661) (lf 99516071190661)) (lf 101167217803412) (lf 68725718491165) (lf 3424567)) (node (lf 33537319477269) (lf 1135011022027194524) (lf 9445746397715736690848) (lf 3424615))) (node (node (node (lf 10000343173) (lf 15771861020) (lf 10000343173) (lf 10000343173)) (lf 30239321546759) (lf 5436448781) (lf 2089175)) (node (node (lf 26940249612297) (lf 12214689846) (lf 26940249612297) (lf 26940249612297)) (lf 4228259887) (lf 120960776315028) (lf 3522833)) (node (node (lf 10256632912558071889926) (lf 16913465468) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136901614297269) (lf 139103053717709) (lf 3178821)) (node (lf 8117288054694580748428) (lf 4228358177) (lf 6912794663) (lf 3539315))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 6376005711) (lf 1711436586065690684)) (node (node (lf 10403094675) (lf 1925187) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 123709622509721) (lf 3391773)) (node (lf 1253401) (lf 4228341787) (lf 12913153249393756520526) (lf 3391829)) (node (lf 2214830105) (lf 6778691653) (lf 1941613) (lf 3539327))) (node (node (node (lf 2751668233) (lf 11274838056) (lf 2751668233) (lf 2751668233)) (lf 385069) (lf 53331750412305) (lf 141304359002361)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 14967070875) (lf 3309867)) (node (lf 7969822186296669536392) (lf 8389107757) (lf 9371954918371161194702) (lf 3342685)) (node (lf 88521223381137) (lf 5839052807) (lf 69826438094895) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 10469269532) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 12175328519692063703106) (lf 1007715)) (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 51132995624981) (lf 3416479)) (node (node (lf 117108525670533) (lf 139653278580836) (lf 117108525670533) (lf 117108525670533)) (lf 34638307680295) (lf 123709890978005) (lf 3391803)) (node (lf 85837127537679366701088780) (lf 4228309039) (lf 1876069) (lf 3178861))) (node (node (node (lf 13221601413) (lf 11274616867) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 100344827939109294114897932) (lf 1761463)) (node (node (lf 82209907429036952849055752) (lf 139650191573046) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 1761367) (lf 3293461)) (node (lf 100615582834835) (lf 101716973658265) (lf 9298167940976811344076) (lf 3457353)) (node (lf 10403111055) (lf 175926021586976) (lf 843877) (lf 3219847))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 7449862223) (lf 139104127525053)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 3288670225) (lf 136903762026649) (lf 3244321)) (node (lf 1261025489527685140) (lf 12685107355) (lf 15101321435) (lf 3539285)) (node (lf 6509830173) (lf 97926681115943859833552900) (lf 13429720636300764741676) (lf 92368640737296))) (node (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (lf 1417379) (lf 6510223377) (lf 141304358969569)) (node (node (lf 83417800140907063963435012) (lf 15772336214) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 68725987057755) (lf 3211569)) (node (lf 1270064574820999186) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3375457)) (node (lf 303139) (lf 127007486173319) (lf 16040911023) (lf 10939990040))))) (node (node (node (node (node (lf 548883) (lf 13087473688) (lf 548883) (lf 548883)) (lf 1368227) (lf 581701) (lf 131407143362735)) (node (node (lf 756688309476966532) (lf 16644374568) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925295) (lf 15101206733) (lf 17249018081)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 68725987057749) (lf 3375413)) (node (lf 120409073885339) (lf 139100905971885) (lf 1585320401323032608) (lf 3514795))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 1695939) (lf 679987)) (node (node (lf 9731956871) (lf 12214362166) (lf 9731956871) (lf 9731956871)) (lf 15906218149) (lf 12544200348022960848916) (lf 3383707)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711958) (lf 139103053766813) (lf 3375425)) (node (lf 121506840682651) (lf 11732696719070832541742) (lf 15839568068) (lf 3285391))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 15906480325) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819243183) (lf 1540282755446259734) (lf 3424537)) (node (lf 100615582834823) (lf 1116994424628740264) (lf 53332690034775) (lf 3260747)) (node (lf 855771900466610318) (lf 680003) (lf 1925227) (lf 3506557))) (node (node (node (lf 22541666164743) (lf 2031779) (lf 22541666164743) (lf 22541666164743)) (lf 101716168319113) (lf 13893165199) (lf 1153060608667254972)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 1117015867454570648) (lf 3227943)) (node (lf 84122774184073) (lf 4094124061) (lf 15101321423) (lf 3490135)) (node (lf 10625756950164750401552) (lf 954875284410613892) (lf 16980484301) (lf 116557896908816)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 581641) (lf 17248919729)) (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 1008921229322190992) (lf 3195139)) (node (node (lf 86321931657349) (lf 138553498501216) (lf 86321931657349) (lf 86321931657349)) (lf 103915996881045) (lf 68725987057693) (lf 3522869)) (node (lf 981886983818403986) (lf 1135011022429913260) (lf 8302034753247350751392) (lf 3342691))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 1679437) (lf 2040023)) (node (node (lf 13892706439) (lf 123157516910646) (lf 13892706439) (lf 13892706439)) (lf 8707709976289488437388) (lf 119311307415701) (lf 3211535)) (node (node (lf 47832447000599) (lf 16913358972) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552431766) (lf 139103322218701) (lf 3506497)) (node (lf 103914654638229) (lf 17114325175) (lf 129757741613220) (lf 3359091))) (node (node (node (lf 2617434119) (lf 14227767331) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 8523833403)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 16040452239) (lf 136903762043093) (lf 3162395)) (node (lf 12282159239) (lf 4228358203) (lf 69825498701903) (lf 3457359)) (node (lf 999903581619536014) (lf 1613893) (lf 1007723) (lf 3408255))) (node (node (node (lf 1677795333) (lf 17046986878) (lf 1677795333) (lf 1677795333)) (lf 828755251310133384) (lf 8781650092566125265038) (lf 1720444884831944766)) (node (node (lf 29138736029701) (lf 16644735060) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 14967038159) (lf 3178845)) (node (lf 10805780625) (lf 5839118407) (lf 1957999) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 16644243480) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 1477224662940811272) (lf 1153052362329948336)) (node (node (lf 112710479126669) (lf 123157382692916) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 6107619411) (lf 3293443)) (node (node (lf 117108257235077) (lf 15772450916) (lf 117108257235077) (lf 117108257235077)) (lf 103366241058964) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 51129505521685) (lf 1564735) (lf 9445746396616225063072) (lf 3457383))) (node (node (node (lf 11074084997) (lf 16644276252) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 6241755205) (lf 2089143)) (node (node (lf 44533509398537) (lf 15772074038) (lf 44533509398537) (lf 44533509398537)) (lf 7449485359) (lf 118761551593620) (lf 3178773)) (node (node (lf 10256777027746147745798) (lf 17047683198) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101717107875993) (lf 121510330736797) (lf 3375433)) (node (lf 8117414157133615939732) (lf 175926021685296) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 7449747535) (lf 1711436586065559612)) (node (node (lf 10403111059) (lf 2031683) (lf 10403111059) (lf 10403111059)) (lf 3288719377) (lf 136903762043033) (lf 3440925)) (node (lf 18143619768341) (lf 8254873627) (lf 12913288357932669026382) (lf 3424597)) (node (lf 53328528777241) (lf 5704818693) (lf 68726792429645) (lf 83572547584016))) (node (node (node (lf 79790579942186610048679940) (lf 13087604776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 876603) (lf 6510223437) (lf 17249067261)) (node (node (lf 46731190509573) (lf 125358687682646) (lf 46731190509573) (lf 46731190509573)) (lf 3691405331) (lf 122060556427418) (lf 3326251)) (node (lf 7969822190145161576584) (lf 8389107741) (lf 1843297) (lf 3211615)) (node (lf 123705863938201) (lf 56630687948871) (lf 13503516619794991923246) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 10940022812) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 1695949) (lf 1007699)) (node (node (lf 918828892453707908) (lf 15772057652) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 51132995510293) (lf 3449251)) (node (node (lf 117110136348821) (lf 15435915366) (lf 117110136348821) (lf 117110136348821)) (lf 34638307680279) (lf 139103322218715) (lf 3440955)) (node (lf 85837127663781805736280084) (lf 8523341879) (lf 59930162520101) (lf 3244397))) (node (node (node (lf 11074183301) (lf 11275624488) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 14027432133) (lf 17249018041)) (node (node (lf 114909770817679) (lf 14227767363) (lf 114909770817679) (lf 114909770817679)) (lf 4228243471) (lf 52232641372183) (lf 3211543)) (node (lf 118207768879251) (lf 136901614280873) (lf 8265136760400524181660) (lf 3539273)) (node (lf 14966546583) (lf 175925887369248) (lf 6913040425) (lf 3375485))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 97318121824421) (lf 100949364644900102929432590) (lf 140754468831452)) (node (node (lf 29138736029715) (lf 17046683715) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 136904298930329) (lf 3178789)) (node (lf 1261021641035644936) (lf 12819325083) (lf 123710025162959) (lf 3359063)) (node (lf 2214797329) (lf 125908377247941) (lf 13429788191944845393964) (lf 98965710602256))) (node (node (node (lf 84122371432581) (lf 125355600674856) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 12396644407632502292496) (lf 17249067233)) (node (node (lf 83418980732527781374738436) (lf 16644751446) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661720085) (lf 53332555816989) (lf 3244337)) (node (lf 1270064576834265106) (lf 103916399665309) (lf 12986944728738600452128) (lf 3408225)) (node (lf 319523) (lf 1035945575865442498) (lf 17114718415) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x130249dc3f30981 0x20da49ec3f70a96 0xd8c1b786650a72 0x1b1c3dc8780927f) (w 0xc624a1c5811283 0x89608d8225070a 0x251608d821f0631 0x130a4a3c6470cdd)) (q (w 0x187c25049498922 0x187c337494b8ca6 0x1e463e18790929b 0x1b0c353875f098d) (w 0xc124a8c161129f 0x1d7a4a9c2ef01e6 0x1f3438849558f9a 0xc9c4acc6c312af))) (q (q (w 0x256e07982ef02ba 0x1dfc4aec7c30f81 0x258616780b292bf 0xfa24b1c12f02b9) (w 0x12cc25a85e10082 0x255436149658cbe 0xc9a4b4c4c312cf 0x1c644b5c66f0c42)) (q (w 0x1d9c34f86a30fa2 0xb74443496d8ec6 0x25be03c807d0fe6 0x25c62b3855d0859) (w 0xc9a4b9c6270985 0x1244251497585de 0x25e63e687ca92ef 0x50400e497b8f7e)))) (q (q (q (w 0x3ac182497d8276 0x22624bfc62706de 0x239a4c0c8a30bc2 0x5da4c1c8f10bc2) (w 0x1f0c36a498583e2 0x12d24c4c77f130f 0x1f343a9498b8232 0x1b5a4c7c75f131b)) (q (w 0x1ca236bc70b0f72 0x1b5636a89918f86 0x1df24c9c7bd0e85 0x265e3e589958f9a) (w 0x263c25249998b0a 0x1a9c3d786289337 0xcf41a088868f5f 0x267e3dc870a933b))) (q (q (w 0x1d524d0c9570e0d 0x26963bf89a38f86 0x1d7a4d3c5e10b4d 0x26a62bf8995932a) (w 0x1e124d5c9950981 0x26be39789ad8f0e 0x26ce1dd89b18b0a 0x5fa4dac9910e11)) (q (w 0x1d5a1abc4ed06ae 0xd0c45044ed8f72 0xa324dbc99d10e2 0x81410c8221122e) (w 0x26ee1cf866e9373 0x198a3e6c7cd0e4d 0x1ef436849bd8cf2 0x4d635f81348da3))))) (q (q (q (q (w 0xc9435fc9570e4d 0x46441549bf877a 0xaec19249c19046 0x7a40e442bb857e) (w 0x271617783069387 0xe9a180c2ef0601 0xe9e31082f10cd6 0x18ac4e3c62f1205)) (q (w 0x21e408c88709393 0x228408c88ee9397 0x273e2f08666939b 0x9ca36cc6a30db1) (w 0x1dec3a449d18442 0x274e13c841d0dea 0x198a4eac10d0625 0x276627c89d786c6))) (q (q (w 0x1bde13c869b0ded 0xcba4edc94d0981 0xe2433149dd848a 0x27860f4817093bf) (w 0x270408881131125 0x278e29c84b49383 0x1c224f2c29d0519 0x236400e49e78f86)) (q (w 0xd0c45c48d990ce 0x179c33349e9866e 0x1c324f6c53b13d7 0x27c63ad89ef8f0e) (w 0x27ce17784a5060e 0xc4a4fac54d0b09 0x1f343e549f78712 0x27ee4da83be93f3)))) (q (q (q (w 0x12924fec7870eb5 0x141c40c49ff93e2 0x280e0fb81709403 0x19ba502c5630995) (w 0x14bc2c64a078c9a 0x282e31384a49413 0x165237ac6f504f1 0x277a506c1f10ad2)) (q (w 0xba430d49df8a66 0x25342614a0f8bd2 0x284e28781a29423 0x25f6460885112f9) (w 0xca250ac6bf0771 0x1f12388c6a70e22 0x285e32b899f933e 0x195c19289570f7d))) (q (q (w 0x224a50cc647073e 0x200a50dc8090682 0x223250ec801066a 0x287650e833b0682) (w 0xee250fc39f0649 0x28541924a218e4e 0x26443e04a23873e 0x5e2513c3b9144b)) (q (w 0x13d42ba4a29821e 0x143c50b83029457 0x189c1824a2d86f6 0x10744c987a4945f) (w 0x1d9c4ed4a318bee 0x1c6434f86a30fa2 0xe7c2a683250e2a 0x28ce3dc876293b7)))))) (q (q (q (q (q (w 0x26ec2608a358fa2 0x15344ed86210c4e 0x1cee3dc873a93b7 0x1ee438a4a378f02) (w 0x19bc19287158fa2 0x28ee3db86909473 0xa3251ec0090de2 0x1d1251fc381070e)) (q (w 0x28ee20e80091476 0x290634e87c10cad 0x161c521c95f0cad 0x291e1778302948b) (w 0x15342604a4986e2 0x26fe1cf89be9497 0x29360c2852709ed 0xc92527c39f0779))) (q (q (w 0xe2c1464a5185de 0x29560dd8a538706 0xeca52bc9970cdd 0xece0e781c906be) (w 0x9ca34cc69b0d31 0xcfc11085a90c1e 0x29664d6857c8d37 0x1c643b3c7870ecd)) (q (w 0x2976084831294b7 0x160432b83b5128d 0x1a7c3be87bf0fa2 0x13043af87630d4e) (w 0x1a9e28386470922 0x128a52fc39f14a1 0x161a530c50901f2 0x1efc32b495f92be)))) (q (q (q (w 0x29964d783b894c7 0x26ac2c04a678b02 0x29a61b889529357 0x1302535c3710609) (w 0x289c32b4a6d8922 0x29c64da83b894df 0x290c2c04a73860a 0x186415086109487)) (q (w 0x29d64ca85808543 0xa8630882a10bd9 0xefc53bca250ca9 0x296c1944a7986e2) (w 0x1004230861894f7 0xb4c1df4a7d879a 0x2a060f581ca94ff 0x1282366c6a50d99))) (q (q (w 0x3b44114a8387aa 0x2a1e27687c4950b 0x17541e786530952 0x128a544c5a90b56) (w 0x1d6c545c6570c3e 0x1c3434f86a30f8a 0x1a4400446a38e16 0x1d5c25146918d26)) (q (w 0xc143e286270d3e 0x292a349c6a30cae 0x1c2e24884a3131e 0x1a4a3abc94302c5) (w 0x110c2f6475b86e2 0x72a4a1c6130c32 0x15343534a8d8306 0x1d6e079875a8d4f))))) (q (q (q (q (w 0x1c6a547c4390ca5 0x28dc20b471b8d4a 0x90c1464a378b0e 0x271607989c49523) (w 0x9e2352c6a50e1d 0x1754329470f947a 0x2a4e23e8a36947b 0xc1254ac3cf0b55)) (q (w 0x2a5e31086a38d46 0x1d6e3ad837101e6 0x1bc413c4a998a0e 0x2a6e54384a28de3) (w 0xa323a2c7450839 0x24ca54ec38506fe 0x11f43fb4a9f8cf6 0x2a8e30f86569543))) (q (q (w 0x1a743aa87c10942 0x19ec3408938954b 0x2aa60c284f6954f 0x17842d44aab8ada) (w 0x1c243e186c4955b 0x2ac60f580c8955f 0x1cf2559c2a30625 0x1b26364873d8f5a)) (q (w 0xef2542c0f31509 0x60c1b04ab58e56 0x1d403987dc956f 0x2aee310866e9573) (w 0x2566195895902c1 0x2255ec9a30d89 0x1c1a345c68d0d16 0x1d40b1468d92aa)))) (q (q (q (w 0x258c4b384c4957f 0x1602560c491025e 0x75c2c04ac38a12 0x29ee53d84c4958b) (w 0x572563c12f05de 0x582564c4a3157a 0x1ee43634acb8256 0x574566c72b0d8f)) (q (w 0x29d45254acf877a 0x12445254ad18a9a 0x1d564c8875495a7 0x58a200c3cd0801) (w 0x1f343af499180de 0x36c27c84b48ebf 0x2540f581ba8f9b 0x1a7c3e889ba95ab))) (q (q (w 0xf942d5469f8ec6 0x2b5e31384c48ec7 0x58256cc07502c1 0x29ba56dc3bf159a) (w 0x195256ec647073e 0x3bc0b14adf86e2 0x2b8e50a8a5095c3 0x312572c181036d)) (q (w 0x188432b4ae7812a 0x1f04575c30515d3 0x1b3a34ec69d0e12 0xdc457146cf8f76) (w 0x1b2c4f783048e13 0x16124f7c15d0f83 0x2bb62638ae3932a 0x12ea577c2eb0189))))))) (q (q (q (q (q (q (w 0x170c4184af187ca 0x2bd62e188f695e7 0x2bde43d854d1115 0x42c57cc18101b1) (w 0x1f1c3868aea95f7 0x3e4284870a95d7 0x2bfe03f80c295fb 0x20e2580c68111e1)) (q (w 0x31a581c50903d2 0x1a0430c4b05810a 0x2c260c281b6960f 0x1a8a585c3430c89) (w 0xc0a351c37b01f2 0x1e142c34a7194e2 0xefc397878708fa 0x264c3bb4b0d85ba))) (q (q (w 0x23c57f4993883a 0xe3e1ae838e95ff 0x722587c1b5053e 0x1cbc1df4b118302) (w 0x1e162c387850f0e 0x1312589c2dd077d 0xcb61968a5b94b6 0x2c1258ac2a30725)) (q (w 0x9fc1ca4b0585da 0x191c4dd427f8722 0xc121cac54d0723 0x16a448e4b179342) (w 0x16ac22385a89633 0x2c76296883a9637 0x2b0258fc4610b1d 0x2442590c0ed03aa)))) (q (q (q (w 0x2a1c2504b238d0e 0xddc0ea83be964b 0x1a8e28986a2964f 0x2ca61bd85130d25) (w 0x2cae4bb8a870cad 0x2cb61bd80f90a26 0x2cbe076851312ed 0x128a598c0a9018d)) (q (w 0x2a6c32b4b338a26 0x17cc4e94a9b8a26 0x15c0bb4b358be2 0x25dc4c784c4966f) (w 0xc5259cc49107e6 0x2cee08a8179006e 0x25c23e5c98d0f95 0x1e5a4b8c891113e))) (q (q (w 0x12042ca47978f5a 0x12042af8594931b 0x2cfe2988596967b 0x1e4a5a0c9f1094d) (w 0xd40b947938f5a 0x1a1c3224b4382ee 0xc4c1ad8b14968b 0x44418c4b15862a)) (q (w 0xd401b8318968f 0x2d2e0c181b69693 0x27925a6c5e10cc1 0x46425b49e5858e) (w 0x1a6634c8008969f 0xe4a5a8c0a9039d 0x8a418a4b53850a 0x2d5e4fc867096ab))))) (q (q (q (q (w 0x1cc2559cab30629 0x123406447318e66 0x2d6e01d81ba96b3 0x195a5aec2dd0fe5) (w 0x2ac2374b5f8c8e 0x1e563dc879496c3 0x16423dcc52b0969 0x3e45994b638a8a)) (q (w 0x2d9e01c84b696cb 0x5ca5b4c11702f2 0x191c3364b6b8286 0x24941bb883296db) (w 0x2dc639883bc96df 0xee01d82a50459 0xea152c46d12c1 0x81c128403b840a))) (q (q (w 0x936103824c84a3 0xffa305c5d30c15 0xf3420143ff879a 0xf9e1e583e68807) (w 0xfaa1f4c3cb07d1 0x81c12943eb8796 0x93e103824e84a7 0x17b21e6c3cd0809)) (q (w 0x81411644058ba2 0x8ae102822a845b 0x2792117c205045d 0x17242ef45ed840a) (w 0x17762e485dc8bbf 0xbe211ec1ff0479 0xf0c1ee42f98402 0x17de2e585f687bb)))) (q (q (q (w 0x85a2cdc5cd0b35 0x7f410a421783fa 0x25860fa8afe842b 0x25924f2c0f91651) (w 0x172c59a49658856 0xe9e17783a695ff 0x2234bc6970011 0x1a54004468f8d1e)) (q (w 0xc635080308013 0x9e2029c6a900a5 0x1bbc13c46958dda 0x9e637982788d43) (w 0xbe2161c6f90585 0x1c741ac42f98e0a 0xd6638f83588d53 0x1072376c7410839))) (q (q (w 0x1d1c20e46ef8e86 0x1be63a4841c8de7 0x10f220ec74b0839 0x1d3c22f443d8e9a) (w 0x1c163b584ee88bf 0x166a277c76d09dd 0x1e3c2cd471d8f1a 0x166e3c5859a8e3f)) (q (w 0x18a23a0c7b10c51 0x1ecc31447438f6a 0x1aa63e186a88c53 0x1c1221ec7c30879) (w 0x1f0c3a047058f86 0x1ace3d686b28e83 0xb0a029c7ad00a5 0x1eb422f42c38f5a)))))) (q (q (q (q (q (w 0x1b2e3c386ca88bf 0x13ba018c7870061 0x1ccc36d44ef8f0e 0x1ad639986b48db7) (w 0x1a52391c7bb0e45 0x1eec37646958f76 0x1a3e3de868e8ddb 0x1bba350c7bd0d41)) (q (w 0x1ef42cd46ef8f7a 0x1ae63db86b88b37 0x1b9a370c7b70dc1 0x1edc38e46e78f6e) (w 0x263d380088e3b 0x1bca13cc7a704f1 0x1dec35646f38f4e 0x1af63bd86bc8d5b))) (q (q (w 0x1dca369c77b0da5 0x1dec3bc47338ef6 0x1a5e3bd86968e8f 0x1baa37cc77b0df1) (w 0x1c9438146eb8e4a 0x109e213801c8e07 0x721e5c3cb0039 0x108400e43c18782)) (q (w 0x10ae215801c8843 0x72392c8770039 0x230400e4749919a 0x1d3646e801c8e97) (w 0x723a7c8e10039 0x22a400e476b918a 0x1dce468801c8edb 0x723bcc8070039)))) (q (q (q (w 0x224400e477b9192 0x1e2e3f2801c8f0f 0x10b200ec8290039 0x2134216401b8036) (w 0x46008842c8f1b 0x1e3200bc0170859 0x212c1e0442d90c6 0x1c7e101871e8783)) (q (w 0x1c722cdc2030b35 0x20fc39242038406 0x1c9642e87488e3b 0x1d323a4c8510e95) (w 0x21bc3a7474b90d6 0x1d3e42a876a8e9b 0x1dca3b5c8470ed9 0x1ff43bc476d90c2))) (q (q (w 0x1de642c877a8ee7 0x1e2a3bdc8430f0d 0x207c00e47878fb6 0x1e2e2118964803b) (w 0x1c3e17982f10e1d 0xc5455980370459 0x5c00d88d8845b 0xc9a3c6c92b0022)) (q (w 0x1e9e3ea878f8e36 0xc523d6c5e10cbd 0xaac33147b18442 0x1ed61f9889a8f67) (w 0xf4c04584790879 0xc52045c5d70a2a 0xddc41143d3843e 0x12042c6443d86e2))))) (q (q (q (q (w 0x51c09e871c8f6f 0x1ef64b689488f77 0x26ea3e1c9fb0605 0xfc18847db8c9e) (w 0x12542498a3a807f 0x201e07684a88fcb 0x58c40fcabd0951 0x211e28480ed1053)) (q (w 0x279c4d18a0b0609 0x1a4e54b8692909b 0x281a431c1270d21 0x3440be48778a92) (w 0x22a607481629123 0x4e600486c10271 0x362460c56b1499 0x5360848181029a))) (q (q (w 0x21dc462c9970b01 0xc9a464c4fb0a92 0x234609388cd85ee 0x13ec46ec5490b01) (w 0x25e44a684a291c3 0x16043bf877d1346 0x27ee313832692cb 0xdf61be82790e41)) (q (w 0x237235dc0090d75 0x4841e0472189fe 0x47c25a48dd821a 0x15bc2b5878c940f) (w 0x282e06e86968ad7 0xca251dc6210649 0x5c3a64a4d846a 0x218a54bc9330022)))) (q (q (q (w 0x25e44b548638256 0x1e243be871b12d7 0x2cd628385869653 0x17242e786551259) (w 0x2dd62e7865296e7 0x20da5bbc64b0cad 0xadc3364b7986ee 0xf0c2504b7b856a)) (q (w 0x1e742ef4b7d878e 0x2dea2efc5c90dda 0x28ee15a82b31476 0x1d425bfc6950df5) (w 0xb2c51f47518dda 0x10725c0c2070ba6 0xacc19547038e06 0x17245ba4b83856a))) (q (q (w 0x2e16149865896eb 0x4025bbc36916ed 0x3c40b141018d76 0xf643f246bb80da) (w 0x1f965be84a30952 0x1d1237fc6910dfd 0x172c3354b8788e6 0x193c3374b898b9e)) (q (w 0xd8c1dc4b8b8736 0x161422b866a971b 0xe6c1dc4b8f8a9e 0x2e4e06581009723) (w 0x2b2a5cac0430795 0xa5c5c24acb80ce 0x2e5e365815c970b 0x19b25cac2051729)))))))) (q (q (q (q (q (q (q (w 0x11142a04b998c9e 0x17a43304b9b896e 0x3125cfc387173b 0x198a5d0c0ab090a) (w 0x1e842ee4ba38cee 0x1eac2fb4ba58df2 0x2e461b48b908f57 0x2e9e16a82d90de9)) (q (w 0x1d3a5cfc677173d 0x23f400d8011002e 0x1c9c4bc866e9753 0x2eb62e189189757) (w 0xee25d7c7310771 0x1f543374bab9756 0x2e2e5c589d29763 0xee25d9c4930941))) (q (q (w 0x6725dac6c70e56 0x2b340b1419d886a 0x2ee64bc8670976f 0x1e325abcb570779) (w 0x25aa5ddc53b0a4e 0xef4393896b92ae 0x2efe1d286f4977b 0x12d425b844507d1)) (q (w 0x15040f580c29783 0x2f0e21480ab090a 0x251a513ca2716bd 0x170c45848c5918a) (w 0x2f1e3178bac978b 0x29ba5e4c6471485 0xee2537c50f06ee 0x152437c4a7794ee)))) (q (q (q (w 0x15243a24bcb8a9e 0x6c54b4bcd8a9e 0x2ee43be4a979266 0x2f3e3d787529773) (w 0x19c25e8c4cf0969 0x26bc2c04bd38faa 0x2f5e33a866097ab 0x161a5ecc5070b01)) (q (w 0x143c2c04bdb88f6 0x58c4a0858497bb 0x47c090801c9283 0x2f8617280c497bf) (w 0x2f8e3938957064d 0x2f7a5f2c3b90c42 0xe7c4b54bdf821a 0x2ad25f4c6c317cf))) (q (q (w 0xe7c5de4ab58d8e 0x2fae4d284a2977b 0xfc1894bed8b02 0x2fbe323866a807f) (w 0x197a5f8c0970375 0x3125f9c5e70a6a 0xc4a5fac2e50152 0x2bd25fbc11f153a)) (q (w 0x29c0604af5978e 0x2fe65be88be978f 0x105a5fdc44707d1 0xf644a54bfd87da) (w 0x252e4ae89a30bae 0xc925bfcb7f05bd 0xca25ffc39d0472 0x1a5c4318c018476))))) (q (q (q (q (w 0x312601c6f50de2 0xefa602c0c70066 0x8c41384c0785b6 0xf6c07884a89813) (w 0x30363ce85dc9817 0x784607c47d0b09 0x31c019809e9823 0x7745614033818a)) (q (w 0x2b0e0888312813f 0x72c0e482cd0165 0x304e214855d0167 0x1c7260ac7410f9d) (w 0x197a60bc13b0282 0x1f4c3364c198d0a 0x187c2614c1b8ece 0x16044ca84c2983b))) (q (q (w 0x191c52087ce932b 0x143c1bd89471483 0x308630f8a42983f 0x1eea611c07f02f1) (w 0x19ec32247bb80fe 0x50403f871c984b 0x5040bb4c278276 0x5e2614c07903de)) (q (w 0x2652615c17300aa 0x1962616ca430c3e 0x254064495f92be 0x30c64d18a60985f) (w 0x89e2f282270b51 0x30ce49d898f1505 0x222c61ac3f30d4d 0x18b43158881186f)))) (q (q (q (w 0x43c03f816e9873 0x52c0a7871c9877 0x201e1ea8806987b 0x12d252bca570b01) (w 0x14ac3334c3f899a 0x310e08d8b549883 0x2652622c29f0181 0x13f42a38c47892e)) (q (w 0x2e165c283be9893 0x4bc2624c4b86ea 0x58403987e2989b 0x31461778304989f) (w 0x12d25cbcb970e19 0x209a629c4b30082 0x75c4234c55830a 0x315e40f815c908f))) (q (q (w 0x161a514c0831451 0x141c5be4c5983ae 0x343d883e898b7 0x31560758c5498bb) (w 0x57262fc0eb02b9 0x1d443a4c6183c6 0x105a631c33f02c2 0x74c03a859308e2)) (q (w 0xcfc3218c6310ea 0x164a321c3c3078a 0x1d420b84710d0e 0x1322632c3c3078a) (w 0x14242544c6792da 0x3541e04c6981da 0x15341cf896c98d7 0x19d4637c8df18db)))))) (q (q (q (q (q (w 0xf141e38c4d025e 0x31ce33d88de98e3 0x137425a8c5318d5 0x7c42c84c7589e6) (w 0x31e634088da98ef 0x31ee28481dd15a1 0x144c1bb8b2516bd 0xf1c0c28827164b)) (q (w 0xf146264c7d8786 0x137c63b4c7f878e 0x1a0c63f880518ef 0x32061e28ad3118e) (w 0x27a63bc68318ed 0x3b44b1409f8a9a 0x231c63b880503aa 0x2554366877d013e))) (q (q (w 0x6144138c810ed2 0x31f446d84f309ea 0xc5462e8b9498fb 0x21d446e833f0972) (w 0xcac1778237111e 0x31343b4871b064e 0x22fc63a8805025e 0xf1c1e2839f18fa)) (q (w 0x2df262ec4f30846 0x31744674b7d8a26 0x230c315862d11be 0xc1262ec8a70c5e) (w 0x18043394c7593e2 0x31ae08b8c6a98fb 0x262a640c9551495 0x31344614c8389b6)))) (q (q (q (w 0x321e0f9858e990b 0x1a14644c48d0b25 0xe7c3d78a209917 0x74c33f88df0c8e) (w 0xf241e3858f0b1a 0x235a646c37105de 0x2a452a4c5d98ba 0x295646a884b011e)) (q (w 0x298a058c0b1039d 0xf1c17783710f5e 0x157c58f4a638792 0xf1c1e284c4963f) (w 0x17fc2b28672991f 0x6c00883c09923 0x110464ac4811927 0x19fc5064c9791aa))) (q (q (w 0x2d065a083049933 0xc1264dc37716bd 0x6044134c9d81f2 0x32562438c94993f) (w 0x19ca058c5670161 0x1992650c5ff0ae6 0x4741e04ca38a72 0x1e3c3b44ca581aa)) (q (w 0x292c2a6896c8f1f 0x329e1e383c5025e 0x329c654c62f1185 0x32ae31588df073e) (w 0x1364656c52b18a5 0x170c43a4caf8782 0x32ce0bc83431963 0xf9401c88cb03d2))))) (q (q (q (q (w 0x137408b85390976 0x21d41a18174996b 0x255c19385c3024a 0xbbc1b783b90e4e) (w 0x2e544658317111e 0xf0408b83e50072 0x4946334cb789ba 0x12da633c3c7078a)) (q (w 0xd7446f839f196e 0x209c0c7862b03ba 0x201408b84dd196a 0xf0465788c71956) (w 0x129c3aa83b89957 0xf0c1e380f906de 0x21d403a88468eab 0xfc1a0833f100a))) (q (q (w 0x237c1cf8755111e 0x18ac28481dd06ba 0x1d561e18827031e 0x21d4653822915e9) (w 0x46c19f8805062e 0xe7c1c4803f0682 0x8f42de8216994f 0x3cc4e2882904b2)) (q (w 0x1b0437286e1026e 0x28ec13c86a10de2 0x2944193864f06da 0x25e43d783b9077a) (w 0x1d4c398871b0d4a 0xf1456884a10eba 0x44698849078e 0xf241e18007000a)))) (q (q (q (w 0x2b4a000c2ef073e 0x1284461875312aa 0xf0c1e383c509ae 0x230c2a68c66800b) (w 0x1fc0028171028a 0x79440287e3021e 0x223c00081d303c6 0x63aa839f194e)) (q (w 0x4003c62b11bd 0x17543c885a28003 0x31c463f86670ec2 0x21d440288cb15ea) (w 0xcfc1a082090452 0xe2401f811b062e 0x21d213cc3c90786 0x8c412c82d304da))) (q (q (w 0x237c1cf8a5f077a 0x18c1b186630cea 0x1b34352816312a6 0x1d7410487310e36) (w 0x78c07984a513e6 0x235a12cc3c3078e 0xee23c8c6630d02 0x1c1cf8ad30ebe)) (q (w 0x22fc1e2862f1186 0x230c26b81708ebf 0x25544b58ad3024a 0xf141cf83b70e4e) (w 0x295406082d3000e 0x7942bc87e300fe 0xd8c0d481a50ebe 0x964402810f0f22))))))) (q (q (q (q (q (q (w 0x427c8279111e 0x32ac45f83c10eaa 0x64538c5d11ae 0x165c2b384430021) (w 0x1a0c26f8c77034b 0x3cc4ff895284b3 0x4213cc3c3078e 0x31dc2cb8567090e)) (q (w 0x223c13c880509be 0x63c0f685330712 0x1a0c46a836306ba 0x6960d2859084f3) (w 0x223c06d8b5b062d 0x268c19382ef094a 0x31fc3b487610e36 0x69426988c3025e))) (q (q (w 0xe7c0f68259100a 0x14cc4de866711be 0x1a0c1e183c711aa 0x3b462b41a584f2) (w 0x230c402812f03aa 0x9661e184d309be 0x9642b38c970b29 0x1cc414444389f2)) (q (w 0x7cc40287e301da 0x4422181d303e2 0x209c33184f90a5e 0x231c3418279034a) (w 0x235465588bf0002 0x235c62e88a70786 0x1a0c4ef40018782 0xf140398a92834b)))) (q (q (q (w 0x120c2ca42798786 0x1d5634086628887 0x2f5c0ee8ad111bd 0x14ec22588c7104e) (w 0xf1c1e284f90a5e 0xd04189444b8eaa 0x1e461cf80068ebf 0xf1c1e28ad1000d)) (q (w 0x26f60ee8c9e92d7 0x110a4ffc4f912d6 0x74c0ec87e30ace 0x29560768ac08887) (w 0x1b5e18286d7033d 0x223c177836f01f2 0x110c52a88050ebe 0x14cc2958827117e))) (q (q (w 0x13e44ff88c70d06 0x1d5406a817b078a 0x1d7c63188048887 0xc9c177888f0626) (w 0x223a4ffc6cd0e36 0x13743af88bf14c2 0x268c4ff812f100a 0x231c1e387690ec2)) (q (w 0x14fc331475f904e 0x201446f84dd0cea 0x6043af8c4d1496 0xf1c1e288c7137a) (w 0x112c00d84430f22 0x209a29fc8d501aa 0x22fc27c853304b2 0x14fc34184d90cc6))))) (q (q (q (q (w 0x230c225801b0886 0x5ba12cc8d50c5e 0x2b42221c1ef010a 0x25aa225c3c7078a) (w 0x231c45f89bd0a12 0x60441384df09ba 0x19d6284844a8a7f 0x22fc25a84f90895)) (q (w 0x231c31588df0cea 0x14fc0b981d303e2 0x60441380d701aa 0x13e44de844a81af) (w 0x13743dc84b5118e 0x13e4253444b81aa 0x1a0c386865f13fa 0x2bf407c88c7060a))) (q (q (w 0xf1c1e2844b117e 0x223c17783630786 0x3e45a0444b8682 0x1a29fc3c3078e) (w 0xd041c682ab0896 0xd740c0882701ae 0x31a206bc2591952 0x209a1c6c7291346)) (q (w 0x1e441dc444b9642 0x1da40ea83630e62 0xf1c1e28827189a 0x19d631788c30302) (w 0x20123afc4d90f71 0x412c80d70cea 0x646b8c5d114e 0xbbc1bd80eb0dad)))) (q (q (q (w 0x96622284b681af 0x19d65e884cf1735 0x9c212cc2590969 0x318c03a887514fe) (w 0x12d23c8c16100c6 0x8c43c8496b9736 0x1da409786cd0e62 0x230c1e283c7189a)) (q (w 0x35c44788dd0cea 0x75c46d850f02f6 0x29ea3c8c827118e 0x2574097879115d2) (w 0xf141e38c4d0ec2 0x223c46e86751186 0x231c28781d701ae 0xddc0bd88db104e))) (q (q (w 0x185206bc82711b6 0x13744b546758bfa 0x35e06b880518d6 0xf9401c8cb31195) (w 0x137425a84b7034e 0x1e461e08ca511ae 0x1a943e48b5f000d 0x32246ec3710606)) (q (w 0x1f8c2c3847105da 0x2dfa4b5c1e304f2 0xee41df8b77073a 0x1e243bf873112ba) (w 0x95446e821112d6 0xbec1778371068a 0x9e445388d31092 0x32c213cc80503c6)))))) (q (q (q (q (q (w 0x6ac13c888f067e 0xf944658039034e 0x1e4446d84b509f2 0x406b8ca5096e) (w 0xf0446b88a718ba 0xb4c1394279918e 0x25ac3c48731077e 0xdc446e820f10ea)) (q (w 0x9e418c888f05de 0xf9401c8b951196 0x13e40d681ab034e 0xf0465284b5096e) (w 0x1e4440281e311b6 0x317446b800101ae 0x9b20d5c8c7114e 0xefc118820905a6))) (q (q (w 0xbbc1b88ac70606 0x58403186a50e62 0xf1c62687690d9a 0x2a7213cc12f078a) (w 0x25141378273058a 0x23544258c63043e 0x237413c888e91bb 0x584031807510ea)) (q (w 0x31343b486cd03c6 0x6ac26788c3025e 0xf141e08791100a 0x35c46388db078e) (w 0x229c62e88d70002 0x317445380d70302 0x318a06bc00111ae 0x18bc46b41ab83c6)))) (q (q (q (w 0x23765f183b88f23 0x1e44461494586e2 0x25ae2de88ca8f23 0x1a4dec2dd0779) (w 0x255446b83c515a6 0x236c4638c5b0ea6 0x1e4406b88bf0002 0x1e4646a8c9481af)) (q (w 0x27fe3b387d30721 0x298c27c87911919 0x191c26f8341111e 0x191c60a839094ff) (w 0xf1c2a2856911be 0x1a549c2ef0792 0xd044478a9314fe 0x2a4e26f8b4494ff))) (q (q (w 0x446d80d714fe 0x29fe4538c5d11ae 0x13e4413837715b9 0x16542c681d3034e) (w 0xe7c33641a78d0e 0x132609784c8958f 0x1f4451985631186 0x236c1e383c50722)) (q (w 0xf142698c8495d3 0xf142644af5878e 0x158c46144c9878e 0x27fc2648ca895fb) (w 0xbbc31449ff8a8a 0x18a632383c9078e 0x230c27c812f0c85 0x190e26984d917f2))))) (q (q (q (q (w 0x190c0d3c791034d 0x268c3b486cd13fe 0x223c3b2873d0ec2 0x21d2321c7670c52) (w 0xc541e08c65043e 0x209c06d818103da 0x2fe45be84a509f2 0x190c5a284d9117e)) (q (w 0x1d844d183c3078e 0x18a444787650e7a 0x12ea1e0c9ff0ece 0x27fc0d346298a52) (w 0x446d83c115ea 0x35c53f880518ba 0x235c00388d7114e 0x35e0f985948003))) (q (q (w 0x5440d3c3fb0995 0xfee52f888e8783 0x1642321c22112d5 0xe4463c496b83ee) (w 0x292c2a687670fa6 0x16424ffc3c7078a 0xe7c1934a7f83da 0x1292590c2ef15eb)) (q (w 0x2d061e183c701e6 0x230c4ffc9ff18e5 0x36c321831496b7 0xcfc1e183c7094a) (w 0x2d0444785c110ea 0x22fc63f87611346 0x190e26f880509b2 0xc343dc4b41918e)))) (q (q (q (w 0x2e6e29586450cc6 0xd040d2844b1009 0x1632225c3c50c8a 0x179c1f44bd18ace) (w 0x121c00b4bd78bc2 0x16442cb84f508c6 0xd0c03e898489eb 0x1704402812510ea)) (q (w 0x1d4c4aa8c7f191e 0x2d04463849b17f2 0x7c40a081ce98af 0x318e039816098bb) (w 0x313e0e981f3189d 0x31343b486cd131a 0x4bc2b383c7078a 0x2bc1af8c5d100a))) (q (q (w 0x14b400b818f0ace 0x13cc62b88bf0a52 0x2d0400988d509f2 0x13d262bc8c70d0e) (w 0x31343b486cd189e 0xf1c46a83c5025e 0x20140f884f4989f 0x1a1c62b88d5189e)) (q (w 0x230c4678b41118e 0x112c5cd88be89eb 0x18bc27a80008897 0x276a27ac62d114e) (w 0x292c0034b41846e 0x582003c3c7078a 0xd0c40281e3025e 0x17bc2dc823104e2))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c176807b0c32 0xf14238841508fa 0x1e5c3b486cd0792 0x9e25cdc0070eca) (w 0xd0c447880503c6 0x236c1188271067e 0x186c2f785e10b72 0x9e61e483c50c32)) (q (w 0x79431589f511bd 0xfea4fac2ed0fc6 0x9cc46f82310442 0x232c1a1862b04e2) (w 0x6ac4e843fb8b7a 0x5c6308c55111e 0x1cc3f1848b090a 0x9e41fd8805025e))) (q (q (w 0x2e6c20b806313ea 0x1e5c3be85bd1196 0x255438d86cd0e7a 0x21d400387690eca) (w 0xf0c46a83c50b82 0x229c31788c30002 0x27fc27a862d119e 0x229c31788c309ea)) (q (w 0x1e25585a68003 0x6ae268811313c5 0x1d0213cc1130969 0x7541dc43fb85de) (w 0x235a39ec37709eb 0x5c3c840018002 0x1f8e34287ac8f23 0x209a4e8c1f10b2d)))) (q (q (q (w 0x5c64949f583da 0x120446a87909737 0x2e6e46a8b9a8f23 0x5720a4c149034d) (w 0x31d425241a783aa 0x31562ad84f6989f 0x159c5cdc55d1735 0x298e3238a6298af)) (q (w 0x165262ec43f0965 0x2df2632c68703e2 0x18bc46184c1131e 0x14c445f88db104e) (w 0xf1c1e285290a5e 0x27424c7cc650a8a 0x2fe24c7c98f0d0e 0x27d24e8c4f90a52))) (q (q (w 0x2df60e983c514aa 0x5745fcc0db04b1 0x165c0e98b7d117e 0x1d8436689a313a2) (w 0x2014264812f0ed2 0x13262a28afd131e 0x19f43418ae911bd 0x263c40285450992)) (q (w 0x14c40f6858e8993 0x274634388d68cfb 0x32a2574c5c1119d 0x129c3a9895518fe) (w 0x14c445f882701da 0x27442c684f90a52 0xf1c4c788050992 0x129e46b88a70786))))) (q (q (q (q (w 0x35a264c12f1641 0xddc4fa40d78ad2 0x230c22588db15ba 0x74c315862f11be) (w 0x236c53188de8897 0x263e27c852b0c56 0x22fc0798ac11951 0x235c1e28805131e)) (q (w 0x2746453888f03a6 0x263c1b7853f117d 0x235c4e881f7104e 0x229c44782ef09f2) (w 0x16342ca84f90896 0x229c46b84a718ae 0x2ba2225c8d70d0e 0x2e6a253c8d70c5a))) (q (q (w 0x191c4f2453f88c6 0x236c45f8827111e 0x147c28e8521067e 0x43c884f70c8a) (w 0x237c25388750896 0x235c34388d70c56 0x112c243844b0a7e 0x190c31688ce8003)) (q (w 0x445384d31186 0xdc432c400191ae 0x129e1b883028897 0x19c229fc71b17a5) (w 0x18bc5ad46439332 0x1e4600088c7114e 0x18b446f8b41119d 0x231c45383c50c56)))) (q (q (q (w 0x19141a188750002 0x123c8cca90f22 0x16f446587ad09f2 0x1d844d18c5b11b6) (w 0x18b446f88cf1496 0x230c45f89ff0c56 0xf143c884d709ba 0x446388a7078e)) (q (w 0x31fc3158c6e800b 0x229c0978001118e 0x322000c005100a 0x57a002c48b012e) (w 0x465443c7957a 0x234c4248b7e8003 0x600088d68f23 0x184a402c2090b5d))) (q (q (w 0x7741dc48278c06 0x229e2ff86189093 0x5ca45fc6770cbd 0x1a144e748cf83ee) (w 0x22fe2f088be91a7 0x263e46b86310001 0xc524e7c52b0965 0x7c40b949d18232)) (q (w 0x884082831493cb 0x27fe0fb816e93eb 0x16aa531c3310f61 0xdc41dc44af895e) (w 0x2bf6079896295d3 0x2a745adc3ab156d 0x2df617582e5051a 0x2dfe08281150e91)))))) (q (q (q (q (q (w 0x288c50c85791471 0x184a2bcc39f0c8e 0x199c52985fd05c6 0x90c17182709737) (w 0x10ec275841c97a7 0x316e021822a98af 0xa8e2d485a70546 0x1992632c6810f59)) (q (w 0x3ec34c4c6794a6 0x141c5524c6981ce 0x5c00d8772954b 0x362635c8150022) (w 0xd7c0c74c6f821a 0x4bc4b98326831f 0xa32638c95512ae 0x197c1558c7386b6))) (q (q (w 0x1a6462b4c758cc6 0x195c1828655005a 0x1c3c1824c778606 0x27860a089e08e1f) (w 0x12da0c7c18f0391 0x5ca63cc4dd020e 0xa6432c4c7f89c2 0x25744f383790606)) (q (w 0xe7c2a68a10990b 0x217c1f989da991b 0x7fc315862d10da 0x1d9c2488c4c93b7) (w 0x136438c87fb109e 0x215c50f83f309be 0x18b44ed886d10be 0x323e10081ff0c56)))) (q (q (q (w 0x129e0fe8201094d 0x290a649c62f10a5 0x57264ac50f06ee 0x13745a74bb5976a) (w 0x325e09083d2969f 0x8fc64fc3ad065d 0x329e3188864994b 0x32a624681fb018d)) (q (w 0x214a655c2211559 0x32be3178645191e 0x20f42e0862d10bd 0x4bc1944cb1867e) (w 0xd2e12a834a9967 0x32d61cf87150cd9 0x2a2265bc44707cd 0x1a1c6574cb981b6))) (q (q (w 0x32be6588ca7108a 0x32c610081ff1965 0x215c65389db1089 0x214e3178853195e) (w 0x219242bc50712ed 0x11f42c3485390a6 0x21044f384a693b7 0x18c442244a790a6)) (q (w 0x211452f886c994f 0x1c4c43286310c56 0x214c42081ff094e 0x32be26f8644894f) (w 0x7f44e289a11961 0x21b24e2c8531082 0x21040ff8a5f0c66 0x2d3442d4cb190a6))))) (q (q (q (q (w 0xd8c33184f91506 0x1c4c4f389a30606 0x21040fe82011962 0x12442e0885f10a6) (w 0xd0c41e84a710d2 0x1fee4e287fb10ca 0x21943fd8c8f0c89 0x21943408865194e)) (q (w 0x20723fdc4a710d2 0xd8c1b786630a72 0x287c38989e70606 0x18c4315884510da) (w 0x21040fe820103fe 0x21a43fd884f10a6 0x129c4348681094e 0x7fe29c866283fb))) (q (q (w 0x165a100c18901b1 0x10c428d44a788c6 0x7f60fe88648ff7 0x2e3c229861f1495) (w 0x15142388584903b 0x21064f884a2907b 0x182a0fec1fd1925 0x1196309861b08ca)) (q (w 0x186a422c04307cd 0x1ee2427c5e7090e 0x7f44324853899a 0x80e1e4820283fb) (w 0x166a38fc3c90e3d 0x4645bf43c98792 0xf4e19883d28b37 0x315a42dc44118b9)))) (q (q (q (w 0xcf44fa485f8b92 0x21a61a089d090cb 0x252a3c5c5230f15 0x774537486d8a22) (w 0x271620f8bc29297 0x274627d85050839 0x27d60fe80e91415 0x80a0ffc38903fd)) (q (w 0xb041a786f115fe 0x194c4a3866b0536 0x1d0438287d316ea 0x25243b0876712ba) (w 0x417b8131019a 0x3360fe84910636 0xa6c160834f0de1 0x2dd432989470cd6))) (q (q (w 0x1d843b3895d0fa6 0x1a2c1fa8133098a 0xc6c00086b70d72 0xd3c5df42c183fa) (w 0x2dd432989470536 0x1d843b3895d0fa6 0xa6c378470583fa 0x1f3c3df8b890ca6)) (q (w 0xd3c1d287410f5e 0x13ba505c1fd063e 0xbf420e80fd0326 0x1f4c4ae874116ea) (w 0x1c7c505866f0f9e 0x1c1426083ef07e6 0x4bc34886970d32 0xb0418d80010266))))))) (q (q (q (q (q (q (w 0x1a54606419383fa 0x251c14d834f074a 0x25743e98b750ca6 0x64c4a487610ece) (w 0xf5c1ea8491019a 0x1eba066c1fd07a2 0x4c418f86990e3e 0x130c4a383f507e6)) (q (w 0x44aa89790982 0x128a0c9c1fd0636 0x1efc3a98657019a 0x12441ea83d70326) (w 0xa6c37b87aa819b 0xfbc1f9834f074a 0x19ac5c486530cae 0x25e43e384c1128e))) (q (q (w 0x12843a989fd12aa 0x3360fe8491019a 0x32220c9c213060d 0x27c4184429b8cfe) (w 0x198427c83630946 0x7b40dd42c18cbe 0x111c333403b8076 0x57c4b38c4c85fb)) (q (w 0xc7e097807507e6 0x169c2d484451089 0x1312277c5e118ca 0x1c161f984990252) (w 0x1c7e0ae89671291 0x2cca3a0c12f1671 0x18843138657150e 0xb7c3c886fe92cf)))) (q (q (q (w 0x4bc0af46ff83fa 0x17a41c386668f23 0x29be09484c29417 0x2ce603e824504dd) (w 0x155e37787770aad 0xca23bbc3f30989 0x12825bfc13105ee 0x25744d18511151e)) (q (w 0x1a2c35b80fc951f 0xcf463f40fd83fa 0x2f0e08a8c22977f 0x4fe09f810502e5) (w 0x182606c3e90971 0xb3e167860307fe 0x1de21ffc24104d1 0x15e2611c1410276))) (q (q (w 0x16422bcc2ef06e2 0x4cc07e44a7894e 0x164a62bc12f0262 0x273a62ec4870a62) (w 0xdd432b4c89899a 0x301e0ef8c06991f 0xbbc5f1cbe3076d 0xaa46394c93873e)) (q (w 0x270c0da81b7059a 0x13c09b42cd8396 0x274a09bc327064a 0x31ce0fe85510aa6) (w 0x42653c731076d 0x1602658c4890906 0x2bfa659c5850862 0x7f43454aff83fa))))) (q (q (q (q (w 0x260fe80088d17 0x1a62347c1fd0d1d 0x7f4348469983fa 0x1a5e0fe86968d23) (w 0x1bda37ac1fd0de9 0x7f437846f783fa 0x1a560fe86948de3 0x1f92350c1fd0d41)) (q (w 0x7f409c47e583fa 0x2e2e0fe8b8a8273 0x2e9a4e9c1fd13a5 0x7f41be4ba783fa) (w 0x4060fe810086fb 0x218a5c9c1fd1725 0x7f4601486383fa 0x1c3e0fe870e9807))) (q (q (w 0x31a263bc1fd18ed 0x11cc4e941fd83fa 0x205c26888fe98d3 0x133c26e880a9977) (w 0x9141384cbb9976 0x18b44594cbd80fa 0x43c46c4cbf8c62 0x1ba411e4cc18206)) (q (w 0x1bcc3b84cc38d2e 0x1bd23b8c7fb0de7 0x3cc53947fb8d2e 0x331e23e87f4998b) (w 0x332625281fd0839 0x1b8a5d7cbaf0fa9 0x22f2665c2170d2e 0x15343384ccd8c56)))) (q (q (q (w 0x33463168926999f 0x4bc38f4cd38c56 0x335634c841c8e3f 0x31ae29d852718d5) (w 0xee41df8399174d 0x2f760ee8bdc99af 0x9aa17ec44505f9 0x1a8a66cc271006e)) (q (w 0x6ea66dcb2d0c42 0x2a42155c2ad0556 0x145a103c5bb040e 0x132a548c6ed0ede) (w 0x332a66ec6390806 0x332e1818305005a 0xc4209ac68f0269 0x32c07e4cdf8662))) (q (q (w 0x152c2a3874481fb 0x338e15b85f699c3 0x335264ec36f1939 0x4bc1934ce587a2) (w 0x21142d44ce785de 0x10962e884250b4e 0x332422c0590801 0x5e2066c6470a9a)) (q (w 0x2942069c17701a6 0x1b340af4ce9846e 0x33b608b817899d7 0x33be4978ca31069) (w 0x3132678c2090b51 0x169a679c3290c4e 0x5ba62dc5a918b6 0x4c42614cf5821e)))))) (q (q (q (q (q (w 0x17602e8b3699ef 0x2cde250802f18ad 0x15340f1812f1779 0x153463684c6977b) (w 0x33ee296859299f3 0x16a23f8c2ed0fe1 0xa2c14389171372 0x27ec62642878ba2)) (q (w 0x33f6316892a9373 0x33ba3f8c1df0fe1 0x17441b1836f06e2 0x33fe1ce89d299df) (w 0x24aa680c62b1255 0x16f41434d038c62 0x1da438d8ce7113e 0x340c45b839f189a))) (q (q (w 0x205447e849107e6 0x136426f84d311da 0x248468089331256 0x16f44904d0399fa) (w 0x109448b4d0599fa 0xdb437b44259a0a 0x253449d4d0586ca 0x1c9c683c95512f2)) (q (w 0x342e31888b69a13 0x137447e8815177a 0x340c4858425099e 0x3404499892b05a6) (w 0x133e4da83b6884b 0x2ef4485c6871215 0x26d6322862f11fa 0x64c6014d0385a6)))) (q (q (q (w 0x8e44ab89e71a1b 0x1ca41b2836d024e 0x33144ad89bf0e4e 0xb4c46a85c7077a) (w 0x3cc1778cfd1242 0x16a444f89170fe2 0x17446818263067e 0x4bc31788fc84c7)) (q (w 0xb4c44f8cef1926 0xcfc4da47f1916e 0xe7c13188ed0fe2 0x10941698631116e) (w 0x98e4958d011266 0xc4c32d81b10725 0x4644c5826502f2 0x1914145828110d2))) (q (q (w 0x154c63b41b18686 0x23542e386470722 0x1a0449745c785de 0x25e44f3895d0b8e) (w 0x1c9c39481310266 0x227c67783b71926 0x23f445b839f0362 0x1914169862f0c62)) (q (w 0x1a0432241b18686 0x205432dc3430b8f 0x1fc6212892b04c6 0x8ec2f881fd10bd) (w 0x26ec182865516be 0x279c4ae8a510cda 0x1c9c394895712f2 0x191c1cf82ef076e))))) (q (q (q (q (w 0x23543f8892f06e2 0x23b467e892105a6 0x18c445b89330362 0x34042128263102a) (w 0x4441c947f19256 0xa0446ac311062a 0x259c5e749178516 0x20d41bb8b330a26)) (q (w 0xe4a41ac0db0222 0x20d40bc831303d2 0x24bc323891704ca 0x1a04248828b0502) (w 0x1fc444f82870b32 0x6c4476862f11fa 0x98c40a83430c8a 0x24ac67e8921084a))) (q (q (w 0x24820d8cd011266 0x6c44428cfd0b82 0xda41ba89d28363 0x9960f183bc84c7) (w 0xa06081813b0885 0xa1e32485010ca5 0x17442e981b10c25 0x109650a8ce68517)) (q (w 0x31b44b987a70ce1 0x110e2a6812f073e 0xa2a3f8c6810515 0x13e452c48358cf6) (w 0x22dc1c884b50fa6 0x24bc26e86310232 0x6c43f8861508e2 0x23f42a685d10ba6)))) (q (q (q (w 0x174641a89330c5e 0x24bc2e88c3511d9 0x23f43f8862d1242 0x174641a89330c5e) (w 0x2214181820904d5 0x1f5411882370d4a 0x6c41c882ef0af2 0x23f42a68d0b06e2)) (q (w 0x24843f8892f0c5e 0x227c41a89330c5a 0x15e454f41b18ba2 0x22dc442889f046e) (w 0x6c419d83430682 0x24bc145862d1242 0x6c6145890b0fe2 0x33e44b985b71471))) (q (q (w 0xe7c221854d18da 0x23f448585d1825e 0x18c43178921116e 0x20d449986470c5a) (w 0x20543f8892f0516 0x44c2a041b18362 0xefa145c4b3096e 0x2edc1df45d397aa)) (q (w 0x25b44b987a68fe3 0x205609787a78722 0x2a1c5414835873e 0x227e4d08302910b) (w 0x100a45bc20f0605 0xf54252405b80b6 0x23f6093815c91db 0x19aa485c2f50649)))))))) (q (q (q (q (q (q (q (w 0x2132335c54f0be2 0x163a48bc0f307aa 0x24862968563099a 0xf54497c5011765) (w 0x26d634a879c9267 0x11fa4dfc697174d 0x52c57d447f8ea2 0x1a434786fc8ea3)) (q (w 0x194a50ac2df00de 0x8d43484a598a22 0x126434842358de2 0x4a40968698950f) (w 0x2bee28289d2953f 0x2b12599c1e315d1 0x14142c34ac58a1e 0x1340258cf29767))) (q (q (w 0x1a84372404d825e 0x2f561cb83b8979f 0x1bd25e7cbcf0479 0x2f2c61ac3a10736) (w 0x2a3e2488a8e98ef 0x2bc2662c0390975 0x1e44f04af1823a 0x33be148830293c3)) (q (w 0x33d25dfc111177d 0x13f46344cf38106 0x33d627c81b698d3 0x142c67cc4770b0d) (w 0x2f6e2858bda99fb 0x1bc2680c1330d21 0x95c5284d038732 0x45c0ba4257876e)))) (q (q (q (w 0x4dc00486c09a17 0x4de0f289bc8013 0x24aa360c0fb0d21 0x6541db41b18362) (w 0x24ae34289de832b 0x154c260845b17dd 0x26f624888ec88b7 0x19ca4efc5690535)) (q (w 0x17e42b483af0cfe 0x17662ec86548bf3 0x57a687c64b0ca9 0x124425284c50812) (w 0xbe634b82f88813 0x34461b682110611 0x27da2ecc3750bb1 0x343a689c1110666))) (q (q (w 0xfbc66a4d0f86d2 0x17343d74d1587ae 0x263c09a4d178b9e 0x18268cc051026b) (w 0xd3c3374d1b814e 0xfbc376466f8c9e 0x146621b85190ede 0x347628885010e89)) (q (w 0x29209ac0cb0269 0x188432942bf857e 0xf441fa8d149a3f 0x233609888cc9a2b) (w 0x6660cc81970771 0x250a146c1b10519 0x6c452949438362 0x2a760d88a9c94a7))))) (q (q (q (q (w 0x17b2150c1b10541 0x6c451f45ed8362 0x460d88010947f 0x6a00bc1b1002d) (w 0x6c45fb401b8362 0x31d60d88c7497ef 0x2df25cdc1b11735 0x6c46334b7d8362)) (q (w 0x32c60d88cb098cf 0x81a166c1b10599 0xbd43d741b18362 0x443bd42078c96) (w 0x34860a7832e8f5f 0x2a0a691c39d0de9 0x5c3b64d259346 0x1eba693c0110036))) (q (q (w 0xc523d7c01b002e 0x4940b94d29840a 0x4400d871c9a57 0x31f61d88c7c9a5b) (w 0xec41464d2f947e 0x2bc0c781ce9a63 0x23c022418f8282 0x34ce3108302808b)) (q (w 0xc0c6658291076d 0xd941b686f49a6b 0x34e61bb88209a6f 0x34ee40680f3112d) (w 0x1f62699cd330cad 0x17842d74d3d83be 0x1ba43bb823c9a7f 0xc9c1948697073a)))) (q (q (q (w 0x4cc1fa84c49a83 0x35161d886729a87 0x20026a3cd2f1699 0x2a1654287f901f2) (w 0x203a6a4c1ed0b25 0x20ba6a5c89901e6 0x20826a6c1e903e2 0x34bc5d14d4f83d2)) (q (w 0x2a40604d2f8cee 0x19603281609aa3 0x1de24eec14713b9 0xa326a9c103021e) (w 0xa326aac2e305d2 0x6ec0db80950306 0x1b7c10b4d5794a6 0x337e1108cde8dbf))) (q (q (w 0x35661d683a90519 0x28fc6aa86010c2d 0x197c33084410702 0x7a45df46018bce) (w 0x356e0c082cc977f 0x1fe4084811b0ee5 0xdb410883029abb 0x34b600b8d2c9abf)) (q (w 0x2d2e5298b4b0519 0x2dfc46682b90479 0x2a7c229841c8573 0x3c42c288e11966) (w 0x114e1e2854d02ae 0x5ba6b0c2451a41 0x356a6b1c07d0282 0xaf411e4d5b8276)))))) (q (q (q (q (q (w 0x33961eb8ce49acb 0x1a626b3c3f3120d 0x12946b4c0e101e2 0xf0e1e18ce49ad7) (w 0xc0a6adc0191ab5 0x12042c94d6d8532 0xa326b8c6851adf 0xeda6b9cd59151a)) (q (w 0xea42f64d7596f6 0x17b64ee8b39197a 0x19c24eec4fb1a29 0x339259cca511aca) (w 0x25e45634cbd8aa6 0x27960a189e499cb 0x35960a7814b11b1 0x35de41b80ed102d))) (q (q (w 0x35e60fb84df02e5 0x26b44a484530981 0x2faa229c4910ece 0x2fae248809f0a12) (w 0x2a6e32383771535 0x1fca6bdc2e319b1 0x50446c4d7d80e6 0x14843c64d7f8276)) (q (w 0x164462e84811b03 0xf1c2524d838b2a 0x120c244878c878f 0x2d6e5ad828c9b0b) (w 0x12442528abd12c5 0x276e0f289da9b0f 0x165a6c4c2e304e5 0x28fc4f54d8b891a)))) (q (q (q (w 0x159c2ae80a90f1a 0x322c342848d160a 0x159c3c649eb90ce 0x24ae49589349b1b) (w 0x2f4c6c7c5bd1245 0x17f453e81b09b23 0x364403e85bd1246 0x12f451f838105c6)) (q (w 0x159c6b8438190ce 0x282c1c0866294fb 0xffc46c4a0b8d0a 0x5bc0828115061e) (w 0x304e0c58c1287ff 0x2364609884f0f19 0xb8c1ff808300fa 0x1a140f88867147e))) (q (q (w 0x1a1453e8663126a 0xc421ffc1f1126a 0x18642dd838104be 0xfb449185fb141e) (w 0x1d4c4aa84c50eee 0x14bc3c684811506 0x12443428a0b0a3e 0x24d44f583fe84bf)) (q (w 0x180c30b438183e2 0xffe51f865d05c6 0x41408a818f11b1 0x27ae0ea8ac88cbb) (w 0x304e40b88371aee 0x25226b8c56d0f19 0x10226c8c54d18da 0xe245a34d938ece))))) (q (q (q (q (w 0x365616381ce968f 0x195a6cbc3f31581 0x5044c24885910a 0x141c066498580fa) (w 0x2d6e54e8b5a819b 0x1d2a6ccc07d0e99 0xc626cdc08300fa 0x2a0a6cec111153a)) (q (w 0x2696284809f134a 0x241a6cfc1f102f1 0x10726d0c83317d6 0x1c4c1934d6b9ad6) (w 0x33ae67587689b47 0x369607681a51061 0x16ac2d48041196d 0x2e6265bc3150083))) (q (q (w 0x305632782f5182a 0xc4a6d3c3a1128d 0x1340b04da9953a 0x36b60978d909b57) (w 0x6a6d7c13b0ef5 0x22326d8c5210a62 0xaf43364db39b5a 0x36d62dd8922857b)) (q (w 0x1ed26dbcab502c1 0x1d4c4aa8c4d0c5a 0x36ee2998a7e9b73 0x32da1ffc48107fd) (w 0x13e412f4dbd8442 0x18cc491425f9416 0x36062988d809417 0x36fe2ad85650f19)))) (q (q (q (w 0x365a6b8c5731ae1 0xcfc6de4d9783aa 0x147c29787ae9b7b 0x370e10989f29b83) (w 0xfbc1c88a3514d9 0xe846ba4a358aa6 0x254c4d08ce69aeb 0x17bc2dd49a1873e)) (q (w 0x371e0ef87f29b8b 0xc126e4c18111b1 0x1a9469a4dcb92e6 0x27f42044dcd8e62) (w 0x1c1c38689550d96 0x3cc204c12f12a6 0x50409d874c9b9f 0x374e07c8bea9ba3))) (q (q (w 0x3272619c4911865 0xbbc53089f193e2 0x37560f48cf294c3 0x1772162c2c504a5) (w 0x27c45b249b5936a 0x2a325b2c2ef13e3 0x12043c64a8d8756 0xb342c981851baf)) (q (w 0xb360fb8c5d10ce 0x37665af897b0729 0x36046edc4870b2d 0x360c2ae85670f1a) (w 0x37765db83b89b07 0x10226efc3431525 0x29fa204c0f306e2 0x6140da4de18ad2))))))) (q (q (q (q (q (q (w 0xd941ce8afa9bc7 0x2b2422c854706da 0x2b0438f8dcf12b6 0x377c4074459825e) (w 0xfdc66a4afb920a 0xfb46e24dcf87f2 0x1d8461888369b8b 0x4946bf89491452)) (q (w 0x17b446c4a298922 0x7a463f8cf30206 0x146426245ed8286 0x1d9c64e84a50946) (w 0x1c4c38c89e71346 0x14661778491064e 0x2522618c3db1b85 0x16dc59c478f8f1e))) (q (q (w 0x25544bc8ad30ce2 0x1df438d8a5f1673 0x1b9459c4dc38f12 0x84c38d868f14be) (w 0x12944f9875d0ea6 0x4c4099839f0922 0x10342c246e59b22 0x25543bf816315a6)) (q (w 0x1d743a989a30d9a 0x12941e785a6881b 0x178449b840d13e7 0x3cc0f184910cee) (w 0x14bc3c64b399232 0xfe453d4de58a3e 0x18ec4914a7b8476 0x37a626083f31bcf)))) (q (q (q (w 0x12943a98deb92aa 0x20da6f6c49107aa 0x37be49b8dd303d2 0x348a372c3d50dc9) (w 0xe7c28c4d238732 0x11b40e745198aa2 0x120450786111ab2 0x210464e4a0f8bc2)) (q (w 0x13e4299883701f2 0x294c6aa88269083 0xe0e2f08b4d0706 0x126c2a284e51b75) (w 0x13946c14827897a 0x18dc49b4d8383da 0x24626f8c54d1b77 0x13e45f64df38f5a))) (q (q (w 0x3cc2488df11be6 0x5544134bed83c6 0x1a944a94827921a 0x25243c783b50ed2) (w 0x4bc17780f30e3e 0x32745578afc876b 0xed238fc2ef03aa 0x209e38f8837104e)) (q (w 0x279c37b836d12a5 0x1b144e88399073a 0x31842a5895b1592 0x137c4834afd83c6) (w 0x37c61a1862d0c8a 0x1eb26f9c4df0b29 0x1b92635c38318d6 0x294c33146e58a9a))))) (q (q (q (q (w 0x42488afc9beb 0x4bc1da80f30636 0x37de1028aac95fb 0x29ea6fcc00b07cd) (w 0x27742524a7b8266 0x25544fe8a4b0946 0x277624887070e1a 0x181c234846d0765)) (q (w 0x181e675894888db 0x57a675cceb0eed 0x2b41464dfb955e 0x37fe55783089bfb) (w 0x186a700c2ed0c35 0xeac1464e038bce 0x2cc61728b309c0b 0x2aea640c3ed1901))) (q (q (w 0xe7c51183b913f2 0x17841518b4c9c0f 0x20ba705c6811c13 0x8c46e24e0d83aa) (w 0xeae1d58d309b8b 0x170c698c5c11225 0x2d061f98b409c1f 0x2d04708c62d1225)) (q (w 0x16ea709c5c31162 0xfb450f85ef0462 0x25e45258abb0ce2 0x1d743a9871b12aa) (w 0x32f255dc39f0a9a 0x124426284c1025a 0x18b46984cbd9a2a 0x1a045a64d318b86)))) (q (q (q (w 0x385e2e089069c2b 0x226a70ccd59039d 0x382c6984e1b8b82 0x16f431688809a63) (w 0x3874705887e9c3b 0x17044914d319a62 0x170c70489189c3b 0x1992704cd31110e)) (q (w 0xe2c02183e70a76 0x126c62d85a70b52 0x24dc6e988370bc2 0x24644868e090cee) (w 0x34c445088870b86 0x246429987ac8717 0x221c1c586850b86 0x33c41604c5b9a62))) (q (q (w 0x170c48c85e10922 0x228441b80f90d0a 0x34c4443838b18b6 0xe2e0f685968583) (w 0x316e19d814302ed 0x2daa698c6971a6d 0x1ca41db4b6b8676 0x387e15889d29c13)) (q (w 0x582710c56d1a59 0x7543f8406780ce 0x32723f8c36f00ea 0x14cc6fa4e2385de) (w 0x37cc29789709c4b 0x7c426f86830b2e 0x38a610583029c4f 0xbbc1cf84cf0609)))))) (q (q (q (q (q (w 0x38b603c88d89c57 0x213a656c4cd1959 0x7cc4ef484f8d0a 0x24860f6892093bf) (w 0x180207ec98f01f9 0x34a46d446018cee 0x259e28989669a53 0x63a68ac3c51a29)) (q (w 0x1814236418f8026 0xf161e28dce88db 0xae2167c5fd059d 0xe8c60a40038006) (w 0xffe34283fe8573 0xc4a302c4290cb9 0x191232ec389023e 0x63a60ac68309b2))) (q (q (w 0x40c6ad418f8852 0xb2e16582ce9ab7 0x27aa167c1110c09 0x1d43c84605825e) (w 0x27ae2e1880e8f23 0x36a649385c11115 0x22ca561c3891585 0x18ac6d44dcf8b82)) (q (w 0x74c5b14e2f8c5a 0x38c63168dce96c7 0x18b448f4e338c62 0x31342528d151c6b) (w 0x268c4ab8955119a 0x181c36286c30aa2 0xe7c0978791063e 0xc7e24880751c66)))) (q (q (q (w 0x12444828c7b1061 0x13bc3188bc48c0f 0x18b44084bc58936 0x34564068b4118f7) (w 0x181a71bc3411585 0x38dc6d083f30b7a 0x126c68a84ef0c5a 0x203a5e2cbc5063e)) (q (w 0x38de4088d158b7a 0x38dc71cc341195d 0xc7c5e2862d0d06 0x2f162e08810863f) (w 0xc7e24d84ef063d 0x268c27788ed10fd 0x126c2a6893b0ec2 0x18c44394e3b8922))) (q (q (w 0x220271fc31f1c7b 0x38ee18f862d1c76 0x23b433385e110fd 0x20844d183890a66) (w 0x2b0462681d50ec2 0x22041f98e3f0922 0x38ec43e86830c5a 0x38e43ff4ac1863e)) (q (w 0x38ec43e86831582 0xc7e1608e2f063e 0x2442560c62b1149 0x17343a14e2f8c56) (w 0x339c28c871b0b9e 0xe7c24882ef076a 0x4bc6c8831b0002 0x1ff43408c6a876b))))) (q (q (q (q (w 0x103c6264519901e 0x23b41e3875312aa 0xf1e097849107aa 0x3342207c62b1035) (w 0x24722e6c62b0b7a 0x173424d862b09de 0x77c03981628e87 0x33462de8cbe98d7)) (q (w 0x22c2700c48d1c01 0x126c668863109de 0x33ac20984a49c73 0x226a675c12f0922) (w 0x36e46758e3b8c5a 0x12443288e39076a 0x36e631888b099d7 0x263c40086e51019))) (q (q (w 0x1b943408df09c7f 0x38fc4c785bd1c76 0x38fe12a8ceb1c72 0x244a720c4e30b8d) (w 0x390e24d862d09de 0x1c2c09889d91b99 0xbbc3c7876914f6 0x2bec44c854d15a6)) (q (w 0x124424d868109de 0xfcc1cf898f04aa 0x33ac71f8e391c86 0x3892385c31f0e86) (w 0x327466187f90562 0x350c1778c310262 0x20043fe8b2114be 0x37c438d86a512aa)))) (q (q (q (w 0x23b42de875d0ea6 0x33ac4c782550922 0x1e3e34185771c72 0x27f43d684f912ed) (w 0x38541b183050e1a 0x2766400880f05de 0x276257dc343195d 0x1c2c3418afb0f1e)) (q (w 0xc7c3a18ceb1c72 0x17362e6891c8e17 0x8245a3862d1b41 0x17dc13a85df0b46) (w 0x15f428286ef0f4a 0x19c41f7840b0c3a 0x292c43b8b891376 0x25e41ea86510a9a))) (q (q (w 0x268c3bf87590f26 0x25544c7839f0b7a 0x177e24888ed0ea6 0x39042ef862d120d) (w 0x36f42e68cd10b7a 0x18ac19f849b097a 0xfcc56186068bbf 0x17342ef8e411c22)) (q (w 0xcfc24d84bd1b7a 0xf1c40845df8c56 0x20c21e3ccd10b7a 0x22c440789131b2e) (w 0x2bec31681a5078e 0x36f42ef86830c62 0xc7e24d831f0e16 0x36321e3c08f1ac9)))))))))) (q (q (q (q (q (w 0x2ce45f645df8aba 0x36ec2a6840d11da 0x2284248890d03c6 0x379a206c31f102e) (w 0x187618f86078b7a 0x1b340f98c6b0fe5 0x1e34092875d141e 0x14bc60989770bbe)) (q (w 0x360c3f184f90a3e 0x103430e89190d0a 0x219c24884bd0936 0x103618f88170582) (w 0x209c49b86791219 0x24a432883b515fa 0x103445c43b5863e 0xc7c4508817076a))) (q (q (w 0x20dc6e98dba876b 0x12f424d890d0bda 0xb0419b831f1142 0x283c3c6440d876a) (w 0x1a1428f852f0bbe 0x7c430389190fc6 0xed44338143081a 0x24da206c31f0582)) (q (w 0x235c37285ed8c66 0x22e448682c104aa 0x181e18f88a1081a 0x363a33ccc7d1be9) (w 0x2ab2303c31f0c0e 0x4c44ee83070412 0xbbc49488d71b22 0x2eea372c31f1232)))) (q (q (q (w 0x219c45f86770706 0x246437289370e17 0x243453088370c0e 0x22e416088a10922) (w 0x6e2303c31f081a 0x322c0c2810f013a 0x177c3c685e9059a 0x2c844f68667024a)) (q (w 0x1c6c3428a7d106e 0x313c3ae836306de 0xed40f883d511da 0x22e417786071082) (w 0x124418f88a1081a 0x43e2de8a0a813b 0x27618f809d126e 0x210404e87e31231))) (q (q (w 0x103445c82ef0c0e 0x27618f88a10922 0x1d40b18deb0d85 0x78c2a688b90922) (w 0x24dc4868817063e 0x2fac41b43b5863e 0xc7c49b809d1a26 0x8840208a62881b)) (q (w 0x153424d8ded1232 0x221c04e831f126e 0x22e4486840d076a 0x194449543b5863e) (w 0x205c0ea8837081b 0x1b962e188868c0f 0x187618f861d1171 0x379a3c7c4911bd1))))) (q (q (q (q (w 0x22e444388278b82 0xffc6f24841863e 0x21044338cdf0fc6 0x22e404e861d1232) (w 0x35ca1dac3b5063e 0x1ef230ecd5916a2 0x205c49b812f073e 0x20da420c31f076a)) (q (w 0x36445f58125177e 0x24ae24d84bd121a 0x17842488abb13e5 0x2d0449185c31232) (w 0x210404e892b110e 0xc7c48689370a9a 0x32f46c3492b876a 0x1b0c4ab895511a2))) (q (q (w 0x2104303855112c6 0x27446b8929102e 0xc7c49b83b5073e 0x17f451f43b59256) (w 0xf9c24382fd0c22 0x1a142d485a70452 0xb3c18942fd8bc2 0x147c2ef878d07fe)) (q (w 0x4940f883810a5e 0x221c4ce825f84be 0x27443386510b86 0xb3e18f83b51256) (w 0x32ac17e8e1d110d 0x219c24d82cf1232 0xb3e18f892b013a 0x1944655825f1231)))) (q (w 0x15a4697425f90ce 0x128c27c88be8703 0x1d842de89a31232 0x124431989231276) (w 0x24621dac31f059e 0x18cc49185bd1a8e 0x19dc43383b50a8a 0x27618f809d059e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,93702598165064096694992915),(2,7563957791726800871560),(3,1062975420973654229),(4,51509329287318229683920247373133037572),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,129659803073003585993244677),(25,515044718053547161499015979150),(29,564568668108900889777277214868),(31,103366442524805),(32,125908309803157),(34,59243416400319521383055493),(38,103374594950219900188172295),(41,128450951049373550557331463),(45,126457663250575),(46,7969822193993922060423),(50,10330320810210796642311),(51,10330361346455935041543),(69,15385147562957692182545),(78,139094060081172),(79,12987079838376353505309),(88,8301967182757513920662),(89,67102983767830900373586054),(102,4686035998007800537143),(105,7969822190145161552008),(107,9445881507353825247377),(126,15717068780757343856017412),(128,207993875794555023565875363844),(135,17114792037),(154,1992356458997481521156),(155,1441205211233591313),(156,25994340335139282386731012),(159,65289927187903518518485139),(164,8191327264457945718919),(166,118209647976595),(199,8191286701821307068551),(201,11363649242107861958661),(202,11806195456741503901717),(204,1441203012210237461),(206,703177750596666467320108105748),(210,1139547610023370909),(211,1261023840260243476),(213,1139528917520195737),(216,8781690619463803961513),(254,15089819494550180372486),(255,1153060607123431581),(256,102814404739219),(257,218259904036963),(259,15237573608719084118071),(266,10773348927599370633253),(267,10773348923201055662084),(274,828761848849604741),(275,15369412781),(277,810742502202318980),(278,8412544059460069523593),(279,1026919682631049348),(282,17613609726801645310645872814238875652),(286,10847144907794660253702),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981128999046),(297,1035927981531652230),(299,792375319181330021054232731685),(300,118761551667348),(303,5132063715992224736261472288170069),(305,309517049676330112222436499502),(306,1441205211233648665),(316,990910679572783257),(319,138551150149788),(320,6789163013784072249489),(323,1711436585126027349),(325,623989487689483388551498858649),(326,102266259734690),(333,9408852909568585629841),(336,9445868003702574022860),(337,1062975418825867432),(338,131401304367238),(341,8744747577974843482260),(348,4685968444562810036279),(349,1396146124410445839),(350,14093884496541143916583),(351,1216014784571498502),(352,1139509673046237269),(353,128452426897000134244352014),(354,1035927981732978822),(357,8818507533770757832839),(358,5192910944804581875716704366149780),(380,163425616602537183589726994436),(382,76473081517835373067542690),(384,11363464595622852853780),(406,215426352397781691466688806934),(421,1116994424628510761),(427,155039394127890),(428,126941712344346214680379418),(446,307041168527758110209454997532),(448,9408979012007419617442),(449,77380587539275689678356637),(453,9445746396616225063069),(454,11843246591219194896409),(455,1135011022027194523),(456,1720444885033271351),(458,14093884498192760496183),(467,945882303675396962261567692846),(469,140200551743650),(473,76774980719648480066453646),(480,999917878962151559),(481,32039855016569794759639046),(482,262474421489161483201370275844),(483,9150409305613543809165),(484,216060880781411),(485,887298196832829572),(486,126458200121478),(489,824258248953725061),(494,11953940565911115702276),(499,116561924366468),(500,125358017388676),(501,125358554259588),(509,15385134050509878386741),(512,117661570228358),(513,126457663250566),(514,1135037413527748780),(516,4612077878327904739353),(518,1139547060267557021),(519,136899399237656),(526,15053020595190753755202),(528,923326993851793540),(530,26296424243129542303285273),(531,932334193106534532),(533,986377388634980484),(534,119860593524899),(542,98966516506685),(545,4685968444013389733913),(549,1711436585126035509),(553,8701468188776658409987367395074069),(556,144295842228706910723218153786565787328532),(557,115465033918169381509677135),(559,128452427041132916653998094),(562,9445877009802451091630),(566,8818584112558756855958),(575,262472305868950137102397882384),(595,9445746396616225054880),(599,1031443625974988949),(612,11437553330685045284889),(615,169878707732528),(630,3449173),(631,139104932896980),(634,1441185969645789209),(652,76473745330368661546631192),(671,1400689310483333182),(683,311992929976338370547801489474),(693,136354408882380),(700,4686035998005652791334),(717,815235655193903188),(739,139104932790456),(742,139654688702590),(744,38387896242242555199545369),(745,3579091739246187642912),(748,1711436586065633325),(750,1639370194458083372),(751,136354543165644),(758,16644890750),(763,1648378493358686254),(764,140203236532407),(768,9408979001009685995682),(770,227807264501402406704572997652),(773,1144045712428351662),(782,549700692145365843807141281937),(788,8302007727800557535380),(801,38387453493361538668937248),(813,1139547609419292825),(814,1139527816062607517),(821,14093884496543895789647),(823,1720444882952626235),(826,1062976519612530863),(828,77380661434346625333215389),(830,8302034751047790600349),(837,1751936540138848260),(838,2810165),(839,1769950938648330244),(840,1787965337157812228),(841,4612100396326377136148),(842,1751958533056086060),(843,1823994134176776196),(844,1842008532686258180),(845,9482747976100154253448),(846,15385147558008749203476),(847,1544804499364495415),(848,1769972931565568044),(849,562996686222671901),(850,3547445),(851,4686035998007800537158),(852,126035017979635242799349786),(854,3318029),(857,3481873),(858,3547409),(860,3252501),(861,10330559509787811454981),(862,3318037),(863,2629943),(864,119989023840511190087385094),(867,3449113),(868,2695449),(869,3514649),(870,3547417),(871,3186971),(872,3219739),(873,3318043),(874,2629917),(875,227799103071384259407772860436),(876,3514653),(877,3547421),(879,14315123785353289572356),(880,3252517),(882,16644374629),(883,3252519),(885,3350823),(886,14352044320389790793794),(887,14499618272979467206722),(888,1783483730447679532),(889,12876304794493026664514),(890,1819512527466643500),(891,1842030525603495980),(892,14942340130748496445506),(895,1176501089039917271056484411686916),(897,11252991316006586122306),(898,1540287703248216083),(900,4611965271844411719712),(901,9408979024652407218333),(903,51177427936563469212387987540404125700),(904,1860016886029533206),(906,3137847),(909,3547447),(910,756685010740740136),(911,3210116305033915244569),(912,12987079838376621506589),(913,3187007),(914,1026900988382969956),(920,3547457),(921,3318109),(925,3449161),(926,1441220604396281881),(928,31133234447846164322787348),(929,139104932053077),(930,14610298737421724516418),(931,3318111),(932,954843394345042004),(933,1134987379439861884),(934,1143994578694602878),(935,963850593599782998),(936,117110270566547),(938,139104932823228),(939,29319919527889374464344072),(941,563000536660877337),(943,1139547610023633044),(945,125908376912005),(947,3514711),(949,819735405523927094),(950,1035908187637710950),(952,20605184100368234344513846969725632540),(953,684627416702812184),(955,1540287703248683030),(956,1008886589873487968),(957,810728206269186100),(962,3579082725449863135264),(963,657604719426961424),(965,1153060607526371541),(966,136354073264332),(967,12618689939736544075861),(968,10330568524684251570196),(969,3481957),(970,3449191),(971,3481959),(979,38388006882169101574660118),(981,1837529677708247086),(982,140754468774108),(983,981897982156111924),(984,1031425481885687956),(985,1153060608734363821),(986,1035926876180766772),(987,9445746397716005191887),(988,1139534415280119956),(989,55314555042511816999641128),(990,38386863152510234679238678),(992,1265544484197122068),(993,2213848007116409045024),(997,3137877),(998,118761550749717),(1005,1720444882952609847),(1009,139103590686940),(1010,6896281739058667973788143892611076),(1016,1955571067137260986388),(1021,262463237744553761983627837444),(1026,129757741613093),(1027,12544240884268098887705),(1034,38388006882169101574660121),(1038,7748752081750438496603893685411872),(1039,1265562078530797588),(1043,16644497449),(1044,27808430103891370167140360),(1050,4686035996358532849689),(1054,1585389678407458848),(1058,117661570228361),(1059,3579051193653321211912),(1060,1441205211233746973),(1062,15384967400829514850324),(1063,139103322087600),(1065,1139534415213011092),(1067,12544348973408069525524),(1069,118761551700173),(1071,15053034108739421585474),(1073,14647012062339038109700),(1074,1031423831812808851),(1076,1121513417351659673),(1078,1878069770868924493),(1083,1720444883154198590),(1090,37783433323425292444385340),(1096,1270064574820999191),(1103,1400652473018236964),(1107,1153061706299728048),(1108,10330320812410021150725),(1115,11363649245956354228265),(1119,140204712960220),(1120,139102919516317),(1122,38388006895683750760792096),(1124,4685909893919564873760),(1126,1396163717401862163),(1127,68010047175511386971357332),(1128,1396149973036507155),(1129,1139536614907412668),(1130,76169189653278906742243481),(1132,136349240836228),(1134,2287666511357552099350),(1136,12987079838376621940768),(1142,1531279404348096532),(1150,10330424396850718212115),(1157,1396149973305188390),(1163,15385039467769401614361),(1168,1013428127954239645),(1175,1531292598890307652),(1177,1531292599561445461),(1181,1540287703718486098),(1182,12618036870511105556559),(1183,9335169523761287766069),(1184,29319919473846178935898120),(1185,9445868003702573760684),(1186,37781219506949421613187094),(1187,1720444885033271358),(1188,1540282755446382614),(1189,563017030140674077),(1190,1720444882952806462),(1191,1265563178176659478),(1192,28412966809682178847457288),(1193,11363577188362450542617),(1194,3383639),(1195,3383607),(1196,18740379517029239962648584),(1197,25691961310803128658108438),(1198,3416445),(1199,37782916796576829731733536),(1200,7674552683927042113669),(1201,10330568524683647590420),(1202,314466089898014508338383159316),(1203,4612068857384486019092),(1204,1265563178176757782),(1205,77379554490089514531528857),(1206,12655038443398636167190),(1207,1116976829422428209),(1208,1013432525396541492),(1209,1540282755446104086),(1210,1396149973036736534),(1211,1531274456680013844),(1212,3383679),(1213,3137917),(1214,954847243776589908),(1215,1387154318519672857),(1216,1067452076055625780),(1217,1067469668241670228),(1218,8302007711855222661255),(1219,3416349),(1220,2892061),(1221,990910679572979865),(1222,9445746397715736682656),(1223,67),(1224,1261025489527668741),(1225,12950091770787864870978),(1226,29319919527919614859411478),(1227,3137889),(1228,1724931989905735712),(1229,1544781406935744532),(1230,101716973527080),(1231,3121461),(1232,38386604889072259125649433),(1233,3416405),(1234,38387121451964363942019101),(1235,16980418756),(1236,12654903335411828523040),(1237,29319919527919614859722784),(1238,3514721),(1239,2892097),(1240,1445708813008764960),(1241,29319919473862673959354400),(1242,32947139744644019507281964),(1243,101715093651496),(1244,846844681832268996679970267158),(1245,1720444884831944759),(1246,1531279404482338836),(1247,262463237744567271133242507268),(1248,689132662241525788),(1249,8191061518541202309262),(1250,76170591772475986719899784),(1251,139654687866966),(1252,16711139414),(1253,6198795141428650868776),(1254,1116976830227316788),(1255,1139534415280120004),(1256,123314344747336099095494722),(1257,262470492037476332793191841836),(1258,959370087072440467),(1259,140754468700221),(1261,193520556802065),(1263,140202833838225),(1264,7969700589106596290695),(1265,1139529467276009620),(1266,8302007711856162185364),(1267,3416373),(1268,101716168220726),(1269,125354526449688),(1271,18135842874288826065534996),(1272,4612068869479248314397),(1274,14942159953224739758086),(1275,1139511872942481556),(1276,3137857),(1277,1396161518378606614),(1278,3514709),(1279,68008866462291280396451976),(1280,9297843613625530097688),(1281,68010047053911997807755400),(1282,1013428677844189334),(1283,990910679572979869),(1284,77380587521269540660576461),(1285,17114792038),(1286,9445881507353825247385),(1288,115465033918152339079282710),(1289,703187724824897537175839735820),(1290,1338760365869130634451910846971913),(1291,1391681012522254396),(1292,38388006873147058443141158),(1293,9187433413538822389784),(1294,1121498015665127448),(1295,1396185707164614694),(1296,226503556562976),(1297,4685743240939793858592),(1298,3121473),(1299,4686035995257343541280),(1300,2765586439158488986846003185833985987068993589),(1301,9371954918370892693659),(1302,37783433305389451108974621),(1303,1387154318989631508),(1304,274854729019115366590001463342),(1305,3449175),(1306,4686035992510108131383),(1307,29319845686890777704398856),(1308,38387896201690914952200230),(1309,14094708658021262041135),(1310,1711498158918287452),(1311,1139514621721690274),(1312,1724948484660625468),(1313,37783433305411993916112928),(1314,37783433305410893599178784),(1315,1387141674270367780),(1316,1387177408398270500),(1317,12618144956902162448454),(1318,11437229051169969717255),(1319,1441221703438303264),(1320,1396149973036736550),(1321,1139514621251829917),(1322,26297272838392927807053849),(1323,38387896215219308503482400),(1324,14020088513050138288205),(1325,1400667318371532822),(1326,846777897163399315),(1327,1396185707164639270),(1330,194067963543584),(1331,3579091739246321958944),(1332,11363757346091440709657),(1333,1387177408264028180),(1334,1540282755446382662),(1335,12617996332616565071891),(1336,2287666510258040504352),(1337,2287666510258040471572),(1338,1544788004811014176),(1339,4612235516959716245536),(1340,4612235516959112167456),(1341,3800421137435417001991),(1342,1139534415548506272),(1343,9445746397716005191837),(1344,8191210138978240086161),(1345,1531279404817883218),(1346,810733705034899477),(1347,14647106653327127003140),(1348,69217054268010726790176788),(1349,114860497212360430753120276),(1350,9408839379524223475862),(1351,15385147574503235821645),(1352,2150173130585465956269840052797468),(1353,136904298659993),(1354,15369273413),(1355,1144034165945630846),(1356,563003285439946777),(1357,4686035991410394767380),(1358,851279847053607069),(1359,15089828501747556081668),(1360,1143993478645817425),(1361,1711436584052219964),(1362,15385147560759206117436),(1363,141303955308668),(1364,122060556427421),(1365,140202498285725),(1366,16980418724),(1367,2531609),(1368,7674638254518985392264),(1369,101167217877140),(1370,154485544845344),(1371,104466222637213),(1372,92368640614409),(1374,2793753),(1375,1261030437799796756),(1376,136901278285876),(1377,1139511872942481561),(1378,12987070831177568067609),(1379,1720444884832075831),(1380,27808430166941764950343700),(1381,10330424401798990340103),(1382,2629913),(1383,2287612455515962130452),(1384,38386973855493775927328800),(1385,12618144956902162473030),(1386,8117414164280441471121),(1387,1540278906014556182),(1388,1261030437799796758),(1389,2213825479221123923976),(1390,4686035995257209282592),(1391,1711436586065690677),(1392,10330415389651463372805),(1393,1544788004810915872),(1394,8117414157133615890579),(1395,62870636653085369849487502),(1396,1441220604396478496),(1397,15790975927630359339028),(1398,29319919505397767626555414),(1399,7674624745369370738828),(1400,8449599696438547423365),(1401,125354794885148),(1402,1396185707164614678),(1403,9371909852130196578344),(1404,86321730322579),(1405,1153058408905384089),(1407,314470321470415540720478142508),(1408,1157562007659970644),(1409,76168267176432291701039189),(1410,7674606730971398152334),(1411,1139547610896007344),(1412,8117553784115428565140),(1413,1153058408301404313),(1414,3579082714453471658001),(1415,5111711970865893116038532394287244),(1416,8191075030989150511246),(1417,1441184868859117585),(1418,9298019301845659517076),(1419,1400652473018236948),(1420,1144044058731069540),(1421,15369609380),(1422,9371959420870940672028),(1423,68010194893611054185111712),(1424,1396185707164639254),(1425,1157564758922084448),(1426,4686035991410395086877),(1427,1441220603456757785),(1428,13023973324872827199510),(1429,37783433282890147018801172),(1430,4612235505416387600413),(1431,12544348967910376710169),(1432,936844940499099784),(1433,11806479210458009477145),(1434,12987070831176964505632),(1435,462799306899207946952516221462738133770261),(1437,7969822201690503454853),(1438,9445746394417134690464),(1439,77379554463061318959366301),(1440,4685936918815998140457),(1441,7969822190145161576581),(1442,136904298922168),(1444,846777897163235461),(1445,626464157218722869561577939092),(1446,140754468774076),(1447,1121513418358431897),(1449,1135011021691650204),(1450,1031425481885515909),(1451,4685968442362444513312),(1452,8301827554674377588872),(1453,9408654724793481052317),(1454,136349105922089),(1455,1711437685778513980),(1456,8781650092566125265041),(1457,9445746396616224137249),(1458,4612068869479382556701),(1459,972894627433619589),(1460,7969952807728964640901),(1461,9187451426842921345172),(1462,1720444885033402430),(1463,1135033560404377661),(1464,238048428556320),(1465,208924121587772),(1466,208915598762076),(1467,208915598639163),(1468,136349911851069),(1469,1720444884831576111),(1470,9408654726442077364369),(1471,1396163716931960851),(1472,1139542110049312935),(1473,1396146124343336982),(1474,114859759342597480693211168),(1475,119687567288490562035482690),(1477,63473212927221098099327446318045315116),(1478,175934544527392),(1479,115465402853049207104331808),(1480,1441221708136013856),(1481,207993875794555024665588318212),(1482,108312969494662),(1483,1391629878721429524),(1484,1720444884026376251),(1485,633901773380108981306104496285),(1486,140754468438189),(1487,140204712566957),(1488,932341890627543180),(1489,140204712886460),(1490,269902968788186869195566759980),(1491,1819512527466668073),(1492,981902380337037398),(1493,4686022485557973057568),(1494,16644866089),(1495,210560637960224),(1496,1945624866200469566),(1497,12986944723789992796192),(1498,2287666498711490576404),(1499,1445673074249859080),(1500,1589840494832894014),(1501,1139547059999326365),(1502,4685909891718528237593),(1504,1026939476591673476),(1505,65288783476248604302254213),(1506,126454038077464),(1507,6493974569610130817159),(1508,38388006895683750760775712),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,262474118076930293647676858374),(1512,9445746396616225063119),(1513,1040432680737775752),(1514,175934678728736),(1515,139104127328388),(1516,12987070831177568526368),(1517,12987070831176427241489),(1518,1585335794821480477),(1519,959366236432547868),(1520,7674633752568625479820),(1521,2287666511357552230422),(1522,4538178298298486751254),(1523,1860056471401062422),(1524,1265581320588156950),(1525,4685909891720541347860),(1527,1720444885033402462),(1528,66498484090639526938181777),(1529,140754468643021),(1530,936844940499099788),(1531,7859141737249185743005),(1532,118761551667221),(1533,130307430326404),(1534,1477290084553752584),(1535,1396172513025081391),(1536,11437445226701466550279),(1537,3456759802610970293228846808983953707041439748),(1538,7674638256168252850309),(1539,1441184869127495697),(1540,828759099801927719),(1541,12544240884268098854917),(1542,8412706206641256824964),(1543,1585320401456857105),(1544,1585320401456799761),(1546,1139547610023633080),(1547,756688860172288040),(1548,139104060448988),(1549,1544804499364626494),(1550,1540298698834763798),(1551,38388006895683748747452445),(1552,37782510954696409440813088),(1553,1008890439305035872),(1554,140204444418232),(1555,6198795142532256833576),(1556,972878684850626695),(1557,7969822190145161560199),(1558,309514329740872988338164072470),(1559,62870636653085369849487496),(1561,3800484194429753286741),(1562,1819524075560099884),(1563,628924319453546936595252944936),(1564,75261830940022718109229096),(1565,55616491367525793297211525),(1566,824251100920053800),(1567,1013430876867567764),(1568,9445872506202488479932),(1569,1031425481885589637),(1570,57128128270896396512624776),(1571,29319919527921814218211350),(1572,4612122917624860639254),(1573,14020966716625668907040),(1574,12617964804669589348377),(1576,1387141674270367764),(1577,120960776315013),(1578,1148541614803345562),(1579,215421516141055859897210675204),(1580,12986944727638283100185),(1581,9187451426842921345160),(1582,9445746397714998100125),(1583,10330415389651731947542),(1584,1261061223655587860),(1585,1261025489527685137),(1586,139104932896988),(1587,9335115471767049879709),(1588,20771337609745775726571586984662646828),(1589,153933305774097),(1590,12655038445049581330454),(1591,959366236768223379),(1592,15237433991081979469849),(1593,2576128491667288936085707345477676),(1594,9445872497404113436834),(1595,314468810091802611547632033836),(1596,1121513418358202515),(1597,136899399041048),(1598,140754602934447),(1599,5030592243528567713122289458528404),(1600,15237906891035434999890),(1601,1013430876733087897),(1602,15385147558008279416877),(1603,8302034753247350751377),(1604,1139534415213011140),(1605,9335065933273747423377),(1606,115465033918153988346667030),(1607,1711436586065559597),(1608,1153061707440578750),(1609,4685743240939995267094),(1610,4612235510914549547037),(1611,959367887847760005),(1612,1148541614534819993),(1613,1711437685778513949),(1615,828762948495523990),(1616,140754602811582),(1617,1139540462392541341),(1618,828762948495548566),(1619,238048428654640),(1620,8301827550826086908040),(1621,139103590326441),(1622,1139534415213011077),(1624,1013429776952729733),(1625,1585320401457225760),(1626,1400689311288770615),(1627,1031440875249901732),(1628,69217054376098769127833685),(1629,119311306506264),(1631,16710942774),(1632,1116979029519540358),(1633,252559716987521837668862312452),(1634,8117540287059636330629),(1635,1134986279256858705),(1636,462801633109047799366691630839095225655302),(1637,51177306242105847302383458256748167174),(1638,136901412503606),(1639,14093884489946423287870),(1640,16710934582),(1641,16711139430),(1642,262470492037476332790507159556),(1643,122113314174699270299787296),(1644,828759099802173573),(1645,562997787881807901),(1646,8191327264457878585478),(1647,1031427681043259561),(1648,119687567288493311217205314),(1649,1648378493358686257),(1650,1860056473280561207),(1651,11437373172956055117849),(1652,11437445230550093045801),(1654,65289853400915678338285701),(1655,11363464594523140005933),(1656,15839567909),(1657,55616823422432118175875205),(1658,6936696433977169444957),(1659,12617996332616565317651),(1660,1585320401323008032),(1661,77379554490085665703985309),(1662,1585335794821341216),(1663,2150158270771006118244577152786476),(1664,119989097627488584571437060),(1665,14610298722576773791788),(1666,1842030525804879918),(1667,15237582618667923464254),(1668,11843381709105365966910),(1669,65289853400911829846261893),(1670,1900524953319499691610939065681275752275786290126536212498),(1671,208915598770235),(1672,1387164214124453908),(1673,1139511323186667673),(1674,125354526957592),(1675,227056332455986),(1676,2619680866042317520900),(1677,7305658333200229924999),(1678,119688268305299409180672066),(1679,1711436585126035507),(1680,855785096552431751),(1681,1819512527802261548),(1682,1878056576125411410),(1683,1035947774888738918),(1684,828761848916713620),(1685,7969822190145161560087),(1686,981897982156013608),(1688,262463237855265752722788368388),(1689,114859316620739711664037924),(1690,435612606965043339685143058709363996901382),(1691,1819512527668027438),(1692,756690507694317608),(1693,8264952076524132671509),(1694,702640708921819161),(1695,139103590449316),(1696,3813849393540736296070471724484211554981560324),(1697,1540278906819895303),(1698,1153061708313116847),(1700,9445746397716005126301),(1701,8412526029114077519893),(1702,88520954478620),(1703,756693258352263196),(1704,6494042131851214160008),(1705,8264848494286016135264),(1706,102266461036706),(1707,626464157218677832465591206033),(1708,105015642783906),(1709,8191345248616529993875),(1710,6678405983748827086872),(1711,1387164214124494893),(1712,855785096552456327),(1713,6789163015433339699335),(1714,136351724003460),(1715,1035951066040688711),(1716,15089819494548301324294),(1717,462801633109047799366691630839095225425926),(1718,11363685274753373192237),(1719,9445746397716005118112),(1720,140204377366732),(1721,549700692219197857197966205078),(1722,14094753694022032130095),(1723,1116978479696093205),(1724,75263934134592488791523476),(1725,828758550046359685),(1726,136349105725449),(1727,136349710737540),(1728,1117016417478754461),(1730,1117016417277452433),(1732,828758550046343304),(1733,9445746396616224669841),(1735,16644882533),(1736,4685909891720541560854),(1737,1062255322732092060519150829588),(1738,8191151602079091572878),(1740,76773025234156882953797758),(1741,9297920205609078169724),(1742,55617266207344130883035289),(1743,8302007711854148878472),(1745,1873531533537984534),(1746,5132066192780510304709100435611669),(1747,1720444885033271343),(1748,139653413142654),(1749,6937351691901245574968838457573383),(1750,4685909891720541560857),(1751,6641517000300547833908),(1752,1013431426018943123),(1753,450664580647670970096684531737),(1754,1117023562760503398),(1755,2287612455515962130440),(1756,136904499298358),(1757,16644497534),(1758,1121522215525195945),(1759,1148554259522642124),(1760,9335065932723052249140),(1761,3936481720707616067690205556493691343780249606),(1762,127001042673703),(1763,136349105791001),(1764,1116979029653635204),(1765,846844077627690166491336065044),(1766,71946493676245762537683182017566621702),(1767,126456051449897),(1768,1143998428126150782),(1769,4685909891720541544477),(1770,6789163013784072274053),(1771,1117016417277452492),(1772,38388006895682650913603639),(1773,9445746396616225038496),(1774,2287666498711490560008),(1775,136904298537113),(1776,9445881507354093748381),(1777,8117553768722064375948),(1778,1139547060267884750),(1779,16644497510),(1780,12618689939736544075858),(1783,628948499298329982467203309621),(1784,9445854454965506719840),(1785,77380439947316950446899353),(1786,9445872497402972487837),(1787,16980418723),(1788,116561924366471),(1789,1391626030229389320),(1790,837764099563708551),(1791,1265544484197007380),(1792,1153051262079803537),(1793,1153060606788083888),(1794,1148522920018280610),(1795,4685896366076239069216),(1796,228702579818544),(1797,1139547610291798184),(1798,1008892084880678937),(1799,15436906537),(1801,75264044806033235361062953),(1802,139104932896956),(1803,126458870366249),(1804,67102135271651103980306574),(1805,126455917215785),(1806,16644882473),(1807,433311053604868139712348897324),(1808,9408843893572164190248),(1809,1387155418165714973),(1811,76473745582598280105369652),(1812,11363464594523139973161),(1813,4685743240939995267092),(1814,9150274191577006022788),(1815,136904231075936),(1816,136901411913769),(1817,16710549545),(1818,16710983782),(1819,126459139260440),(1820,139104931717174),(1821,136901278089268),(1822,136900472389672),(1824,76473745578097981160620184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711604,get4 s2711604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c167c5bd1231 0xed63198cab063f 0x1fe21ffc7110d85 0x36da303c1dd03c6) (w 0x241a038c07103be 0x1c4631689050b7a 0x18b4420c5c1124d 0x384a4ecc88b1257)) (q (w 0x21fa4eec49b09de 0x27ce44089ed8b7a 0x126c277862d13ba 0x18b470b49d993b2) (w 0x6560ca83bc93bb 0x18c44ec89dd10f9 0xb64337837c93b3 0x78c13283b905aa))) (q (q (w 0x2a7c23989d08cdf 0x1df40b085850b02 0x1e3c3b489550d9a 0x19bc1cf88b900ea) (w 0x3b4229872f0fa6 0x205c07880f303c6 0x235c494809d0ca2 0x2652229c54d110e)) (q (w 0x7742848ad11a32 0x344c41b80f701ca 0x153404e84910636 0x1b9448c40e582aa) (w 0x652372c9d90cdf 0x299c3988367174e 0x77428486970f12 0x27e2a680f7013e)))) (q (q (q (w 0xf9c29d84490375 0x36c24d85e10b4e 0x7c41b81e90712 0x235c065809f01fa) (w 0x4cc17d81551252 0x22e41cf87bd013a 0xb0437280e50a9a 0x221c486893708a6)) (q (w 0x16f4419409f93b2 0x349448940e59062 0x26ac2c083f30efe 0x18ac04f40f78922) (w 0x2d6c6b88d44832b 0x114e5dd85ff10ce 0x27c372c6331c39 0x203a04fc195110e))) (q (q (w 0xec18b41959b4a 0x367a01dc5330712 0x1e3e1a084df045a 0x1e3c4f580ed15e5) (w 0x20823dec0db0076 0x1e3c3de87ff01da 0x27c04e80db0076 0x120c2c9403b8582)) (q (w 0xec24d84ee8f1f 0x226c07c88328077 0x20c66ca83b28f7b 0x26324ecc03b0cdd) (w 0x14be2978de50bbe 0x165c2c884870bbd 0x164a297c1f10a5e 0x38724eec1ed0bbe))))) (q (q (q (q (w 0x219c24d82c105fa 0xec04f89d9110e 0x25543638daa8077 0x27e393872b12ae) (w 0xe7c2f9853f17fd 0xbf60798db28583 0x31ea29fc5bd1c75 0x14fc07989d98b7a)) (q (w 0x37324f5c09d1a96 0xbf44524a0f9a6e 0x18c4315851901e6 0x2a1401d89eb0b3a) (w 0x352a17ec09d1a76 0x146604e80f30a7e 0x14cc32889810cbd 0x14643418a850b3a))) (q (q (w 0x146604e82fd01e6 0x1eb4407453f93b2 0x1a0c29985190a7e 0xbf604e8a8505fa) (w 0x1db228cc4ef0b99 0x4946798d6315f2 0x241c3de8d9103d2 0x283c3b4453f81b6)) (q (w 0x24542a68a4b0582 0xbbc53d839f120a 0x29ec34b85bd09de 0x954248849b07e6) (w 0x3ec073898f0076 0x14fc71c82ef013a 0xd0c04e862d1c72 0x14fe3a1803b05fa)))) (q (q (q (w 0x79423e8dc30b09 0x38ec2de88988e87 0x126c29f84ef0f7b 0x14fc3418afa8a7f) (w 0x390217ec03b05fa 0xbf419f84bd0936 0x142407b453f8076 0x3962a680e503ba)) (q (w 0x37c407bc5bd1209 0x1a043168ac301ca 0x173424d8dbd067e 0xbf424d862b1b7a) (w 0x20ca072c53f0076 0x65229fc81101da 0x2bec0d2853f0b7a 0x18b424d8dbd013a))) (q (q (w 0xec17e80e50d06 0x19dc300845281cb 0xe2449b8ba3173e 0x205c6bb88b91b5a) (w 0x95404e899d0662 0x656486803b10ce 0x21437487430fe5 0x49409981710d2e)) (q (w 0x9542a68d91073e 0x43c48c41a591ae 0x69449b810f8e16 0xec06d89e903d2) (w 0x126c25e84e1121a 0x3e441b80fb01ce 0x39404e80f3102e 0x37bc5148c7e834b)))))) (q (q (q (q (q (w 0x243406d89370a9a 0x205c24d84bd09c2 0x20dc0d2810f01e6 0x39401d809d01f2) (w 0x43c0ca88a0821f 0x269441b419581ca 0x1244655891913ee 0x243401d809d01b6)) (q (w 0x654072810f1142 0x6541da8936832b 0x39401d810f1142 0x248c2f38b9a821f) (w 0x246416685bd0bbe 0x1a1429787e302d6 0x20dc06d853310ce 0x205c01d810f01f2))) (q (q (w 0x656072809d01e6 0x2d2c14285fd0361 0x16f44918b9b0bd2 0x29f46b189190802) (w 0x7dc29988670fc6 0x20dc0ca84bd0d0a 0x36c01d810f01f2 0x39404e80f3102e)) (q (w 0x35da0cac0e51142 0x95404e899d081a 0x65408780e50076 0x27406d89f6834b) (w 0x97a0d8c1a5032a 0x35dc01d810f034a 0x3940ca809d0362 0x17842998b9a8077)))) (q (q (q (w 0x34fa04ec6851bee 0x16c426040e58412 0x65629987e2821f 0x36ba0d2ca3f0cc5) (w 0x18b445c41b18282 0x25a40ae425f8c76 0xbf65cb8306859b 0xb3624c81290599)) (q (w 0x1c3a1dac94f02b9 0x84e68883090426 0x234a206cc350771 0x34b2151c5e10546) (w 0x221a229c5230a6a 0x18b4450452f8c5a 0x17a608589e28a7f 0x197a300c5fd0c31))) (q (q (w 0x4740dd46e98f66 0x32c4061470b811e 0x73a387c185037a 0x1ece2b387438156) (w 0x73c469c463018d 0xa9c117494f8156 0x1e324b4c26b19b2 0xa324c0c5230a6a)) (q (w 0x18c448642c7858e 0x26960318bb6933b 0x276629585331055 0x37d4176848d0c01) (w 0x7b438746018d0a 0xdcc37a470f811e 0xbc418249e986ce 0x27de318881693d7))))) (q (q (q (q (w 0x1802507c10b15c9 0x20dc31688670a56 0x4bc0d3862d0fe6 0x18044154a2984be) (w 0x21443f381a713b2 0x4bc0af80731452 0x2c82300c25f0076 0x1804428c6c312ae)) (q (w 0x9b2300c25f025e 0x283c3bc824905da 0xc1c1b182090e16 0x20bc4f38539060a) (w 0x31840d387130fd6 0x57c03182ef1642 0x28a6097815d03a6 0x1cc51481e311c9))) (q (q (w 0x4bc01d815f02ba 0x97c097860110a2 0xa441df46018bda 0x1802428c36d0612) (w 0x1c6c5d846018c5a 0x1806300853e9453 0x221c38c86cb0f21 0x292c59085ec9497)) (q (w 0x180412f862d025e 0x97e31688170a7e 0x322a29fc8450b75 0x7e4645460183e6) (w 0x292e31d88b8908b 0x10b400b801b0795 0x25a2530c3e507be 0xfd44a8496985c6)))) (q (q (q (w 0x4b40334a6380d2 0x298e0968a6280cf 0x25a253ec5391551 0x2746fa8b9b0486) (w 0x4bc646409d8d0a 0x2aee6eb89dc92d3 0x246410789d70605 0x1a1404e88870546)) (q (w 0x1d9c3ea8969121a 0x1c4c38c871b13ce 0x23bc41b85391642 0xec17780eb10ce) (w 0x97c1a488a1025e 0x2763168a4b0636 0x31b412fc7151421 0xa8e2a6839f1642))) (q (q (w 0x2e9a1a4c1df18c5 0x275e1df83b90736 0x18b4319809d126d 0x284631588f2813b) (w 0x2b0e2a884970985 0x3fa04ec09d102d 0x1ade4c7868b0d6e 0x126467b4ad18046)) (q (w 0x2bce0f58d5695cb 0x32cc2c28721170d 0x4d424c84c295f7 0x18b404e41358d6e) (w 0x41c08b8778813b 0x2bf605380c28987 0x273a526c1331499 0x4400d842d0796))))))) (q (q (q (q (q (q (w 0x129c3c58487002e 0x1a1426d852b0b2e 0x2744e7c1f1085b 0x1eae37b87aa9673) (w 0x23bc3168b391219 0x133c45b4b398076 0x22de3168b38899f 0x314259cc0f50325)) (q (w 0x372a5a3c15d155e 0x1b1436189e712aa 0x28ac0e74b4b82ba 0x253e054894f038e) (w 0x197c6298bfb0965 0x3ac6ff81629457 0x1c6324b5186de 0x137432d40078bc2))) (q (q (w 0x28ae3208a2a8cb7 0x2e1e26e83410c89 0x31f25c4c52b0cbd 0x4bc5a34b978ae6) (w 0x2e6e0758c6a968f 0x339a1e6c3cd08dd 0x83c5a84b17962e 0x13745854b9f83aa)) (q (w 0x2ec62408bd09617 0x198a5dbc52b0f59 0xfb44dc4bbb8a56 0x1b0c2dd895712aa) (w 0x4bc4ac81610462 0x26e6176827092b3 0x2efe6508b971c09 0x2f4623b850d0b0d)))) (q (q (q (w 0xca5f6c2d50779 0xe845f64c138156 0x314154803297db 0xaa6172828c8067) (w 0x1ada618c1d712c5 0x1bcc28d4c4f95ca 0x318e03c816e8de7 0x2b82454c06d1151)) (q (w 0x20742c24c7b80da 0x19d240ec97912aa 0x11cc2c2467585ca 0xdcc16c83be9917) (w 0x32762f78614991b 0x1ada655c4770839 0x4c46804caf805a 0x32f602586909963))) (q (q (w 0x1a6262fc12f18bd 0x19e266cc0ef01be 0x33bc1df46798cee 0x33ae0f9859299cf) (w 0x1dda677c9f513d1 0x32c460049fb93f6 0xe6469186f10d2e 0x33ce09087729803)) (q (w 0x29ba67bc1071b31 0x14ac3f14a6f8932 0x34462ae8d269a03 0x26464fa89910d2d) (w 0xa1614482850349 0x1ada689c9910de9 0xf942d640cb8196 0x7544b14d198452))))) (q (q (q (q (w 0xdbc0ee8a709a4b 0x34ee09782a29a5f 0x1bee16f86950df5 0x30724f9ce0f13e5) (w 0x153409785d118da 0x27cc316866e983b 0x7740f287d88cdf 0x222c1cf88728fb3)) (q (w 0x35160fc859293e7 0x22d26a3c12116a9 0x128a6a5c8fb0c7a 0xdec5214a2f945e) (w 0x8cc11a4d578a1e 0x347428186b68467 0x8d64c786910e8a 0x177235bc687121d))) (q (q (w 0xbac14644398872 0x2ac0e48ca906be 0x7ec2408b310f66 0x1b2c4fe8d9283f7) (w 0x34763c588ee86bf 0x1f8c18fc639063d 0x347401d88ff1ac7 0x16f447b4d1d8a3e)) (q (w 0x18bc6c3c8f91b07 0x1f8e28f862d0fc6 0x18b44c185bd11d1 0x1f8c01d86510f16) (w 0x147e28f8d1d0cbe 0x1f8e449803b1129 0x3c40b180270951 0x1dfc4d187890d9a)))) (q (q (q (w 0x260e2928aaa804f 0x8e0b0802302b9 0x2aae1ba836918e5 0x1b1c46880230d31) (w 0x3476393872b12ae 0x1df40b080b70b09 0x36360978c710d86 0xcac0118cbd02c1)) (q (w 0x1e2438d86cd11a2 0x36342a5841d17b6 0xda416b86f10dee 0x31241dc83bd06ea) (w 0x12c66a4cbd825e 0x152c011816117b6 0x1b1c4d688d10656 0x1cac397895718e2))) (q (q (w 0x4bc6248cbd0e4e 0x2f6e6918be28097 0x5740b180490fc9 0xde47144be39816) (w 0x4d6627813498e3 0xe4a3b1c2290ec5 0x47c61f4c4f8312 0xddc4e08312987f)) (q (w 0x23a265ec2fb06c6 0x16f44734d8d8b82 0x17bc2a28bee9b27 0x365e2698b449b2b) (w 0x1dda58bc2ef162d 0x1b0c4f3895512fe 0x366607581a70d8a 0x23526cfc6331271)))))) (q (q (q (q (q (w 0x2356144820504fa 0x646d0c6310ed5 0x166a6d2c015001e 0xd0418a88d50076) (w 0x18bc42a8205002a 0x16f4316886091ab 0x8ec69a4dab90ce 0x1a9452f88cd19d2)) (q (w 0x19543e487310e36 0x36941cf864705de 0x18b43b6862b10de 0x17542f0886b06e2) (w 0x8146d5885d0b52 0x1dec31788551096 0x3c00a886711aa 0x19f23bdc7fd0032))) (q (q (w 0x10ec548467d8912 0x212e4c985548ffb 0xfa242ec2050b51 0x19dc5a6486b84b2) (w 0x264e1028d3e91ab 0xbbc07380fb0011 0x1b0607386c0969b 0x132c05984670391)) (q (w 0x100e23084028167 0xc5a58dc2051635 0x2e62421c84317be 0x1afc1324b998746) (w 0x1a346264bdf864e 0x33a629684ba8d1b 0x210a69ac4410b21 0x541b1837106ee)))) (q (q (q (w 0x14742c84205840a 0x30fa69fc5591087 0x5145024c3f8a5a 0x140432b4a0589aa) (w 0x251617789449b57 0x36be07080f10d2d 0x12ca6d9c0950365 0x16f43b64db78a5a)) (q (w 0xa2e26e828a9b87 0x63a674c4db19d1 0x13120c7c56703e2 0x46418944c58c3e) (w 0x27fe08889fe9b97 0x373603e80830e9d 0x254a6f5c0df0d1d 0x34ca346c4910d1a))) (q (q (w 0x1dfc3528d3392ba 0x7945894ded8f12 0x34ce4f38d329627 0x120e2418489152d) (w 0x122626e886b169d 0x2472435c51513a5 0x8842e6491d8b7a 0x24da2e6c937114a)) (q (w 0x75458e4a978c5a 0x2a5e54b8da8963b 0x9ec14e82a708c9 0xa9e2e08cd2853b) (w 0x2d42232c5cd152d 0xf9425c45cd83aa 0x2d4629c8c64969f 0x4bc5238aaf02c1))))) (q (q (q (q (w 0x37be2f185a69b53 0x5ca538c37114e1 0x33de6e8817719ee 0x33dc08b803702f1) (w 0x37c61a184dd03e2 0xf3c1f984f9146d 0x74c4e4847d096a 0x33dc3fb810718f2)) (q (w 0x1f401b80850e9a 0x1374316892700c6 0x10c6e84a378686 0x348a021c175096e) (w 0xd5c0cf417585b6 0x2a9c369850f145a 0x1b6417782db1a46 0x1ca41dc83bf0e1a))) (q (q (w 0xd5e1b7830913ce 0xd5c1698c0916fd 0x30a43fb87d9077e 0x1c1c4f389570e52) (w 0x44c41d836f0612 0x36c08381170e9a 0x18c445e89c90086 0xd0c26e82091262)) (q (w 0x2c2c6f88911146e 0xbf2021ca97126e 0x142c670435781b6 0x1a4426284c70cae) (w 0x1a9403489550f92 0xdc45238da90e0e 0x12e42d2865f1272 0x4bc10488df1262)))) (q (q (q (w 0x1f2426286528fb3 0x292438386a512aa 0x14e42d389390baa 0x8243ec84f90956) (w 0x3bc41d891d025e 0xbf406d80df01d6 0xfcc32284d91222 0x4bc1778cd30412)) (q (w 0x12ae4e48631117a 0x57401180df1801 0x1c4c36287c91896 0x34cc1ce86a50e52) (w 0x24e41b88a71148e 0x82446f893113c6 0x12d427c812f05de 0x13146cc883a898b))) (q (q (w 0x12ac3208357025e 0x334c45e82ef025e 0x206c10486311392 0x152c2398aec86af) (w 0x8ec1ff81608957 0xadc2dc43ff80d2 0x1c5c5ef86230f2e 0x8e45ff839d065a)) (q (w 0x77c3fb432d825e 0x16442cb855d0906 0x78c48884d903a6 0xd5c0f18911163a) (w 0x78c59143579036 0x131659183568907 0x1dda311c6311179 0xa5c5538adf0c3e)))))))) (q (q (q (q (q (q (q (w 0x37c0268cc31802 0xca40ae81610046 0x25544ab82ef025e 0x1f2438686cb0e0e) (w 0xee41df82b50d4a 0x24c452389e70e52 0x8244e3881b11be 0x206c1ab848304aa)) (q (w 0x2a5c31888bd0086 0x13649b88f308ca 0xcb406f80ef1a61 0xbbc1f983ff05fa) (w 0x240c04e8927025e 0x1341b889390c5e 0x120c2628631117a 0x82446f893106ae))) (q (q (w 0x10c40d82fb126e 0x319a021c8f308ca 0x14a46ed404d8bc2 0x4b403282de85fb) (w 0x1bd435086970dfa 0x1961df83b9056a 0x356a1abc1810369 0xe3c0dd446583d2)) (q (w 0x44c41d438f836a 0x131629284b48907 0x33a238bc3e50089 0x13740b947978226) (w 0xa4418447d98676 0x3ac53948df8526 0x19b24e3c2ef03aa 0x25e411a839108ba)))) (q (q (q (w 0x1c9c01680e3009e 0x29c453988dd0a2a 0xbbc5118add0772 0xddc1cf89c70c8e) (w 0x278e2b18cdc938f 0x28b648d85bd1249 0x240251bc52d0969 0xb541324a498ac6)) (q (w 0x2c7664785dc952f 0x1eba591c54d1791 0x2f2627884630882 0x13e428789c10969) (w 0x18c44464bdf8936 0x18a2600c6471376 0x121c4b8462987be 0x386a604c5910b2e))) (q (q (w 0x10f456e88a50c66 0x208c5498a1d03b2 0x1ebc3ef88a30a42 0x121c240848d1b82) (w 0x13e46ef887102aa 0x319e26f81f11812 0x287421e8a410721 0x22942988a9302aa)) (q (w 0x2834451854512e2 0x13e46338e271be6 0x1a1c0f884df1812 0x29065f28a7692e3) (w 0x226c32d8c1d1001 0x1f8c31588a50c5a 0x38ea5f2c8a3097a 0x22945f288711682))))) (q (q (q (q (w 0x21c6318888d0c56 0x380a5f2cba10c15 0x18bc44a4c098916 0x48a438c87118cf) (w 0x121c3d74c798016 0x28ac60a4c8f8902 0x18bc3f1852b1987 0x225c45186830b3a)) (q (w 0x2edc3f14cdd90e2 0x21c444b88a30d06 0x16423f1ccdd1132 0x18bc3f148718ac6) (w 0x20562a688148fc7 0x1e463c88abd12ed 0x1a4244cca611bdd 0x3f24bbc06f00d2))) (q (q (w 0x13044a4802f00a2 0x268c4aa84a30942 0x15342be877f0efa 0x2a1459540518922) (w 0x14742908893087a 0x191c4b884f9191e 0x228463388a10fc6 0x3f645088971582)) (q (w 0x2282025c1e30095 0x18bc4504a858c56 0x2d7c292843c957b 0x153427c89491126) (w 0x2ec01481629657 0x2fc247402980d6 0x2cac09281cb03a2 0x25544bc8947072e)))) (q (q (q (w 0x160c3bf877d12ba 0x78c55e88950a9a 0x11045e484f908e2 0x13cc21480fd0aee) (w 0x22843f18a85114a 0x1f8c2a68c0080d7 0x319c05dc77d12f2 0x14444a40bf8b0e)) (q (w 0x208c29288930c5e 0x229403580bf03ba 0x3f427c8471150a 0x12143d740519142) (w 0x2b02028c44100a2 0x161c45080fd0176 0x3f427c847103ca 0x1ac02887de80d7))) (q (q (w 0x274a028c8a118ce 0x26c227406b927a 0x2ee03c8afc8137 0x2fe2a784730af9) (w 0x1462ca80510b21 0x17c449d8a870e89 0x45c5b340fd8a9a 0x110608b8cc483a3)) (q (w 0x280a247cbfb1831 0x149455444f38226 0x4e0098c788afb 0x378a2c1c8630e89) (w 0x2f3457d47af8a4a 0x280e05380c48fbf 0x1be41ba89e90ee1 0x2a1633b8bf28ee3)))))) (q (q (q (q (q (w 0x4da543c9770e89 0x191c6ab4aa9873e 0x22241a18818957b 0x2d9e0778dea9657) (w 0xb1a40ec54d1039 0x20b2163c35b053e 0x32521adc80b01d6 0xd0c4dc4bc983ba)) (q (w 0x24c22749b9810a 0x36c0d3444f87c2 0xf8c2d64bf38d9a 0xec40543e38452) (w 0xec43d45ad9012 0x3e44b34c0190f2 0x12444f840f98d46 0x23bc01d88fe8d47))) (q (q (w 0x1a7e34f8a6c92cf 0x27c628e85291a59 0x274a60cc10d19e5 0xee432c82b50866) (w 0x31e66258b77077e 0x19e45480670d21 0x3512454c14118c5 0x7e414d4c63891a)) (q (w 0x160463485848537 0xa5c32a4c699966 0x316a647c375076e 0x1e3262dc1f109be) (w 0x2d7a64ac51d0a52 0xe7c1bb83b7144a 0x4bc52d832a944b 0x60c0e64a5b8922)))) (q (q (q (w 0x306608c8c18998b 0x21123d9c1f30f65 0x1a0c5dd48458a66 0x2e7633b8b9c99bb) (w 0x13ca674c4d91b6d 0x37dc1c144f389b6 0x1c5e08e87168707 0x1eaa07cc37b01f1)) (q (w 0x7ac30e47ab8b96 0x18fe31f8a2a8c3b 0x12aa244c1190911 0xb7403844ab87de) (w 0x7ee2b381fa80e3 0x2c321ffc12b07fd 0x263c5a64a2b83ca 0x2d365ba8c78961b))) (q (q (w 0x31e640c80f31145 0x112c69985d51009 0xdc44ae83cf093e 0x14842ae8d48893f) (w 0x43e0878bee900b 0x1072603c375180d 0x4bc54f82f91a2e 0x9dc56f812d0252)) (q (w 0x2a7c20e85c90b9e 0xbe6240846e84ef 0x195a237c27b16a5 0x239a5a9c64909d6) (w 0x362a679c8f70076 0x4ac6b44cf78d0e 0x2eca698c16302c2 0x35a447e4bb388ee))))) (q (q (q (q (w 0x34c403780690d32 0xd441a7832691fb 0xd46290896a869f 0x2b1a4b5c6851881) (w 0x2ebe0ea839f175e 0x3132620c10b0969 0x306e2da85b31836 0x1b603680f102bd)) (q (w 0x188418e8c8f0465 0x278a119c2f705ea 0x13540f8817700b2 0x2f8217bc145140a) (w 0x158c422431d891a 0x129c6888590908b 0x248c34184d90a66 0x129e47c803b11d2))) (q (q (w 0x129c3af81af19b9 0x23a449184d910b6 0x1a0c1c588f90076 0x23a449184d90a66) (w 0x21c21c5c8f90076 0x134c341853303da 0xcaa1c5c9230716 0x41cf83270466)) (q (w 0x157442142338636 0x134e2648a48894f 0x1c643b3854504bd 0x228c269812f073e) (w 0x266c3bb425f9032 0x377c44444d38922 0x216e31888ba9087 0x24044218819025e)))) (q (q (q (w 0x134c209815e90e3 0x16f448d8dbd18f2 0x1ddc3b486cd1032 0x2494209c8f10922) (w 0x240444488430c5a 0x13645a244d390e2 0x29fa269cd9709a6 0x97c6cc88390a5a)) (q (w 0x18ac3168939124a 0x228c1a188f109b2 0x18bc480812f067e 0x134c19c88bb1656) (w 0x97e44485770d6e 0x249438c84c91b3d 0x126c63c841306be 0x18bc480812f04be))) (q (q (w 0xcfc19c88a31176 0x22242698b2b0686 0xce6316892484bf 0x249212fc25f0b82) (w 0x148427b435f8b82 0x1cc412b4413830a 0x1e2440e42578e36 0x24d2269c6c30d9a)) (q (w 0x18b449a46b784be 0x367a1afc88906be 0x210e35b890f0a9a 0x16ec49c85ef199d) (w 0x25e453683ed0c66 0x210c35b890f12aa 0x4445f588389087 0x21c635b890f01b6))))))) (q (q (q (q (q (q (w 0x24d2451c62b1271 0x102c2bf499b8c62 0x268c4aa877f15a6 0x2b4a205c54d0ea6) (w 0x128420384111352 0x102e2a684910816 0x7f4118813300a5 0x107425289b90142)) (q (w 0x10542088cc7160a 0x24b4571847108e6 0x141427d849111b6 0x15344cd88bb0816) (w 0x243c40c893506be 0x1d844d187650d6e 0xfbc2038cc880a7 0x1d844d1805307ea))) (q (q (w 0x13ec24888db125a 0x1adc487840b0a0a 0x14c49d833880a7 0x1adc48784910a9a) (w 0x14e49a88a3126a 0x102a050c62b1269 0x24e435b890f1606 0x14e40c80530142)) (q (w 0x28635b890f03ba 0x22ec6ea81250545 0xa0412482470e96 0xd7c49a82551656) (w 0x243c0f287f51032 0x28441c80530d6e 0x18c452f88ba8143 0x249449d87690e36)))) (q (q (q (w 0x24d4248854d0142 0x228c11886b7121e 0x20640f287f51372 0x1adc487893506be) (w 0x124422c405380a6 0x24b442d81e301e6 0x24d435b890f11b6 0x210c492405380a6)) (q (w 0x161413085bd0efa 0x331c18a891b03ca 0x21408288650fea 0x36b41cf88191b36) (w 0xcfc31589390a9a 0x24d4029835f0fc6 0x24d442d86b7121e 0x36b443888188143))) (q (q (w 0x18ac49c899b1176 0x243c49a80530fc6 0x88451642498d6e 0x98619f8d8917a6) (w 0x20e428481dd0815 0x28412482611a52 0x1f8c19f862b1272 0x243c49a835f00a6)) (q (w 0x87c24440538d6e 0x23c419e87b110d2 0x320a050c93500a6 0x1adc48742498a3a) (w 0x24945a088a284c3 0x222413089350c5a 0x22ea050c1190142 0x24d2050c0a11336))))) (q (q (q (q (w 0xce648082818c5e 0x1cc409b40a18142 0xd7e0f788a8826f 0x128c24984950785) (w 0x14c19c43ef8952 0x1d5a050c0a111e2 0x1134202433980ea 0x78c59a42ad855a)) (q (w 0x102e2a68834880b 0x10461b482f511b9 0xc9a04fc12f013d 0x11364ab895515ae) (w 0x10721f0c3e10975 0x2b7404f8d1d0a2a 0x74c411843d0772 0x154c2a8805103da))) (q (q (w 0x4bc1cf88350a8a 0x18c4315888d114a 0x1f8c447889d09b2 0x14634389711002) (w 0x1c6c2d887d5158d 0x124460d832b14b6 0x38ec21ec39f025e 0x224c44687e30c8e)) (q (w 0x2b044b8880100a2 0xbac15440518c62 0x11660f68b3e8553 0x2892028c05118cd) (w 0x36bc37a44938a26 0x12a62898adc892b 0x14763ea87311551 0x14f209bc1370f11)))) (q (q (q (w 0x229229ec41f0852 0x18c4315888d0816 0x225402888970fc6 0x26b440e457f8c5e) (w 0x26da35bc7270e5e 0x1e123abc62d1c36 0x1d960ee83770a1e 0x200228ec51d0729)) (q (w 0x22923c2c57f0eae 0x1f8c35387b1984a 0x18b43da8051112e 0x1fd631788950f0a) (w 0xf940e981b102e5 0xe7c5ef84b714ae 0x229444686470a9a 0x224c4e0862b0c62))) (q (q (w 0x225c3c287bd0fea 0x18bc44a87e300a2 0x1ec20d8c57f1002 0x143c1bb81dd1646) (w 0x18bc44a87e30362 0x21220d8c051112e 0x1d5c0d84785873e 0x1ed20d8c57f1002)) (q (w 0x334353888d0c76 0x224c02888970fc6 0x6c426b889509ba 0x15fe47e841c8363) (w 0x125e2a384971355 0x191c0d885d11001 0x2234452889b112a 0x18c4315862d0c5e)))))) (q (q (q (q (q (w 0x228402888970fc6 0x6c604a8aee80a3 0x303a2e8c50f18b1 0x2d342c3475783ca) (w 0xf123d8c50f06ee 0x1a521e2c4c70046 0x15c1294695873a 0x16e233805a8f6b)) (q (w 0x34fa233c5651add 0xe8c3544565899a 0xc621d1c64f05ea 0x6a45fa44af895e) (w 0x6a605481eb039a 0xd1a3dec6851411 0x1f8e0b88173010a 0x3fc466839d1a05))) (q (q (w 0x85c37186e10d7a 0x25cc46e46bd805a 0x1b8e0f18c6d0a9a 0x10f23fac5251611) (w 0x11745d2443d8c8e 0x1f244a3866d15be 0x200638386a512f2 0x95e3528257148d)) (q (w 0x2ad240ec31700a1 0xf82411c1a703aa 0x14c47843e18a52 0x302c3f245299202) (w 0x128e28384a29087 0x1eaa42dc8631799 0x18ac28c487195fe 0x265430f8a568a33)))) (q (q (q (w 0x1574209488d8a9a 0x8e451d82c28827 0xaee1d282bb0be6 0xcba09ac02d0269) (w 0x2062161c05700aa 0x34dc4eb488f8142 0x37b42c0489397da 0x225e3108ade912b)) (q (w 0x23d244dc25f121d 0x29d4263489d8076 0x229653780669143 0xd12333c5330ccd) (w 0x1eec0bc434585f6 0x1bda3ddc33b0fb2 0x225c18247d986ea 0x20ac01d882c912f))) (q (q (w 0x187c5e481009153 0x2654011815d1292 0x255453787890d9a 0x4060f185810efa) (w 0x5644bb84ab0e89 0x27e44a348cd81be 0x29aa4b8cb3311b7 0x215c029497385de)) (q (w 0x2d4c3d849958076 0xc5e08683168f63 0x31121aac35513a5 0x23724cdc38f0156) (w 0x3ac3e049a99a46 0x2e123e0c2ef18be 0x1b14365895d0e5e 0x2b341a449d786ea))))) (q (q (q (q (w 0xe6420849e3980e 0x4cc1fa84c68823 0x29cc0168cb093f3 0xc6c0008a7111ba) (w 0x1a5a504c37105de 0x357c6918133005a 0xca45bf8303060a 0x438d86a514a2)) (q (w 0x2c32194c2ef0636 0x297c183804f809e 0xe7c38d86a51642 0x2cdc42b430785de) (w 0x1f3c1b889a31b22 0xc6c00083951bb2 0x2c8242bc5070922 0x2d7c3e4871b009e))) (q (q (w 0x28961b8839f0af2 0xbbc193804f0649 0xc9644e88e4809f 0x227626f8d351be5) (w 0x9d416a84cf0bb9 0x117437c8a310f42 0xe4433684eb0876 0x1f545af8b730caa)) (q (w 0x432382570f92 0x9d61b882ef0636 0x9d205dc1ef0175 0x20b213ac651073e) (w 0xec40e644cf8a72 0x2a746d941cd8152 0x4240c081cd16b6 0x1c6c0368232945b)))) (q (q (q (w 0x1da439387bf0d86 0xe7c0978c4d089a 0xe7c446406d8922 0x223669c88888467) (w 0x12ac6248cff0095 0x220c44487dd0822 0x12e097831b0002 0x8ce09781e30465)) (q (w 0x212a052c6af0149 0x144c3c84a4988ba 0x1aec3fd4a5781da 0x2e445f688d11596) (w 0x4398871b0d9a 0x311a35dc39f0636 0x57227fc54709fe 0x2f520ccc6c30332))) (q (q (w 0x1cc413247fb8e62 0x1bd41ce8a9684cb 0x29d60938c6094d7 0x1bc253fcbb90b01) (w 0x2abc0c94a9785ae 0x64e077806f15c2 0x238a554c36514e5 0xf2a55ac8f51532)) (q (w 0x12cc62984f701aa 0x191c65a8b2081ab 0x1ca43e48c8e9583 0x14044f386a51002) (w 0xc6c00089530a22 0x20061cf864706e2 0x29dc53885d519e1 0x267c6284acd86e2))))))))) (q (q (q (q (q (q (q (q (w 0x3ac1bd899f8caa 0xde46b6865495a7 0x2b8e19f805095af 0x271c5af81970609) (w 0x29e20cbc37705de 0x7dc2a14a798c8e 0x10a420f858d0b2a 0xcfc08683148853)) (q (w 0x150e2968c40867f 0x34f2577c39f1289 0x29ca581cadd03aa 0x43a582c2ef073e) (w 0x222a087c95512f2 0xe6434a4b098c56 0xd462ae83508d2b 0x2274586c4811a59))) (q (q (w 0xd440fb8569141a 0x2c346f94a0d89be 0x191c34f8545113a 0x137c1a88a0d1116) (w 0xfcc2bb803b1136 0x38f40fb862d1102 0xaa460243518d0e 0x227653084b28d3f)) (q (w 0x142506c71b14a1 0x30c43ff4b0d970e 0x388259ac0db1396 0xfc0284b378ae6) (w 0x2cfe2b98742807f 0x12525b9c2390655 0x21a24ac2390476 0x16c20180c7180a)))) (q (q (q (w 0x1c2c507871c8807 0x31c41e81ce8e17 0x166053805900be 0xefa02fcb531699) (w 0x20f663482df06d2 0xb4c0f580590805 0x1dc41dc83bf072e 0x18b40f18155107a)) (q (w 0x1f7428788210a0e 0x11cc37c870108fa 0x13f4441850b10ea 0x100e297888080b3) (w 0x142297cc3f00a1 0x22341b88771823e 0x121c3de483d8ca2 0x21cc31b8af68f7b))) (q (q (w 0x26b46188ac5169b 0x21ec395872f0d8e 0x1e242a58ac496a7 0x13fc36689d713a6) (w 0x21cc0978399166a 0xee41df82b50c62 0x2084303850f16a6 0x20f44e5811f0ffe)) (q (w 0x21ec441887501b6 0x2ac21ccc0510936 0x222c4a8806316fa 0x220441f812f183a) (w 0x20840f180510c5a 0x30443ee80971c7a 0x1614410847107e6 0x78c3168881158a))))) (q (q (q (q (w 0x4bc71e44ff90f6 0x255453783c49563 0x13fc3c4877d0d9a 0x10bc5588c491106) (w 0x21ec0f1862d1102 0xf143158af6878b 0x9621e2c8890c5e 0xe641e287ff09ba)) (q (w 0xf16444842f0c5e 0x27b227fc705150d 0x14dc25c870587be 0x125a4f6c62d1102) (w 0x152c645449789fa 0x3384010869094df 0x2b14509812d0252 0x1dfc36c815d02c6))) (q (q (w 0x3ac34e8aeb0d8a 0x21d44bb40218a1e 0x25c0f58afc950f 0x161423880b70fba) (w 0x220c43a8a8719c2 0x2b160318129085e 0x189c012893d04ed 0x1a74182830909fa)) (q (w 0x1ca44aa89e712ba 0x1bc2012c3710e4e 0x1a9418288df05e2 0xad45628a870f12) (w 0x22040128b33077e 0x78c01088210c5a 0x21d4441842f06e2 0xad403542778252)))) (q (q (q (w 0x2ccc1df862705e2 0x1cbc182885109fa 0x1b2c4f3869d12aa 0x78c1b886c50d86) (w 0x57413b816280d7 0x474085871d00d6 0x8441089ed01b6 0x2204441887503c6)) (q (w 0x42e1b8842f0c5a 0x151c2a5829506a9 0x2f74509819f056a 0x1dfc36c83b9077e) (w 0x143c34e8aeb0e52 0x1c1425d411d86e2 0x13745fc419f8a6e 0x67a13bc10b0ffe))) (q (q (w 0x9dc08e88210226 0x2204217888310ea 0x42c3ff84dd0c5a 0x44c12c419f90f6) (w 0x13740cf81dd1042 0x22241e2810b0ffe 0x2a92085c62f10f6 0x30e443d419f893e)) (q (w 0x222408588790c5e 0x21ec61c88888217 0x2d345ec42598c5e 0x1d7436681e312c6) (w 0x21ec4ca89a30efe 0xd56088805084ef 0x2f721e2c3710d25 0x208444681dd0f62)))))) (q (q (q (q (q (w 0x24f41e280510222 0x1cc44aa877f0f8e 0x1d743a989a313fa 0x21d42488507132a) (w 0x36c31688811112 0x161c21a81a28223 0x1a74575877f0db2 0x143c0ee811d093f)) (q (w 0x272c41e81131042 0x220c43a811110f2 0x21ea088c0db1112 0x82088c1110c5e) (w 0x860f1850f093e 0x68c2c384350731 0x220c43a850f0042 0x21e441e887b03c6))) (q (q (w 0x1b144c380db04ee 0x1a72010c6cd0f12 0x476362806b0a16 0x14408f80211041) (w 0x22044418875023a 0x21e441e887b0c5a 0x572010c0db04ee 0x36c43d80211562)) (q (w 0x4443ff862f03c6 0x20d443940219112 0x222c60b8c3d0ffe 0x26aa088c54510f6) (w 0x3764439411f9842 0xdc42b987511116 0xd8c4db831284ef 0x2284558811f0ffe)))) (q (q (q (w 0x144316888107e6 0x1ffc4db835e8733 0xe640f281e30fba 0x1ffc26e89e0886b) (w 0x47c0f281e30fba 0x22041f9843506e2 0x25843ff44358c5a 0x1c740f281e30fba)) (q (w 0x15141b88277023e 0x5ca13bc46308d6 0x26dc26e89610222 0x78c3ee87ff0ae6) (w 0x9dc1cc81d303ca 0x11ac23183f3086a 0x13e42788d2d0a82 0x8408585771112))) (q (q (w 0x18b4440862f10f6 0x13744c541118a8a 0x1440f187ff04ef 0x9de13b8050886b) (w 0x1640df81c300c1 0x2a745ff81b70e16 0x18c45988873049a 0x18b4440883f03d6)) (q (w 0x143c41087ff0a8a 0x1cc438d877d08e2 0x2ae43b48955019e 0xed43a2806312ee) (w 0x142c5768951098e 0x31241cc83f30956 0x10d413b87ff1562 0x2204441887500a2))))) (q (q (q (q (w 0x254202cc5450c5a 0x58a030cb4b119a 0x105a035c1e300d6 0x1e042de873b07ba) (w 0x1cd420e847314de 0x1ac077868b0d32 0x142c030812914c6 0xfcc0f18497023e)) (q (w 0x3f444540cf86e2 0x1e0c22f856d12aa 0x29bc0518d2d0efa 0x1d1415a845108e6) (w 0x25dc59983bf0d62 0x1bc0ac802500e6 0x142c0308129019e 0x78c24b811f14c6))) (q (q (w 0x21d426e87ff07e6 0x151431688811106 0x290a012c3710936 0x12d2051c64909fa) (w 0x22240888059004a 0x18bc43d80210216 0x220459b8c36804b 0x222401288790c5a)) (q (w 0x96317887b0216 0x16645083f90201 0xe5c1d78a0910e5 0x1d1433d85ff0ce6) (w 0x21d44c18d2d08a2 0x21e428584fd1106 0x3f628788210a0e 0x2b5a080cd071441)))) (q (q (q (w 0x279c4ae893b0c4e 0x446393872912aa 0x121430e8c051879 0xb6c3ee81eb0156) (w 0xa3c08883bf05a6 0x21d422886f9186a 0x142c27e883f1106 0x404323850f1042)) (q (w 0x2a02088c62d1102 0x33c0308ab9024a 0x13140c284dd0ffe 0xe5c4f981111a5a) (w 0x3f44458af70202 0x142c27e888310ea 0x141c43c850f1042 0x21ec316888107e6))) (q (q (w 0x2bdc41a8e3c80c3 0x33e3ff887b1116 0x278c025863710e5 0x18bc43d88890fba) (w 0x9dc31580ce8097 0x18bc012810b00c2 0x141c43c84f90042 0x2b5402540619112)) (q (w 0x12ac4e982b116b6 0x9dc3ff8ab1019e 0xdc41ba836900a2 0x220c43a806106c6) (w 0x84317887b107e 0x208428584fd09f2 0x222428388790a1e 0x18658780c08097))))))) (q (q (q (q (q (q (w 0x34b4220803d1335 0x12ec262871d0e16 0xbec26e846513c2 0x78c21a87dd0ffe) (w 0x208402581d303ca 0x13e4283850f10f2 0x222401080250216 0x110401e80608097)) (q (w 0x12ec38582fb0e3a 0x27840e9843508ca 0x774410802509ba 0x7943ee81e30ffe) (w 0x309c06040618042 0x2540d6829f1386 0x1c7403f89c4819f 0x25406781b30302))) (q (q (w 0x77441089e10aee 0x137401280ab00c2 0x74c0f187ff0042 0xb42030c1e50fba) (w 0x3314146860905ca 0x376444580610756 0x2ac025883f06e2 0x944f0825110e6)) (q (w 0x2084444862f10f6 0x8426e87bb03ba 0x1f740e981e30ffe 0x305a030c62d03ca) (w 0x1444db81731786 0x74c01084dd00c2 0x78c3ff81e50fba 0x346c23080ba80c3)))) (q (q (q (w 0xec41d5824d012a 0xcec43980cd1116 0x305c1af8079039e 0x74c316883f0e3a) (w 0x78c3ff81dd1042 0x2ee0f287dd0156 0x119405d848512c1 0x2ac03088790a7a)) (q (w 0x18bc43d80250aee 0x77441088890042 0x78c3ff81e50fba 0x18642b8b08804b) (w 0x21e443d863110e6 0x137426240bb83ba 0x9469680bb019f 0x7740f188210ffe))) (q (q (w 0x18bc010810b1112 0x1860308878804b 0x2ee0678c3910f1 0x33e2eb847b12bd) (w 0x18205dc0bb10f5 0x220460e888b1306 0x2ec3ff81910c5a 0x1866968e3d10f6)) (q (w 0xe641f98371023d 0x305a05dc62d1102 0x26dc0bc817303a2 0x312c2eb86bc81fb) (w 0x257434e8d330896 0x1e243bf87310e36 0x220c23b81018b0e 0xdc45b5887302aa))))) (q (q (q (q (w 0x21e46a784dd01fa 0x47e33d8ca08223 0x33845048159872e 0x21d405d8af70222) (w 0x2dac439887b1106 0x21e46a784dd01fa 0x56421240bb8322 0x1ffc1b88b231116)) (q (w 0x42c03082590176 0x12c317887b0042 0x47a07ec0251112 0x222c07e8873075e) (w 0x42c03083711646 0x2224010804b004a 0x16207ec62f10f6 0x3f4558862b15ee))) (q (q (w 0x18412c80bb0ffe 0x18b4440810b10ea 0x2224010862f10f6 0x27ca010c0250096) (w 0x236c42440258c62 0x18ac4458af7004a 0x18bc010888d1042 0x45c1f040219112)) (q (w 0x3ac428404b89b6 0x1f24545405983aa 0x1b6c0d140618eba 0x142030c51300c2) (w 0x86402840bb870a 0x42e1a0805081fb 0x142088c31100a1 0x894028411f862a)))) (q (q (q (w 0x6b6189805082b3 0x1420dfc33500a1 0xc6402841198232 0x48e17d812283a3) (w 0x14208dc11b00a1 0x41402841098212 0x4360868050820b 0x14208ac11500a1)) (q (w 0x4840284219861a 0x89619e80508243 0x14210fc21f00a1 0xccc028424d8662) (w 0x9661bf805084a3 0x142110c22100a1 0xbec1a642298452 0xa7e17d834684ef))) (q (q (w 0x8ba115c2fb0455 0xbec13f422f85f6 0xad6185805084ff 0x142172c30f00a1) (w 0xe1c028430b8712 0xc3e34d8050861b 0x142188ca9d00a1 0x2acc02843139692)) (q (w 0xc6658a8050862b 0x142198ca3f00a1 0x2d5402843339676 0x5360a68050866b) (w 0x142116c22d00a1 0x2fdc028433b9702 0xd066418050867b 0x1421a3cc4300a1)))))) (q (q (q (q (q (w 0x325c028434d8b36 0xe16637805086ff 0x1421c3c86500a1 0x21a4028438996fa) (w 0x4fe09f80508733 0x1420ffc1ff00a1 0x2d6c02843b19aba 0xf8652e805087bb)) (q (w 0x1421fcccdf00a1 0x32dc02844259b3a 0x117e6de8050886b 0x142230c65d00a1) (w 0xbec70543818702 0x13c617d88b6893f 0x14229ecd1900a1 0x6940284285850a))) (q (q (w 0x150665e8050834b 0x2722b6c76300a1 0x27fc028409d85f6 0x166e6e580508ae7) (w 0xe3a244c48900a1 0x2754028438f85f6 0xf8e1f180508bff 0x142113c22700a1)) (q (w 0xbec00946099832 0x19766a380508027 0x142124c24900a1 0xf4c02840a18142) (w 0x19ce447805087a7 0x14217dc2fb0fc5 0xc5c02844af895e 0x1a2e5168050862f)))) (q (q (q (w 0x142349ca0700a1 0x122c0644051867e 0x23bc31688e8867f 0x19b452489468917) (w 0x82c184466d8c8e 0x186c21f85ae8d37 0x18fc32246b18bc6 0x122c01d88f88c7f)) (q (w 0x1b6e12c881c8d7b 0x28da382c4cd1139 0xda43ec470b89b6 0x156c290829a8e3b) (w 0x255436388a48537 0x2e2a2adc7270e56 0x25e43c487211966 0x323436186cd09a6))) (q (q (w 0x37416644d397da 0x95445f866e859b 0x2f7449a858109f2 0x1b342698789126e) (w 0x235c494855b00ce 0x187c5e44067859a 0x279c4ae889689a7 0x1454275884a8ab7)) (q (w 0x1c860f68c5c89d7 0x25ac6568bd71911 0x14e01d80528e6b 0x28ba0cec57b0339) (w 0x165a3b1c9e71346 0x23723c1cb3d1bca 0x2eba3d8c2ef06de 0x18861cf88dd0c42))))) (q (q (q (q (w 0x14340bf819d0b0d 0x153c4f489d30da6 0x255c5f38b8311a2 0xd9c36286c3130e) (w 0x23ec5da8c6106e6 0x21dc3c480db1186 0x20b40f18bf30faa 0x36c4168823073e)) (q (w 0x128c1be419d873e 0xc9c5c1834f0c4e 0x1b1436189a312ae 0x2ed46308acf0526) (w 0x23ec06d877111c6 0x24021a7c19103c6 0xdf61b8836f099e 0x195c56f843b0bb9))) (q (q (w 0x199c48044cf86e2 0xd8c1b78371105a 0x18b42df88f88a1b 0x240a333cddf10f6) (w 0x18b46c347bb8c56 0x23e23f1c8ff0fb3 0x23da411c62d0b7a 0x2d8a333c8ff0cce)) (q (w 0x28645118a3909f2 0xdc43dd839f0c8e 0x42c177849f1202 0x18c445682371526) (w 0x21ec26f862d11f2 0x199e47f86670d0e 0xc3e1c38dcd061d 0xe1e47f8ddf0ccd)))) (q (q (q (w 0x8c40f289b90fd1 0x23d41778579159a 0x23fc323839f070e 0xf12187c8ff061e) (w 0x23fa2bcc507144a 0xc3c3f146679046 0x15e458588e2861f 0xe1c47a88ff02aa)) (q (w 0x2c2c22f8d82870f 0x18b447c830f070e 0x1a5436f430f91fe 0x23fc18787ba870f) (w 0x23e42778d82861f 0x240424d88ff0c5a 0x196c4804695861e 0xc3c34a88e311fe))) (q (q (w 0x196e31888ac861f 0x23e234ac8ff061e 0x23fc36fc62d0b82 0x67a34ac69510f6) (w 0x67e28383c506e2 0x208e18583550359 0x249241ec35502f1 0x8dc6da483f983a)) (q (w 0xdec3e0484b8462 0x25fc26047c183ae 0x66c01583088983 0x3242015c98713ce) (w 0x300c5e7419b8cfe 0x21a604b8bf490cb 0x223e34b87db0de9 0x221a44bc53717e1)))))))) (q (q (q (q (q (q (q (w 0x1b24635489d8c5e 0x12d41e780db082e 0x1f7455c83f30966 0x7c40f984710ffe) (w 0x18b444085910b1a 0x1a1c26c889d10f6 0x2c0c43944b3910e 0x7c40f987ff0c62)) (q (w 0x27c429684810b2a 0x136434384b309f2 0x14b425946c9910e 0x2c2432886c9111a) (w 0x14ac25946c9910e 0x12ce44386c904be 0x38f2364c62b110d 0x21ec3168881183a))) (q (q (w 0x221a3eec887113a 0x84444748a18c62 0x2c14697897901ea 0x4c409982c10e4e) (w 0x1ec4177887f1092 0x1a04586849f06de 0x1ffc450887313e6 0x1b244458af70fba)) (q (w 0x21ec43a888303ba 0x843168881113a 0x84644384b310fa 0x208429c87ad0cdd) (w 0x12cc43e80210422 0x21f40108681110e 0x1842108c8870966 0x1eb4229846308d2)))) (q (q (q (w 0x221c34082110bc2 0x65c09a44538cde 0x25745198c510606 0x1f3c3e8823b0d4a) (w 0x191c4a38a390faa 0x126c441888b13e6 0x8442a2889d10f6 0x221c1b8862d1102)) (q (w 0x21cc17784531112 0x5543188b0d0c56 0x20d44454135910e 0x21ec43982110a8a) (w 0x222409a87ff113a 0x21f4108856908a6 0x18c444384530042 0x8443e8687110e))) (q (q (w 0x24ea09ac88708a6 0x221c317887b0922 0x84609a88791466 0x14c4a38025110d) (w 0x19a409a887910f6 0x114e2468cea804b 0x8443e8889d0049 0x94364888a804b)) (q (w 0x8460798c6a804b 0x11a6047811b0375 0x13a012c0250805 0x10f4029404f81e6) (w 0x18b4440813510f2 0x10f41a887fe887b 0x221c010887d10f2 0x1b2444581351802))))) (q (q (q (q (w 0x221c71e889d10f6 0x7c43438590887b 0x13b459787ff09be 0x223428986570f8a) (w 0x222c323843d1042 0x221c010887d0d92 0x227443d8c0100a6 0x4d443c80250a8a)) (q (w 0x10f666d8052804b 0x18bc5a2887b0216 0x208426f813510f2 0xfcc52a8e3c893f) (w 0x1ffc0ea862f10f6 0x208409a8879093e 0x2c1224fc62d1102 0x127c44344b386de))) (q (q (w 0x1b2602d81ce893f 0x4d443c8351110d 0x1f7644e887a86a3 0xa1a1a8c49f06a2) (w 0xf441e18649163a 0x1e844d1895d0942 0x31340708daf0ec2 0x3861f984910e82)) (q (w 0x8ec31589f30655 0x1c6c318887301c2 0x124455887770ed2 0x167443a888310f6) (w 0x14c42908d2d08a2 0x2224443862d1102 0x9427c849f0a66 0x4d443c83510ffe)))) (q (q (q (w 0x221a012c8870c5e 0x9443e86510042 0x21e402987dc8043 0x1e12010c021026a) (w 0x215c0294025871a 0x11541b8805e81c3 0x2a942d08d3280bf 0x257428383710896)) (q (w 0x21fc2de8402826b 0x3b430240218042 0xa1e02985130922 0x349a1a8c5670f1d) (w 0x122a1c6c78d0c5a 0x15643c643d18b82 0x112e2de86bc8807 0x33cc3168ae3182a))) (q (q (w 0x259a22acae3182a 0x115634284551776 0x305224fca1112cd 0xe0449b452195c6) (w 0x127c295852110ce 0x205a27ac4f5073e 0xe022d0c5ad0a42 0x17da1c0c8670a56)) (q (w 0x2f9c31089fb0aa6 0xac41c08937073e 0xd8c29088670662 0x25544ab81d5025e) (w 0x127c1cf89fa8703 0x27d43d483810916 0x255c4aa86c71a4a 0x13d4393872b013e)))))) (q (q (q (q (q (w 0xd8c18d800103aa 0x22a204fc03b025e 0x16821c0c8370a42 0x11541858381013e) (w 0xc3e187809f8fc6 0x5ca1a0c52b0681 0xd340f8833312fa 0xd044b384df130a)) (q (w 0xc3c01d809f044a 0x89609783b4813f 0x14ac187c6831985 0x4bc6cc88368667) (w 0x1e3440b848708b2 0x13c44918bb1139e 0x14ac2bb86850f16 0x136c04e8d8e8683))) (q (q (w 0xcce19989190682 0x14ac199830f11fd 0x18b4225409f813e 0x27e04f8cf312ce) (w 0x179c30b430f8cde 0x236423189608667 0x73c0c281810aea 0x21433741c7838e)) (q (w 0x25e415e8a508683 0x14a15ec3a512ae 0x1a5c449434d819a 0xfc46c438198f6) (w 0x219c652831107c2 0xf4a1d2c24d1ac2 0xe961d28d650236 0x84040807b11b1)))) (q (q (q (w 0x112e3e68656876b 0x36aa1fcc3f90041 0x76c4af44558c92 0x8d453d820283b7) (w 0x2d7c22a87450b3e 0x2a3c1fd8a4715be 0xdc432389e712ba 0x39c07d82ef0922)) (q (w 0x11e405a84168407 0x1b743a283c303ce 0x26ec6588551097e 0xee41db8b211a86) (w 0x1c4c39c87610f9e 0x3ec07382030e52 0x191c596849106e2 0x10e205aca35019a))) (q (q (w 0x23b42528adf191e 0x27f439487c90f3a 0x1c344f386a50dda 0xf1462885010a22) (w 0xdc43238a35016a 0xec3f440b58922 0x189c56440cd8fce 0x16fc2778cf283cf)) (q (w 0x23e41878c650a56 0x38043f442038c5a 0x254c38686cb0422 0x3404471845f0a1a) (w 0x80c010809f0bc2 0x196c34086951016 0x1bc43187de813f 0x26b40b1815d17a2))))) (q (q (q (q (w 0x8846c142038d96 0x1b7c010862d11f2 0xd8c1be8662846b 0x1f6222ac2350d02) (w 0x240a22cc6810f5a 0x279c394862b0f0a 0xd6c416830908bf 0x8d422a84590a72)) (q (w 0x22b404f88f50412 0x23d211ac6950c62 0x18c4456809f08be 0xdf41ad8a7288ab) (w 0x240c571839f05de 0x23d40f1862b0b8e 0x202c31888ad013e 0x1b7c01085390d2a))) (q (q (w 0xd6c22a830488b3 0x18c445682ef06fa 0xdf629c882d0d2a 0x12b41be8ae3023d) (w 0x8d436f802108b2 0x9ac120874e86fb 0xa140d28d5506fe 0x1a0442a8ae300a2)) (q (w 0x30346bd8a5280a3 0x288c06d835b0462 0x198c2f38363160a 0x215463289c90cbe) (w 0x27c47a81e30d02 0x14417786951016 0x18c4456823506fa 0x18fa028c6df0042)))) (q (q (q (w 0x1a0432081a58f5a 0x3432028c05106fa 0x1c6c35289790576 0xbbc3ae87530eb2) (w 0x256c09581271086 0x11443158903073e 0x20b429d85271752 0x3cc1b7836506da)) (q (w 0x23e40f188c311f6 0x238c31888ad0c5a 0x23d434a880b00a2 0xd8c3aa84f9013e) (w 0x1e4c1ec85a2846b 0x1f944318759179a 0x168a142c12b0a9e 0x302c1ed87590f26))) (q (q (w 0xa141a7819c8577 0x198410485d50576 0x44406d839f12ca 0x8d457181ad0a32) (w 0x1a0446188fb0b32 0x8431888ad03c6 0x238c31688f90dbe 0x23d434a880b00a2)) (q (w 0xd8c3aa84f9013e 0x67470a88f6833b 0x11142d3419d86c6 0xf3c01242358bc2) (w 0x202c47a89c90b4e 0x2ea2142c8e30d2a 0xa1441683830a4e 0x1a042f087ad046a))))))) (q (q (q (q (w 0x8431888ad013e 0x8d60ce80510dbe 0x1c3436289fd17c5 0xa1607989530ec6) (w 0xa1457184e30c89 0x14ec2938ba908a2 0x22b40f1868111f6 0x238c36f80210c62)) (q (w 0x23d434a880b00a2 0x8d447b819d013e 0xf6c42d428589f2 0x944b28bb507b2) (w 0x1eec07681e3073e 0x13e4142882d004b 0x18c445688c311f6 0x27c47a86951016))) (q (q (w 0x238c11a88f7033a 0x142401240ed80a2 0x18c445688c311f6 0x1a54405805111c6) (w 0x23dc0ce809f11ea 0x2c144e44025846a 0x94416830b01e6 0x238c0ce80ed0eaa)) (q (w 0x78c31888ad00a2 0x27c47a86951016 0x14607989ee804b 0x1d0a04fc02511fd) (w 0x9cc01040ed83de 0x8861108020833b 0x6b211ac105023d 0x12143c64273820a)))) (q (q (q (w 0xe2461783dc850b 0x1f401042bb9662 0x25742258c5080fb 0x44c385434f93ce) (w 0x9be137802086b7 0xefc1cd82d90ded 0xdf65f68d050772 0x73c0e580a71b91)) (q (w 0x32e01680ca86ff 0x19b21c1ca2912e9 0x383440643d992f2 0x7643f943db8c0e) (w 0x1e603c8631106e 0x24d4222c4911535 0x273449b896711fe 0x316c06d8119106e))) (q (w 0x63c17b807902de 0x50c128863703a6 0x45408288d880f3 0x50c128816f18b6) (w 0x31f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,93702598165064096694992915),(2,7563957791726800871560),(3,1139547610292101333),(4,51509329287318229683920247373133037572),(8,119860593524869),(9,702645114753835061),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1376296),(17,1261025489527685125),(18,139104932773974),(19,13023815693936053395461),(20,693328631907169929454030012421),(21,1032460128606800371649442119685),(24,129659803073003585993244677),(25,515044718533180521813973803150),(29,16979255381),(31,103366442131508),(32,125908309803157),(33,139649050722388),(34,59243416400319521383055493),(37,1013427027905290373),(38,9335083946569658286237),(39,93694924242954495960981525),(40,25691887514817985297719318),(41,8322211925),(44,11807303344999421419545),(45,15436669071),(46,7969822193993922060423),(47,7708107968795214563182757821194272),(48,37782068079683264107937804),(50,29233154995240032919033185300244865282274670821380),(51,8052730660229118212299733325815833),(53,170158797820741757707687475583432677031944),(54,2576175536713327825010979210862617),(56,279245718563242001),(60,68008829564299532342558753),(62,84121834545192),(69,15385147562957692182545),(77,71334740861516989099909253),(78,1139537709519003701),(79,16980295766),(80,138548733771828),(81,4612122919274396745760),(82,1765453937969848326),(88,8301967182757513920662),(89,549710667369788644338594611334),(90,21104029996755581542471931146107527192),(93,103915459944500),(95,1585336894333091919),(101,25388807397082652425232390),(102,1139528367697166352),(103,309515538777373061912037949457),(105,7969822190145161552008),(106,549711876443434445572976844934),(107,9445881507353825247377),(112,4685909891720541560860),(114,139103590449189),(118,8191286718313780134033),(123,125359358795872),(124,68725181423645),(126,95119098552372),(128,766327097911185280972303819458501807324530577977291014168),(130,84122639949876),(132,86321663205428),(133,136901614051380),(134,117107988783156),(135,124826276911211769093611602),(136,103366442385460),(138,84122639835188),(140,117108257234996),(141,86321663090740),(142,382498151756759435198178190407809466834964),(143,101166076821556),(144,117107988668468),(145,5756068780064155664437),(154,15385147562959034818613),(155,1589823998936817681),(156,25994340335139282386731012),(159,65289927187891973176582196),(164,8191327264457945718919),(166,118208037281844),(172,828757449729155124),(186,14905446627756126642193),(199,68008829582313930919821364),(201,3726481021159518445573),(202,139103590686877),(203,940927521831035338323241902109),(204,1020159309868096155331860832278),(205,140202833731774),(206,828759099466383400),(207,15385615950514420883509),(210,9445872513348978540757),(211,1261023840260243476),(212,67103057689934427164221585),(213,1139528917520195737),(214,103366442254388),(216,7674624745370176069774),(223,136901614297140),(227,2832532237544099498029195541210098614496510086),(230,9408839372927153684625),(232,846777896022474804),(237,309517654397557389162361102353),(243,27808430027330176501858324),(253,68009715035036669172654216),(254,15089819494550180372486),(255,1153060607123234868),(256,102814404739219),(257,71282427402458384661454701247846359060),(258,117108928127037),(259,15237573608719084118071),(264,1261054628464893969),(265,6247244631740855176926266120110086),(266,10773348927599370633253),(267,10773348923201055662084),(268,103916265185332),(271,92919806599220),(272,125905154768936),(274,28412966809694823700963348),(275,15369347124),(276,125905155432500),(277,774711505958502453),(278,8412544052311901675572),(279,1026915284114505781),(281,4685909894469454848025),(282,828752501658509364),(286,10847144907794660253702),(292,1013430326977044532),(294,101717107875892),(295,1035923583082487942),(296,101717107744820),(297,1035927981531652230),(299,15975159623998408925225),(300,103916399468596),(303,138555177050236),(304,16912449632),(305,309517049676330112222436499502),(306,1950111969126514713),(311,828753601908244520),(313,846777895284269108),(314,4686036000754431860777),(315,1116994423688986677),(316,990910679572783257),(319,138551149953077),(320,16913195132),(322,1117012568382734481),(323,391859900516638745),(325,623997043697225916067610132633),(326,102266259734690),(333,1148541614735728785),(334,1153061158020030629),(335,1116994424628641845),(336,9445868003702574022860),(337,4685909891718528278550),(338,131401304367238),(339,16711139369),(340,102266460979345),(341,8744747577974843482260),(342,138554371768461),(346,103916265316404),(348,4685968444562810036279),(349,631412290155629643059306758196),(350,15237582629110666403887),(351,1216014784571498502),(352,4685936917164583174191),(353,855785096552194183),(354,1035927981732978822),(355,105016045478050),(357,8818507533770757832839),(358,3468379716619109343251),(359,16644866151),(370,103914923008052),(380,8781663611061588770958),(381,5030572426814613989120105539313717),(382,9445746394417000456352),(384,11363464595622852853780),(387,1072094460589134899425434697752),(389,139100905775156),(390,139100905906228),(391,1139536065151549495),(392,851275997957562420),(393,846777894210412596),(394,101166680801332),(395,959370085729984564),(396,9298019301843981729844),(398,8301823051074750234764),(399,16644866263),(402,1139533865390080096),(404,1072088114281993254781722206246),(406,255044967753962742426009722905),(408,1139514621251829812),(409,9445872507300859191472),(410,1031425479670800436),(412,29319919527894322736472084),(413,1139542110049198132),(414,7859141733400089698356),(415,7563957791725995524232),(416,125354594410633),(418,833265997897203765),(419,1031425480274780212),(420,153933305790481),(421,1116994424628510761),(422,572010484829167671),(423,1032507282617142331669230313525),(424,9445746396615620690065),(426,86321931657268),(427,8117288054694178087052),(428,126941712344346214680379418),(429,123709353599129),(431,828746454008995975),(446,123624471543818437576171552),(447,614085361879020638540900999300),(448,435607955214782188189993338397725831610374),(449,38387896201690914952224790),(450,959351393092788276),(451,262473513798528459466831339524),(452,9408636703796895031348),(453,1139537164662710374),(454,119860593524838),(455,623988277066311086771828523061),(456,1720444885033271351),(458,14093884498192760496183),(460,1121513416210718772),(465,15385156547615750807578),(466,9150440845105794621492),(467,945882303675396962261567692846),(469,140200551743650),(472,5608481308422950846488),(473,76774980719648480066453646),(474,1116972981668618280),(480,999917878962151559),(481,32039855016569794759639046),(482,563000536660877332),(483,9150409305613543809165),(484,216060880781411),(485,887298196832829572),(486,589328980125787105439928926342),(488,14227767337),(489,824251650474549300),(492,68623971457932995598547970588594946110),(493,123155772538913),(494,9408623198495906701364),(496,846777895552704564),(497,1062975419899224116),(499,116561924366468),(500,125358017388676),(501,125358554259588),(503,102762605791365006471888902),(508,1031427681042202664),(509,15385134050509878386741),(511,3800277004653611393031),(512,117661570228358),(513,9150598493086072553676),(514,12987070831176964505625),(516,4612077878327904739353),(517,4686035998007800291353),(518,122113314269300151577575456),(519,136899399237656),(520,562982392705581078),(521,15101288605),(526,15053020595190753755202),(528,923326993851793540),(530,55617007907890002828402740),(531,932334193106534532),(532,5192920848324896140774745310879897),(533,986377388634980484),(534,1139534415078359193),(538,1031440875249762356),(540,1639370194458026028),(542,47834460495901),(544,8117540287059971874949),(545,4685968444013389733913),(546,4686035992510107721748),(550,15237402456538739040278),(551,71334740884036637108084869),(553,1153045214564941969),(557,115465033918169381509677135),(560,1139527816062410804),(562,999920074092650643),(563,9445881507354093674656),(564,66497856775238581174181940),(566,8818584112558756855958),(567,138551150108828),(575,262472305868950137102397882384),(577,9371905340287721914396),(580,9187505486530654273588),(581,14227914836),(583,9335079445721897279620),(585,4686035991408582983709),(586,17614360242809067532637432951517421589),(587,4612122917624860950560),(593,12544348973407935283220),(595,9445746396066469290144),(596,38388006841621861051400221),(597,436896997912608790),(599,69219010019235597269631028),(601,4685720721840937345044),(608,846844077627690171988894261273),(609,8265100695865148883040),(610,986407079945412756),(612,11437553330685045284889),(615,114861382656092462492590124),(617,563003286044172317),(629,2535563672762512274618839613325341),(630,3449173),(631,139104932896980),(633,8301994186211859808392),(639,56826647010265992777517147403539652617),(654,38388006895679899986894865),(655,1153060607929049304),(660,138552828133500),(663,1013428127953821748),(670,1062975420436095028),(671,8781690628261239111817),(672,6789090938593217060916),(673,1013428677709635731),(683,311992929976338370547801489474),(685,15385147566804842225684),(690,9445746396066402181280),(693,136354408882380),(694,125908376657972),(697,68008866462291280396353588),(700,314474552489405253586629599256),(702,122060489269405),(703,46525130010744942251767831228198420505),(705,2150158270771006118240176891420676),(717,959370087072210996),(742,238710573406298120),(744,12987070831176628543513),(745,3579091739246187642912),(748,1711436586065633325),(750,1639370194458083372),(751,136354543165644),(756,1139529467276009619),(758,16644890750),(763,1648378493358686254),(764,140203236532407),(767,959370087072161844),(768,1139534415682830481),(772,959348643239198744),(773,1144045712428351662),(782,67102135271651103778979985),(785,139654687866934),(788,8449622214436684669076),(801,38387453493361538668937248),(813,136903559659574),(814,1031441425005322292),(819,14362124374),(821,14093884496543895789647),(822,63473212974266446591045718230008610878),(825,138546787024920),(826,1062976519612522641),(828,9408979010358152020125),(830,8302034751047588880529),(837,631416521395998294261552521268),(838,26297272838395678129823769),(839,1769950938648330244),(840,1787965337157812228),(841,990910679572783156),(842,14362550358),(843,1823994134176776196),(844,1842008532686258180),(845,11363464594522804396052),(846,15385147558008749203476),(847,62871005538427247334113413),(848,1769972931565568044),(849,4612077878327770497053),(850,3547445),(851,4686035998007800537158),(852,126035017979635242799349786),(854,3318029),(856,1153047412446986404),(857,3481873),(858,3547409),(859,11843381705806361255968),(860,3252501),(861,71947041447395284874821469538634432537),(862,1139537163924963430),(863,2629943),(864,14647097636781151133702),(867,3449113),(868,8486502182437828952214),(869,3514649),(870,3547417),(871,3186971),(872,3219739),(873,3318043),(874,2629917),(875,227799103071384259407772860436),(876,3514653),(877,842263300809064500),(879,136903559659561),(880,3252517),(881,314466089639624969573263155222),(882,17114791977),(883,3252519),(884,140754468700333),(885,3350823),(887,14499618272979467206722),(888,1783483730447679532),(889,2515281262251981731506388558430236),(890,1819512527466643500),(891,1842030525603495980),(892,14942340130748496445506),(893,32038674262801896899411984),(895,1176501089039917271056484411686916),(897,11252991316006586122306),(898,69219305198682468769243342),(900,4611965271844411719712),(903,68007870329103000978653317),(904,136904500314208),(906,3137847),(907,69218862224589580804358277),(909,3547447),(910,1842040974185308206),(911,3210116305033915244569),(912,1153045214564819101),(913,3187007),(914,1026900988382969956),(920,3547457),(921,3318109),(922,1139534415213011132),(925,3449161),(926,1441220604396281881),(930,14610298737421724516418),(931,3318111),(932,954843394345042004),(933,1134987379439861884),(934,1143994578694602878),(935,963850593599782998),(936,117110270566547),(939,193520556818449),(941,563000536660877337),(943,1139547610023633044),(945,15384998935372755279892),(946,563003285104361501),(947,3514711),(949,819735405523927094),(950,1035908187637710950),(952,117108525670452),(953,684627416702812184),(955,1540287703248683030),(956,1008886589873487968),(957,1335320),(961,633901773822803815281433641120),(962,11806488217657130016797),(963,657604719426961424),(966,136354073264332),(968,27808503967441504128147476),(970,3449191),(971,1013427027301343385),(979,38388006882169101574660118),(981,4095636594410358423596),(982,140754468774108),(983,8080633258976881049740),(984,2287643992258695634966),(985,1013423728363749521),(986,1035927981531652233),(987,9445746397716005191887),(988,1139534415280119956),(990,1139534415682797773),(992,37782510923150869070585881),(993,2213848007116409045024),(997,3137877),(1004,136904500232278),(1005,1720444882952609847),(1007,8032705751221024314995692940820509),(1016,1955571067137260986388),(1018,8080633274370245238932),(1021,238057085698080),(1022,2211045119104011747347490360803356),(1024,2576175536713807476393939015475225),(1026,1153045214363517085),(1027,12544240884268098887705),(1034,38388006895679900456771609),(1038,103365100077108),(1039,1265562078530797588),(1041,1139511871331835956),(1043,16644497449),(1044,27808430103891370167140360),(1048,76774980719650129333895310),(1050,4686035996358532849689),(1054,65288783381671362859958324),(1055,623991297720490994134877134873),(1056,139653412798505),(1058,1139534415212552337),(1059,3579051193653321211912),(1060,1441205211233746973),(1061,9150657026126594252839),(1062,15384967400829514850324),(1063,139103322087600),(1064,11807303344999421444116),(1065,1139534415213011092),(1069,21103644608692608973194863281422131204),(1070,15839568035),(1071,15053034108739421585474),(1073,14647012062339038109700),(1074,231979223061511774609214882860209876081912074664460292),(1076,7674768868804790558865),(1077,20771337599841348607198328976205774877),(1078,1878069770868924493),(1080,2576140869556192473976843096408108),(1083,1720444883154198590),(1090,37783433323425292444385340),(1096,1270064574820999191),(1097,122113314269300151107788832),(1098,309514329740872973494287368224),(1099,64382863906313925882445969),(1100,1031444175731146957),(1101,138555176222816),(1103,1400652473018236964),(1105,138555176239228),(1107,1153061706299728048),(1108,1139528367697264668),(1119,140204712960220),(1120,139102919516317),(1122,38388006895683750760792096),(1124,4685909893919564873760),(1127,68010047175511386971357332),(1128,1396149973036507155),(1129,67405252188283597323616392),(1130,140204712960188),(1132,136349240836228),(1134,2287666511357552099350),(1136,12987079838376621940768),(1142,1531279404348096532),(1150,123622995615119366364069913),(1157,1396149973305188390),(1163,15385039467769401614361),(1166,139653278580839),(1168,1013428127954239645),(1173,139654687866921),(1175,1531292598890307652),(1177,1531292599561445461),(1181,1540287703718486098),(1182,12618036870511105556559),(1183,9335169523761287766069),(1184,29319919473846178935898120),(1185,9445868003702573760684),(1186,4611965271844411670550),(1187,1720444885033271358),(1188,1540282755446382614),(1189,563017030140674077),(1190,1720444882952806462),(1191,42207532655818064223487422742362464392),(1194,3383639),(1195,3383607),(1196,589329277375936477927898816520),(1197,25691961310803128658108438),(1198,3416445),(1199,37782916796576829731733536),(1200,7674552683927042113669),(1203,139104865665236),(1204,115465033918153988346667033),(1206,12655038443398636167190),(1207,1116976829422428209),(1208,38388006895683748747452441),(1209,1387177408398270484),(1211,1787965337627672585),(1212,3383679),(1213,3137917),(1215,1387154318519672857),(1216,1139547059999383758),(1217,140202431127709),(1220,2892061),(1222,9445746397715736682656),(1223,67),(1224,1002816059063645395572853194758),(1225,139103590449315),(1226,1531277205459083284),(1227,3137889),(1228,1724931989905735712),(1230,15033884768),(1231,37783433354932895636430868),(1232,38386604889072259125649433),(1233,3416405),(1234,1445730799080120340),(1235,16980418756),(1236,1000287590490664064107017404438),(1237,29319919527919614859722784),(1238,3514721),(1239,2892097),(1240,1445708813008764960),(1241,29319919473862673959354400),(1242,32947139744644019507281964),(1243,101715093651496),(1246,1531279404482338836),(1247,262463237744567271133242507268),(1248,689132662241525788),(1249,8191061518541202309262),(1250,76170591772475986719899784),(1251,38388006936194704312893469),(1252,16711139414),(1255,139103322153113),(1256,123314344747336099095494722),(1257,262470492037476332793191841836),(1259,1265580220942229536),(1260,1139534415614607388),(1261,193520556802065),(1262,77380403053827703516528797),(1263,140202833838225),(1266,8302007711856162185364),(1267,3416373),(1269,1387141674538803220),(1275,12282167320),(1276,1540282755446136839),(1280,9297843613625530097688),(1281,7674638256168252833927),(1282,123709488152729),(1285,17114792038),(1286,1950092727203307558),(1287,8117526762517664342163),(1288,136903425769556),(1290,1338760365869130634451910846971913),(1291,1391681012522254396),(1292,38388006873147058443141158),(1293,9187433413538822389784),(1294,1121498015665127448),(1295,1396185707164614694),(1296,226503556562976),(1297,4685743240939793858592),(1299,4686035995257343541280),(1301,436899745416683537),(1304,274854729019115366590001463342),(1305,3449175),(1306,4686035992510108131383),(1308,38387896201690914952200230),(1309,14094708658021262041135),(1310,1711498158918287452),(1312,37782916638933248909770774),(1313,37783433305411993916112928),(1314,37783433305410893599178784),(1315,1387141674270367780),(1316,274854728797776962301364633666),(1317,16644890678),(1318,11437373169107428777991),(1319,1441221703438303264),(1321,1139514621251829917),(1323,37782141979262194819506201),(1324,14020088513050138288205),(1325,26297272838396777641328665),(1327,1396185707164639270),(1328,1031444175731146949),(1329,423386195876323335),(1330,194067963543584),(1331,3579091739246321958944),(1332,11363757346091440709657),(1333,8194885793540530644027615652159513),(1334,1540282755446382662),(1336,4611965270744698748960),(1338,10330613560679451492371),(1339,4612235516959716245536),(1340,4686036004052832485408),(1341,3800421137435417001991),(1342,1139532766214004893),(1343,38387453493361539474243616),(1345,1531279404817883218),(1346,140204712829133),(1348,69217054268010726790176788),(1350,9408839379524223475862),(1351,15385147574503235821645),(1352,2150173130585465956269840052797468),(1353,136904298659993),(1354,15369273413),(1355,14610298719827592052753),(1356,563003285439946777),(1357,4686035991410394767380),(1359,15089828501747556081668),(1360,1143993478645817425),(1361,1711436584052219964),(1362,15385147560759206117436),(1363,141303955308668),(1364,2287662006658413101076),(1365,2576175536713622981926657091674158),(1366,16980418724),(1367,2531609),(1370,67707742059714627722715161),(1371,104466222637213),(1373,77380403053827704187617437),(1374,38388006895683748143300637),(1375,1261030437799796756),(1376,4686036005152478371862),(1377,1540300897656692758),(1379,1720444884832075831),(1381,10330424401798990340103),(1384,25388475337673277540737030),(1385,37783433354930146722947097),(1387,114859316620756203868667949),(1388,1261030437799796758),(1389,2213825479221123923976),(1390,4686035995257209282592),(1392,10330415389651463372805),(1393,136901614182452),(1394,1540282755446136851),(1395,62870636653085369849487502),(1396,1441220604396478496),(1397,15790975927630359339028),(1398,29319919505397767626555414),(1399,4686035974915774218262),(1400,8449599696438547423365),(1401,76472675441733133644497041),(1402,1396185707164614678),(1404,86321730322579),(1405,8032705751221024315005588545470493),(1406,7674566190327542120583),(1407,314470321470415540720478142508),(1408,1157562007659970644),(1410,4685743240939995136020),(1411,1139547610896007344),(1414,1153058408099946548),(1416,8191075030989150511246),(1417,1441205211099373585),(1419,26296424243129542303227924),(1420,1144044058731069540),(1421,15369609379),(1423,68010194893611054185111712),(1424,1396185707164639254),(1425,38388006895682650913603616),(1426,4686035991410395086877),(1427,1441220603456757785),(1428,13023973324872827199510),(1429,9298280511169976664088),(1430,4612235505416387600413),(1432,936844940499099784),(1436,11363649242107862032389),(1438,9445746394417134690464),(1439,9408771827179080302737),(1440,4685936918815998140457),(1441,7969822190145161576581),(1442,136904298922168),(1443,26296350433634148407255060),(1445,232759023736076107084845989908),(1447,1031445275242299525),(1448,1139547610292068509),(1451,4685968442362444513312),(1452,8301827554674377588872),(1454,136349105922089),(1455,1711437685778513980),(1456,8781650092566125265041),(1457,9445746396616224137249),(1458,4612068869479382556701),(1459,14499438108649850052614),(1460,7969952807728964640901),(1462,1720444885033402430),(1463,1135033560404377661),(1464,238048428556320),(1465,11437445230550092996630),(1466,208915598762076),(1467,208915598639163),(1468,136349911851069),(1469,1720444884831576111),(1473,1396146124343336982),(1476,1153060608667295957),(1478,175934544527392),(1479,115465402853049207104331808),(1480,1441221708136013856),(1481,207993875794555024665588318212),(1482,108312969494662),(1483,140754602811567),(1484,1720444884026351671),(1485,1261037034668236817),(1486,140204712624301),(1487,3726481016211514793992),(1488,932341890627543180),(1489,140204712886460),(1490,269902968788186869195566759980),(1491,1819512527466668073),(1493,4686022485557973057568),(1494,16644866089),(1495,38387896273747409478328345),(1496,1153045214430691535),(1497,1585320400853245984),(1499,1153060608197533909),(1502,4685909891718528237593),(1503,1153061706232332450),(1504,1026939476591673476),(1506,126454038077464),(1507,6493974569610130817159),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,262474118076930293647676858374),(1512,1585320400316006429),(1516,12987070831177568526368),(1517,1000287590490664064107285938198),(1518,1585335794821480477),(1519,65289853261284844677865524),(1522,628945781760990156851004973196),(1523,1860056471401062422),(1524,1265581320588156950),(1526,1441221702901375008),(1527,1720444885033402462),(1530,936844940499099788),(1533,130307430326404),(1534,1477290084553752584),(1537,3456759802610970293228846808983953707041439748),(1538,7674638256168252850309),(1539,1441220603255398417),(1540,1153060606586519697),(1542,8412706206641256824964),(1545,515045625780947561594479673489),(1546,1139547610023633080),(1550,4685936918815998140441),(1551,38388006895683748747452445),(1553,1008890439305035872),(1556,972878684850626695),(1557,7969822190145161560199),(1558,309514329740872988338164072470),(1561,3800484194429753286741),(1562,1819524075560099884),(1565,55616491367525793297211525),(1572,4612122917624860639254),(1573,14020966716625668907040),(1575,9298010288047657279635),(1576,1387141674270367764),(1578,1148541614803345562),(1579,215421516141055859897210675204),(1584,1261061223655587860),(1585,9445746397716004708497),(1589,153933305774097),(1592,11363757328498919055401),(1593,2576128491667288936085707345477676),(1594,9445872497404113436834),(1595,314468810091802611547632033836),(1597,10330415394599735599109),(1598,140754602934447),(1599,5030592243528567713122289458528404),(1600,15237906891035434999890),(1602,15385147558008279416877),(1603,8302034753247350751377),(1604,1139534415213011140),(1606,1441176622521909277),(1607,14020966716627682312237),(1609,4685743240939995267094),(1610,1117016417478811854),(1612,1148541614534819993),(1613,1711437685778513949),(1614,129756332163183),(1615,828762948495523990),(1616,140754602811582),(1617,1139540462392541341),(1619,238048428654640),(1620,8301827550826086908040),(1621,123314344747334449559617602),(1622,1139534415213011077),(1623,25388807397082652290990086),(1624,14647106643980540108804),(1625,1585320401457225760),(1628,69217054376098769127833685),(1629,119311306506264),(1631,16710942774),(1632,1116979029519540358),(1634,8191210155471317213326),(1637,51177306242105847302383458256748167174),(1638,136901412503606),(1640,16710934582),(1641,16711139430),(1642,262470492037476332790507159556),(1643,122113314174699270299787296),(1644,15089733919008555704326),(1646,1139547610023633084),(1648,119687567288493311217205314),(1649,1648378493358686257),(1650,1860056473280561207),(1651,96725429033764857116467232),(1652,1121520016569172125),(1654,65289853400915678338285701),(1655,262463237855234218180017823750),(1657,1139536064413335652),(1658,6936696433977169444957),(1659,9187491979584290947217),(1660,1585320401323008032),(1661,77379554490085665703985309),(1662,1585335794821341216),(1664,139103590686933),(1666,1842030525804879918),(1667,15237582618667923464254),(1668,11843381709105365966910),(1669,65289853400911829846261893),(1671,208915598770235),(1673,381133864561177878004133271037390616674310),(1674,125354526957592),(1675,227056332455986),(1679,1711436585126035507),(1680,855785096552431751),(1681,1819512527802261548),(1685,7969822190145161560087),(1689,15385147558008749203492),(1691,1819512527668027438),(1693,4685909891718528278553),(1696,3813849393540736296070471724484211554981560324),(1697,1540278906819895303),(1701,7181353014),(1702,88520954478620),(1704,6494042131851214160008),(1705,8264848494286016135264),(1708,105015642783906),(1713,1139547060267876567),(1714,136351724003460),(1715,1035951066040688711),(1716,15089819494548301324294),(1717,462801633109047799366691630839095225425926),(1720,140204377366732),(1721,549700692219197857197966205078),(1722,14094753694022032130095),(1723,1116978479696093205),(1724,75263934134592488791523476),(1726,136349105725449),(1727,136349710737540),(1728,1117016417478754461),(1730,1117016417277452433),(1734,126458064961577),(1735,16644882533),(1737,125358553489492),(1738,1720506464261365885),(1740,3800421121490753363990),(1744,1121476580557750326),(1745,1873531533537984534),(1746,16711442486),(1747,1720444885033271343),(1750,4685909891720541560857),(1751,14942245541958624911366),(1752,1013431426018943123),(1756,136904499298358),(1757,16644497534),(1759,1148554259522642124),(1761,1035908187637710949),(1762,127001042673703),(1763,136349105791001),(1767,126456051449897),(1769,4685909891720541544477),(1771,1117016417277452492),(1772,38388006895682650913603639),(1774,2287666498711490560008),(1776,9445881507354093748381),(1778,1139547060267884750),(1779,16644497510),(1780,12618689939736544075858),(1783,15369609412),(1786,9445872497402972487837),(1788,116561924366471),(1789,1391626030229389320),(1790,837764099563708551),(1795,4685896366076239069216),(1796,228702579818544),(1803,126458870366249),(1804,67102135271651103980306574),(1806,16644882473),(1807,433311053604868139712348897324),(1809,1387155418165714973),(1813,4685743240939995267092),(1814,9150274191577006022788),(1815,136904231075936),(1816,136901411913769),(1817,16710549545),(1818,16710983782),(1819,126459139260440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c21586310f19 0x1dec08a81050842 0xc541c9410582aa 0x259c06c818904e6) (w 0x137c26a84db11b2 0x20dc0ec87f300fe 0x63c08289e509be 0x9440e9814300f2)) (q (w 0xb0c18a8d5880f3 0x236401b811e820b 0x35e42b98af9020a 0x5543bd82510286) (w 0x267401bc07906aa 0x23d422280a080f3 0x22a20c7c8e5064a 0x43c3a942738c7a))) (q (q (w 0x20b4248854d132a 0x20cc4e080db0c7a 0x9cc05083550c76 0x18dc1aa81191076) (w 0x77441b410f83ba 0x71a139c0790c62 0x1fcc08283ad0152 0x5543bd84d1067a)) (q (w 0x5cc0b781e5006e 0x1e4087863103a6 0x9cc31b82510286 0x18c431e8c7e820b) (w 0x1e4087810504a2 0xde0a1803703a6 0x23c189870f0365 0x1f5c0f187ea80f3)))) (q (q (q (w 0x77c0f2880c820b 0x26740f189f6821f 0x8b406141b3806e 0xe9408d8335011e) (w 0x18c42098d651b0a 0x1e2061c3ad0152 0x18c46b240798236 0x219a03cc31100f2)) (q (w 0x74c06180790c62 0x16fc01040798366 0x1dcc19a83d3101e 0x20440a7814b0762) (w 0x64401b88170c5a 0xcd42de87ec8187 0x18b43c387ef0236 0x77c3f9814f0296))) (q (q (w 0x1fca03cc0790186 0xdc4fb81df0c62 0x177c04b8afc8187 0x6c46ac861d0586) (w 0x71e2468867014e 0x104c5fa80970f19 0xcbc3d983a5049e 0x8b60e3848d0c76)) (q (w 0xc440ac83e111b1 0x71c11683ad1ab2 0x1e4061863110ce 0x205a03cc1d30366) (w 0x18c4061c83703aa 0x155203cc03700f2 0x6fc06141598832 0x205a0d9c03700f2))))) (q (q (q (q (w 0xde01b8079037e 0x2e840e08d810371 0xc4404a82eb0362 0x6e624683ad1ab2) (w 0x2adc04b8bf50519 0xdfc05385df0362 0x123423488d91aca 0x25c2ef41c18372)) (q (w 0xc440d480a9063a 0x331434f41a9891a 0x177c3d980ab1aca 0x8b624685311b02) (w 0x7040c08109036d 0x1fcc0dc81a9045a 0x6cc03c81bf03a6 0x219a0d4c03703be))) (q (q (w 0x243403c81a9037e 0x1e40df803703c6 0x1e62188a90806f 0x1704430862d11b1) (w 0x23620d4c3cb0042 0x182c30841b38c5e 0xf2c141862d0d0e 0x111c21f841f11b2)) (q (w 0x18b46e141b98cd2 0x23620e0c867037f 0x6e4116c86f0c56 0x2b8a0dcc3e90796) (w 0x191c06d81a9133e 0x175425a876b040a 0x2ab442e86310e96 0x6e41e58b95168a)))) (q (q (q (w 0x20743238ad28353 0x17543b5801d0726 0x18c429684b10e96 0x13640d48aad10ba) (w 0xa2413e8b9510ce 0x8b40dc83cb0ef6 0x2c6c1f3401d8796 0xfac1e5801d0353)) (q (w 0x6fc392401d803a 0xe7c53b41b991b2 0x8146d281e30c8e 0x21742ea88670ef6) (w 0x1d2c00e87790796 0x765ca81b9155a 0x740dc81a90795 0x21bc3158866803b))) (q (q (w 0x1db200ec3cb003a 0x1c920d4c62d0b82 0x1d2c00e89930382 0x10ac2de838c8373) (w 0x1c940dc84270842 0x6e63a5801d134e 0x4120dfc56f0781 0x1a9c0294105821e)) (q (w 0x7060fa8c3a821f 0x2262102c67f08cd 0x7cc1a8422d883e 0x9ce596805284a3) (w 0x14a13ecbd900a5 0x17244da4283951e 0xbde1b885408513 0x2e92189c5cb1461)))))) (q (q (q (q (q (w 0xe7c371431d8b92 0xd4651a8052864b 0x156a1bfc0190d15 0x3d4015439386e2) (w 0xe963238d748057 0x2f6a1d8ca5700a5 0xd0c01043c185de 0x821e5c6450687)) (q (w 0xba401042e785ce 0x86e10d802085d3 0x8207ec0fd0041 0xb8c01042ed85da) (w 0xb86170802085c7 0x82042c0850041 0x20401040838106 0x1ee03d80208103))) (q (q (w 0x8210fc21f0041 0x9340104337866e 0x8fe11f8020849b 0x82120c2410041) (w 0x91c01042438486 0x87610e8020848f 0x82111c2230041 0x914010426784ce)) (q (w 0xf4e5718020848b 0x82135c26b0041 0x9c4010426984d2 0x86136802084e3) (w 0x8aa127c255049d 0x954043422b84aa 0x9b612a8276810f 0xa7a13bc2550689)))) (q (q (q (w 0x78c033425584aa 0x4761b8811c80cf 0x1c9214fc2210b55 0x143c0ed43458b7a) (w 0xd0c54941db86f6 0x1dac1a6874e86f7 0x19ec3a686310c5e 0xa2c3a483430c8a)) (q (w 0x10ac328801d0842 0xdec3bc81550ef6 0x1d321f5c1b911b2 0x1d3c1f9810f0c56) (w 0xa2c3a483eb09ae 0x194400e837b0ef2 0x10ac210876d0372 0x55446c862d0ef6))) (q (q (w 0xa2c0d488d88517 0xfae1bb8dd88517 0x12da20cc37115b9 0x33a4145801d0246) (w 0x2362091c8d9003a 0x1032091c12309b2 0x3682206c1df180e 0x1dcc315874d183a)) (q (w 0x1db409187790516 0x48e0d9874f0c5a 0x11dc28585db12bd 0x1a5c20e8d230843) (w 0x37c1ff84ab0d32 0x48c46c442781de 0x1db41f9868c8247 0xdc40d9874f0c5a))))) (q (q (q (q (w 0xa2c3b981230e92 0x48e46c8da10372 0x740d4829f0689 0x2364316876d0246) (w 0x6a65bd86fa803b 0xbb40d9c1f916b1 0x821a2c08f0373 0x8740104247848e)) (q (w 0x204064442b85d2 0xcfa218c09105ce 0x38d4494433f85da 0x16142a789d0887f) (w 0xb8c14644458b0e 0x157c201444785d2 0x112e31a89368807 0xf7e2f183df0b5d))) (q (q (w 0x21a116c4230459 0x51c00e4035806a 0x72069c0d302ee 0x4ec00e414780fa) (w 0x32c41e044238282 0x20c68543c18df2 0x1166176819c88ab 0x12a222fc6c90995)) (q (w 0x45419a446386ee 0x34e67680d2866b 0xf2a233c10b0c89 0xb4c13844698d02) (w 0xe66110839888f3 0x45608a821f03a1 0x11e224fc221023d 0x5940b38e2b00ba)))) (q (q (q (w 0x17606d84c30232 0x2e540e98945023d 0x12dc006800b16d2 0xbdc1cf805d1782) (w 0x11a4315890f1222 0x18c44578343024a 0x2f02006c59d0936 0x110400e405d88aa)) (q (w 0x17a429c81791856 0x243c4178d4d0226 0x38bc582837106de 0x59631888af0686) (w 0xd0c482800d00b9 0x271c234890e801b 0xf9461181731a9a 0x343158911096e))) (q (q (w 0xd0c484816501b6 0x130a02ec631115e 0x5960b9817700fa 0xd0c0b28b691845) (w 0x5940e9805c82cb 0x4641cc800c80bb 0x88421a400d80ba 0xd540c7882e80bb)) (q (w 0x17407b416581b6 0x3431689070686 0x5dc03e8d5280bb 0x20c0bc416782e6) (w 0x59c0a08c231aa6 0x1745b2882f1a9a 0x3447280530922 0x361a18631115e))))))) (q (q (q (q (q (q (w 0x1760ce82c504dd 0x50c0a08c230446 0x241c0b485bd120a 0x59e00683430c5a) (w 0x5961a18165023d 0xe7c05ac0b500a5 0x24244638165031f 0x13744728155097a)) (q (w 0x38bc31888af001a 0xb1610e80f682cb 0x6040c18dfd0039 0x244217bc1cb039e) (w 0xbdc1cb83ab016a 0x1c1c4aa8a6d0a8a 0x2d94181882f1a9a 0x2164463837105de))) (q (q (w 0x241c1f981551212 0x2d602984910c5a 0xb1405a822101ed 0x1374472862d120e) (w 0x5941048167001a 0x3431888ae801b 0x241c11180f6801b 0x17205ac00d0c5a)) (q (w 0x2c04180b50c62 0x17041a1862d001a 0x9ba005c62d120e 0x26dc24f400d8446) (w 0x2c486405d8232 0x2d61b589ea8017 0xb645d38d231215 0x59621d828881ef)))) (q (q (q (w 0x2540b3c07b178d 0x1d4430e801d05ce 0x20422c42c583d6 0xe842f98b6c86d7) (w 0x11666fd830888ab 0x15c14680fd0339 0x14dc25c40578482 0x6c00e446994c2)) (q (w 0x1eda008c011002e 0x8ec1f740178abe 0x11e61108aac8037 0x9aa214c4810851) (w 0x1204008405780ae 0x129617e8010893f 0x12a62668b3d0aca 0x12b625385670021))) (q (q (w 0x12c62f5821d0b51 0x12de03e80830245 0x93418680fd0221 0x12fe00588f4861b) (w 0x1e7a261cd050839 0x7210bc2170dc2 0xb8c02b819d0106 0x8d41aa84250db6)) (q (w 0x133a11ac221136e 0x2ac0084217842e 0x4424088a6884b 0x132e33f82210d62) (w 0x5f432582f50d51 0xb7c37e86d10d42 0x3c00a801c82fb 0xa241c9400f8032))))) (q (q (q (q (w 0x7dc41e4015816a 0x257455184a28033 0x2032251c5071346 0x121c00844cf897e) (w 0x5e409d84b689af 0x25417380c88277 0x90c13842e783d6 0x10e432c44df85c6)) (q (w 0x10e6283895d154a 0x29d2271c2ef18e1 0xc6c00086971b5e 0x95e1b8825689e3) (w 0x4227ac0731429 0x604091450d8a46 0x25c03d8081036a 0x48e17680050a6e))) (q (q (w 0xcfa28cc2210041 0x45c1454521812e 0xa2e0fa8004822f 0x7ac0028425018d) (w 0x148e04282ed084b 0x173c2e58ac71a95 0x109424280108a4f 0x3862298c2ed000a)) (q (w 0x121405581b10ade 0x54e00781eb02a6 0x11dc2bd837d0839 0xbc4554437d8a92) (w 0x2541d582f685e3 0x1bea29dc00f011e 0x190c1608b5708ea 0x2142160c39f0a9e)))) (q (q (q (w 0x14c223ac7310d4a 0x1556031854183d6 0xe7c1dc86bf009d 0x1f541598a0c8ab7) (w 0x153c2fa867116ae 0x1e242224565873e 0x34144e9830708e6 0x14c2183c36506da)) (q (w 0x7943f980851182 0x2bfc160456f83a6 0x58c2aa87f28583 0xf3c072455598d6) (w 0x245c42683091232 0x1112072c9e701e6 0x21444e986f708e6 0x1b344f3872f0f12))) (q (q (w 0x23042aa86c50d96 0x3cc46b89290736 0xee40728728888b 0x1e2416f82648aeb) (w 0x1bf44a0858500e6 0x274c3508bcb08e6 0xbc42ba836d1a6e 0x3cc46b8929088a)) (q (w 0x11cc2f8864284cb 0x15bc40b44458a9e 0x2534476456f83c6 0x1dfc3be89a312f2) (w 0x11cc16085850b8a 0x34dc4e9879b1796 0x2c14178836d1a0a 0xe7c17788d71252)))))) (q (q (q (q (q (w 0x156c17f83068583 0xb0646b89290582 0x16f4026c04d1231 0x2dc2178c00f0562) (w 0x1614321878919c6 0x11f429187f285ff 0x13c476430788e2 0x255c15e89a30c3e)) (q (w 0xb5c1de87270e52 0x119425b85310fe6 0x171418382ff0a8a 0x1ea446081e905e2) (w 0xb042b286f90f32 0x141427d84bd102e 0xe7c2b788d71252 0x22e427c8635126e))) (q (q (w 0x1e640c985c4857b 0xbc44e886f90d32 0x994093812b0aca 0x24dc1cf82bd12b6) (w 0x13ec45c82ef0c6a 0x15bc46b89290a0a 0x1320c9c63d09f2 0x18bc0c9404d801e)) (q (w 0x99607786fe8327 0x1dd42c28d0514c9 0x146c2a784730aca 0x99215ec39f0de6) (w 0x1d5c1b683650566 0x26b41dc83bd0aaa 0x49c09587310d9a 0xe0c51c87d50fa6)))) (q (q (q (w 0x13a42a4864d10ee 0x9961cf82ef03c6 0x339a160c2b70f55 0xe8461a83a71a0a) (w 0x1a9439884450be2 0x16143be89790f12 0x1c8c6f384730a9e 0x22e43b787750e66)) (q (w 0x24a415e86f30a36 0x1cec20b42bd91ae 0x288c1dc85b50e56 0x12146be893f073e) (w 0x178417186030c2a 0x248c2de8919009a 0x18d449b81ab102e 0x18e4460878d05de))) (q (q (w 0xbc60d5881703c6 0xbc417fc63d1171 0x23bc217843708ee 0xbfa178c4f90326) (w 0x24dc17882bd04ca 0x78c0c886510c6a 0x64c47781ab102e 0x80c39741938c5e)) (q (w 0xbfa0d5c1dd0f0a 0x36c0ee836f160a 0x3ac0d582fe84cb 0x235c49484bd1976) (w 0x20dc31a893706de 0xaf413284b4857b 0x23bc41b8635126e 0x64c27c88370a12))))) (q (q (q (q (w 0x2abc2aa41938c5e 0x32ec13c426592e6 0x160a13cc4bd102e 0x2c14577844501de) (w 0xbfc0f18371073e 0x235c494892304f2 0x25c4077885a857b 0xdc41cf8b0515de)) (q (w 0x18e415e42f183c6 0x13f428584f90896 0x141c477850f106e 0x64e3178193126a) (w 0x246215ec6391c39 0x11c00e85c3169e 0x58c06d80df0272 0x12f43638c7b15b2))) (q (q (w 0xaf2023c07511ae 0x20420c9c1930c5e 0x206a1c1c8330226 0x18e449143a78906) (w 0xe2e1c58906886f 0x85a111c2230041 0x26941dc421787ae 0xfec24e89728907)) (q (w 0xfee3ea87cf0d4a 0x1cd434281af0951 0x15f43c641af90a6 0x158c49084870902) (w 0x18bc0c9890d11de 0x84442287f2893b 0x16f421b44a9902e 0x243427c8d6289d3)))) (q (q (q (w 0x19b227dc62f0326 0x20041cf859907f6 0x22e432385110a02 0x24a425e89230c7a) (w 0x13ec49a819311ae 0x18e43178817093a 0x19fc390801087f7 0x104c102c1ed040a)) (q (w 0x64c486856109f2 0xfee31783fb126e 0x163c58f841309ad 0x7dc26a8563140a) (w 0x16442438402893b 0x1482201c6850f06 0x12741fd44d7810a 0x64c317890d09f2))) (q (q (w 0x24a44e382fe87f7 0x18bc1fd883709fb 0x147c00b80108a0b 0x141200bc6850f7a) (w 0x112c31783fb0186 0x24342b18017126a 0x141627c862f0326 0x1b1410886010fe5)) (q (w 0x23bc289893501ca 0x205c1b78505099a 0x24341fd8563106e 0x141627c862f0326) (w 0x135428dc563002d 0x64c2b1890c8a3f 0x12343f945218c5e 0x271c0e981d90b1e)))))))) (q (q (q (q (q (q (q (w 0x13e4290863d1172 0x243428284d51252 0x20dc27d89350326 0x18bc225862f07f6) (w 0xb861708d508327 0x1a6a1fdca011011 0x2664335437986f2 0x218c0b044fb88e6)) (q (w 0x11ac469450592ee 0x15642af870488d7 0xf5c03788468a43 0x14c650b8c508a47) (w 0x149629b85250021 0x112a2accba10f19 0xdbc46b89290356 0x156e40b883701d6))) (q (q (w 0x21242c08bd118ed 0x279c397878900b2 0x78c36286cb0d9a 0x34436b456186de) (w 0x124037813905e6 0x78c2b081a702c6 0x12f422580eb06de 0x156c46b89290326)) (q (w 0x1264868817106e 0x2fc15984770985 0x21dc1dc8a4f0b0e 0x25e4397878914be) (w 0x1b0c36586cd12ae 0x33e2068c39f03c6 0x218c3978bcd135a 0x78c46e83b914ce)))) (q (q (q (w 0x387c5794139873e 0x2fc3f9854908ee 0x24a44ed85810b0e 0x21920d3c00f11ae) (w 0x2c8452f8a3b0256 0x1cc438d8979149e 0xd940d387890efa 0x3bc06f813906da)) (q (w 0x14e4460855501b6 0x64c0688419126a 0xbbc0f188d71252 0x160402f85868567) (w 0x1b344ae872f0f12 0x112a02fc6c50d96 0x1552159c90d0566 0x24a40c980d11182))) (q (q (w 0x24d407981e311ae 0xacc477844b1532 0x205c02482ff121a 0x11cc1be89368567) (w 0x1e242c3863505e7 0x58c36586cd0e5e 0x24a40c980750672 0x243440b81e311ae)) (q (w 0x26b40d344c38566 0xe041b683650e5e 0xbbc06881391596 0x3460f188d71252) (w 0x16042c380bf06f9 0x1d44023872b0f02 0x14e449b80d11172 0x235c49481930c6a))))) (q (q (q (q (w 0x1cc41be404783c6 0x291452187c908e6 0x3461b8864716be 0x2e8448c84690021) (w 0x14ec54682a90b86 0x34449b89830ae2 0x28ac09287f303d6 0x24d402f837115b2)) (q (w 0x235c4948193008e 0x3bc06f800f03c6 0x205c02484c301b6 0xbca023c2b3121a) (w 0x1e241b1858711aa 0x1b3448c87630e5e 0x170c19c86c50d96 0x3cc46b8929157e))) (q (q (w 0x64c54c893503c6 0x243440b804711de 0x3c14640478566 0x17e0078a528093) (w 0xcc2068c00f0621 0x3c19e4139801e 0xa360078c74834f 0x3562159c00f0711)) (q (w 0x3c1ee42f3801e 0xcc60078d728623 0x187219cc00f1be9 0x3c579433d801e) (w 0x7ee00781fa86fb 0xb1a1c0c00f0755 0x3c15442c7801e 0x35600780d48553)))) (q (q (q (w 0xaea1c4c00f0cf1 0x3c5df42bb801e 0xbde00782f68757 0xb1211ac00f0469) (w 0x3c22342c5801e 0x3e007805687bb 0x5a02bc75b11dd 0x5e266852b0a42)) (q (w 0x84430d82ed0fe5 0x3946f286c50902 0x178400b88ef0f5a 0x5e40b80470d0a) (w 0x112c41b80c309f9 0xdbc00b80e5926a 0x14ac2474017906e 0x11c4778cad1912))) (q (q (w 0x8241238d8e888f 0x388c18482ed1172 0x20a435280631afa 0x3ac40383d50eba) (w 0x392123c36f102e 0x5c48c8247088e 0x5e0c988370186 0x24dc45c86470a61)) (q (w 0x12d431a863d01b6 0x11c0c984cd0a5a 0x65449a805706e2 0x5c40b80470326) (w 0xf5440f84a8832b 0x64c0d788ef01e6 0x10620d7c047102e 0x22e44b98b2102ae)))))) (q (q (q (q (q (w 0x1f2438d86a50c7a 0x64c31a893716be 0x91e49a8371102e 0x5c0ca8919035e) (w 0x2afc3b186c4802f 0x14ac28d419591de 0x6540728047099a 0x20dc06180eb06de)) (q (w 0x5e40b80170326 0x5c02385331ac5 0x41c25b4017848e 0x3960ee84b2808f) (w 0xbbc07180f50011 0x8ec4ab80e50013 0xe7c3c28a230e4e 0x235c25e8635126e))) (q (q (w 0xbbc1b7801702aa 0x25ca071c83703ba 0x8ec38d86a50012 0xe7c5af8a190f92) (w 0x24d422582ef06de 0x37940f88b3c8013 0x5c26a86850a3e 0x235c0c984bd0012)) (q (w 0x38c486883702aa 0x18e417f80171246 0x5cc08184b68013 0x13c00d40e382ee) (w 0x6e1cf8a5f088a 0x1dfc38d89a305fe 0x230418385870f12 0x24a40c984bd0ade)))) (q (q (q (w 0x134447789371246 0xbfa027c0170012 0x12f402789350af2 0x1344477893702aa) (w 0x13e49185c1002e 0x1f42b581810165 0x5c429b82fb096e 0x7a40a282790c7a)) (q (w 0x2400b81550226 0x1c6c4d1801a8167 0xc1c2c387890efe 0x15e449a856f1182) (w 0x2cc477863d1172 0x5544948193097a 0x13c2e08009002e 0x6e31a8923126e))) (q (q (w 0x13e1af81c111b1 0x330200dc01b1219 0x5146c08171037e 0x240fb84d5093a) (w 0x2c4425b40b3802e 0x158c50280b300b6 0x6c00481f7028a 0x14cc201405b802e)) (q (w 0xedc0a98b5c8167 0x117c0b9839704aa 0x157c0a48cc1028a 0x2d7c3e487311b02) (w 0x18d449b819306e2 0x2cc49a805b093a 0x6c00b84d503ee 0x2462004c6390012))))) (q (q (q (q (w 0x368a00bc135033e 0xe7c298834f02ae 0xdc417786470832 0x16e31888aa8037) (w 0x672059c36f0f09 0x22c2072c26b0f6a 0x16f440841038b7a 0x2631780088293)) (q (w 0x244c1c58b9f1065 0x23a454c892482a7 0x65613a89248327 0x177c643419f9166) (w 0x107466c8b4a835f 0x1aa0dfca630956 0x338420e897719b2 0xfcc0f184970a96))) (q (q (w 0x25542ab894880d7 0x29a4346870707ee 0x277211dc05306e2 0x24ea123c41f0902) (w 0x1b0c4f3895512fe 0x30d468342798d8a 0x2bec3c4877d08ea 0x9e40b1899112ee)) (q (w 0x4b407581e30a9a 0x36ec13ccd990252 0x4bc45c892911ae 0x2447f88171b32) (w 0xb2c1338aac85ff 0x8fc05682d1065e 0x1346b2801d075a 0x14e42f4859d15e2)))) (q (q (q (w 0x13645c82cf12ce 0xf7402f83a9156d 0x307445c804d05c6 0x35c41c4404d91fe) (w 0x13449b805f950a 0x13649a89670a72 0x3364037811d15c1 0x142c20e81bf153e)) (q (w 0x153459184fb14c6 0x2b61b881e30c8e 0x99409784271289 0x24dc4c1837105de) (w 0x78c1f98497015a 0x235c494800911fe 0x20dc40b8a9911de 0x35f208ec92305fe))) (q (q (w 0x1502132c0630a82 0x18dc45c4267876a 0x125c0568937023a 0x235c17f8837009a) (w 0x24340f184e71252 0x23fc49183f3102e 0x102c525404d8012 0x23fc04e8935102e)) (q (w 0x142c0df411d8012 0x235c45c812f185a 0x78c05188ff1252 0x6fe40b800906e2) (w 0x2434026811d0bd9 0x24d404e8e1c809b 0x476026800911fe 0x17b2026ce1d0099))))))) (q (q (q (q (q (q (w 0x243447f804d0a9a 0x18ec0df42cb8012 0x243408e804d0596 0x1a5c0bf802a809b) (w 0x30d42a8839b0da6 0x1cbc31b8059126e 0x1b1436588b913ce 0x3774097812d0252)) (q (w 0xdbc0758d991736 0x274491892911ae 0x1fcc0ef8d7d11fe 0x259c29585450c02) (w 0xae40b804d0012 0x20dc53e87211575 0x244b3852b0056 0x24d42a2804d0d0a))) (q (q (w 0x279c4aa84c08057 0x177a08ec6c50d86 0x1804598860b0666 0x7cc246825105da) (w 0x2e6c0b187f300c6 0x4bc45c8637023a 0x20dc06180eb1b32 0x1a144b3852b102e)) (q (w 0x27449183f3009a 0xac00488ff126a 0x177c53e878c82ff 0x91c171884f037f) (w 0x259c295817f0672 0x2449a804d0d0a 0x3ac08e816282ff 0x2447f88370186)))) (q (q (q (w 0x8b41674251902e 0x1a142958247037e 0xac0bf807504a2 0x2744b3892307e6) (w 0x205c00488ff126a 0x164435402b809a 0x15442a98b5f074a 0x1b0c4bc895d06e2)) (q (w 0x3ac05a86cb0e5e 0x36ec02cc6c513ce 0x2d1c45c892911ae 0x30c47f883701d6) (w 0xac1b888170012 0x2bac36c81a2813b 0x15442a987450a2a 0x3240448dbb06e2))) (q (q (w 0x7cc24682ed12ee 0x58c3f9812900c6 0x235c04e8b9b02ba 0x2d1c45c804d1252) (w 0x30c47f883701d6 0xac1b888170012 0x14b44c18204813b 0x2bbc47789370193)) (q (w 0x22e4177812f00a2 0x13440b800911fe 0x1bda028c02b06e2 0x5fe1df885f052e) (w 0x29da058c3ad0161 0xa3c61a8a2710be 0x15f43c680b10662 0x23bc34b841d085e))))) (q (q (q (q (w 0x37c092812d153e 0x58c0b08ae101e6 0xdc440b892911ae 0x1514028804d03da) (w 0x154c2a8802b0c8e 0x5fa058c00911fe 0x2d7c32a8b91074a 0x1b2c4ae89790e5e)) (q (w 0x154c05886c50d86 0x23fc49488d70c8e 0x2c601583710012 0xb9c5988d650661) (w 0x35f41a2848d02ff 0x18dc49b80b100c6 0x7b42a2881700a2 0x5f20d1c04d013a))) (q (q (w 0x279c4ae80df15ae 0x2b043898b17056e 0x4bc264839f1926 0x5f6323837105de) (w 0x23bc3a8857d04cd 0x1bda0dfc81701e6 0x2d442f8299074a 0x1a741c989790e5e)) (q (w 0x1b1436186cb13ce 0x2d61b8815f08b2 0xb146d884e50b1d 0x2b9c21883b50156) (w 0x494102c33d05ce 0x5f445c81bf016a 0x24a446b85510aa6 0x1514015800911fe)))) (q (q (q (w 0x123404e81ed0322 0x77c3f982ed009a 0x1392116c8170346 0x19fc06b824799f6) (w 0x5fa128c48d03da 0x5f403188b9068a 0x94449b8551045a 0x68c0ef87f3091a)) (q (w 0x2447f892903da 0x1514015804d102e 0x165204ec09d0322 0x1640b1417f848e) (w 0x235c41b80c301d6 0xac00488ff1252 0x16640b809d00ea 0x19520d1c5c104e9))) (q (q (w 0x8b63238b5f0ffa 0x91e1c783c70679 0x29c3c6844f010d 0x2b9c15584250156) (w 0x14b42be824705d6 0x194406d80f311de 0x1fcc24681ed0a8a 0x1d402c80b103be)) (q (w 0x2740d188b9009a 0x1e32123c8170056 0x6d401c81850136 0x360401a80870556) (w 0x2b9c04a80ab0366 0xcf40e3803585d6 0x22e412380b5024a 0x77c3f9848d0346)))))) (q (q (q (q (q (w 0x154c02c81ed0162 0x2447f892911ae 0x1d42a2802b009a 0x16604e826d102e) (w 0x2d1c45c85f91c39 0x23fc41b80c301d6 0x27401583710012 0x13402c8937102e)) (q (w 0x9446e38050810f 0x24dc04380518c6e 0x13440b800900b2 0x25fc6f440598a8a) (w 0x1b1436189e712aa 0x3ac5a381631172 0x2447f88370186 0x1640158371102e))) (q (q (w 0x21441098164810f 0x279c34e83930e5e 0xdc40b186c50d96 0x2f422b82be8137) (w 0x25e43598bef0172 0x103416d87270e5a 0x2eac1cd83a10dea 0x48c2ef409d8c8e)) (q (w 0x22404e87f3037e 0x14b437a828f071e 0x2d9c47786970d5e 0x36c07980ef01be) (w 0x2eac1d0839b0136 0x194449488d714c6 0x13404381ed06e2 0x16441a88b90c8e)))) (q (q (q (w 0x2447f88170056 0x35941da8344813b 0x7b410240b18296 0xc2414c8216816b) (w 0x25741c9884d122e 0x2fba05cc37113ce 0xe9449d845b0626 0x2f639487610f9e)) (q (w 0x140405e80db0171 0x6d447780570922 0x3141da81c30ea2 0x36042178097000a) (w 0x2c405a85670bbe 0x77c3f9848d05da 0x191c41a88b9013a 0x205c00488ff11ae))) (q (q (w 0x7b402c802b06e2 0x14202bc04d010e 0x15c49b80518ad2 0x21c02688170012) (w 0x8341cd89be80af 0xb345318bab0fe2 0x20dc06180eb0b9a 0xdc440b892911ae)) (q (w 0x2447f805700b2 0x17da04ec02b0c8e 0x145c5f785c10836 0x82c2ed89791a66) (w 0x30d453c87270e52 0x1e943ba8ba71126 0x37c5b38cd90d2e 0xe6c04d80f301de))))) (q (q (q (q (w 0xdc45318bab0742 0x83c00a409b8c8e 0xde4184843b1b4e 0x279c34e839312f2) (w 0x561b886c50d86 0xd624681ed0069 0xcbc2ef8869049d 0xd4179833d0c76)) (q (w 0x2d624681ed038e 0x23ba00ac01502bd 0x36c07981b50a5a 0x2fd40248183002a) (w 0x53c6b28035011e 0x1fcc24680b5024a 0x6440f6809b03be 0x235c41a88b9013a))) (q (q (w 0x205c00488ff1252 0x164015804d0aee 0x14200ac05704da 0x24dc02688170012) (w 0x327200ac087002a 0x1f5432a8bef0baa 0x1a5c61a84750f92 0x30c07582cd1756)) (q (w 0xdc449488d7106e 0x1234037806900b2 0x1d46be82ed009a 0x2447f8817002a) (w 0xcf201ac02b0c8e 0x150417380b10aba 0x23fc41a88b9006a 0x18c02c802b0012)))) (q (q (q (w 0x546be848d00ea 0x139201ac04d102e 0x35c1d78b3f192a 0x22e409281f313be) (w 0x30c0758b471696 0xdc400488ff106e 0x35f424680590056 0x24dc33f8817002a)) (q (w 0x5fa015c04d006a 0xac0fc80051b7e 0xbb401a89370cfe 0x18c6be8075091a) (w 0x205c004804d002a 0xae29c805e802b 0x5ba01ac29d045d 0x253c1be404d896e))) (q (q (w 0x15e6bf82f680a3 0x1660ee89b10165 0x11dc07a864d19a9 0x1642598bab0d6e) (w 0x15340ee836f0166 0xa8c0998131073e 0x794532875680b3 0xc04568841680bf)) (q (w 0xfcc68387070e6e 0x227c52f4069873e 0x1e6c2e2406f85de 0x1a4037823d0dd6) (w 0xfa42ce80210412 0x23c23884b9079e 0xac41708b310592 0xdf426b808500a2))))))))) (q (q (q (q (q (q (q (q (w 0x55402f87f305da 0x494029839f0a9a 0x14e415181330262 0x7a449a89670226) (w 0x235c4948059106e 0x24dc00488ff0aee 0xb5c5e74051802a 0x1c6c68383bd14be)) (q (w 0x1d5c3c4877d0e62 0x12dc2a087f303ca 0xdb41b28a0f0fea 0xe7c2a6805106c6) (w 0x44c29c82a30266 0x20dc0f4893512ce 0x23fc46b892900b2 0x14600a89370012))) (q (q (w 0xd0413d822b1559 0x5bc29c837d0382 0x1d5a034c1e90226 0x95403487f3026e) (w 0x49402c883700a2 0x5449488d70546 0xe7c18d88ff0a9a 0x2449a8967126e)) (q (w 0xc0c09980ca80a3 0x38435282a312e6 0xdc41ca8c1f0faa 0x554177839f00a2) (w 0x23fc49b854d002a 0x342442440518012 0x41c08b40698a9a 0x5bc043c0a700df)))) (q (q (q (w 0x11c40f78085018e 0x1d5c2c282d30fe6 0x341c393877d0776 0x80204dc9370a9a) (w 0x169c0248b95020e 0x24642f084b1155a 0xcbc11f82450b7a 0x26c1cb8143066e)) (q (w 0x24d40a1863b1246 0xdbc6e98abd11de 0x23fc49b854d03ba 0x14445c83370012) (w 0x1d44026409b802a 0x44c19b814303d2 0x24dc1f9810f11de 0x14445c800911fe))) (q (q (w 0x379c04d8837002a 0x1362e080511172 0x26e3ab89af1625 0x14445c804d1bcd) (w 0x14603f8e2c809b 0x156204ec9c50a49 0x1ebc1c782eb000a 0x15dc04e80150226)) (q (w 0x1e341ae84f6813b 0xa343748ca10092 0x19dc63e8a851746 0x32843fd87888163) (w 0x2c427c898113b6 0xdbc0ee804d0cee 0x3d41c340b38a8a 0x1a74699808b15d2))))) (q (q (q (q (w 0x1dfc32589d30e62 0x291416d82d70f12 0x24d4287876513b6 0x77449488d70166) (w 0x152c2a388b906de 0x22e23e800911fe 0x121405580331739 0x2a1405889810756)) (q (w 0x64402682ed0cee 0x22c3f981ef0a8a 0x2447f843d11de 0x24c19f4033802a) (w 0xabc2ea895e8127 0x10c4048821b08e2 0x2a40c680488123 0x3b40e781cb0f1a))) (q (q (w 0x121460940b383de 0x161c4c481a0816b 0x301406084710112 0x122060c17b037a) (w 0x2cc06081cd06c2 0x7bc04980910702 0xbb449a850f010a 0x68436a83b88123)) (q (w 0x724044839702f6 0x2260538167039e 0x1243c68099067d 0x72c05481890316) (w 0x2140f780ed039e 0x82411880208127 0x24c1cb8a710e12 0x2446bf8089003a)))) (q (q (q (w 0x24d413f850f05da 0x1fcc0f780850066 0x13400a85450116 0xbbc1b781dd0322) (w 0x23fc45c843d11de 0xe5c65040218012 0x2c427c898114ce 0xce33b8a851ae2)) (q (w 0xa4435283291995 0x1e2409881330646 0x30b453385d3112a 0xcc49a850f17ba) (w 0x13449488d70042 0x23bc177836f03ba 0x2447f88b9087a 0x84372804c8043))) (q (q (w 0x26aa010c04d0c6e 0xce0ee850f09a6 0x5e4044c07f1afd 0x141c1e280db18fe) (w 0x24601589668117 0xdc45748175077d 0x12643bb80028127 0x291c0168cb101fe)) (q (w 0x255c4aa89e712e6 0x1b9c04987270e52 0xdc467086f90d72 0x402001c54b0a8e) (w 0x1502016c3710a16 0x27e46574099810a 0x25544b98a4715ca 0x16143c4877d0d4a)))))) (q (q (q (q (q (w 0xb404c87f30006 0x235c24d8983060e 0x13400a81551252 0x23fc1b88021106e) (w 0x338413e40038012 0x1dfc6a18cfd0d82 0x141c1e280170ec2 0x235c00188ef0922)) (q (w 0xe00488ff1252 0x82c10683c119c1 0xb7451587c30a16 0x152c2a3837105de) (w 0x291c06589a8805b 0x279c52684e312e6 0x335c393872912ae 0x15a058c37105de))) (q (q (w 0x95c4b081b1072e 0x1e343c484850156 0x1fcc37c842f19fa 0x15142a3854b005a) (w 0x2c44c181e911ae 0x24449a80030936 0x8445c804d106e 0x2447f801502aa)) (q (w 0xd5c027402d9252 0x1e342928125012e 0x44c0f484510956 0x4cc065869c80af) (w 0x33f461688950efe 0x1fcc02b86f90a16 0x2c4016809b0146 0x24a446b849b1306)))) (q (q (q (w 0x9541b8801502aa 0x20dc04889350006 0x2402688ff0042 0x2240b9402d9172) (w 0x28ac06d87f302f2 0x23bc2708507078a 0x7a40018255005a 0x54048893506e2)) (q (w 0x8441b8577009a 0x3502001c8b90012 0x1d8417d8d43024a 0x5c06d80e70e26) (w 0x14c28383c501f6 0x260c47784e10922 0x13400a88d70132 0x8441b857711fe))) (q (q (w 0x74c45c82ef0012 0x5e00181e50fe6 0x11941548ba10a49 0x44c29d804f151a) (w 0x1fc047809c805b 0x7943f981d3002a 0x13401088370056 0x25c29b81b48057)) (q (w 0x236401681811ae2 0x44c1af802b1afe 0x8441b804d002a 0xc0f287f303a6) (w 0x14a010c01704aa 0x8447784e10116 0x7943f9801704aa 0x23fc00a800303a6))))) (q (q (q (q (w 0x13431b85770012 0x348c65887b08007 0x1ca44f38c851672 0x33c67086f90126) (w 0x151c287836f05de 0x1bc0bc40178a96 0x20c6bf40219852 0x32a404382fa8057)) (q (w 0x7c426d82ed010a 0xbf42538dd6805b 0x7c426d867f1932 0x2ac64a858e809b) (w 0x214654802d038a 0x7643f9848d05da 0x24d40268937138e 0x22e449481f1139e))) (q (q (w 0x54001890d09b6 0x1ebc6eb858e805b 0x136c025803d0bbe 0x44c3cb852d03ee) (w 0x13cc2a184b6807b 0x243426d803d1afe 0xb441b80150006 0x94c6fc85ae805b)) (q (w 0xb3c215821d0bca 0x248c6a68a8d0092 0x15a43908c7d0c66 0x5540c789370cfe) (w 0x243449488d7002a 0xbbc35188370006 0xb447780531172 0x246201ec00911fe)))) (q (q (q (w 0x5ac2de8253001a 0x248c01e8d7f0282 0x19fc2b48c7d0c66 0x540aa818f126e) (w 0x24a4001890d11ae 0x23bc45c800911fe 0xa9430c400d805a 0x2a340e4858b07ba)) (q (w 0x2140b4818108ca 0x353400684b700fa 0x15a417786a3106e 0x5540c789370cfe) (w 0x14c49488d7002a 0x243401688ef1172 0x3600488ff0006 0x346f084291b01))) (q (q (w 0x24dc41b867f0ad2 0x259c029818f0d46 0x24a446b802d11de 0x243400a815511fe) (w 0x22e417780090006 0x279402380d2801b 0x243426d833703e2 0xb600a800d0006)) (q (w 0xba4134821d059d 0x3304122832f05e6 0x9cc6a6883702de 0x14c19b80030c8e) (w 0x18ec491802d11de 0x2447f8015001a 0x340a1800d1b76 0x330406c403d802a))))))) (q (q (q (q (q (q (w 0x191c13988370302 0x1f401688ef00a6 0x3401e84b7027a 0x36ec00488ff002a) (w 0x7c400a400d801a 0x38aa016c003121a 0x5cc06d806f12de 0x9541b7802d02ee)) (q (w 0x136c45c800d106e 0xf600a8003121a 0x7dc089825502e5 0x243426d800d007a) (w 0x65a01ec0150006 0x1c4c49a89e712ba 0x20dc0168af5085a 0xc48680151252))) (q (q (w 0xf4092835b05de 0x54001890d1172 0xc026890c805b 0xe0168937002a) (w 0x24a446b818f126d 0x23bc45c801502aa 0x1b9400488ff0006 0x38740064003801a)) (q (w 0x2492001c0030c76 0x82006c8110f82 0x7bc042834309ba 0x56479881b0fee) (w 0x2402010c6951015 0x4ec0714025804a 0xf61a1802d83d2 0x53c00e40478226)))) (q (q (q (w 0x2bb466c8caa8097 0x4bc11283ff0956 0x1084378404d85de 0x3bc06f869100d6) (w 0x2d1c1ff832d0822 0x78c1b882ef025e 0xe0c26e803c80af 0xf60c8862d1022)) (q (w 0x64440d83a70059 0x5f2035c3430c56 0x20d4577855103be 0x64c483406f825e) (w 0x21e318880280ff 0xf0c03b8477082d 0x24f44ed854719c2 0x1ce43b0877f1276))) (q (q (w 0x1de34786ab0922 0x1dc09a8c850871 0x29ec0fe86c10f46 0x2a641b8849105de) (w 0x8ea03bc0fb01ce 0x4bc00087071a2e 0x124418d82ef14d2 0x2263ad85010a22)) (q (w 0x78c178850b0831 0x23e2a784fa8117 0x23ec012808b0cb5 0x22e00180091186) (w 0x1f3c1dc8b630721 0x6c1a784f90e52 0x136431888ad073e 0x191c04588f50d0e))))) (q (q (q (q (w 0x238c001802506e2 0x6e00189c90012 0xbb46318d950c31 0x1f3c10887e9091a) (w 0x2e441684f90d8a 0x3cc32380f90eb6 0x9424d8ab50d0e 0x272400d80030012)) (q (w 0x2400186df0006 0x180c24283cc8037 0x150400880a900f6 0xbb46048a7d0672) (w 0x1fac2a2889b0a72 0xd24263806f105e 0x4bc00483f31b32 0x242431689070d96))) (q (q (w 0x1d9c38d87d512d2 0xc00d84c90e32 0x1d9c3ea896911ca 0x6c26487190e36) (w 0x24666980028117 0x20ec29c87ad1239 0x6c0978d991272 0x22c0488a110c56)) (q (w 0x312402640938006 0x24441f9805703c6 0x4bc00089271262 0x18b400d862b009b) (w 0x15e04580930006 0x14e42de87ad1161 0x22cc0008279104a 0x22bc00188b50c5a)))) (q (q (q (w 0x22ac45d8ccd0036 0x2b2045c0570006 0x6c000854d0146 0x78c45a862d1166) (w 0xc66683710006 0x15e02b88af0116 0x1af43d68d9913b1 0x2418785e11712)) (q (w 0x6c09780030c5a 0x191c1a787128117 0x1fda049c3710992 0x2d1c0e981df19ee) (w 0x20ec29684b501b6 0x18ac0498cd31b32 0x6c097800309b2 0x1bc508409386e2))) (q (q (w 0x24c47488eb1b32 0xc316808b1136 0x6c09780570aee 0x136429581a48117) (w 0x2ec425240938006 0x25e29681ed0826 0x15143f0811d18d5 0x3ac2cb858d03e6)) (q (w 0x1b1423a8d128133 0x1a743e483a10736 0x3ac1b88b5f144e 0x442ae80d48137) (w 0x2ec404c8013090e 0x4b404d84f9096a 0x5541f98d990252 0x25c41288b50002)))))) (q (q (q (q (q (w 0x24c44d862d1166 0x18ac45e801b0aee 0x20940ea800309b2 0x22c45584d9012e) (w 0xc318800300ae 0x1c7c03780888027 0x126c457807f1212 0x6c0298a990076)) (q (w 0x268202bc0030c5a 0x13fa03fc05306e2 0x1d843e7816308b6 0x3cc24880b90d8a) (w 0x1d6c28085110c8e 0x114c3f0408980a6 0x22405e81df0a8a 0x1fc45988b50172))) (q (q (w 0x1d6c27c85110a02 0x1244001862d0c8e 0x6c029837101e6 0x15e00980570002) (w 0x15c666840900a5 0x18c400980030036 0x34ec44d40138006 0x3403740579176)) (q (w 0x55448f89071166 0x1a0434380570c5a 0x36001801b0026 0x2b203fc12f15dd) (w 0x22d445783f3092e 0x1a1c02b800100fe 0xc00d80130d02 0x1bc457400d801a)))) (q (q (q (w 0x340f181d51212 0x4c343868100ae 0x22f2006c0030036 0x18b40068aa7009a) (w 0xc00986870cf6 0x3600186310036 0x129c256898d0021 0x373a009c4d905fa)) (q (w 0x3054277404d9a76 0x9dc483819f02a6 0x34026807502aa 0x6e001862d0036) (w 0x14c44d8c151155 0x170400d404d915e 0x342e08091001a 0x6e0f68012801b))) (q (q (w 0x3600186310019 0x184a02bcb510005 0xbac2f2809517ca 0x18b46c6406f84f6) (w 0x6e343801a80ff 0xf445980591065 0x247c49388e90c62 0x34010898f0c5a)) (q (w 0x191201ec0030012 0x44c0164007800e 0x22626e83ca805b 0xbbc1828caf148d) (w 0x14e43d68d148117 0x3400180890ff2 0x20641b8808a8123 0x4c409987070122))))) (q (q (q (q (w 0xe7c15180591a0e 0x206c31888030a9a 0xc4c780891026 0x240068021007a) (w 0xb402c88388123 0x18c449684dd1176 0x263c55388191656 0x1a04004800d0042)) (q (w 0x1c1c045402d8006 0xa8c68381310266 0x15340198371073e 0x24006802107e6) (w 0x209426e80468117 0x1534019808b1006 0x3401083f30006 0x5c58c40478012))) (q (q (w 0x20ec0ed80330baa 0x137403581e508fa 0x22f44988043002a 0xfcc4c780471036) (w 0xf4048802d0006 0x18c4004800d0042 0xd40ce40158006 0x1f9c04281c105da)) (q (w 0x23c43be84ef0eae 0x341c092882b1602 0xe7c15180590116 0x202402d854d0686) (w 0xf400a88f311d6 0x34010898f0c5a 0x2f1200ac0030012 0x5400180178c5a)))) (q (q (q (w 0x11045fd402d801a 0x7a40b8865f0976 0x20cc1c180570a72 0x22cc1518059024a) (w 0x844c786810c62 0xb426e8009001a 0xb6001862d123e 0x18b40168631033d)) (q (w 0x542e08003002a 0x23a45a0805a805b 0xc01680358c5a 0x240068021002a) (w 0xc31680151082 0x249a00ac0030c56 0xb6001862d032a 0x271c44d8d01061d))) (q (q (w 0x4c00d81d30ff2 0x18ac318881b1006 0x133c343837b1026 0xf60018009001a) (w 0x4a021c687176d 0x3400b401383e2 0x1a1c00940178006 0x133c01e8003002e)) (q (w 0x4e004800d002a 0x34404807f06f5 0x5426780130006 0xf12009c009001a) (w 0x249c49883f300ee 0x141c4c780030c5a 0x34010834d00a6 0xc31580130012)))))))) (q (q (q (q (q (w 0xd344958002802b 0x18ac004800d0042 0x560018013002a 0x188a00bc003197e) (w 0x8400b83f3021e 0x24009800d002a 0x56001862b0006 0x204c4c7818f081d)) (q (w 0xc00a84cf06f6 0x2400680210026 0x54267837b010e 0x560018009001a) (w 0x5e001862b0059 0xec00b85c10029 0x3400980150042 0x17040018cbf0012))) (q (q (w 0x75c1014003802a 0x58a004c31b0002 0x127a006c07303c2 0x14d42864013890e) (w 0x5e2b480c8802b 0xb628885010cd9 0xf63fa88970021 0x11e2023c7cf16d9)) (q (w 0x26dc08f40578006 0x16e001805c80b3 0x18bc31c89230b82 0x4e45cb801480bb) (w 0x1ae33b88d5117e 0x1ce001830b1945 0x2fb203bc0030731 0xd9c3c487ab0e62)))) (q (q (q (w 0x29fc2c0845106e6 0x77427c801514ce 0x212c30f8c80802b 0x381c5d585fd0e4e) (w 0x15341b181390f0a 0x199400181dd073e 0x248c0398837002a 0x2d041cf85e10a9a)) (q (w 0x1a04586401580ae 0x209c45c407f8006 0x5602b807f002a 0x5403f806b126d) (w 0x14f46bf40158006 0x5600a869480d7 0x5425f84db0f71 0x28402e80030232))) (q (q (w 0x1ec28c40158006 0x17600182e30482 0xa02043c62f102d 0x18bc15e808b80ae) (w 0x24e680890c8123 0x2eaa04bc0571269 0x1bc46778c350c9e 0x32345f681631322)) (q (w 0x2bec3c487310d9a 0x15345318067059a 0x78c03a88d71252 0x266372893680cf) (w 0x1784039883700ce 0x24447f8015102e 0x24d40498097126a 0x249460e88a280cf))))) (q (q (q (q (w 0x18c445d889b0c5a 0x5440c8091004a 0x1a04003407380ce 0x2872049c00307a6) (w 0x10c00384cf1682 0x24c31688110d02 0x86466e40078006 0x10e001875f182a)) (q (w 0x19c00a80070049 0x54207809100e6 0x24c033400780ce 0x2fa456c409780e6) (w 0x1704459809b825e 0x18c41ed8e170a9a 0x10c316868103fe 0x1c00a80970006))) (q (q (w 0x1cc0338091004a 0x24c3158840800f 0x19c03980070c5a 0x205c08c8058800f) (w 0x1a5200ac0030442 0xa12021c015057a 0x20c40c28b310516 0x1660f789c30766)) (q (w 0x19e00182290e2d 0x60c50f8cf51a3d 0x1844154884b0baa 0x1214236846b07fa) (w 0x15dc344831b007a 0x2ff201ec6510cd2 0x9741e785bb08e2 0x16ac2fe824b1662)))) (q (q (w 0xd8c15a80d1076e 0x19a418d8059007a 0x13c0f7839f000e 0x144033801d014e) (w 0x20dc001811915f2 0x26b45a08bdd1246 0x1cc438d895d0e76 0x1f443e987f3024a)) (w 0x14743d387d50f9e 0x1c2a6839f072a 0x7b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,53),(2,7563957791726800871560),(3,15369674876),(4,1062190941012775663368541511700),(5,123155570753623),(6,1261061223655571473),(7,56221839806623085169639464),(8,14631420108),(9,15101280465),(10,1117018615963779096),(11,140202833780893),(12,68010047175511386971242548),(13,136904298897565),(14,9798992004),(16,14362001432),(17,1261025489527685125),(18,136903559970902),(19,13023815693936053395461),(20,693328631907169929454030012421),(21,1116976830361968680),(22,63473212974266446591059229029494702142),(24,129659803073003585993244677),(25,4612122919274128392221),(26,75263454262508403804504105),(27,12281348129),(29,16979255381),(30,5030604622624552139480865622646825),(31,103366442131508),(32,125908309803157),(33,9150616501982862163992),(34,59243416400319521383055493),(35,1873567272363999294),(36,12483674284),(37,100615448576132),(38,75262421492553099585970230),(41,8322211925),(43,16980418600),(45,125908376821800),(46,1031420531667165224),(47,436900845062684689),(48,37782068079683264107937804),(50,29233154995240032919033185300244865282274670821380),(52,38387195238940657236541469),(53,74962108710751222665240628),(54,2576175536713327825010979210862617),(55,633902075390193923040501538961),(56,279245718563242001),(59,1121522215592075304),(60,2150173130585465956271489454456860),(61,79723788034088),(62,84121834545192),(63,139104932765849),(64,79723788017704),(65,84121834528808),(66,84122371432488),(67,14429650968),(68,1153058408099946536),(69,125908510801960),(71,4686022490508124348448),(76,16644030505),(77,38386863152493740595347481),(79,16980295766),(82,1765453937969848326),(90,62569438229367236443996305),(93,103915459944500),(95,1585336894333091919),(97,136349912072225),(102,1139528367697166352),(104,103915527053364),(114,69520023849412203543560232),(123,122112945239815046927032358),(126,95118829191208),(129,125356540223542),(130,123155504037921),(132,86321663205428),(133,136901614051380),(134,117107988783156),(135,572010484829167686),(136,103366442385460),(138,6936804518167793008680),(140,117108257234996),(141,86321663090740),(143,101166076821556),(144,117107988668468),(156,139100905914420),(159,65289927187891973176582196),(163,689131016531509288),(164,126454038568984),(166,118208037281844),(172,12913153249393488019533),(204,1020159309868096155331860832278),(205,140202833731774),(211,959367887377899572),(212,7748194942241065057763209997778960),(213,2576128492270977010578282833453076),(214,103366442254388),(215,74961702841850857367634065),(220,8301741978034784763944),(232,846777896022474804),(243,27808430027330176501858324),(253,8301967162414870962312),(257,71282427402458384661454701247846359060),(259,15237573608719084118071),(266,10773348927599370633253),(271,90718635196456),(272,125905154768936),(273,8449401510561984847912),(275,15369347124),(276,125905155432500),(278,517250301749823222766139517874676651491356),(281,4685909894469454848025),(282,1031410636598706216),(287,100617059360808),(289,127005338427432),(290,100616522227752),(292,1013430326977044532),(294,101717106917416),(300,103916399468596),(303,138555177050236),(304,16912449632),(305,309517049676330112222436499502),(306,9150566931593051709449),(307,9150566931600166232104),(308,6789194543930004275240),(309,828759099600830504),(311,828753601908244520),(312,828759099600601128),(321,1878068120661958733),(323,391859900516638745),(324,4021840609816753848364),(333,1148541614735728785),(335,125907235143720),(336,9445868003702574022860),(339,16711139369),(342,138554371768461),(345,1148515222295814196),(346,103916265316404),(348,4685968444562810036279),(349,77076695566629534834950196),(350,16644759593),(352,4095636594410358448172),(353,855785096552194183),(355,12819341489),(369,11879702568),(370,103914923008052),(372,11879686184),(374,11879456808),(377,12819292332),(380,8781663611061588770958),(389,139100905775156),(390,1139511322648936488),(391,1139536065151549495),(392,1148513574035103796),(394,101166680801332),(395,959370085729984564),(396,9298019301843981729844),(398,32946918338680239438708780),(399,16644866263),(402,38386973832960932571193366),(410,1031425480006344756),(413,1139542110049198132),(416,125354594410633),(418,8301741978034516303912),(419,1031425480274780212),(420,153933305790481),(421,1116994424628510761),(422,572010484829167671),(424,572004987136761911),(426,86321931657268),(428,126941712344346214680379418),(429,123709353599129),(437,828752501121523752),(445,136904298405928),(447,77077212075463598836686900),(450,959351393092788276),(454,119860593524838),(456,1720444885033271351),(458,14093884498192760496183),(465,15385156547615750807578),(472,3210116305033109938201),(474,1116972981668618280),(484,216060880781411),(488,14227767337),(489,136901613223976),(492,68623971457932995598547970588594946110),(493,123155772538913),(494,12483698728),(495,125908377247908),(496,846777895552704564),(497,1062975419899224116),(499,116561924366468),(501,38388006895682650913562653),(503,102762605791365006471888902),(508,1031427681042202664),(509,9298113859840010592280),(512,117661570228358),(514,12987070831176964505625),(517,4686035998007800291353),(518,1000352270494192435406259298321),(519,136899399237656),(520,562982392705581078),(521,15101288605),(526,15053020595190753755202),(529,10268893316),(538,1031440875249762356),(539,16644759654),(543,876646),(545,4685968444013389733913),(549,16644759678),(550,15237402456538739040278),(553,1153045214564941969),(554,1720444885033345071),(560,1139527816062410804),(561,4686035991408582852637),(562,999920074092650643),(563,1153058408301273140),(567,138551150108828),(575,262472305868950137102397882384),(577,5054687132360810635284),(580,9187505486530654273588),(581,14227914836),(585,4686035991408582983709),(586,17614360242809067532637432951517421589),(593,15385147560759206051860),(597,436896997912608790),(599,69219010019235597269631028),(610,986407079945412756),(613,77077470622648143599534120),(615,123159664394264),(623,1040432680737505320),(628,16644759653),(629,2535563672762512274618839613325341),(630,3449173),(631,139104932896980),(632,1002816060207582233216747094020),(634,163422896224259110650868023305),(642,983009018435182895615164170244),(652,8449401510561984184360),(654,38388006895679899986894865),(657,436895895045480453),(659,210015244607574),(660,138552828133500),(663,1013428127953821748),(669,77077212075463599038013581),(671,8781690628261239111817),(672,981871040161447976),(694,125908376657972),(697,68008866462291280396353588),(703,46525130010744942251767831228198420505),(717,959370087072210996),(744,12987070831176628543513),(748,1711436586065633325),(750,1639370194458083372),(751,136354543165644),(758,16644890750),(763,1648378493358686254),(767,959370087072161844),(772,959348643239198744),(788,8449622214436684669076),(801,38387453493361538668937248),(814,1031441425005322292),(819,14362124374),(822,63473212974266446591045718230008610878),(825,138546787024920),(826,1062976519612522641),(830,8302034751047588880529),(841,990910679572783156),(842,14362550358),(848,1769972931565568044),(854,3318029),(858,3547409),(861,71947041447395284874821469538634432537),(867,3449113),(869,3514649),(870,3547417),(871,3186971),(877,842263300809064500),(879,136903559659561),(880,3252517),(882,17114791977),(887,14499618272979467206722),(888,1783483730447679532),(890,1819512527466643500),(892,14942340130748496445506),(897,11252991316006586122306),(904,136904500314208),(906,3137847),(909,3547447),(910,1842040974185308206),(912,1153045214564819101),(920,3547457),(926,1441220604396281881),(931,3318111),(936,117110270566547),(939,193520556818449),(946,563003285104361501),(952,117108525670452),(955,1540287703248683030),(962,11806488217657130016797),(966,136354073264332),(968,27808503967441504128147476),(970,3449191),(979,38388006882169101574660118),(981,4095636594410358423596),(997,3137877),(1004,136904500232278),(1005,1720444882952609847),(1007,8032705751221024314995692940820509),(1018,8080633274370245238932),(1026,1153045214363517085),(1034,38388006895679900456771609),(1038,103365100077108),(1041,1139511871331835956),(1043,16644497449),(1044,27808430103891370167140360),(1048,76774980719650129333895310),(1050,4686035996358532849689),(1055,623991297720490994134877134873),(1056,139653412798505),(1060,1441205211233746973),(1061,9150657026126594252839),(1073,14647012062339038109700),(1078,1878069770868924493),(1080,2576140869556192473976843096408108),(1083,1720444883154198590),(1090,37783433323425292444385340),(1096,1270064574820999191),(1108,1139528367697264668),(1122,38388006895683750760792096),(1124,4685909893919564873760),(1127,68010047175511386971357332),(1128,1396149973036507155),(1132,136349240836228),(1136,12987079838376621940768),(1150,123622995615119366364069913),(1166,139653278580839),(1175,1531292598890307652),(1177,1531292599561445461),(1185,9445868003702573760684),(1187,1720444885033271358),(1189,563017030140674077),(1195,3383607),(1196,589329277375936477927898816520),(1198,3416445),(1203,139104865665236),(1206,12655038443398636167190),(1211,1787965337627672585),(1212,3383679),(1213,3137917),(1227,3137889),(1233,3416405),(1238,3514721),(1241,29319919473862673959354400),(1243,101715093651496),(1246,1531279404482338836),(1252,16711139414),(1257,262470492037476332793191841836),(1259,1265580220942229536),(1261,193520556802065),(1281,7674638256168252833927),(1285,17114792038),(1287,8117526762517664342163),(1293,9187433413538822389784),(1295,1396185707164614694),(1296,226503556562976),(1305,3449175),(1309,14094708658021262041135),(1310,1711498158918287452),(1312,37782916638933248909770774),(1316,274854728797776962301364633666),(1319,1441221703438303264),(1324,14020088513050138288205),(1325,26297272838396777641328665),(1333,8194885793540530644027615652159513),(1345,1531279404817883218),(1348,69217054268010726790176788),(1353,136904298659993),(1354,15369273413),(1355,14610298719827592052753),(1357,4686035991410394767380),(1360,1143993478645817425),(1365,2576175536713622981926657091674158),(1366,16980418724),(1375,1261030437799796756),(1377,1540300897656692758),(1379,1720444884832075831),(1381,10330424401798990340103),(1389,2213825479221123923976),(1390,4686035995257209282592),(1402,1396185707164614678),(1404,86321730322579),(1408,1157562007659970644),(1411,1139547610896007344),(1426,4686035991410395086877),(1427,1441220603456757785),(1428,13023973324872827199510),(1440,4685936918815998140457),(1441,7969822190145161576581),(1455,1711437685778513980),(1456,8781650092566125265041),(1462,1720444885033402430),(1463,1135033560404377661),(1465,11437445230550092996630),(1466,208915598762076),(1467,208915598639163),(1468,136349911851069),(1469,1720444884831576111),(1473,1396146124343336982),(1478,175934544527392),(1479,115465402853049207104331808),(1480,1441221708136013856),(1481,207993875794555024665588318212),(1484,1720444884026351671),(1491,1819512527466668073),(1493,4686022485557973057568),(1494,16644866089),(1495,38387896273747409478328345),(1497,1585320400853245984),(1502,4685909891718528237593),(1504,1026939476591673476),(1506,126454038077464),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1512,1585320400316006429),(1519,65289853261284844677865524),(1523,1860056471401062422),(1537,3456759802610970293228846808983953707041439748),(1539,1441220603255398417),(1540,1153060606586519697),(1542,8412706206641256824964),(1546,1139547610023633080),(1550,4685936918815998140441),(1561,3800484194429753286741),(1572,4612122917624860639254),(1573,14020966716625668907040),(1575,9298010288047657279635),(1578,1148541614803345562),(1579,215421516141055859897210675204),(1584,1261061223655587860),(1585,9445746397716004708497),(1589,153933305774097),(1593,2576128491667288936085707345477676),(1598,140754602934447),(1607,14020966716627682312237),(1610,1117016417478811854),(1613,1711437685778513949),(1615,828762948495523990),(1619,238048428654640),(1625,1585320401457225760),(1628,69217054376098769127833685),(1631,16710942774),(1640,16710934582),(1649,1648378493358686257),(1650,1860056473280561207),(1657,1139536064413335652),(1662,1585335794821341216),(1667,15237582618667923464254),(1671,208915598770235),(1680,855785096552431751),(1685,7969822190145161560087),(1714,136351724003460),(1715,1035951066040688711),(1716,15089819494548301324294),(1717,462801633109047799366691630839095225425926),(1723,1116978479696093205),(1726,136349105725449),(1727,136349710737540),(1728,1117016417478754461),(1737,125358553489492),(1750,4685909891720541560857),(1756,136904499298358),(1759,1148554259522642124),(1762,127001042673703),(1767,126456051449897),(1774,2287666498711490560008),(1779,16644497510),(1783,15369609412),(1796,228702579818544),(1803,126458870366249),(1816,136901411913769),(1817,16710549545),(1819,126459139260440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c1bb81d915b9 0x183c0358830809f 0x13c3f980ab016a 0x177c2ca858f09f2) (w 0x89c1ad883703e2 0x44334831b0902 0x136c08c86290492 0x10c001803d0016)) (q (w 0x16a005c817002a 0x2e40b800b0132 0x741f280810089 0x7ac037804900ba) (w 0x8843b8814d0db6 0x43408f40158006 0x10e00a8d7c807b 0x21dc1dc8cfd04c5))) (q (q (w 0xb5c35080a4808b 0x293c5c88c070052 0x2b1a014c7310d6a 0x1cfc3ea84170b62) (w 0x345c9802f0052 0x543f98d7d08fa 0xc6c000849b0256 0x78c04786691252)) (q (w 0x1c31c89230c8e 0x3600188370016 0x19a431c80430015 0x78c0068160802b) (w 0x3641b80150016 0x1cbc3c484550089 0x1b0c36586cd12f2 0x3200ac647011e)))) (q (q (q (w 0xe7c34480151296 0xc6c000865103c6 0x18e4491800b1252 0x243400386470cd2) (w 0x35f41768518801b 0x112a00ac00300c6 0x13ac32c400d801a 0x400385a90baa)) (q (w 0x1ca44ae85770636 0x2ebc1dc8bab0be2 0x8844948647073e 0xddc00581550186) (w 0x342978837000e 0xc47f86391246 0x275a006c8ff0896 0x33f44e9869309f2))) (q (q (w 0x1b342268789073a 0x131413281610d86 0xc6c00088370ee2 0x55425e84e71252) (w 0x78c2558c490822 0xa6001890d025e 0x257403282970cb1 0x1d943c4877f0e62)) (q (w 0x318420a80dd0ba2 0xc6c00081610046 0x143c09781e30822 0x33f418e402386ee) (w 0x275c4ae87890cb2 0xddc01186c50d9a 0x248c1f980290a1e 0xc6c000859d0c66))))) (q (q (q (q (w 0x312420589371252 0x4bc0f180070956 0x8e486800b001a 0x992014c0030079) (w 0xee40b083630fea 0x11340f687270d86 0xc3b8812f073e 0xbc00b8936805f)) (q (w 0xf62268a20805f 0x31540c682270091 0x66c63e8c950f1a 0xe7c49b867f1b7e) (w 0xf2021c003072e 0xbe097802f16f2 0x1dc418b87f504cd 0xd8c11640458006))) (q (q (w 0x1e9c2a98551008a 0x30c0ea8017126e 0x424d802f03a6 0x15dc49481550636) (w 0x1b0c1a487f30f7e 0x1c09783f3089a 0xf7c021800b001a 0x5e00180230442)) (q (w 0xddc41b87711039 0xc0978a4106c6 0x196403c8416805f 0xfb422687bf0e6e) (w 0x34412180150b76 0x114c022860d06c6 0x30c0ea87f30a5a 0x154401781d303be)))) (q (q (q (w 0xf3c3d385450aa6 0x18cc2d585d5126e 0x10c00b89230b52 0x4003849b07be) (w 0x24a411081550636 0x15dc005800d025e 0xc72006c0030046 0x170400640178866)) (q (w 0x17b2011c8ff086e 0x170449180070816 0xbe0058023001a 0x256436185ef19c9) (w 0x10e1cf812f02c2 0x12e40d385a50ce9 0x12340018771023e 0xe7c1a580710fe6))) (q (q (w 0x14b409781550636 0xbc4868633126e 0x2c01185c11246 0x754021402f801a) (w 0x20dc03a80070c8e 0x8c2e08923005e 0x248c2f6800d0016 0xb0a005c00d0b82)) (q (w 0x934135826f058e 0x197446c8003048a 0x88412683f90052 0x1704001800b1172) (w 0x2c45c863b1246 0x360a6801c8017 0x84011c62f0015 0x11bc30780e4805f)))))) (q (q (q (q (q (w 0x191408f85a90ee2 0x194411083d30222 0xc005862d000e 0x10c36f800a8087) (w 0x36c08f40458046 0x33f45e689771bba 0x1cbc4ab89ad11a2 0xe7c5d583b90e4e)) (q (w 0x23ec31589030c8e 0x2c1e981e3000e 0x12bc1b180030442 0x22b4000822107a6) (w 0x2c02284d911ea 0x1704001802f0046 0x2c316802311f2 0xbe02e80d08047))) (q (q (w 0x1a402f87f90fae 0xa400e839f0a9a 0x88425783630ada 0x1dc316881107a6) (w 0x2c26c84bd099e 0x8c401840f0006 0x116005804300ee 0x1dc1ed802f0209)) (q (w 0x15b41108029003a 0xbe001800b07a6 0xe7c1928d670079 0xb8c007403d825e) (w 0x3e00180d104b2 0xb4c1768aa10ec9 0x3c41d846f01ca 0x1c328862b1222)))) (q (q (q (w 0x10c26c84af0c5a 0x15b41108029003a 0x13e001800b07a6 0xd8c011862d007a) (w 0x12bc26c802f008a 0x2c1e980430442 0x3c412402f8006 0x13c1f9854d0066)) (q (w 0x7401788b3115e 0xa4257856d09b2 0x1c11083d30086 0xc005862d0046) (w 0x7d469587a6801f 0x2d0440887ef0216 0x14741cf862d0ee2 0x1e12014c0030a9a))) (q (q (w 0xa45a0883316de 0x19441ca87d50e62 0x119c5e240298c5a 0x18b401484cf0d0e) (w 0x241a017c003097a 0x205431685c10036 0x1c005800f005e 0xb0200dc39f0046)) (q (w 0x1e9c208845d05b2 0x1d40ea8baf15b6 0x6c2e0883316de 0x8c328802f025e) (w 0x1c323800f0c5a 0x133a00dc00b073e 0xbe25e88111682 0x136401788151c2d))))) (q (q (q (q (w 0x18b4003801b09ba 0xe7c00780230016 0x3c153800a800f 0x38c40054007800e) (w 0x2a003c00f000e 0x205a003c0070c62 0x10d2005c003136e 0xc007c221000e)) (q (w 0xaf4011c00b0037 0xc113403d91fe 0x24dc37280228087 0x1c47788b9069a) (w 0x2e3c6714023807a 0x3dc1a98b99046e 0x149c52783b9174e 0xf63d481e3073e))) (q (q (w 0x16042c38549002d 0x23842bf4017971e 0x13e5568934808b 0x88400388ef0a0e) (w 0x28f42d440518006 0x11ec438405992ba 0x10145638a3b0352 0x1c4c3bf87cf149e)) (q (w 0x23242a780590e52 0xe7c1b48375118a 0x191c11081e315ba 0x32e40e8405b8006) (w 0x1c02d88ee80bf 0xaea02dc0511252 0xed2031c00303d6 0x1fcc03181eb06fe)))) (q (q (q (w 0x1604238854513b6 0x14400388ef080a 0xc0f1805b126e 0x187c54a84a080b7) (w 0x1dfc032c9a300b2 0x23bc028822100b6 0x8840278003000e 0xc2c332404f8006)) (q (w 0x13e428389350bc2 0x146001800711de 0x1f243ea80170ca5 0x2b741ba86bb0f12) (w 0x17a00bc1e30c8e 0x312c535405b8006 0x257456584f116ee 0x1dfc01387310d9a))) (q (q (w 0x280a02fc1e30f12 0x1560f580550a76 0xdfc02a83470039 0x1fcc159806303d6) (w 0x1604238854513b6 0x5c49b805f080a 0x24a400388ef0b3a 0x5541a5805103c6)) (q (w 0x8c45c8001009e 0x1cbc01e40558006 0x1b0c365895712f2 0x2fc5d980451796) (w 0x3da01ec1e30b02 0x293c56584f104b6 0x9c398871b0d9a 0x18d449b803d0f12))))))) (q (q (q (q (q (q (w 0x14402a805311fe 0x24a400388ef03c6 0x8c00088b9009e 0x218c0f38af4804f) (w 0xd9c5278a3b0de2 0x1cbc38c87d306e6 0x24a429182030356 0x75c00388ef0a12)) (q (w 0x14c31a88fe807b 0x13d2022c00711de 0xe7414a8127157e 0x2124593815d02c6) (w 0x128c03087290d8a 0xf449b804506ee 0x35dc0eb800711de 0x5540008027106e))) (q (q (w 0x22e400388ef0046 0x19cc00384ee8047 0x20aa013c0230006 0xfcc2a682350066) (w 0x1c24588f3006a 0xc315862f0d2a 0x8c085800e8067 0xd3449385c10006)) (q (w 0x9c31680330c56 0x3e011862f0d2a 0x22cc45e83f3021d 0x1a543158033001e) (w 0x8c013862d0c5e 0x11bc02e800c801f 0x1f5c176836b01ca 0x2d7c3e389ad13b6)))) (q (q (q (w 0x8841e9805b06c6 0x200c1a680210c8e 0xfec011862d1012 0x17040018651000e) (w 0x3c011862d1022 0x8c007840f004e 0x1c27788f0801b 0xc12c8110801f)) (q (w 0x14c3178024804f 0x149a007c023001e 0x36b400b8b7512f6 0xf4c21a40178a0e) (w 0xc00380338442 0x1c24585c1007b 0xf400b82a6808b 0x3c000859d008a))) (q (q (w 0x8a006c023001a 0x170400180070066 0x8c316800d1166 0x3e0298024801b) (w 0x1c4048a1b1525 0x1c47288ef0006 0xc05d4017801a 0x9600181108047)) (q (w 0x6b2019c003023d 0xc40e40458006 0x14600181d0809f 0x43202ac0030ee1) (w 0xc090405b8006 0x17e001821480bb 0xad2030c0030451 0xc17240638006))))) (q (q (q (q (w 0x1a600180d080cf 0xc62035c0030629 0xc09c406f8006 0x1d6001814c80e7) (w 0x69a03bc0030675 0xc01f40798006 0x23e0018384807f 0x4fa048c00318ad)) (q (w 0xc18840938006 0x27600183e0812f 0x14ba050c0030869 0xc2b940a38006) (w 0x2a6001859a814b 0x2f7a056c0030911 0xc2ff40b18006 0x2d600183e28167))) (q (q (w 0x19ca05cc0030c11 0xc23040bb8006 0x2fe0018108817b 0xd52060c0030215) (w 0xc08c40c58006 0x326001811a818f 0x208a065c0030db5 0xc14f40cf8006)) (q (w 0x34e00183d281a3 0x26da06ac0030441 0xc10f40d78006 0xde001803681b3) (w 0x3f206ec0030499 0xc11a40df8006 0x38e00184ca81c3 0x62072c0030229)))) (q (q (q (w 0xc18640198006 0xe001833481cf 0x35406b80070141 0x205c06980a081d7) (w 0x170400380d501d6 0x3060608a928143 0x344838639099d 0x18bc21b40eb8142)) (q (w 0x2ec029809f01db 0x20dc1e78b2481df 0x24dc24880e101a2 0x5ca070c0c10c66) (w 0x6ec2d48d7f00c6 0x178c6f78449016a 0x7dc060838d1b02 0x2be400e40f3818a))) (q (q (w 0x382207ac0c51afe 0x184027806506c6 0x212c12d83fd01ea 0xff417c40f7818a) (w 0x2be2b385fb015e 0x2a2438980910655 0x3d400f806100ca 0x163c27c80f7015e)) (q (w 0x3cc24085fb0ace 0xe7c32380010826 0x18cc0fb8191126e 0x7e060892301c2) (w 0x5bc2fe824b0a7d 0x35fc07a806900c6 0x112405a85a90376 0x36041c685e31bde)))))) (q (q (q (q (q (w 0x3140fb80c11246 0xb7465340638826 0x7ec32a87f30f92 0x5ac0b685d506c6) (w 0x18400185a9009e 0x191c03180af01ea 0x3044918633126e 0x24dc1cf801f018a)) (q (w 0x30449180e10c66 0xf24103400381da 0x154c2fb82c10f4a 0x1efc4bc894716da) (w 0x124c5af82d505b2 0xc41b851306ee 0x12442ce839f01c2 0x5c07780ed0042))) (q (q (w 0x2844918633126e 0x205a001c0eb0182 0x28400188110c5a 0x34317890c8007) (w 0x8c41f98a5a802f 0x24441ee839f04d6 0x354069862b004e 0x18b4483800711ca)) (q (w 0x241c143882f0b82 0x1c00688e50c5a 0x34486801711ea 0x15c47840178006) (w 0x2574647401f800e 0xedc33682df0f9e 0x107437e871d081a 0x17cc2f886ef0df2)))) (q (q (q (w 0x1e72013c647073e 0x15e2ee88910d9e 0x25741b48d0f0746 0x23402f803080c3) (w 0x1ab463586e107ae 0x1bd424a86f11806 0xe7c468832100c2 0xbd424a40318472)) (q (w 0x54018832702be 0x24a41cf859d0462 0x35aa00ac00711de 0x189c2dc83f1080e) (w 0xcac50f812b0c4a 0x25743ca8c8f002a 0x1f4c38d86cd1346 0x2db43ea87cf0fa2))) (q (q (w 0x42888501004e 0x6444948647001a 0x22c1cf800711de 0x563178003097a) (w 0x562013c64700b1 0x194c37a82890e8e 0x2e340274031991e 0x13b41f780db02ae)) (q (w 0x4ac17a80310f8a 0x17c42d9832b143e 0x16741c8845516da 0x1c4c4948647001a) (w 0x1c25e88ef004e 0xc06a808b0c5e 0x5401387cf073e 0x9a00ac0d50116))))) (q (q (q (q (w 0x1c9c3948979005a 0xe7c0068001002a 0x22c494800711de 0x3631784bd01aa) (w 0x5641b80c308c5 0x55400388ef001a 0x36045862f0006 0x343c193805706b1)) (q (w 0x112a013c2f506d2 0x18bc21b862f001a 0xb6064801c801b 0x18bc21b85c10019) (w 0xec1e8801e801b 0x7e0038529013e 0xa0c647802718e5 0x8e439387bf0e36))) (q (q (w 0x11343b487611466 0xe7c1f9877714b6 0xa1c248812f0c8e 0x88a013c8350aa2) (w 0xf7402480390486 0x1042f180cb07ce 0x248c02185a901a2 0x24a447f8015004e)) (q (w 0x167406a803d11de 0x7c0aa8001000e 0x2d82018c003001a 0x19f40d78d810bf6) (w 0x248c3f98545091a 0x1704038883507da 0x139400a806d025e 0x554477892911fe)))) (q (q (q (w 0xa0c0234015873e 0x35a417c841d0bde 0x13e41c687910156 0x12346318721100a) (w 0x20cc3f785450aa2 0xfb41fa8071106a 0x1b409783510762 0x170421f88f90916)) (q (w 0xc400a862d0d0e 0x4003839f0c8e 0xc00b800d003e 0x7e63e8096802b) (w 0x1fcc176829b01c5 0x1ddc3b486cd0692 0x18cc1438923106e 0x23fc49b812f0922))) (q (q (w 0xc6003803d11de 0x20cc2b48043003d 0x21042e0848b0762 0x26431686871392) (w 0x1c00680150062 0xd12001c0170006 0x38c401e40078102 0x6a001c0031172)) (q (w 0xa006c00301ba 0x20da006c00d104e 0x3200acd771536 0x1502001c0030c62) (w 0x29c03d81c9030a 0xc7a006c1eb02a2 0x14143ef40178006 0x26b40048bd101d2)))))))) (q (q (q (q (q (q (w 0x2cc01f801c8013 0x16c02e801c8037 0xc606c8032803f 0x1cc00d403380ba) (w 0xbcc197823f048a 0x2200dc0dd01ce 0x1cbc4ab86c711a2 0x19b2004c7270e56)) (q (w 0xe64d1893310da 0x16141de80b702c1 0x2f9c59487270d86 0x1f6a01dc1e3073e) (w 0x23fa01ec585132e 0x3640284017802e 0x2cc05c801d007f 0x7402e803e8083))) (q (q (w 0x2fc016403f8166 0x10e2de848a805b 0x122a023c62f002d 0xc3ec404f9b26) (w 0xb40224017802e 0x5e023801680a3 0x2f02023c3771109 0xc48c405780aa)) (q (w 0x20dc28783ea80b3 0x1762de805880b7 0x17e26f80730151 0x16ec3d584510801) (w 0xac412185fd05b6 0x1cc01e86431366 0x1fcc020847d06c6 0xe7c02f834100fa)))) (q (q (q (w 0x2f441b892303ba 0x2c02e854d097a 0x23bc40b8003002e 0xf600b80530176) (w 0x1fca020c4df00f1 0x16c02080850eae 0x248c1c887d3135a 0x122a020c0170a9a)) (q (w 0x205c00b8041069a 0x2e02e800b007a 0x32cc56184570e05 0x2ca44b6858505be) (w 0xc9401d8293056e 0x2ef4221839f03c6 0xc6c000854d1252 0x2e00b800b025e))) (q (q (w 0x2c45c805d1bcd 0x37411f8c9e8017 0x3741228d208077 0x1dc033826a807b) (w 0xbb46048b07181a 0x13e423887d70cc6 0x1df42c085850eae 0xcc40883db1a0e)) (q (w 0x15343408089073e 0x34c05e80170c5a 0x10600580bb0006 0x20cc48f80090331) (w 0x3074119839f17ce 0xc6c000862d0a9a 0x2f40f18017025e 0x18b400b8041107e))))) (q (q (q (q (w 0x198a004c00b01a6 0x11c4583827100ee 0x1614176808509f2 0x1d5c0ee80cd0b02) (w 0x341c067877d1152 0x2c0460e839f1012 0x153400485290916 0x12f4005800f01a6)) (q (w 0x40c65f4009802e 0x24020c0030c62 0xcc02b40098016 0x2c43fc40578006) (w 0x326c3fc405b8a1e 0xe443e7895d015a 0x16c01980170a9a 0x15e00180d300ae))) (q (q (w 0x18b402b84dd1c6d 0x102c004800b0006 0x13a004c009002e 0x2400b8003069a) (w 0x24020800a8013 0x32fc61988b08013 0x2eb2005c0030c62 0x38da020c0090006)) (q (w 0x10431680bb00fe 0x153404d404f8006 0x13c71981e3002e 0xba027c0410012) (w 0x18b400b802909ba 0x13c02080091c66 0x18c42058dce8053 0x18b400480170052)))) (q (q (q (w 0xf42014c04f0082 0x2a007c4bd001e 0x3c01a8507069a 0x10400480170a9a) (w 0xc38880098052 0x2462004c009121a 0x2e00188f70c5e 0x305448985c101a5)) (q (w 0x12f402c8cf30c5a 0xc004891b0016 0x5e40418422801f 0x136c06b81f102e6) (w 0xea00bc0c70012 0xcc03c87510096 0x203c2e0837a8053 0xc31689130012))) (q (q (w 0xd60698644805f 0x2434384d90b82 0x106001862d1226 0x232c020802711cd) (w 0xbc3168913122a 0xc007800b1232 0x2e00189191b72 0x24c0bb8b43028d)) (q (w 0x135406b81f1028a 0x170c005400f8012 0x233a007c00f004f 0x3c043402f818a) (w 0x3400e400f8042 0x18bc2744007800e 0x242bb8261013e 0x61c0db400d8016)))))) (q (q (q (q (q (w 0x17ec03480490022 0xab404a86150bfa 0xbb424681b9000a 0x1b0a002c00303f2) (w 0x58c280851107b2 0x400485771052 0x1a008c39f0636 0xe2003c0750ac6)) (q (w 0x15dc389871b0faa 0x618d80010012 0x293c6038505152d 0x77c39886cd1722) (w 0xe62eb8a588043 0x1f243ea892f0cda 0x234407880210eba 0xe7c00081df0022))) (q (q (w 0x1c45c87f31afa 0x23bc2e183d50c7a 0x3c00485770146 0x24a4005800d0c8e) (w 0x140c524400191ae 0x2b745d78bab0a2a 0x15dc0618377073e 0x24a432381550012)) (q (w 0x18f445c883711ae 0x18bc006800f0002 0x205a000c00b0cce 0xac0174007802e) (w 0x51a006c0d70032 0x3946bf80a5013a 0x119400e400f81ae 0x250c041807d0b12)))) (q (q (q (w 0xb8c06b85fd09be 0x8c44284f90006 0x34007836300d2 0x20dc2898046801b) (w 0x191c2de8923001a 0x23bc4b380530922 0x2c0048817000e 0x22e2003c001097a)) (q (w 0x3600180dd061e 0x1fcc50783b50009 0x1b0c116834906c6 0x235c49485770f7e) (w 0x7b40c8849b126a 0x1600480550a5a 0x11341958dc516d9 0x20da007c95712f2))) (q (q (w 0x3c39380050e7a 0x248c41a85530aa2 0xcac2db8b6c800b 0x464ab8979089a) (w 0x4bc00285bd0015 0x3449a8005873e 0x22e40048001097a 0x296a00bc00701ba)) (q (w 0x2dca00cc5b30b62 0xae43ea8c730e36 0x176401c8019158e 0x4bc2cc80110f7e) (w 0x12440058647073e 0x105a008c001106a 0x56c6b4847f07ea 0x23f400cc9bd0692))))) (q (q (q (q (w 0x1d4c01c841d07aa 0x3c3df86c30e6e 0x154c2a880111246 0x191c00b88ef106a) (w 0x4bc1cf800d126a 0x242bb80dd1172 0x1c00084bd0016 0x6a006c8d71252)) (q (w 0xc3c45c80331aca 0x242bb826112ce 0x1200bc003097a 0x1c00680170ca2) (w 0x15441b40058002 0x6e1b18377008a 0x740358c4f011d 0x76019803f003e))) (q (q (w 0xba406d848304d1 0xe5c179806f01be 0x359400e8245007a 0xdc019801b0052) (w 0x5c32880051172 0x160008007001a 0x6e5bd87151705 0x191c1db840d05be)) (q (w 0x1c041cf8001025e 0x293c1ea8018803b 0x107400e8aab0036 0x1d4c01c85d90df2) (w 0x1c9c3df86c30e6e 0x15440088923001e 0x4bc1cf88350aa6 0x24a400580090aee)))) (q (q (q (w 0x3400b864711ae 0x1c000800511de 0x4601e8050801f 0x1a401d80311ac9) (w 0x4601e8011005a 0xbcc06f80230049 0x5400788b90022 0x55400288ef0922)) (q (w 0x4003800d002e 0x5240054005804e 0x14004837b0c5a 0x134187825e800f) (w 0x18c406984bd0aee 0x20d4668400d8006 0x2a007c0010016 0x1f2c56340118086))) (q (q (w 0xa8427c85ef1506 0x104c39080130b26 0xa1c2de883303da 0x24343862d0016) (w 0x334400180010922 0x136400785450022 0x19440038687006a 0x4002800d0c8e)) (q (w 0x6013800b0012 0x449b805d1415 0xc000891c800b 0x4002862d124e) (w 0x50c56 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h60 h64 h79 h100 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711604 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3923,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),(R u120 Z2841 120)⟩,⟨⟨Z179,Z4027,Z179,Z179⟩,(R u85 Z1064 85),(R u120 Z2045 120),(R u120 Z3301 120)⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,(R Z1309 u28 28),Z2335,Z3550⟩,⟨(R u79 Z645 79),Z1533,(R (R Z2458 u44 44) u64 64),Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3943,(R u1 Z36 1),(R u1 Z36 1)⟩,Z924,(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨Z300,(R Z4047 u60 60),Z300,Z300⟩,(R u85 Z1106 85),(R (R Z2138 u44 44) u58 58),Z3336⟩,⟨⟨Z505,Z4149,Z505,Z505⟩,Z1355,Z2359,Z3602⟩,⟨Z695,(R u32 Z1562 32),Z2560,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,(R u101 Z1933 101),(R u123 Z3088 123)⟩,⟨⟨Z400,Z4082,Z400,Z400⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨(R u79 Z543 79),Z1436,Z2379,Z3661⟩,⟨(R u79 Z764 79),Z1659,(R u52 (R u36 Z2657 36) 52),Z3874⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,Z1018,(R u101 Z1985 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z463,Z4102,Z463,Z463⟩,Z1214,(R Z2270 u100 100),Z3491⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1496 u89 89) u125 125),Z2414,Z3718⟩,⟨Z795,Z1756,(R u120 Z2790 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,(R u36 Z1822 36),Z2852⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,(R u85 Z1069 85),Z2052,(R Z3313 u96 96)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R (R Z1314 u28 28) u58 58),Z2342,Z3564⟩,⟨(R u79 Z656 79),Z1545,Z2467,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3948,(R u1 Z40 1),(R u1 Z40 1)⟩,Z929,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),Z4052,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1110 85),(R (R Z2143 u44 44) u58 58),Z3345⟩,⟨⟨Z516,(R Z4156 u60 60),Z516,Z516⟩,(R (R Z1365 u28 28) u59 59),Z2366,Z3615⟩,⟨Z705,(R u79 Z1591 79),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3989,(R u1 Z90 1),(R u1 Z90 1)⟩,Z972,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,(R u85 Z1166 85),(R Z2196 u59 59),Z3436⟩,⟨Z547,(R Z1443 u96 96),Z2385,Z3668⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3879⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4013,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1036,(R u101 Z1998 101),Z3211⟩,⟨⟨Z470,Z4117,Z470,Z470⟩,(R u120 Z1221 120),Z2276,Z3505⟩,⟨Z600,(R u32 Z1504 32),(R u79 Z2418 79),Z3724⟩,⟨(R u79 Z804 79),(R Z1761 u100 100),(R u120 Z2794 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,(R u52 (R u36 Z1830 36) 52),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z285,Z4037,Z285,Z285⟩,(R u21 Z1077 21),(R u57 Z2067 57),Z3321⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R (R Z1336 u89 89) u122 122),Z2346,Z3572⟩,⟨Z671,(R Z1549 u96 96),Z2484,Z3776⟩⟩,⟨⟨⟨Z61,Z3953,Z61,Z61⟩,Z936,(R u37 Z1907 37),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u79 Z346 79),Z4057,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1129,Z2161,Z3385⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,Z1422,Z2370,Z3619⟩,⟨Z713,(R u79 Z1599 79),(R u52 Z2600 52),Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,Z986,Z1958,Z3158⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1180,Z2253,Z3443⟩,⟨(R u79 Z556 79),(R u21 Z1452 21),Z2394,Z3689⟩,⟨(R u79 Z776 79),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z3883⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,(R Z1040 u116 116),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3521⟩,⟨Z613,(R u32 Z1513 32),(R u79 Z2427 79),Z3746⟩,⟨(R u79 Z810 79),(R u36 Z1771 36),Z2823,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z920,(R u37 Z1875 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z289,Z4042,Z289,Z289⟩,(R u21 Z1083 21),(R u57 Z2080 57),Z3327⟩,⟨⟨Z501,(R Z4145 u60 60),Z501,Z501⟩,(R Z1340 u122 122),Z2353,Z3578⟩,⟨Z690,(R u32 Z1554 32),(R u57 Z2490 57),Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u37 Z1911 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z374,(R Z4062 u60 60),Z374,Z374⟩,(R u21 Z1140 21),(R (R Z2168 u105 105) u122 122),Z3415⟩,⟨⟨(R Z538 u15 15),Z4167,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1429,Z2374,Z3653⟩,⟨Z721,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2620 u59 59),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,Z992,(R u37 Z1969 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4098 u60 60),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u32 Z1193 32),Z2261,Z3456⟩,⟨Z567,Z1470,Z2409,Z3712⟩,⟨(R u32 Z791 32),Z1729,Z2771,Z3896⟩⟩,⟨⟨⟨Z172,Z4023,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2024 36),Z3293⟩,⟨⟨Z478,Z4126,Z478,Z478⟩,Z1256,Z2329,Z3540⟩,⟨Z617,Z1518,Z2439,Z3755⟩,⟨Z818,Z1785,(R u120 Z2837 120),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3924,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),(R u120 Z2842 120)⟩,⟨⟨Z181,Z4028,Z181,Z181⟩,(R u85 Z1065 85),Z2046,Z3302⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,(R (R Z1310 u28 28) u58 58),Z2339,Z3551⟩,⟨(R u79 Z647 79),Z1536,(R Z2459 u64 64),Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4048,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1107 85),(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨⟨Z506,(R Z4151 u60 60),Z506,Z506⟩,Z1358,Z2361,Z3606⟩,⟨Z697,Z1566,(R Z2566 u58 58),Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u101 Z1934 101),Z3097⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,Z1154,(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨(R u79 Z544 79),Z1440,Z2380,Z3663⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1666 1) 37),(R u52 (R u36 Z2663 36) 52),Z3875⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,Z1026,(R u101 Z1986 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z465,Z4114,Z465,Z465⟩,(R u120 Z1215 120),(R Z2271 u100 100),Z3495⟩,⟨(R (R Z591 u28 28) u44 44),Z1500,(R u79 Z2415 79),Z3719⟩,⟨(R u32 Z796 32),Z1757,(R u120 Z2791 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,(R u52 (R u36 Z1824 36) 52),Z2858⟩,⟨⟨Z262,Z4033,Z262,Z262⟩,(R u85 Z1073 85),(R u120 Z2053 120),Z3317⟩,⟨⟨Z492,Z4136,Z492,Z492⟩,Z1325,Z2343,Z3566⟩,⟨(R u79 Z657 79),Z1546,Z2472,Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3950,(R u1 Z41 1),(R u1 Z41 1)⟩,Z930,(R u101 Z1898 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u79 Z335 79),Z4054,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1111 85),Z2154,Z3352⟩,⟨⟨Z520,(R Z4157 u60 60),Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),Z2367,Z3616⟩,⟨Z706,(R u79 Z1595 79),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,Z981,(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R Z2218 u105 105),Z3437⟩,⟨(R u79 Z550 79),(R Z1445 u96 96),Z2387,Z3670⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3880⟩⟩,⟨⟨⟨Z152,Z4014,Z152,Z152⟩,(R Z1037 u116 116),(R u101 Z1999 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,(R u120 Z1224 120),(R u37 Z2278 37),Z3506⟩,⟨Z601,Z1507,(R u79 Z2421 79),Z3735⟩,⟨(R u79 Z805 79),(R Z1762 u100 100),Z2797,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,(R u52 (R u36 Z1834 36) 52),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z286,Z4039,Z286,Z286⟩,(R u21 Z1078 21),(R u57 Z2070 57),Z3322⟩,⟨⟨Z498,Z4141,Z498,Z498⟩,(R (R Z1337 u89 89) u122 122),Z2348,Z3574⟩,⟨Z677,(R Z1550 u96 96),Z2485,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3954,(R u65 Z62 65),(R u65 Z62 65)⟩,Z941,(R u37 Z1908 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z349 u69 69),Z4058,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),(R (R Z2164 u105 105) u122 122),Z3395⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,Z1423,Z2371,Z3620⟩,⟨Z718,(R Z1601 u96 96),(R u52 Z2601 52),Z3840⟩⟩,⟨⟨⟨Z113,Z3997,Z113,Z113⟩,Z988,(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,Z2255,Z3447⟩,⟨(R u79 Z557 79),(R u21 Z1456 21),Z2399,Z3707⟩,⟨Z777,(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),Z3885⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4018,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1041 u116 116),(R u36 Z2016 36),(R Z3261 u125 125)⟩,⟨⟨Z475,Z4123,Z475,Z475⟩,(R u57 Z1245 57),(R u101 Z2311 101),Z3522⟩,⟨Z614,(R u32 Z1514 32),(R u79 Z2428 79),Z3747⟩,⟨(R u79 Z812 79),(R u36 Z1773 36),Z2824,(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R u37 Z1879 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z291,Z4043,Z291,Z291⟩,(R u21 Z1085 21),Z2117,Z3328⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,Z1341,Z2354,Z3579⟩,⟨Z692,(R u32 Z1557 32),Z2511,Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R u37 Z1913 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z375,Z4063,Z375,Z375⟩,(R u21 Z1141 21),(R Z2169 u122 122),Z3417⟩,⟨(R u79 Z539 79),Z1430,Z2375,Z3654⟩,⟨Z723,(R (R u32 Z1630 32) u64 64),(R (R Z2643 u113 113) u116 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u52 Z996 52),(R u37 Z1970 37),Z3200⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,(R u32 Z1196 32),Z2262,Z3458⟩,⟨Z576,(R u85 Z1475 85),Z2411,Z3713⟩,⟨Z792,Z1732,Z2773,Z3899⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,(R u85 Z1060 85),Z2026,(R u120 Z3295 120)⟩,⟨⟨Z479,Z4127,Z479,Z479⟩,Z1288,Z2330,Z3545⟩,⟨Z618,Z1519,Z2444,Z3756⟩,⟨Z821,Z1809,(R u120 Z2838 120),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3926,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R u65 Z862 65) 85),(R Z1815 u100 100),Z2849⟩,⟨⟨Z184,Z4029,Z184,Z184⟩,(R u85 Z1066 85),(R u120 Z2047 120),(R u120 Z3304 120)⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,(R (R Z1311 u28 28) u58 58),Z2340,Z3560⟩,⟨(R u79 Z648 79),Z1543,(R (R Z2460 u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4049,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1108 85),(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R (R Z1363 u28 28) u59 59),Z2362,Z3613⟩,⟨Z700,Z1571,Z2586,Z3820⟩⟩,⟨⟨⟨Z87,Z3985,Z87,Z87⟩,Z970,(R u101 Z1936 101),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨(R u79 Z545 79),(R Z1441 u96 96),Z2382,Z3665⟩,⟨(R u79 Z768 79),(R u37 (R u1 Z1672 1) 37),(R (R (R u52 Z2669 52) u56 56) u60 60),Z3876⟩⟩,⟨⟨⟨Z146,(R Z4011 u60 60),Z146,Z146⟩,Z1027,(R u101 Z1987 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z466,Z4115,Z466,Z466⟩,(R u120 Z1218 120),(R Z2273 u100 100),Z3500⟩,⟨Z592,(R u32 Z1501 32),Z2416,Z3721⟩,⟨(R u32 Z797 32),Z1758,(R u120 Z2792 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R u36 Z1825 36),(R u120 Z2887 120)⟩,⟨⟨(R Z271 u5 5),Z4034,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2057 120),Z3318⟩,⟨⟨Z495,(R Z4138 u60 60),Z495,Z495⟩,Z1326,Z2344,Z3569⟩,⟨(R u79 Z660 79),(R Z1547 u96 96),Z2482,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u79 Z343 79),Z4055,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1112 85),Z2156,Z3378⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,(R Z1367 u59 59),Z2368,Z3617⟩,⟨Z707,(R u79 Z1596 79),(R (R Z2592 u113 113) u122 122),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,Z984,(R u101 Z1941 101),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z411 1),Z4088,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),Z2250,Z3439⟩,⟨(R u79 Z551 79),(R Z1446 u96 96),Z2388,Z3672⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3881⟩⟩,⟨⟨⟨Z155,Z4015,Z155,Z155⟩,(R Z1038 u116 116),(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,(R u120 Z1227 120),(R u37 Z2296 37),Z3517⟩,⟨Z611,(R u32 Z1511 32),(R u79 Z2424 79),Z3739⟩,⟨(R u79 Z807 79),Z1765,Z2804,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z905,(R u52 (R u36 Z1837 36) 52),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z287,Z4040,Z287,Z287⟩,(R u21 Z1079 21),(R u57 Z2074 57),Z3323⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,(R (R Z1338 u89 89) u122 122),Z2349,Z3575⟩,⟨Z683,(R Z1552 u96 96),Z2486,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3956,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,(R u37 Z1909 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z370,Z4059,Z370,Z370⟩,(R u21 Z1131 21),(R (R Z2166 u105 105) u122 122),Z3399⟩,⟨⟨(R Z533 u15 15),(R Z4165 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1424,Z2372,Z3632⟩,⟨Z719,(R u32 Z1609 32),(R u52 Z2604 52),Z3841⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4092,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1187 32),Z2256,Z3452⟩,⟨Z565,(R u21 Z1461 21),(R Z2404 u15 15),Z3708⟩,⟨(R u32 Z789 32),(R u36 Z1726 36),Z2753,Z3886⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4020,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1044 21),Z2020,Z3291⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3524⟩,⟨Z615,(R u32 Z1515 32),Z2429,Z3749⟩,⟨Z814,(R u36 Z1774 36),Z2826,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57)⟩,⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),Z2124,Z3331⟩,⟨⟨Z503,Z4147,Z503,Z503⟩,Z1352,Z2356,Z3591⟩,⟨Z693,(R u32 Z1558 32),Z2541,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,Z959,Z1931,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z379,Z4064,Z379,Z379⟩,(R u21 Z1142 21),Z2170,Z3418⟩,⟨Z541,Z1434,Z2376,Z3656⟩,⟨(R u79 Z761 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u52 (R u36 Z2650 36) 52),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u52 Z1008 52),(R u37 Z1972 37),Z3204⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,(R u32 Z1199 32),Z2265,Z3471⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1481 85),(R u79 Z2412 79),Z3715⟩,⟨(R u32 Z793 32),Z1737,(R Z2776 u56 56),Z3900⟩⟩,⟨⟨⟨Z175,Z4025,Z175,Z175⟩,(R u85 Z1061 85),(R u36 Z2029 36),Z3296⟩,⟨⟨Z480,Z4128,Z480,Z480⟩,Z1294,Z2332,Z3546⟩,⟨(R (R Z640 u5 5) u15 15),Z1525,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u120 Z2839 120),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3927,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R u65 Z868 65) 85),(R u52 (R u36 Z1821 36) 52),Z2851⟩,⟨⟨(R Z191 u100 100),(R Z4031 u60 60),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1068 85),(R u120 Z2051 120),(R u120 Z3307 120)⟩,⟨⟨Z489,Z4134,Z489,Z489⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3563⟩,⟨Z654,Z1544,(R (R Z2461 u44 44) u64 64),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z331 79),Z4051,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1109 85),(R Z2142 u58 58),Z3341⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,(R (R Z1364 u28 28) u59 59),Z2365,Z3614⟩,⟨Z701,(R Z1579 u15 15),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3823⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,Z971,(R u101 Z1937 101),(R u57 Z3106 57)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3434⟩,⟨Z546,(R Z1442 u96 96),Z2383,Z3666⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1677 1) 37),Z2700,Z3878⟩⟩,⟨⟨⟨Z149,(R Z4012 u60 60),Z149,Z149⟩,Z1029,(R u101 Z1997 101),(R Z3210 u122 122)⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,Z1220,(R Z2274 u100 100),Z3501⟩,⟨Z593,(R u32 Z1503 32),(R u79 Z2417 79),Z3722⟩,⟨(R Z799 u15 15),(R Z1760 u100 100),(R u120 Z2793 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,Z898,(R u52 (R u36 Z1828 36) 52),(R u120 Z2900 120)⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,Z1076,(R Z2059 u100 100),Z3319⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,Z1331,Z2345,Z3570⟩,⟨(R Z669 u69 69),(R Z1548 u96 96),Z2483,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z934,Z1905,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u79 Z344 79),Z4056,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1128,Z2158,Z3384⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,(R Z1388 u89 89),Z2369,Z3618⟩,⟨Z709,(R u79 Z1598 79),(R (R Z2593 u116 116) u122 122),Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,Z1957,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z414 1),Z4089,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1171 85),Z2252,Z3441⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),Z2390,Z3684⟩,⟨(R u79 Z775 79),Z1712,(R u37 (R u21 Z2720 21) 37),Z3882⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4016,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1039 u116 116),Z2009,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z473,(R Z4121 u60 60),Z473,Z473⟩,(R u57 Z1239 57),Z2299,Z3519⟩,⟨Z612,(R u32 Z1512 32),(R u79 Z2426 79),Z3742⟩,⟨(R u79 Z808 79),(R u36 Z1770 36),Z2806,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3937 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,(R (R u36 Z1840 36) u44 44),(R u120 Z2909 120)⟩,⟨⟨Z288,Z4041,Z288,Z288⟩,(R u21 Z1080 21),(R u57 Z2076 57),Z3325⟩,⟨⟨Z500,Z4143,Z500,Z500⟩,(R (R Z1339 u89 89) u122 122),Z2351,Z3577⟩,⟨Z684,Z1553,Z2487,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3958 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,(R u37 Z1910 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z372,Z4060,Z372,Z372⟩,(R u21 Z1133 21),(R (R Z2167 u105 105) u122 122),Z3412⟩,⟨⟨(R Z534 u15 15),(R Z4166 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,Z1428,Z2373,Z3652⟩,⟨Z720,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2613,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4097 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1190 32),Z2259,Z3454⟩,⟨Z566,(R u21 Z1467 21),(R Z2406 u15 15),Z3710⟩,⟨Z790,(R u36 Z1727 36),Z2770,Z3895⟩⟩,⟨⟨⟨Z162,Z4021,Z162,Z162⟩,(R u21 Z1057 21),(R u36 Z2022 36),(R u120 Z3292 120)⟩,⟨⟨Z477,Z4125,Z477,Z477⟩,(R u57 Z1251 57),(R (R Z2325 u105 105) u125 125),Z3525⟩,⟨Z616,(R u32 Z1516 32),Z2435,Z3752⟩,⟨Z816,Z1782,(R Z2829 u56 56),Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z923,(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),Z2135,Z3333⟩,⟨⟨Z504,Z4148,Z504,Z504⟩,Z1353,Z2358,Z3593⟩,⟨Z694,(R u32 Z1560 32),Z2548,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,Z967,(R u101 Z1932 101),(R u123 Z3085 123)⟩,⟨⟨Z388,Z4081,Z388,Z388⟩,(R u21 Z1143 21),Z2188,Z3424⟩,⟨Z542,Z1435,Z2377,Z3660⟩,⟨(R u79 Z763 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u52 Z2651 52),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1016,Z1983,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z462,Z4101,Z462,Z462⟩,(R Z1205 u56 56),Z2268,Z3488⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1487 85),Z2413,Z3716⟩,⟨(R u32 Z794 32),Z1755,(R Z2777 u56 56),Z3901⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,(R u85 Z1062 85),(R Z2035 u56 56),(R u120 Z3298 120)⟩,⟨⟨Z481,(R Z4130 u60 60),Z481,Z481⟩,Z1305,Z2333,Z3547⟩,⟨(R (R Z644 u5 5) u15 15),Z1532,(R Z2457 u44 44),Z3759⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1812 u100 100),(R u120 Z2840 120),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
