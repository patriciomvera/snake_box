import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607917) (lf 16846135515) (lf 8523849851)) (node (lf 44532435656713) (lf 139100906021045) (lf 53332488618016) (lf 3326211)) (node (lf 999903581619568782) (lf 15503777927) (lf 1941613) (lf 3211615)) (node (lf 8560118009301034107016) (lf 16174948559) (lf 9445818464107210014928) (lf 126456722931776))) (node (node (lf 9463472261) (lf 522450545680990244) (lf 68725718556749) (lf 563017031416119388)) (node (lf 5704425491) (lf 140200686117051) (lf 55531981545509) (lf 3227941)) (node (lf 123708011454609) (lf 1695949) (lf 132507057627309) (lf 3187075)) (node (lf 12685025453) (lf 6107619411) (lf 1007667) (lf 139652339056726))) (node (node (lf 9597689991) (lf 12416614568) (lf 69825498701915) (lf 69826438225983)) (node (lf 1237015) (lf 7121298999747529801888) (lf 4353927054535982596166) (lf 3195187)) (node (lf 125905424130181) (lf 15906611405) (lf 13503521126143398363182) (lf 105564391079976)) (node (lf 12819243183) (lf 9003002018649834406084) (lf 2056371) (lf 12819243183))) (node (node (lf 9731907719) (lf 4094124085) (lf 15101321423) (lf 141304358904001)) (node (lf 12550627475) (lf 14295801989) (lf 7047274537) (lf 3211591)) (node (lf 1384489) (lf 14027448463) (lf 1974385) (lf 131953475846196)) (node (lf 35737416605713) (lf 9076798002144061571222) (lf 16980549845) (lf 35737416605713)))) (node (node (node (lf 1106053) (lf 132504104607889) (lf 53332555817045) (lf 8523833403)) (node (lf 7674638256168252850312) (lf 139100905971885) (lf 9445746397716005191840) (lf 3326217)) (node (lf 532513) (lf 1035945575865442438) (lf 68727060930637) (lf 3309923)) (node (lf 163831125229612) (lf 15101206733) (lf 9445818464106941382832) (lf 117661971955796))) (node (node (lf 10000375941) (lf 99517816152213) (lf 123709890978005) (lf 563013732344234044)) (node (lf 434197) (lf 17114325179) (lf 4280113054993776934948) (lf 3211559)) (node (lf 29139809902597) (lf 5436448837) (lf 1080994217999302828) (lf 1179664)) (node (lf 15906218149) (lf 14295916691) (lf 4501537042519412064306) (lf 138553498501216))) (node (node (lf 13355835527) (lf 8254890043) (lf 69825364451415) (lf 572024230268092478)) (node (lf 14429642899) (lf 9445602264933327044768) (lf 9076870068535266394310) (lf 3162431)) (node (lf 1026915284316102788) (lf 5436465223) (lf 132507192058031) (lf 125355600674856)) (node (lf 16040583343) (lf 9003002017000365523092) (lf 9224480056518695862450) (lf 16040583343))) (node (node (lf 9887797121270329483268) (lf 4362575925) (lf 17114587355) (lf 141304224555201)) (node (lf 6241345557) (lf 125908377182341) (lf 7584161833) (lf 3162443)) (node (lf 26940786647049) (lf 16040845519) (lf 62129856716849) (lf 1736788)) (node (lf 62125695639569) (lf 123709622509781) (lf 16443416757) (lf 62125695639569)))) (node (node (node (lf 1089541) (lf 1378133375302656018) (lf 6241869909) (lf 17114816731)) (node (lf 5570224147) (lf 69823350956091) (lf 1859683) (lf 3326221)) (node (lf 6510092321) (lf 14564237449) (lf 13429734148748914294828) (lf 3309933)) (node (lf 3288703013) (lf 16175079633) (lf 958547) (lf 131955623329876))) (node (node (lf 13221798021) (lf 6936804533563976614036) (lf 139103322218709) (lf 139104127525053)) (node (lf 5704687637) (lf 35738356260897) (lf 8707908163813707907236) (lf 3162411)) (node (lf 55528894275589) (lf 6241755205) (lf 69826572574823) (lf 123154966773776)) (node (lf 3288719399) (lf 1744981) (lf 2007251) (lf 138553766936676))) (node (node (lf 7305658333200028598407) (lf 4501284810151336230938) (lf 12913288357382577635406) (lf 9445881521099733975230)) (node (lf 2214780937) (lf 46734412128261) (lf 9076870068535266164902) (lf 3326271)) (node (lf 1324083581899038726) (lf 7449731143) (lf 140203773452495) (lf 139649252048936)) (node (lf 35737416622121) (lf 52232641372183) (lf 958517) (lf 35737416622121))) (node (node (lf 113809185431687) (lf 8389140541) (lf 17114587343) (lf 1157563658807279808)) (node (lf 270233571573268492) (lf 56630687883271) (lf 16175145191) (lf 3293515)) (node (lf 468400752277356552) (lf 62128917192783) (lf 508967238012370992) (lf 1884262)) (node (lf 106114751783081) (lf 123159866687700) (lf 974935) (lf 106114751783081)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 6510321749) (lf 68727732019293)) (node (lf 7748434236364146507923) (lf 1432213955031851066) (lf 15436906723) (lf 3326231)) (node (lf 53330676293649) (lf 1044953874094915720) (lf 132507057823949) (lf 3285391)) (node (lf 3020201997) (lf 1728595) (lf 974931) (lf 125358687682646))) (node (node (lf 4764803079) (lf 9002857884217955877012) (lf 1135030266232520908) (lf 9445872513899808129212)) (node (lf 117110136283283) (lf 35738289045536) (lf 1892455) (lf 3309867)) (node (lf 99517413531813) (lf 14832771277) (lf 69826572574767) (lf 138548129792016)) (node (lf 7449468967) (lf 522464291522641940) (lf 2023635) (lf 139653412798566))) (node (node (lf 1140924421) (lf 1548349) (lf 123710025162959) (lf 141304359002353)) (node (lf 1476558856) (lf 1459221259950268420) (lf 7047274597) (lf 3227973)) (node (lf 127004935774343) (lf 4058707078566841466894) (lf 1144046262788341966) (lf 117659824472116)) (node (lf 62126769446959) (lf 531472590289027094) (lf 7852564565) (lf 62126769446959))) (node (node (lf 11745222791) (lf 8389107757) (lf 53332689952801) (lf 3227907)) (node (lf 10805797015) (lf 15503843527) (lf 132506789388457) (lf 3244369)) (node (lf 6789194545579406164104) (lf 62128917192721) (lf 132507192107185) (lf 116561118134336)) (node (lf 132504104607919) (lf 8255152219) (lf 17114783975) (lf 132504104607919))))) (node (node (node (node (lf 155653) (lf 106114751733905) (lf 14832853147) (lf 8389615707)) (node (lf 44533509398537) (lf 106115557138605) (lf 141302345474209) (lf 3350935)) (node (lf 999903581619536014) (lf 127008023109831) (lf 68727060930661) (lf 3277151)) (node (lf 385069) (lf 14027448465) (lf 9445818464107210014896) (lf 131954281152576))) (node (node (lf 10000343173) (lf 522450545680990228) (lf 6241820749) (lf 563017031416119356)) (node (lf 3556941843) (lf 12953575599) (lf 59930162274341) (lf 3309861)) (node (lf 1351717) (lf 1794255) (lf 139104127590605) (lf 3219847)) (node (lf 15906250925) (lf 5839151123) (lf 811091) (lf 125359358771296))) (node (node (lf 10134560903) (lf 12886417576) (lf 53332690001999) (lf 572024230805094494)) (node (lf 5838659603) (lf 9445602264933595545776) (lf 4353927054535982596134) (lf 3277107)) (node (lf 125906229502117) (lf 15906480269) (lf 13503584177088541343790) (lf 116559507521576)) (node (lf 16040468655) (lf 8117540287063797563540) (lf 1859795) (lf 16040468655))) (node (node (lf 11342520455) (lf 68723570860085) (lf 17114603743) (lf 141304358772929)) (node (lf 14698111123) (lf 15369543813) (lf 7584161893) (lf 3227975)) (node (lf 26940786663461) (lf 14966972615) (lf 62129856946281) (lf 138550545711156)) (node (lf 62126769446957) (lf 9076770979996205891734) (lf 16980549813) (lf 62126769446957)))) (node (node (node (lf 1204357) (lf 1466419) (lf 68725987057755) (lf 17114833147)) (node (lf 7674638256168252833928) (lf 864795044787683500) (lf 9445746397716005126304) (lf 3178765)) (node (lf 794657) (lf 14027382981) (lf 68727060930605) (lf 3342691)) (node (lf 1433773) (lf 16174948557) (lf 9445818463007429755056) (lf 123159530176596))) (node (node (lf 11074117765) (lf 103916265447573) (lf 139103322218715) (lf 141304224653533)) (node (lf 696341) (lf 17114325167) (lf 4280131071041755185188) (lf 3227943)) (node (lf 55528894308389) (lf 6241787981) (lf 1135039063399170220) (lf 105562780467216)) (node (lf 12684992653) (lf 14698602707) (lf 2023669) (lf 139653010145376))) (node (node (lf 11208417415) (lf 4228341811) (lf 69825364418639) (lf 572022031244836926)) (node (lf 14429642887) (lf 9445602263833815416992) (lf 9076870068535266394278) (lf 3211583)) (node (lf 1368103) (lf 6376005711) (lf 140203907735759) (lf 126455112319016)) (node (lf 16040452239) (lf 9003002018649834291348) (lf 1024117) (lf 16040452239))) (node (node (lf 112161729912964) (lf 68723839311925) (lf 140202699579599) (lf 141303419248833)) (node (lf 6241394709) (lf 1026937276964839556) (lf 132506789404901) (lf 3195211)) (node (lf 468400752277372964) (lf 16040714383) (lf 62129722499121) (lf 1753174)) (node (lf 62126769446929) (lf 14564384981) (lf 2023543) (lf 62126769446929)))) (node (node (node (lf 872488965) (lf 12550840499) (lf 8389369947) (lf 17114816699)) (node (lf 10134659219) (lf 69823350956079) (lf 6913040483) (lf 3162383)) (node (lf 4362346513) (lf 1044953874766020804) (lf 13429788193594314162220) (lf 3342701)) (node (lf 4094042157) (lf 15101206673) (lf 958515) (lf 138552693194836))) (node (node (lf 1105927) (lf 9002857885867424759972) (lf 139103322218701) (lf 9445872513900345131228)) (node (lf 5704425477) (lf 35738289143856) (lf 9003056068993060733092) (lf 3195179)) (node (lf 10773132750418941878276) (lf 7315497029) (lf 62129856897103) (lf 125353990062096)) (node (lf 4228259887) (lf 51132995510293) (lf 2007219) (lf 139653278580836))) (node (node (lf 1122313) (lf 12819341499) (lf 123710025195735) (lf 9445881521099197104318)) (node (lf 2214764553) (lf 55530505150469) (lf 9076870067985174806694) (lf 3350935)) (node (lf 1324114368627269638) (lf 5302181903) (lf 140203773452463) (lf 1474612)) (node (lf 26941189333009) (lf 531476438915366982) (lf 8389566565) (lf 26941189333009))) (node (node (lf 11745239183) (lf 4094074925) (lf 1843297) (lf 3162371)) (node (lf 414348759649124364) (lf 1468220762757849094) (lf 132506789404841) (lf 3342667)) (node (lf 128105521160359) (lf 53331750412305) (lf 508966138500743216) (lf 1966192)) (node (lf 97318524493969) (lf 1794139) (lf 8523800679) (lf 97318524493969)))) (node (node (node (lf 2483200005) (lf 33538661834789) (lf 68725987057741) (lf 68727732019261)) (node (lf 1220629) (lf 1432213955031851054) (lf 1876069) (lf 3244315)) (node (lf 12953329809) (lf 1044953874766020744) (lf 132507057823917) (lf 3309935)) (node (lf 7315234853) (lf 5839167571) (lf 974899) (lf 126458199326806))) (node (node (lf 2617434119) (lf 9002857885867424645268) (lf 1135028616763703500) (lf 9335178535360133824700)) (node (lf 117110136283269) (lf 35738154827808) (lf 61029942616135) (lf 3326251)) (node (lf 125905692598437) (lf 15906513101) (lf 69826438291535) (lf 139647641436176)) (node (lf 7449600047) (lf 522468140014665748) (lf 2023603) (lf 138554572243056))) (node (node (lf 2751537157) (lf 35738222026805) (lf 140202833862871) (lf 141304359002337)) (node (lf 2147663880) (lf 14295867589) (lf 57731273498665) (lf 3293509)) (node (lf 127005338427527) (lf 14027448519) (lf 1080995317645164718) (lf 123157382692916)) (node (lf 62125695688721) (lf 531476438915268630) (lf 7852564533) (lf 62125695688721))) (node (node (lf 13892706439) (lf 95509714830349899919687724) (lf 53332622934096) (lf 3252619)) (node (lf 12819112087) (lf 13893165191) (lf 15638241449) (lf 3293521)) (node (lf 8560118009301034123428) (lf 12396644407632502292496) (lf 141303419347177) (lf 117660629778496)) (node (lf 106114751766697) (lf 6376087635) (lf 17114783959) (lf 106114751766697))))) (node (node (node (node (lf 155655) (lf 132504104607913) (lf 9224371956933029675162) (lf 8389615675)) (node (lf 7674638247921714299016) (lf 139101174472885) (lf 9445746397716005191888) (lf 3178761)) (node (lf 1318945) (lf 127007486173319) (lf 62129722662989) (lf 3293535)) (node (lf 483373) (lf 132506252353743) (lf 8892402629997261095088) (lf 138551351017536))) (node (node (lf 11074084997) (lf 522446697188851732) (lf 8389369941) (lf 563017031415988284)) (node (lf 46732801122323) (lf 140200686117039) (lf 4280131071041755430980) (lf 3326245)) (node (lf 29140078370853) (lf 14631420108) (lf 139104127590573) (lf 92368640737296)) (node (lf 12684992677) (lf 14430150867) (lf 811059) (lf 126458870415456))) (node (node (lf 11208302727) (lf 4228358203) (lf 69825498701911) (lf 572024230805094462)) (node (lf 5838659591) (lf 9445602264933595545760) (lf 4353900032388126785574) (lf 3309875)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 140203907735783) (lf 117659019165736)) (node (lf 12819226791) (lf 9003002018649834406036) (lf 1859763) (lf 12819226791))) (node (node (lf 11342520453) (lf 8389107771) (lf 140202699612375) (lf 141304224686305)) (node (lf 14698373275) (lf 125908377247941) (lf 62129454227497) (lf 3293511)) (node (lf 22542605918217) (lf 16040714439) (lf 62129856946257) (lf 139650057355316)) (node (lf 35737416572945) (lf 9076798002144061472918) (lf 16443547861) (lf 35737416572945)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 6510321755) (lf 16980599003)) (node (lf 1543675923) (lf 1135012671898730668) (lf 9445746397715736690848) (lf 3195149)) (node (lf 4362346513) (lf 14564253893) (lf 68726792429645) (lf 3178861)) (node (lf 12483674284) (lf 14027432081) (lf 1007733) (lf 125358553464916))) (node (node (lf 11074183301) (lf 101716973625493) (lf 139103053766869) (lf 141304224653501)) (node (lf 3556941829) (lf 1581121) (lf 9003074085041039229124) (lf 3260711)) (node (lf 55528088969221) (lf 7315529805) (lf 1135037413527748780) (lf 116557896908816)) (node (lf 15906349229) (lf 14430134419) (lf 2056437) (lf 126459138850916))) (node (node (lf 13355901063) (lf 4228341787) (lf 12913153249393756520526) (lf 9445881521099734106334)) (node (lf 2214780949) (lf 1613893) (lf 8781695141208057757862) (lf 3277119)) (node (lf 56628003282983) (lf 7449747535) (lf 140203907735727) (lf 131952670539816)) (node (lf 8781505959783715618958) (lf 1761367) (lf 958565) (lf 8781505959783715618958))) (node (node (lf 1216014781417381894) (lf 4362575917) (lf 14967038159) (lf 1157564759124345024)) (node (lf 6241624097) (lf 1630279) (lf 15638257893) (lf 3244363)) (node (lf 468396903785332744) (lf 8781650092566125265038) (lf 508967238281003088) (lf 1835104)) (node (lf 91882494582086001678942224) (lf 15101272279) (lf 1040503) (lf 91882494582086001678942224)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 53332555767885) (lf 16846119099)) (node (lf 10403094675) (lf 1432179870104240174) (lf 194620404039779) (lf 3162391)) (node (lf 6509830161) (lf 972891882010476680) (lf 13429788191944442740780) (lf 3162479)) (node (lf 7315267629) (lf 16174948497) (lf 1007735) (lf 139652204838996))) (node (node (lf 1543577607) (lf 9002857885867424759956) (lf 139103053717709) (lf 9445872513900345131196)) (node (lf 5704687637) (lf 35738289143840) (lf 9003074083391570215076) (lf 3244331)) (node (lf 10773348923201055662084) (lf 7315628109) (lf 62129856897071) (lf 126453501706256)) (node (lf 7449485359) (lf 522468140014780484) (lf 2056439) (lf 131956831289446))) (node (node (lf 1140924423) (lf 12685107355) (lf 140202833862875) (lf 9445881518900173848766)) (node (lf 17593662603272) (lf 55531042021381) (lf 1908841) (lf 3178821)) (node (lf 96218610196615) (lf 7449862223) (lf 131407143362735) (lf 105565196386356)) (node (lf 62125695688745) (lf 423386199232135190) (lf 8389566549) (lf 62125695688745))) (node (node (lf 13892722831) (lf 68723570810925) (lf 53332690051153) (lf 3187075)) (node (lf 414364153214615572) (lf 1468229558850871302) (lf 15638257833) (lf 3178833)) (node (lf 101716705222821) (lf 62128917192781) (lf 141303419363565) (lf 2064508)) (node (lf 132503030849705) (lf 6376104027) (lf 8523800663) (lf 132503030849705)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 6510321741) (lf 68727731888189)) (node (lf 172051) (lf 1432213954964701230) (lf 59930162520133) (lf 3277083)) (node (lf 15100813457) (lf 1044953874766004360) (lf 139104396091597) (lf 3342703)) (node (lf 7315365933) (lf 6107603027) (lf 1007715) (lf 131955757547606))) (node (node (lf 4764917767) (lf 106115288703145) (lf 1826911) (lf 9445872510601273245884)) (node (lf 98966046916740) (lf 106115691389105) (lf 61029808365639) (lf 3178801)) (node (lf 99517145063557) (lf 14832738501) (lf 69826438291503) (lf 98967321215016)) (node (lf 4058562945784431820814) (lf 121510599237781) (lf 2056419) (lf 139654083887216))) (node (node (lf 2751602697) (lf 4362575931) (lf 15101321431) (lf 141304359002305)) (node (lf 2147647496) (lf 15369609413) (lf 7584161895) (lf 3342661)) (node (lf 95668787273862) (lf 14966989007) (lf 1144046262788145326) (lf 125356405981236)) (node (lf 35737416605737) (lf 9076798002144061571270) (lf 7852433461) (lf 35737416605737))) (node (node (lf 13892968591) (lf 106115557187765) (lf 53332622934048) (lf 3260675)) (node (lf 12819062935) (lf 15503909063) (lf 16175145129) (lf 3342673)) (node (lf 8560081976655523119240) (lf 12396716465226540220432) (lf 141303419347153) (lf 123158187999296)) (node (lf 132503030833321) (lf 6376087579) (lf 16577781975) (lf 132503030833321))))) (node (node (node (node (lf 141838207991812) (lf 132503030800529) (lf 1810525) (lf 8523833435)) (node (lf 7674638256168252850316) (lf 139101174472877) (lf 8302034753247350751392) (lf 3211529)) (node (lf 270353) (lf 127008023044231) (lf 62129722662957) (lf 3318163)) (node (lf 483375) (lf 132505178595473) (lf 9445818464107209818288) (lf 139650862661696))) (node (node (lf 13221568645) (lf 522450545680875540) (lf 8389369933) (lf 563017030879117372)) (node (lf 172037) (lf 17114341567) (lf 4280131071041755430948) (lf 3162407)) (node (lf 55528357437477) (lf 1679437) (lf 1135039063399366828) (lf 98965710602256)) (node (lf 11611185293) (lf 14698586323) (lf 679987) (lf 131956428636256))) (node (node (lf 13355786375) (lf 4094124083) (lf 69825498701903) (lf 572024230804963390)) (node (lf 1252047976952643590) (lf 9445602264933595480224) (lf 4353927054535982366758) (lf 3326269)) (node (lf 810742502202318980) (lf 1695823) (lf 132507192058063) (lf 123156577386536)) (node (lf 16040452263) (lf 9002984002601856041108) (lf 1728691) (lf 16040452263))) (node (node (lf 11342585993) (lf 35738221977645) (lf 14967070935) (lf 141304224686273)) (node (lf 119859250946194) (lf 117111747289221) (lf 7047258153) (lf 3342663)) (node (lf 26940786663433) (lf 13893165199) (lf 62129856946225) (lf 1572928)) (node (lf 62126769446953) (lf 9076798001593970114710) (lf 16443547829) (lf 62126769446953)))) (node (node (node (lf 9798992004) (lf 3557187603) (lf 68725718605909) (lf 16980598971)) (node (lf 1812127763) (lf 1564735) (lf 9445746396616225063072) (lf 3244301)) (node (lf 6509830161) (lf 15638077639) (lf 68726792429613) (lf 3195245)) (node (lf 1417261) (lf 132506252353741) (lf 958563) (lf 126458065109076))) (node (node (lf 13221666949) (lf 103915996881045) (lf 123709890928845) (lf 141304224522429)) (node (lf 5704425477) (lf 35738356260913) (lf 9003074085041039229092) (lf 3326247)) (node (lf 55528894341157) (lf 5436448781) (lf 1957999) (lf 117657408552976)) (node (lf 1433647) (lf 14698569875) (lf 2007267) (lf 131956697071716))) (node (node (lf 13356032135) (lf 8254906427) (lf 12913288357932669026382) (lf 9445881521099734106302)) (node (lf 1543675913) (lf 55531042086981) (lf 9076843046387410583718) (lf 3309887)) (node (lf 56627600613383) (lf 6375989319) (lf 132507191861423) (lf 138549740404776)) (node (lf 1450033) (lf 52232641470535) (lf 958549) (lf 1450033))) (node (node (lf 9731956871) (lf 68723839311917) (lf 17114587351) (lf 1157564758318907584)) (node (lf 6241624085) (lf 56630687948871) (lf 128108608659625) (lf 3260747)) (node (lf 468400752277372936) (lf 1712209) (lf 508967238281003056) (lf 1867876)) (node (lf 91882494649641645491191824) (lf 15101272277) (lf 974951) (lf 91882494649641645491191824)))) (node (node (node (lf 2483101701) (lf 12550824083) (lf 68725987057749) (lf 2072701)) (node (lf 10403111059) (lf 11732696719620923932718) (lf 15504023779) (lf 3277079)) (node (lf 6510092321) (lf 1044949476048404616) (lf 139104396091621) (lf 3211631)) (node (lf 4094009381) (lf 132506252353681) (lf 974947) (lf 123159664394326))) (node (node (lf 2617319431) (lf 9002839869819446395028) (lf 1008927827197329612) (lf 9445872513900345000124)) (node (lf 46732801122309) (lf 292768064666468384) (lf 9003074085041038983332) (lf 3260715)) (node (lf 10773348927599370608644) (lf 14027432133) (lf 69826572574799) (lf 131951059927056)) (node (lf 4228243495) (lf 522468140014780436) (lf 2023651) (lf 138553901154406))) (node (node (lf 2751537159) (lf 9224227824150620029082) (lf 15101321435) (lf 9408965512754617893054)) (node (lf 2147663892) (lf 1459212463857246212) (lf 62129454243941) (lf 3195205)) (node (lf 127005338443943) (lf 7449731087) (lf 140203773255855) (lf 116560312827956)) (node (lf 35737416622097) (lf 531476438915366934) (lf 8389566517) (lf 35737416622097))) (node (node (lf 113811198713999) (lf 8389107765) (lf 53332690051105) (lf 3195139)) (node (lf 414364153214615564) (lf 14430101703) (lf 16175145189) (lf 3211601)) (node (lf 97318121808009) (lf 53331750395921) (lf 132507192107217) (lf 2080894)) (node (lf 106114751783057) (lf 6241869907) (lf 7986798679) (lf 106114751783057)))) (node (node (node (lf 4630814725) (lf 270245118056103956) (lf 8389402717) (lf 68726792364093)) (node (lf 3556941843) (lf 12953575611) (lf 59930162520101) (lf 3195173)) (node (lf 15101075617) (lf 181425459019852) (lf 139104396091565) (lf 3252619)) (node (lf 11879686309) (lf 5704933395) (lf 1007699) (lf 138552827412566))) (node (node (lf 4765048839) (lf 12886417588) (lf 53332690034775) (lf 2089087)) (node (lf 116558232961156) (lf 106115557105825) (lf 61029808136231) (lf 3244337)) (node (lf 125906229469349) (lf 15906480325) (lf 13503584177088541540430) (lf 1376296)) (node (lf 11879702695) (lf 121510330671253) (lf 2056403) (lf 139654889193596))) (node (node (lf 9740061023700435124228) (lf 68723839311931) (lf 140202833862863) (lf 141304358904033)) (node (lf 1270064576834265106) (lf 15369674949) (lf 62129454243881) (lf 3162439)) (node (lf 126455515504774) (lf 16040730831) (lf 1144045712428351662) (lf 126455917625396)) (node (lf 62125695672361) (lf 8191327264458147414166) (lf 16980549861) (lf 62125695672361))) (node (node (lf 1187857) (lf 139101174472891) (lf 53332622835744) (lf 3293443)) (node (lf 999887088542466190) (lf 14430036103) (lf 1080992019110461608) (lf 3162463)) (node (lf 8560118009301034123400) (lf 15101206735) (lf 132507057660081) (lf 125357211287616)) (node (lf 106114751766673) (lf 14967087323) (lf 2056315) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f063b884dd0ee5 0x8ea3e1c0b101ad 0x191a118c2310b66 0xe6c1eb423b8c02) (w 0x18842cf83b48f8b 0xa84152818c8f8f 0x16642cf86468543 0xf6c2cc83d48f93)) (q (w 0x18f42d6863887ab 0x18e6058822287b7 0x18f62fd846b07b9 0x12c625885af096d) (w 0xc9403580710109 0x16e42df864c80e3 0x1f2e22b8324896f 0x16c41e147cd88c2))) (q (q (w 0x16fc1e243c38796 0x18ca1e5c5e10c66 0xeda3e7c5e10c16 0x17ec1f047d18736) (w 0x1f5630086248fa7 0xf7e1ef85b907c9 0xf1a1f2c45905ee 0x88a3ebc0bb05c2)) (q (w 0x169c2c882690152 0x1ab638c86ac8fb3 0x1d843b185170eb9 0xa7c151818c8fb7) (w 0xa8e24984c0853f 0x1f76305865d0c6d 0x1d3c3a485170f9d 0x1d0e3a1874d0ea2)))) (q (q (q (w 0x18da3efc7230dd5 0x178c3ee47e18c16 0x198c24447e3850a 0x6323f2c11f08c6) (w 0x13742b847e78556 0xb7c28b84ac8fd3 0x1fb617e84ce8fd7 0x190a3f7c2fd07c5)) (q (w 0x167c32147f18c02 0xeea3fac3d30fe7 0x1fde20c83bb8b9e 0x19123fcc2db0781) (w 0x182c31a47fb8c02 0x1ffe17f83de8ffb 0x1e8a400c65b0fc1 0x17b4322480389b2))) (q (q (w 0x201e0fd818c900b 0xb2a404c2db0785 0x140431d480b840a 0x190c14e480d880e) (w 0x87a407c5a1041a 0xf6a10fc2270b26 0x170431a42278a2e 0x17843ab45938b66)) (q (w 0x4c07845b38bc6 0x1d5e2f686468027 0x1bc2408c5ff0c8d 0x62418f86b90e0e) (w 0x20562a6818c9027 0x8d240bc27f050e 0x1fd240cc0b9042a 0xb0a1a9c35306ae))))) (q (q (q (q (w 0xbfc0074357840a 0x206e2a685828feb 0x178c40ec2850c6d 0x62434186ba903f) (w 0x20861cd83b88d77 0x12a2411c2a70205 0x183c0c648258b4a 0x1a663418698904f)) (q (w 0x20a611c85c70791 0x2082415c50107b5 0x181c32348218b9e 0x20be28b8580905b) (w 0xee2418c60d0809 0x1ae40c448338b4e 0x20d6298864a8d73 0x20de27a815902fd))) (q (q (w 0x20e624985310981 0x20ee28f81fd0b15 0x208e08f84631045 0x20f627e820502fd) (w 0x172241fc12b043d 0x41415d44018802 0xdbc029831c9083 0x211620386249087)) (q (w 0x12ca423c1eb0575 0x18542e4484985be 0x212e2d382228c2b 0x19e2426c60b0c99) (w 0x1c35a884f8e3e 0x12cc0d4852a90a3 0xa240c64853895a 0x213c37648558502)))) (q (q (q (w 0x1bb2427c31f000e 0x11141e948578e3e 0x148c25648598bea 0x85c30785c890b7) (w 0x1a06341868090bb 0x1a0e1da85a30949 0x217e1da82cd0959 0x5aa430c28f1021)) (q (w 0x219627288638256 0xeda433c6010c41 0x177420c8869816a 0x1dbc281877290d7) (w 0xd6c290832490db 0x1602437c5890b06 0x14b4438c5890346 0x184c0c6452d8b02))) (q (q (w 0x21d6285862290e7 0x120243bc37908fd 0x1404310487986de 0x1a43dc5d5095e) (w 0x189233cc67b0cf2 0x169c1db467b8baa 0x17406d487d844a 0x19ee135867a90ff)) (q (w 0x35a440c6bb0e39 0xccc31048838182 0x221e04d83ba910b 0x622444c1570319) (w 0x1684111485190a2 0x19ee2ea867b04d6 0x1ad40c4488b8162 0xedc2cf86208d6b)))))) (q (q (q (q (q (w 0x223e2ce84a4911b 0xc7a448c10501b9 0x9f40c646ed8dda 0x22562cf86249127) (w 0x14c06e4897876a 0x21960f388649133 0x8d244dc8330449 0x2c4112489d834a)) (q (w 0x82c11c489f8bba 0x228629284ae8417 0x1a451c5a10c8d 0xeda339c6750ce6) (w 0x106423e46758832 0x229e085847c914b 0x1844454c4690cad 0x22b621e847c9157))) (q (q (w 0x193a457c2cd0769 0xa4444048b18c16 0x190c32381bb0a82 0x22ce17484b29103) (w 0x37245ac5030c41 0x168431248b7815a 0x1d4245dc2231173 0x195a45ec745088a)) (q (w 0x10643e848bf8552 0x230e05a85dd1183 0x188a462c3a507c1 0x1c02463c50b04ea) (w 0x11443efc31f0fbe 0x184e30988be9193 0x224a45fc1eb0e51 0x41424548938506)))) (q (q (q (w 0x117424348cb880e 0x233e16683c2919b 0xaea468c5010add 0x235613888d38212) (w 0x89446bc5a5094d 0x2d421287d091b3 0xcec2c148db8bae 0x168c26048dd8b12)) (q (w 0x67c11948df87b2 0x23860d186350b82 0x190a471c0730111 0x10941db48e58a62) (w 0xeac22983dc91cf 0x23ae24984c291d3 0x1bdc36bc7230dad 0x23be091823091db))) (q (q (w 0x204a478c43b0909 0x1302479c53b0a7a 0xe2424748f58b3a 0x12d247cc43311ef) (w 0x80414f48fb845e 0x123247ec2c50596 0x140c31148ff88ba 0x240e28184aa9203)) (q (w 0xb1416581ff053d 0x241e2e587d4920b 0x2312484c5ed0475 0xb3425448c587d2) (w 0xe6c2e583b69217 0x12c0ae490d884a 0x145c31a490f838a 0x20d62f688349223))))) (q (q (q (q (w 0x239a489c047099d 0x17c43e248e78b9e 0x245e29887f0922b 0x24662d785c50465) (w 0x123a48dc5f9099d 0x1a04003491d8676 0x247e22d83de8d03 0x1eba490c5fd099d)) (q (w 0x1cea491c4e909ce 0x222492c7bd03d2 0xc0418d406f80de 0x227644e8236924f) (w 0x15ba494c45b0fa5 0x964477492b8a62 0x79c0f2873691df 0x24be24984c4925b))) (q (q (w 0x1cca498c8730c9d 0xb22499c7af03d2 0xf1249ac11f053e 0x70c43949378862) (w 0xa1c13f818c9273 0x24f613887749277 0x1954328854d10e5 0x250613887b6927f)) (q (w 0x215e18f88570db1 0x1f9c49f494385b2 0x25162fc85450c26 0x251e14182010595) (w 0x252631985bd0969 0x21cc0c682a90ca1 0x194c2da86549297 0xac0d381488ca7)))) (q (q (q (w 0xf961f683e48057 0x212232ac063106d 0x177c45048378bca 0x22862f288b29093) (w 0x2382459c5df1291 0x46c48248e18512 0xd4e2258352920b 0x1a33fc67f000d)) (q (w 0x19f400346778cee 0x19f63588188800f 0x622358c6b30311 0x1b0c10841898d6e) (w 0x1ade36082108d67 0xc7a108c6c50421 0x1bac18f46c18dd2 0x1b16377831e8d87))) (q (q (w 0xc7a374c6f1063d 0x1c2c24a431f8de6 0x125638484948dd7 0x1a4a364c7210d91) (w 0x1c8434a46938e42 0x1a9e39086a68d2b 0x1bfa36fc7210dbd 0x1c8438a46ef8e42)) (q (w 0x19f6390867c8de3 0x1a32360c7210d81 0x1c8c34f468d8e46 0x1bce391870e8d3f) (w 0x1ac233bc7230ced 0x1c8c35b46b18e46 0x1b0e39186c28d6f 0x1aaa350c71f0d41))))))) (q (q (q (q (q (q (w 0x1c7c36c46ab8e3e 0x1b8e38f86e28db3 0x622003c719000d 0x1c6436241898e32) (w 0x1b6e38386da8d8b 0x1bea372c7070dc9 0x1c1c38246fb8e0e 0x19fe383867e8dff)) (q (w 0x1b42374c7070dd1 0x1b4c35246d18da6 0x1abe36986ae8d4b 0x1b1a344c6d30d11) (w 0x1b4c34846c78da6 0x1b4e2f188e08d23 0x1c21a9c5f506a5 0x166c40740718012))) (q (q (w 0x1c1e2d282248e0b 0xc92384c12b11b1 0x4ac255470b8a96 0x4ac41282208e1f) (w 0x1c66170800e8e2b 0x10c41e283c30752 0x834428471f8bc2 0x88c0948721841e)) (q (w 0xb7c18e4723843e 0x1c52407c39109ee 0x9a415d47158bb6 0x23662eb8900904b) (w 0xa2a470c5d31201 0x18cc2c5860f03fa 0x13e42ef851707b6 0x25260d686369203)))) (q (q (q (w 0xcfc2df894d8a52 0xf2c2f083c50786 0x17343c643cb8862 0x15142c1494f8b9e) (w 0x1d7a4a9c4f312a3 0xae24aac7610a62 0x138c3b9495783d6 0x138c3da49598ede)) (q (w 0x2534319495b89b2 0x172c2e687b0929b 0x17342e8875c92bb 0xf0419f894c92bf) (w 0x10c42f087cf0c16 0x194c0d0893892c3 0xa9c16482c50ca2 0x88249cc5fb08de))) (q (q (w 0xf224b1c12b0bb6 0x16844b14965859a 0x14bc32248d991b2 0x25a612c82ba92cf) (w 0x18824b5c6d505ad 0x25b62e984a70b3a 0x25be1cf839d109d 0x14a24b8c3750901)) (q (w 0x15c4b749738352 0x25de1a0897292eb 0x16ec31a86370466 0x20cc11149798b6a) (w 0x18dc0d1882692f7 0x53c428482787b6 0x182c328497d829a 0xb40d4814892ff))))) (q (q (q (q (w 0x18dc2e08233046a 0x7dc0c6498187b6 0x14c045498383fe 0x584091802b02e2) (w 0x22e17e83e68057 0x20b24c2c2fd09a5 0xdd418f482d8882 0x141418f498786e2)) (q (w 0x262e30386429313 0x262a4c6c5050ad9 0x262e2b489870882 0x261c32286090d75) (w 0x3724c7c82d0ad2 0x1a5c0634991814e 0x20342b94697800e 0x12444c2480d8902))) (q (q (w 0x159c0a58163094e 0x79c15d49858a5e 0xeb406480989327 0x26564c187288133) (w 0x1a5a4cbc0ab076d 0x16c4ba49998076 0x106405580dd076e 0x266e1ba837112eb)) (q (w 0x26764cd84190901 0x253e3b4894f0216 0x267e37487110a29 0x220a4d0c49d0b51) (w 0x10241da49a3820a 0x269e220847c934b 0x11bc4bf49a98812 0x17ec4bf49ab8bf6)))) (q (q (q (w 0x15cc203882a935b 0x61c14d49af8902 0xa9c3bb42998532 0x18d41a085288537) (w 0x26ce30786369363 0x3a4b8c41512e1 0x26de06589b58192 0x11bc4dcc2a71359)) (q (w 0x10344d349bb8cba 0xf84065800e934f 0x5224dec5bb042a 0x26f411c802b033e) (w 0x101c170847d087a 0xe940b083c5078e 0xb5c255402b87d6 0x2740538998937b))) (q (q (w 0x266606e80db02de 0xf8c18d85fd09fd 0x35c00780c105fe 0x26c05c80bb00a6) (w 0x15840b0802b1332 0x1ca41f583a509d2 0x129c09682d68057 0xaa4dfc5cd094a)) (q (w 0x253c085836f06f2 0xfac1ee402b8bc6 0x14c43b882fd1383 0xd5421e83a508a2) (w 0xd541fa86c50e06 0x15cc2b885b5066a 0x178c406848108fe 0x1c0e08d87288d8b)))))) (q (q (q (q (q (w 0xaa4e1c59d137d 0x42c36283790e06 0x3ca015c4e9129e 0xa4c35d46c5813a) (w 0x1a4078824504f6 0xaea13dc6910d8e 0x60c14a86c784da 0x35c047827b030a)) (q (w 0x16c02b8681013a 0xdd41bc86d11332 0x1d9a0c2c9a7130e 0x185c10c81850572) (w 0x11cc33789af0eee 0xac274810b0ac2 0x9ee17b8324830b 0x17ec1d283eb07ba))) (q (q (w 0x18ec21a842d08de 0x195c297856f0a02 0x11bc3b382b9051e 0xac0c2860b0bf6) (w 0x253c274810b0bc6 0x61617d83148057 0x18da015c02b0ed5 0x10d43fc49af8682)) (q (w 0x271e04e867e938b 0x42c12c82bb0ecd 0x2672015c02b050a 0x1974163499d8bb2) (w 0x272e32e897e9393 0xeda037c06100dd 0xa9c16349cd880e 0x1b443048294939f)))) (q (q (q (w 0xbf441c877093a3 0x27243bb49d385da 0xd542b649c98536 0x5a44de49d58a02) (w 0x274c4e049bd80b6 0x178c280863b0b6a 0x10f42408407074a 0x82c12849c188fe)) (q (w 0x26c07780e90246 0x26144de80dd02da 0x14c432087710bfa 0x1aec30489c10ada) (w 0x1074376831f0db2 0x7542f184e90ede 0x12041fa83b103be 0x1a2074c47f088e))) (q (q (w 0x3be07a80f7014e 0x914126864308ea 0x1a4435d898f0c12 0x3a41ba85691316) (w 0x17b40ef81d503d2 0xf82074c1cf1392 0x1d9a07ac3a507d6 0x3a607480f783ce)) (q (w 0x1dac07485cd0edd 0x3a6085894f0056 0x3a40f4870301ed 0xa1407b40e98056) (w 0x1ffa015c02b01d2 0x105c24040e98196 0x82e30088e081ef 0x180c12486bb130d))))) (q (q (q (q (w 0x92631486210902 0x1dd43b78503082e 0x140c20b896c84a3 0x77c08582508fff) (w 0x1da4015895d03aa 0x253e4cd848084a3 0x253a3d8c99d0f61 0x257408587b1082e)) (q (w 0x215c4df47b18056 0x188242bc59d0c06 0xdc41ba8857083e 0x1e3442bc5030ae6) (w 0xac4ae87b10f26 0xf12128c4e904a2 0x180c464478d87d6 0x12023d8c9070c4a))) (q (q (w 0x42c20f82490ad6 0x25740ea81df0eea 0x16c16b42498056 0x18924a7c1710956) (w 0x262e13289858c0a 0x1dba4c7c5fb0cad 0xec4124877510ae 0x13a4015895d04a2)) (q (w 0x9262f487d68057 0x94629a814d0985 0x1f5e0d981b50c89 0x215e0d981b50c95) (w 0x259a4cdc65d0ff9 0xec33949678bfe 0x28425180db02da 0xedc1da805d015e)))) (q (q (q (w 0x1b0437d839d06fa 0xd2c289870d0e22 0x42c240847d065a 0x26b24cec5cd032a) (w 0x199c4cd851f0542 0x270604d80dc937b 0x8c24e9c6c30ded 0xec0b649d78486)) (q (w 0x25d24ecc05701b6 0x120423e89758696 0x267434182cf0216 0x144a4cec5cd0056) (w 0x5b24edc6c10e1a 0xa7c16349dd80b6 0x276a4f0c51f13bf 0x19844e749db832a))) (q (q (w 0x1af633e86bc93c7 0x7425541ef83de 0x18d44b3858693cb 0xb1c147829f0a3e) (w 0xdf24b3c7730cce 0x73c4b349e793a6 0x178c38185ed06de 0xbf41ee49e9850a)) (q (w 0x65428949eb8bfa 0xa140e789c893db 0x1cec33389b89393 0x10f44e4811b0e6e) (w 0x10b413d473793d2 0xfac4e283c507be 0x26e62f18769074a 0x272616b86810db9)))))))) (q (q (q (q (q (q (q (w 0x3044dc49e9803a 0x26e606e80db0136 0x10f439b89ef80ba 0x26e239bc48108fa) (w 0xca419684ab02d2 0x11044f785cd13ce 0x21324dcc34b087a 0x17f42a289ef8cb2)) (q (w 0x27c63b987710eee 0x27b44df89f38926 0xdf437b86d70de6 0x12924fac34b087a) (w 0x27d4194832d13e6 0x3724f9c43d0b9a 0x17ec07a49f5803a 0x36c3bc87870182))) (q (q (w 0x26e44f9805d03ca 0x12044ce802b0e6e 0x1cde085847d087a 0xa142f1870312cd) (w 0x1ddc4de877292cf 0x26e632c89ac933b 0x1dd24dec5410c89 0x99440947378e6e)) (q (w 0x1f5c22084810696 0x143448381930bda 0x27ce2e686010c42 0x143c4fbc1930c51) (w 0x17344ba848093f3 0x1434167868292eb 0xdf24bac5cd12ea 0x261237dc6b90df6)))) (q (q (q (w 0x262c0f7498584be 0x1da24fdc5cd13f2 0x16a42f589fd81ea 0xdf437b86b70bd7) (w 0x5b404680c1093e 0x1ade10c80dd01b6 0x1a3433b80690d89 0x16c02b837d0dee)) (q (w 0x19e437c837c8d1b 0x188434686b68d8b 0x232430183fb07fa 0x1ade1a5843d0b9a) (w 0x120237cc11b13c5 0x223c31046b78d6e 0x1ada4f1c50d0652 0x27e44fd81870362))) (q (q (w 0x1734085848113c6 0x278c1a586fa830f 0x1ade2e689850902 0x1ada37dc8ed06f9) (w 0x42c4fc818703a2 0x127c2f541878b9a 0x17ae2e6898a893f 0x19e44ec86b3093d)) (q (w 0x180c1fd8621014e 0x62435a86ff08a2 0x173410c85eb0d72 0x36c04680c1087a) (w 0x61c02e81d301ba 0x12041a589f312ea 0x1cdc4fc802b0216 0x11bc3c341878b9a))))) (q (q (q (q (w 0x127e09189d683a7 0x1dd20c3c187114d 0xf426245eb93e2 0x6d40d888ea8d67) (w 0x16c05780dc8d6f 0x1cde24984a68dff 0xb3c4b748ed8b9a 0x13024bac3b70776)) (q (w 0x27ce1a789f186aa 0x1a024fac05b13e9 0x4b406e80db011a 0xec35949f982d2) (w 0x1afe33c86be8d67 0x1efa4fdc32905ad 0x46c4ef49ff88de 0xbf449049df8e76))) (q (q (w 0x24863de87b909e2 0x1292500c5450b11 0x4b44f24a038926 0x19cc4fc89dc93cb) (w 0xc924eec70d0e26 0x26741ff834108d6 0x178c14287dd0ffa 0x27e63ba87670eee)) (q (w 0x1dd43b386670ee5 0xcc419a84aa940b 0x1bb404e8678940f 0x1e361d2878c9413) (w 0x1292505c02b1409 0x26fe2e689bf0766 0xa1438189e107b5 0x73c3ba87670ee6)))) (q (q (q (w 0x48c4ec49e1880e 0x17044f282390d2e 0x18dc04d808d0a02 0xa1406d80dd07b6) (w 0x1dd43b3805d0bc6 0x278620385cd13c2 0x283611c85c10c6d 0x2782507c5e3050a)) (q (w 0x42c50581870056 0x276e19a89da93c3 0xa44505c41d1025 0x26c4eb8259056a) (w 0x584091816901ba 0x7740e88117055a 0x26f2508c44707ea 0x204c36182910e2e))) (q (q (w 0x281c25388ed0b3a 0x276c50885ed0b9a 0x61c01583f5088e 0x26f64f081dd03a2) (w 0x27b4508c6bb0e25 0x28562ce86429427 0x1034409834d137e 0xa4450986bb0dba)) (q (w 0x26c4eb8259056a 0x584091816901ba 0xcac0ee81d1055a 0x26fe2f6811708fe) (w 0x284c4ed82911059 0x23b42ce888093b7 0x17b42e689db094e 0x167450984a693b7)))))) (q (q (q (q (q (w 0xd3432586430522 0xcac2f685cd13b6 0xac4de847f137e 0x7740e88117030e) (w 0x17a43c649bd93c2 0xa443048756937f 0x196432e878293b7 0x1e1c33387bc942f)) (q (w 0xfd44644a17942e 0x286e1d989e89433 0x1eec3c286610f7d 0x27e64fc8a17942e) (w 0x283250ec3350949 0x15143294a0d8bc6 0x28862f48792943f 0x132250dc09d1435))) (q (q (w 0x15142788a2385fa 0x17bc24986b2944b 0x1ddc23785ea944f 0xac34b8a271453) (w 0x374046812d137a 0x278408b816901b6 0x28665038a189457 0x12ac4f6809d13b9)) (q (w 0x36c06b81671436 0x27762e68a0713b2 0x12ac4fd84090d85 0x1bdc36b86f313da) (w 0x54a36bca0706fa 0x1aa44f686f391da 0x23434086770e26 0x11fa50dc16d01ba)))) (q (q (q (w 0xc5a36bca190dae 0x1cec27882fd072a 0x3c250cc7bd0f72 0x1c4c348806904ba) (w 0x24ba516c9ed1426 0xd3c2f5892f8bde 0x11bc50c4a2f887a 0x17ac51684ab059a)) (q (w 0x24bc34b808f140e 0x1b5c517847f0692 0x286c0298167019e 0x173450389d903ba) (w 0x45c0f281d113ba 0x1c343538152819f 0x12ac25489ed0926 0x33c02d89f502da))) (q (q (w 0xac51589d9140e 0x45c4de81870b9a 0x2642067c9e103a2 0x140431945eb80b6) (w 0x11fc1a686428d4f 0xa4415a46d7888e 0x26f644786229323 0x1da24eec46f0eed)) (q (w 0x107c06749bf937e 0x2e400740cf830e 0x33e067876e830f 0x19c24f0c19513ed) (w 0x27b632886570a8a 0x6740b589d90de5 0x1b3435886ad024e 0x270c36b46ad8d96))))) (q (q (q (q (w 0x103420e86e90a26 0x19f435c86d50e1a 0x914356829d0bda 0x1b7233ec2b90576) (w 0x23b44a781530d5e 0x6740b58a0713b2 0xaec2e6867d024e 0x4b402d8170824f)) (q (w 0xe941f587ee8cfb 0x1bce2f788ea8d5b 0x6ec14981b71452 0x106420f81270572) (w 0x2882093c0cf0056 0x183403847ef8bc6 0xf6c31b800f0a3e 0xa1405d80b9138a))) (q (q (w 0x8241ca83a507d6 0x1ca43b48775137e 0x1fbc3b38773140a 0x107c4cc805300ba) (w 0x49c20380cf0056 0x17ec2a284d080e3 0x5c404d849e824f 0x1064038449f81ba)) (q (w 0x10f41ef40718216 0xbfc06b847d0182 0xf1404d80b9001e 0x1da41d283eb0492) (w 0x127e0b0849e929f 0x12aa4a7c071129d 0x17a43b449998246 0x9643d8494f929e)))) (q (q (q (w 0xcb434149bf893e 0x17436246838652 0xedc06e839f00ae 0x11f41a586830156) (w 0x173401586ff0902 0x42c4a786c580e2 0x1cec10487bc929f 0x9e41fe868c9387)) (q (w 0xdf437b87b10d86 0xd2c2e689e300ba 0xac038848108fa 0x11f41a589be8d1b) (w 0x1a342e6848113c6 0x1bea346c071019e 0x54a37dc9fb0652 0x6dc35a84930d56))) (q (q (w 0x1ec615c816b0952 0x1a41be86910df9 0x1c34e4691865e 0x3cc04783fd01be) (w 0x275c04d80d70d22 0x1bec13687b10246 0x91424f805700ba 0x58415d82b904b2)) (q (w 0x11f41a5867d0b9a 0x26dc1ef40078902 0xfac192824905ee 0x1e141d28435085a) (w 0x11f421e80070ef2 0x1c44a780cf0056 0x180c22840078d1a 0x49a1fec9070c4a))))))) (q (q (q (q (q (q (w 0x191449084f105fa 0x165c24887730ee2 0x6dc0a681b90c36 0x5ac4b684a90296) (w 0xa644d386c2824f 0xa6623e84810696 0x6f429f89a70d81 0x49c0b2892f0532)) (q (w 0xff44c582790d62 0x1bbc378806d05e6 0x1bd436486930dbe 0x17437d837d0dee) (w 0x11f41a5867d00ae 0x173424089e3055a 0xec046869680db 0x1b406d80dd02de))) (q (q (w 0x11044fc406d8cfa 0xd2c1be86f70d86 0x8242cb8966824f 0x1dcc39484a5133a) (w 0xdbc093832d0eea 0x1bec3f782ad087a 0x173433e834b00ba 0x6f61428774824f)) (q (w 0x18243224127824e 0x8e42dd89fc8533 0x26c06d80c10fde 0x6f40b8812301ba) (w 0x11f4036843d024e 0x33c01580070902 0xcf421c400780e2 0x152c426402b878e)))) (q (q (q (w 0xa2428f87fc80db 0x1b1400340718bc6 0x19643f040078216 0x1c3b740cf8bc6) (w 0xca419687c6800f 0x1ba43888510824f 0x1c742a041bd865a 0xff620b847c86fb)) (q (w 0x1dba228c399132d 0x1e003849f89ce 0x264229fc4650649 0x77435c459784be) (w 0xa4c15c461b83a2 0x1e003876a8d1b 0x1502348c4710649 0x1a4e32386490be6))) (q (q (w 0xc5214ec6cd0539 0x1824349469d85b6 0x1b0c40987170522 0x1b161ce83b48d27) (w 0x1922079c32f01e5 0x24fa197c64b0b2a 0x24c2324c6610542 0x198410081f90542)) (q (w 0x82408d82c68c97 0x13c42a288dc8d93 0x1b7e33085450c96 0x1bbe1f583a513d5) (w 0x18d2378c3230871 0xd2c23e46f58c1e 0x21340e4894a8df7 0x18d237ec071135a))))) (q (q (q (q (w 0x1c5e0c688550a3e 0x13223d8c41f08f9 0x24fa3e3c64d0b7a 0x110437447e18556) (w 0xe744d24921888e 0x253e203847c9263 0x7e610081f90319 0x1dd2038c0710541)) (q (w 0xe941244967882e 0x267630186209323 0x9e18d80270625 0x156a4d2c0b9078d) (w 0x26b442681c98392 0x26fe0218314935b 0x14b24ecc3ad001d 0x10d43e7452d8a96))) (q (q (w 0xaac32749eb8a3a 0xefc11c49f58a9a 0x27e605588e693ef 0x11fa4fec6b70571) (w 0xfc17949f393e6 0xb6436d8710940f 0x120250cc5110e23 0xd2426046fb8df6)) (q (w 0x21a4f9c9f3069a 0xaea50dc0890042 0x11941ee41e183c2 0x28962fd8a249443) (w 0x28a616a80af0775 0x522515c26b0c45 0x84035414985be 0x2292010c0870112)))) (q (q (q (w 0xdfc246406b8222 0x245a517c461145b 0xd8c18449178be6 0x28ce33286329463) (w 0x18ca51ac4310785 0x174c4de4a378a2e 0x17e42a2864a937b 0x211612c88448c97)) (q (w 0x1d32022c0451225 0x266a489c74909c6 0x153449d82c30af2 0x19744584a399162) (w 0x28f61bc85729477 0x52251fc3790901 0x17c41eb414985c2 0x19cc36a82d89483))) (q (q (w 0x290e26e892a8dab 0x12ba522c3a70791 0x12ba523c51b0286 0x17d411d4a49892e) (w 0xf8e1d283e29497 0xf0a526c5f70f89 0x2ec0c34a4f8292 0x28e60388a38830f)) (q (w 0x14bc528c1cf0add 0x295629b864294a7 0x23921a9c35306b1 0xe941e043598be6) (w 0xfbc16f83c091cb 0x293e1f78a4e94af 0x10c41ed4a59846e 0x29761c8858a94b7)))))) (q (q (q (q (q (w 0x297e13789e10575 0x1232402c6011009 0xeda530c3ed0722 0x202a1fdc3f507f6) (w 0x9ac46c480b847a 0xf0401783c494c7 0x299e08580d694cb 0x35a534c10b0901)) (q (w 0x29b60858a6b8152 0x11f23fbc0ab0fed 0x11140354a6f8222 0x29ce2a6865294e3) (w 0x121253ac0b51041 0x88a53bc39107da 0xe5c2454a7984d2 0xbe426443978cca))) (q (q (w 0x29f62fc855114f7 0x29fe2fc85450c99 0x288a540c1110569 0x117c3294a838bfa) (w 0x2d453c4a858a96 0x179416f83c694f3 0x2a260d48146950f 0x152c545c4710ca5)) (q (w 0x182c1438634951b 0x88a547c5250bbe 0x12c2548c0a904ee 0x178449b4a9385be) (w 0x2a5630589f4926f 0x2a5e1e2833d078d 0xae2015c02b0789 0x4742464a9983ca)))) (q (q (q (w 0xf7402683e09537 0x2a7e28b84ae953b 0x2a861b7843d0909 0x72632681c90ca1) (w 0xfac4e2c5e11389 0x11b40744aa3874a 0x2a9e20388a6954b 0x246a51bc5df146d)) (q (w 0x246e180849702b2 0xad248ec91d07b5 0x2aae1388aa98212 0x2012556c45d01d1) (w 0x8142c54aaf8a62 0x2ace0e185809563 0xf0a55ac05d01b9 0x145c37a4ab785be))) (q (q (w 0x2ae60e085868deb 0x12ca55dc3a9150d 0x11842434abd892e 0x20c62298830957f) (w 0x244240ec6691039 0xd7c32949118bbe 0x16fc3194ac186ba 0x178419b833b0782)) (q (w 0x21d613788749587 0x15c254dc4631535 0xe042c44ac583ce 0x162c1af8582958f) (w 0x2a5632c8a949593 0x120237ec6590df9 0x210e08580dd1086 0xe0427b82df0625))))) (q (q (q (q (w 0x48c2584acb85ee 0x2b3e2a78582959b 0x161a568c1111049 0xb7c4724ad39582) (w 0x2b561d583e091cb 0x2b5e1d5846707c1 0x12b256cc5c30959 0x16c42e184b31512)) (q (w 0x2b6e13482b49513 0x182c28b86590c65 0x196c3e74add8bbe 0x117c0364adf8862) (w 0x199427b882e80db 0x2ac410482f8722 0x1fae24b87ea95c3 0x197c19083850a59))) (q (q (w 0xf8418389d88a5b 0x1572183c5fd07be 0x84c11949d98386 0x7c44034ae3827e) (w 0x2b961cd83d8900f 0xc741b280470611 0xefc1754ae78626 0x17e426442eb805e)) (q (w 0x1ab62fe86ac95d3 0x542018c031028d 0x2bae26084c50372 0x24e6331811f1271) (w 0x2bb605280b70d01 0x20c2577c417112d 0xc92418c42b0756 0x18ea578c37f0712)))) (q (q (q (w 0x170c2d885bf11f6 0x6b4129818c91f7 0x5e2579c6370c66 0x88a0bcc02d0046) (w 0x179447247218e42 0x17ec1d58a2091cb 0x2bd613a86249443 0x156a3fcc42f0ff1)) (q (w 0xbd20e5c1cb06d6 0xfac4c8455b8692 0x1ec608887b09323 0x35a44cc1091131) (w 0x2ac4864af78212 0x2bee1ca831c95f3 0xf5a3e8c5cf0fa1 0x125c51247f38fe6))) (q (q (w 0x10cc294863495fb 0xe941f58a8695ff 0x15142fc88b09603 0x140412c863a9607) (w 0x12042b982bb080e 0x2c160f583790232 0x190a511c4971445 0x1202583c601088a)) (q (w 0x3041f34b09883e 0x179c13e8ae29617 0x41c06e4ae3847a 0x179416f83c8961b) (w 0x2b1e2a58ac6961f 0x2c460ac8301099d 0x22ba589c33b0959 0x96441548af880e))))))))) (q (q (q (q (q (q (q (q (w 0x233e04d88ce9057 0x123a471c1f311c5 0x1114537435d86ba 0xe441f7848e94df) (w 0xd242cf8858962b 0x68c2944b178dae 0x2c6e08b82ba9633 0x162a497c4d9125d)) (q (w 0x247258ec51d071e 0x17fc328491d8866 0xbae19e82ea963f 0x2a3a556c3ed1559) (w 0x19645814a8f8cba 0x23961f588e49607 0x1bca407c3ef101d 0x136451346f389b2))) (q (q (w 0x1be610486f8944f 0x2b0a52bc5e514ad 0x177c37a4ac38672 0x20762f1881c8deb) (w 0x1c7a565c3eb1595 0x135c41c471f87de 0x1c3e2ed870e89af 0x258241cc4d911d9)) (q (w 0x17744bd48ed8cb6 0x25e62d5897892c3 0x1b7a44bc5d5112d 0x176434146df8bf2) (w 0x22562c888948d07 0x26024bdc5fb1359 0x198403849818bc6 0x237e2fb88de80e3)))) (q (q (q (w 0x1c224d6c5f115c9 0x178c38b47098bb6 0x278e2e989e28e2f 0x1bc2093c5d5024d) (w 0x17d43f946f18642 0x27b62fc89ec8fe7 0x296251cc6611471 0x16dc268489d913a)) (q (w 0x17cc26b44cd899a 0x135e2fa8b0689a3 0x278a341c32b0d05 0x108409349e38656) (w 0x1bf62fd86fc824f 0x227251cc5e31471 0x139c3d6489d8bd2 0x176c2544a5989c2))) (q (q (w 0x271a572c4930256 0x136457249c7814e 0x2c1e2e8822295cb 0x5b2590c1310449) (w 0x2132591c14f00ae 0xcfc1ed4b258cb6 0x2ca61c9848e964f 0x2cae1d180c307b1)) (q (w 0x7b2596c3910915 0xa241ed46bf8d7e 0xfbc2424b2f8a3e 0x163c3834b318722) (w 0x2cce06183d68b1f 0x213a59ac4e70ea1 0xf4c061884f85de 0x1c042274a4d949a))))) (q (q (q (q (w 0xc341e2444f8d86 0xf9a380c1870792 0xed259bc5fb0756 0x1a0436a831f081e) (w 0x108444283b49673 0x2cf62f687769677 0x195a59fc41f0e71 0x66c2894b418aa6)) (q (w 0x168c2c884a9094a 0xd761ae84888b23 0x2d0e0d881b90ae1 0x29562cf859914a9) (w 0x267a5a2c0b10e11 0x2d1e2b68571032a 0xf7a0f0c11303c1 0xc1a5a4c043008e))) (q (q (w 0x2e005845d0192 0x129c19985071025 0xbf44744b4b8952 0x11243214b4d8bfa) (w 0x1b9c17a46078c0e 0x11242258812969f 0x18e6106863896a3 0x2d4e2d785c30791)) (q (w 0x2d5623f832b08f9 0x1dc22cdc59b1145 0x2d5e3b788a389b2 0x1a12511c4ed1445) (w 0x1a8a342c05f0ce6 0x5425acc1350cfe 0xcba5adc6b50d56 0xe2c2c04b5d8896)))) (q (q (q (w 0x145c2c54b5f8a3a 0xcf45934b618722 0x2d8e0958224964f 0x884111801b16b1) (w 0x6b40d182c696cb 0x190c1a5856c96cf 0x62414e4b698a6e 0x110c21f86ec853b)) (q (w 0x109405a88ba96d7 0x29e62ee8a789177 0xb841e180230629 0x2dbe20b83b696db) (w 0x132a5b8c4451495 0x1b8c17a4b7389d6 0x45451f4b758dda 0x2dde27b84ac947f))) (q (q (w 0x204a4e9c9d306f5 0x1740b74b798a16 0x2df62fc864e96f7 0x39e080809701cd) (w 0x12b25a7c681169d 0x16a2018c4af0062 0x17e451d4b7f8746 0xbc04a800e9477)) (q (w 0x2e0608882b8805f 0x29925c1c1090571 0x2e1621885e1074a 0x129a485c90b0791) (w 0x25f25c3c197033a 0x1b9a5c4c20d041e 0xa3c5554b8b8d02 0x180c2078620971b)))))) (q (q (q (q (q (w 0x234e12c88d2971f 0x2e462d585bb0465 0x204a5c9c3cf0b51 0x105c44545358a6a) (w 0x2e5e3008622972b 0x87a5ccc2d51499 0x14144094b9b8246 0x42c5844b9d8a0e)) (q (w 0x2e7e01681469613 0x190a5d0c20d0441 0x121a5d1c4470a76 0x1b125d2c45d07d2) (w 0xf4457546c5881e 0x2e9e24985ef144e 0x2ea606180a101b1 0x2eae09682d50951))) (q (q (w 0x24be0a782f1125d 0x1e325d6c44b063d 0xa4414c478d8bc2 0x23361f688cc975f) (w 0x2ec61a48a5507a5 0x288a5d9c3ed090d 0x1741bd4a238bfa 0x37402d867e976b)) (q (w 0x2ee60db816e976f 0x18825ddc3a30cf1 0x1f425dec60307ea 0x261a5dfc915019a) (w 0x2f0623e847f0816 0x2f0e06180c50d01 0x2f1630282630c45 0x20825e3c1931025)))) (q (q (q (w 0x107c4534bc9859a 0x2f36083805e9797 0xdd45e7c41d0901 0x2f4e1c9848a97a3) (w 0x15b25eac1e100bd 0xcae28486210656 0x2f5e14982910d71 0x1c8a59dc39b1675)) (q (w 0xc7a5ecc21f024a 0x1abc0a84bdb86a2 0x22ee2e888ba97bb 0x130a5efc11116a9) (w 0x14c41ac8be18b3a 0x2f96088848097c7 0x2f9e0db81bb0985 0x2a025f4c36f0629))) (q (q (w 0x46454c4beb84b2 0x29e42d3886a8233 0x12602480fe9533 0xbd45f6c3510ae1) (w 0x31433b86e10ab6 0xe6c3e283d30186 0x15c06280d897df 0x2fce01f816e97e3)) (q (w 0x1b0a5fac2f50072 0xf4c5fa86e10822 0x2fd41ec4bf78736 0x1b0c18f86e11786) (w 0x2fdc1a48bec97f3 0x15c25f6c39b07a6 0x2fe45fbc3550696 0x42437f4bf987f6))))) (q (q (q (q (w 0x255e089895697f7 0xaec5fec26d17ad 0xcc45fc8bee97ff 0x2fe61cd83b70772) (w 0x156a600c01f02e1 0x196c4bf4b8b9716 0x1a0417883d89807 0x91c1594c059786)) (q (w 0xed2108c2110496 0x27c2123c2cf143a 0xc7c167ca4d05de 0x42420880d71786) (w 0xcc42f88493125e 0xe6c1dc82d5076e 0xd443f849f18b9e 0x1dc250ec44b07a6))) (q (q (w 0x44c02f49f193e2 0x19dc3548ba6980f 0x35c51380c3149a 0x27c43a581090822) (w 0xb541db83310be2 0x27c62e7839b0772 0xe6c33c82cf0dd9 0xc5c1c883f0859f)) (q (w 0x2f5c3df4ba78632 0x2132604c6650cbe 0x1cec39c85450bf2 0x3024596811d17ae) (w 0x302615c82bb04da 0x30241f88afb0e61 0x42433f80dd00ba 0xf4c06180c5087a)))) (q (q (q (w 0xec45d382ed07b2 0xedc20385f1079a 0x173c1cd83b9059a 0x42406e4afb89e2) (w 0x2bee44c8afa9813 0x16a40db861d0565 0x19fc354821102a6 0x5c406284a10cee)) (q (w 0xe6c5d480d902de 0x6dc0b54c0b85aa 0x9bc2d484a10d72 0xaec10882450c3a) (w 0x30c068867f0572 0x15c5d382ed07b2 0x13c457d8c0b00a6 0xedc2f883cd0762))) (q (q (w 0xe6c1dc82d5059a 0x1dca068c4b90b9e 0x8642f880d117f2 0x173c1cd83b905aa) (w 0x22645d340d18972 0x3c2108c3cd05da 0x1ae412e82b5049a 0x19fc339868b00d2)) (q (w 0xf6406180c50212 0xb342f883b10422 0xee416a83b70662 0x7740f285cf0736) (w 0x79c3b984f103a2 0x123a068c9f101a2 0x156c1e944a1823a 0x3442e788c08c3b))))))) (q (q (q (q (q (q (w 0x188a068c0ab0e7e 0x13fc18b46738a1e 0xe6c20883b69133 0x91c16780ab0b9e) (w 0x17c42e784931756 0x245406280c30736 0x27c63ee87769183 0x2bee2f18767050a)) (q (w 0x1e0a5d3c5f10c85 0x21545f786370cca 0xcbc14a81af10ae 0x2fbe2f185f10efa) (w 0x18245f7881d0ed9 0x106457d8ba70bfe 0x1b2c1db840701a2 0xb545a783510cee))) (q (q (w 0x30c06285cf0772 0x17c41e988c1122a 0x24343ba48c18736 0x54a460c8c1174f) (w 0x2fbe0b681710362 0x2262460c0ab1181 0x1cac3be83970726 0x1db43348bd2872f)) (q (w 0x101c1cb8bd38e52 0x2fe64868784872f 0xe4c245866b1131 0x2fe447387390f52) (w 0xbb40828477072e 0xf6406b805300ba 0xb3416780c31752 0xedc1dc83fb080e)))) (q (q (q (w 0x10f4068849b0be2 0x2eac49784b91182 0x173c1cd8493048e 0x15c06c42478156) (w 0xbd2167cbc30d02 0xb3c37083d9000a 0xe5e18f86c31786 0x17c41cb844b15f5)) (q (w 0xedc198840707f6 0x173c1cd83b905aa 0xfc0b64397974e 0x91c0558396807f) (w 0x34639f80d11182 0x1b52123c5f10c0d 0xcc406283978186 0x18ec2ff86428c0f))) (q (q (w 0x23065fd86069133 0x1d9a302c6050c45 0xedc460c3b91182 0x2ac48a839b0b9e) (w 0x17fc1ac4afb81a2 0x1db428b881d0ee6 0x1ddc44c84190ede 0x6400f816d097e)) (q (w 0x245406280c30daa 0xee419885f107a6 0x101c3f182850bc6 0x2ea61cd85cf076e) (w 0x207424b85b5099d 0x1dbc3b6877109da 0x7c0b6814b0832 0x24545d486070032))))) (q (q (q (q (w 0x101c2f883d305da 0xe6c2e783b70772 0x34457d80ab174e 0x2e9e084876695f7) (w 0x173c1db80d11181 0x2f4c3ba48c18736 0x11dc46088e7020e 0x3441cb86ff020a)) (q (w 0x101c5f88afb087a 0x173c1db83b90662 0x16c4a144778736 0x11dc1ec80d9069e) (w 0xedc1dc83fb0662 0x3441cd85f10b9e 0x1b52068c0ab15f6 0x644a144778032))) (q (q (w 0x23061ec80d9069e 0x230257dc01901b9 0xee419887c507f6 0x1cfa3e2c39b076e) (w 0x2ffc15c40d181a2 0x3b410f4ba98c36 0x2fe6058875297a7 0x10440ea8a4d17d9)) (q (w 0x67410685130d72 0x2d14095889f043e 0x19fc5e187130ea6 0x245406285f10186) (w 0x173c1db83b90662 0xee448a86070736 0x24341cd85cf076e 0x2fb60dd82948c0f)))) (q (q (q (w 0x1d4a303c0ab0c0d 0xedc1dc801f17a6 0x173c30380af0dfe 0x2302303c0d10736) (w 0xcc41fd8bf1072e 0xe5e1cd83b70772 0xc7c28981d517ed 0xb3c33f86b90e26)) (q (w 0x87c107820d170e 0x2d14095849d113e 0xcc41fd8bf10ea6 0xe5c1cd83b70772) (w 0x34448685cf0be2 0x1d4a167c0ab0c0e 0x13045f740d181a2 0x204c35883550d52))) (q (q (w 0x64c0b681710362 0x227c10f85a5041a 0x7c1e8817101a2 0xee41fd80d90662) (w 0x4057805b076e 0x17c42e78607059e 0x173c33a40d18736 0x99c097821e859f)) (q (w 0xcbc1fc8bda872f 0xfe633f8bd70eae 0x2c416a83971786 0x127606280c30662) (w 0x36406b8039180d 0x17c43448bc307b2 0x181e068873e8a27 0x36406b80391799)))))) (q (q (q (q (q (w 0xc7c3448bc307b2 0xedc19885f10896 0x2c41dc82d507f6 0x22da3abc5cf0736) (w 0x2f0c00c801f17a6 0x19ce1378672913f 0x17e42a982ab1161 0x243632f8b2c9183)) (q (w 0x2d1627883910625 0x145c5e6c4f70b15 0x2f6e09b816a97a7 0xb625fdc25f0c09) (w 0xb2a16cc6a30db6 0xfe2351c2850cd2 0x53440943f98d02 0x6460046db85de))) (q (q (w 0x30061a88b7497ff 0x218631b88610589 0xf6c50685011331 0x5400d81709333) (w 0xd241a8856c8037 0x18241228646941b 0x151424b8ae8980f 0x103c3764c0b89d6)) (q (w 0x13dc2584c0d8842 0x98c5d04c0f8a2e 0x1b1e0ee86c69743 0xedc1dc83310da9) (w 0x1d8c56e87609823 0x22ca3b1c7650eba 0x145c11382591736 0x213412988149827)))) (q (q (q (w 0x12b40d285b7127e 0x145c2ef84f7181e 0xc9260ac60b1222 0xe401f4c178c1a) (w 0xec01a816c807f 0x1df201dc03f07b2 0x130a01fc6650cce 0x19a43d5497d92fa)) (q (w 0x197432d877c9833 0x306c60c87869837 0x494139821e9833 0x2df62a28b7c84e7) (w 0x2dca5d6c4491759 0x2dce2fc84970a8a 0x12b260dcbfd0571 0x16dc2564c1d8b7a))) (q (q (w 0x308620c83b4983f 0x308e2fc85531649 0x51a612c4eb0959 0x79c2b94c278a4a) (w 0x309624b8c248ae7 0x140c4b688ef0c51 0x6e40db88049853 0x186630c89a09857)) (q (w 0x18a24d0c5a10c45 0xc92616c5cf084a 0x5840684c2f86fe 0x173c1cd899681a3) (w 0xb1413e88069863 0xb2615386630592 0x13e409d851b0961 0x30d605a87649867))))) (q (q (q (q (w 0xa1432e807106ad 0x2b8c3078afe80e3 0x7c43698807104e 0x178c14286a31016) (w 0x2bfe1558a7286af 0x205432b4c3790aa 0x2baa109c5c10426 0x128c09a46b38d66)) (q (w 0x2af62778abc902b 0x2bae12d82670d71 0x12c261cc2d90269 0x194a61dc4f90a2e) (w 0x196460a4c3d8556 0x17e41558b40982b 0x196461b80ce9683 0x30de20c8c30819f))) (q (q (w 0x30fe61884250ee9 0x18cc3b9834b13a9 0x108c32d80cf089e 0x182c1fa843d0eda) (w 0x30c42038c3f0bc6 0x4fc55e49d5986e 0x15406d4c3f8bce 0x27564ea87529883)) (q (w 0x310e0fa81fd0319 0x1d9a61bcc370ed9 0x17e40e54c45823e 0x196c41189cb0ca6) (w 0x24343ba8767054e 0x75c41241cb988a 0x66439080691047 0x1a3c34d80df01e2)))) (q (q (q (w 0x18e410f801f0cf2 0x30c0e582690212 0xd3c1ec80c1018a 0x173c1cd83b9089e) (w 0xfd4203843d0be2 0x275405a8c3708e6 0x1ddc6188423084a 0x66611e876681bf)) (q (w 0x1d4a1facbbf08f9 0x10641fa41998332 0x173c43443f581be 0x11fc0298be8889f) (w 0x70c42a463981ba 0xe2c5af86350b16 0x1a42347c5e30a3a 0x1e4028469188d2))) (q (q (w 0x47c164407982aa 0x6643b687670ea6 0x129a0aac60707ea 0x148c19242c98246) (w 0x21a62a988b08d37 0x1dc215bc6b7056d 0x215400c8c23149a 0x18dc23183b901ba)) (q (w 0x108c20880ab0212 0x1dd430585e30cb6 0xf4c01e84070b9e 0x2454212839b0be2) (w 0xfd406f8c310eda 0x16220aac75302aa 0x1db2458c39109fa 0x236c0aa43f587ea)))))))) (q (q (q (q (q (q (q (w 0x30423181ca91b7 0xe6c1db840711b6 0x2d406f89150b9e 0x5520e5c15507ea) (w 0x208c02f43f58162 0x19fc1cb86870d72 0x37400f84770cee 0x9a4084820d043e)) (q (w 0xee419880c314f2 0x3442e783f5076e 0xe6c2f883d3007a 0x37c0aa81cb122a) (w 0xd2418f40df8eee 0x11fc4d48b551786 0x245422280cd015e 0xe6c06f8859088a))) (q (q (w 0x1dc45cc876e82ab 0x72e18c84f509f6 0x19d21fac501094d 0x5562e7839b02aa) (w 0xd5a411c11f0ed9 0x208c3b687750cd2 0x1d9c303815515f2 0x55630381990ea6)) (q (w 0x18642d484bd0929 0x190c60386050496 0x7ec14f41998c02 0xd5e0c882ba83f7) (w 0x144c24ac10915f5 0x1f441dc8331063e 0x554068839b0156 0x37c22584490b9e)))) (q (q (q (w 0x144e29c8644897b 0x1a1c1368bd51811 0xf4c01e867707f2 0xcc424a839b0be2) (w 0x12f448a80ab0fa2 0x2b8406880df02aa 0x55625e89150186 0x1f5c15943f994ea)) (q (w 0x66c00f8814892b 0x12f61358623043e 0x1f122d4c5390add 0x17c42e78757113e) (w 0xc7c1d9815501a2 0x37c22584490662 0x3032302cc3107f2 0xed405280b70cf2))) (q (q (w 0x12f414a46198772 0x1ba435086cb0332 0xecc2078c0d0d86 0x18640dd86011676) (w 0xf4c01e87f106a2 0x6661cd85cf0be2 0x301c05280b710a1 0x66448383b715ea)) (q (w 0xf4c3f8803d0376 0xe6c3008909122a 0x37c06885f10b9e 0x30720ccc60502aa) (w 0x28dc27c85170bbe 0x7c158821e881f 0x30c23b8c1101ba 0xecc2e7839b093a))))) (q (q (q (q (w 0x29e42cd803d0662 0x17c41e9815501be 0x11de30289150736 0xa5224ec1b713a1) (w 0x89225ec6b10d96 0x6dc5ee4619826a 0x1f1623083248eaf 0x13f45968b1d0f99)) (q (w 0x1f4608f8669040a 0x16841ed8259160d 0xd4450686430a02 0x20d43ab8be2902b) (w 0x104440a8b75063e 0x1d9c33487d10ee6 0x101c06f80d108ee 0x1dd41fc83310766))) (q (q (w 0xf4c48a80c50332 0x18141cd85f102aa 0x1ca403381ca81a3 0xfc42048639022a) (w 0xf4c17680d10eda 0xecc1988915018a 0xf341d883f9059a 0x34630285f10736)) (q (w 0x554068839b089d 0x31433f40d18c0e 0x55609d884881bf 0x122a0ccc5490995) (w 0x118c4a686330676 0x161a0e5c60b0cb6 0x215431881f50a9e 0xfc63328a368767)))) (q (q (q (w 0x12ba1fcc53111e9 0x22d2227c51709f2 0x19e45b54477911e 0x13264ec84c88917) (w 0x16a20afc15f02f1 0x17545b741798fae 0x181e2848b788c0b 0x12231cc5d50769)) (q (w 0x1f844a54049809a 0xece1c283b2809b 0x1d5e2a885f91649 0x1f4628c82dd0961) (w 0x2e423f0c2a91885 0x10cc1924815827e 0xa4c24a48498856 0x223e0ec85a8892b))) (q (q (w 0x12ca44fc01f12c1 0x131245ac5ab0b6e 0x284428848db806e 0x187630e847a91eb) (w 0x123a486c113108d 0xe2c2c5494b871e 0x2756097881293a3 0x283635986ab16d5)) (q (w 0xee2427c2f1109d 0x17741128c11003e 0x246e27d891a9423 0x177c1f885bd089d) (w 0x29d61c78324949b 0xfc4480860d070a 0x29e600b821e9203 0x237e06282f111bd)))))) (q (q (q (q (q (w 0xb1257ac1e316b5 0x7ee08f82cb03f6 0x1c3a58ec1c1104d 0xa8259dc3db0a02) (w 0x2d7e3288a8f951e 0x182c327836912fd 0xb14369829e96df 0x45443f46a38d46)) (q (w 0x183c4d8882690ff 0xb1c4c181f703fe 0x2de608a8ab49363 0x1224517842b0649) (w 0x87a5c8c82311f2 0x208c5174b9984b2 0x2efc3e58b90977f 0xffc1924b9191f2))) (q (q (w 0x2f5660b894c977f 0x20ae10f882b0e11 0xa7a5eec51f0541 0x2fa631a82c30a3e) (w 0x30265818bdd0ff9 0x177c2568c270965 0x2c0c5ee8582981b 0x12ca5eec64b0a8a)) (q (w 0x209a613c2e3028a 0x5d40f88abd115e 0x1b9a0bac5df058e 0xe6c1db861d15da) (w 0xc920f8c5cf0be2 0x18340fc82dd1592 0x139c3d1461d895a 0x160c1c885170e8e)))) (q (q (q (w 0x2a7a457c4d50b12 0x21ac4574a9f8bbe 0x1322564c1f90a92 0x18dc16385ab0b5e) (w 0x11fc14785ff020a 0xd441a48b5d0c86 0x10542048b75068e 0xbb401e81f1080e)) (q (w 0xe6c2228859122a 0x244a0f8c63f0be2 0x2e6c25944159246 0x244e41084c9859a) (w 0x244437a85bd0c39 0x1e9230ec5170bbe 0x9fc0fc8a5d10d6 0x13a43da85170c3a))) (q (q (w 0x2bb626a874b14b2 0x18745ee8b350f65 0x13a43de4b3589aa 0x2dbc5df4c318ea2) (w 0x1ff41a08a8f12fe 0x177c61885f90fba 0x1eca59acb35082a 0x152427385830a2e)) (q (w 0x7e45ee893b0ea2 0x28ea61bc27f09aa 0x2a3c49d8a3b8aa6 0x2cd461b84151862) (w 0x30de2a984ca966b 0x9fc49d81f91035 0x13a43da85171222 0x206e30584d514b2))))) (q (q (q (q (w 0x554403888902f5 0x5ee24b8ae3027e 0x206e3dc881b0e95 0x234059803d1715) (w 0xedc42c891508f6 0x106422285cf0736 0x1d2c27487b48167 0x1d245b0874695c7)) (q (w 0x101c2de885e96c3 0x177c28b82271222 0x2e2e2788bdc90bf 0x24ec14382a11475) (w 0x2f7602e8b0c9477 0x2f4a30ec4f70c39 0x18743b74bd38722 0x30043214c458ee6))) (q (q (w 0x168442c82d10812 0x20845088c11076e 0xb462e785f10736 0x34427484e71889) (w 0x47c4e68b2c8813 0x7e42a488ae965b 0x30060628bd8915f 0x311e0d785cf122a)) (q (w 0x31263af88af0ec1 0x13a40b080b3188e 0x206a623c0d109c2 0x22bc3b9481b966a) (w 0x24ec13f839b15da 0x311c2228c4901a2 0xa1449d80ab1036 0x1384204825904fe)))) (q (q (q (w 0x1026068816109d2 0x1d7440dc4d90165 0x34446187610c3a 0x2bb6204873e915f) (w 0xb1c1c8883b053d 0x2cd610288230eda 0x1dcc57680d109aa 0x204440f48af915e)) (q (w 0x4142f8847d080e 0x8f4161828f1016 0x20463b9873f040a 0x204457688231015) (w 0x7ea405c409115e 0x202c3a687a7047a 0x202e20488af1022 0x31406180110da9))) (q (q (w 0xedc48a8c0d0662 0x2c424b8821059a 0xe6c39e874915c6 0x204606884d50b9e) (w 0x13543a981f10f81 0x2bec36a41f181a2 0x13740f848af9042 0x5d20f8c56101a2)) (q (w 0x208c4308175853e 0x177c0aa83b7080e 0xe6c3e08959092e 0x34426a85cf0be2) (w 0x22bc21183b690c3 0x31406185cf0736 0x2fe40f88860915f 0x138c26e85611022))))))) (q (q (q (q (q (q (w 0x5ec4ac41f181a2 0x1cfc11e84d50f82 0x3442b081f11023 0x1dc20f8c4091016) (w 0x1364405c7771716 0x21863b98c4501a2 0x19445b78341177d 0x177c54787dd0ffa)) (q (w 0x1f044ac860b0bf2 0x34443085610eee 0x1d1a0f8c1f110c3 0x10f42e7839b165a) (w 0x34426a8b35088a 0x7c422280ab0812 0x5540ba4aed8ee6 0x208c3b6849703f6))) (q (q (w 0x13542e787c112b2 0x7ee45780d682eb 0x10241cd81750e7d 0x3442b081f1088a) (w 0x202c4ac417595da 0x7c6068849b09b2 0x1d2a0bac17510c1 0x126c39e84151592)) (q (w 0x1524458480b89b2 0x206e40d80d090c3 0x21863b688610ee1 0x256406884d91036) (w 0x202c40380d10936 0x2d82405c0d10736 0x125c264481b83f2 0x1d3426e874b1042)))) (q (q (q (w 0x1d242ef886b1036 0x34426a839b0e7a 0xb344e6840e8993 0x2ac2e7839b1042) (w 0x2e6c55e481b8ede 0x3443e08821059a 0x206c3b785df0ea6 0x96449d880b0992)) (q (w 0x102414280ab04fe 0x2f4c33a87aa8993 0x173c28b85830a9a 0x28ec3e046758156) (w 0x201c3b786750eee 0xe6c49d81f10e7e 0x9fc20480d109aa 0x28120bac1750992))) (q (q (w 0x1db20f8c0d109c6 0x168432184bb05a2 0xf4c06280c31422 0x17c4068839b122a) (w 0xb44222876c85a3 0x185c0f88bf90ea6 0x28120f8c1750cd2 0x1eb2168c0d109d2)) (q (w 0x2042204c7af09ba 0x34430b81f105a2 0x1dda0f8c1750cce 0x5d60f881750cba) (w 0xc920f8c1af17b1 0x5d43b342d18a8e 0x6344448c3682eb 0xb7442d44bb8bf2))))) (q (q (q (q (w 0x19d628f818c8993 0x1cda2a3c54714f5 0x153c2c044db89b6 0xc40cf84ae8e6f) (w 0x1f9e15487e6833f 0x1212403c4eb1491 0x372405c37f08c2 0x2baa089c05d0226)) (q (w 0xdc44cf48118cfe 0x216e24b87a49037 0x1f32457c05701b5 0x19fa3e6c48911f2) (w 0x21243e648b18186 0x11a419247cd945e 0x18cc19d894c922b 0x27360ec8aea8677))) (q (q (w 0x88229ac5330a69 0xfb45a64125824a 0x28462328b368443 0x1f42524c3e91709) (w 0x196c03647d189ee 0x2b262f687f080db 0x1c2433c5cb10cd 0x177c2274071847a)) (q (w 0x2bb62f38c26889f 0x151a57dc66517a5 0x11bc37e454789e2 0x284e0ca8a128dfb) (w 0x2eaa590c5db1641 0x175c4634b2d8bb2 0x2cd62f98ba2918f 0x28aa481c5d31205)))) (q (q (q (w 0x17545774a2b8bae 0x1c062f4870095df 0x84a43ec5dd10f9 0x13bc0bd42138b76) (w 0x2cde2f98be282f7 0xeca5a6c5cb0c49 0x17644ba43b38cca 0x17de2fb8c048bb3)) (q (w 0x30a24bac34b1761 0x25bc59c4b618b9a 0x22ee13b88ba9673 0x25d20bdc23d02f5) (w 0x138c5b049758bea 0x2ce62ea8b3896c3 0x2e164bf8c2315e5 0xaac5c5c2a90e2d))) (q (q (w 0x1f2c2424b9b8c16 0x10ac24247cb9016 0x183c33a4ba388ae 0xb2a33ac63707b6) (w 0x194a58cc6351632 0x1f862a58ac70fc2 0xc6c26683610ab9 0xc040ac805100f2)) (q (w 0xb3460e863a80a3 0x6742b74079880e 0x2eae23180ce86c3 0x182c4608b8b1605) (w 0x26bc3fe4bb18cb2 0x36c0298316935f 0x7041ff8652977f 0x13dc3478583086e)))))) (q (q (q (q (q (w 0x21542a68a370a2e 0x160e32c860b1222 0x29643a484d90e95 0x208403c83b68d1f) (w 0x173c06884d50736 0x1d1c27087a480f3 0x1d325f1ca7117a7 0x265a5fcc4dd09c2)) (q (w 0x13843dc4997880e 0x30d44104c058ea2 0x34426a84ad059a 0x30762ef8517092e) (w 0x1834611c5470649 0x9a44894c278b6a 0x244e06884d5016a 0x30a639f84e90ee5))) (q (q (w 0x1cfa55fc37f157d 0x307224fc0d1093e 0x34426a819f12a2 0x127c24b85170bbe) (w 0x67e24f8c1d0cb2 0x67c61085830f55 0xec424b84ad059a 0x34426a85cf0736)) (q (w 0x67e24f85170bbe 0xf42c1c3290da9 0xf5c1e9847b011a 0x741668c15087a) (w 0x2b7420383b7076a 0xe6c0cf8bd3180a 0x126c2e780d10be2 0x12e4059419f893e)))) (q (q (q (w 0x3445f1819f0eda 0x1c2a059c175033e 0x2b742c0842b0866 0x145c26a8c050722) (w 0x10ac168419f8cca 0xe4461385811466 0x67c24b84ad05ba 0x145c2ef80d109aa)) (q (w 0x67e0598665093e 0x125c40381a50061 0x41412a81008063 0xaec0c68369051e) (w 0x70c2af836b0566 0x2bec2c081cf0342 0x177c26a80310722 0x96431f86650a2e))) (q (q (w 0xe445598afa8063 0x67c42f803110aa 0x127c28b80b30cca 0x5d426a85cf0736) (w 0xc60688c2901a2 0x11a4621886f0975 0x151453f82a915d2 0x2ce30586591606)) (q (w 0xc406884d50eee 0x63428f8952833f 0x2c0c54a82a91886 0x16dc01887770cb2) (w 0x13643af419f833e 0x200c3d241a58eba 0x1dbc45180d084ab 0x2f0c5d6419f833e))))) (q (q (q (q (w 0xb5410889ad07a6 0x20841db82cd0662 0x173c1cd83b10162 0x5d42f880d109aa) (w 0x8463b78753033e 0x7ea168c8c30ed9 0x21e42c541fb8156 0x4441b5c2bb039e)) (q (w 0x19643fe840704b2 0xb443b287630eb6 0x34426a81750c2e 0x84428b85df0936) (w 0x48c61d42d18ac2 0xee412c82cd043e 0xc42e7839b00f2 0x84405a85170bbe))) (q (q (w 0xb44538875a80f3 0x7ea05ac07902ea 0x2bec1038727021a 0x84424d80b500f2) (w 0x1db203cc03102ea 0x2d60ba819f14e2 0x4fc61d82cd15c1 0x2d601880b500f2)) (q (w 0x178c42a89b30319 0x12e40fa8860821b 0x2cbc2398031021a 0x173c1cd83b7080e) (w 0x2ac05a866500f2 0xc920cfc0d116ae 0x10cc2de89110766 0x4fc526844f0856)))) (q (q (q (w 0x1e405a8665033e 0x256c20440798062 0x16f42d78636816b 0x7ee2258b4e833f) (w 0x81e068807912b1 0x177c24b89130ea5 0x3443e08175040e 0x2f2461f417580f2)) (q (w 0x2ac018820702ea 0xc603c80d10f82 0x89203cc12b1055 0x1b5c4404175841e) (w 0x30c06b42078b42 0xb4606280d68423 0xe5c10f81310e41 0xfdc1e9439b8bb6))) (q (q (w 0xece37286e90ab6 0xecc1fb80c507ad 0xdc0a943b58dd2 0x99c0db86b10d52) (w 0x79c41f82b904b6 0x10b421a832482a7 0x102651d87dc87ef 0xf0a227c5490b11)) (q (w 0xba617488a1005a 0x127e16381f7104d 0x9a415d8169043d 0x156e3a980dd02d3) (w 0x178430589490f9d 0x156e2ad873e8abf 0x21641d08681130d 0x111423f8371169e)))))))))) (q (q (q (q (q (w 0x9640f8893a8b5f 0x2fc4394890503e3 0x1d4c12085d116f2 0x42c2ad87670e7e) (w 0x1ac65f686428ab7 0x5a63a981690e7d 0x281432e85af0eed 0x16c06181690ece)) (q (w 0x1cfc5f880dd01ae 0x156e2ad84b90c2e 0x156a36ac351169d 0x159444c455b8216) (w 0x74434645658a02 0xfbc1c984a08d1b 0x12863d5873b0862 0x2f5c15a89cd0571))) (q (q (w 0x3740b487668e17 0x1d6e273870882d3 0x2ca23b1c12917dd 0x2e9c0b4480387de) (w 0x125c276883682d3 0xb1458e82ca900f 0x10c433481f11046 0x1db45f885d10bc2)) (q (w 0x1cfc3a987690482 0x5a62ad803102d2 0xc920e0c1c10319 0x7641cd41f18aa2) (w 0xb2e2228aa6858b 0x22822adc1e317ad 0x12a2410c4970282 0x163e00b80190b1e)))) (q (q (q (w 0x2d42413c5bd15e5 0x144c25484a70666 0x16842d2821b0b36 0x2d7412389889057) (w 0x19e435a8539111e 0x96c4158b211786 0x96e06280c3072e 0x31412d82c50565)) (q (w 0x96e2f885d109c6 0xe6a159caeb0735 0x37a415c2930562 0x2c8415880d70186) (w 0x9b435c40df8446 0x156c15d483f84ba 0x10d4348455b856a 0x17e420489cb10bf))) (q (q (w 0x2042430c7770536 0xac42d0820f0a26 0x12a2158c21f044a 0x169410d84a98032) (w 0xe6c06f867f01ba 0x96c1498bd71056 0x314061877312b2 0x37e2e8876f072e)) (q (w 0x14744e285bf1465 0x19941c887cb0437 0x10c42f083ef01be 0x2e1206fc0310ed2) (w 0x182c2fc865b08c6 0x156c0c18aea84b7 0xe6e33f81838e16 0xea4007804500a1))))) (q (w 0x3041f78a570b72 0x1ddc06f8821092e 0x2bdc2f0843104b6 0x13d401887690ece) (w 0x1c2c33289008e17 0x2bdc12d877701be 0xc43b485e10862 0x6fc7530ece))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(5,1040455223477985427),(9,2213753418328215461893),(13,468400752277233669),(16,62871669684270893737582734),(19,1044953874766020741),(21,623995532539951399431013286036),(23,108312298430598),(24,16979255381),(29,35667148993257142550298631),(31,1157564208629153856),(34,9076843046387410083975),(36,999908529421893767),(38,9445881518900375175340),(40,5152326320672602176495537664098439),(53,53332622876737),(54,9408979023553701355727),(55,936845490254913671),(56,9408979020801700700329),(60,633901772789241148365995319316),(69,9076838537839242789014),(76,968371786755506323),(89,77078356138428975969747113),(90,131956832239721),(103,9408979020803647176885),(104,6980034645),(111,626467483646384787198938112020),(115,67103426624814251081130126),(116,122060287959175),(119,663563669154990303189846409232),(121,3394565743465719873556),(122,1108007568553975958),(123,563003285440167968),(134,9445872497403442348204),(137,35736879530001),(140,436884902143926289),(146,4279914870218672152617),(147,68725181653069),(164,959375034069352613),(169,18777414496325044110904611440362160137),(170,9335097462319832473769),(175,569508035153014832595291127941),(180,9335092931778277203988),(186,522446696249196563),(188,38387896309805347112812591),(189,9335092958717990576297),(193,14905541230836763238432),(194,7969930302377627287687),(195,117110136283270),(196,220455974060076),(204,74357830281905344559308966),(207,1153060608063275196),(210,1035953270701236276),(222,33853944789827131770781740),(224,105015844151468),(228,633902378359595187678180262094),(229,631425893596726662734110490784),(233,1004420927289540672),(240,35738154803217),(247,33852284393686771224117264),(248,1148549312122929356),(252,132504104681649),(253,314467601092159989074599395332),(259,21103888034748170366875041881137709088),(261,572025879736918076),(264,47830903455763),(265,77077913330979720920457388),(269,626471413245742985883552489677),(271,32988905898004),(272,127008694296791),(275,9445872508951536042172),(280,846777897163456660),(285,572025880072405054),(291,69826371084375),(292,972894631594729605),(296,35667481111223211684913193),(298,1035953273654026336),(301,9408979022453518639324),(313,29140078370836),(317,119861197504711),(332,572022031244574779),(333,12953575550),(334,567488191557648428),(335,12953575596),(336,140200686117036),(337,4353927054535982620742),(344,172883050861813875067991982606752908623876),(345,122105234316143551899140102),(347,2393581855892634859270609914159136),(354,279804976653788186214093979654),(356,6087948021261535060066),(357,121504558489687),(359,53332018872340),(360,47830903455751),(364,1319609671501783044),(372,70126147164368727669645445),(373,125359158239381),(387,8523395679932774531204),(399,224306412503116),(405,37783433390990833404936269),(407,69826371108926),(413,633901773896676373164203933905),(425,38387453479846891496267846),(427,292766964148117536),(428,572024230469492830),(430,9445746396616225054880),(432,4169459613796068098093),(437,5192893616968946265236065999093792),(446,15053047628335000698926),(459,454899300049461268),(461,314470924531206141054449401860),(473,67294560863512778165330033480385003526),(474,8214668074159274678385013852586060),(477,50583239688212),(481,990910679573102740),(485,633901773527669425848832401556),(490,51682885550102),(493,1153060608667254972),(495,999917878962077846),(497,9076770979996407218326),(498,123709488226454),(504,9335178533710396661980),(506,8744279165676485885988),(507,139103053717710),(508,38387933203293494263472198),(509,522469789684899860),(510,563003286044188704),(512,74357940935342691024781490),(516,9408979022453518598337),(519,77380587593330983257538729),(522,131956697530473),(551,77380144830941916288123055),(552,116006262112341),(571,309520072839564499570345607236),(581,29319956398883712532529156),(586,4686022498752313917487),(590,15090008677071349866535),(591,5192923329947298464133601450786961),(592,77380624540853523803013136),(596,35062686146509018503389189),(600,1062977070777794724),(603,1153061708313116883),(605,77077581330138582339649705),(606,288265014660677676),(612,9335151507164830122189),(614,1071984270166769830),(616,572019281996062790),(619,572025879535558743),(621,4280131070491999150116),(649,4686022498755535159343),(662,77078319244940828349309135),(666,34156250045217882449068076),(671,1148540514956067020),(675,1108018014988288207),(685,14905541230836763295776),(687,9445881522747256512685),(690,42041784819391696973260031545483968593),(697,4169450606598088564777),(705,3689713644246086500356),(711,35062686146484278418022405),(712,901257829432703996034072281156),(713,1153060608666992819),(715,572025876515348512),(717,69825297104947),(724,4685981960860726591535),(727,2576145824943828100137532698705924),(729,139104663273524),(748,30528771529027799841030148),(757,2751725573),(763,15089900570890291265540),(770,563003285440184340),(771,37783101318059662709833774),(777,1148553160883421371),(778,74357940935341590908985522),(780,5922750836580503042458089861316612),(781,1819489987478298665),(782,9445872508951535820988),(796,563000536661114948),(798,9408812373322977894598),(804,9408947495606255362220),(805,1148550411634352305),(809,1153061708313116862),(810,1040432680804884615),(825,4612235521360380043309),(826,77380587606848379209351342),(827,216055242866692),(828,218254266122244),(829,4612100396326712680468),(830,468429889805295621),(831,222652312633348),(832,224851335888900),(833,468429892288651341),(834,1475820599486753849348),(836,3350793),(838,571992889958408224),(839,126459139391593),(840,17114587340),(841,2576143346645639595222488381243436),(842,3186967),(843,387322213545590788),(844,3350807),(845,1139541013222342862),(846,7969952820926124441736),(847,3219749),(848,3252517),(849,633901772974109457307475026080),(850,3350821),(851,9445872513900345000045),(853,3252519),(854,127008023158934),(855,3350823),(856,787368252881811649734642229306),(857,727944410248868925175312482327),(858,217707194990636),(859,4353900032388327940143),(860,222105241501740),(861,224854020571180),(862,167679415926828),(863,2271751207637107473949635981131780),(864,213861052039244),(865,216060075294796),(866,563013731203326020),(867,35737148137504),(868,9445818439365111021713),(872,3350847),(873,9445872477612233072813),(874,4095636590559383044100),(875,4686022498754461556768),(876,3252549),(877,2089311044680134223620899460161575),(879,1148550411634450625),(881,3252551),(882,3318087),(884,222657145061452),(885,224307217989731),(886,217709342736460),(887,127008492937429),(888,138553499295951),(889,60480052568102),(890,9445872508951535780027),(892,1148550409084174481),(893,53332488609824),(894,1148557009375387829),(895,46731995906053),(896,8117526774614909689990),(897,12953329680),(898,96113661366432238636785710),(899,522471986157617172),(900,3984965149811403989012),(903,3984965149812410720297),(904,1643868844672458756),(906,3837377668281373466665),(907,77380587633869974691815598),(908,117111210000518),(911,1139534415078260870),(912,287220224957064504800886964228),(913,287220224957064504802296365062),(923,77380144848956864553672879),(929,5192841602931646757680385245216808),(939,9408979015306290381007),(941,486444288650321940),(945,727940178934488086356751859717),(966,1139531666433941652),(984,68725987065921),(992,16108011625),(993,46732801212438),(994,123710025187532),(995,633902378211985201893505482950),(996,69825297276990),(998,1153060607929024672),(999,9445881522748330311893),(1000,132506520756388),(1001,9408839395470833500310),(1002,572025879938170940),(1003,572024230804594735),(1004,5570568245),(1005,8744567407048492089396),(1006,9408979022452780179644),(1007,192970331111500),(1008,77380661380308927497494697),(1009,1148557007965921461),(1010,1148541614803321025),(1011,17114325164),(1012,508967237945262128),(1013,76473561187228334610489557),(1014,9076843046387410722982),(1015,134702322122836),(1016,572025880072536158),(1017,572017632124526614),(1018,118210855846020),(1019,6510256196),(1020,9003024536647971258573),(1021,572025880072536126),(1022,9445881522748867313852),(1023,37783101295547713162223652),(1024,9408979022453115945148),(1025,9445746396616023343249),(1026,69827377872958),(1027,127008962683044),(1028,990910679573176468),(1029,1153045214430691535),(1030,42041906573270440252408935167459459104),(1031,1085493419378909320),(1033,3320765255823988736044),(1034,9113723000093628866729),(1035,9408979020804787806397),(1036,9002970478057333629075),(1037,2515298598248603998723620597235756),(1038,9335178524913699397813),(1039,9445872513898734166197),(1040,8560329707623531487365),(1041,12953329760),(1042,35737685065760),(1043,77380587606840682627981486),(1044,604181237950540163048856125588),(1046,572022030372397118),(1047,1139543212849668321),(1048,1139534415481462938),(1049,522464290582978580),(1050,572019281996005438),(1051,1044961022799683748),(1052,59380540940324),(1053,77380587593332631719485609),(1054,8892199939422498898056),(1055,222105711386670),(1056,88515048603696),(1057,8560262135479393812500),(1058,995399429887311988),(1059,508942496047562769),(1060,139103322218702),(1061,522463190534496276),(1062,9445881522749001547998),(1063,31133160660864922755940356),(1064,2140029502323630850052),(1065,623995533130310267332200071364),(1066,139100905971886),(1067,572022030170726447),(1068,572010484829143110),(1069,1031449124270817376),(1070,76473634987712128386293907),(1071,1148557008167477461),(1072,9335151506614000296062),(1073,3837377660034230853670),(1074,4169419059958408093734),(1075,69827377856604),(1076,77380661434359820211175599),(1077,53332018872373),(1078,131956697178221),(1079,633898146676441616215547707565),(1080,9445818464106941382829),(1081,140204578291884),(1082,4612235521361185349677),(1083,508960090515308561),(1084,114905475416096),(1085,4949482416688577839808586030219349),(1086,414377898519330836),(1087,53329065590801),(1089,10133700628),(1090,4612235521359776161861),(1091,81919790981188),(1092,1040433780048076967),(1093,563000536660975669),(1094,4612208495363965493268),(1095,4685981960860726730799),(1096,10804690952),(1097,106115557138606),(1098,68725651431484),(1099,563000536661000252),(1101,4280027468455894876180),(1102,557139516457641665558668968084),(1103,3136216737647807332357),(1104,8560320698775009263749),(1106,53332622876704),(1107,6510329948),(1108,9408965512754617868478),(1109,1148553160883396798),(1110,122602056810528),(1111,22542136033287),(1112,1824005679384412164),(1113,77380587570812985120686244),(1114,1112516666678870180),(1115,29139205685253),(1116,563013731270230067),(1117,8389304373),(1118,9371909852130196578344),(1119,79172421034033),(1120,1153061709319823535),(1121,53332153114677),(1122,9076811516241478590614),(1123,563017031214342189),(1124,4649007398023202455628),(1125,9445746397715198877729),(1126,1013430876867526816),(1127,990910679572062229),(1128,1067415241476603952),(1129,12684107824),(1130,8389140528),(1131,4280131071041755045924),(1132,4612194980714644938793),(1133,35667149065323534627184647),(1134,9445818464106941358256),(1135,495453140528324615),(1136,563017031214735420),(1137,7674633757517434462344),(1138,125908847091925),(1139,68725181661204),(1140,9076811514592278274246),(1141,4353927054535982620710),(1142,631425893449098665299034153170),(1143,828761847171096613),(1144,5192920848324896149784143857320140),(1145,38387490413869084560539692),(1146,33853944789819433645621292),(1147,9445746396616225038496),(1148,9445872500154570481824),(1149,626468994951359375908892221589),(1150,9445818439364976771232),(1151,9445746394417134698656),(1153,4612194982366663966756),(1154,1153027620096901265),(1155,69827377725500),(1156,69827377741886),(1157,40545916528978668292919869428718125092),(1158,62126769537041),(1159,105014636109975),(1160,9445872513900143747260),(1162,140202699505868),(1163,572025879736934494),(1164,1022420481855627428),(1165,1148544913941799047),(1166,77380587521266241387331744),(1167,9408852906269715513494),(1168,1824027674583752780),(1169,131956697014313),(1170,9372026932528314458153),(1171,8560329700476370092167),(1172,9408852906269715611798),(1173,4685981960860727042096),(1174,1080943079768596521),(1175,463926292795170823),(1176,522470889196527684),(1177,8855464055267173736489),(1178,9445746381770670342316),(1179,9335065929974743187604),(1180,1148541614467588280),(1181,139101174472878),(1182,16911966269),(1183,77380661402831873436532908),(1184,1135033556780195901),(1185,3689754181594427990020),(1186,9445881516150925017260),(1187,77380144655275690485457056),(1189,77380144799410672119685280),(1190,633901773896676373164203933900),(1191,121502545199136),(1194,8855473082259450224692),(1195,62126769553425),(1196,16107995241),(1198,16913301621),(1199,15302295669),(1200,382843355748802580),(1201,454896551270432809),(1202,9003002017000365129797),(1203,138544975421525),(1204,103908211294240),(1205,1747442840008957956),(1206,4612172464368527310884),(1207,3136320334185749331972),(1208,508960089911697440),(1209,1080994217999302821),(1210,572019280922157135),(1211,1080994217999442085),(1212,633901773785977887723682726069),(1213,633902378470248625024578281678),(1214,19608344260406572436115033634510094340),(1215,9445881522749001416894),(1216,633901773084911518939671339176),(1217,106115355779217),(1218,563013731270271035),(1219,1837530776884428881),(1221,68727262117947),(1222,4169459613798752714829),(1223,9408965508355497582782),(1224,118211795656837),(1225,508942496047636512),(1226,106115355779088),(1227,121503820193874),(1228,42540427859497475283016244316735316036),(1229,9408979022453853921468),(1230,563013732344234075),(1231,37480722248671019093557292),(1232,563013732343971891),(1233,10805764116),(1234,73752444949314404689027219),(1235,69825498669088),(1236,572010485097603104),(1237,1153061709319692478),(1239,77380661434362020106969276),(1240,42540427918934314938566133290661838993),(1241,9445872510600199241915),(1242,118207634522244),(1243,14429642884),(1244,9408979020803647135934),(1245,140204712845505),(1246,4612172464368527114300),(1247,7969930297429825085575),(1248,9999482888),(1249,9371815281487770419216),(1251,27179261958),(1252,3099395315889243996164),(1253,9408979023552426025150),(1255,9445881489759759892640),(1256,9445818463007429730480),(1257,3542180230654153293840),(1258,250091091644622525645818544165),(1259,7084396500551491420308),(1260,1144046262788145329),(1261,69825297129531),(1262,14967038078),(1263,633902074024950215651345022992),(1264,563013731270139949),(1265,563007134804615245),(1266,35062833733974056664997893),(1267,4132476041012858945552),(1268,3099395315889445421062),(1269,9445881522748665798861),(1270,631425591586592153365460287678),(1271,9408979023553701462238),(1272,9335151500565344125054),(1273,35667149065323536439697440),(1274,9445881521099734130863),(1275,604181540181999570305777287332),(1276,8389304402),(1277,1459212464192790532),(1278,292185285143143903719556767776),(1279,1135029716073300092),(1280,77380661380308928101482672),(1281,4280131071041889673284),(1282,141295566585920),(1283,1468220762757849127),(1284,3320765255821505380356),(1285,29319882625419318772744236),(1286,160630559239959013404838951283741373562903),(1287,77380587498735597255950484),(1288,1148538315932745878),(1289,37480832969660160073408558),(1290,572022031244877918),(1291,1157494381789184064),(1292,33853944789819434383802372),(1293,7674638256168252850309),(1294,4686036009552672604239),(1295,9445881516150925017278),(1296,1148538315999994054),(1297,130857387729111),(1298,1148550411634622679),(1299,56631627014151),(1300,55531511914501),(1301,563017030878896181),(1302,9445746397715736682656),(1303,1153045214162182304),(1304,1035950524204638342),(1305,76473782561672966145056988),(1306,9335065929974743072916),(1307,9445872513900143747292),(1308,77078356160951919358443701),(1309,1148557008704118973),(1310,4169450606599229276177),(1311,62128917282833),(1312,51682885648406),(1313,572019282331623472),(1314,9003002020299101733012),(1315,73753367372096930460377261),(1316,1139534415213011077),(1317,572025878461734974),(1319,68010194880076613185478804),(1320,797199263834407016),(1321,1076457625304793192),(1322,572019281391935567),(1323,1031448024491663570),(1324,126459138875433),(1325,9445872506202488479932),(1326,9445818463007429894320),(1327,4612208486566060204064),(1328,9445818456959444770976),(1329,4612194980714980483113),(1330,9003002018649834406021),(1331,6509740052),(1332,6510313552),(1333,3557031958),(1334,6509994006),(1335,572010485164728385),(1336,572010484829167681),(1337,9445881516150320775343),(1338,1085491219885859022),(1339,9445818456959444811991),(1340,270245116042616837),(1341,9076870068535266394319),(1342,1148545463832297679),(1343,9445881521099398504670),(1344,53330676531260),(1345,1071984270166999255),(1346,9445881516150522241214),(1347,1031443076219551892),(1348,70126147096801536703266948),(1349,1153061708312993982),(1350,1153061708514320574),(1351,1148557008569901247),(1352,68727261798450),(1353,1062977070777933988),(1355,9002984002601856114836),(1356,53332018733109),(1357,9445881507353825247377),(1358,9076798002144061571207),(1359,9335137996365948010660),(1360,9445746396616224137297),(1361,139102651064525),(1362,118761685901447),(1363,14831853662),(1364,4362584124),(1365,8389140542),(1366,15101255815),(1367,572025879736934462),(1368,77380144848956864553558185),(1370,22542136016913),(1371,1031445275444158612),(1372,77380144857966262831538351),(1373,1031443076219043987),(1374,9003051565391419875492),(1375,1013430876934627488),(1376,1153061706366836926),(1377,9445872495206566863053),(1378,4169459613797343305769),(1379,9445881516150992003248),(1380,69827377872990),(1381,1085493418707820751),(1382,1062977070777794597),(1383,77380144848956864486310063),(1384,53330676457520),(1385,633902378027517763353822347440),(1386,9076798003793396162710),(1387,1108005919353659542),(1388,9003074085041039106244),(1389,35738289086496),(1390,1148557009375502556),(1391,1148557009039925461),(1393,1080990365681262694),(1394,463926291520200745),(1395,72241878047170970334658756),(1396,9408911461862038323398),(1397,1819489987679658030),(1398,1044961022799421573),(1399,563003285440069692),(1400,15101280465),(1401,77380587633871626241040558),(1402,279794096063107694074792304646),(1403,4362256404),(1404,8389320789),(1405,1139543212245655728),(1406,1148550411634647255),(1407,1153061708514443439),(1408,125908511531156),(1409,1148557009375518910),(1410,626473226744648405331644784657),(1411,32988906012692),(1412,8389402704),(1413,9076798001593970114583),(1414,1342316552),(1415,1031445275242807444),(1416,9076843046387410346119),(1417,73753035317191154398240964),(1418,9445818456959310536864),(1419,38387748641262869798314016),(1420,348491185633614272747026863485177120096416),(1421,53330676514864),(1423,9445881518899099844731),(1424,454892702778163205),(1425,468430988847120391),(1426,9408979023553500029150),(1427,1153060606586691772),(1429,64877025083411),(1430,3837377684775725506565),(1431,9445872508950931742893),(1432,9445818456959444811989),(1433,531476438915366931),(1434,572024229798355023),(1435,4685981958661636603942),(1436,309515236103133249538357248004),(1437,5192923322692562553955805833895977),(1438,2080887),(1439,1134986277444886544),(1440,1148555359436914863),(1441,508963937866604583),(1442,8892371098751481725124),(1443,2515298598550983041090666382344268),(1444,999917878961578119),(1445,19276098108688549960134680277521121316),(1446,68727664771132),(1447,3763487110841554223108),(1448,38386900045993434027507756),(1449,1022438075987951764),(1450,53332622811168),(1451,15436906601),(1452,30224768984008543076139012),(1453,2140029502325107515398),(1455,633902378470293669817414828225),(1456,55617266090229096805867612),(1457,4280099517803394310164),(1458,2353007120167293719528285115924486),(1459,9445800424966601416864),(1460,38387896309805347112812623),(1461,1783478785128718412),(1462,8117540287063663362181),(1463,9445881522749001294014),(1464,572025878663061566),(1465,1148550411634647206),(1466,3763541157889266212870),(1467,9003096605238199337156),(1468,53329065574417),(1469,468400752277372945),(1470,9445881521099398504638),(1471,36876591452319023966339091),(1472,53330676531248),(1473,4362584112),(1475,4280113054993776877613),(1476,31131795439656287464644612),(1477,633902378470293667066085286062),(1478,12818817089),(1479,563013732344225877),(1480,77380587521266240581795936),(1481,302093037177397448732779798578),(1482,563003285440045109),(1483,572025879938302012),(1484,103907405889556),(1485,9445881522748665618613),(1486,34156176249234388490338350),(1487,810742502202318997),(1488,563013729055580196),(1489,9445872500154771898576),(1490,8302025743299115614368),(1492,14905541204448014311456),(1493,9408979020803848503477),(1495,572022031244599355),(1496,1148557009375518901),(1497,8302034753247283642528),(1498,101553310987325458780332041),(1499,14942047364882987368454),(1500,3837206520499544596488),(1501,1787976886391980036),(1502,563013732344258651),(1503,8560226107788529762326),(1504,15053106176229332729888),(1505,224855966539780),(1506,563013732343963701),(1507,27203708975711765798461486),(1509,8389402718),(1510,9445818463007228428464),(1511,53331683287072),(1512,62128917159968),(1514,633901773675297423283573080268),(1515,1819524072808636460),(1516,35061062616829162982375430),(1517,5922721126019523290836145675747332),(1518,2751627281),(1519,53332622811201),(1520,4538430527368699109414),(1522,53332488618049),(1523,4353900032388126728239),(1524,5192923331761572853445514652745904),(1525,103910358917182),(1528,47831507435527),(1529,3837242549296160636935),(1530,98531291680769657035685929),(1531,508963938873499696),(1532,131952670482535),(1533,563013732344012859),(1534,1819524072808636477),(1535,468412297619251205),(1536,287228385464632846878062600212),(1537,9408979023552627589310),(1538,1144040760464621673),(1539,572022030170824763),(1540,633902378470266645471005515964),(1541,1148550411634647238),(1542,626467786025566774630070681732),(1543,1139543212245418148),(1544,287232315396014388202356916228),(1545,633901773564567414845756317716),(1546,9408979020804116955332),(1547,139105066926284),(1548,1157564200911634496),(1549,14905541204448215695392),(1551,9113790580479540109508),(1553,9076883578784057082060),(1554,9003096605238333579460),(1557,69827377356839),(1558,68726725189692),(1559,123709689569484),(1560,1144046258022760553),(1561,1085493417432424617),(1564,30225949706237499448532996),(1566,1153061708313116847),(1568,17593662578695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11140c183710765 0x17c0eb8b808307 0x19fc34382b317ae 0x2c820ebc3970cee) (w 0x45c1cb81d7040e 0x75c3f5876e83af 0x11fc5aa81830ee6 0x178425c8a6f088a)) (q (w 0x30c06e80310ed2 0x17c408b80d7018a 0x2c142c786848307 0x17842e8876f12b2) (w 0x75e3b980310ed2 0xea4070842d0809 0x29f40078691064a 0x208425d891b0992))) (q (q (w 0x5840eb849702aa 0x30c01887690bc2 0x209a070c60b018a 0x2c0c4fa8a7f10be) (w 0x17e407086590166 0x3740c187770c16 0x37c3b6811701ae 0x1da42f081610ece)) (q (w 0x5a43a984f50062 0x11cc1f78b908167 0x37e23988230cd2 0x1ac2070c0310ed2) (w 0x301c2d0859b0d9e 0xdc410f82250766 0x11fc23e8b55002e 0x17c42e884450b5e)))) (q (q (q (w 0x60e2f0886082ab 0x75e070810b0ed9 0x15240c6893b1365 0x281410285891076) (w 0xdbc20381550ee6 0x75c06e847f08fa 0x30c0628183088a 0xab4070876d14ce)) (q (w 0x1da42f084f50166 0x12e401886170ea6 0x83411140b382d2 0x5561c9831c81c3) (w 0x295c1e183a90179 0x5a616f83ef0862 0x75e1338357043d 0x2ada103c5db16c5))) (q (q (w 0xb94192426787de 0x34c02b839a8567 0x2ca172c09f015a 0x15c36a40b38152) (w 0xd5e06d83d50fe6 0x279a1cbc0c5115d 0xf5c3f983510742 0x11142fa83d510fe)) (q (w 0x2ce05987528737 0x12ee2ad81e71835 0xaec15a82910c35 0x166e218825a8b1f) (w 0x7322d7c1bb11a1 0x1ac60f980730556 0x2b42367c3a107ad 0xdbc2b946d583ce))))) (q (q (q (q (w 0x1c2e319848f0a02 0xc92028c4f500a1 0x1c5219bc33706be 0x235c4b147cb84b2) (w 0x26c4b247eb8256 0x178403c87150fe7 0x1c54467821e9023 0x1aec1be48218256)) (q (w 0x13dc56c8a8686fb 0x209e2f0851705be 0x20ae10f820f13d1 0x178421683a70781) (w 0x217e51d8c089077 0x11a43ee88170ca5 0x27ac2f0832507ee 0xc9240bc2a7151a))) (q (q (w 0x3941454861885a 0x10b4202855f0c6e 0x2a3432883250b72 0x182c4f586910bc2) (w 0x220640b876690ff 0x161a44cc0a91801 0x35a1c3c73b070e 0x22662e880a91132)) (q (w 0x2de414d86c90e75 0x42c44c46c98152 0x228e12c893b035e 0x242a3f9c7f30e1d) (w 0xb0a457c3990b46 0x1dca467c205047a 0x4e411948d1902e 0x27dc25a48d7847a)))) (q (q (q (w 0xa7c2e088d69203 0x81411e88cf17d2 0xaa454648cf850a 0x2bca154c717064a) (w 0x244238bc60b0556 0x183415949138b7a 0x2f62207ca37081e 0x2526054891b97e2)) (q (w 0xf244a8c2cd0e1d 0x28ca4a9c5bf0a02 0x258c2df85a507ea 0x4ac21885e11022) (w 0x296c4a9863687eb 0x1e404d83f504b2 0x25221fac4310bc2 0x252612c893b035e))) (q (q (w 0x304a4a9c5bf0781 0x256e2f083c90136 0x262625a8b9f0791 0xfd24d6c45514fd) (w 0x11c457f43f58bb6 0x17844b289989367 0x259640f85bf050a 0x26663bb84311755)) (q (w 0x24ea33ac93b0ce9 0x202a4e2c205159e 0x2a2a4e6c43107de 0x8f440a49f58a5e) (w 0x4ac3b74815850a 0x964054821f0e7e 0x1d4c21885e11002 0x1e24fbc4310fc6)))))) (q (q (q (q (q (w 0xf02502c7af0152 0x207c59385bf07de 0x2f545028761050a 0x105421885e10e9a) (w 0x2a42e8891a940b 0x24ec3b0891b835e 0x183431b881d04b2 0x29363a684310bc2)) (q (w 0xa142de85bf1311 0x148c52d8633050e 0x178452683250566 0x246c3b24a4d8862) (w 0x18dc40e82591276 0x40a48dc4310bc2 0x118414f807d01ce 0xa1c13f893b023e))) (q (q (w 0xc1426940e78646 0x295a0adc55502b6 0x39c31b83058b7e 0x8ca073c4310bc2) (w 0x8f440f813f0b82 0xdfc2424555850a 0x24c05e4a6787de 0x235c2948a5a952b)) (q (w 0x10c44a685c1050a 0xe2424248d78bc2 0x117c34d4a5b87de 0x117c3ab469b95be) (w 0x436597810c8eaf 0x258a03dc07b06d9 0x14043fe82591056 0x24bc57288390666)))) (q (q (q (w 0x19fa559c0310256 0x83c00e861b0076 0x1c5410f85a7041a 0x17c4273812b12c6) (w 0x194c57f8b8a803b 0x2bfc21682a88b4f 0x182c3af8691019e 0x11a406742a993d6)) (q (w 0x2e6c5468325085a 0x169a567c75d156f 0x1b222d3c60b0d22 0x2092364c7871146) (w 0x2b460888269003a 0x2b664d386e91751 0xaea56fc0a71785 0x205c3a84ae1907e))) (q (q (w 0x1643404af38e82 0x844168831f13ce 0x2d544d380a901ba 0x2cea168c44508fe) (w 0x2d5423e89e9080e 0x205c3c04b1d8062 0x2ca442f87669653 0x1f2a42fc5e11566)) (q (w 0xec0468b1d13d2 0x1e404d88af1482 0xc45aa847d080e 0x17c42e684e70bc2) (w 0x270c163408d8256 0x41445181150536 0x158442f8787011a 0x2acc53f87708f97))))) (q (q (q (q (w 0x1f2c21e86c90c16 0x23443aa47cb8bc2 0x1cfc2b087cb0eee 0x27ac34880ce8f97) (w 0x217e4f58ab6819f 0x1f2e3e588a38eee 0x236222810b0119 0xc7c4e1cadf16f1)) (q (w 0x124c4d389f313ce 0x1584059839b0ebe 0x139c222847f16aa 0x269c4f34ab38be2) (w 0x17fc04d86d716f2 0x101c559881f12ca 0x15845aa847f08fa 0x17c422285cd09ce))) (q (q (w 0x1d9c39f808d0216 0x2363b6876f0f96 0x1f2e0468ad10e7d 0x182c54689b31715) (w 0x23ac29785a6903f 0x2c0c15484db02c6 0x173415a82bb051e 0x9643e7850109ce)) (q (w 0x182c2f086370ea6 0xc92154c11113d6 0xaa42168753103e 0x1bca154c5f113d6) (w 0x58e2e684db02c6 0x46415d8be7107d 0x44437489e703ca 0x1cfc15487768233)))) (q (q (q (w 0x2752154c08d0f96 0x1d2c249883913e6 0xa4c50980b30d1e 0x9a44d382b50576) (w 0x158410c89db0c2e 0x4442f8844516aa 0x9b40f045a795a2 0x2c5c0f0c9e71026)) (q (w 0x2d54203810d035e 0x4444d3847f08fa 0x276c2f885610e7a 0x17c458b473d888a) (w 0x11fc5aa8ad90f97 0x169c39e844513b6 0xaa604682a90222 0x9a415d81d11131))) (q (q (w 0x2b3c04682a90e92 0x234154811113d6 0xaec0f289e68b4f 0x2d543e58269134e) (w 0x4443a4856108fe 0x1f2c0f0473d888a 0x276c23f8b55134e 0x4340d781e1888a)) (q (w 0x1cf43ae85610222 0x169c3d98445129e 0x1db404682a90222 0x271c1088bb6811b) (w 0x169e30d8ae08553 0x449780c506ad 0x276c2d382a9000a 0x271c1e880d6800b))))))) (q (q (q (q (q (q (w 0xaa62f8892f0546 0xa1c14282df1311 0x28dc11385bd0b7e 0x111455385170bc2) (w 0xd5e046874115e6 0x1d92364c8810d91 0x228c3648755102e 0x16fc16f895a8d93)) (q (w 0x13dc2c0473d946e 0x42c23f874986de 0x28dc2ff86430a5e 0x1b2422285170be2) (w 0x21c0d580208ebb 0x1114553875c8357 0xd5e04683570d92 0xaec1b781cf0b0d))) (q (q (w 0x8bc1e446c988fe 0xe1a117c5e11166 0x153c15d81cf03ca 0x434088822f0566) (w 0x158430b87430eca 0x16fc56e85170936 0x89c12c8a370c1a 0x14bc08886c883cb)) (q (w 0x17fc28b85f10c86 0x11141138259146e 0x796018873d03ca 0x12040e7836f1799) (w 0x145c08882690576 0x2b4a113c1e5080e 0xaec15a81cf051e 0x145c3b283250a96)))) (q (q (q (w 0x153c42a422f84b2 0x73c43c85868567 0x8bc19282b30576 0x10d421684070a2e) (w 0x8be0f2822704b2 0x6342a787490901 0xc943b289010286 0x1bd43fe85bd0b82)) (q (w 0x1784088822f1222 0x10d421684070a2e 0x101c537822703ca 0x1db4046835703ca) (w 0x7964a4877e811b 0x140420a82590fd6 0x89e4af873f0ea6 0x1ecc3a888110ec9))) (q (q (w 0xd64059874a845f 0x2cc4aa42b38e9a 0x96440881e486af 0x111432182b306ae) (w 0x18cc2df85ff045e 0x17844af82270f9e 0x79620a82590be2 0x89e521853102c5)) (q (w 0x794117c2850ecd 0x155c54541e5811a 0x1dc01042b3854a 0x43c1b787251306) (w 0x22f423e847b020a 0x9fc143893b0566 0x101c1e6874107ee 0x155c3294021886a))))) (q (q (q (q (w 0xa1c49d82a100ef 0x8340d78b4a84ff 0x4ac4b1893b0b4a 0x9fc3d987650f7a) (w 0x1d9c4af8259064a 0x10f42228443087e 0x1a4461e427f914e 0x111445342a18aae)) (q (w 0x215415087870567 0x8413f8285064a 0x794203842d086a 0x273a0f2c08d082a) (w 0xaf4044427f820a 0x17843f980788113 0xaf62f089f08543 0x1a021c3c2a716cd))) (q (q (w 0xc7c01d80a38146 0x129c4f283290b46 0x17c4095875b0e1e 0xb0a01dc43f0886) (w 0x14a40d182a70482 0x14c044454f8ffa 0x1d408d81711362 0xec39d856b120a)) (q (w 0xc943b2812b06f2 0xdbc2a787b30f7a 0x2c6201dc41512be 0x226082860b0482) (w 0x1cec2a7c29b1361 0x12040828089021e 0x101c2f088a70076 0x1cfc15e8435085a)))) (q (q (q (w 0xef41df8ae68077 0x16ec2fc823909fe 0x6a41e686531396 0x10d42f087fd0a52) (w 0x101c240836f054e 0x4141c34089887a 0x17843fe85290112 0xaf401d8aa7086a)) (q (w 0x1cec08d854e8077 0x178401d87bd147e 0xee3b382bd080e 0x1ebc1ac80b30f59) (w 0x22631b85ff088a 0x140404482a106ad 0x105432185bf07b6 0x18dc2ff84450be2))) (q (q (w 0x2de439440898bc2 0x46c4ca82c6821f 0x18dc307810f00fe 0xf240d4814880ff) (w 0x1fa087c5e1141e 0xa3c03fc10f0136 0x16fc2ff80890c8e 0x17c42f083db0c6e)) (q (w 0x79401d84450e7e 0x79401d82cb011a 0x4b44fd4089811a 0x21642d184a7094a) (w 0x1bb436c86e317ea 0x11fc5aa89a70ad2 0x42c2e68227088a 0x14042ff864316d2)))))) (q (q (q (q (q (w 0x178401883db0c6e 0x2a9c2f8877f088a 0xec22280890f06 0x23420a81e50e7e) (w 0x1ebc00e87608077 0xaec39f801d83ce 0xd340968a088113 0x58c49784db01ba)) (q (w 0x230404287b500a6 0x2534280834300e6 0x173430587cf081a 0x24b43d787bd10aa) (w 0x2d541b7873f03ce 0x73c2f0847d08fe 0xec12c80890576 0x58c3da4085811a))) (q (q (w 0x194c46085010a5e 0x1ebc3de88550f9e 0x21421e873f03ce 0xaec15a828f0112) (w 0x44412c808d0076 0x1dc42a40858076 0x79c00e87bd064a 0x11f4147843d0e7e)) (q (w 0x44412c82bb056a 0x214203842d086a 0x1ba200ec08d0076 0xaec2ad8569048e) (w 0x1dc56c874c80ef 0x276c23f8b550f96 0x96400e8111088a 0x20fa00ec08d0076)))) (q (q (q (w 0x15bc0dd840d0dd2 0x101c1b883db0a02 0xaec23e847f16aa 0x169a042c1e70572) (w 0x15bc1ba81bb0dd2 0x79c1ed85010ae6 0x26c5e18af68113 0x140431a85c10472)) (q (w 0x5ac2b78123025a 0x261c40981b70376 0x1b543a981e70bc2 0x43e221843f06ea) (w 0x267c40981bb0add 0x185c136810f025b 0x10fc221824503ce 0x224203848106ea))) (q (q (w 0x9140428443087e 0x1dcc0f382bb0572 0x216088873f082a 0x2d5425d89a70dd1) (w 0xec00e80848113 0x2343b9401d811a 0x24ec0d788988077 0x1d4c12c8767010b)) (q (w 0x43e085873f045e 0x46c2978a51058d 0xde421e87250ca6 0x15ba0a4c48108fa) (w 0x52413f81cf13ea 0x2dbc2fc874b17f2 0x1f74280840707ee 0x1d043a88a8f0ffa))))) (q (q (q (q (w 0x1e0a0a4c5e10e9a 0xb1a0b1c08d11a2 0x14bc2b781cf0e06 0x10f41bc82a70ca6) (w 0x1ff4280847d0902 0x17843058637080e 0x43c0a4816309d2 0x42c3b3808d003a)) (q (w 0x249451e873a82c7 0x46c24f41e58f7a 0x149414f81e5045f 0x19e20f2c3db0a02) (w 0x168c1d184c5029e 0x3c1ec87b90022 0xdb417682f905f6 0x18d4280856f0a5e))) (q (q (w 0x260c06080970c1e 0x277c0818101039e 0x1cec03a811b053e 0x16f40d384b48023) (w 0x14940ff8635010e 0xb7c08d80750022 0xde421e8b6b0e76 0x11f4192836f06ea)) (q (w 0x101c21684350902 0x30c42f885e103ca 0x42c3c381490f7a 0x74046810f02c6) (w 0x148c0a388b28023 0x1cc08d81ab1436 0x1c9416f807583ee 0x111423f887706de)))) (q (q (q (w 0xa1401082871276 0x863a6810b0e82 0xa52042c2590109 0x21e41a8359049e) (w 0x20d459b849d06b1 0xdbc03a87268203 0x11f423f8877080e 0x2143b0893b05be)) (q (w 0xa141438021088a 0x1d62ff86a68043 0x74008810b0041 0xb42010c767011a) (w 0x1114042c47f0f96 0x178411787348207 0x43c03f80b2821f 0x17fc1ac8647051e))) (q (q (w 0x101c1ed86370b7e 0x1cfc01d847d10ee 0x4422285f10bc2 0x254c31b407f8042) (w 0x56c192410f8bc2 0x1fe085807e8293 0x1e0429784ed14f5 0x18341ac8643064a)) (q (w 0x67c29185b50bfe 0x11f420383db0c6e 0x11142f885e10216 0x44010807f0f06) (w 0x1ba2008c01d011a 0x11fc5aa89a70f96 0xaec15a81dd17ae 0x264c39f4021888a)))))))) (q (q (q (q (q (q (q (w 0x44401d82590022 0xdd4096407f8022 0x11f42408443087e 0x624366415b880e) (w 0x15bc0dd829c82c7 0x9b40ad83db0a02 0x264c122849b0c2e 0x1cfc08881e70572)) (q (w 0xec03f8011003a 0x125c53e83f682b7 0x2fe43058ae30c6e 0x17840ad84d51862) (w 0x7603f801d011a 0x111423f83710111 0xec00e873f0222 0x79c46940118022))) (q (q (w 0x46008876c803b 0xee1ac80751485 0x44415d8bfd1701 0xa4c42b8b8080eb) (w 0x19643a888bd03c2 0x4442f883cd0ac2 0x20fc2d7863a80ff 0xaec5c0808984b2)) (q (w 0x4c06e415b8222 0xdd44064013814e 0xaec0ad82590dd2 0x22bc1ec40a78222) (w 0x36c04d8a090072 0x4c5e1813315ee 0xc7c40986a1049a 0x110c088841d16d6)))) (q (q (q (w 0x9340774189887e 0xe6c4e189e681df 0x2d5423f87cb063e 0x285c222810b134e) (w 0x3b4075821e833f 0x258c415871481d7 0x16c5e140ed8256 0xdd420e847a834f)) (q (w 0x79614287528357 0x35c06d80571411 0x261c2f581f79786 0x11f423f840d06e2) (w 0x185c0cf81ab0216 0x6ae02d88b6833f 0x36c04e80570d01 0xc7c2f58bc301ae))) (q (q (w 0x285c0858bd1045f 0x1114221843f0c2e 0xbbc151419f833e 0x1f2c23f424f8a66) (w 0x440cf873e84ff 0x7dc18f419f88e6 0x1c4c4fd859083ef 0xf4c1ea8bc30dba)) (q (w 0x7de2f581f70692 0x2d5423e847f081a 0xa1e08885f109ce 0x196414384450eed) (w 0x4401886170ac2 0xa1e0cf873f08e6 0x17c45aa84e703ed 0xae4374808883ef))))) (q (q (q (q (w 0x7dc0f383711326 0x11f423f8407081a 0x139c018861716aa 0x44411740898222) (w 0x182c044843f0886 0x2f443b940898bc2 0x444143866f0112 0x67c15684730022)) (q (w 0x269c34940898e7e 0x8413f826d0d1a 0x1cfc010c111088a 0x19643d98561033e) (w 0x7de04484730022 0x2f7a117c44504fd 0x1ecc0fb8287888a 0x67c23980110cb2))) (q (q (w 0x103405341f78112 0x10fc0964295880e 0x20341b8829508fa 0xae412c826d04ba) (w 0x178430b81111326 0x44156866f0c16 0x2243d781e708e6 0x7dc20a873f033e)) (q (w 0x15cc19a8be48543 0x10543d782a106ea 0x1cfc0cf808903ee 0x20d40db80868113) (w 0x6ec2a04087966e 0x7de2cf87c90c86 0xf4c1eb803d16e9 0x15c2fb8b4e8543)))) (q (q (q (w 0xf6406b80db013a 0xc7c15ec5eb1786 0xe341c183248597 0xd0e27684ac85a3) (w 0x11f21abc14d0a85 0x4621c3c43f081a 0x124424b87b913e6 0x13dc03f84ad0042)) (q (w 0xb7c3b986590a2e 0x17c42f0847f16aa 0xe1c04484730022 0x2eec5b54119833e) (w 0xb2e2f584430596 0x1304262871d06ad 0xe361d183cf0d02 0xe6e17683d1177d))) (q (q (w 0xe6c26083570989 0xdbc1c682bd0e3a 0x2c8c165841d0902 0x17ac24884970f72) (w 0x303c03f84ad0246 0x17c432c851709ee 0x1dcc2218445070e 0x2240cf811905be)) (q (w 0x4662f084730022 0x36c1ea80391411 0x9340098bc315ee 0x78c41f88131502) (w 0x261c374815b03b2 0x11f42038bd1070e 0x2a020adc47f06e2 0x78c41f881301de)))))) (q (q (q (q (q (w 0x1b0434586e903b2 0x97409640ef97a2 0x79c4c982b904da 0x182c0ad84430e7e) (w 0x4642b08bd10cde 0x442f08617070e 0xab4044849b08e6 0x4660cf8111033e)) (q (w 0x11cc008807f033d 0x3014143802080ff 0x135416f84ad092e 0x4640cf85e100fe) (w 0x11cc00886590ac2 0x2c3a010c0890a2e 0xc9203fc5c90452 0x18ac03f812d874e))) (q (q (w 0x2cc26484ad14fa 0x182c24b85f9100e 0x2fe43378ae305be 0x11cc00885e10042) (w 0x13540cf82ad0112 0x152433a40118232 0x11f41b784070b12 0x205a010c66708fe)) (q (w 0x10344c3407f8cce 0x91a044c47f08fa 0x21dc39441198a62 0x67e3338ab082b7) (w 0x178432c871710fd 0x101c12c836a8453 0x182c56e86591222 0x196444042878a2e)))) (q (q (q (w 0x8a603f8228857b 0x1014072855f0319 0x1f84192842d074e 0x19644f584fd15fe) (w 0x238c49d42cb8c16 0xd5e3ee811b00ce 0x2822051c0ad0145 0x2d541ea8349081a)) (q (w 0x2f3a1a4c47f08fa 0x17c1a48b6b06ee 0x27433c86770d0e 0x199c4674349802a) (w 0x13ec16f831686d7 0x8a6114877286ef 0xd5e3b383570e51 0x36c1d180ad0d09))) (q (q (w 0xf541788a4101ae 0x8a41bc8356871b 0x11fc23e836f080e 0x2822114c0110bc2) (w 0x290406b83a1015a 0x2143bb435796aa 0x91c36140858452 0xe6e04385310d96)) (q (w 0x2d5404283710eee 0x1dc43a9822908fe 0x1a4416540858166 0x443b9865913d6) (w 0xdcc01c83568453 0x11fc1c680db07aa 0x279c02c884e86af 0xbbc054838701ba))))) (q (q (q (q (w 0xe863ec83d286e7 0x209413480a90589 0xe82162c0c50ede 0x19c162837705da) (w 0xdbc2f880110e52 0xe3423f85e1160a 0x440b085e1160a 0x8a604282290c16)) (q (w 0x35c1ea80390691 0x54437942c581b6 0x2242b481d90d5e 0x11fc1b8847d052a) (w 0x8a61148752871b 0x12a21d0c1030eed 0xdca098c8b70262 0x440b083570186))) (q (q (w 0x1c121abc47f16aa 0x7645408b070da2 0x9a405480890ad2 0xf4c1ab847f104a) (w 0x1d21abc5f10fb2 0xe1c0f086e910ae 0x1d61178b550be2 0x20d433782af0075)) (q (w 0x8bc03a856100ee 0x178411483570eca 0x2d5423f82ad08e6 0x1dc4042847d080e) (w 0xa4c2a040858166 0x1aca0f0c82d048e 0xf445e180170e0e 0x1aac05480d701ba)))) (q (q (q (w 0x10fc2218b6b063e 0x2f44114c5f10ba2 0x58415e877306af 0x11143a987770022) (w 0x107411442bd810a 0x8a6042801102c2 0x31404180170d7d 0x3740eb81b3041e)) (q (w 0x2a0410f8b0701ae 0x120441282690152 0xaf400881610452 0x440b0808506ae) (w 0x2160c48a808107 0x1ba45a3883f0b9a 0x101c5e881e303b2 0x110c2f884810fd2))) (q (q (w 0x20c3a94229887e 0x1dca041c0b30ee2 0x33a038c76700e2 0x101c3b980830cb2) (w 0x253c3f140cf88fa 0xbb426342bd8106 0x15a40ec837702a2 0xe3414a86af0ede)) (q (w 0xdbc23e81610112 0x1ca4033847f06e2 0x33c30585e1160a 0xaf43b382c5018a) (w 0x33e2f8801102c2 0x17843b3836b0ee5 0x2220a8c0830022 0x33c0a887770202))))))) (q (q (q (q (q (q (w 0x40403a87768203 0x17fc0534151819e 0xd6441a8247055e 0x544117853100ee) (w 0x11f45aa84070eee 0x1784067810108fe 0x25fc40a8978819f 0x1974142823d0536)) (q (w 0x1ddc03885610ece 0x10f41654071887a 0x101c0c441018022 0xaec0d780ef03c6) (w 0x178412c88551502 0x86400881610be2 0x173421f84430106 0x48c166882882a3))) (q (q (w 0x18ec2808839094a 0x62624985cd0bc2 0x2741a4884f11b5 0x624203848106ea) (w 0x35c06d809b002a 0x124c21f81610be2 0x1c42f08b0502a2 0x33c0088083088a)) (q (w 0xb4c2828a0282a3 0x1acc35486770d86 0x5441e880c50186 0x5842f885cd0926) (w 0x44067843f0886 0x8dc0b984ae82a3 0x26c2db85bb0c5a 0x3c432b8653039a)))) (q (q (q (w 0x8a400980690a5e 0x1b0423a824d0d16 0x78c5e880ef1026 0x6bc0f982ab00e6) (w 0x96442a8a810576 0x10f410c81610c2e 0x2c14394843f0886 0x4fc22280710bc2)) (q (w 0x4043b981510ede 0x44041860b019e 0x1a627d88368027 0x35c1e88bd11419) (w 0x171424882390136 0x1dbc09f801300d2 0x1784080877302a2 0x20c06781610be2))) (q (q (w 0x11143bb860b0022 0x154c3584013819e 0xa2414088551112 0x22bc00f84a480e3) (w 0x2241508bc30b46 0x11fc1b88b55070e 0x1ca4038863b0a02 0xb145d88773160a)) (q (w 0x4c3b885f102c2 0x182c2f080110106 0xaf43b3847d080e 0x6425540738b9a) (w 0x26c06e8685002e 0x30c06285cd00e6 0x1ca4038863b0a02 0xb145d88773160a))))) (q (q (q (q (w 0x20c009877102c2 0x101c30585e10022 0x1c615e876708fa 0x1dbc039c13f100d) (w 0x20c0088071019f 0x82038c0130ee2 0x602078c20509e6 0x19c10185a30592)) (q (w 0x15940ad82a109ea 0x269c20380f10ee6 0x9fc23f847d16aa 0x8f40bd876f0b9a) (w 0x442f885e1050a 0x3c600987710106 0x1ddc07880750ecd 0x223c41f407580e2))) (q (q (w 0x1dc1da82590aca 0x11f45aa840700ea 0x3c43b3822f08fe 0x17c42f080710eee) (w 0x20fc04240718026 0x203420381e303b2 0x5842f885e10902 0x2d0442a82190022)) (q (w 0x1ba42e6860b087a 0x20c5d8877317a2 0x1dc40c187670eee 0x10fc22184450026) (w 0x7c432b407580e2 0x29c147842d086a 0x1d423a80ef1702 0x17e421f8443087a)))) (q (q (q (w 0x20c5d88773160a 0x1d9c3bb860b0bc2 0x111400987710306 0x443b880cf00e2) (w 0x4e08580130106 0x2cc009807f0f81 0xe2c430840e80e3 0x1f6c30e819f138a)) (q (w 0x137426a8617034a 0x1ddc081866709b2 0x4c26e80b30022 0x1c405980130f82) (w 0x1c63b380b30ee2 0x1dba03ac4b916ad 0x136403884d5050e 0x15841d040718026))) (q (q (w 0x13743b9875300e2 0x1c600980b30ee2 0x303a03bc65910bd 0x4403a813f05be) (w 0x8203ac0710026 0x1ddc3b88205088a 0x442f080770ece 0x1d4038801309aa)) (q (w 0x1c45d887708043 0x784150407780ea 0x3141d9871b03ee 0x29bc162847f16aa) (w 0x1ddc11784450be2 0x158403a802100ee 0x2562010c01102c2 0x1c401087c100e6)))))) (q (q (q (q (q (w 0x1dfa008c0130022 0x42009c78109b2 0x7d422740118216 0x26c5cc4021821a) (w 0x16f42f08b530c76 0x1e0c26e878080e3 0x1d60608a6c80e7 0x87c10780c516b1)) (q (w 0x2a411180d703ae 0x37203bc5d104d2 0x2a403b807f94f2 0x48c038407784d2) (w 0x1e0c271877e80e3 0x201c09f80b28107 0x2c544118766810b 0x4401f808d0862))) (q (q (w 0x1dbc1fa8752811b 0x443b686650e7e 0x443b640a78d1e 0x1dbc0028998819f) (w 0x41408681af0e7e 0x10c4598843d162a 0x33c332808d014e 0x10c41828a32811b)) (q (w 0x17840468517019e 0x271c108867e811b 0xaec148861b014f 0x242a077c109056a) (w 0x275c0c481230b7e 0x3c624985cd0bc2 0x86a080c67f107d 0x40e1f784310bc2)))) (q (q (q (w 0x58a073c0e71499 0x21c0a6860903be 0x21e59b83590076 0x200438582591081) (w 0x305a0a8c1e70c16 0xd74247870b1586 0x1b6a0adc4310bc2 0x2040b84173975e)) (q (w 0x6740cd837b0576 0x25d4361899f0dee 0x91c5218ac5065a 0x2002040c53103ce) (w 0x10c42f087b911a6 0xac40a9417b83ce 0x60e4e3883e82a7 0x2f5c37b895706f5))) (q (q (w 0x141c28286e90d86 0x2e4a0c4c56f0ae2 0xe6c30482990496 0x91c28385050db6) (w 0x14c411384d111d6 0x93c24985cd1832 0x2ed40b8419f8be2 0x267c361819b0dee)) (q (w 0x290c2b8832d12ea 0x20920d2c531048e 0x7660f381cd8212 0x14c41d8af10639) (w 0x4ac5728171059a 0x14140b941df87de 0x134447582470a0e 0x17c43b289551486))))) (q (q (q (q (w 0x2734502417383ce 0x27dc3b341e18f06 0x1d5408f87cc83c7 0x7ce405832483e3) (w 0x7de306810f164e 0x10c43c3891b050a 0x2a842b8421b87de 0x21a01dc5310076)) (q (w 0xec0b380d907a2 0x86c29884d111d6 0x178403c81e303e2 0x2fe4218873f0be2) (w 0x7841f783cb0136 0x200a0b3c08d019e 0x1ecc0d28933023e 0x7840b3877f13ee))) (q (q (w 0x10c439f80110c2e 0x59e0468bf9019e 0x19a43c1819f0efd 0x2345fc801102ce) (w 0xc4a0b3c0cf0e7e 0x3c0cfc31d008e 0x2e405d838905b6 0x1e4405876117aa)) (q (w 0x26c21885e10f5e 0x2ad20f0c3ef0796 0xec0ad84a1020a 0x26c0f081e702a2) (w 0x10c400885e10796 0x1904154403b87de 0x1a3400282b9107e 0x24bc33e810901de)))) (q (q (q (w 0x120a8cbf90f5e 0x474243843d0212 0x54449681d10726 0xfbc21887af0f7a) (w 0x13fc0b3803b0cb6 0x33c0468bf90e7e 0x9b45f38850800b 0xaec15c80c304ba)) (q (w 0x3c404d810915ee 0x124c15685f111a6 0x24bc33e81df02e6 0x13fc01d865b0862) (w 0x79c067808d17f2 0x3c639f8167000a 0x1407880810f65 0x13fc0b3803b0cb6))) (q (q (w 0x2345fc80110c2e 0x21a002c0cf0e7e 0x15b41b78485087a 0x39c3c1403b8a62) (w 0x1a6c53383248103 0x148c1f782df1076 0x295c2df85e10c66 0x246c3c340878862)) (q (w 0x140404080870076 0xfbc5fc85e10c66 0xee2188a570b7e 0xf4c19382ef0735) (w 0x121c55f843d064a 0x7a43958393023a 0x19a460c8783034a 0x442f886170076))))))))) (q (q (q (q (q (q (q (q (w 0xb7c41d849b17f2 0x10c452b839907de 0x18cc29181f28077 0xb7c41d85e10103) (w 0x10c452b85bf07de 0x3ba043c0cf000a 0x17ac34680c30202 0x1ef408480e795ee)) (q (w 0x118403d40f197e2 0xc9403dc52f05f6 0x1404291800f0ade 0x7343b288fb0176) (w 0x3c40f381a515e2 0x26c01d80870cb6 0x295c133883b0752 0xfbc002849b05be))) (q (q (w 0x2fe439f80cf0862 0x1604680110c2e 0x1d7c14281f71039 0x19a41e5809b00f2) (w 0x1eb41f784310e96 0x143d2808d15c6 0xb940a9403b8022 0x4ac432817100ae)) (q (w 0x2272043c1e70cfa 0x10c449b85c70486 0x22c441f40f187de 0x4240778af70d1a) (w 0x1d7c078809b17e2 0x79c0bd867d010e 0x1eb42e6803b0f02 0x1ed43a58ae30be2)))) (q (q (q (w 0x4400287a5011a 0x178433480808077 0x16fc1f782df1076 0x1e94218803b14ae) (w 0x1ed2040c011000a 0x2043c0874b03b2 0x1ea043c005011a 0x3c2b7832515e2)) (q (w 0x23ec05d85010a46 0x1e040f380870ebe 0x99c41d83a90102 0xfbc01d82df14ae) (w 0x2b8c3a587b50862 0x4404680050f4a 0xa1416d810e800b 0x2e8c0f9403b91ae))) (q (q (w 0x10c4081839107de 0x206083873080f7 0xfbc33484310075 0x1d9c06f80ce8077) (w 0x2d6c0c88a42810f 0x91c1788b9d1696 0x14c4268824f11d6 0x124c2e685f10ee6)) (q (w 0xe041c58324811b 0x4060848ada81bf 0x1ee067866500f5 0x40e06282f107a9) (w 0x22fa087c3a31665 0x4240e582bb023a 0x1784400877304b2 0x1ec06787770862))))) (q (q (q (q (w 0xa4c0464151810e 0x2bd2046c1610522 0xa6417881890d6e 0x93c268824711d6) (w 0x17c404687730a62 0x1da008c1610022 0x2360b080778212 0x2d40a880110edd)) (q (w 0x46002808700f6 0x170c1d482e90179 0xfbc27d8a5704ce 0x19a42aa41518862) (w 0x295c2e1806882a7 0x2320adc13f00d3 0x504034408d8936 0x8640a8406982d2))) (q (q (w 0x56c3aa4151819e 0x59c0a9806882cf 0x33c21885e102a2 0x42034c0050022) (w 0x1a60348005011a 0x33c218815b0ea5 0x1dc4002801100d2 0xf640fd83d6800b)) (q (w 0x1c7c49b80330732 0x36c04d8015013a 0x461f7810915ee 0x2c4200ac0b30009) (w 0xce2e185b909ea 0x1a631d89730471 0x23638f814910a9 0x2ce2f0859b0ea1)))) (q (q (q (w 0x4240f389691301 0x52615687730486 0xe9c16d808d00d1 0x16e42df85c70b86) (w 0x10c42f08937146a 0x196c0a4406987de 0x10c400280b30eee 0x2fc4073408d819e)) (q (w 0x23439f81090136 0x54002807b00d2 0x8203dc087019e 0x8627a86650722) (w 0x140432a822b0c75 0xcdc2b689d90c1a 0x23b4297836f06fe 0xcc18c84cd0636))) (q (q (w 0x3c180815900c6 0x1a43c180b90176 0x13d41f780210076 0x33c21880050bc2) (w 0x21a201dc07b002a 0x21543bb85f90cb6 0x1a41478aa880d3 0x20043bb406984b2)) (q (w 0xcc38f406980d2 0x82019c3ef126e 0x30402840218862 0x17c4007801100c6) (w 0x18fc00283ef0972 0x2e405d80690042 0x5403d803b0066 0x33c21880050bc2)))))) (q (q (q (q (q (w 0x133418081868023 0x15240788589037e 0x2c541c8810d023e 0x135421884150cca) (w 0x33c00880150042 0x460088959000a 0x3c57883010625 0xfbc527883b0172)) (q (w 0x540a280cf0862 0x13b425680850a4a 0x4424b880705be 0x7b2002c5e1000a) (w 0xfb41ee40118d7a 0xfa41ee401588b6 0x16c41ee4021874a 0xee42583b68067))) (q (q (w 0x14622b8429090d 0x1a628184e50add 0x23f449a827d03f1 0x196c4bd407b928e) (w 0x21e4b48636810b 0x7ac04388250b65 0x1de439683910f22 0x10ac3068031000a)) (q (w 0x236423879c810f 0x22d4059c145001d 0xf7c185830f15aa 0x23439740cf955a) (w 0xe4419d80cf0ef6 0x121408e8105010e 0xa2c07c80e304b2 0x6b4244811f01ca)))) (q (q (q (w 0x183421586370c66 0x2361c8808c819f 0x33c418877b0e5e 0x21c306863704b2) (w 0x122408e8105023e 0x232067c42b090a 0x1dec397875904d2 0x178c20280f907c2)) (q (w 0x21c06785ab0b62 0x1214306811f023a 0x21e2158489020a 0x2bda046c03501b9) (w 0xbdc1ee40cf8156 0x292405e893681cf 0xf6a078c3a507d2 0x2f84322410d8a46))) (q (q (w 0x11641f680e6828b 0x526095887c81cf 0x5461f684591459 0x17f41ee85c309a5) (w 0x22d42e183dc82a7 0x2c920adc5df0966 0x114c04341678bf6 0xce2d5803282d3)) (q (w 0xf9200ac5fb0029 0xc920b8c1511346 0x5ce1f6866902d2 0x5ee313858d0c51) (w 0x6262238537065d 0x6962a8830315d1 0x6b652f89850d69 0x72e2fd845b1805))))) (q (q (q (q (w 0x35c06e80350bb1 0x13c5b941cd9452 0x9d409241d99816 0x77e280817a824b) (w 0xedc01a801912dd 0x78606b80dd0776 0x36c01b80390989 0x171c1ee4037944e)) (q (w 0xc43b440db8b76 0x3443bd41e38ed6 0x1aec389851483d7 0x7c61ba898c83db) (w 0x7ce01880050f15 0x11320fbc46b0a7d 0x116c0b341f98fbe 0x7ee0f3806882cf))) (q (q (w 0x86e30586591221 0xeda113c34f1025 0x10bc47b4229873e 0x8be44a83b68457) (w 0x8de261834f1429 0x1204123c34b03c1 0x2ac20c8bd1114a 0x281c260424b8216)) (q (w 0x102c4ce424d8986 0x99e2e5888c849f 0x47c47f427d882e 0x8be055822e84ff) (w 0x10a424442878b96 0x109444a88e68513 0xa561c988cc8517 0xa8605080af0cfd)))) (q (q (q (w 0x93637686e30499 0x1d6a154c5e90781 0x86405e42ab8a06 0xac62d08b4c855f) (w 0x9dc05482bd960e 0x9e40bc8812858b 0x2384213841304ca 0xb2622c8a9c82f3)) (q (w 0x2912165c4531539 0xa9414642d38bd2 0x21a146c2530316 0x2c4c42942a58cb6) (w 0x181c13c862285cb 0x2da40bc42f18d76 0x5e6281860110ce 0xade2498be7056d))) (q (q (w 0xc0e2498be713f9 0x1202182c8b912c5 0xb7c544430b8836 0x1b6416b430f950e) (w 0xd941b483de85af 0xd262f489a48677 0x252a1abc277043d 0x65415d435d885e)) (q (w 0x2a41ab436b833a 0xd221b9c12306af 0x142c0bd43498752 0xbf45a2437784f2) (w 0xea405c83c4870f 0x64410f438d8bd2 0x197c500439b8326 0x105c09384808743))))))) (q (q (q (q (q (q (w 0xed629089d08767 0x9321e4c0fb0919 0xc1a126c97113e6 0x2405e4307936e) (w 0x7a60f48b7a817b 0x30ba1e5c5191849 0x10e21e7c3390852 0x198453f43d38672)) (q (w 0xd6c25b863c87b7 0x1094143435b86be 0xc921f4c271050f 0x2dba1fac46708da) (w 0x2d7a207c5fb151e 0x103a20ac65d0bf6 0xbb4260440f8cba 0x10761cc85a307ba))) (q (q (w 0x125c27681c7099d 0x15642ae85fd05fa 0xe4e1c98a9a838f 0x932042c45b0109) (w 0x17ec4f7424d9352 0xc9221ac54b08d6 0x10f45e5444d885e 0xd76335835c889f)) (q (w 0x101205ec00d0179 0x1012017c3c1005e 0x2c2c06a44618b5a 0x12460c982b881ab) (w 0x72224ec5cb172d 0x198450f449f8c22 0x129632c89ea8943 0x2142226c4290899)))) (q (q (q (w 0x17bc24986b7006e 0x94c0d081c08953 0x7062e9824e8343 0x1852127c3af0801) (w 0x179c5234253875e 0x2cc450800e875f 0x100613b87848167 0xf1a255c8bb0f09)) (q (w 0xc7225bc3a7017a 0x204a25dc2db0716 0xad431481b3065a 0x131652f89850576) (w 0x47c14286690d45 0x134e0548b0c899f 0x13962f583970cf1 0x141652581bb0fe1))) (q (q (w 0xa92283c5e91031 0x177c26442a588aa 0x13262178a5a88ab 0x2f12290c3ef0ff1) (w 0xeac16545238bae 0xa5608e82948597 0xd6a1c3c3ed070d 0x17545c7435b88d6)) (q (w 0x14ce333861c8a53 0x1ea092c5d70249 0x27c0ba407b8cd6 0xc162e9830482eb) (w 0x5e220ec5990839 0x176c098417989c6 0xde26c80368263 0xe82254c4d90951))))) (q (q (q (q (w 0x13743db45418722 0x152601887748a87 0x15222a1c5430f75 0x174269454995f2) (w 0xf2e16e83ca8a9f 0x154e32f86111359 0x16f443981bf0995 0x172c17841bf8bf2)) (q (w 0x129a178c31f0c02 0x175c54841918322 0x13b417184b2894f 0x125c27687ec85c7) (w 0xfec0fc44cb8bfa 0xd3c1a88ac88aab 0xd341a58ac886a3 0x6dc0dd84c6869b))) (q (q (w 0xa2622b82888aaf 0x295a22bc4df1255 0x1ce22acc3a70852 0xca44a1455b822a) (w 0x184423486508abf 0x1596094868088d3 0xaa2b4c6611401 0x69c06e40e381c6)) (q (w 0x261c18541a781ae 0x2f04221843f063e 0xe441f6827e8617 0x1114282456d8cd6) (w 0x163632f8b308ae7 0x19322c8c6c112d5 0x17b40bc459988de 0x3de08b80f68b37)))) (q (q (q (w 0xf0a2d3c5f51439 0x9441b42e785ce 0x19ca2d7c5c31512 0x79c46a45b18ba6) (w 0x16ee30586708b67 0x107c13884c50901 0x11ec19686208b83 0xe54037447b8836)) (q (w 0x4442e0406f8412 0x17060558b0c8413 0x161a24fc323093d 0x152c1c286530342) (w 0x10ac219832508be 0x182c1f885171222 0xfc644987528343 0x2312215c3311109))) (q (q (w 0xb24192443388ba 0x13ac1d742c98596 0x7fc16342cb892e 0xfe41ac41ff8506) (w 0xb9e21782e6875f 0xfe63cf85490f25 0xd5a22fc465093d 0x2ab400744eb8256)) (q (w 0xc1620383048b0f 0xf0a2e4c3331431 0x176e203861f12a2 0xf922fbc42f1011) (w 0xbec18946098192 0x122e04e848a8c1f 0x101c074810b1159 0x73637d81cc8c2b)))))) (q (q (q (q (q (w 0x266c3f189770461 0x107c1584285850a 0x2f2a158c4a704ee 0x83c5bf461b888a) (w 0xbf427f831c8c3b 0x10bc1738b6d0046 0xb9e17083ed0712 0x1f4227fc2770939)) (q (w 0x2c443e461f86e6 0x1e842a487948c47 0x14041668acc8c4f 0x17de1f785f68c53) (w 0x18ae3cd85490f1d 0x87a316c50109fd 0x9d424e86358336 0x18f6011800e8c6f))) (q (q (w 0x3620f9c1f30f2d 0x10640e64641818e 0x1a34575858e839b 0x94e12983248b1f) (w 0x27e111809f16c9 0x176a321c5a11455 0x4ac4b687090136 0x191e13786ba8bb7)) (q (w 0x2082321c6430445 0x69c1854305860a 0x1e00387528cab 0x11da337c43f0d9d) (w 0xc6a23bc5030ba6 0xcde18c84cd066e 0x5ea022c045124d 0x105c28187ff11de)))) (q (q (q (w 0x19d657880268ce7 0x12e021804b066d 0x1dea19bc2710ef5 0x213233bc7790062) (w 0x181a340c55108d6 0x42c0e645378a6e 0x1a165108324839b 0x5ba10bc21704a5)) (q (w 0xf2419d42538ad6 0x116c042816706b6 0xc841af88f082cf 0x72624f81c90c9a) (w 0xc863b9890d0e51 0xf1219dc5fb093d 0x183421685e1005e 0x126024830886b7))) (q (q (w 0xf260a182830465 0x121a24fc9b507bd 0x15ae2ac83ef15e2 0x193a2a0c4f10a81) (w 0x132306c54d1572 0x8543a9404d88de 0x14e43eb8570842b 0x834105809e8d0f)) (q (w 0x180446385d104c6 0x12fe25f8858813f 0x75a345c19b1485 0x5fa0ebc1090152) (w 0x1d4a0bfc17d045a 0x8cc3a941398272 0x8d611a87528467 0x1d4a141c2830ea5))))) (q (q (q (q (w 0x8c43a942398472 0x2e605c87528463 0x1d4a05dc0bb0ea5 0x178c3a9422d845a) (w 0x17a62f487528bc7 0x1d4a2f3c5e70ea5 0x4f43a9423d847a 0xa061408752827b)) (q (w 0x1d4a09fc13f0ea5 0x86412041438286 0x8fe10c823e8483 0x1d4a0a3c219028d) (w 0x21543a9468f8da6 0x1a4e48c87528d23 0x1d4a34dc7ef0ea5 0x9243a946a38dfa))) (q (q (w 0x1a9e3f187528493 0x1d4a354ca390ea5 0x1c043a946af9322 0x61e0c387528d63) (w 0x1d4a359cb610ea5 0x86460642138426 0x1af657687528d6f 0x2a5203dc07b0ea5)) (q (w 0x86407846bf8432 0xe361c6875281e3 0x1d4a154c2a90ea5 0x141c3a943498692) (w 0xb4e16987528a0f 0x1d4a267c4cf0ea5 0x86425b40b38166 0x2f610c80bc896f)))) (q (q (q (w 0x1d4a2d7c2190b5d 0x86418741ff83fe 0xb2e16587528433 0x1d4a142c2850ea5) (w 0xf243a9430f8ce6 0x5fe0bf87528793 0xb5616a88331641 0x6600c80171135)) (q (w 0xb8a120c1610481 0x13b435b82e3892e 0x7e2339cabd092e 0x1804322823b06aa) (w 0x2dc44f821e8d6f 0x1b262d184c28d83 0x2ef412287d7178d 0x201424e8b690ade))) (q (q (w 0x172c2f6832b0fe2 0x16ec32946cb8c02 0x59a2ddc5f90cae 0x59e0e5865b07da) (w 0x4a629a812912f9 0x298457882210675 0x2a1a19dc45b091a 0x11c0c380b30b86)) (q (w 0x2ce1a48313063a 0x191a2cac59517c1 0x243c32b464784be 0x29f42a884f502a6) (w 0xf742e185bf07be 0x190a0a9c2fd0bfa 0x23a457846438bae 0x1dc232bc3ed16da)))))))) (q (q (q (q (q (q (w 0x24c2c346cd8442 0xbdc5b685ab078a 0xfb41f2837f01ce 0x1b3419242f7874a) (w 0x10c00742f785ee 0xbf432b8093062a 0x14842d587710d5a 0xbdc1c482db0bee)) (q (w 0xf8a17bc3a507da 0x57a1bfc2ff137e 0x47c0c581a3047e 0xb9c1a28ba50a4e) (w 0x2394049800f0052 0x17dc55182f70972 0x14842d5837f0552 0xfb41c482db074a))) (q (q (w 0x17bc1d7877682bf 0x10ca0c5c4b9016a 0xe9429085ab02be 0xc742bd834482bf) (w 0x231435f80230052 0x57c154845d0992 0xb6c1d285210b56 0xa62fb83ed0712)) (q (w 0x3e453284610649 0xfb407388c50d7e 0xc9207cc029074a 0x299435f83e5005e) (w 0xe941f685ab0b6a 0xa8c3b7402f8052 0x1dba0afc8a90a5e 0x1dcc3ba877702f2)))) (q (q (q (w 0x3f42f780b502be 0xc941c885ad080a 0x1afc24380f114ca 0x231407c82ed0126) (w 0xfb401780e70042 0xbdc25c88e5074a 0x3c6556843d0052 0x3c4357838d001d)) (q (w 0x2b52078c3ed155a 0xf941928453005e 0xfb4006838d0126 0x2994007400d8052) (w 0x2ab41d283ed0b56 0x2ab4358402f801a 0x5e622e8021074a 0x2d40af818b0ee5))) (q (q (w 0x10141c880fd0bde 0x299419284870b5a 0xbb40bc82af01f2 0xbc07388c50042) (w 0xfb4078800d08ba 0xbdc25c88e5074a 0x1c641e1400d8052 0x341e285ab0592)) (q (w 0x861f68029074a 0x114c56a80970809 0x16b40738021064a 0xa400683c50b56) (w 0xc92006c3a507da 0x3421784290c12 0xc545a4863c8043 0xb842c34029877e))))) (q (q (q (q (w 0x11640198029078e 0xfb41928af104f6 0x342178429074a 0x197c54d400d8042) (w 0xa621388668043 0x1932017c1950321 0x25e2fd861108ca 0x78a05ac1e50a65)) (q (w 0x3e61e680f1800a 0x1da407ec00d0ed5 0x1dd20bcc76d02bf 0x5e60bc80f981f2) (w 0x54447c80870649 0x208c22e808787da 0xec43b681e30cd2 0xa4c3b381790eea))) (q (q (w 0x5e62f6851282a3 0xea079c47901e5 0x14645bb403b8bba 0x3cc240418b85ba) (w 0x64636b881281e7 0x78e27d813f0961 0x282a03dc11f00f5 0xe0c0c242c9881a)) (q (w 0x12040828048830b 0xb6e26987388093 0xb6a173c4d30e61 0x10b417380530562) (w 0xe441ca8381064a 0xc6418980530672 0xc9216dc4f705be 0x2b2c16f8aa31076)))) (q (q (q (w 0xb7c054884285cf 0x7ca17bc40709ee 0xdcc40343138862 0xb6c3d486f10612) (w 0x3fa189c2f70626 0xd942c483458906 0xc940bb836306ce 0xabc35f8147012a)) (q (w 0x12b454380250352 0x17942db85b9116a 0x15641c884f705be 0x308a0a3c80f085e) (w 0x22442464177892e 0x26c0298391068a 0x3c55d80950126 0x5dc18483671462))) (q (q (w 0x203c2ac842f028e 0x2a1a04ac2db0626 0xb7c03280230b5e 0xc4c4078095028f) (w 0x18b4256409589ee 0x3d43e985b70f56 0x341d282df0bca 0xffc30f843882ef)) (q (w 0x13dc0a386bf02ee 0x3417387a91602 0x5da0a3c2f7012a 0x1eaa049cb010126) (w 0x15dc2be809709fe 0x3c01684b10a02 0xc741e983ff0126 0x3417387a9028e)))))) (q (q (q (q (q (w 0xb7c17b80951602 0x203c21c402d89ee 0x8642e180630316 0x2f425b8a87104e) (w 0xb7c2f2802d0012 0xba4157400989ee 0xf041e185c30752 0x13dc16f85e50012)) (q (w 0xc941c0860e8013 0x241a4800e805b 0xe2c0cf409385be 0x170c124402d805a) (w 0xb404940958d7a 0x13dc004809505be 0x1cc45ee8746805b 0xc8c1b780490127))) (q (q (w 0x101c543809b0ab2 0x125c0cf83950806 0x25400785b7153a 0xaa41ff834909ee) (w 0xb41d382df0012 0x78c2bf817e8093 0x67c023804f0092 0x2a1c1a48095001e)) (q (w 0x13dc004802d074e 0x41407f404785be 0xffc201809b01ba 0x14c1d38a870552) (w 0x11c18c80410086 0x13dc04a802d001e 0x10616f80090692 0x20dc09f8a690125)))) (q (q (q (w 0x67c1b783950082 0x2a1c154809b080e 0xb42ac83a7001e 0xb7c0048349012a) (w 0x2ad43a7400989ee 0x26c1588739005b 0x42c20383a7161e 0xc941b7839514d2)) (q (w 0xb2020c3810716 0xb4c04d8b3f083e 0x101c085804101be 0xe541b782df14d2) (w 0x4544e08b0e805b 0x1cbc2e1805d085a 0x142568745064a 0xb7c2f2802d0a2e))) (q (q (w 0xe5400483eb09ee 0x307a016c3810716 0x198432986490aee 0x11e1b78b088083) (w 0x156c00281150e5d 0x78c03884ac8093 0xb7c2f28517181e 0x15f40f1404f89ee)) (q (w 0x1e140c6807714e6 0x1f9c202804101ca 0xc9422287bf0c22 0x101c21e804f0f3e) (w 0x179424d848108fe 0xe041c5836f09ee 0xb7c0168c3302c2 0xfac1ca80470092))))) (q (q (q (q (w 0xe04096876d0012 0xb600483ef0716 0xdb4309807d0319 0x1db2020c54b08e2) (w 0x12c2023c00907de 0x2182024c51b0286 0x196456e858106d2 0xb7c28b84a5182a)) (q (w 0x77c258404f89ee 0x14158877480e3 0x2402383eb0ed6 0x1dac159877680ef) (w 0x24203804707d6 0x24e2e5862080fb 0x8e411a813f0485 0x10fc10984c504b2))) (q (q (w 0x11f4240843d0886 0x172c3b381170fce 0x95c0728438812b 0x16dc0c683f10316) (w 0x19241098aff0b6a 0x12400483ef0bca 0x113c33082df09ee 0x13c3ba8095054e)) (q (w 0xef41f5876b005a 0x17940048047080e 0xb7c27b80770092 0x15e4161404f80fa) (w 0x22d41f884ad045a 0x19243298aff0b6e 0x1ddc3b38661054e 0x110c21f84450412)))) (q (q (w 0x172c2f28bcb087a 0x1de00287750092 0x1ddc0b684bf09ad 0xc5c02084e100a6) (w 0x151c17d873f0ee2 0x4b40078123027e 0x1af42dc83990752 0x2d4c58788370316)) (q (w 0xb7c2f2804900ee 0x1dd4027802d09ee 0x241f5876b000a 0x143ba82b1008e) (w 0x11c00483eb0ed6 0x13 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(3,1026874047126208553),(4,16175112405),(5,1040455223477985427),(6,15101255893),(8,33852062992223840661471248),(9,1035953271506542656),(10,1148541614467727558),(12,4280027460207342854149),(13,468400752277233669),(14,103911432658985),(16,9408924968811622957201),(19,1044953874766020741),(20,69827377856589),(21,623995532539951399431013286036),(23,4280113054993776779309),(24,16979255381),(25,1103503968993730758),(27,4353895527688987475975),(29,414377898989232148),(31,1157564208629153856),(34,74357498236005668710121607),(36,8892375604548789968948),(37,70126220915314025257164935),(38,9445881518900375117996),(40,8302021240249244057760),(52,4612194985665198686249),(53,53332622876737),(54,9408979023553701355727),(55,1085473623806976135),(56,70126147029229946415054908),(57,1080990367291875392),(58,10134233141),(60,633901772789241148365995319316),(61,1085491218207932468),(63,270245116848013317),(64,123154966773793),(65,1080989267780247616),(66,77078356133924276428005582),(67,9445872500154973216928),(68,1837530776884461600),(69,9076838537839242789014),(70,17593729712135),(73,68727664902236),(75,1153061708313092311),(76,968371786755506323),(79,38388006967722100727808006),(81,224853684822022),(83,1824005679988391940),(89,70126147119328882568233012),(90,1139543212245393460),(92,117107988783156),(93,117107988668468),(103,5704785942),(104,6980034645),(106,609133602644441523640219107336),(109,999917878962077875),(112,522450546083667988),(113,5111771402567208063650114160459923),(115,1108009217821393103),(116,122060287959175),(117,51130847756321),(118,257522056647699677509469937670),(119,38386604799000265638330372),(120,16980295767),(121,29319956421402261364883476),(122,1108007568553975958),(123,563003285440168001),(124,1015895),(126,15101239382),(128,4362584117),(129,56631157776391),(134,9445872502353862172860),(135,64877494984723),(137,35736879530001),(140,572019281995980887),(146,562979093835259945),(147,68725181653069),(148,10779834708993706439414797338658168811693629808658),(152,3837377684773577949189),(156,95119098552372),(158,92919806599220),(159,125905424130100),(162,38387748699819012279222310),(164,3726656680787848798228),(168,572025328839942191),(169,9408879931166081867983),(170,8560302678877800636552),(173,5132024103121295533908185363021988),(175,15100198996),(177,175375997321260),(179,9408979020254428274903),(180,9445872500154771898583),(184,1153045214095073300),(185,9335065929424517562561),(186,63775231475731),(188,572024230469156911),(189,68726725247036),(193,292767513970909190),(194,7969925792727263412359),(195,117107988676660),(196,572019281593229374),(197,1099010815599329485),(200,21103969179240354029371297008611328032),(204,74357830281905344559308966),(208,9445881522748665929953),(210,9408884439714182652111),(211,1842020079102066708),(213,29139809861637),(214,119688268350334854356123680),(222,33853944789827131770781740),(223,77078282337941882249027756),(224,563009333828001883),(227,9372026984762030350542),(228,348491517981192895277601423239033053184212),(229,1148557008301646014),(230,55531847458836),(233,1004420927289540672),(235,4362510381),(236,1148550411634647175),(240,35062243352582663004487700),(242,139101174472756),(244,508963935249285137),(245,963875880353570880),(246,37480722248663321169739820),(247,33852284393686771224117264),(248,4169459613798752854093),(249,139103255052384),(251,140202699579596),(252,3542202753600629358668),(253,4612194985665198825513),(255,77378373754327766762922036),(259,454892702778335252),(260,4612208489316517265473),(261,572025879736918076),(264,47830903455763),(266,12013690932),(267,74357940935334443680751763),(269,1148557009375502524),(271,32988905898004),(272,127008694296791),(275,28715308972093318854197292),(276,522468140014272531),(277,9445746394417000456352),(279,563013731270434876),(280,846777896022474804),(281,9002857885867223318580),(282,9002857885867223187508),(283,314472437348917348592530284582),(284,9002857882567748780084),(285,572025880072405054),(286,106115288604724),(287,12886417461),(288,12415574057),(291,287230804497007831285701541908),(293,63779258507349),(294,172883050800959230405672953961632867459104),(295,74357940935342691024519315),(296,35667481111223211684913193),(297,34156176262740237086933000),(298,1035953273654026336),(301,9408979022453518639324),(307,563009333223923732),(313,29140078370836),(317,119861197504711),(318,563009333559468052),(319,9445746394417134698689),(320,139100906020916),(321,106115557072948),(322,5172640920344384821100238538440756),(323,8389304380),(324,9445746396066469290144),(325,68725181480980),(326,1148556456263917743),(330,123709823836305),(332,572022031244574779),(333,12953575550),(334,567488191557648428),(335,12953575596),(336,222656809050118),(337,4353927054535982620742),(338,1148557008301678808),(341,4612194980714175078420),(344,8389402677),(347,292185285143143903719422550048),(350,563000534983155732),(354,8389361717),(356,3579087227949844643884),(357,1085494519158644788),(359,53332018872340),(360,14631444625),(362,4280099535395781509125),(363,1787975236655292420),(364,1319609671501783044),(369,1099005318040682629),(370,623995533130310267332200112324),(373,125359158239381),(376,314474553079719074496963362862),(385,35667149065325183559393312),(386,534854476883333206077973372969),(387,1040453574210543748),(389,15053106176229332672544),(391,3732329835106637126115377539620916),(399,224306412503116),(400,131951059542076),(405,37783433390990833404936269),(407,69826371108926),(411,963875881762865213),(413,9445881507353825304736),(417,9003074084491283415236),(422,69827377635407),(424,69827377619015),(425,38387453479846891496267846),(427,8389042212),(428,572024230469492830),(429,76472749431401102286930054),(430,72846082639509208333557920),(432,4169459613796068098093),(437,59927746158624),(443,68727060791341),(446,33854018585804027250196524),(451,1085494518890553540),(457,1153061707440652433),(459,47831507533831),(461,29140346839060),(464,77077913376038260135559344),(473,563003285440143392),(474,9445818460806594298029),(477,50583239688212),(484,73752924474574033730773044),(485,1099010815733571789),(487,123709890928849),(490,51682885550102),(493,9408965510005369061569),(495,999917878962077846),(498,123709488226454),(500,8389304385),(504,106115557081140),(506,14967038156),(507,139103053717710),(508,138552828133500),(509,522469789684899860),(510,563003286044188704),(512,1135012663509098549),(516,9408979022453518598337),(519,9408979014206107541697),(522,77078356178959722744570049),(526,609133602681357481412095959123),(533,563017031415865413),(538,1148557009375387855),(550,123709890928846),(551,14966300769),(552,116006262112341),(554,1139538264443338957),(555,4685981960860659482665),(559,77380661402831324217827543),(564,1153061708849963198),(571,4612194982366664163396),(573,4612235521360111845453),(581,29319956398883712733855748),(584,292768064733552672),(586,4686022498752313917487),(590,69827377856572),(591,8191327264457341583492),(592,9408924972110560370878),(595,8389042226),(596,255046175609776619139333505028),(597,1135012664918409269),(600,1062977070777794724),(605,8892375597403105501320),(606,288265014660677676),(612,1153045214564884685),(613,127008962699430),(614,1071984270166769830),(615,1139534413736378420),(616,572019281996062790),(619,572025879535558743),(621,4280131070491999150116),(626,1787976883573620754),(629,68726255165481),(639,69827377856565),(642,4686036009553142407215),(643,959370087072161844),(649,4686022498755535159343),(657,68726724976693),(660,68726725238869),(662,77078319244940828349309135),(666,34156250045217882449068076),(667,314474553079813667132507897902),(671,1148540514956067020),(672,1148550411634614448),(673,1135039062928752745),(676,712789),(679,3557105681),(681,1148550411634614491),(682,287231106839147705184037732372),(683,4353900032386247680047),(684,125909182669013),(687,3689754183243829649412),(690,15089675365617135403014),(692,77077913376038258994585776),(693,8449622217735689380000),(694,132506252402881),(697,4686036009553343733807),(705,3689713644246086500356),(710,9408924968812025708757),(711,14905541204447678767136),(712,3320792278522472734724),(713,1153060608666992819),(714,554003234286264358),(715,572025876515348512),(716,9445881521099734106327),(717,69827377897573),(723,572025877991931983),(724,4685981960860726591535),(728,563017030409134125),(729,68727060570153),(733,631421964366411451708906930366),(736,5704392712),(740,4132561619850535206916),(748,30528771529027799841030148),(749,4381527874628413211676686955225129),(753,16980549684),(755,16443547700),(756,16443416628),(757,2751725573),(770,563003285440184340),(771,37783101318059662709833774),(774,633902378359595188228338614447),(777,1148553160883421371),(778,995414279334191201),(780,5922750836580503042458089861316612),(781,69827377766487),(782,36876591452319023966363667),(785,50583239565348),(787,139652339761278),(788,1044961014946766885),(789,126458200227942),(794,490925348289355796),(795,572025875709927444),(796,563000536661114948),(800,10256777025546788864006),(801,4612172442925298786324),(803,1842040971433844782),(805,1148550411634352305),(809,1153061708313116862),(810,37783101264014815430705172),(823,531478088451285014),(825,76473561142190686720000053),(826,8560302679978654875781),(827,1139528367697559616),(828,218254266122244),(829,4612100396326712680468),(830,468429889805295621),(831,222652312633348),(832,77380661434359820211380431),(833,468429892288651341),(834,9408812373322709434566),(835,38387896309805346844180527),(836,3350793),(837,4685981958108189401125),(838,571992889958408224),(839,9445872477611964604468),(840,139100905914420),(841,1022420481855488052),(842,3186967),(843,387322213545590788),(844,3350807),(845,134698496589876),(846,7969952820926124441736),(847,3219749),(848,3252517),(849,1148557009375387700),(850,3350821),(851,1148557007965921332),(852,77078356160951919358443572),(853,3252519),(854,127008023158934),(855,118211795263540),(856,8117526774614909304884),(857,55616048501530842670792756),(858,217707194990636),(859,314474553264213543429564104766),(860,222105241501740),(861,224854020571180),(862,1044961022799028276),(864,46733271146501),(865,216060075294796),(866,563013731203326020),(867,35737148137504),(868,4353927054535982473254),(869,4686036006805437251688),(875,4686022498754461556768),(879,1148550411634450625),(882,3318087),(885,224307217989731),(886,217709342736460),(887,127008492937429),(889,60480052568102),(890,9445872508951535780027),(892,1148550409084174481),(895,46731995906053),(900,3984965149811403989012),(904,1643868844672458756),(912,287220224957064504800886964228),(913,287220224957064504802296365062),(923,77380144848956864553672879),(939,1148557008704381135),(945,727940178934488086356751859717),(966,1139531666433941652),(984,68725987065921),(992,16108011625),(993,46732801212438),(994,123710025187532),(995,633902378211985201893505482950),(1002,572025879938170940),(1003,572024230804594735),(1010,1148541614803321025),(1011,17114325164),(1012,508967237945262128),(1016,572025880072536158),(1018,118210855846020),(1019,6510256196),(1021,572025880072536126),(1026,69827377872958),(1030,42041906573270440252408935167459459104),(1033,3320765255823988736044),(1037,2515298598248603998723620597235756),(1041,12953329760),(1046,572022030372397118),(1047,1139543212849668321),(1050,572019281996005438),(1053,1139531116745236676),(1054,8892199939422498898056),(1055,222105711386670),(1058,995399429887311988),(1060,139103322218702),(1069,1031449124270817376),(1070,76473634987712128386293907),(1073,3837377660034230853670),(1075,69827377856604),(1077,53332018872373),(1078,131956697178221),(1079,633898146676441616215547707565),(1080,9445818464106941382829),(1081,140204578291884),(1082,4612235521361185349677),(1085,4949482416688577839808586030219349),(1086,414377898519330836),(1089,10133700628),(1091,81919790981188),(1093,563000536660975669),(1099,563000536661000252),(1101,4280027468455894876180),(1106,53332622876704),(1109,1148553160883396798),(1117,8389304373),(1121,53332153114677),(1123,563017031214342189),(1124,4649007398023202455628),(1125,9445746397715198877729),(1130,8389140528),(1132,4612194980714644938793),(1134,9445818464106941358256),(1135,495453140528324615),(1138,125908847091925),(1141,4353927054535982620710),(1145,38387490413869084560539692),(1146,33853944789819433645621292),(1153,4612194982366663966756),(1155,69827377725500),(1156,69827377741886),(1160,9445872513900143747260),(1161,9445872508951536099516),(1162,140202699505868),(1163,572025879736934494),(1166,77380587521266241387331744),(1167,9408852906269715513494),(1168,1824027674583752780),(1169,131956697014313),(1172,9408852906269715611798),(1176,522470889196527684),(1180,1148541614467588280),(1182,16911966269),(1183,77380661402831873436532908),(1184,1135033556780195901),(1185,3689754181594427990020),(1186,9445881516150925017260),(1196,16107995241),(1198,16913301621),(1200,382843355748802580),(1203,138544975421525),(1206,4612172464368527310884),(1208,508960089911697440),(1214,19608344260406572436115033634510094340),(1219,1837530776884428881),(1221,68727262117947),(1223,9408965508355497582782),(1225,508942496047636512),(1227,121503820193874),(1229,9408979022453853921468),(1231,37480722248671019093557292),(1232,563013732343971891),(1235,69825498669088),(1237,1153061709319692478),(1239,77380661434362020106969276),(1244,9408979020803647135934),(1245,140204712845505),(1246,4612172464368527114300),(1248,9999482888),(1251,27179261958),(1252,3099395315889243996164),(1257,3542180230654153293840),(1262,14967038078),(1264,563013731270139949),(1265,563007134804615245),(1267,4132476041012858945552),(1268,3099395315889445421062),(1270,631425591586592153365460287678),(1273,35667149065323536439697440),(1276,8389304402),(1279,1135029716073300092),(1281,4280131071041889673284),(1288,1148538315932745878),(1291,1157494381789184064),(1297,130857387729111),(1298,1148550411634622679),(1300,55531511914501),(1301,563017030878896181),(1303,1153045214162182304),(1307,9445872513900143747292),(1309,1148557008704118973),(1311,62128917282833),(1317,572025878461734974),(1321,1076457625304793192),(1322,572019281391935567),(1323,1031448024491663570),(1324,126459138875433),(1326,9445818463007429894320),(1327,4612208486566060204064),(1329,4612194980714980483113),(1333,3557031958),(1334,6509994006),(1336,572010484829167681),(1337,9445881516150320775343),(1338,1085491219885859022),(1339,9445818456959444811991),(1342,1148545463832297679),(1343,9445881521099398504670),(1345,1071984270166999255),(1346,9445881516150522241214),(1353,1062977070777933988),(1355,9002984002601856114836),(1356,53332018733109),(1358,9076798002144061571207),(1359,9335137996365948010660),(1361,139102651064525),(1362,118761685901447),(1365,8389140542),(1367,572025879736934462),(1370,22542136016913),(1376,1153061706366836926),(1378,4169459613797343305769),(1379,9445881516150992003248),(1380,69827377872990),(1387,1108005919353659542),(1394,463926291520200745),(1399,563003285440069692),(1400,15101280465),(1403,4362256404),(1405,1139543212245655728),(1406,1148550411634647255),(1408,125908511531156),(1412,8389402704),(1420,348491185633614272747026863485177120096416),(1421,53330676514864),(1423,9445881518899099844731),(1424,454892702778163205),(1425,468430988847120391),(1427,1153060606586691772),(1429,64877025083411),(1430,3837377684775725506565),(1434,572024229798355023),(1436,309515236103133249538357248004),(1438,2080887),(1441,508963937866604583),(1448,38386900045993434027507756),(1451,15436906601),(1453,2140029502325107515398),(1461,1783478785128718412),(1464,572025878663061566),(1465,1148550411634647206),(1468,53329065574417),(1470,9445881521099398504638),(1472,53330676531248),(1473,4362584112),(1475,4280113054993776877613),(1476,31131795439656287464644612),(1478,12818817089),(1482,563003285440045109),(1488,563013729055580196),(1495,572022031244599355),(1497,8302034753247283642528),(1500,3837206520499544596488),(1509,8389402718),(1512,62128917159968),(1515,1819524072808636460),(1517,5922721126019523290836145675747332),(1522,53332488618049),(1523,4353900032388126728239),(1525,103910358917182),(1528,47831507435527),(1529,3837242549296160636935),(1531,508963938873499696),(1533,563013732344012859),(1535,468412297619251205),(1541,1148550411634647238),(1544,287232315396014388202356916228),(1557,69827377356839),(1558,68726725189692),(1564,30225949706237499448532996),(1568,17593662578695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb631787370d21 0x3a020c0610309 0x11e58086af0172 0x13e272809d034d) (w 0x1860d383970145 0x1de0b28b890449 0x163203ec65f1509 0x165c0c8409588c6)) (q (w 0xaec20d840b032a 0x1f545158117092a 0x172c2f6860104d6 0x8241a587b0813b) (w 0x107c31286030902 0x37e5788484817b 0x12bc16681231135 0x402072c0b1095a))) (q (q (w 0x2d0c2ca40ff851e 0x40629885f30d0e 0x165208ac4910569 0x4b62f987d70362) (w 0x3a0a1c66514ed 0xca40f0414781d2 0x221c11c41658776 0x17cc298824c82db)) (q (w 0x2de05b82d482ef 0x116c32d82a501bd 0x30406740df87da 0x2bc413f40cf87be) (w 0x5a633483ed02d2 0x21e22e8669010d 0x1e8401880050f29 0xafc593416982d2)))) (q (q (q (w 0x13c41c3851d14ba 0x19fc2c7417f8cd2 0xa4c5a841858356 0x2abc48b832b175e) (w 0x64630088750a62 0xd3429d844b06a5 0x67e4b38768832b 0x24a0d3c4190ed1)) (q (w 0x1daa0d8c6390b3e 0x78e3b481df8a92 0x17a00ac2fd0029 0xc92104c0c70006) (w 0x1aa414242138316 0x60439f42198bc6 0x1a9c1a0899a8303 0x1cfa116c5e303ca))) (q (q (w 0x13a4068413f827e 0x93626e80d08493 0xf6a12bc83d0e7d 0x9fe23581a50b7a) (w 0x23742b48ac10649 0xa9c32786110c96 0x13c433085450bf2 0xa661228298854b)) (q (w 0xaa630585fb0b31 0xe94551835b04f5 0x24f419042af85fe 0xd541be42b38ece) (w 0x75c0d98720857f 0x35c15d8035056a 0x2a413485d101ba 0xb4e30589ae83af))))) (q (q (q (q (w 0xc7a078c0f10ed5 0x5b2027cb6b009e 0xb5620b8aef04b2 0x1ba16dc4fd0e7d) (w 0x17ec22f406f8236 0xba62eb8ba085cf 0x1a02115c3ef0455 0x179c1e442f78bf2)) (q (w 0x54e235815285f7 0x1b1217fc3ed0675 0x182c20a43098baa 0xc5e2fa85048627) (w 0x94218cc5f50ae5 0x196c0d0425189be 0x1362fd804c8343 0xa1218ec5df0ce5))) (q (q (w 0x177405b42858bc6 0x4b60da812c816f 0x190a0dac5390a6d 0x180424a432384d6) (w 0xb6318802c8653 0x620cac2ef0329 0x124c01b4019815e 0xbbe2ed8304806f)) (q (w 0x1cfa0fec1fd0e7d 0x80c39f41398272 0x816102873e8407 0x1cfa19dc4f90e7d) (w 0x13ec39f434189de 0xd26279873e868b 0x1cfa1a6c4f50e7d 0x7d439f423d847a)))) (q (q (q (w 0x19e033873e83eb 0x1cfa031c0630e7d 0x55c39f413d827a 0x5660ac873e82af) (w 0x1cfa09dc13b0e7d 0x19439f41418282 0x5f60be873e80cb 0x90a0aec16102b9)) (q (w 0x2ac0e6416182c2 0x6462f98190839b 0x90e2f3813f0965 0x12d20aec1c502b9) (w 0x18dc25e41c58bca 0x6161cb818486a7 0x6b2008c7d70021 0x172c01b83030cf2))) (q (q (w 0x6b62e78228806f 0x28bc028835d0649 0x36400b822480a3 0x1fc0eb4303815a) (w 0x1fe08480a904d2 0x75e15082290cfd 0x8a61f3830d07c1 0x204a150c23d0585)) (q (w 0x106c22384750d0e 0x7d40c642c38c02 0x140c177430d83fa 0x114013800e86ab) (w 0x13b424b81c706be 0x9e17e85fd1446 0x116273867d1391 0xe601c803d01b1)))))) (q (q (q (q (q (w 0xf6273826b0609 0x133206cc28f13d9 0x8d20e3c30102b2 0xc062f483c5108a) (w 0x218a182c8bb0f15 0x6e4431435b89ce 0x382034c1d500d2 0xd3c1eb40e184c6)) (q (w 0x159418f41b987b2 0xd76303850905d2 0xa8c3f88be7044d 0x17cc24988f30c8a) (w 0x111408142278c02 0x137400487a68207 0x7ca12ac7a504aa 0x1742e0435f9376))) (q (q (w 0x1a4419c860c86cb 0x182c28e82d30c66 0x15140e343398bc6 0x55c0cc41c785b6) (w 0x244c54f41998692 0x146c0fe858a86cf 0x4fc25843698676 0x21c40df436d8676)) (q (w 0xdce2a283a1037f 0x7fa17dc23d05f5 0xa243e241ff8242 0x964203803a8513) (w 0x12341e7848886fb 0xe06231837f87de 0x1da40558ab50e51 0x149409d84ae8707)))) (q (q (q (w 0x6a40c0413b8bbe 0x7ac3bc41a38346 0x1da4068876a8353 0xe1e19c832483d7) (w 0x28405780370b91 0x263a01bc3090a52 0x16f402687e70aea 0x11bc121836d0092)) (q (w 0x18a41dd40498676 0x2c4057c62304fa 0x3fc0e5436d882e 0x58c14b40ff8eea) (w 0xa5e351877482c7 0x197c03e84690649 0xa2e49e828a8713 0x96431282a7163d))) (q (q (w 0x1a5c1cf886a8717 0x1f0c06e8019006a 0x1db454c8766871b 0x39c2038450872b) (w 0x2162fd808501be 0x10840cd84a31871 0xc8c360821f12c2 0x39e058826b1116)) (q (w 0x12aa0cdc4351091 0xea042c5d1010a 0x29dc203819b0802 0x1fc05880850cbe) (w 0xee3b4839508b6 0x2a640f980e70f51 0xfe20f9c03b010b 0x39c1fc43239176))))) (q (q (q (q (w 0x13643ce87990342 0x18ac2a481eb09ba 0xc8a0d0c03b03e6 0x1da401d81a10cee) (w 0x1ac1238be48077 0x45c2e781a70156 0x6863b6811712e2 0x1dca0f9c5ef0ee1)) (q (w 0x91e0d0803b052e 0x297c0b280371191 0x45c1fe834b024e 0x3443b6819f17ca) (w 0x18fc12386170b9e 0x1d9c0f987710342 0x3c0658228806f 0x171c10a82430d7a))) (q (q (w 0xb52065c3450b8a 0x179c02480cb059a 0x7aa024c5fb027e 0x17140b64037806e) (w 0x179c25884af059a 0x1dd4055828a8197 0x32e28080ca824f 0x49a0b6c4070529)) (q (w 0x49e01b856102ce 0x262c1bb842b0a69 0xeec2cf839d083a 0x7ce05589f9084a) (w 0x49c3c282298f02 0x17ec2e7856102ce 0x49e01b83ed08b6 0x91e01d86a302cd)))) (q (q (q (w 0xa2e3c183e90f75 0xe64055888307c1 0x29dc17f8105132e 0x49c123828b0cbe) (w 0x173c2fd845b07da 0xcdc6164037806e 0x14aa145c503024f 0x12bc16e83110346)) (q (w 0x179c09f83450486 0xde01b81ea8487 0xa5e01b85610f81 0x1ac240834b02c9) (w 0x1e9c08b80ab0832 0x122035c5cf00e6 0x2d5c08b83fd087a 0x1ac35187750eda))) (q (q (w 0xb5601d8037052e 0x4c31f81d30091 0x1a8c16a877d0f0a 0xdc01d829700d6) (w 0x1094138822e8077 0x132024c5cf0a86 0x1ae32f839106d2 0x10ec1c480fb15ad)) (q (w 0xbfc02681fd076a 0x1354024865f14ee 0xfb422d85fb006e 0x1ca024c03b048e) (w 0xec024801300d6 0xb340384037806e 0xdc0ef403b912e 0x52c0be40378ed2))))))) (q (q (q (q (q (q (w 0x1dd40cf80ae8093 0x1c605589bb00d7 0x177c17382d30649 0xda039c65d081e) (w 0x1c63b6834500e2 0x26ec3ba886d04f9 0x1c4057c76d0162 0x1f040f54071806e)) (q (w 0x24a2038c07101f7 0x2ac0e485bf1106 0x116c1f682ff020a 0x15243b585fb02ce) (w 0x1c601b80710cc6 0x1ca0a5c8bb0f51 0x19c0c0407383ca 0x28fc394417d8406))) (q (q (w 0x96406541c9833e 0x109414382670197 0x5f40e480ab0f52 0x1dcc1a2813f00e6) (w 0x1ce01b8071047a 0x8b435382e7086d 0x26c30241c98cba 0x1dbc049830f0b3e)) (q (w 0x1dd40e9c41710da 0xdc038823d0ee6 0x1c403981c90eda 0x8f449c87c1006e) (w 0x1da407d803700e2 0x1ce0858bd080e3 0x13423483b50649 0x17ec3308ac7054e)))) (q (q (q (w 0xdc038820505b6 0x237448a403783c6 0xfc4146854d14e6 0x1360f28661158e) (w 0x2174007814105c5 0x4ec192818d0756 0x125c1a684550bbe 0x1c6265815702b2)) (q (w 0x29f403880e70ee9 0x1c61a685f9092e 0x2a0c0c084a314a5 0xe7c2e181230772) (w 0x30434b83e702ea 0x37406b8053006a 0x1dbc08b80b713ba 0xd342e787730eda))) (q (q (w 0x256405882fd079a 0x17e431f8071047e 0x214038c0370ece 0x20c1b68784810b) (w 0x2143be81a90cee 0x1c601b834d00e2 0x19d41d6804b001d 0x88417e8015123e)) (q (w 0xd340f1804b87da 0xaa2038c071006e 0x1c42a287750cb2 0x2e543b64083806e) (w 0x20e0ef87670106 0x16f41b981a514e9 0x154c32f845b14fe 0x21c43f3864e810b))))) (q (q (q (q (w 0x15142fc839106e6 0x1c41a480830cbe 0x119421b4071806e 0x177c189840905a6) (w 0x1dd4041c65d1476 0xdc03880af016f 0x1ca2073c1df1176 0x9fc192413b82fa)) (q (w 0x5062a28661012e 0x1c401b82a501cd 0x39e1a6804a80e3 0x1c601b807103be) (w 0x55e3b981a10ecd 0x12cc28082cd0361 0x125c09f85e7095e 0xce404b832482fb))) (q (q (w 0x27b204bc4350cb2 0x16f41fe843d171a 0x1d9c3b68117144a 0x55c2a280970eea) (w 0x25e03880370bf2 0x1960318065001d 0x10940abc34102f9 0x1f1a0bec071006e)) (q (w 0x21cc06c41a18bf2 0x73c0fe81f51702 0x232429485010b0a 0xecc1b7843d0696) (w 0x18fc08b80f708fa 0x36620b83490a8a 0x3de04b80f107f1 0x55c0d2c95903d5)))) (q (q (q (w 0x1c401b80f7082e 0x3a04bc76d012e 0x66453e818d042e 0x4fc2f383cb05c6) (w 0xd242fc84970596 0x152406c4157838e 0x3dc30b8037012e 0xda04bc76d0ece)) (q (w 0x284205bc097016e 0xc9404d81051106 0x178c10c8b1905ee 0x1974305822d03ca) (w 0x8f42fc80b70eea 0x2de01b82fd00e2 0xcfc34240d9812e 0x12bc259824314fa))) (q (q (w 0xd3424b813f0bce 0x25640e940f785fa 0x1dcc06c861701ee 0xdc0388097047a) (w 0xd2446e814081b3 0x50610286610a8a 0x2de01b8097016e 0x1094359809b04cd)) (q (w 0x185c07b87a30a06 0x50406c87a7016e 0xdc0388097047a 0x3660788774816f) (w 0xbec0d1821500c9 0x12bc259833f0a56 0x8f424b813f0bce 0x36430b81a5069a)))))) (q (q (q (q (q (w 0x2dc01b8071012e 0x25e01b8097054a 0x2de04b80e7006d 0x178c3ab884904b5) (w 0x39e04b8071006e 0x3de073817d07f1 0x1e7407b828b0f31 0x152405b80e707f2)) (q (w 0x197c0368386816f 0x14042a4812680db 0xc9432f838f0b02 0x1b41fc81570a5a) (w 0x15141a48553010a 0x1c401b85f9016e 0x24e40ef4037812e 0x1c404b8037047a))) (q (q (w 0xc3443740378ed2 0x118c30989450342 0x154c1a485450bf2 0x2a643b6406d8cbe) (w 0x25e4dd876680e3 0xc6018876b00e2 0x14242d1839d0251 0x181443e81ad0a16)) (q (w 0x1dd4058827d01c2 0x17bc27485cf033e 0x1eda05bc0370062 0x2de01880b71176) (w 0x1eea052c0a50359 0xc601880b71176 0x52c05bc35f0ef9 0x1d9a018c03100e2)))) (q (q (q (w 0x39e45d803101fe 0xdc07382411271 0x1dd2018c0fb0062 0x39e54c8097812e) (w 0x2c405784ed00d5 0x39c30b8b950ece 0x12a035c76d0062 0x37a025c76f09da)) (q (w 0x1ac01887571092 0x298c02540af8eea 0x24e43b3404b806e 0xc4057804b0482) (w 0xc63b9803700d6 0x12e24b84ed08a9 0xdc12480310ed5 0x2be2a4879c80d7))) (q (q (w 0x1a5a018c03100d6 0x140431d8407035a 0x15c4c7852f0ade 0xae406e8259051e) (w 0x2ac57b85eb1326 0x13a40f383cd0212 0xc42f1860b006e 0x1c44498406b88de)) (q (w 0xdc40ce899f0a2a 0x37e2e787e90ade 0x37c29789ff0ca5 0x1bfc24d8971051e) (w 0x1c08b8b1b1702 0x1ac3d487b70ce2 0xc431f82ad03ce 0x1ae01b84e9079a))))) (q (q (q (q (w 0x1ac05b85cf0495 0x12c003406b8eea 0x11f446483f3064a 0x15bc280863b080e) (w 0x16ec1b8852f0aa2 0xae412c828f101a 0xf3431f899312e2 0x13a40f382ad00d6)) (q (w 0x182c01885e3006e 0x20c3b340df8212 0xc401b80df000e 0x20e237806b079a) (w 0xedc06083990115 0x18ec20380ab01ae 0x16ec297856f0a02 0xab430585fb0b9e))) (q (q (w 0xae4147899304b2 0x11bc08484e903ce 0xc42f1806b006e 0x1ae3ba8083016e) (w 0x14a40a7805704a5 0x126c05088c91672 0x18fc00381e10dfe 0xdd41b883cd0b9e)) (q (w 0x105c274847d0902 0xc4035810b0ee2 0x14041a14057806e 0x23241848529059a) (w 0x179c1b8837508fa 0x18fc0038481092e 0x105c01b83cd0062 0x1db4085805700d6)))) (q (q (q (w 0x59c0f9877480af 0x17ec2e7877107da 0x15c22d803709d2 0x9400e823880d7) (w 0xc54021800f0046 0xc943b38487067a 0x247c01983ad15e2 0x8840a9866301b6)) (q (w 0xfb417f82fd002a 0x116c018803700d6 0x72c3ba401580ae 0x79c15c801d851e) (w 0x15c00a81050ece 0xfa41144023806e 0x116c2fd85cf0046 0xdc02b84e907da))) (q (q (w 0x26c0b082348047 0xcc12c80c101ae 0xbf44c983df01b6 0x116c01880230ece) (w 0x15c1f68015020a 0x15c00a811f006e 0x9243b580158ee6 0x1da400a80af006e)) (q (w 0x8e030830a802b 0x6ec0db81fb17b5 0x9bc35286470036 0x45c58d830b0caa) (w 0x9627481e71702 0xc61348b1b0ed9 0x2c6c12c821b0ee9 0xdc2a48015000e)))))))) (q (q (q (q (q (q (q (w 0x1e5c35187a88067 0x152400a80310066 0xc404b876a8063 0x2bf43b740318a92) (w 0xbe410940338ee2 0x302c24b85e71156 0x1dc43b785f90a8a 0xdc0f584e109ce)) (q (w 0x23540184043802a 0x42c37c838280af 0x1d9c4ee86610716 0x17ec00a80370c7e) (w 0x105c02b85cf00c3 0x22ec02140578062 0x1db4018828f00ae 0x10d419c853e8063))) (q (q (w 0x10e2fd86591372 0x6e5ff801b0775 0x105c13e85c90775 0x1dac00e803080af) (w 0x232c312401d8a92 0x101c53b406b8576 0x1a9438985110126 0x5ac0b78017026e)) (q (w 0x9ac12f829d036e 0x173c2b0863f00d6 0xc9c2ff801d006e 0x19443088325071e) (w 0x1f432f845b0bf6 0x20e00a8031051e 0xa740db86f31281 0x185c2e7806b04be)))) (q (q (q (w 0x15141928083071e 0x194c2ff86110a5e 0x18fc2fd845b0ca2 0x54018807d0cbe) (w 0x15243b5801d051e 0x150427881be803b 0xe4432f854516fa 0x16b40c5876e80d7)) (q (w 0x194430883250b7a 0x197c2fd845b00fa 0x152400a876b051e 0x1bcc3b840838062) (w 0x18941228163036e 0x173c31f8083084a 0x1dd432885ff0a5e 0x17ec22d86530a8a))) (q (q (w 0x1dac14781cb0cbe 0xc400e8549002a 0x16f43088212803b 0x2143288a590b5a) (w 0x197c01b85fb08b6 0x20e26a801500fa 0x1384041806b0c55 0x24fa041c015006e)) (q (w 0x21632f85fb08b6 0x20c00e818f03c6 0x2e0c00a828f0062 0x285c4d58774803b) (w 0xc600a85610c7e 0x173c3b6841700c1 0x1d9a030c01d0062 0x74041c63f0536))))) (q (q (q (q (w 0x572030c0610117 0x1daa049cb7303b2 0xc2030c0d100c2 0x184419240318106) (w 0x197c0cd8a768107 0x25e00a877508b6 0x168c4be409b9176 0x262c055801b035a)) (q (w 0x1e042f7842513f2 0x2140c780970b9e 0x197c32985450a5e 0x54068876b08b6) (w 0x6e030801d006e 0x7fc16381050705 0x26c00d82010506 0x1dac32f8085006e))) (q (q (w 0x22c00a806101a2 0xce01980148037 0x18601b84e10ee1 0x302c5be83630105) (w 0x1dbc33084a10dbe 0x24c3b740838ece 0x5401b84e70106 0x6e00d801d00c2)) (q (w 0x2ac1a583fb0abd 0x67c240847d0fee 0x173c02181090dfe 0x543b680710936) (w 0x2fac10d401d806e 0x1db400e828f0eea 0x15a00ec3e9002a 0xdc08580ab0bd6)))) (q (q (q (w 0x126c4f080150ac2 0x7401884170b9e 0x1a00dc76d0036 0x34401b876d1532) (w 0x22ec003401d8036 0xc43b680d1006e 0x6e0f5801b003a 0x12e4019401d80c2)) (q (w 0x15243b5803709ce 0x1daa00dc01b003a 0xfa400d8549012e 0x4140908382803b) (w 0xdc32f876705fe 0x152400a801d0ed6 0xf7200ac7690036 0x17ec55181f7055e))) (q (q (w 0x2f200dc3eb074a 0x29b43b6401d84e2 0xc62fd80f50182 0xaa00ec1110039) (w 0xc400a402b849e 0x85424c802a8063 0x1fd402381870d62 0x1bbc3578a9d07ba)) (q (w 0x17a41d285fb07d6 0xac00d80148057 0x540068031002a 0x3841a9401b88de) (w 0xd04257402b8ba2 0xce0ed85708063 0xde1d680c907cd 0x10e13182750d69)))))) (q (q (q (q (q (w 0x15e166806702a9 0x112452583170979 0x1c600f859080c3 0xc624b85e50061) (w 0x19ac1c883ef00a1 0x16602c867e80a3 0xc92041c6630701 0x1eaa020c83b0082)) (q (w 0x5ea042c7951186 0x2a7a045c96d043a 0x1c8a049ca370b7a 0x64c1b040978652) (w 0x7545dc85128137 0x2be2fe87708143 0x7e205bc34f0aa9 0x12f456487d717ee))) (q (q (w 0x142420986b7036a 0x2a427f82c501c2 0x2f630085ed0ba2 0x26c1cd868b043d) (w 0x1d8c33c409b8a62 0x143df40db8d56 0x18dc2ab84bc81bf 0x39e2e880e1155e)) (q (w 0xc63b880310edd 0x3d62e889a10445 0x12f448482bf1009 0x1ee400d879a81ef) (w 0x3fe00d877681f7 0x6c3cf41118ed6 0x143c24e41278f7e 0xafc11d412984ea)))) (q (q (q (w 0x18dc07084bd100a 0x1dea09bc5d10bda 0x1eaa0a0c7870036 0xac40a5c7970036) (w 0x54e19d8366829f 0x55613a863501e9 0x17b43eb8c2b06b5 0x288c3b741578c02)) (q (w 0x19020aec7710ed6 0x4d41078001002e 0x1744054821f0446 0x83c00b86968003) (w 0xd42e88223043e 0x31e0638302802f 0x174410682610445 0x1ae4490808882c7))) (q (q (w 0x42c03981630d76 0x23453540898152 0x23406b41678152 0xce1bc8032811b) (w 0x16843448b2100bd 0x17e0c48179063e 0x261c34486990411 0x59c02f81b30ae2)) (q (w 0x42c53689a701ba 0xce29c81f10066 0x1dac00d81690f55 0xeb4032405f824e) (w 0x2bc422e83dd0636 0xd342fe83ed0442 0x6c3cc412785fa 0xc06341698f66))))) (q (q (q (q (w 0x1dac03a86ac8007 0x160a03ac7690ee2 0x21f424080a5003e 0x73420c87f702ce) (w 0x1d4063c0b10216 0x1bbc55183f480eb 0x1dc4093876c82d7 0x1ef203ac0750ed6)) (q (w 0x7820b7c79d0036 0x42c1c64179888e 0x5ee3b485d10152 0xb620bec00d0ed9) (w 0x29409a83b90846 0x6434b81750122 0x174406b80dd006a 0x3e403a41878162))) (q (q (w 0x83c103899e80eb 0x16a42b8869706e2 0x269c0d581d50a72 0x42c0448bd102ce) (w 0x5ea0b3c4e914da 0xb3418e4189879a 0x188c1dd876f0246 0x1e20c5c0b10292)) (q (w 0x12c0bf876f1246 0x5c45788173091e 0xfb43348221080e 0x2c43b3876d0316) (w 0x1fc0b581890ed2 0x3643ba80750ee2 0x45c08781848097 0x16a203ac5f1088a)))) (q (q (q (w 0x40409680331036 0x2f444d3809b0112 0x12c26e80a90216 0x204c079847c8067) (w 0x23c0ba812f0592 0x124c4f981310d2e 0xd40b185d10ede 0x29b4054810b01ba)) (q (w 0x12447540798bde 0x48c3b3853d040a 0x4c434b817500f2 0x269c06e8053006a) (w 0x17440548a6d0216 0x124c26c82db0bde 0xcc3b980090ede 0x3e40bd81110096))) (q (q (w 0x2a413981668067 0x7ba01ac0050066 0x2de4103812d041a 0x3b44f48045170e) (w 0x2c8c0ba84db0666 0x1dbc0958ae50926 0x174401a87730012 0x12c01983b109c2)) (q (w 0x1da2019c0050222 0xce03f8033018e 0x20ec168808114d5 0x19400782e1062a) (w 0x3a41ef80c10192 0x2a8c1f583f5055e 0x2dc1974035801a 0x23ac1518b5b02a2))))))) (q (q (q (q (q (q (w 0x108c0cb88f3030e 0x5d405282230822 0x29ac0b18697041e 0x37400c808d0bde) (w 0x1db200cc5d10162 0x1160828767010e 0xd43b483cd0032 0x24441be8a368033)) (q (w 0x177c28b80e50b7a 0x13743b9876f007e 0x2c42e884d509b2 0x3c401a87690032) (w 0x250c11b84c68033 0xee4208842311e6 0x17bc2e88091014a 0x1ae429e84c2806b))) (q (q (w 0xd4608867f0b46 0x37404681ab00ee 0x2c40b1827314d6 0x1142f785d109c2) (w 0x64078817d0ed2 0x2e24254835a806b 0x524103817501d6 0xd40958493165a)) (q (w 0x2c42e8827302c6 0x1384078817d0ed2 0x5440a240198032 0x13842f7853d029a) (w 0x6402f8140806b 0x16200cc0f1079a 0x35c06e808d0186 0x1160628c40807f)))) (q (q (q (w 0x12c019807f0031 0xce12a878a8033 0x6c3d5800d0f29 0x6600c87748093) (w 0xfbc1bf822b0511 0x6d416188668097 0x17b43fd823b105a 0x16600a879480a7)) (q (w 0x2a4a02fc2b10031 0x102c4834077868a 0x28c33c831f0086 0x292c23d802b015a) (w 0xc64222809d021e 0x17443008103166a 0x9dc00b40798bde 0x5e00c80dd01ae))) (q (q (w 0x198c040c11f0095 0x1643cb87a1010f 0x19d418340498092 0x8841f682fd08ba) (w 0xec400a87ab0f42 0x3ec0a0834d0092 0xd1c2ae815c8113 0x2b2401581f9035e)) (q (w 0x158c2848413100a 0x166c05e849d120e 0x2240aa863f04ee 0x23e02f80190ac2) (w 0x1c4c34a86a50001 0x2eca000c5110e1a 0x2b2421e876d0722 0x101c20986b70376))))) (q (q (q (q (w 0x12744838137066a 0x1dcc04485ed04ee 0x5c04781050ed6 0x9a00bc05f0032) (w 0x2a400b400b8016 0x1a640018134802f 0x1b8437382250d3e 0xe45f382f30b4a)) (q (w 0x554073802b06a2 0x14c43658503155e 0xe26e85ef0ba2 0x9e0a088bb0091) (w 0x136411340038006 0x127420984270002 0x3840aa8277120e 0x1eaa000c0030ba2))) (q (q (w 0x400d81410ada 0x2a400187730ed6 0x602f8019002e 0x1404091803103c5) (w 0x9dc1ab849d0416 0x140c0184003879a 0xd5c07a81230a02 0xc2a4805904ee)) (q (w 0x1da4411837e8007 0x1db42a487670cd6 0x1dcc09b8317087a 0x208c02840178006) (w 0x1e0403687868063 0x1db42a480590062 0x2a40018773002e 0xe000805f0032)))) (q (q (q (w 0xf442d283030c31 0x28c35d80e717ce 0x1bb418f809f0d42 0x1b2c19588df0a06) (w 0x4642988917118e 0x18042e884dd155e 0xb1200bc5f1032a 0x243d18227084e)) (q (w 0x152425c878b0066 0x38403080170ee6 0x1dfa019c1550ba2 0x240188013044e) (w 0x280a01cc7730972 0x4c3bf842b0a1a 0x78c00480310072 0x55407080610066))) (q (q (w 0x180425c83cd0ba2 0x4e05480170ee6 0x48c280807710d9 0x158413b835701ea) (w 0x5e009824d00b2 0x1db401880950f0d 0x9dc02c82bd080e 0x4c00b87730a92)) (q (w 0x6400080030152 0x1632000c07f00be 0x1132001c3250852 0xb6c004858d0a5a) (w 0xaec082804a8027 0x243ce866d03ce 0xab4135803d0f32 0xfbc006863f0c2e)))))) (q (q (q (q (q (w 0x13a40aa80bc802f 0x12c33580318ee6 0x1dec23980a9023e 0x3400c8001002e) (w 0x1e242b68030802f 0x2a403f84730ef2 0x6400080171176 0xac427587a2802f)) (q (w 0x2f2018c7730012 0x55401884e90562 0x12f4029403180fe 0xc1405480308067) (w 0x5c00c80010562 0x1842868226802f 0x4a417782e901ee 0x4ac273803d02ae))) (q (q (w 0x174413580968063 0x243b740398bda 0xc61f780310ee6 0x187433f805b01b5) (w 0x1aec35a8aaf0dd6 0x13a42f6802b0d72 0x2fc401c85d101c2 0x274a01ec601118e)) (q (w 0x1a1c225805d0656 0xf418b80a10a72 0x2fc4070803900c2 0x231c27485ed0ba2) (w 0xd54054803d8c02 0xfbc239803109d2 0x2fc40aa80388063 0x1261e681e28073)))) (q (q (q (w 0x169a01ec2ab0079 0x122025c44b14aa 0x6400080170062 0x143411380f68063) (w 0x55427381570e12 0x1e2a024c5d101c2 0x1463d180090a92 0x14418c8079026d)) (q (w 0xe403087730092 0x2a42e8815501c2 0xe4054803c8073 0xd742b38bf2807b) (w 0x34c291866f07aa 0xac019810f019a 0x135c222807516e2 0x17b401e80230632))) (q (q (w 0x12c30088c709d2 0x6400b80310072 0x8439740178002 0xe4400683ef0f42) (w 0x1cec0b6867a8043 0x8400a87950c4e 0x15b43b540218226 0x6405480210282)) (q (w 0x8600b816f0002 0x5c00c85b3004d 0x86000802108e6 0x22c056833105ad) (w 0x140c15589030086 0x13a446c812b00d2 0x4942d088c68047 0x64010814e804f))))) (q (q (q (q (w 0x153c3994021802e 0x1ecc3d7865f0726 0x243b9402b87de 0x164275802b0063) (w 0x13ac000402b8a92 0xac00c40338032 0xae00b80210002 0xb143bf84070fc9)) (q (w 0xe61f787b300fe 0x140452b85c30389 0xb1407a8123080e 0xe416f80a906ae) (w 0x16427483ef06aa 0x400c82770a92 0xae01580170042 0x3d409185010389))) (q (q (w 0xac43d14039843e 0x643b980090066 0x5404240338056 0x840158033007b) (w 0x94442d4033802e 0x2fc439180390b4a 0x17c401380a9094e 0x1e8c13b82df0ba2)) (q (w 0xec401182b1007a 0x840158033007a 0x600c8001002e 0x9ec2368aa5093d) (w 0xf1c21683f705c2 0x17841d283eb0f1a 0x2e1f6800a802f 0x2ca00bcaa3002d)))) (q (q (q (w 0xb7c1f784ed05ca 0x6600084970bce 0x11c1f58aa507ed 0x364000877511ca) (w 0x199419d80928043 0x1bd2011c001027e 0x1ea013c0010502 0x2bc4059402b8002)) (q (w 0xb7c1a2855907de 0x142401440338002 0x28fc11e813a8053 0x1dcc00e841f0ece) (w 0x842e58009068a 0xe63b68001027e 0x239402383eb0c29 0xf63b680010ed6))) (q (q (w 0x17ac1cb848b0ca9 0x10e0858bcb00e6 0xf401080090ee6 0x122201cc76d0072) (w 0x241c203845d023a 0x1d9c159866d127a 0xe201ec63f0c2e 0x109c47a40338066)) (q (w 0x7442cb8907093a 0x2354084893d03ba 0x3f401c40478c2e 0x6dc0f4837a8093) (w 0x101c4c582f10d0e 0x1b0c41186f70ad6 0xd6408c8767087a 0xa40258aaf0322))))))))) (q (q (q (q (q (q (q (w 0x172c2f884730c02 0x2400c87710ee6 0x20a00cc0210c2e 0x1ddc2d987671046) (w 0x11cc00487730032 0x12401980390042 0x2427480308013 0x32c43340098066)) (q (w 0x69a00cc0010076 0x2ac0b240218012 0x8423e8481088e 0x863b481110b9e) (w 0x543b48a710eed 0xa408b80208053 0x11040de40218012 0x42c36b847d0902))) (q (q (w 0x18044838867033a 0x2cf424d8775033e 0x2400a87770ac2 0x40108767016a) (w 0x22945e881788043 0x173c0d380ab0216 0x843b487770ee6 0x21ea010c009002a)) (q (w 0x96400085e70d26 0xc600082328053 0x2e2019c0010461 0x405d40398002) (w 0x12600082148077 0x178a025c0010265 0x42f440518002 0x16e00085e680a7)))) (q (q (q (w 0x1a3a02fc00103c9 0x434940618002 0x1b6000869a80d3 0x1a03ac0010d4d) (w 0x435740078002 0x1e600086bc80ef 0x133a03dc0010a0d 0x4142407f8002)) (q (w 0xb6000802c8107 0x8b2042c001027d 0x411e40898002 0x23e000813c8117) (w 0xa82048c0010271 0x402640938002 0x2560008300809b 0x1892000c0010049))) (q (q (w 0xb2012c4250052 0x8c0a98849070a 0x8e19d80850cca 0x2bec03081c30319) (w 0x9e3328027105e 0x8c3ba84250031 0x243b480850676 0x66010876d0ee6)) (q (w 0x843b680270ee5 0x1dd424d80468047 0xab400c81610046 0x642b687668033) (w 0x78c010876d0ee6 0x543bb40198012 0x2fa00cc0090032 0x124004834500f2))))) (q (q (q (q (w 0x8e03480330062 0x56a013c6c913f1 0x13041dc82ed059a 0x1dd421e859d0b3e) (w 0x2145578645106a 0x1dc4298834507da 0x2c3e083cd0222 0x5459e80190ac2)) (q (w 0x1da4010876d0b9e 0x180401240298012 0x17c01140258b9e 0x16c04580250eea) (w 0xd1404280090ed2 0xc841368b5a8047 0x21241768295098e 0x30414983e507be))) (q (q (w 0x2bdc014808d0eea 0x1174055803d0212 0x14c40118767175e 0xfb400587710f82) (w 0x5459e80190ac2 0x843b683cd0222 0x1dd2011c0090ed2 0xdaa012c3ed007a)) (q (w 0x185c01a81ed0212 0x115c562832d004a 0x137c3b68561175e 0x79c15685310be6) (w 0x2c3b880230936 0x1584010876d0c7e 0x432012c01901fe 0x2ac0b881731092)))) (q (q (q (w 0x1da43ba805f0cd2 0x1db401287670012 0xa6425e40298042 0x142c0138287029a) (w 0x940148aaf0d96 0x1dc426f85f30a62 0x158407f863f0016 0x8c00487690032)) (q (w 0x240f180210eda 0x1dc1f581468013 0x2a8c01c83f50017 0x743ba4017802e) (w 0x243b785cd002e 0x1db43b3876b0ed2 0x240e6876e8033 0x95a00cc0190eda))) (q (q (w 0x199c04940218116 0xca011c05f040a 0xdbc34e4025811e 0x11b4233847f064a) (w 0x1943fa800b087a 0x262005c3eb00ee 0x9e024803901c6 0xfac00b810b0016)) (q (w 0xec012400b874a 0x1b40054025801e 0x113c074400b8ed2 0x9e013800e8053) (w 0x185c03b83eb0052 0x2c3b483a500a6 0x3a425d83f48017 0xa616d83eb00c6)))))) (q (q (q (q (q (w 0x3c02480390129 0xe9403b83eb0052 0x9603d80248053 0x18042cd80290f4d) (w 0x1e2c2e680170f52 0x64045800b0f46 0x24003800b8012 0x41c4e08a968053)) (q (w 0x3a439883f500ba 0xfac1d2805300de 0x1ea42cd87a7004e 0x14c03b83eb002e) (w 0x1e2c00487a3074a 0x2e00580290032 0x5e03181590041 0x24428f85930061))) (q (q (w 0x22c3338023053e 0x352010c05f00a2 0x17641cc82fd00aa 0x28a41678771015e) (w 0x99434189e7044e 0x10f4220844704f2 0x1dbc45282870902 0x602011c0090216)) (q (w 0xdc032800f011e 0x17f417e8017087a 0xb6c0118b5708fa 0x42c0458561040a) (w 0x166c3b9400f8012 0x1dd40cf80ab001e 0x3e004876f0762 0xa7c1a680910301)))) (q (q (q (w 0x19c0bb82c10ee2 0x1ca42d1811b0406 0x2ac51f82cf0216 0x843b98959034e) (w 0x2c1d8800f00be 0x1db400480190116 0x1db400480068017 0x3e4005c76b0016)) (q (w 0x3c30d800a801f 0x3e004876e8017 0xe8c59581b905e9 0x1db200bc3970186) (w 0x343b4400b8016 0x2ac0b840198016 0x117433281431092 0x6600580190eea))) (q (q (w 0x641f4815f0015 0x15b400540198ece 0x19ac04040198032 0x1dcc00c876a8043) (w 0xfc02289c68033 0x23541488bd70022 0x16c42fa8aab0212 0x3e400780190c02)) (q (w 0x22c008c7670032 0x2c01580108047 0x84425440118046 0xae42f5825d0306) (w 0x4241cb82b5022a 0x17ac0538bd68047 0x1a341cb80230d8e 0x8e00c800f0212))))) (q (q (q (q (w 0x20fc37280170cfd 0xe5c01185eb01de 0x642fa81090d1a 0x843b340118022) (w 0xf3400881e30016 0x33a008c7730032 0x4426882ed08ba 0x5e005815f07da)) (q (w 0x2c00b81270ee1 0x5b40eb4017801e 0x23415c8bd70e52 0x2ac08486c706ca) (w 0x19f42e6800b02be 0x2400881e70ede 0x5e008801709d2 0x24008859b0edd))) (q (q (w 0x5e00b876a8033 0x1d9c3ba808b00fd 0x5ca010c00b002e 0x1ca40b88121123a) (w 0x17c1f683650156 0x57c3b3800b0cd2 0x5c010876b0eea 0x3c008859b0016)) (q (w 0x444005c01901f2 0x7200bc0f90023 0x4c43640198ba6 0xbc14e8bfb08c6) (w 0x42446a8aab056e 0x1ddc00c876d127a 0x124c26c80d100b2 0x3c00b85d30c2e)))) (q (q (q (w 0x2400580110be2 0x5e00587768027 0x256415980571379 0xa3c1f7806b10da) (w 0x42400e82b50eda 0x1dc406c834d127a 0x6c00982ad0ede 0x54008800512ba)) (q (w 0x463b38009002e 0xb6c02682a70125 0x5c00882050cc2 0x10439740138ee6) (w 0x101c1de82eb147e 0x20c0448075004a 0x6c2b0877500be 0x66004808b002e))) (q (q (w 0x11dc4b6837100e1 0x704039841f1612 0x5a427180190a06 0x2c008801300b2) (w 0x7c02540198012 0x11dc1bb896d0d4a 0x140c085841f0616 0x143ba800f09c6)) (q (w 0x2c00980590032 0x16400880870eda 0x52007c00b002e 0x3e00b800f0762) (w 0x278c1a5843f009d 0x139c0858b091796 0x6c003876f01b2 0x1db4004800f002e))))))) (q (q (q (w 0x118c26480028023 0x9c415a828f00fa 0x41407e80050eea 0x4400b865f0702) (w 0x2043b340038ee6 0x5c00187730cbe 0xe00580590022 0x1db406c80010221)) (q (w 0x16005800f0036 0x2c003800101bd 0xc3d58009001e 0x1c0a540018016) (w 0x1e005800f0012 0x600080050005 0x6000800d01b1 0x400785b30005))) (q (w 0x1a000c00b00b2 0x10c3b6400581f2 0x3c00380050006 0x600087668007) (w 0x1640008087002d 0x61d8800b0006 0x8015002d 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h60 h64 h76 h79 h91 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1223,(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨Z371,Z1533,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u79 Z774 79),(R u100 Z1801 100),Z2753,Z3752⟩,⟨Z1041,(R u100 Z2043 100),Z2906,Z4072⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1310 u28 28) u154 154),Z2346,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u12 Z463 12),Z1583,Z2551,Z3491⟩,⟨Z823,(R u101 Z1889 101),Z2795,Z3866⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R u57 Z2925 57),Z4132⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2385,Z3231⟩,⟨Z512,Z1653,(R Z2615 u179 179),Z3555⟩,⟨Z925,(R u101 Z1939 101),(R Z2829 u53 53),Z4019⟩,⟨(R u85 Z1157 85),Z2164,(R u121 Z2941 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u14 Z1506 14),(R u79 Z2417 79),Z3299⟩,⟨(R u79 Z656 79),(R u100 Z1753 100),(R u60 Z2656 60),Z3644⟩,⟨Z989,(R u101 Z1988 101),Z2859,Z4046⟩,⟨Z1196,Z2219,(R u121 Z2978 121),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1228,Z2330,(R u57 Z3118 57)⟩,⟨Z404,Z1544,Z2484,Z3359⟩,⟨(R u14 (R u12 Z789 12) 14),(R Z1817 u97 97),Z2767,Z3773⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2048 100),Z2910,Z4114⟩⟩,⟨⟨(R u65 Z66 65),Z1322,Z2356,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u79 Z1595 79),(R Z2565 u178 178),Z3500⟩,⟨Z897,(R u37 Z1906 37),(R Z2802 u117 117),(R (R Z3902 u27 27) u91 91)⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),(R (R u57 Z2929 57) u185 185),Z4139⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1456 21),Z2394,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u79 Z551 79),Z1657,Z2641,Z3606⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),Z2839,Z4026⟩,⟨(R u85 Z1170 85),Z2168,(R u121 Z2945 121),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u14 Z1512 14),(R u79 Z2424 79),Z3306⟩,⟨(R u14 Z678 14),Z1758,(R u60 Z2665 60),Z3661⟩,⟨Z1001,(R u101 Z1998 101),Z2869,(R (R Z4054 u27 27) u91 91)⟩,⟨Z1201,Z2250,(R u121 Z2982 121),Z1201⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1256 u17 17) u27 27),(R u14 Z2336 14),(R u121 Z3143 121)⟩,⟨(R u1 Z421 1),Z1557,Z2488,Z3380⟩,⟨(R u14 Z793 14),(R u100 Z1859 100),(R Z2776 u53 53),Z3816⟩,⟨(R u21 Z1077 21),(R u100 Z2054 100),(R u57 Z2917 57),Z4120⟩⟩,⟨⟨(R u65 Z71 65),Z1335,Z2367,Z3204⟩,⟨(R u12 Z475 12),Z1609,Z2590,Z3517⟩,⟨Z903,(R u37 Z1910 37),Z2811,Z3909⟩,⟨(R u21 Z1130 21),Z2117,(R u121 Z2933 121),Z4146⟩⟩,⟨⟨Z139,(R Z1470 u157 157),(R Z2408 u15 15),Z3260⟩,⟨(R u12 Z570 12),Z1730,Z2645,Z3612⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1970 37),Z2849,Z4033⟩,⟨Z1187,Z2188,(R u60 (R u57 Z2950 57) 60),Z1187⟩⟩,⟨⟨Z333,(R u14 Z1516 14),(R u79 Z2428 79),(R Z3316 u124 124)⟩,⟨(R (R u14 Z692 14) u142 142),Z1785,(R u100 Z2679 100),Z3668⟩,⟨(R (R Z1015 u28 28) u148 148),Z2019,(R (R Z2884 u64 64) u184 184),(R (R Z4058 u27 27) u91 91)⟩,⟨Z1213,(R (R Z2272 u76 76) u124 124),(R u60 (R u57 Z3002 57) 60),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,(R u14 Z2342 14),Z3166⟩,⟨Z455,(R (R Z1576 u15 15) u27 27),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3430⟩,⟨Z797,(R u100 Z1868 100),Z2791,Z3823⟩,⟨(R u21 Z1082 21),Z2064,(R u57 Z2921 57),Z4125⟩⟩,⟨⟨(R u1 Z92 1),Z1339,(R Z2379 u78 78),Z3208⟩,⟨Z495,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3524⟩,⟨Z920,(R u101 Z1933 101),Z2815,Z3916⟩,⟨(R u21 Z1142 21),(R (R Z2141 u44 44) u170 170),(R u121 Z2937 121),Z4153⟩⟩,⟨⟨(R u12 Z152 12),Z1500,Z2413,Z3292⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1735 u33 33) u36 36),(R u60 Z2649 60),Z3635⟩,⟨Z972,(R Z1983 u167 167),(R Z2853 u117 117),Z4040⟩,⟨Z1191,(R (R Z2194 u44 44) u171 171),(R u57 Z2954 57),Z1191⟩⟩,⟨⟨(R u79 Z343 79),(R u14 Z1520 14),Z2444,Z3321⟩,⟨(R u79 Z751 79),(R u100 Z1797 100),Z2686,Z3691⟩,⟨Z1036,Z2031,Z2889,Z4068⟩,⟨Z1217,(R u37 Z2284 37),(R u121 Z3036 121),Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1225,(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨Z372,Z1537,Z2477,Z3328⟩,⟨(R u79 Z775 79),Z1808,Z2764,Z3754⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),Z2907,Z4075⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1311 u28 28) u154 154),(R u14 Z2347 14),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u14 Z465 14),(R u79 Z1587 79),Z2560,Z3495⟩,⟨Z883,(R u101 Z1895 101),Z2796,Z3868⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u57 Z2926 57),Z4133⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2387,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u12 Z516 12),Z1654,(R Z2616 u179 179),Z3559⟩,⟨Z927,(R u101 Z1941 101),(R Z2830 u53 53),Z4023⟩,⟨(R u85 Z1159 85),Z2165,(R u121 Z2942 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1507,(R u79 Z2418 79),Z3300⟩,⟨(R u79 Z657 79),(R u100 Z1754 100),(R u60 Z2658 60),Z3645⟩,⟨Z990,(R u101 Z1995 101),Z2860,Z4048⟩,⟨Z1197,Z2220,(R u121 Z2979 121),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1235,Z2332,(R u121 Z3132 121)⟩,⟨Z405,(R Z1547 u78 78),Z2485,Z3372⟩,⟨(R u14 (R u12 Z790 12) 14),(R u100 Z1845 100),Z2768,Z3774⟩,⟨(R u85 Z1060 85),(R u100 Z2049 100),Z2911,Z4115⟩⟩,⟨⟨(R u65 Z67 65),Z1326,Z2358,Z3198⟩,⟨(R u14 (R u12 Z472 12) 14),(R u79 Z1599 79),(R Z2567 u178 178),Z3501⟩,⟨Z898,(R u37 Z1907 37),(R Z2803 u117 117),Z3903⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),(R u121 Z2930 121),Z4140⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1458 21),Z2399,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u79 Z556 79),Z1658,Z2642,Z3608⟩,⟨Z936,(R u37 Z1960 37),Z2840,Z4027⟩,⟨(R u85 Z1171 85),Z2169,(R u60 (R u57 Z2947 57) 60),(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1513,Z2425,Z3310⟩,⟨(R u14 Z684 14),(R Z1763 u97 97),Z2674,Z3663⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2000 101),Z2875,(R (R Z4055 u27 27) u91 91)⟩,⟨Z1202,(R u100 Z2251 100),Z2999,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1268 121),(R u14 Z2339 14),(R u121 Z3144 121)⟩,⟨(R u65 Z434 65),Z1562,(R u57 Z2490 57),Z3382⟩,⟨(R u12 Z794 12),(R u100 Z1865 100),(R Z2777 u53 53),Z3817⟩,⟨(R u21 Z1078 21),(R u100 Z2055 100),(R u57 Z2918 57),Z4122⟩⟩,⟨⟨Z88,Z1336,Z2369,Z3205⟩,⟨(R u14 Z477 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2591,Z3519⟩,⟨(R Z904 u17 17),(R u37 Z1911 37),Z2812,Z3910⟩,⟨(R u21 Z1131 21),Z2135,(R u121 Z2934 121),Z4147⟩⟩,⟨⟨Z141,(R u85 Z1475 85),Z2409,Z3261⟩,⟨(R u12 Z576 12),Z1731,Z2646,Z3613⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1971 37),Z2850,(R (R Z4034 u27 27) u91 91)⟩,⟨Z1188,(R (R Z2191 u44 44) u171 171),(R u57 Z2951 57),Z1188⟩⟩,⟨⟨(R u79 Z334 79),(R u14 Z1517 14),Z2435,Z3317⟩,⟨(R (R u14 Z693 14) u142 142),(R (R Z1787 u33 33) u36 36),Z2680,Z3670⟩,⟨Z1024,Z2020,(R (R Z2885 u64 64) u184 184),(R (R Z4061 u27 27) u91 91)⟩,⟨Z1214,Z2276,(R u57 Z3010 57),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1293,Z2343,Z3167⟩,⟨Z459,(R (R Z1578 u15 15) u27 27),Z2541,Z3445⟩,⟨(R u79 Z811 79),(R u100 Z1869 100),Z2792,Z3824⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R u57 Z2922 57),Z4126⟩⟩,⟨⟨(R u1 Z102 1),Z1340,(R Z2380 u78 78),Z3209⟩,⟨Z505,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2600,Z3525⟩,⟨Z922,(R u101 Z1934 101),Z2823,Z3917⟩,⟨(R u21 Z1144 21),(R (R Z2143 u44 44) u170 170),(R u121 Z2938 121),Z4163⟩⟩,⟨⟨(R u12 Z155 12),Z1501,Z2414,Z3293⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1749 100),Z2651,Z3639⟩,⟨Z981,(R u101 Z1985 101),(R Z2855 u117 117),Z4041⟩,⟨Z1192,(R (R Z2195 u44 44) u171 171),(R u57 Z2955 57),Z1192⟩⟩,⟨⟨(R u79 Z344 79),Z1522,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨(R u79 Z756 79),(R u100 Z1798 100),(R u100 Z2689 100),Z3694⟩,⟨Z1037,(R Z2033 u36 36),Z2896,Z4069⟩,⟨Z1219,(R u37 Z2287 37),(R u121 Z3037 121),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1226,Z2325,(R u57 Z3112 57)⟩,⟨Z402,Z1539,Z2482,Z3351⟩,⟨Z777,Z1810,Z2765,Z3755⟩,⟨(R u21 Z1046 21),Z2045,Z2908,Z4077⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u154 154),(R u14 Z2348 14),(R (R Z3181 u64 64) u190 190)⟩,⟨Z469,Z1588,(R Z2562 u178 178),Z3496⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2797,Z3900⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),(R u57 Z2927 57),Z4134⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),Z2388,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u12 Z521 12),Z1655,(R Z2618 u179 179),Z3560⟩,⟨Z929,Z1957,Z2837,Z4024⟩,⟨(R u85 Z1166 85),Z2166,(R u121 Z2943 121),(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u14 Z1510 14),Z2420,Z3304⟩,⟨(R u79 Z660 79),Z1755,Z2660,Z3649⟩,⟨Z992,(R u101 Z1996 101),Z2862,Z4049⟩,⟨Z1199,Z2221,(R u121 Z2980 121),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R u14 Z2333 14),(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),(R Z1550 u78 78),Z2486,Z3373⟩,⟨(R u14 Z791 14),(R u100 Z1846 100),Z2770,Z3810⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2050 100),(R u57 Z2915 57),Z4116⟩⟩,⟨⟨(R u65 Z69 65),Z1328,Z2361,Z3199⟩,⟨(R u12 Z473 12),Z1606,Z2588,Z3503⟩,⟨Z899,(R u37 Z1908 37),(R Z2804 u117 117),Z3907⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),(R u121 Z2931 121),Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1461 21),(R Z2404 u15 15),Z3258⟩,⟨(R u12 Z566 12),Z1712,Z2643,Z3610⟩,⟨Z943,(R u37 Z1961 37),Z2841,Z4030⟩,⟨Z1180,Z2170,(R u60 (R u57 Z2948 57) 60),Z1180⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u14 Z1514 14),(R u79 Z2426 79),(R Z3312 u124 124)⟩,⟨(R u14 Z687 14),Z1765,(R u100 Z2676 100),Z3665⟩,⟨(R (R Z1013 u28 28) u148 148),Z2009,(R (R Z2880 u64 64) u184 184),(R (R Z4056 u27 27) u91 91)⟩,⟨Z1205,(R u100 Z2254 100),(R u60 (R u57 Z3000 57) 60),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),Z2340,(R u121 Z3150 121)⟩,⟨(R u65 Z437 65),(R (R Z1574 u15 15) u27 27),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3422⟩,⟨(R u12 Z795 12),(R u100 Z1866 100),(R Z2778 u53 53),Z3818⟩,⟨(R u21 Z1080 21),(R u100 Z2056 100),(R u57 Z2919 57),Z4123⟩⟩,⟨⟨(R u1 Z90 1),Z1337,Z2372,Z3206⟩,⟨(R u14 Z478 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2592,Z3521⟩,⟨(R Z906 u17 17),(R u37 Z1913 37),Z2813,Z3911⟩,⟨(R u21 Z1133 21),(R (R Z2138 u44 44) u170 170),(R u121 Z2935 121),Z4150⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1481 85),Z2411,Z3262⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1732,Z2647,Z3632⟩,⟨Z968,(R u37 Z1972 37),Z2851,Z4035⟩,⟨Z1189,(R (R Z2192 u44 44) u171 171),(R u57 Z2952 57),Z1189⟩⟩,⟨⟨(R u79 Z335 79),Z1518,Z2437,Z3318⟩,⟨(R (R u14 Z694 14) u142 142),(R (R Z1788 u33 33) u36 36),(R u100 Z2683 100),Z3689⟩,⟨Z1026,Z2025,Z2887,(R (R Z4063 u27 27) u91 91)⟩,⟨Z1215,(R u37 Z2278 37),(R u57 Z3011 57),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,(R u14 Z2344 14),Z3168⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R Z1579 u15 15) u27 27),Z2547,Z3446⟩,⟨(R u79 Z812 79),(R u100 Z1870 100),Z2793,Z3825⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R u57 Z2923 57),Z4129⟩⟩,⟨⟨(R u1 Z103 1),Z1431,Z2382,Z3210⟩,⟨(R (R Z506 u76 76) u78 78),Z1637,Z2606,Z3545⟩,⟨Z923,(R u101 Z1936 101),Z2824,Z4017⟩,⟨(R Z1154 u151 151),Z2156,(R u121 Z2939 121),Z4164⟩⟩,⟨⟨(R u12 Z158 12),(R u14 Z1503 14),(R u79 Z2415 79),Z3294⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z1750 100),(R u60 Z2652 60),Z3641⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1986 101),(R Z2856 u117 117),Z4042⟩,⟨Z1193,Z2217,(R u57 Z2956 57),Z1193⟩⟩,⟨⟨(R u79 Z346 79),Z1527,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3323⟩,⟨(R u79 Z762 79),(R u100 Z1799 100),(R u100 Z2692 100),Z3696⟩,⟨Z1038,(R Z2034 u36 36),Z2899,Z4070⟩,⟨Z1221,(R u37 Z2291 37),(R u121 Z3039 121),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1227,Z2329,(R u57 Z3117 57)⟩,⟨Z403,Z1541,Z2483,Z3352⟩,⟨(R u14 (R u12 Z788 12) 14),Z1811,Z2766,Z3756⟩,⟨(R u21 Z1050 21),Z2047,Z2909,Z4078⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1314 u28 28) u154 154),(R u14 Z2349 14),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u79 Z1589 79),(R Z2563 u178 178),Z3498⟩,⟨Z896,Z1905,(R Z2801 u117 117),Z3901⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),(R u57 Z2928 57),Z4137⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1452 21),Z2390,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),Z1656,(R Z2619 u179 179),Z3604⟩,⟨(R Z930 u81 81),Z1958,Z2838,Z4025⟩,⟨(R u85 Z1168 85),Z2167,(R u121 Z2944 121),(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1511,(R u79 Z2421 79),Z3305⟩,⟨(R (R Z669 u69 69) u78 78),Z1756,(R u60 Z2662 60),Z3651⟩,⟨Z995,(R u101 Z1997 101),Z2863,(R (R Z4050 u27 27) u91 91)⟩,⟨Z1200,Z2222,(R u121 Z2981 121),Z1200⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1245 57),Z2335,(R u121 Z3138 121)⟩,⟨(R u1 Z417 1),Z1553,Z2487,Z3375⟩,⟨(R u14 Z792 14),(R u100 Z1850 100),Z2771,Z3811⟩,⟨Z1076,Z2051,(R u57 Z2916 57),Z4117⟩⟩,⟨⟨(R u65 Z70 65),Z1331,Z2366,Z3200⟩,⟨(R u12 Z474 12),Z1608,Z2589,Z3506⟩,⟨Z901,(R u37 Z1909 37),Z2806,Z3908⟩,⟨Z1129,(R u121 Z2109 121),(R u121 Z2932 121),Z4144⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1462 21),(R Z2406 u15 15),Z3259⟩,⟨(R u12 Z567 12),Z1729,Z2644,Z3611⟩,⟨Z946,(R u37 Z1969 37),Z2842,Z4032⟩,⟨Z1182,Z2181,(R u60 (R u57 Z2949 57) 60),Z1182⟩⟩,⟨⟨(R u79 Z331 79),Z1515,(R u79 Z2427 79),(R Z3315 u124 124)⟩,⟨(R u14 Z690 14),Z1782,Z2677,Z3666⟩,⟨(R (R Z1014 u28 28) u148 148),Z2011,(R (R Z2881 u64 64) u184 184),(R (R Z4057 u27 27) u91 91)⟩,⟨Z1206,(R u100 Z2260 100),(R u60 (R u57 Z3001 57) 60),Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1280 121),Z2341,Z3158⟩,⟨(R u65 Z443 65),(R Z1575 u27 27),(R u121 Z2516 121),Z3427⟩,⟨(R u12 Z796 12),(R u100 Z1867 100),Z2790,Z3820⟩,⟨(R u21 Z1081 21),Z2057,(R u57 Z2920 57),Z4124⟩⟩,⟨⟨(R u1 Z91 1),Z1338,(R Z2377 u78 78),Z3207⟩,⟨Z479,(R (R Z1630 u64 64) u160 160),Z2593,Z3522⟩,⟨(R Z908 u17 17),(R u101 Z1932 101),Z2814,Z3914⟩,⟨(R u21 Z1140 21),(R (R Z2140 u44 44) u170 170),(R u121 Z2936 121),Z4152⟩⟩,⟨⟨(R u12 Z149 12),Z1496,(R u79 Z2412 79),Z3263⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u36 36),Z2648,Z3633⟩,⟨Z969,(R u37 Z1974 37),Z2852,Z4039⟩,⟨Z1190,(R (R Z2193 u44 44) u171 171),(R u57 Z2953 57),Z1190⟩⟩,⟨⟨Z336,(R u14 Z1519 14),Z2439,Z3319⟩,⟨(R (R u14 Z695 14) u142 142),(R u100 Z1796 100),(R u100 Z2685 100),Z3690⟩,⟨Z1027,Z2026,Z2888,(R (R Z4064 u27 27) u91 91)⟩,⟨Z1216,(R u37 Z2281 37),(R u57 Z3013 57),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1309 u28 28) u154 154),(R u14 Z2345 14),Z3178⟩,⟨(R u12 Z462 12),(R u79 Z1582 79),Z2548,Z3489⟩,⟨(R u79 Z813 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2794,Z3854⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R u57 Z2924 57),Z4131⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2383,Z3211⟩,⟨(R (R Z507 u76 76) u78 78),Z1646,Z2613,Z3547⟩,⟨Z924,(R u101 Z1937 101),(R Z2827 u53 53),(R (R Z4018 u27 27) u91 91)⟩,⟨(R u85 Z1156 85),Z2161,(R u121 Z2940 121),Z4167⟩⟩,⟨⟨(R Z164 u36 36),Z1504,Z2416,Z3298⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1752 100),Z2654,Z3642⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1987 101),(R Z2858 u117 117),Z4043⟩,⟨Z1195,Z2218,(R u121 Z2977 121),Z1195⟩⟩,⟨⟨Z353,Z1530,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨(R u79 Z772 79),(R u100 Z1800 100),(R Z2695 u124 124),Z3750⟩,⟨Z1040,(R u100 Z2042 100),Z2901,Z4071⟩,⟨Z1222,(R u101 Z2304 101),Z3105,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
