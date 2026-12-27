import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2614024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (lf 423372451980984342) (lf 140200686117051) (lf 68725987057749)) (node (node (lf 84122371432581) (lf 3162467) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427527) (lf 118211393151111) (lf 436900847076114464)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (lf 12819226767) (lf 7449731087) (lf 136904835915977)) (node (lf 18143619751945) (lf 8254890043) (lf 47834259308566) (lf 68727664902236))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (lf 35736342732817) (lf 35738289045536) (lf 121510733455517)) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 110514274869385) (lf 123709622460577)) (node (node (lf 46732801155093) (lf 116561118134336) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783057) (lf 53331750395921) (lf 1957999)) (node (lf 972865490711134356) (lf 35738222026805) (lf 119311441764505) (lf 1139548160517701820))) (node (node (node (lf 4764917767) (lf 3244349) (lf 4764917767) (lf 4764917767)) (lf 123708011454617) (lf 46734412161093) (lf 9298167940976408625308)) (node (node (lf 113261375774854) (lf 138548129792016) (lf 113261375774854) (lf 113261375774854)) (lf 4094009381) (lf 1695949) (lf 129757943185604)) (node (node (lf 117108525703317) (lf 117661971955796) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 1008921229322158224) (lf 811059)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 136903761928345) (lf 1148555359906676926))) (node (node (node (lf 40134925950983) (lf 3195211) (lf 40134925950983) (lf 40134925950983)) (lf 11611185285) (lf 47834058006599) (lf 8523604055)) (node (node (lf 7674638256168252850316) (lf 98966515908636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 15906513101) (lf 128108608413863)) (node (node (lf 1677910023) (lf 139653010145376) (lf 1677910023) (lf 1677910023)) (lf 103366241173652) (lf 51132995510293) (lf 2056315)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 16846135515) (lf 3162371)))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 1106053) (lf 1106053)) (lf 2214830097) (lf 17114325179) (lf 68725987057693)) (node (node (lf 110511187370117) (lf 3342691) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 1035941177416278150) (lf 53332488618016)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 16040730831) (lf 16712016041)) (node (lf 17593863946248) (lf 8254873627) (lf 122610110881943) (lf 68726725247036))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (lf 53328528744465) (lf 106115691323553) (lf 123709890928797)) (node (node (lf 112711552868493) (lf 83572547584016) (lf 112711552868493) (lf 112711552868493)) (lf 385069) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 46732801122309) (lf 1572928) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 12396576851988690042896) (lf 1648378493358686254)) (node (lf 1946378259) (lf 68723570860085) (lf 136903762043081) (lf 69827176546366))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (lf 1351717) (lf 117111747322053) (lf 6510338139)) (node (node (lf 18143082815497) (lf 98966247473176) (lf 18143082815497) (lf 18143082815497)) (lf 3984766962290204639244) (lf 1679437) (lf 129757942939812)) (node (node (lf 99516339626117) (lf 136353669906516) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 6107603027) (lf 2056403)) (node (lf 51129505521685) (lf 139101174472891) (lf 9150562459341049888920) (lf 141304358969569))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (lf 25841275035655) (lf 56629748359175) (lf 123710025162959)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 15906611405) (lf 1071984270166999206)) (node (node (lf 5838659591) (lf 2031736) (lf 5838659591) (lf 5838659591)) (lf 12819259543) (lf 50583239688212) (lf 8523833435)) (node (lf 4228128795) (lf 9298023808194401632412) (lf 14967070875) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3326241) (lf 1089541) (lf 1089541)) (lf 4362346521) (lf 35738356260913) (lf 68725718491165)) (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277372964) (lf 44535120453701) (lf 141302345490649)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605737) (lf 13893165199) (lf 1941613)) (node (lf 119307817394327) (lf 12685107355) (lf 999917878962176198) (lf 139105067180221))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (lf 88521223381137) (lf 141300197728433) (lf 139103053717709)) (node (node (lf 918828892453732493) (lf 105562780467216) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433773) (lf 8560226109437932765320) (lf 1859683)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912512144) (lf 123709085573265) (lf 131407143362735)) (node (lf 10404369013426366930962) (lf 68723839311925) (lf 136904298930389) (lf 141304358756543))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (lf 1315079681447600132) (lf 117111478853765) (lf 69825498701903)) (node (node (lf 2951695242168969052172) (lf 117657945423896) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 15906250925) (lf 6241755205) (lf 56631493189671)) (node (node (lf 6641530511650192507012) (lf 126458199326806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 14430150867) (lf 1728691)) (node (lf 88521223397525) (lf 106115557138605) (lf 6376104027) (lf 141304224751809))) (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1324114368627269638) (lf 12027736550504854511622) (lf 140202699579599)) (node (node (lf 5570224147) (lf 136349911810076) (lf 5570224147) (lf 5570224147)) (lf 4058562945784431820814) (lf 1695823) (lf 1908841)) (node (node (lf 118207768879239) (lf 139654620758136) (lf 118207768879239) (lf 118207768879239)) (lf 12752142486) (lf 972894631594852500) (lf 17114833147)) (node (lf 6375858209) (lf 69823350956091) (lf 1810525) (lf 3350935)))) (node (node (node (node (lf 4630618117) (lf 3260709) (lf 4630618117) (lf 4630618117)) (lf 6510092321) (lf 292768064666468384) (lf 123709890978005)) (node (node (lf 7379454317793297612932) (lf 3309935) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128104447402121) (lf 468414498119122952) (lf 141302345490593)) (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 1712209) (lf 16980484269)) (node (lf 119307280490633) (lf 12550824091) (lf 999917328870719638) (lf 139104127525053))) (node (node (node (lf 1543577607) (lf 3227955) (lf 1543577607) (lf 1543577607)) (lf 123705863938193) (lf 9445602264933595480224) (lf 9298167940976811344076)) (node (node (lf 96216999387271) (lf 123154966773776) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 647245) (lf 15906709701)) (node (node (lf 117108525670547) (lf 1638472) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 123709085524113) (lf 1007715)) (node (lf 102265051635858) (lf 33538661785629) (lf 136903762026649) (lf 1153061709118554334))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 13758931077) (lf 6376087639)) (node (node (lf 114910844690577) (lf 136349643374616) (lf 114910844690577) (lf 114910844690577)) (lf 15906349229) (lf 6241755149) (lf 468430992672604198)) (node (node (lf 7822230220957885309060) (lf 126458870415456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 32988905898004) (lf 14430134419) (lf 17181909224)) (node (lf 121506572181645) (lf 139101174472877) (lf 8255168603) (lf 1157564759124410560))) (node (node (node (lf 92918464454791) (lf 3277149) (lf 92918464454791) (lf 92918464454791)) (lf 11342766215) (lf 127008023060679) (lf 1843297)) (node (node (lf 12013707411) (lf 105564391079976) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 6375989319) (lf 66527500509225)) (node (lf 963853893275631750) (lf 1531963) (lf 52232641470535) (lf 17114816699)) (node (lf 4228046863) (lf 8523341883) (lf 68725718605909) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (lf 423372451980984334) (lf 12953575599) (lf 53332555767837)) (node (node (lf 92918464454789) (lf 3195235) (lf 92918464454789) (lf 92918464454789)) (lf 15503515783) (lf 127007486173319) (lf 53332622934048)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 4058707078566841466894) (lf 136904835915945)) (node (lf 144128933447761928) (lf 4228341811) (lf 51682885550102) (lf 68727664902204))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (lf 53328528777233) (lf 35738154827808) (lf 139103053766813)) (node (node (lf 95117487743109) (lf 3277179) (lf 95117487743109) (lf 95117487743109)) (lf 1044928033423917192) (lf 119310502125705) (lf 141302345441441)) (node (node (lf 29139004465157) (lf 117660629778496) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766697) (lf 53331750363153) (lf 69826438291535)) (node (lf 972861642219094152) (lf 35738222026781) (lf 123709622509769) (lf 1153060608667254972))) (node (node (node (lf 4765048839) (lf 3277117) (lf 4765048839) (lf 4765048839)) (lf 123708011454609) (lf 46734143692805) (lf 1826911)) (node (node (lf 1187857) (lf 139647641436176) (lf 1187857) (lf 1187857)) (lf 3020201997) (lf 1794253) (lf 129757943185572)) (node (node (lf 99516071190661) (lf 123159530176596) (lf 99516071190661) (lf 99516071190661)) (lf 1532083) (lf 1008921229187940496) (lf 679987)) (node (lf 33537051025429) (lf 95509714830349899919622172) (lf 9150593986187843240136) (lf 141304359002361))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 22541666164741) (lf 22541666164741)) (lf 12148056197) (lf 56630151028807) (lf 8523604047)) (node (node (lf 7674638256168252850312) (lf 105563585773596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 14832738501) (lf 127008828350631)) (node (node (lf 5838675991) (lf 1884262) (lf 5838675991) (lf 5838675991)) (lf 99517749035156) (lf 50583239802948) (lf 8523849851)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 14832853147) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (lf 4362346525) (lf 17114325167) (lf 68725718556749)) (node (node (lf 110512261111941) (lf 3178861) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 1035945575462789254) (lf 141302345490653)) (node (node (lf 15944596496403) (lf 105565196386356) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 14027448463) (lf 15638012073)) (node (lf 17593863929864) (lf 4501284810151336230938) (lf 119311441649815) (lf 141304224768237))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (lf 53330676293657) (lf 141300197744817) (lf 139103322218701)) (node (node (lf 112710479093893) (lf 85771570872336) (lf 112710479093893) (lf 112710479093893)) (lf 483373) (lf 119310502109321) (lf 9445746397716005126304)) (node (node (lf 83417800140907063963435012) (lf 136352327729216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 864788446912544936) (lf 12396644407632502292496) (lf 1648386740299874350)) (node (lf 3959660571) (lf 68723570860061) (lf 119311441666201) (lf 69827176415294))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (lf 29140078370853) (lf 13758963909) (lf 53332690001999)) (node (node (lf 26940249612297) (lf 105563317338136) (lf 26940249612297) (lf 26940249612297)) (lf 11879686309) (lf 5436448837) (lf 1892455)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834789) (lf 5704933395) (lf 2056371)) (node (lf 51129237020685) (lf 103916399665309) (lf 9150593986187843141784) (lf 141304358969537))) (node (node (node (lf 40133852274697) (lf 3178833) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 56630687948871) (lf 140202833862871)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (lf 3154436111) (lf 14832738445) (lf 1044962122311188646)) (node (node (lf 10268893331) (lf 2064508) (lf 10268893331) (lf 10268893331)) (lf 12013854871) (lf 117112149942421) (lf 8523833403)) (node (lf 2214780943) (lf 9298010295745849426076) (lf 14698569883) (lf 3260675)))) (node (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (lf 6509830169) (lf 35738356260897) (lf 105180088500219139439820828)) (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (lf 468396903785332744) (lf 40136939708425) (lf 123710025179297)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 26941055115281) (lf 16040845519) (lf 200119438647372)) (node (lf 119307280507017) (lf 16845873339) (lf 999917878962176150) (lf 141304224653533))) (node (node (node (lf 13221798021) (lf 3178801) (lf 13221798021) (lf 13221798021)) (lf 106113677893785) (lf 869299194305052832) (lf 121510330736797)) (node (node (lf 918828892453707908) (lf 109960827043856) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 8560262138234951729288) (lf 23757373539)) (node (node (lf 99516071190675) (lf 117661166649416) (lf 99516071190675) (lf 99516071190675)) (lf 864788446778294416) (lf 123709085556937) (lf 139654017630414)) (node (lf 102814874558611) (lf 35738221912093) (lf 123709622493337) (lf 140204578824415))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (lf 99517413531813) (lf 13490495621) (lf 6510338127)) (node (node (lf 2951695242168969035784) (lf 123155503644696) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12684992677) (lf 7315497029) (lf 61029808136231)) (node (node (lf 7822122132367603810436) (lf 1753174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 32988906012708) (lf 14698586323) (lf 137454121795762)) (node (lf 103914654638235) (lf 106115557138589) (lf 8255152219) (lf 141304224555201))) (node (node (node (lf 79791760533807327459983364) (lf 3178845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745435815) (lf 118211393167559) (lf 1008928926708973774)) (node (node (lf 3025491222364862709779) (lf 138548935098396) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702695) (lf 5436465223) (lf 66527500755017)) (node (node (lf 14429659287) (lf 139654889193596) (lf 14429659287) (lf 14429659287)) (lf 11946737814) (lf 990909030104334484) (lf 16980599003)) (node (lf 1812127759) (lf 4362592303) (lf 53332555817045) (lf 3178761)))) (node (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (lf 18143888220177) (lf 35738289143856) (lf 139103322218715)) (node (node (lf 7379454317793767399558) (lf 3342703) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 97318121808009) (lf 468418346611163144) (lf 141302345474265)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 11215908654132681342992) (lf 53331750412361) (lf 15906480301)) (node (lf 119307817394313) (lf 16845856923) (lf 123709622509781) (lf 1153060609606910172))) (node (node (node (lf 4764803079) (lf 3309875) (lf 4764803079) (lf 4764803079)) (lf 123708011454621) (lf 1153027620231053472) (lf 8265136760400524181660)) (node (node (lf 113809185431687) (lf 126453501706256) (lf 113809185431687) (lf 113809185431687)) (lf 3288703013) (lf 745549) (lf 15906709669)) (node (node (lf 117110136283283) (lf 136352864600136) (lf 117110136283283) (lf 117110136283283)) (lf 1378133375302656018) (lf 1008921229322191048) (lf 1007699)) (node (lf 119857237680274) (lf 68723570810925) (lf 136904298930377) (lf 1153061709118554302))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 13745036271623) (lf 13745036271623)) (lf 12148088997) (lf 14295801989) (lf 8523604059)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 7315496973) (lf 495453140528185382)) (node (node (lf 1237015) (lf 1835104) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 14698569875) (lf 17181909208)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 8255135771) (lf 1157564759124213952))) (node (node (node (lf 92919001325703) (lf 3293533) (lf 92919001325703) (lf 92919001325703)) (lf 15503532199) (lf 118210990497927) (lf 53332690051153)) (node (node (lf 14161191059) (lf 109962437656616) (lf 14161191059) (lf 14161191059)) (lf 12819226791) (lf 7449731143) (lf 16712016103)) (node (lf 1253401) (lf 4228358203) (lf 52232641372183) (lf 1144052860663316666)) (node (lf 6375530511) (lf 8523341871) (lf 51133398294557) (lf 3244303))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 155655) (lf 155655)) (lf 1318945) (lf 17114341567) (lf 68725987057741)) (node (node (lf 110510650499205) (lf 3228003) (lf 110510650499205) (lf 110510650499205)) (lf 1035923583082487942) (lf 127008023044231) (lf 436900847076114464)) (node (node (lf 14161240211) (lf 1376296) (lf 14161240211) (lf 14161240211)) (lf 16040452239) (lf 14027448519) (lf 128108608430249)) (node (lf 17593863946260) (lf 8254906427) (lf 119311441748167) (lf 68727664771132))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (lf 53330676293661) (lf 106115691421873) (lf 123709890928845)) (node (node (lf 95118293082253) (lf 3309947) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957384) (lf 128106595147913) (lf 9445746397716005191888)) (node (node (lf 46731190509573) (lf 123158187999296) (lf 46731190509573) (lf 46731190509573)) (lf 97318390276241) (lf 12396644407632502292552) (lf 69826438291503)) (node (lf 972865490711134344) (lf 68723839311931) (lf 136904298930391) (lf 2089087))) (node (node (node (lf 9597689991) (lf 3326269) (lf 9597689991) (lf 9597689991)) (lf 1008894837687255184) (lf 1459208065542299652) (lf 53332690034775)) (node (node (lf 9346855575561) (lf 85772107743256) (lf 9346855575561) (lf 9346855575561)) (lf 7315234853) (lf 1794255) (lf 127558517031076)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 1466515) (lf 1728595) (lf 67076786634802)) (node (lf 51129237069845) (lf 106115557187765) (lf 8265118743802991411352) (lf 141304359002337))) (node (node (node (lf 40133852209157) (lf 3260747) (lf 40133852209157) (lf 40133852209157)) (lf 810742502202318980) (lf 56630687899719) (lf 123710025195735)) (node (node (lf 7674638256168252833928) (lf 109961632350236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 15906480325) (lf 131407143297191)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 846776247694688404) (lf 50583239802900) (lf 8389615707)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 14967070931) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3326235) (lf 1204359) (lf 1204359)) (lf 6509830173) (lf 1144019871287689390) (lf 51132995575837)) (node (node (lf 92919001391241) (lf 3195245) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 1035945575865442438) (lf 123710025212065)) (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 26941189333009) (lf 14966972615) (lf 136904835670185)) (node (lf 88520954929301) (lf 12819341499) (lf 118211661586583) (lf 141304224768189))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (lf 53330676293649) (lf 141300197744801) (lf 123709890863261)) (node (node (lf 112711552966797) (lf 92368640737296) (lf 112711552966797) (lf 112711552966797)) (lf 483375) (lf 8560262142083443769540) (lf 9445746397715736690848)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 797232803100295312) (lf 123709085573321) (lf 140203773452495)) (node (lf 6107144219) (lf 35738221977645) (lf 136903762043033) (lf 69826371108926))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (lf 29139809902597) (lf 112713432342661) (lf 69825498701911)) (node (node (lf 2951623176328392572936) (lf 109961363914776) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12685025453) (lf 6241787981) (lf 61029942616135)) (node (node (lf 117110136348821) (lf 139652204838996) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 6107619411) (lf 1859795)) (node (lf 2213753419977885646860) (lf 139100906021045) (lf 9150593986187708924056) (lf 141304358772929))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 40134926016521) (lf 40134926016521)) (lf 56627600613383) (lf 56630687883271) (lf 140202833862863)) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 15906480269) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 2080894) (lf 118207768879251) (lf 118207768879251)) (lf 12819161239) (lf 990910679573217476) (lf 8255135803)) (node (lf 4228128791) (lf 1564735) (lf 16846119067) (lf 3293443)))) (node (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (lf 4362346513) (lf 35738356162593) (lf 105181121531399715726917660)) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277372936) (lf 44535120453641) (lf 141302345490641)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 14966972559) (lf 200118431744044)) (node (lf 88520954912905) (lf 12819325083) (lf 972895731106496662) (lf 141304224653501))) (node (node (node (lf 7231862348606289805445) (lf 3211569) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863938201) (lf 1153027620231151792) (lf 139103053717661)) (node (node (lf 3154255887) (lf 116557896908816) (lf 3154255887) (lf 3154255887)) (lf 1532079) (lf 8560262142083443769480) (lf 1892579)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 114912724066449) (lf 131407076245678)) (node (lf 120407060603027) (lf 68723839311917) (lf 136903762026697) (lf 140204578824383))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (lf 95119098552453) (lf 14295867589) (lf 8523620447)) (node (node (lf 114909770817679) (lf 126454038577176) (lf 114909770817679) (lf 114909770817679)) (lf 11611185293) (lf 5167947789) (lf 495453140528414790)) (node (node (lf 7822230220957885309074) (lf 138552827412566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 32988906012692) (lf 14295916691) (lf 2039929)) (node (lf 103914654638229) (lf 139101174472885) (lf 6241869851) (lf 141303956119745))) (node (node (node (lf 79791760605864921497911300) (lf 3195229) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218610196615) (lf 127007486189767) (lf 1144037465621479630)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 6376005711) (lf 66527500754985)) (node (lf 14429642899) (lf 12752044182) (lf 990910679573102740) (lf 16980598971)) (node (lf 4228079639) (lf 69823350956079) (lf 68725987057755) (lf 3211529)))) (node (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (lf 35736342732825) (lf 35738289143840) (lf 123709890977949)) (node (node (lf 7379454317793767399556) (lf 3252619) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 792726454291169416) (lf 468418346611146760) (lf 123709890961569)) (node (node (lf 29138736029701) (lf 139650057355316) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 53331750412305) (lf 139104127393965)) (node (lf 720660063086346376) (lf 9224227824150620029082) (lf 119311441764553) (lf 1153060609606910140))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (lf 106113677861009) (lf 1153027620096835744) (lf 9298167940976811344028)) (node (node (lf 113811198713999) (lf 1179664) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 745551) (lf 15637979301)) (node (node (lf 86321931657349) (lf 138551887888456) (lf 86321931657349) (lf 86321931657349)) (lf 1482931) (lf 941365585509941392) (lf 1007667)) (node (lf 119859250954395) (lf 68723570810909) (lf 123709622395033) (lf 1153061709118423230))) (node (node (node (lf 22541666164743) (lf 3342663) (lf 22541666164743) (lf 22541666164743)) (lf 11342749829) (lf 954875284611965060) (lf 69825364418639)) (node (node (lf 7674566190327676371080) (lf 139648178307096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 14027432133) (lf 131407277777095)) (node (node (lf 1677910035) (lf 136354475212896) (lf 1677910035) (lf 1677910035)) (lf 103915996881045) (lf 981902380739747986) (lf 16712007896)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 4501428942933745877018) (lf 1157564758855778496))) (node (node (node (lf 110511187370119) (lf 3342685) (lf 110511187370119) (lf 110511187370119)) (lf 127004935774343) (lf 127007083520135) (lf 53332690051105)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 11745419407) (lf 5302181903) (lf 15638257865)) (node (lf 18143619768341) (lf 4094124083) (lf 51682885648454) (lf 2072701)) (node (lf 6375858199) (lf 11732696719620923932718) (lf 68725718605853) (lf 3293455))))) (node (node (node (node (node (lf 141838207991812) (lf 3293461) (lf 141838207991812) (lf 141838207991812)) (lf 2214830105) (lf 140200686117039) (lf 53332555702301)) (node (node (lf 92919001325701) (lf 3309923) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 963883583378350214) (lf 53332622835744)) (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715618958) (lf 14966989007) (lf 16712016073)) (node (lf 13745371906056) (lf 3959840795) (lf 122610110881991) (lf 563017030879117372))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (lf 35736342700049) (lf 106115691421857) (lf 139103322218709)) (node (node (lf 112710479126669) (lf 3342715) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915941000) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 46732801187861) (lf 126456722931776) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 101553310987325458780586000) (lf 61029808201775)) (node (lf 972865490711117960) (lf 33539064504349) (lf 123709622509721) (lf 69827176546398))) (node (node (node (lf 10134560903) (lf 3244351) (lf 10134560903) (lf 10134560903)) (lf 1008911880453062800) (lf 1459212463857246212) (lf 69825498701915)) (node (node (lf 26939175854089) (lf 92369177608216) (lf 26939175854089) (lf 26939175854089)) (lf 7315365933) (lf 14631420108) (lf 129757540286628)) (node (node (lf 117110136316053) (lf 1736788) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 5839167571) (lf 2056419)) (node (lf 33537319477269) (lf 106115557187741) (lf 9150593986187843240088) (lf 141304359002305))) (node (node (node (lf 40134925950981) (lf 3293515) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 47833655336967) (lf 140202833862875)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 13758931085) (lf 1071984270166999238)) (node (node (lf 5838659603) (lf 139653412798566) (lf 5838659603) (lf 5838659603)) (lf 103366241058964) (lf 46734747664404) (lf 8389615675)) (node (lf 2214813719) (lf 9298023808194401697964) (lf 16846151899) (lf 3227907)))) (node (node (node (node (lf 9798992004) (lf 3244321) (lf 9798992004) (lf 9798992004)) (lf 2214797329) (lf 1581121) (lf 68725718556701)) (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (lf 216195324652584968) (lf 1646665) (lf 123710025179345)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622097) (lf 16040714439) (lf 1117020816129196200)) (node (lf 119307280507029) (lf 12685107379) (lf 122609976533143) (lf 139105067180253))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (lf 87046201075363972785569808) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 918828891648401540) (lf 98965710602256) (lf 918828891648401540) (lf 918828891648401540)) (lf 163831125229612) (lf 7969930299079227113608) (lf 9445746396616225063072)) (node (node (lf 83418980840616371454885892) (lf 139650862661696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 864788446912544912) (lf 114912858284177) (lf 140203773452463)) (node (lf 6107389979) (lf 35738221977629) (lf 123709622493385) (lf 141304358887615))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (lf 1315075283132653572) (lf 14295834821) (lf 6510338135)) (node (node (lf 2951695233922430500872) (lf 116558433779736) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686285) (lf 7315529805) (lf 61029808365639)) (node (node (lf 117110136283269) (lf 123159664394326) (lf 117110136283269) (lf 117110136283269)) (lf 29140480991253) (lf 5839151123) (lf 1859763)) (node (lf 3394471143134332141580) (lf 139100906021021) (lf 1794139) (lf 141304224751841))) (node (node (node (lf 40134926082057) (lf 3293521) (lf 40134926082057) (lf 40134926082057)) (lf 1324083581899038726) (lf 12027736546106405347334) (lf 140202699612375)) (node (node (lf 3422740499) (lf 1277980) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 8707854109071898083468) (lf 1071983720075411622)) (node (node (lf 10268893319) (lf 138555109113976) (lf 10268893319) (lf 10268893319)) (lf 12752142502) (lf 990910679573217428) (lf 13946306041455445753914)) (node (lf 6375612439) (lf 4362592315) (lf 9224371956933029675162) (lf 3326211)))) (node (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (lf 6509830161) (lf 35738221944865) (lf 105181121517887267174711324)) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468400752277356552) (lf 468418346611163204) (lf 123710025113761)) (node (node (lf 15944596496389) (lf 1474612) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 16040714383) (lf 16980484301)) (node (lf 119307817394325) (lf 16845889723) (lf 999917878962077846) (lf 141304224522429))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 1153027620231151776) (lf 139103053652125)) (node (node (lf 9961593105863934074886) (lf 117657408552976) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12483674284) (lf 8560262142083443753096) (lf 15906660517)) (node (node (lf 99516339626131) (lf 126457259802696) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 123709085556881) (lf 139654017433774)) (node (lf 120409073868947) (lf 68723839311901) (lf 119311307448473) (lf 140203773386943))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611218085) (lf 117111747289221) (lf 69825364451415)) (node (node (lf 97316510998665) (lf 1245208) (lf 97316510998665) (lf 97316510998665)) (lf 15906218149) (lf 7315628109) (lf 495453140528414758)) (node (node (lf 7822230220957683957892) (lf 139652339056726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 29140413874196) (lf 14698602707) (lf 140754200363224)) (node (lf 121506840682645) (lf 106115557073053) (lf 6376087635) (lf 1157564759124410592))) (node (node (node (lf 84122371432583) (lf 3244381) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 113812943986823) (lf 1144036915530088654)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 11879702671) (lf 7449747535) (lf 57731273269289)) (node (lf 14429642887) (lf 104465551376534) (lf 1761367) (lf 17114816731)) (node (lf 6375858203) (lf 8523358271) (lf 53332555816989) (lf 3326217)))) (node (node (node (node (lf 4630814725) (lf 3162407) (lf 4630814725) (lf 4630814725)) (lf 53328528777241) (lf 292768064666468384) (lf 139103053766869)) (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1044931881915957412) (lf 119310502125765) (lf 141302345441489)) (node (node (lf 46730922074117) (lf 109964048269376) (lf 46730922074117) (lf 46730922074117)) (lf 97318524493969) (lf 53331750395977) (lf 138554371571884)) (node (lf 7969714099905612644488) (lf 1548349) (lf 136903762043093) (lf 1153060609606779068))) (node (node (node (lf 2617434119) (lf 3195197) (lf 2617434119) (lf 2617434119)) (lf 123705863905425) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 113261375783055) (lf 136349106503696) (lf 113261375783055) (lf 113261375783055)) (lf 7315267629) (lf 181425459019852) (lf 15906414757)) (node (node (lf 99516339658901) (lf 139651399532616) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 1008921229322190992) (lf 811091)) (node (lf 119859250946194) (lf 68723570745373) (lf 136904298930329) (lf 1153061708313116862))) (node (node (node (lf 40133852209159) (lf 3162443) (lf 40133852209159) (lf 40133852209159)) (lf 12148121765) (lf 1630279) (lf 6376054863)) (node (node (lf 7674638247921714299016) (lf 92369446043676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 14832771277) (lf 131407277777063)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 103366241173668) (lf 1744981) (lf 140754200363224)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 14967087323) (lf 1157563659344150720))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (lf 15503581351) (lf 127008023109831) (lf 53332622934096)) (node (node (lf 12013723795) (lf 117659019165736) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 7449862223) (lf 15638257833)) (node (lf 13745439023113) (lf 4094124059) (lf 51682885648406) (lf 68727731888189)) (node (lf 279240770828025870) (lf 12953575611) (lf 53332555767885) (lf 3326223))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15f24bac4650af9 0xdc24bbc46b0c96 0x9641b34979867a 0x1d8c3d5497b8292) (w 0x25fe2a3857e92fb 0x26063c0873b0ac5 0x10062008407056d 0x1aba4c1c73b0f55)) (q (w 0x139c05749858f9a 0x26263278582930f 0xd824c5c12106a9 0x19c42c8498d87a6) (w 0x264617f8376931f 0xd924c9c74f0dd1 0x26563a8856b04b6 0x131c05980bb01bd))) (q (q (w 0x26663a487b8932f 0x7460e880f70371 0x7740f28391037d 0x26763a1857e9337) (w 0x15ba4cfc139001d 0x1e6a4d0c79b0e92 0x151c2b249a38ee2 0x4cc0a1800e934b)) (q (w 0x26a63b18784934f 0x26ae33484730b2d 0x53c4d6c4510ae1 0x26c608c8354935f) (w 0x268a4c4c1631311 0x170449849b38f86 0x16dc4a449b58b72 0x233a4dac9b51276)))) (q (q (q (w 0x26d446c88cd0b6a 0x17042df8934936b 0x25742de893a936f 0x16ec46949b7936e) (w 0x26e64db88d9119a 0x26ee3b887c70f3d 0x21824dec1470add 0x1dc43cf49bf9142)) (q (w 0x270e1ea89ba9383 0x1e7a4e2c7cd0d51 0x271e3e2877107be 0x272649a85b71285) (w 0x27242de85b31261 0x24d42d5894e9393 0x169c2de89329397 0x11ec02b49cb9396))) (q (q (w 0x233438388d8939b 0x23e4385891e939f 0x247c2db892093a3 0x275638586c093a7) (w 0x1e9a4ebc4790b29 0x276e2be89d98e76 0x24924eec4490ad9 0x25824efc91f0b7a)) (q (w 0x1e724f0c93f0b7a 0x11ec2cb49e38ee2 0x27024f3c66b13cb 0xc8c15b49e98f8a) (w 0x27b6224857493d7 0x27be47285bd11d5 0x27c648b8147128d 0x12fc417887f10cd))))) (q (q (q (q (w 0xd041b049f3855e 0x3a4fbc13b13eb 0x14044ed49f98276 0x1c343ae450189fa) (w 0x27f623d800e93f7 0xdc24ffc25306cd 0xf543cf4a0187da 0xabc3f888309407)) (q (w 0x28162a8856e9063 0x1e7a503c27906e9 0x1dd415b4a0987c2 0x28361f684209417) (w 0x131a507c6350add 0x12d2508c6210c66 0xada509c4b309ba 0x4e42ba4a158596))) (q (q (w 0x3a50bc4490c66 0xf841b04a19868a 0x287613983749437 0x1d6250fc409056d) (w 0x9044854a218f86 0x8cc4924a239226 0x1a643cf4a25846a 0x28a62a38566944f)) (q (w 0x67a4f2c66513c9 0x1da43d54a2b846a 0x28be3a88372945b 0x131a518c7730bdd) (w 0x1d0c2b34a338c46 0x20be41782ae946b 0xa9251bc5e30d51 0x282251cc70504fa)))) (q (q (q (w 0x28641b94a098c5e 0x28f613d847d1477 0x28fe2ad81b50bdd 0x3a50dc33d1435) (w 0x290e0b78a4182d6 0x291611983db0879 0x27e2523c45b001d 0x115426349f9829e)) (q (w 0x292e30487849493 0x27b2526c4e9098d 0x113c2b84a4f8c66 0x294e047819e94a3) (w 0x137452ac4e10d81 0x11542b64a578a76 0x4f40d34a59898e 0x2976272871e94b7))) (q (q (w 0x131a52fc44f0d89 0x1d0c1aa4a618aa6 0x2996327857c94c7 0x1a0a533c0f5001d) (w 0x26fc4494a698432 0x10824dfc729097e 0x29b610c8a6b87ee 0x22a2537c7710f71)) (q (w 0x22743f34a7180da 0x29d6003882d14e7 0x217c3f1884b088d 0xb5c38f4a77897e) (w 0xa9a53cc6c10d8a 0x29ee38f82d105ae 0x15ca53ec3df056d 0xf3453e4a7f8be2)))))) (q (q (q (q (q (w 0x1c539886294fb 0xe5c3bd4a73897e 0x2a061a2875306e2 0xd8a541c45b14f1) (w 0x19342be4a85867a 0x2a2632a8686950f 0x1b0a545c7170d81 0x1dd43a94a8d8e2e)) (q (w 0x97c1af4a8f868e 0xf3c1f182b69523 0x28ce31b8a32879f 0x1fba549c2fd0181) (w 0xd0408347ef8fe2 0x1b141688a5c8fe3 0x297612d86c3054e 0x1d4a54ac137001d))) (q (q (w 0x212c2224a978686 0x12fc42f8a998fc6 0x27d609b89f49537 0x15f254ec343056d) (w 0x1d8c3c04a9f8a8e 0x2a8e3b987529543 0x180c552c1270ac9 0x2aa621f86c4954f)) (q (w 0x1d62555c717098d 0x167c3ab4aad8dc2 0x2ac63bc82b6955f 0x84c559c1630311) (w 0x1bc5594ab580de 0x56c0c44ab7920a 0x2aee08d88e09573 0x2af636187110f01)))) (q (q (q (w 0x1f9e3f487e7000d 0x1fa638882490d91 0x2afe3c087110d81 0x10d2560c7630c02) (w 0x1592561c2fb05e6 0x10e2562c3570e86 0x1a0a563c2fb05e6 0x1a40c44ac98caa)) (q (w 0x2b3620787da9597 0x226a567c3b10f09 0x56c0c24ad19062 0x2b56269878095a7) (w 0x1f8c56bc88b0e29 0xdc256cc4bf10be 0x2b7613f8adb953a 0x3c22e84c31501))) (q (q (w 0x2a0636086c30066 0x1d4a56fc33d06bd 0xadc56e8343072e 0xd040074ae184fe) (w 0x2b9613b82b695c7 0x2af2573c121122d 0x162c5408ae105ae 0x1b8402a85450eba)) (q (w 0x1d8c3d2877d0dc6 0x2a0255ec55f08f2 0x2a063ae858b0b0a 0x2b8255ecabd0ac5) (w 0x1d7416b858b0b0a 0x2af421f86c10d8a 0x2af630086e30dc2 0x2b7a53aca75055d))))) (q (q (q (q (w 0x139422e4ae984be 0x1b0c362802715d7 0x2a0252ec25b14ba 0xc5c1474a8180aa) (w 0x241449c806f117a 0xbf417980df1252 0x1de43e582b7051f 0x137427387531502)) (q (w 0x117404c85590682 0x92412d825f001e 0x99c36086c30066 0x138414742fd80aa) (w 0x1de438f82b709da 0x1d4c4b682670f96 0x3c04c85590682 0x154124825f04c6))) (q (q (w 0xc454240998efa 0x26436284e508ba 0x2663be82fd14ba 0x2aa2147c1211589) (w 0x48414785690492 0xd5217ec601122e 0xec409087798e7a 0x26417e4a5d959e)) (q (w 0x235c37186e1157a 0x26655684790abe 0x1e0217ec82d055d 0x1262416c5650e76) (w 0x218c25f4a8180de 0x2aa61e282b690c7 0xf2e1ee83cb056d 0x1cec3c24abd91c6)))) (q (q (q (w 0x25aa577c56315db 0x2bce4b68af18f86 0x3c15b8559151d 0x992547c25d04ae) (w 0x28d41ab4af585a6 0x2be6090818a95ef 0x239257dc06f122e 0x46c4774afd8236)) (q (w 0x2c06017836095ff 0x2b82581c2d306c1 0x24141158afb04be 0x235c37189391252) (w 0x162c55687d108f2 0x1616370875d0b0a 0x9dc3718055151d 0x4841ab42778b0a))) (q (q (w 0x2a3e0908aba8b0b 0x131a55dc0a505b9 0x1c643d04afb951a 0x2a261098a88960b) (w 0x2c1e037806b1159 0x159a584c7190d85 0x2c245704b0b887e 0x2bea570c6e30dc2)) (q (w 0x162c5704afb8aae 0x1b8c3708afb0eba 0x87c4714ae188fe 0x1cf43d54afb8456) (w 0x9de13b8ae0961b 0x1f8e3f187e1000d 0x26604c827712d5 0x2a5213bc6030ac9))))))) (q (q (q (q (q (q (w 0xf2c56f8361005e 0x2a643f04ae1867a 0x180c34147e1800e 0x2c3e10f86829533) (w 0x160a54fc64d153d 0x117c4c44b1182b6 0x171424f8ac09627 0x1b8c37086790eba)) (q (w 0x248c3e589570abe 0x2ab4589860114ba 0x2afa560c8d70132 0x171424f85650e76) (w 0x1b8c37086790eba 0x2644b586010abe 0x23a413f8ae0957f 0x2b044888abf0236))) (q (q (w 0x26446b80551626 0x84c0c4491192d6 0x2b063e88928957f 0x2a1c570c77d15e5) (w 0x24444a9845f0a8e 0x1dc43dd40998132 0x1b8404c87589223 0x2c4e0b181848133)) (q (w 0xfc45684b15840a 0x1e9c3d582ef0e52 0x2ade55b8938962f 0x251a58cc59f12a5) (w 0x1e2c54b40998132 0xfdc20e4b1b856e 0x2c7e3278956963b 0x1b12590c27b1209)))) (q (q (q (w 0x1bc49c4b2388b6 0x2c9e08e818a964b 0x1a1a594c0a501c1 0x1cf43c24b2b8c9e) (w 0x622597c355165b 0x2cce49c8b3180de 0xdc255bcab712a5 0x84c55b4b35866a)) (q (w 0x1b843ae859f0b6a 0x26613d809911ae 0x1d7255bc21311ad 0x116c2ba4b378b3e) (w 0x2cee227856c9673 0x2cf61aa81090ae5 0x2cfe2aa83450ea5 0x1d725a0c5b50eb9))) (q (q (w 0x2643708b438b72 0x38c053853a968b 0x15725a3c23101b6 0xe4c4bc875302d6) (w 0xd8416982b7071a 0x269c19e827f150a 0x170424384c5122e 0x1b8402a875d0b5a)) (q (w 0x2d165a280990dc6 0x2d2609386031349 0x1b845a5c5ad0eb9 0x157458d4b4d8132) (w 0xcc00586c31612 0x15743a94b1b88ba 0xadc13283430016 0x1b04362878b0e32))))) (q (q (q (q (w 0x9fc1a4896b1636 0x15424384c50982 0x2d1413d86e3169a 0x1b8e37087590dc2) (w 0x1b8404c85c10eb9 0x2643708b430dc6 0x2c6e09383548dc7 0x1a0a5a2c1090ac9)) (q (w 0x2b443944b4d841a 0x2d3e27b82ef15a3 0x1d4a5a8c5510b25 0x251a1ccc39b0732) (w 0x1b845a1845f153e 0x1b845a589530132 0x1640ce439b8132 0x2d563278a6896a7))) (q (q (w 0x24a21cdc39b12d9 0x18041cd87cb16aa 0xf9a1cdc9530dc6 0x24c0d343e78722) (w 0x2d5e18b84228dc7 0x251a5acc3bd11c5 0xe6c04c86e11686 0x26604c86e11696)) (q (w 0xfa21cdc3d11551 0x98c1b14aa985a6 0x2d76080855c96b7 0x256c04cc0991559) (w 0x2ab6556896d0f92 0x108a5afc2110311 0x15442b84b618762 0xedc10e842296c7)))) (q (q (q (w 0x19841fb87aa96cb 0x2da630789a496cf 0x1bc14a4b6b824e 0x2dbe383875e96db) (w 0x16ec5b8c7070eb9 0x160439f86d496e7 0x2dde08d8b6896eb 0x2de63ce86bb06bd)) (q (w 0xd7a5bdc5a50eb5 0xb443ce874b0596 0x2dfe307856496fb 0x6b60d581ad13e5) (w 0x10325c0c5b10eb5 0x1baa5c1c2b10566 0x2e1e37d8b858d6a 0x2e261ff8403056d))) (q (q (w 0x2e2e005800902f1 0xcb25c6c72f056d 0x10ec21b82f9059a 0x2e463ea8b7a971f) (w 0x52456f838d07d1 0x19a42c84b93805e 0xb341e382b6972b 0x2b7a5cbc43b086e)) (q (w 0x19942c84b019602 0x15642ca4b998aae 0x5d40074b9b82ea 0x10f41658366973b) (w 0x101433587bc973f 0x166434985949743 0x1bc03488b29747 0x2e9e37d8758974b)))))) (q (q (q (q (q (w 0x2ea61e383d7056d 0x2eae029805506e5 0x2b7c07a802f001d 0x1cda5d6c33d06c2) (w 0x1c944f94baf8a1e 0x1cfc36c4bb18e46 0x2ed635a86e89767 0x6925dbc2fb0509)) (q (w 0x2eac5db4bb98092 0x5cc2ca837306e2 0x69c0128362976f 0x100c5d44bbb8286) (w 0x1aba5dec43b087a 0x2f063158bbf8a66 0x2f0e332861d0d51 0xdc4179816f0509))) (q (q (w 0x22452d4bc586de 0x2f2635e8570978f 0xdba5e5c45f0ddd 0x2f3620287bb0dbe) (w 0x2f3e4aa866112e5 0x6825e8c15b06e5 0x1d725e9c1a50046 0xe345544bd58df6)) (q (w 0x10ea554c36306c2 0x1d2c1b04bd785e6 0x17c4084879f17b3 0xdba5edc5630ace) (w 0x11942c14bdd84fe 0x2f8630789a897bf 0xdba5f1c3ff056d 0x1a742c94be5880a)))) (q (q (q (w 0x2fa62cd8b5097cf 0x2e825f5c7210dcd 0x1bd449b4ba18f9a 0x1c443634bed8df2) (w 0x254c232893897df 0x285617a8a1497e3 0x28525f9c04b0dd5 0x10f41b08367067e)) (q (w 0x2fde0a3857097eb 0x25fa5fcc1b90bdd 0x1d3c1af4bfb8cc2 0x2ffe3a7836297fb) (w 0x2fda600c2f90875 0xbe43dd4c038aa2 0x1aba602c4010876 0x1fbc0034c0789c2))) (q (q (w 0x302616886c68fdf 0xdba605c06d0939 0xdca606c40317ae 0x25fc4aa4c0f8506) (w 0x2f3e0ad8173179e 0x287a608c38d0819 0xad41f44a1f8816 0x304e17f836e87d3)) (q (w 0x30563b8840b0f76 0xcf44bc82fb06e5 0x30464bc8c11182f 0x164a581cb0306c5) (w 0xc5c45e4c198cd6 0x307623289269837 0x25e260fc2f306e9 0x1d8c5b34c21943e))))) (q (q (q (q (w 0x3096165832a9847 0x304619e8c1106c1 0x25e2613c2d70f45 0x305453e4c29880a) (w 0x1f543ad4c2b867a 0x12402680da985b 0x30c637d88d4985f 0x15ba619c05106dd)) (q (w 0xf2415b4c358c4e 0x117c5f54c3787b2 0x30e60938b7e97d7 0x30ee15882b507d5) (w 0x30f661b82f91221 0x10ea61fc74b0f75 0x1e6a60fc403183e 0x1d8c3d44c418d72))) (q (q (w 0x311637c89389887 0x311e3cd87470d8d 0x2fd61ea8bf5086d 0x31264778b7f12d5) (w 0x261a625c66112f9 0x1345494987805a 0x26ae2d189aa809b 0x2632549c5a11805)) (q (w 0x168c4f3498d827e 0x28e603f8a3893cf 0x14025bec3df16f9 0x18245a645018cba) (w 0x10c62188c3c969b 0x1a3f6c7ed000d 0x1fac00347e58fca 0x1fae41482ae800f)))) (q (q (q (w 0xcea157c82b055d 0x20ec19d48299072 0x20ae42f84be8677 0x12fa41cc861097d) (w 0x219c25f483b90ca 0x12fe43484be90bf 0x1aca430c8850d65 0x220c35948659112)) (q (w 0x21a644386b290cf 0x1dba359c8810d65 0x229c3b748819146 0x1dbe452876e9107) (w 0x215240fc89f103d 0x227c3f54855913e 0x20ae44f882a8fd7 0x2052359c89f0d65))) (q (q (w 0x228441f48159142 0x21d64508874907f 0x1f92442c8a11119 0x228415747e59142) (w 0x20e64508838855f 0x200a433c8a110cd 0x227440b4803913a 0x208e44e8822902f)) (q (w 0x2162426c89d1099 0x22744144859913a 0x218644e88609053 0x213a40cc8971031) (w 0x225c003484f912e 0x20ee44b883a800f 0x201a3fec87f0ff9 0x21fc428480790fe)))))))) (q (q (q (q (q (q (q (w 0x216e43f885a90a3 0x21ea437c87f10dd 0x21fc3f6487b90fe 0x217e43f885e8fdb) (w 0x20723ffc8490ffd 0x2124406481d9092 0x209e4248826901b 0x20223fbc8490fed)) (q (w 0x212442248099092 0x20464248810908b 0x10c2424cadd06e9 0x244cb4425884a) (w 0x1d345f787888863 0x21fe2ba85710be2 0x15d42aa8451001d 0x23ca443c6270ade))) (q (q (w 0x29d2444c3af0762 0x934446c339066e 0x1baa44bc35906aa 0x19b4263489d84f6) (w 0xb643cf489f8cce 0xcbe17a832e9143 0x228e12d834106c5 0x108a452ca1f06e1)) (q (w 0x49c2b348a7875e 0x2b760a2800e932f 0xebc58e4c03826a 0x24342328914987b) (w 0x313e23387e6989b 0x31462bf85830a9e 0x314e32f865910bd 0xd8a62ac16f001d)))) (q (q (q (w 0x238262bc33d04b2 0x3a62cc3b1076e 0x31765178c5b84f2 0x26f462fc555001d) (w 0x1094203843a98c3 0xc9c5f14407986e 0x109621e84370642 0xc845f1c4030875)) (q (w 0x15ca631c425186e 0x101c21b4c65887e 0x152c2a48a72880f 0x28d651a835498cf) (w 0x1e8c3cf82d11415 0x9ac1368a749417 0x31ae3b887bc98d3 0x31b61938321056d))) (q (q (w 0x1652516c6471459 0x45c0c54c6f8e92 0x31ce324868298e3 0x2b4a63ac1090acd) (w 0x17cc2b14c77840a 0x31ee323868298f3 0x9c41484c7d8be6 0x32062f98c7298ff)) (q (w 0x320e087815d0309 0x1e7a642c66f098d 0x1c4024c878eea 0x31ee2fb8c7a9913) (w 0x1eaa645c4e70165 0x11dc2574c8d8c86 0x32460a6856e991f 0x263a649c4e90f3d))))) (q (q (q (q (w 0x18c44ee4c9588e6 0x325e08587ec93bb 0x3266050808501c9 0x1eaa64dc7c718d5) (w 0x5840c44c9d87f2 0x42453f4c9f80ba 0x32860df81e094ff 0x1f5a651c83d0781)) (q (w 0x329621e8433080a 0x15ba653c1090add 0x1d9c3c24ca98b3a 0x2e72656c3ab1957) (w 0xb9c3d44b9d82ee 0xb9c3d64caf85c6 0x1f1c4f14cb185c6 0x32d619e83649967))) (q (q (w 0x14a465bc82b10d5 0x32ee23c85909973 0x164a65ec33d06c1 0x1e2265fc5510b3a) (w 0xe946554cc1857a 0x3226644812e9987 0x62a662c0410db1 0x1b52663c063023e)) (q (w 0x23ca664c4f909fe 0x32f2665c3d507a6 0xfc6624ccd87aa 0x333e0d88202998b) (w 0x2b7a668ca7d06c9 0x42c30b4cd387aa 0x20ec3f38879021e 0x15446544cd590c6)))) (q (q (q (w 0x335e3a5879e9953 0x336e1ea8cd986ca 0x33761f8876b0f55 0x25b466fc7c71251) (w 0x1b9a671c96b19c3 0x15442b94ce588f2 0x33a61d181cc99cf 0xfb4675c39f0839)) (q (w 0x1bc24d4ced8f3e 0x1a1c27b87a699df 0xfc420e4cf18ca2 0x33d60748c8899e7) (w 0x107267bc033001d 0x333a67cc3a507de 0x9fc1bb4ccf85ca 0x33f600d829299f7))) (q (q (w 0x3c608780f10ac9 0x275a660c2bf1981 0x25f267fc5510b3a 0xfb43d54d018c86) (w 0x34161f984209a07 0x2602683c76b0f51 0x16624c0c4cb099e 0x33ca684c7c106da)) (q (w 0xc444174cf3874a 0x1d1c3e04d0b8616 0x343e5ce85929a1b 0x1652688c13b14a1) (w 0x1662689c47b02ee 0x99c1494d158aa2 0x34662a485629a2f 0x32f268dc7750f41)))))) (q (q (q (q (q (w 0x1ca268ec3d3029a 0x154465d4d1f9132 0x1c843d34cbb8b3a 0x348e23c84b49a43) (w 0x327c6418cc70fcd 0x18241db8784993f 0x1944323885e9a4b 0x31e62a48c789a4f)) (q (w 0x34a62a8859f0add 0x1f02695c7c313c5 0x18043414d2d8a1e 0x34c629086889a5f) (w 0x1662699c6090d05 0x34de0ad8d3588be 0x26ba69cc473098d 0x11e42cb49af8aa2))) (q (q (w 0x12d401384ac9a77 0x34fe09d85709a7b 0x1cd26a0c2d70f41 0x31ac5378d438606) (w 0x324e6498d2a9a8b 0xd926a3c047095d 0x5dc2cb4d498292 0x15640074d4b88f6)) (q (w 0x353e3b187a69a9b 0x1cda6a8c0a703c9 0x13e43434d538a12 0x34126aac51b092e) (w 0x33243434d05861e 0x1114428888e9993 0xb1c00e8d578e2a 0x13cc36a4d598aca)))) (q (q (q (w 0x33266648d5b89ee 0x1a1a6aec3150845 0x9cc1b74d5f8ca6 0x358e33785909ac3) (w 0x2ab63738aad0dd1 0xec43c14d658f4a 0x1b7428784889acf 0x189430c84c69ad3)) (q (w 0x14342c784869ad7 0x3f40df458f80a6 0x35be2d6875a9adb 0x18f632084c30c79) (w 0xdd2320c2251531 0x35ce1338d7182b6 0x1d6a6bac52d0d59 0x1f243ad4d778f9e))) (q (q (w 0x13ac0ec80b29af3 0x37407182cf0052 0x76603e800e8167 0xb3e0d081a50266) (w 0x13ae0448143034d 0x1f3420083d1173d 0x35ee3e98bf4973f 0x35da513c68d144d)) (q (w 0x189c2ba4d7d8b7e 0x55c00680969aff 0x10142034d81834a 0x101460f8b96880f) (w 0x12c2444b978f9a 0x164c2ca86691b07 0x2fce0248bf29b0b 0x1d6a6c3c5bf1af1))))) (q (q (q (q (w 0x1240d14d898f96 0x5cc2c94d8b86e6 0x363e38c879c9b1b 0x1e8a6c8c6551699) (w 0x1f1c2034d938e32 0xbfc3728284880f 0x1f1c4884d9580aa 0x36663e8875a9b2f)) (q (w 0x366e0b98a2f0b29 0x30161eb8c051751 0x164c6cec50d0911 0x36862ac85951b3f) (w 0x368e0d08047034d 0x10ca6d2c0a501c9 0xf5c2194da7864e 0x2ece5d989749b53))) (q (q (w 0xfb40ad837504ce 0x1bcc4be8dab97be 0x1afc2b94dad88ca 0x1d2c3a887a11b5f) (w 0x36ce03b80ae9b63 0x159c24e810916a5 0x36d635d879c96a7 0x36de37380990dd1)) (q (w 0x672595c2191655 0x1b026dcc13d0102 0x304a6ddc6fb0d6a 0x53c5ad4c138606) (w 0x16526dfc33d1b7b 0x113c2ba4dc18aa2 0x2e1a6e2c5b51b87 0x30cc4bc4dc78506)))) (q (q (q (w 0x30fc5f24c33867a 0xa1261fc27f0e5e 0x18d44dd4dc980a2 0x1440074dcb87b6) (w 0x37361b8836f01ea 0x373e37d86b51b6d 0x37460af81650fdd 0x374e43184bf18a2)) (q (w 0x2d02280c5010a05 0x10fc2b645038e0e 0x375e2a8856c9bab 0x376638385a90eb9) (w 0x1efc3de8c131561 0x5245ad4ddb943e 0x2a461e88a909bbb 0x370a59dc5af1675))) (q (q (w 0x166c5024ddf8b5e 0x2fee0b18bfa9bc3 0x318a6f1c6270f45 0x4245814c638486) (w 0x379e1ee8ae89bcb 0x2a526f4c1771b81 0x19143414a958292 0x33042114deb8bea)) (q (w 0x175c2b24ded876a 0x1ad43a945d78ba2 0x15b4018856e9bdf 0x37ce0438a5a9be3) (w 0x87c6fac1190309 0x46c30185689bef 0x37ee2e08b6e9bf3 0x19026fec7211b9d))))))) (q (q (q (q (q (q (w 0x16cc4de4dff8c9a 0x52c2288574937b 0x1cb423a86e69c03 0x380e12d836688eb) (w 0x1efa702c0ab1335 0x114c2574e078cda 0x382e16b82649c13 0x1e8a43fc44f10fd)) (q (w 0xf6c3cf4e0d87b6 0x378a708c7c71c1f 0x1e82709c6271b5e 0xf643ce4e158c6a) (w 0x93a70bc7190ee2 0x1c5c3d04e19902e 0x794010819e9c37 0x1f3c5044e1d827a))) (q (q (w 0x388629886ac9c3f 0x1652711c7090ebd 0x164a712c5930a1a 0x1f0c6354e278b3e) (w 0x15bc27185709c53 0x38b610986829c57 0x1d5a717c3170841 0x8ec3554e318df6)) (q (w 0x164402985929c67 0x120624085969c6b 0x38de2a8859f1c69 0x1d5a71cc0510b29) (w 0x26846bf8e3b8d72 0x38fe03581889c7b 0x350e3dc8d430f79 0xd524fdc5c113f5)))) (q (q (q (w 0x1ec1524e418212 0x15442ce89dc9c87 0x391e0a08a0e9c8b 0x284a724c5510b42) (w 0xf547014a1388f6 0x3936053899a9c97 0x38d2727c3910f3d 0x301c3d14e518e92)) (q (w 0x1f4c12086a8980f 0x39563148dde9ca7 0x1a9a51bc5e9146d 0xf4c7014e578a66) (w 0x396e108841c9cb3 0x131a72ec1471b85 0x15ba4f2c9ab13ca 0xbec21d4e5f8aaa))) (q (q (w 0x5c42404e61853e 0xb6c38f44818cd2 0x39962aa8a509cc7 0x28c2733c6b50d89) (w 0x1f4c5014a318cca 0x199c3bb85ee9cd3 0x141c28487be9cd7 0x39be2a98e6a9cdb)) (q (w 0x3822738ce35001d 0x1d243cd4e098112 0x1374270856d1ce7 0x39de16c871e9ceb) (w 0x2c2273cc5571c69 0x15644eb4e7b8596 0x39fe112841c9cfb 0x165c03e8507095d))))) (q (q (q (q (w 0x193c3414e8182e2 0x3a1624485909d07 0x107272ec5b71cb9 0x16845024e878432) (w 0x113c6eb4e89828e 0x3a2e2ab85929baf 0x1d343628e0b0d81 0x3a3e13d82a29d1b)) (q (w 0x692748c1351cc9 0x3a560b78e9380fa 0xdd26c5c16f1b15 0x99c36c4e979a06) (w 0x3a6e20283749d33 0x268a74ec6270ad9 0x3a863138e9f8f8a 0xd8a751c27b06e5))) (q (q (w 0xc40d14ea5828e 0x12c6cd4ea7804e 0x82c61e4ea98092 0x3aae0a38ccc987b) (w 0x1e825b8c5c116e1 0x4cc1b14ead8be2 0x24c0d24eaf84b6 0x992759c5bd1d63)) (q (w 0x21bc4124eb585aa 0x96c5424eb78a56 0x3aee0b185809d73 0x12ba75ec3b10839) (w 0x12146a64ebf810a 0x1cda6a6c5970b26 0xcfc1af4ec185f2 0xc744f54ec384b6)))) (q (q (q (w 0x3b162a3858093d7 0x3b1e26b85d1097d 0x992764c5b10ead 0xf844714ecb8066) (w 0x1b64176826e9d9b 0x1ad444e4ecf8daa 0xadc1e78d1a9da3 0x45409487ee9a37)) (q (w 0x3b563008aee9da7 0x1fc62aa813b0fe1 0x28c630d85571461 0x3b5e2968533098d) (w 0x244276cc6f312c5 0xe3415b4edb943e 0x3b763cf879b05b2 0x4844778635128d))) (q (q (w 0x81c6fa4edf8232 0x6c3f78ec69dc3 0xd4c3c283550f06 0xac010829c9d8f) (w 0x223644683549dc7 0x292a6b1c5571ac5 0x3b963b18a4b877a 0x69a773c3bb0f09)) (q (w 0x1a1a774c0930b6e 0x15fa775c523042e 0x3bbe2a38eed82c6 0x3bc60b985a70b2d) (w 0x1164779c71b0d8d 0x1ddc55884c704c2 0x3b4637f8ed09deb 0x1cd277bc2c50f11)))))) (q (q (q (q (q (w 0xd4a182c3050a2e 0x303277bc3bb1dee 0x2ea46028ef98e96 0x301620287cd086e) (w 0x15fa77dc4f308dd 0x3bf633083f71306 0xa9a77fc4031ac1 0x1b22780c0230e12)) (q (w 0x37942b24f03887e 0x3c165818c209bcb 0xedc783c20b0839 0x26be2ce89ae9e13) (w 0x334a785c66b1de1 0x50c62b4f0d84b6 0x3c3e17a829e98af 0x5e2788c1631df9))) (q (q (w 0x2ed2789c27901fa 0x84c0c24bb584fe 0x27664ec857e9e2b 0x69278bc0690315) (w 0x1c243ac4f199d52 0x3c76327897e9e37 0x294278fc25f1611 0x3392790c5510b3a)) (q (w 0x134c24b4ce58d6a 0x1c8432187be9e47 0x1f043a485989e4b 0x3ca63e487589e4f) (w 0x3cae3b1864d0f4d 0x2692796c7cb0eb1 0x1c543c14f2f8c02 0x34462aa8d109e63)))) (q (q (q (w 0x19fa799c3c51d85 0x16dc5284f358922 0x1ba428784869e6f 0x5bc03d819c9e73) (w 0x3cf622785729e77 0x3a0a79fcf391139 0x9541534f418426 0x3d161a1836e9e87)) (q (w 0x1d7a7a3c45f1da1 0x16f4371475f8b76 0x3c760ad8f1c8dc7 0x6840ce80930b85) (w 0x111442788429e93 0x18bc3cf48438786 0x3d363a485729e97 0x1aba7a7c093033d))) (q (q (w 0x133430b4f518a0e 0x13cc39d8a869ea7 0x14643434f5599e2 0x10146cb4f578c86) (w 0x3d6e22f84b29eb3 0x291273ec16d1cf9 0x16ac4eb4f5d8612 0x301e3158c069ebf)) (q (w 0x3d862a8859b1869 0x672502c6291409 0x3d961188f63811a 0x3d9e0d2842d06e9) (w 0x326611c85391931 0x389a731c4ed1cc5 0x1f1c70b4e278aa2 0x375e2ce8dd69c2f))))) (q (q (q (q (w 0x39f2748c5b71d21 0x137c73a4e7d8b56 0x221e2d788869ceb 0x324a6d0c00d1b41) (w 0x8546824c938ee2 0x398618e8e609a0b 0x3bd2631c7d318c5 0x8cc6024ef58e8e)) (q (w 0x2e5e11d8b969ed3 0x26e04d80090139 0x27619882b10665 0xcc62a184c10a81) (w 0x5560aa800b02b1 0x324a0acc3411d5d 0x102c61f43338f86 0x150e30589808a83))) (q (q (w 0x26065cd8c5d0b29 0x12fa61fc25319a5 0x325a649c5f30bfe 0x1d246d74c97822e) (w 0x33663cf87a319b2 0x36be0a683e10c6a 0x29c65d28a711199 0x3abe136805d0525)) (q (w 0x238a7b5c7c514dd 0x13943d14f6d8c5e 0x3dc62dc875a9edf 0x16027b9c5390d5d) (w 0x11947bac54f02be 0x3de60a18a429eef 0x31927bdc4650da9 0x31962be84970a8a)))) (q (q (q (w 0x15927bec7710ea5 0x57c2bf4f7f8e7e 0x6bc0fc838a9f03 0x9e415141af8eda) (w 0x5b40074f8380f6 0x240ab4f8582e2 0x11ac5394f87801a 0x3e2e23285809f13)) (q (w 0x158a7c6c5570b31 0x158a7c7c4bf0bf2 0x4aa7c8c60b15aa 0x9427c9c7e31002) (w 0x4cc0d04f958576 0x9040d34f9782da 0x148c3444f998b66 0x3e7673180349f37))) (q (q (w 0xdd258fc655163d 0x5640074f9f8322 0x83410b88aa9f43 0x3e965c686ee9f47) (w 0x1aa27d3c5231271 0x1f0c5374f519ea2 0x3eae31787a09f53 0x3a727d6c66b0b31)) (q (w 0x9ec5f24faf8b36 0x3ece1da87849f63 0x165a6aec2271ab9 0x165a7dac05100aa) (w 0x2e627dbc0470096 0x114475f4fb988f2 0x1da432b87a69d7f 0x58c33089d89f77))))))))) (q (q (q (q (q (q (q (q (w 0x58c32c857e9f7b 0x3f0642e846e9f7f 0x1a9c7e1c5f10ac9 0x262e19b898a9f8b) (w 0x14dc7e3c531098d 0x3f2e38c879a9f93 0x2d7a7e6c74d0ae5 0x13343414fcf82c6)) (q (w 0x177c3394fd18d0e 0x3f5628d89f29fa7 0xa9272dc3f71cb5 0x258a7ebc07b04f2) (w 0x16e44a34fd98e46 0x4f40074fdb91ae 0x56c2bf4fdd8262 0x3f8641d88789fbf))) (q (q (w 0x177c33a4fe39ea6 0x339637e8ce49fcb 0x8027f3c3f71d0d 0x80a100c0e901d6) (w 0x5a42bf4fe9816e 0x3fb64c983729fd7 0x1ad413d86ff0dd1 0xdcc13982b69fdf)) (q (w 0x78a7f8c74b0eea 0x2c017802b037e 0x3fd63f187f29fe7 0x1fb440d4ff780ea) (w 0x202c6674ff9849e 0x333e3f687e7105e 0x35da7fdc65d0f59 0x17cc3414d778b4a)))) (q (q (q (w 0x19343d64ffd8c8a 0x692440c7451102 0x37cc521800f00f6 0x40061128d329fff) (w 0x31ac2ef8513098d 0x270c27487c71b2e 0x1002801c3d51966 0x400e80190059c2e)) (q (w 0x401e2ac81750b25 0x2fba7b7c4e31edd 0x22c0074bef8e9e 0x1c1451c82a52013) (w 0xa94012829e9473 0x40363a5879aa017 0x1ba2807c11911cd 0x792808c74f0e0a))) (q (q (w 0x67a809c2db05b2 0x273280ac1711f6e 0x27360b88fb51f6e 0x3ede3a8817306e1) (w 0x3fe25a8c17316a1 0x405e1a983550036 0x20463680a301b5 0x406e13086c8a033)) (q (w 0x1cf43b183551239 0x11842be501d8f0a 0x3b4c432501f8cba 0x2c4a810c46508ce) (w 0xad41f250238422 0x5843f350258562 0x40a62d58a52a04f 0x218a815c0e91f25))))) (q (q (q (q (w 0x2a72816c64b0c8a 0xdd41b88a9d84e6 0xdd454e88a4a05f 0x183c0938b2e953b) (w 0x40ce0a18b5aa063 0x2c6a81aca1f0f81 0x11045394b1b875e 0x40e63008a68a06f)) (q (w 0x51481dc5b70ae9 0x8c257503d88a2 0x121a81fc4510aea 0x216423750418096) (w 0x2184431504390c6 0x411e0b98372a08b 0x41260d280f5034d 0x2ec2825c1090309))) (q (q (w 0x41363d4897d0cb6 0x61a827c20f0311 0x1c1c3af50518242 0x414e3e587ba8ebf) (w 0x37261b78dc906e1 0x2247ccc1451f31 0x415e0a281a6a0ab 0x416654d801f06b1)) (q (w 0x3c0a82dc45f0dd9 0x1fbc7e04f038492 0xddc22f8b109f83 0x417e018845ca0bb) (w 0x3b2e3618ecb0d81 0x121a830c13d0339 0x1445dc506382de 0x5b409a81a29773)))) (q (q (q (w 0x419e0b981a4a0cb 0x41a601880f7001d 0x3a835c39f0845 0x3f740cf506d8262) (w 0x16ec243506f8462 0x15447d750718b4a 0x189c2a88df09f5f 0x41d65178592a0e7)) (q (w 0x25d283bc1212045 0xce463450799306 0x180452e507b866e 0x41fe3f7885ca0fb) (w 0x2eca840c24d052d 0x3fd40394bb388ca 0x420e16084229feb 0x1082842c2870655))) (q (q (w 0x17e43c050878456 0x1bc7e750898eca 0x42360b98374a117 0xa5a847c3090841) (w 0x360c0cf509180de 0x31a41484d838b2a 0x35c61f68d70a127 0x122271cc0551c71)) (q (w 0x1d8c3c1509580aa 0x42661d88fe6a12f 0x3dea84dc24906b1 0x19fa7bdc9750e7e) (w 0x48451a509d8c9a 0x42860a081a0a13f 0x1592851c0770349 0x13c24450a58a8a)))))) (q (q (q (q (q (w 0x42a60178264a14f 0x29ca6d6c64d1b59 0xcdc1a950ab821a 0x194439187a6a15b) (w 0x42c63f5888aa15f 0x2db2859c6d30525 0x32dc2954b6d9a16 0x12742688688996f)) (q (w 0x1f9441a50b58a3e 0x42de18c806500be 0xbf2683c3f11a0d 0x1bc24e50b9993e) (w 0x42f629c86a6a177 0x42fe3b285d10f01 0x43064bf817d1349 0x430e3b383a90f05))) (q (q (w 0x3af2862c43f1451 0x18245874ebd8456 0x431e2ff8688961f 0x1072864c1091d71) (w 0xcd41aa50cb87da 0xfc441750cd873e 0x151c7c850cf87ea 0x434e27d84bea1a3)) (q (w 0x43563e9862f1c19 0x1b2286bc14b1671 0x1b5a86cc4a50942 0x13dc4f950db8e72) (w 0x437e0439060a1bb 0x1b5a698c6051a61 0x68a870c2e905de 0x83454c50e3828a)))) (q (q (q (w 0x439e2d58eb0a1cb 0x2a9a850c2332141 0x15fa874cb1b0e86 0x5940c350eb8c9e) (w 0x10c14a50ed80ba 0x22a429c8da4a1df 0x43c610288d3042a 0x43ce21183b3219d)) (q (w 0x15f487ac0412055 0x3bea87bc54712fe 0x1f14635507fa0fe 0x6048418250a1f3) (w 0x16020c0c2950522 0x420e6e887ef08da 0x2a6c42890cf1ff5 0xdf420d50fb888a))) (q (q (w 0x3e3a87ec33b0706 0x353a7c7c853088a 0x21e430a50ff89f6 0x12f430a51019076) (w 0x441677d857ca207 0x1fbc2c0805d21dd 0x1d943c250ef9ba2 0x17cc43151078bf2)) (q (w 0x15f47e8868309e6 0x3b32884c5470d0e 0x30a44714ecd87aa 0xe0c19d510b91ea) (w 0xa5c17082708707 0x18b4263510d8526 0xbc0a9461d8c3a 0x324a887cccd19a6))))) (q (q (q (q (w 0x19f432581851ba2 0xa4a888c5470aca 0x1742c091138086 0x21cc30a511582ca) (w 0x944155833aa22f 0x446e3b38f30a233 0x17e441589f31116 0x447e3b38782a23b)) (q (w 0x94414a82a904e1 0x4432890d10d1f2a 0x13ec25f9123904e 0x13d425f51258da6) (w 0x57c6e887e119de 0x447488b51278af6 0x18c54d51179056 0x16040c384f900de))) (q (q (w 0x159c2eb84d102c6 0x44a677785470aca 0x445288dc3a52235 0x207487787ef1f2a) (w 0x24bc1f089e8a1df 0x44564718925125a 0xfbc20e837f03fd 0x44ae1858d0b016e)) (q (w 0x1b443b7c76f0e89 0x10840c090fd06f6 0x3f0440d912b0846 0x17403487fb0fda) (w 0x44541088fcf193e 0x12fc30584cd2176 0x43c87785810236 0x17c42a38349023e)))) (q (q (q (w 0x174432786610ac2 0x58c777858109f2 0x448288ac5472252 0x1f943f688211036) (w 0x1d146f68882a25b 0x43f41bd86d118d2 0x44ac21184210302 0x327c3fd80691f7e)) (q (w 0x1fb440d90ef0422 0x151c2c0805d1f82 0x1bc1a4810f023e 0x445433089291f9e) (w 0x58c2c084f92252 0x32f20c0ceef0a8e 0x3e5414a50ef9996 0xf4c65e50fd8526))) (q (q (w 0x12fa895c8ef222b 0x424895512f8882 0x60689481810236 0x44a600b84930fc1) (w 0x13e400b84931535 0x62a895c581030e 0x444433e9131802e 0x44462a385670aca)) (q (w 0x13444bf85d72255 0x44ce2a385650ace 0x604482513582c6 0x342c87984208303) (w 0x1b4c3d650f399ba 0x353c27d89f2a26f 0x44ee23589f2a273 0x175c87691272255))))))) (q (q (q (q (q (q (w 0x151c2b2856709a2 0x60457351279dde 0x14b42635127a24e 0x1aa438b87730b92) (w 0x43541ed879f0d56 0x44ae11d87d30c5e 0x13fc41086d52219 0xa5c17089f3055e)) (q (w 0x7bc0c3513d8526 0x449c08f8063198e 0x174c86951279dde 0x1fb486787ab0f5a) (w 0x282c5638376a1a7 0x44e2563c7d30872 0x44e66a7897d05de 0x23dc89fc1212269))) (q (q (w 0x3b6a0c0c181224e 0x271c61051418e5e 0x23728a1c92d125e 0x1d128a2c8c91852) (w 0x174c7dd846f0d9e 0x8840395147897a 0x185423590f32242 0x1fdc43b91471536)) (q (w 0x213440f8855103a 0x3bc425885310a2 0x10426887e1088a 0x174c5b347f78afa) (w 0x204c411912090ab 0x215443bc82b10c6 0x1fdc230849308ca 0x1fde2be804109a2)))) (q (q (q (w 0x10442ac1670fc1 0x452e4139120a293 0x25e28a6c667098d 0x1194890514f87da) (w 0x209c40e8a9b0926 0x42cc8215151897e 0x45442218017003e 0x454e2fc8d4f09f6)) (q (w 0x238c8aac13f1435 0x21dc48585fb22af 0x2154230849308ca 0x456602084d1125a) (w 0x1acc43288132295 0x25fc3fb9158a297 0xdca3fbc5470afa 0x242c1339159867a))) (q (q (w 0x451c89d515b82b6 0x208417e882904e2 0xc44685885b055e 0xa4c170915b19ba) (w 0x110c00b801f052e 0x10426887f70006 0x454c4bf85470afa 0x151c2be804109a2)) (q (w 0x134442a47f792fe 0x174c43b48298082 0x44b4077914b0e8a 0x1184249846510ab) (w 0x13442a388299052 0x450c492485b8082 0xdca43bc15b1216 0x44ee2e98745066a))))) (q (q (q (q (w 0x82c0d683ef0405 0x21cc3ff8615016e 0x1ffe41584bf13e6 0xa4c368912310c9) (w 0xfbc0d5820290cb 0x21d415786150416 0x13f4235910d1042 0x151c432913b0ffe)) (q (w 0x99c170804102b6 0xa5c18883170526 0x216c00b801f10ee 0x15f426885f112fe) (w 0x3c123ffc7f70a8e 0x24bc885813f067a 0xe9488b485b9216 0xaba43ac5f913e6))) (q (q (w 0x443441088852236 0xb84188887508d6 0x5c00f82970526 0x151c42d882909a2) (w 0x20a602084d102b6 0x21de221846114e5 0x1fdc3ff8b691051 0x151c2be85650ace)) (q (w 0x1fde0c088d712fe 0x1d1440e86d121f9 0x111407785d310a6 0x10426887e11536) (w 0x10f460f839a8fff 0x20a43e9896a9053 0xc2448b895b0482 0x1ffc414c01f052e)))) (q (q (q (w 0x11ac232897f02b6 0x3eea3ffc5470afa 0x3bc2e987450d9e 0x1ffc00b91291536) (w 0x104268846508d6 0x1ffe4bf85470afa 0x214c40f881d2241 0x207e41484451096)) (q (w 0x207c221846110a9 0x104268815b0a8e 0x20a60b39128903f 0x10426887ff103e) (w 0x1ffe4bf85470afa 0x207e8ac8e9b1239 0x3e5440981670fc5 0x10414a8293003e))) (q (q (w 0x56c40f82671052 0x10f2414c04109a2 0x20a2442c3d50fa6 0x25fc2a3857d0ffe) (w 0x7c859846e8fff 0x218c8a888590886 0x15f40208d4f09f6 0x4452414c97f0a8e)) (q (w 0x3c16207910b027e 0x244c48e8b9711c1 0x1bf45c24b979e0a 0x56c4148b969f77) (w 0x1ffc2fc897f09a2 0x13ec6a78b969053 0x20a400b84931536 0x1fdc3ff8b690bf2)))))) (q (q (q (q (q (w 0x13440ad818111ae 0x151c2be85650ace 0x1fbc86947f792fe 0x20a68ab892c8fff) (w 0x13ec34384151ff5 0x337418589f309e6 0x11ac13589f29ff7 0x3fee1888ffaa167)) (q (w 0x1d12869d15511e9 0x124c42a51178702 0x151c4ba844308c2 0x29b242ac04109a2) (w 0x15f426885f31ff6 0x20a44854ffb8a8e 0x235c30186011ff6 0x448e0ad885a9ff7))) (q (q (w 0x2cac14b83170a51 0x2a6c4358017003e 0x21ae2f984d11056 0x21ac89dc4f31655) (w 0x24e47dd8962a28f 0x3fec8a391229f77 0x15f40c0885511ae 0x3fee301897f0a8e)) (q (w 0x232446d900311b9 0x448e2028370a007 0x410a8a3d1490af9 0xfb43d684fb0da6) (w 0x7c149826706ea 0x1040ad9147002e 0x56c78251478afa 0x3842782c60312fe)))) (q (q (q (w 0x246c48e88e10ee2 0x21548a390031e0a 0x15f44bf81811ff6 0x17cc26885f10a8e) (w 0x159c3fb86030c02 0x232a3fbc5470aca 0x30a44b948299052 0x384614186ea90ab)) (q (w 0x340e3b08d0306e1 0x29ca782cb8906e1 0x3fee09285fb0c1a 0x235a67ec01319f9) (w 0x6c14b51478302 0x42460851498026 0x1e944bf87f702b6 0x44341fb9136a297))) (q (q (w 0xc2c18882fd1046 0x4c00d91490526 0x6c68b51378082 0xcf487b83730026) (w 0x17c48a1860f1a2f 0x450e492897f02b6 0x345e4bf815b1a2d 0x342c14a80d100e5)) (q (w 0x80c1f983ef04e2 0x13cc27e846108d6 0x1fb43fa88211ff6 0x7240e581c50fca) (w 0x1040748d17024a 0x345e4bf85470afa 0x1fdc0c0914b2286 0x454e0ad9158a2a3))))) (q (q (q (q (w 0x182c2fc91251a9d 0xa4c020810921de 0x1fdc87b80130036 0x25fc2a3857d0692) (w 0x43be1a491510302 0x2f6c892c7d312b5 0x2f6e2a3856107aa 0x68423085bd1279)) (q (w 0x257c46d82411ff6 0x104877860f17b6 0x45440ad80e90afa 0x4240c0854712fe) (w 0x43ca5edc3490fee 0x21dc22250ef8416 0x452a879c7ef10a6 0xbbc17e514b8692))) (q (q (w 0x25f465683bf22a3 0xbf28abcbe11a9e 0x424666515b861a 0x452c1a487f722bb) (w 0x45868ab88daa2bf 0x11943698d4f1279 0x16487e8289221a 0x9040d0819d0b7a)) (q (w 0x151c2be804102b6 0x33048a8516392fe 0x257c6a7897d195a 0x9245424cada2c6) (w 0x9040ce8059052e 0x455c4af515182b6 0x20841a48cad22a2 0x45843f6881b0fca)))) (q (q (q (w 0x151c2be80410fce 0x40ac8a5915f12fe 0x158c2be801d0082 0x6042a3897f01d2) (w 0x2f6c1a487f70212 0x92c1d6835897b7 0xa5c2088b0c995b 0x5c00f835706b2)) (q (w 0xa4417682fca297 0x106c3d68351075a 0x1f9c3f68d0b07ee 0x1ffa8a8c129022a) (w 0x159c65684d12296 0x40ac3f690ee8fff 0x33740748041226e 0x2f6c0c087f71216))) (q (q (w 0x43be4bf85470afa 0x44de12582bd06b1 0xbf264ec76b1939 0x12fa8a5d1371962) (w 0x1eb43d584fb0ed2 0x92c8948296a2af 0x452c8ab83fb05fa 0xafc14b514b993a)) (q (w 0x159c268914aa2bf 0x1043f787e70aca 0x452e4bf85470afa 0xc2c208883122ad) (w 0x1da427d9100a2c3 0xa528b1c7ab0f5a 0x1114249846504e2 0x433c17e88511046)))))))) (q (q (q (q (q (q (q (w 0x2c6c8b0916307ea 0x59c8a5516199ba 0x1ffc494516592fe 0x1042b291650006) (w 0x459e4bf85470afa 0x1044948cdd22a1 0x459c4bf85470afa 0x40843b48744a2cf)) (q (w 0x4542a3844110ee 0x459e8b390eea2d3 0x45228b5c01d2259 0x3fec87b88e11eba) (w 0x1184232916b0ac6 0x6742de8059121a 0x15f4020815b0342 0x3a408488c90a8e))) (q (q (w 0x244c51187d312fe 0x2f6c0c087f71192 0x2b1a7aed167081e 0x1d2c7824cd799ae) (w 0x1f4c3d187190f3e 0xd548b7c39f22db 0x25fc0ad914b0672 0x45c62a385650be2)) (q (w 0x45c4126916f06b1 0x15942f8897f02b6 0x18bc8b6516f8a8e 0x49c8b6c8ef07b6) (w 0x45ce1ed88eea2e3 0x45c64bf815b22e1 0x124c8bac4652219 0x45be8b8916ea2ef)))) (q (q (q (w 0x459a8b8c0d11fe9 0x3d764ad8f5d22de 0xa4c232801b2259 0x16f402c8267121a) (w 0x4240d0819d06ea 0x43bc4be83ed0482 0x2324489891b01d2 0x56c5ed81810fee)) (q (w 0x25fc2a3857d0082 0x45844964bdb9eba 0x13444bf857d0082 0xd542a385650ace) (w 0x17e41d49138a1df 0x452c19c835521de 0x13442be824d0496 0x43be2a385650ace))) (q (q (w 0x24b42fc83bb2271 0xd6419c83370ffe 0x15f402090ef06ae 0x15942b384d112fe) (w 0x17ec1e150ef8a8e 0x443436990b31a9e 0xbf43f58823107a 0xa5c19b82e1226e)) (q (w 0x5c1ab83590526 0x25fc2be8041049a 0x151c2b2856709a2 0x43bc207916522c3) (w 0x218c2fc85dca1df 0x353c7c881f509f6 0x24b48b2c76312fa 0x4543f38c9d22a2))))) (q (q (q (q (w 0x218a8a8c0410252 0x12743a284cd0ed2 0x11848b490210ac6 0x6742de8059127a) (w 0x257c46d82410342 0x4543f381090a8e 0x3e4489c51678252 0x459c3b19107193a)) (q (w 0x56c125834f06a2 0x15f487791510082 0x24f289cc54712fe 0x6742de805922ea) (w 0x257c46d82410342 0x454489c916522cf 0x4543f387e51042 0x56c87781090252))) (q (q (w 0x25fc2a3857d0082 0x2f6e0c08f5d17b6 0x2322414c8291215 0x13ec42f4f5d999a) (w 0x1cf458687a70706 0x42cc411910ca1df 0x1a1a859c29305fa 0x32e43d6913983da)) (q (w 0x45464bb89750da6 0x44e68ab84f32271 0x443441088271072 0x3274859831322a2) (w 0x158c63c8cb10bfe 0x7400d91490526 0x10487290f70026 0x1fdc4bf85470afa)))) (q (q (q (w 0x2a6a63ccbdb0302 0x1eaa8a8c97712ea 0x1eb28b2c76b06f6 0xf0c14a90cf05da) (w 0x27cc42284931962 0x17cc649904310be 0x45be8b286010bfe 0x13ec23090fb1085)) (q (w 0xd548a8916522de 0x934125914b0672 0x2a9c4bf857d0082 0x18042ff85f30ace) (w 0x452a421c5470aca 0xd5c19c87ff22c2 0x15f402085651086 0x324a3ffc97f0a8e))) (q (q (w 0x455a421c5ff2272 0x1a0c33f81ed0996 0x1ffc76988430ac6 0x25fc2a3857d0082) (w 0x256a3ffcbdb18f2 0x25b447783cf13d2 0x31e68bb87e097b7 0xbf468583f30835)) (q (w 0x174c3a283370696 0x1f84232887710d2 0x151c12687e70fda 0xa5a87dc04109a2) (w 0x342c68291771fea 0x1f943f682fd1042 0x3fa289cc0410fce 0x42cc3fe84bd0baa)))))) (q (q (q (q (q (w 0x342c18b8411082e 0x5c149829705c2 0xd5c1ac83372272 0x1042688cad21f6) (w 0x25cc891892c882f 0xcdc17e82df17b6 0x17ec2fc8745066a 0x119443b88690ba6)) (q (w 0x92c3f387ed0fc2 0x13442f88547049a 0x1f944108c7897b7 0x1042b2856709a2) (w 0x31e64bf85470afa 0x20f42fd85f90785 0x44dc17087eb2166 0x31e400b8293052e))) (q (q (w 0x2f6c1ab8359066e 0x159c268815b082e 0x151c2be80410aca 0x1184222483d92fe) (w 0x21cc43c882b109e 0x41125edc4d10c2a 0x1aca63cc46108ca 0x111454d884b08d6)) (q (w 0x2f6c3bf874518f2 0x1494068504589a2 0x1dba87dc29500e6 0x1dbe2308c7910be) (w 0x20f28a5c8690e89 0x6043fb897f02ce 0x85420c483d8ffe 0xbf414a83f31fea)))) (q (q (q (w 0x45863f687e71a16 0x1b448b083ef0715 0x17543a2902110d2 0x4543f685470ba6) (w 0xd441a7824b0252 0x45866349160a2df 0x1d141d085d31105 0x9040d0517586a6)) (q (w 0x2374497896113c2 0x182c2fc8862a2f3 0x45f650f8376a2f7 0x2392189c31322b5) (w 0x23ba8adc9350c5e 0x45828bfc95b0c5e 0xcdc1a68d0b0592 0x3db449251818fda))) (q (q (w 0x460e1178fe89edb 0xc4c1708ff50525 0x42b28c2c7e705fa 0x3fd488650ad8752) (w 0xfbc1f982fca30f 0xbac7fa8294a313 0x70c17e8203016a 0x462410584190746)) (q (w 0x13f410144198fce 0x7160e481c51ff6 0x45ae232849322d5 0x45128a1d1431215) (w 0x45644855145972e 0xefc1d582fca317 0x82406881f3039e 0xa5c1488ff504d6))))) (q (q (q (q (w 0xeac3c343bf8fce 0x30ac1b043ab8ece 0x1334146849ca31b 0x45bc8c486150836) (w 0x21f4093824b06a2 0x9c28c7c5611da6 0x342c148841b07e6 0x45d48c8c337069a)) (q (w 0x11947698547231e 0x436c1c55175a042 0x79c7e0918f8e56 0x12e4144830b1a16) (w 0x462430a841b083a 0x92c1a7835122de 0x3a409487ed0fce 0x104769887d1136))) (q (q (w 0x12e4881516f824e 0x1d141a68422a207 0xa447fa86d1042a 0xcdc1c55193852e) (w 0xc4468591890742 0x1f9c2e985d52326 0x342c84951938fda 0x46041a983ad0742)) (q (w 0x464c30a84d909ae 0x45bc8818fc10fda 0x1f9c093854722ea 0x2084769887d0fda) (w 0x3a402081290fca 0x106c88f8d0aa127 0xd4a88fd1890e2a 0x11ac88f824b2322)))) (q (q (q (w 0xec4883860b097e 0x22443f687e72126 0x4a43f288211da6 0x106a849c0e90082) (w 0x21dc8c4876d1a16 0x92c1a783510e8a 0x151c810844122ee 0x1f9441087ed0fce)) (q (w 0x79c8c7511f8252 0x106c20e82ad0512 0xd3c1a8918922c2 0x458607487e70496) (w 0xd4c1d683a12271 0x13547e091612302 0x447c3f084b909a6 0x3b4c44d80e90252))) (q (q (w 0x151c84985630082 0x12740369182a127 0x18541568385099a 0x21f42e988830712) (w 0xba41758202a23f 0xb941718202a273 0x3fa28b0d1390522 0x6c27f4d16107fa)) (q (w 0x1b41178fe90baa 0x1d1419b834f221a 0x1194810917b223e 0x3b4c2a3857d08c2) (w 0x203c40587fb108e 0x4a43f288210fce 0xbc288fc561024e 0x3fd405a90fb03da))))))) (q (q (q (q (q (q (w 0x45be3f287f5052a 0xb94171822f0405 0xbf48b782e58626 0x1f9c3fc809f101e) (w 0x1494066831aa2df 0xe2c0f690fb051a 0x1b3c8b782ad035e 0x174c2ea87450da2)) (q (w 0x20dc3fc8615013e 0x3f043f287f50fce 0x3420d7c0412206 0x3fd405a82f103da) (w 0x1b3c17280b5852a 0x31a417e81b10e8a 0x1f9c407880b1106 0x45c414a42f18082))) (q (q (w 0x1b440f981e70a4b 0x43ee02087450716 0x33e11781eb019d 0x33c10180d3016d) (w 0x1ce41c486d70516 0x1f9c40787fb21f6 0x34e15680411f82 0x1d147fa86d10529)) (q (w 0x7b40fc838501a2 0x1047e0872b01a6 0x1cac36b40d3855a 0x79c1c541eb855a) (w 0x7cc1c541e783da 0xc6c0f380cd03f2 0xa2414681eb0e72 0x33617882ad01a6)))) (q (q (q (w 0x6bc25d84d9099a 0x21c4125834f06a2 0x3f043f388371136 0x3a4020887d2206) (w 0x31a48c2829081a7 0x79e38982c8835f 0x3140f340c98192 0xa5c7fa80c90406)) (q (w 0xc4c1178fe8818b 0xaa41fe80c50193 0x211c19b834d035e 0x3f043f3880f0ff6) (w 0xc4c1bd8202818b 0x3fd414880cb018e 0xd4c3a288650da2 0x18542e985d5018a))) (q (q (w 0x3168818fc10fce 0x6c40d780c90591 0x1fec4238337069a 0x3263f3880f1016) (w 0xaf43a286d10521 0x80a0f3c3c31106 0x3fd414880cb018e 0xdfc3a288650da2)) (q (w 0x79c065c38106f6 0x136426b80c906a6 0x3f0406980c50976 0x2104448887d2206) (w 0x31602080e90fce 0xa2c067c0cf2271 0x2d63f3880f016a 0xc4c171822f199d))))) (q (q (q (q (w 0x1d9c0d882fd016a 0x92c1a7809f0e8a 0x1f9c407880b0ff2 0x99c7dd40b581d2) (w 0x1f9c22f83130522 0x1f94410910d1fea 0x25fc2a3857d0082 0x11ac43480b5215a)) (q (w 0x17e48bd84f309f6 0x3b4c88f80c50c16 0x3a409487ed0fce 0x151c2be90930082) (w 0xa5205ac12712fe 0x1db417e82e5019e 0xd3c04f87450bb6 0x11048bb88770496))) (q (q (w 0x151c24984912042 0x1f9c40787f9024e 0x10409487e51042 0x1e24066409f81d2) (w 0x226c125834f06a2 0x1047e087e7106e 0xeec0f340c581d2 0x32c3f38841035e)) (q (w 0x3f0406280c906a6 0x12ec26584d309aa 0x158c04f87e10972 0x1040948ed3016a) (w 0x151c2be909301d2 0x1ffc0c0812712fe 0x133475b409f907a 0x452424e910d062e)))) (q (q (q (w 0x3fec87b80130036 0x1184232916b0ac6 0xe8c20e40b58a8e 0x1f9c20c91891a16) (w 0x108a062c20b0fda 0x314064c3110766 0x10407490f70416 0x3164bf85470afa)) (q (w 0x22bc2de823f14a5 0x345c48988c9121a 0x748a48563062e 0x4240c080b5018a) (w 0x10441e80e902b6 0x27c4bf85470afa 0x45ac7fd8562816b 0x452a062c54708c2))) (q (q (w 0x149417183fd070a 0x11ac1c1881f04ce 0x3fec0e284f309fa 0x56c8a181cb0392) (w 0x3143f388470fda 0x151c2be804121ee 0x73a065c97f01d2 0x3fd410480d103e6)) (q (w 0x220c3a286d1052a 0x132c19d87891f82 0xb1416184b90976 0x9443f082ab0582) (w 0x1043f6881b0fde 0x333448b40cd8a8e 0x3f041df9167019f 0x1f8425c84cb09aa)))))) (q (q (q (q (q (w 0x462c02087e51042 0x3340ad829104ce 0x1fb440d8f94819b 0x220c432874481a7) (w 0x46141898cc11fea 0x1fb43f387ef0676 0x1f9c41b831a838b 0x1d1406388648393)) (q (w 0xdec1be83810406 0x6ac0e48209039e 0x13540e282ab055a 0x33406987e10976) (w 0x43dc06280cb0ac6 0x15f402080e90212 0x9c2062c97f0a8e 0x118423284bf104e))) (q (q (w 0x158c8a29142818f 0x6040628125003a 0x151c0ad883d0ffe 0x27e05a809f12fe) (w 0x15942b384d10fc1 0x3163cc86c6816b 0x1e22065d12f0ac5 0x270c4af40cd89a6)) (q (w 0x158a069c9611226 0x445c1aa41ab9e6a 0x31e443b83390ede 0x324c76985670a8e) (w 0x11842a385f30bfe 0x15f402081ab038b 0x6aa0e4c54712fe 0x151c2be81c90c02)))) (q (q (q (w 0x104c35988808357 0x1a1c425884f0742 0x13cc27d844506aa 0x21ac001833912ee) (w 0x25fc2a3857d082e 0x6ac2b085ff0be6 0x1f8489490808393 0x1d148a888688397)) (q (w 0x92c42283c30702 0xd541ab885310a2 0x79e0018339088a 0xa4c19b82e12165) (w 0x72c126913706ae 0x7240f387e12252 0x15f40208aa70ac2 0x17cc0d5897f0a8e))) (q (q (w 0x86488441c98bfe 0x10407481290fce 0x25fc0e5c5470afa 0x79e2a381c90ace) (w 0x6c4148916104e1 0x80a0f5c337069e 0x1d144418389070a 0xab444041eb83d6)) (q (w 0xa5414b8271069e 0x7ac0f682171fea 0x20843f3880b000e 0x13f443480e90fca) (w 0x3a43f6897709f6 0x461a003c57d0082 0x1f9c19b834f0626 0xc6a0f5c7e51042))))) (q (q (q (q (w 0xaac1568203042e 0x1d144418389070a 0x21a43f3883703d6 0x13f400380e90fda) (w 0x3b4c0f38c9312ee 0x17cc0e485670252 0x151c2be8041154e 0x19fa003c1ab12fe)) (q (w 0x3a409487e10996 0x10400385650ac6 0x6ac4bf85470afa 0x1e0c087ff013e) (w 0x3b4c27984cb1f1d 0x15942b1867f0252 0x1040d580070c02 0x1ffc2a3897f0afa))) (q (q (w 0x454c48b4007813e 0x4c00d829304ce 0x180c0c0897f21ee 0x6ae00387f7013e) (w 0x1f8410684cb0d01 0x10400e80e922d6 0x158c2be801d21ee 0x27c0c0854712fe)) (q (w 0x1e0d580070fee 0x43d204fd10b11c1 0x25fc2b1857d003a 0x333448e41ab8a8e) (w 0x79e87281aa8393 0x7ae4858cd11259 0x31aa0e4c1c912e5 0x7ce3cd8719143e)))) (q (q (q (w 0x1f144ad41f98ee2 0x190c104c1f90407 0x151c2b2896b0be2 0x126c22242718c9e) (w 0x9c6138896c8513 0xa2e220846710ed 0x190c101917f03f1 0x3b4a146c64f024e)) (q (w 0xa2c25f858102d2 0x196408a85470882 0xa344b542ad8cbe 0x9c64b6800704e2) (w 0x5a42c0803b2225 0x196425f8ed3051b 0x1a161c5470cbe 0x23ba138c2710cc2))) (q (q (w 0x25b44ad89291ed2 0x44ac46242c991ae 0xbc60158eb485cb 0x101464d431b8d8e) (w 0xe060b4858086ff 0x23ca1c1c7d312c1 0x24b446d895f1ed2 0x1f14492438592e6)) (q (w 0xe0c49743898f8e 0x18424d43838712 0x92c1dc83588717 0xb9617288d2877f) (w 0x12fa1e1c3390fdd 0xce43f783fd8cbe 0x12fc0b387ee882f 0xd5482285810cbe)))))))))) (q (q (q (q (q (w 0x182c3008c39082e 0x151c2b385d70aca 0xa54186852a882f 0x18443682690936) (w 0x2a6c41c89f308ce 0x21444478f308833 0x160401c849b088a 0xd2c20c84f909ea)) (q (w 0xa34125873d066e 0x111442888688697 0xe401f849b0db6 0x1d142c084f509fe) (w 0xea43bf90450832 0xa34125834b06aa 0x182c3008c39082e 0x151c2b385d70aca))) (q (q (w 0xb84859913c8697 0xa5c3a083370776 0x5c1ab83590526 0x182c1a58001049a) (w 0x151c2b285670bae 0x1e1c26982c28697 0xd3c1a6873d0ac2 0xb0e30582c2869b)) (q (w 0x151c1a7834d0ac6 0x10143de434d8696 0x10661a88788882f 0x160417581ef01a1) (w 0x4434237829100e6 0xeec41781af230a 0x1fb420c83530752 0x1f9441087e30fe6)))) (q (q (q (w 0x12e426584d309aa 0x214c42e82ad088a 0xd3408a81291da6 0x1ce1a585610a8e) (w 0x6be09482ad1535 0x214444787150f11 0x160401c849b088a 0x4a40d784f909ea)) (q (w 0xa341a8824b0ac2 0xd4488380cd0a8e 0x151c2b08073051a 0x60400382710696) (w 0x33676983fc80e7 0xbae305830b2239 0x7c620d81f10845 0xff632f82eb85d6))) (q (q (w 0xc34171822f03fd 0x1d143b389f30362 0x11b401e829510c2 0x5a42c0803b0086) (w 0x45ec25f8811101a 0x182c2e886010a8e 0xd4406683fd0cbe 0x174430582c30496)) (q (w 0x4541a680730ac6 0x30e400381810696 0x4482039c54704e2 0x6c62c08f8b0926) (w 0x3be22287ef01de 0x8be4658a4306e5 0x8bc8018a43103d 0x7341058661045f))))) (q (q (q (w 0x99c41d88790c2a 0xe1c1be864f0526 0x7c00b80190676 0x212c07780110006) (w 0x20ac25f881b104a 0x13442eb833510be 0x197c2a385650ace 0x9c640d9118839b)) (q (w 0x111427c84f50715 0xa34138885110be 0x13440e680050002 0x151c2b285670bae) (w 0x73603980070302 0x3ce0d4816701e5 0xc4468581ad19d1 0x4434149829704d6))) (q (w 0x1fbc00f80170032 0x4404412820b01e6 0x197c268885f097e 0x159c00385d7039a) (w 0xe0200cc5470aca 0x454d81a988ce 0x35b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6198574434810541547561),(12,27916303187794631739258676534925492230),(38,13825794191),(57,6198574430962116370473),(76,1121523314164293729),(77,900812294652559497),(78,105564995911824),(79,5756059760215013621788),(89,66800826099900788803485832),(90,25692699257109127823933444),(98,9335070436322008604836),(99,222855504012178968678792224774),(100,292758717542432797),(101,123313828206972439588618313),(102,235235811505279897966051762182),(103,139101174136884),(105,67707963335075671623598132),(119,306079733556952680349584833882952329268362626365177860),(120,414377896640176147),(121,3210102791484643377171),(170,954862087519273109),(172,99517144965267),(192,756661917842055193),(212,47834259333127),(213,232760535889618931535023636501),(214,27204041044136037391572999),(215,1927051767851252933157742895865877),(216,3278607011270293975814731735592388601057427460),(226,20937856192591756162153659048044961798),(228,9371815265544851914804),(229,240188780588241027647509028885),(230,415985333737610453102356668436),(232,102265387180181),(236,905307647540011140),(243,240188780772717486578908463125),(245,475422778704764485921533329460),(248,52231164887088),(249,9445881522749269852380),(252,1153061709319749852),(256,423372451980943379),(257,141304359002208),(260,1148557008100360288),(279,440756829277617342161225154584),(315,436895898602283028),(324,802216580480057762345920823300),(325,27204041057644087159070738),(326,3837314625581896466439),(327,414377898519330841),(342,28715198332162373493104661),(343,216057927548972),(356,567506333902012440),(359,65289410665547110427050116),(370,42041865953989732891195027466001547288),(373,2535536437174584629094805269741609),(376,98967322140813),(382,217707194990636),(386,16040902799),(393,1783457341564592145),(397,8707881124070914588813),(407,864796143695265936),(408,123159329702032),(409,1148557009912176828),(447,140204712902849),(449,1157564200911634496),(450,76166975773727347460767768),(452,1157565308946088000),(460,124258908332187),(461,106115557138606),(469,563009333223710749),(479,238715522013962260),(481,1842001388075270148),(485,103915996954781),(487,139100905914525),(499,9298023808193998979227),(500,9298023808193663434908),(512,140200686117036),(515,140204712665248),(523,1153061709118423233),(530,1153027620096704657),(536,4422080338314117699579800034803847),(570,9408884439714182586569),(576,8302007728900203028615),(607,224306412503116),(629,7969898762884168753285),(640,38387453479846891496267846),(641,16711852233),(672,1153061707843117231),(673,68725181653069),(706,382835108740366361),(711,122608969900183),(747,52232909922324),(782,123709890871453),(798,1135030266232471708),(800,436900846606229533),(881,8301940149613870915732),(943,140754200305865),(956,67623992074260),(1008,2804229396311381688324),(1009,213856219611140),(1010,216055242866692),(1011,218254266122244),(1012,127556503052325),(1013,213858904293420),(1014,222652312633348),(1015,224851335888900),(1016,959366236768223379),(1022,3318031),(1025,3252501),(1027,3318037),(1028,3350805),(1034,3219749),(1035,3252517),(1036,3285285),(1038,3350821),(1041,3252519),(1043,3350823),(1044,7084108205846123741208),(1045,213861052039244),(1046,563009333223923732),(1047,222105241501740),(1048,224854020571180),(1052,216060075294796),(1055,3219773),(1057,1010197459030734808591603654679),(1060,127006345101462),(1062,3252549),(1064,3318085),(1066,9298028307393566195836),(1068,3252551),(1069,58034084720797973142208540),(1071,222657145061452),(1073,217709342736460),(1075,26374619235),(1076,27112816739),(1079,3318097),(1082,20771134775743800933264611061788934172),(1085,3318109),(1087,65289853477479070691205180),(1090,9335065917328211706016),(1091,9335065928324669931654),(1092,1134992872366907445),(1094,18135842856281024290144260),(1099,18135842856281025699545094),(1102,1044962122311188649),(1103,140202833862860),(1104,9445872513899875238061),(1105,99517144924307),(1106,140199679328406),(1107,292763116058705949),(1160,1153061709319880894),(1210,463922444504809545),(1211,463924093772251215),(1212,12752167062),(1213,846776247090651269),(1214,69827377741886),(1215,51682885672982),(1216,7969961822625404731524),(1217,69825297276990),(1218,77077323026176458423279776),(1219,108313439240333),(1220,53332152991769),(1221,382838957635182617),(1222,869294245831483545),(1223,9408812373322977894598),(1224,1076464776492998806),(1225,1071984270166614182),(1226,7859263343236157448361),(1227,382851052867067933),(1228,1153061708313116883),(1229,66498963579883003948712076),(1230,51682885394454),(1231,959353042293014660),(1232,77380587570808037050065044),(1233,1153061709319864540),(1234,50583374045204),(1235,99516071190662),(1236,69827377725500),(1237,1013428127551529110),(1238,7969952822025367224453),(1239,968391031363379333),(1240,270245118056046617),(1241,1148557009912430812),(1242,977347095474798616),(1243,977365239832772680),(1244,977347096280104984),(1245,1148557007965921468),(1246,8302025742199402438809),(1247,4095636601008770613294),(1248,1153061709319733436),(1249,1148557007965921461),(1250,77077323035185857238147232),(1251,9408979012007419617453),(1252,977365238222061640),(1253,977365238222078024),(1254,67103352950436192794558599),(1255,1049422284114690072),(1256,1049444271125954600),(1257,8006751703236677795904),(1258,1062973770363863209),(1259,8523368657784919367830),(1260,572017632124526614),(1261,572017632124526662),(1262,9335025395928628043977),(1263,8006751703237483102272),(1264,9371923354684687646792),(1265,1153061709319864508),(1266,68010047315148817164320903),(1267,9408852905719019782279),(1268,1148557008301686972),(1269,106115355779241),(1270,8117540287063462060180),(1271,8006589573650897764380),(1272,84122639433780),(1273,3320765255823988736044),(1274,103366241001619),(1275,117110606307475),(1276,117110136283270),(1277,136902687924377),(1278,968384434159108228),(1279,846776247359185044),(1280,11946606655),(1281,9445872513898734166197),(1282,8302007728900605714580),(1283,104464947265671),(1284,9445872513899069612189),(1285,9445872497403912134830),(1286,105007722922016),(1287,9335025395928627650708),(1288,121510330744989),(1289,70125667499474967975755911),(1290,105015844151461),(1291,7969952819276588228755),(1292,12013584516),(1293,139100368904340),(1294,104465350074518),(1295,17114325164),(1296,140204713124072),(1297,6641553030194527731764),(1298,725165861937872960),(1299,9335178524913900683425),(1300,47834460618772),(1301,68010047053911997807755400),(1302,69825498669118),(1303,14161330326),(1304,1139534415481462938),(1305,139103053660317),(1306,382843355748802580),(1307,9445746396066468855963),(1308,8523301082347280318610),(1309,91269532532868),(1310,8523301094991663906948),(1311,9224371956933029240979),(1312,84122774061188),(1313,10268893316),(1314,9445872482559699689625),(1315,117111210000518),(1316,119861063303365),(1317,563017030140600349),(1318,130306960736462),(1319,7969952819276588228756),(1320,972894631594893460),(1321,65289410570967669760229521),(1322,1044959372391325892),(1323,8560307186876347433160),(1324,8117549295912521187534),(1325,7969714102104837128325),(1326,4612100396326712680473),(1327,1044959372659728548),(1328,117112150016204),(1329,45633759518740),(1330,53332153090118),(1331,83023128215684),(1332,53332622934081),(1333,69823350833184),(1334,69825498456112),(1335,1153061709319880926),(1336,900803498021822473),(1337,3320765255821304053764),(1338,2140029502323630850052),(1339,3320792278522472734724),(1340,1135034664614461636),(1341,9298226493818341236872),(1342,139100905971886),(1343,959382182504931349),(1344,3837251568591855493145),(1345,9298203972522273767557),(1346,12148048020),(1347,572010484829143110),(1348,69825498578969),(1349,1139538264241840324),(1350,1139538264241840292),(1351,810733700538114069),(1352,106115020243117),(1353,968391031027835033),(1354,99516339626118),(1355,137454121795771),(1356,436900846605959197),(1357,3320765255824928448516),(1358,1148522370128224406),(1359,572010484829167686),(1360,69827377856604),(1361,1139534965237235890),(1362,414377900465627165),(1363,436895898602479645),(1364,76169411045732989051043988),(1365,139104127500494),(1366,9187550532977523703934),(1367,1153058409375523029),(1368,140204578291884),(1369,47830903496712),(1370,436896997510029337),(1371,10201341985),(1372,83015275585544),(1373,71333560125763489279221905),(1374,7084401004151520624668),(1375,53327991848968),(1376,141304224751680),(1377,1153027620096827559),(1378,414377898519330836),(1379,5132006769239592416186710917120150),(1380,69825498677280),(1381,184665178586136593),(1382,1157564759124213825),(1383,563017029805154357),(1384,4095636594410358423596),(1385,83015275585556),(1386,563017029805252677),(1387,213312571277356),(1388,490941842641748012),(1389,104465282990230),(1390,959350843269857414),(1391,12617949348),(1392,141304224751742),(1393,99517815898244),(1394,1040433780048076967),(1395,98961750958101),(1396,12617949357),(1397,1067469673342738564),(1398,68725651431484),(1399,563000536661000252),(1400,141304358969468),(1401,141303955308668),(1402,851279296895164548),(1403,382843355278901268),(1404,382835107532316680),(1405,864776896871931929),(1406,7379400237759766667285),(1407,85767611424789),(1408,103366241173637),(1409,99517749108884),(1410,1139548159443697837),(1411,756683907134595081),(1412,1139538264241578148),(1413,108307600261140),(1414,69825297104947),(1415,563003286043729945),(1416,83019436843078),(1417,47830903496724),(1418,88516524711956),(1419,38387896237737305700835372),(1420,136903762026582),(1421,382841706011574301),(1422,69823350931488),(1423,139652338819167),(1424,15503515688),(1425,1044959372659425413),(1426,109953914445833),(1427,238708374114467845),(1428,62870636653085369849487502),(1429,53332153073729),(1430,68725651243059),(1431,563000534983155732),(1432,328785314934104086),(1433,900742467610157078),(1434,12751913011),(1435,136904768676053),(1436,990910679572709509),(1437,1013430876733325513),(1438,66498779337643682792120370),(1439,137454121820307),(1440,136904768659657),(1441,136904768659609),(1442,81919790981202),(1443,4543769842966944693432111093366920),(1444,436896998315434013),(1445,136904768675993),(1446,68725987065885),(1447,4095636596059961507884),(1448,999917878962200729),(1449,3245564391574844135362658648531012),(1450,53332488675393),(1451,292766963879641105),(1452,7084252354570109820981),(1453,99517748904069),(1454,981902380739747991),(1455,35735805804552),(1456,562985691106377760),(1457,972895731307806868),(1458,562985690770677785),(1459,69827176357953),(1460,562997787881611284),(1461,562997787881807901),(1462,1000286986507414643102997331993),(1463,140754200232137),(1464,16711753881),(1465,16711950537),(1466,4058752127208035762198),(1467,562997787881611289),(1468,77380587633865576779522226),(1469,140754200305879),(1470,1153060604975915181),(1471,562996688168656916),(1472,140754200305877),(1473,139650863194285),(1474,127558852591782),(1475,136904701427878),(1476,12953575596),(1477,117657945956485),(1478,1148549312122667180),(1479,77380070868302693309612176),(1480,136904298913985),(1481,76169411045732988648333445),(1482,8302007728900404797638),(1483,58336316175701632583368732),(1484,1013430327178879174),(1485,118761685827731),(1486,14429642884),(1487,77077322904565522776719508),(1488,1148555359034204353),(1489,8302003222551192674454),(1490,900799093062967305),(1491,17181909223),(1492,106115557081245),(1493,13356122247),(1494,103366240952454),(1495,139654017376430),(1496,38387490413869084560539692),(1497,3837386689776091471910),(1498,130857454854319),(1499,69521204589670400624230553),(1500,972869339471618183),(1501,7969808689242353901701),(1502,1153027619291398301),(1503,77379554481080115515695264),(1504,77380587521266241387438240),(1505,77379554476576516559077533),(1506,8486358055704008655001),(1507,7969898751339095335045),(1508,8597155632980245651604),(1509,1071983720075149383),(1510,77380661420841874503508146),(1511,9372080980673323565141),(1512,11946737687),(1513,972865490711134341),(1514,16711999704),(1515,9445602264932722991264),(1516,138001327235220),(1517,2515256503451196037407840697286660),(1518,127006345150639),(1519,463922444504735766),(1520,572025877857533981),(1521,1153027619291521184),(1522,140200686010534),(1523,68010268703105347361185942),(1524,1013431976379195542),(1525,1044962122310475847),(1526,1035937873579024425),(1527,107764153352301),(1528,117661166788679),(1529,1044962122310688903),(1530,9445872482560035258516),(1531,7969952822025031950489),(1532,619037123143232545580559597714),(1533,69824827531289),(1534,124807187701924),(1535,124806717800596),(1536,9445809432165856174240),(1537,117108257235078),(1538,1148541612990922909),(1539,77380587521266241387331744),(1540,1017921279804940452),(1541,3837283095438514528273),(1542,1153027619425738912),(1543,127005539614855),(1544,1144019870616305812),(1545,16040476847),(1546,1153061709319389359),(1547,12148138134),(1548,9408852906269715611798),(1549,79169199677481),(1550,8486367012868504215616),(1551,1153027619224289430),(1552,140199880654998),(1553,69827377684545),(1554,864788446912512165),(1555,9445872497403912102053),(1556,140200686035094),(1557,1153061709319479477),(1558,136904298922177),(1559,6494006103054195196039),(1560,1121524410521272344),(1561,12752167047),(1562,9335065929974743187604),(1563,139101174472878),(1564,562996688168853533),(1565,1135011022027219100),(1566,69823350874141),(1567,1139516820744937641),(1568,9445872513899606802629),(1569,69827377872958),(1570,109959283810345),(1571,9445872506202152796324),(1572,1134992873709256724),(1573,69827377684542),(1574,8486403092793753395252),(1575,14647106647829904506884),(1576,14647138180724011745284),(1577,222657480679500),(1578,84122774159492),(1579,99517144965253),(1580,810733703222796349),(1581,92919940923524),(1582,950352440175247492),(1583,117112149426308),(1584,66498890031610683836121220),(1585,139103321989265),(1586,4462657519994195737160312458649670),(1587,3136320334185749331972),(1588,31131979875570177766735876),(1589,1153061709319749822),(1590,106115355779217),(1591,1130522268155822230),(1592,144131132672245765),(1593,53332488708128),(1594,81919321194564),(1595,88520819679252),(1596,3652860698394811244615),(1597,572010485097168925),(1598,572010485097603104),(1599,727940178934465571109608914950),(1600,53332421550112),(1601,46731391868947),(1602,1148540514956067020),(1603,1153060607593251003),(1604,25389360799403214108672004),(1605,887303695062114436),(1606,122604070322238),(1607,65289669037080275546341511),(1608,8117540287063797440669),(1609,1837521980522930254),(1610,9408812373322977894601),(1611,1823973793681547270),(1612,8301940153461960220805),(1614,8523595835),(1615,1787975784061992985),(1616,544759510679549847462585974924),(1617,117268165960611931365933084),(1618,76171477229694629965070496),(1619,990910679573217301),(1620,990910129817329812),(1621,68725651243067),(1622,292763115857453076),(1623,69827176046639),(1624,69825296998447),(1625,1148557009039663292),(1626,103366241058964),(1627,3542180230654153293840),(1628,3320778767723590647824),(1629,1040453574143418569),(1630,12617949332),(1631,999917329072070806),(1632,68725651152941),(1633,68725651284027),(1634,468430992672219143),(1635,382828510462550021),(1636,3837386691975785865248),(1637,869298644079050780),(1638,139101174407316),(1641,139101174407332),(1642,2515249074903823188992562502352900),(1643,5192923324204900820964112870932630),(1644,77380587498746592842129556),(1645,77380587498735597255950484),(1646,69825297129531),(1647,141304359002176),(1648,141304223744064),(1649,141295700901952),(1650,130857387614409),(1651,990910129817288852),(1653,103908211408928),(1654,77380587633858430154317856),(1655,3837283095438648746009),(1656,572024229395554336),(1657,572025876515348512),(1658,25389360799404313821626372),(1659,108312969494662),(1660,68723839295520),(1661,1040435979474034838),(1662,468396903785209861),(1663,1040449725718405270),(1664,122604070346814),(1665,1130501373072236638),(1666,4362461201),(1667,69826370871355),(1668,631424986680919950936589779111),(1669,1819489987478298665),(1670,1148548762098712766),(1671,999917878962176132),(1672,972894630990749843),(1673,972895731106521223),(1674,999917329072046230),(1676,50583642480708),(1677,9335115471767049961629),(1678,117110941851805),(1679,1819515279198765102),(1680,131400163344478),(1681,70126220906306276918108296),(1682,563017030140698653),(1683,1824027674583752780),(1684,1121517267924459668),(1685,1148557009912430780),(1686,9408965499558397796542),(1687,563003286044188704),(1688,563003284902903825),(1689,563003286043754525),(1690,999917328870326343),(1691,999917328869679127),(1692,981902929958609095),(1693,8523395679932774949014),(1694,8560262142083443769477),(1695,7969952822025031950483),(1696,9335178522162772680869),(1697,9445881521098660233422),(1698,9445881522747927675086),(1699,65289669010057028514799751),(1700,6936791021114887479429),(1701,999917878962102407),(1702,8523395679932774531204),(1703,69827377872990),(1704,66498484090639526938181777),(1705,139654017458350),(1706,3837359659931050475552),(1707,4021732521227411881988),(1708,269898736994379865885369737277),(1709,468430992672694351),(1710,292766964148019217),(1711,53331683303456),(1712,104465551450281),(1713,1148538315999994054),(1714,9408961004756541432034),(1715,563017030878896181),(1716,1076488417469587590),(1717,123709890928846),(1718,119859250946199),(1719,140754200223897),(1720,11140587543),(1721,12751003671),(1722,77379554490087314904653984),(1723,139104932864215),(1724,140204444491992),(1725,9335065917328211574932),(1726,139104932864153),(1727,9335065929974743072916),(1728,2408769074122807399450644627130253941163556996),(1729,38219686411668413205998678092641648788),(1730,569520428118590078569229238409),(1731,140204444491929),(1732,140204444418241),(1733,972875386315767943),(1734,999917878962176153),(1735,1153060609606516909),(1736,69827377766429),(1737,1153060607593250989),(1738,131404995559591),(1739,1148557009173881022),(1740,139104932790465),(1741,972895730300928153),(1742,1035950523265114246),(1743,569517707998579934010404946054),(1744,8486475169636828758163),(1745,972865490711117959),(1746,62870636653085369849487496),(1747,7121298999746791473297),(1748,7121298993149721706653),(1749,31435871762645741338148927),(1750,38388007003775089955758153),(1751,1153060607123431581),(1752,76472675617387814239641748),(1753,61661563169435711748235396),(1754,9445872513899606540453),(1755,9187550532977523703905),(1756,5903665252851260727429),(1757,136905037242564),(1758,117110136520837),(1759,14295670917),(1760,972895731307823254),(1761,990910679573143700),(1762,1121517267790143636),(1763,136904701427847),(1764,1035932379846656168),(1765,1148557007496159389),(1766,104465551237252),(1767,136905171460193),(1768,1842020078028251140),(1769,232759931426677612220204130308),(1770,990910679573217349),(1771,120960709206217),(1772,16711868617),(1773,1153061707239014572),(1774,99517748977797),(1775,1013430876733251732),(1776,1013430876867567764),(1777,9445872506202488479932),(1778,6678523090530460147794),(1779,12148121757),(1780,972895731307823239),(1781,563003285842878496),(1782,563000535318634528),(1783,137454457340082),(1784,990910679573217413),(1785,7969754636151019479173),(1786,238708374383042582),(1787,436878302859436054),(1788,436895897662758937),(1789,140754200109209),(1790,136904700715105),(1791,4685909891720541642781),(1792,8117540287063193264261),(1793,103366241099924),(1794,544759511306622050728527675525),(1795,9445881514501254799550),(1796,7969930299079226761349),(1797,1067452079008948356),(1798,9445872506202152771741),(1799,9445872513898734166173),(1800,1044962122311188615),(1801,633901772974199541394918645908),(1802,9335178530960543547549),(1803,140204712665261),(1804,1787953244006555652),(1805,1139548159443837116),(1806,544758906216522944908151144581),(1807,9335178538108174377117),(1808,77379554490087314904318097),(1809,140754200232105),(1810,972895731106570390),(1811,1121518367436087446),(1812,1148557009912316094),(1813,972894631594926228),(1814,53332622934041),(1815,292768063391268881),(1816,140754200355032),(1817,77379554490089513994952861),(1818,999917878962176135),(1819,1121518367436087431),(1820,972895731106242695),(1821,1153058409711075525),(1822,633901773859697305627943149716),(1823,328780366661992465),(1824,81917643235378),(1825,8560081976655523029127),(1826,1139528917520589001),(1827,9335025395928627650713),(1828,1139528917520195737),(1829,1139516820744904852),(1830,544759511306622050728527675537),(1831,9445872513898734117019),(1832,1130525566757953671),(1833,76472860125378542650794137),(1834,1013427027636887700),(1835,68010268698602297154412704),(1836,869294245227503764),(1837,69823350931481),(1838,990909029500231833),(1839,990910679572709523),(1840,77379812613877415105822880),(1841,16913375373),(1842,972894630990479507),(1843,127558852575396),(1844,9335178524913699397813),(1845,9408852908469007302810),(1846,1153061706366836926),(1847,9408852908469007327386),(1848,8191327264458146988164),(1849,1153060608667254995),(1850,9445872495206566863053),(1851,138554371571901),(1852,999919528296767623),(1853,1139538264241610925),(1854,1040449724912705683),(1855,436884902144081949),(1856,534855084371945943980223701127),(1857,53332488675360),(1858,569519521424225367597751271558),(1859,53330676531260),(1860,990910129817165977),(1861,999919528296767638),(1862,8560239617486827618436),(1863,1044962118485704840),(1864,117111478493331),(1865,7969898751338826875015),(1866,972888031169290375),(1867,747680010039410782),(1868,752158319288533062),(1869,140200685912214),(1870,9335065929974743187652),(1871,1148557009039925468),(1872,1148557009039925461),(1873,127005539770518),(1874,959366238378950809),(1875,972885831676248197),(1876,972895727280791687),(1877,1139527816666587289),(1878,1139548160517439581),(1879,3837386660635610390535),(1880,7969898756287098986646),(1881,8301940149613870915734),(1884,12148088980),(1885,47834259308569),(1886,4612122903329531928601),(1887,65289853509024612403519621),(1888,139654017433777),(1889,103366643851433),(1890,47834460635158),(1891,2535603286540910613948541442342918),(1892,1153058409375604949),(1893,8707908162161353261224),(1894,1139514621720789020),(1895,88859885128367218314510342),(1896,15503769769),(1897,1842018980395655174),(1898,563003285440069692),(1899,123709689569481),(1900,126451958227017),(1901,1153061709319880876),(1902,9445872513898734149806),(1903,1139532205316579349),(1904,29139004497942),(1905,792726454290980997),(1906,572025878662783005),(1907,563017029805056045),(1908,7859218291844841676948),(1909,53332622778385),(1910,51682885648409),(1911,51682885672985),(1912,1013431976379072665),(1913,1017926228882333860),(1914,1148555907514613893),(1915,563000534513369133),(1916,1153059506269577376),(1917,12027736547755672788998),(1918,69824827367446),(1919,106114818891945),(1920,9187271275161513533573),(1921,129757941899301),(1922,106114818867350),(1923,35738289143837),(1924,68723839320093),(1925,1148541614467629209),(1926,139101174407337),(1927,8560149533948669903012),(1928,69824827367449),(1929,7895967663704337744023),(1930,53327991848980),(1931,184665178586120209),(1932,7969961801733610061959),(1933,17181909161),(1934,83019638169685),(1935,1139538264241643693),(1936,118211795820692),(1937,4021858626415561875526),(1938,1153061705090981983),(1939,77077802650529023699435670),(1940,140204444549345),(1941,572025879535558743),(1942,140204444549313),(1943,563003285574426644),(1945,106115422920873),(1947,959382182840967316),(1948,574474002033391393989526339718),(1949,761196308224704647),(1950,990909030104375444),(1951,574474002033391393987513073798),(1952,53332488675353),(1953,8560081978854747472005),(1954,12752216230),(1955,15503532103),(1956,5030592243528567645568295047970964),(1957,9445872513899069669533),(1958,1130524467044843668),(1959,65289410611503914898604180),(1960,9445746396616225054880),(1961,105181121517887267174752284),(1962,4685909891720273322016),(1963,122609573044256),(1964,140204713033921),(1965,8560262138234817019975),(1966,9334921779597931872280),(1967,8523364151435908554902),(1968,1139534415213011092),(1969,6235720156976914792593),(1970,6235706646178032681105),(1971,77681453772965764817666184),(1972,1148541612990898329),(1973,1148557009174143198),(1974,9335047902374241239068),(1975,1153060606586691772),(1976,140754200207513),(1977,77379554481080115246923921),(1978,47833453633555),(1979,463918595274121235),(1980,99516071207061),(1981,4058752127208505663561),(1982,1148557008368713906),(1983,54432000286740),(1984,423386199231766547),(1985,1044928033289609351),(1986,118207768879236),(1987,954862087519248519),(1988,255042852133805447216663412740),(1989,463918595878494230),(1990,999919528229519510),(1991,1010196854125049092065517436932),(1992,563017029335531597),(1993,15717068780756244143063044),(1995,7969961813278951940243),(1996,8301994206003068993669),(1997,436899746289025041),(1998,76171071275208273185276037),(1999,977385583885426841),(2000,815244451555360900),(2001,85771571437601),(2002,77077544414117043620905126),(2003,109957673000977),(2004,1148557009912447198),(2005,9335178530961348853917),(2006,9408852905719624155286),(2007,1139534415213011140),(2008,1148544911525953705),(2009,563017029805154349),(2010,999917878961823879),(2011,118211661512857),(2012,8523409192380991725769),(2014,69826371051545),(2015,50033618206745),(2016,30830486416546749686530052),(2017,121501739794452),(2018,557140121031340012155456602132),(2019,1013429776953213073),(2020,123709689569425),(2021,1153060609606779053),(2022,1022438075987951764),(2023,47833118089224),(2024,53332622811168),(2025,1008928926910300366),(2026,240187571441019956135555612716),(2027,1044931881915850887),(2028,126452360929359),(2029,136903760969752),(2030,86321931657350),(2031,83019436843090),(2032,191870819483724),(2033,307037240588872628475169177628),(2034,1144037465621504206),(2035,69825498456124),(2037,51682885648391),(2038,1071984270166507670),(2039,15973802153),(2040,1139548705978130582),(2041,66498963705999737574629509),(2042,21761550277852453192908804),(2043,21762140573662811898560516),(2044,1623493642813708484612),(2045,28110661603829374198628358),(2046,436899197473169440),(2047,7969754636151019479186),(2048,563003286044024861),(2049,7121127828872801714200),(2050,140204712665279),(2051,122060287959187),(2052,905316443633033350),(2053,1044931881915957381),(2054,1153060608667254963),(2055,7822122094977765023765),(2056,8781690621112601616550),(2057,8744747577974843482260),(2058,67103352950413652806238343),(2059,18135842874295424141901830),(2060,477901076598062975933941399685),(2061,1062977068563013765),(2062,9371756706103030153236),(2063,572004986935435337),(2065,47833118089236),(2066,864795044384989340),(2067,1787942797505085444),(2068,64987179116064012466552977),(2069,15717068780757343856017412),(2070,1783478785128718412),(2071,104465148747926),(2072,562996686692458525),(2073,99517748945029),(2074,1148555359906676908),(2075,222854899623056136557652131844),(2076,563003286044188737),(2077,8117526769666905809044),(2078,990909029500002437),(2079,66498890031625530464845957),(2080,963883583378350217),(2081,30830929165428868883472390),(2082,130683882998723660298043400874237402251268),(2083,118209446723737),(2084,972865490711109768),(2085,81915763957782),(2086,314474553411819013518439956524),(2087,13745371881480),(2088,382835107062530056),(2089,9408965514403885097150),(2090,8301994210403799998597),(2091,7969952794534355206277),(2092,222852783929080331064949776404),(2093,1071984270166507591),(2094,7342659923133277651031),(2095,954875284611965077),(2096,5903665252851260653701),(2097,7896134315035445108887),(2098,7969961830870668173448),(2099,972895727750684808),(2100,108312298430598),(2101,103908211294240),(2102,707149264137011332),(2103,65287787225962336325009542),(2104,9187491977934352736390),(2105,9335065929974877429893),(2106,999917878961815702),(2107,391859901187923993),(2108,4685936917166730846270),(2109,31131795439656287464644612),(2110,4612122914324849532953),(2111,30830597097011191943839748),(2113,123616465476733266517180420),(2114,864788446912544809),(2115,436884902143983641),(2116,68726725238869),(2117,391853304118059033),(2118,118210252030105),(2119,97311141642272),(2120,3837251556495415607321),(2122,1035941177416278183),(2123,69827377856572),(2124,572025878662881333),(2125,90713736257556),(2126,572010485164728400),(2127,382843355748802585),(2128,7969952812676565639318),(2129,7969714099905612619911),(2130,116004651442196),(2131,1035941177416278159),(2132,810742502202318997),(2133,222852783928994738480156295172),(2134,68723436593188),(2135,572024229798355023),(2136,200664764760108),(2138,3837359658831538552840),(2139,1480737233094692327419541605974025),(2140,25691813696313195137073177),(2141,3837283095438514528281),(2142,68010268698602296885641361),(2143,68726725271643),(2144,3468402264857574121497),(2145,68726724976693),(2146,108307734503444),(2147,436895898468458528),(2148,12148088853),(2149,105007723020320),(2150,103915861745684),(2151,1819524072808636460),(2152,563017029469773901),(2153,9372085499666247958556),(2154,1139540463197888669),(2155,990910679572783237),(2156,1062960026334036105),(2157,554003234286264358),(2158,33551012273072582468943916),(2159,6235720159176139391109),(2160,468430992672546863),(2161,7969952790685863182469),(2162,53332622876701),(2163,7933005268139679883414),(2164,436895897461628957),(2165,53332153090070),(2166,391835709247488007),(2167,314465183056003779485535461394),(2168,33400423526560963540286957153920753688),(2169,1825632291587963886026666780180484),(2172,1148557008301703358),(2174,88255421988844984502124548),(2175,572025878461669447),(2176,37480242601799905253621788),(2177,12839492374438441771036),(2178,807167736690847856388574085126),(2179,68725584339004),(2182,88859885123832280323784710),(2183,76472380379406792505098386),(2184,3579096240098713477140),(2186,106115020071060),(2189,13429792677399779303468),(2193,140200686010518),(2194,141304224292960),(2195,6198574430962116272153),(2196,2804224892711754342406),(2197,5132063715993626837453504102244504),(2198,257522357698405311369629974532),(2200,310765968152494085),(2201,391859898503315476),(2202,47834460266516),(2205,436896997912928321),(2207,47834460495897),(2208,9445881522747994398892),(2211,756688307261988949),(2212,468400752277233669),(2214,1148541615004565708),(2215,12147933247),(2218,139100368904345),(2219,15053115172981817532478),(2220,12148064406),(2221,9335047906772287815708),(2222,139101174407189),(2223,4021858607171692167176),(2225,2576173057811192995662985037332508),(2226,69825297096763),(2228,21103259213192929372145870189560504326),(2230,1139534413736099868),(2233,139101174472732),(2236,628918880136012480395273043992),(2237,1783494178157273166),(2238,1148515773058433174),(2244,217707664891948),(2246,9445881522744638980244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614024,get4 s2614024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43f422288511035 0x160401c803f0936 0x9c600084f909ea 0x18487e803f0b01) (w 0x217c54d881b08ce 0x31aa030c00104e2 0x24744858271880a 0x246a161c383067a)) (q (w 0x99c11782c3067a 0x4400f80170526 0x198432180f30fde 0x18400c84bf2202) (w 0x159c2eb856509a2 0x6040038073039a 0x193c003865f0a8e 0x290c6104019800e))) (q (q (w 0x8be5ad8b03039b 0x246c46d8973067a 0x197c0308a728587 0x20940d8430d8cb2) (w 0x18454d80e91036 0x197c00e830d18a6 0xcf48c641b18cb2 0x424161896d0406)) (q (w 0x1d1c360433b922e 0xd360898ffa8697 0x1c0c086610675 0x1c327801900e6) (w 0x741458fc08033 0xcee009849c8303 0x2584497824117e9 0x10da1bec38311ba)))) (q (q (q (w 0x9921c0c241173e 0xdf448e43878e32 0xcee266833a86fb 0xe2e143877d0031) (w 0xaa466082c118fd 0x217441f88270782 0x40ac2c0846f10ae 0xa1c32780068553)) (q (w 0xfc01c90fc8783 0x71c0ff43fd8b02 0x1fac17187890386 0xaec403812b0756) (w 0x43f414a88131036 0x160401d803d0086 0xf6002828d02d2 0xeac7fa831301a1))) (q (q (w 0x7ec815912d0fce 0x1e22068c0e903de 0x219c3a287670552 0x11bc08980ed10ae) (w 0xf406885810302 0x132c22084d309aa 0x7432f86590362 0x6400385470ac2)) (q (w 0xf6143912700e6 0x20ac40c84f907f9 0x40958801100a 0x37745214005800a) (w 0x238c19e885b01a3 0x198416441819196 0x6401e85630c1e 0xa1c00391270a8e))))) (q (q (q (q (w 0xbe41cd403d8782 0x1f3412083810876 0x3e2c074812a8387 0x7425f8a9b1012) (w 0x2aa452183708257 0x71e465833d2066 0xcf42028c0d1b91 0x256c12087cd03f7)) (q (w 0x9042758a42851b 0x25848bc89e1127e 0x245c0e388d7051a 0x449c03981b10882) (w 0x4241c58287000e 0x7041e0803d0d96 0x19842a3860f0ac6 0x23d20e3c287000e))) (q (q (w 0x904475428da22a 0x445447542a98466 0xc4e0e187be8593 0xe063e682a9173e) (w 0xb241c091151189 0x2f12146c181051a 0x101420b843b0e96 0x242c511891d0f9a)) (q (w 0x198414689131192 0x190c0399127038e 0x1b2c0848287000e 0x3e2a01ec3c1007a) (w 0x69c0ce89df02b6 0xa1c01e8018838f 0x151c5bf8180807b 0x1cc485803d224e)))) (q (q (q (w 0x19841c5892d050e 0x23aa0c0c287000e 0x244c19e8b69131a 0xa1c039912711a6) (w 0xb2601e8f2f0302 0x376a1c0cf79172d 0x23143e6833d1bce 0xa36146838111ba)) (q (w 0x232448e8f6911c1 0x449c1648b69051a 0xa1c003864300e6 0x6401e8f2f0302) (w 0xa1c0038661050e 0x1e2426981b0807b 0x151c30783b70ac6 0xf41438073000e))) (q (q (w 0x245c0848cbc8303 0x6c42698789073e 0xa1c2b18073000e 0xc440f841b18a8e) (w 0x1b4443441f185d6 0x342c12887450522 0x7c41d283b50efe 0x13e48bd885f102e)) (q (w 0x3e4c81580ed0b02 0xf489380730a8e 0x182c14380070ba2 0xc4432f887481db) (w 0x3b48a4828d8616 0x6c42e8860b000a 0x449c03980070a8e 0x6041e0803d050e)))))) (q (q (q (q (q (w 0x3bc8228580800b 0x206c4128167109a 0x314c1868863097e 0x7c2030c0610cbe) (w 0x159c03980610cbe 0x2da479780070bae 0x151c00285650c16 0xa5a030c287007a)) (q (w 0x3cbc00f8017051a 0x1594305856716d2 0xa1c003803d000a 0xa1c00c80610a8e) (w 0x1e3f58ca2800b 0xd8a00ccc132069 0x244c475833d027e 0x34c492403d91a6))) (q (q (w 0x1ce1a6856680c3 0xd8481a8c1314f9 0x258419e87711606 0x3b650f87bc81a7) (w 0x3be3e28771138e 0x232446988dd11b6 0x6c631584c68303 0x1f344ad41f18c36)) (q (w 0x94c1e88ade851b 0x1592164c33d1bb6 0x242c46582eb8242 0x247417588dc861b) (w 0xe2e18e8ba88703 0x10143e6843b086e 0x244c1e0c23b0757 0xc4a1fec121151e)))) (q (q (q (w 0x2d144808b9f0f9a 0x142a389010482 0x10f41e884008627 0x100421b44198876) (w 0xc74191839b0927 0x2fbc3c444198832 0x380c12d839f06c6 0x380c08d8cca89ab)) (q (w 0x396447544d991b6 0x158c21f84d489fb 0x136408491470a8e 0x13664d291470212) (w 0x10dc21e83230801 0x193c1fe88d68a4b 0x151c26c8381228e 0x193c18943fd934a))) (q (q (w 0x3da448043138c86 0x23dc09388df0c9e 0x151c48485650626 0xa32189c3fd000a) (w 0x1d2c20087bd0c9e 0x96c701836307a2 0x158a26cc1090c86 0x256c3718939055a)) (q (w 0x49c47782330c9e 0x14ae0848547122e 0xaa651181270551 0xff418984d90a55) (w 0x14ae202843289b3 0x24722eac577163d 0x1b8c49f84d5055a 0x10fc32789610482))))) (q (q (q (q (w 0x42426c89730ac6 0x26941fe83130a8e 0x1486488f88627 0x26941898547061a) (w 0x1b8c156891e87fb 0x49c4718a25124a 0x158c21f84d51216 0x23e449681090a8e)) (q (w 0xff4189864f000a 0x49c8014313934a 0xb963be855f05ca 0x157c489912b151d) (w 0x4241728e4b0242 0x151c2bb864f0aca 0x451c18986430eaa 0xff61e489ea85cb))) (q (q (w 0xf2420089eb0875 0x13563e3852507b2 0x26ea26cc1091349 0x49c46f83db0c5e) (w 0x159408481c311ee 0x240470b84010f7e 0x70e3e380050a8e 0x385c4f584010869)) (q (w 0x14963e383d51e66 0x14942b282a909a9 0x190c2a3864f0386 0x27aa0e1c2e50626) (w 0x291421b81df072a 0x49c47a83db0c5e 0xe0c0bd810906fa 0x27aa154c9610482)))) (q (q (q (w 0x27aa1bec8851e66 0xe5621e843707fe 0xf2461b89eb17c5 0xaa42b24525872a) (w 0xb940e189090baa 0x70e18980050a8e 0x380a154c9d10965 0x1447c82e59856)) (q (w 0xf8c07645db8212 0x49c4718f6d1382 0x1dc432185db1216 0xc4c1c1892f134a) (w 0xdba076c1c30c9e 0xadc1a1839d1e26 0x43c84141c3953a 0xc4e2a388c9122a))) (q (q (w 0xd22edccc51d9d 0xec43c446158142 0x1fbc01d85808d03 0x43c6e881890d67) (w 0xd4a368c5470456 0x2b3c46447138e7a 0x8b4461476791b6 0x58c3598fce8edb)) (q (w 0x22ca359c547021e 0x1bfc733476f811a 0x1fde2de8f4e8f0f 0xd4c80b82bb0835) (w 0xe841d6882e8ff3 0x1ffe35984be8ff7 0x26940848eb9228d 0x141178908900b))))))) (q (q (q (q (q (q (w 0x3ae419e89a50212 0x8be40289a50212 0x244a404c2350dc5 0x2352405c8d30242) (w 0x92436a86c90dfe 0x1c441a984f909fe 0x1ce434083b1035e 0x26943b388c90e7a)) (q (w 0x151c0768563087e 0x1f82406d147045e 0x16040bf81650936 0x43c3ff84f909ea) (w 0x151c2b1801d101a 0x1d23ffc0ed134a 0x3f3c17e87f31a0a 0x245423687e70fc6))) (q (q (w 0x2324087845f1da2 0x1e2446483b51d76 0x1ffc22084d30d02 0x158c00e8cc3000a) (w 0x8bc07689a50a8e 0x3e2c7c747f3a28e 0x15ec7688313122a 0x1c52189c54708be)) (q (w 0xc4c2c08dd11122 0x42fc3b38fb30242 0x1fcc25e84bb0bb2 0x151c2b1801d228e) (w 0xc4e11780ed134a 0x23ea25ec7130f09 0xe448186fd0936 0x9242c086d50d92)))) (q (q (q (w 0xd4c27c84f509fe 0x33439e8739035e 0x1c442698785220e 0x10fc47b86810762) (w 0x26942a38563045e 0x24522bdc00501da 0x3a409585811e8e 0x218c0d687e70226)) (q (w 0x3162095c01d0a8e 0x24343c486e3046a 0x1964095844109a6 0x8bc0bd89130cbe) (w 0x269408485470ac6 0xc4c2bd80ed0c9e 0xe442882888257 0x13d412785811036))) (q (q (w 0x6bc77b835309f2 0x1e1488380cd0e7a 0x4ac34083b109a6 0x151c4d28563003a) (w 0x3ae2076c0ed000a 0xab449e412b89b2 0x236c47982350dc6 0x158c0848121024e)) (q (w 0x257c117891b0aca 0x151c32780ed120e 0xb7c53e40ed800a 0x663b88018835f) (w 0x24043e28de51bb5 0xcf400285471212 0xa263e282e4845f 0x34e11784d901a6))))) (q (q (q (q (w 0x190c327812b045d 0x2b9c46b422f81da 0x231409388c885cb 0x1d3c3754313951e) (w 0x17661e789c08af7 0x102c32cc7c50c5e 0x202c3f9c7c518d6 0x23ba3ffc9a50626)) (q (w 0x49c4ad880d846a 0x24143718938901f 0x203c4ad82ad1023 0x245c2b285630212) (w 0x193c3ff80050a8e 0x3b632180ed045e 0x8d437182ad127d 0x49c47a8b1f12c2))) (q (q (w 0x24742b285630212 0x8bc07689090702 0x3b600285470aee 0x29f2117c11f0da1) (w 0x380c58180198032 0x96c56f42ad867a 0x612368c3e10703 0x22400747ff840e)) (q (w 0x96c38582a2901f 0x207e12d87869033 0x3d427e482b887e 0x30a45f2827902f2) (w 0x1aca27ec33d124a 0x13f4359d023023e 0x183c305865f097e 0x240407685d10aee)))) (q (q (q (w 0x13f632788d3000a 0xab441bc1092045 0x234c27e895f00c2 0x240407685f10c86) (w 0x732030c64f000a 0x620e6c25304b2 0x183c4af8adf07be 0x1840bd81cd007a)) (q (w 0x3b432180051202 0x68200cc33d0c9e 0xf62de84eb1486 0x237c6f380d11841) (w 0x18619e8005228e 0x3582068c15b1d89 0xf7455e82ad943e 0x379c50f44fd867a))) (q (q (w 0x4dc007827906de 0x13f44bd8e031077 0xab41e5483d867a 0xab619e8e0307ba) (w 0x3b4307883d00c1 0xa7241ec0190476 0xfb450f8253211e 0x5e413c804706de)) (q (w 0x9e41b9883f867a 0x4dc0a4883d001e 0x3b43078061055a 0x20f61028577067a) (w 0x238a164c7cd0591 0x210646284bf0d66 0x287c07e8c5b06dd 0x77c1b382d51842)))))) (q (q (q (q (q (w 0x20ec4bd833d03ca 0x20f419e84fd12f6 0x197c03082c91082 0x642e8860f0c16) (w 0x13f632180ed0be2 0x102c50f83cb13fd 0xf2c07e81de9077 0xdbc13c827302f2)) (q (w 0x211619e883b12f2 0xc9441f82151151 0x11c50f8253053a 0x3c13c837306de) (w 0x42409b81492046 0x210441e84fd108a 0x17442bb865f0592 0x183c030860b067a))) (q (q (w 0x190c07685f10032 0xf2c4bd800e89fb 0x25e41b7816b04e6 0x3cec09f833d1076) (w 0xdca41ec13f046a 0x3c0b7883f84f2 0x3ae4420c1330286 0x3b4307806109fa)) (q (w 0x3bc4834061867a 0x42415644fd800a 0x1b44164892d2046 0x1f1461589e8855b) (w 0x408c496484591e6 0x211408d80ef0592 0x60627e8181055a 0xab604985bd0345)))) (q (q (q (w 0x2104161c17b0585 0x18427e818101de 0x190c327833d0032 0x176200cc0ed0be2) (w 0x8bc88840618f8a 0x16e02d818881df 0x3b42e886b3097d 0x6600c89168303)) (q (w 0x1d3c12b8c090539 0x1ec1ba8373143e 0x290c007843f04f2 0x424098813d0ace) (w 0x1ef420580608593 0x3b72030c7c50ee2 0x1f140f944fd8816 0x202c89a41f38ee2))) (q (q (w 0x180400c834911a6 0xfbc4f945d981da 0x108c20e830f062a 0x197c45c830f8762) (w 0x1ace1028231144a 0x3ec413d87050af5 0x119c236893512b2 0x15ee0b4858108be)) (q (w 0x5ac00780111535 0x24c2478f3b033a 0x5bc50348419202 0x37cc52081a0908b) (w 0x24042bb88410b86 0x159c4228fdd11d6 0x12fc202857b1da6 0x1acc3aa85470abe))))) (q (q (q (q (w 0x174400c860b0bb2 0x183c47580051202 0x15ee32f80ed0c02 0x11b42ecced112b1) (w 0x3b4c0b4858108be 0x1430089010a8e 0x7c0d687e68d67 0x159c1aa83590672)) (q (w 0x45ec25f86b3035b 0xec430585d10a8e 0x3b4300857b124a 0x3b822bdc65f0032) (w 0x17c410446b382c6 0x193c2bd864312be 0xfcc4f9457b81da 0x108c20e83370576))) (q (q (w 0xebc0938b1b06b2 0x204c12748418416 0x7c3c187e3058a 0x427c1aa83590e7a) (w 0x14090816502be 0x23141e088ca908f 0x212e89f80188783 0x117c2368ed111a9)) (q (w 0x151c06681690b02 0x6b430591470ba2 0x151c305917b0762 0xf0432f80ed0ba2) (w 0x642bd91471096 0x6b403088da835b 0x17c4321884b118a 0x232a0d6c57b01da)))) (q (q (q (w 0x1ffa425c8db06fe 0x2104425484f82c6 0x183c306865f109e 0x174432181ad024e) (w 0x23e20d6c01901da 0x238a425c8df1ed2 0x160242dc241046a 0x1b8c0b4891f08ce)) (q (w 0x21862a381091da6 0x71c432ced1124d 0x19e42a38087027a 0x21962328864838f) (w 0x219e4ef8eb1123d 0x117c0e38a4310ca 0x110c3f341c78cf2 0x56c0b3816910ce))) (q (q (w 0x218451481c70b02 0x212c33c85470756 0x2ac20e3c85b000a 0x105c21d8c3b0646) (w 0x21863e68405072a 0x218c25f81c711c6 0x3b42e8877d0c16 0x190c32f80190692)) (q (w 0x6b442d80051096 0x18447141c78af6 0x190c0e3838506fe 0x15ec33c80ed0be2) (w 0xc3a0e3c1ad02f6 0x824479430f8c16 0x8fc455865f061e 0x17c43218205046a)))))))) (q (q (q (q (q (q (q (w 0xc3a104c6790ba2 0x16f485e430f842a 0xd5422183c2870b 0x151c0d480cd0ace) (w 0x23ea1e1c65f097e 0x24da432c8ad070a 0x160422f846d1da2 0x42406686e302d2)) (q (w 0xec41e188650a8e 0x174432f830f0c16 0x219600286430be2 0xf0c43290590acd) (w 0x151c30583b10cbe 0x6b40e382090ba2 0x21ae07680190af6 0x24f243ac061120d))) (q (q (w 0x142429e487780c2 0x25ac3e28f6b0d56 0x1f943fa80710186 0x1b8c43b81a9093a) (w 0x424094811510ea 0x132426684d10ace 0x151c435865f2202 0x17442f88643000a)) (q (w 0x71c104817b0cf2 0x3b400c857b035a 0x22ac29c8fc490d7 0xf0c18789ef11ca) (w 0x182c1d8865f10ca 0x19e42e886430a8e 0x7cc47942098412 0x190c0e3886b0412)))) (q (q (q (w 0x15ec00c80ed0be2 0x7cc49641c7835a 0x71c30785f10c86 0x6b42bd824101da) (w 0x82632f8840835b 0x7c32f83c31535 0x6b41d7899706b2 0x6409385d10a8e)) (q (w 0x6b607681c70c1a 0xc3e483837f11f1 0xc3c0f988611259 0xd242f88643000a) (w 0x183c00c81c10af6 0x8240d680ed038e 0x3b42e881c70c1a 0xf4c1c040198032))) (q (q (w 0x2474076860f11ea 0x6b600c80051212 0x3ae20e3c2531e09 0x60446e81f3827e) (w 0x24740d6892f0cbe 0x23d430580051212 0x6b600c80ed0c1e 0x290c0d24209a27e)) (q (w 0x24fc6f98093061f 0x3b444b3457b93c2 0x16047c5845f10c3 0x6a422187e702ce) (w 0x3342b348658a8e 0x45ec2bd88650352 0x8ec10488dd0cbe 0x1448485d10a8e))))) (q (q (q (q (w 0x23d430089610c16 0x6b400c80ed0c1e 0x8d41e1857a819b 0x24bc1d8820911ba) (w 0x24242e881ad019a 0x18044b0860b000a 0x64076860f11ea 0x8ec07a910e819b)) (q (w 0x2584734837d1fe2 0x24740e48c3f163e 0x24bc4b985f10abe 0x8ec1ed8394835b) (w 0x72442788f48393 0x48488889610706 0x3b42bb892f035a 0x3344b980051212))) (q (q (w 0x324a0d6c01911ba 0x159a077c64b01de 0x197c084910109a2 0x17442a381c11436) (w 0x64066897301da 0x9bc0d783808413 0x1f944b388210db6 0x5940af80171d46)) (q (w 0x62c27c84ff02b6 0x8740c08567030a 0x82447a860d0236 0x144848547067a) (w 0x6b407780cd12e6 0x3be076801911ba 0x6b407790771239 0x1492077c01911ba)))) (q (q (q (w 0x193c4b083830482 0x642ea4181925e 0xab40d4893e835b 0x6a62a38109069a) (w 0x4cc00782791031 0x219449f8093055a 0x290c4b085470ace 0x218c0d480051212)) (q (w 0x18340d689610ba2 0x315c52180ed21a6 0x242407780cd12e6 0x6a632f8019000a) (w 0x197c0d7c60d1081 0x25842e8823511ea 0x6040d4891d035a 0x2424066897301de))) (q (q (w 0x8260768019000a 0x23d42bd8f8b10c1 0x160422f8209035a 0x1448480ef02b6) (w 0x17440d785470032 0x3bc0c081a9123a 0x1448480cd12e6 0x2d4a1e1c0ed0032)) (q (w 0x44042bd84cd09a2 0x151c1e181af11ea 0x6a448e81ad0ba2 0x3344b980ef0302) (w 0x3b400c80051212 0x25fa00cc65f0412 0x400c46540cd82b6 0x34bc86081e681db)))))) (q (q (q (q (q (w 0x3bbc07640ef9e5e 0x60653480ef01db 0x3b60c0860101d9 0x159a0d4c6d11189) (w 0x151c1178dd12262 0x23240d488da835b 0x13cc64941a9a28e 0x8ac0d6c1ad0d0e)) (q (w 0x3b44bf857d0352 0x151c0c086010c06 0xc8c6d440ed8032 0x10140d4ca9d0303) (w 0x25fc189820502b6 0xd248a38f2f1a5e 0xc7419181c2835f 0x2a720e1c405086a))) (q (q (w 0x1f1c0e183d9019a 0x15dc46d84050ee2 0x151c18681af05d6 0x70a0d7c349228e) (w 0x23143b887c707b6 0x15dc77788cb11b6 0x6bc3018601228e 0x12b20d7c01901da)) (q (w 0x10fc24888cd0e16 0x13cc6498ed31452 0x15dc2e386870a32 0x117c33c855f0eaa) (w 0x29a410c85470afa 0x151c2be8041228e 0x6407681af12fe 0x8ac0d682ea8413)))) (q (q (q (w 0x6bc4bf857d0412 0x3b600c854701da 0x23e44bf815b1851 0x26920d6c00511ee) (w 0x8cc04f41af83ce 0x246a04fc17b1052 0x5ec0d741e790aa 0x27c26a81e6835f)) (q (w 0x180c414897f02b6 0x5ec0d681af0c02 0x12440785c2813f 0x237c119819d0342) (w 0xd142b28aa70212 0x23e4202912306ea 0x1d542a385770abe 0x3d220d7c0050cf2))) (q (q (w 0x4243418209840a 0x1d542bb855f134a 0x144c339422f8cf2 0x2a72186cc6b1222) (w 0x8bc0d743c3943e 0x101a0d7c97f02b6 0x23e448388df0466 0xf0c11981808b8f)) (q (w 0x23ba0c0c8f3080a 0x56c0c084d50466 0x24a400285c712fe 0x27c0d786010c06) (w 0x8ba04fc01901da 0x2d20c0c97f02b6 0x18040e241af803e 0x132c24887e0838b))))) (q (q (q (q (w 0x19fc2b180e9003a 0x151c2be8041134a 0x20ec4bc422f92fe 0x23cc48d85c7827e) (w 0x455447b460d920e 0x1b4448b480f91be 0xf7c1298ade8da3 0x203c36888e11842)) (q (w 0x25fc002815b0c1a 0x3b411786030c02 0x14482460d8032 0x203e38584b08da3) (w 0x15f422f86870a32 0x8642a38567087e 0x7140e589390126 0x151c2be897f0082))) (q (q (w 0x6404f822f0c1a 0x234a04fc6d101da 0x232a076c1630782 0x7160ad8c2902c6) (w 0x25fc0e281631191 0x269c75c41c58032 0x25fc0ad837304f2 0xf0a0e5c1ad067a)) (q (w 0x101421d8323019a 0x288c48589130f9a 0x30720d6c1cb035a 0x158c0e5c57d1056) (w 0x29f43cf422f8a8e 0x27c0d681c48783 0x58c46941ad8032 0x58c46d41c592fe)))) (q (q (q (w 0x206654a88c48c1b 0x9e40b188c51076 0x183c19e897906e6 0x20ae4bf815b228e) (w 0x20ac1e189c70c19 0x7148a3897f02b6 0x27c00c88050be2 0x71477788c8838b)) (q (w 0x1d942ee41c58032 0x134c3b290f28c1b 0x4941db87890f0a 0x15942b180e90356) (w 0x151c2be804102f6 0x171c47541ab92fe 0x119447645c79202 0xcf441e8ea311ca))) (q (q (w 0x237c6f38c20900b 0x20ac15688049057 0xcf441f4805800a 0x4cc0a1800f1077) (w 0x144158805107b 0x3e82402c60f02b6 0x171a415c07b010e 0x15f40ad8005100a)) (q (w 0x6ac307897f0a8e 0x21c50c8ea28b8f 0x3cec156819d189a 0x8d447b85470592) (w 0x171c48988e10593 0x56c2be81ab0c1e 0x6ae002854712fe 0x30840e683df06bd))))))) (q (q (q (q (q (q (w 0x257c4bf815b067a 0x6c20e6c0051202 0x34c4e3866d0cce 0x4ac00289071842) (w 0x25aa069c97f02b6 0x34c0e641b18f8a 0x27c0d681c50356 0x31342be40d38032)) (q (w 0x95c38c86c70d6a 0x23dc2a38563087e 0x23dc1e1891b000a 0x136415645c7800a) (w 0x23dc4bf815b0b8e 0x6ac0698913000a 0x6404f81ad038a 0x305c76e897881a7))) (q (q (w 0x25fc3b887c502b6 0xb0a26cc005120e 0x7342f884d90512 0x27c0d681ab01a6) (w 0x56c41e81c50032 0x7342f884d912fe 0x6b40e281ab01a6 0x1ca0e6c019013e)) (q (w 0x17ec2a384610516 0x14b439a87b880e7 0x12cc25787050d2e 0x4240d28567087e) (w 0x243404982ad0b7a 0x117c16488e100e6 0xf0c15885470afa 0x5a40b3800511ee)))) (q (q (q (w 0x244c48d87c50ee2 0x34c0e6897f02b6 0x27c0d681c50356 0xec442340d38032) (w 0x7c14580b48357 0xd642b38339016b 0x6b6883854706aa 0x7162b381af06ad)) (q (w 0x20ba0e6c09f12b5 0xa72144d0170742 0x30e407642c3808e 0x151c00c897f013e) (w 0x70a076c0d3228e 0x236c3e6877107b2 0x15dc1e181631196 0x644bf80ed02b6))) (q (q (w 0x405a076c1cd228e 0x1df41a487670e7a 0x24487842c98762 0xb248bd8461119a) (w 0x106c10a83091152 0x1415c9189083a 0x151c61c88c5228e 0xec40d681290fce)) (q (w 0xa2c26984448593 0x441c2a385630d02 0x1d3c1bb44458762 0x235413d8705113a) (w 0x45ec230846b119a 0x214c1648a1f088a 0x3a40948ed30fce 0x451c1d881ab035a))))) (q (q (q (q (w 0x6ae020845f02b6 0x34c164c12111ad 0x9ec36b88d4888b 0x3b6c1bb872104ce) (w 0x1c643a08335143e 0xe7c4f444d99346 0x236c2b285f106aa 0x73446d87c509b2)) (q (w 0x15f40d5815b228e 0x17c404f801912fe 0x3b42a384450aca 0x3b444b240ed81a6) (w 0x6477780ec8357 0x23941d5891e81db 0x249c7b488ec888b 0x15f422f84651da2))) (q (q (w 0x151c42586e3088a 0x216c0848019000a 0x73407680d3024e 0x13661a28ea2888b) (w 0x216c42583ab1251 0x1014191843a8757 0xeac47145c78f9a 0x212c06683c30b8e)) (q (w 0x645b4800510b6 0xeae22280ed039a 0x23e44838241080d 0x15942f88fca8d2f) (w 0xe2406683c30ecf 0x151c120892d0ee2 0x1d9a402c0050d2e 0x171c49687710712)))) (q (q (q (w 0x20144bf815b0786 0xeac00285470d2e 0x73404f8019088a 0x45ec2b143ab81da) (w 0x11162a384610516 0x108c20e83152311 0x16f452945c7842a 0x237c47d88ad046a)) (q (w 0x8d411f88aa8d2f 0x1fdc7b188b28ecf 0x56c2e386970ece 0x4a43f384450212) (w 0xec488381ad022a 0x10400285471872 0x34143fd85c6835b 0x18bc80989a2888b))) (q (q (w 0x111446045c78f8a 0xd1475188ec8d2f 0x171c472800f08ca 0x674043808d0d2e) (w 0x20343fb8f3b0786 0x6b40ad8005120a 0x1f9c3f681270212 0x15f408a80410252)) (q (w 0xeac00c897f0a8e 0x1a5e06981cd01da 0xd620d7c1af06b1 0xebc2fd8339016a) (w 0x1594020880d1636 0x24f205ac5470ace 0x4c465047f79d66 0x171c1f182db0cce)))))) (q (q (q (q (q (w 0xdc420489a300c2 0x1f140b381c5066a 0x15942f887f70786 0x3acc472815b0a8e) (w 0x305476e406182b6 0x1d1419a877106e2 0x1f140b387ed10d2 0x110c88085d30356)) (q (w 0x56c030846508c2 0x13442f8804108be 0x1862a385670aca 0x218c2358ea3126d) (w 0xa2c00f87e71d66 0x17ec19a833906b2 0x1b440308b1b075e 0x6b4020815b016a))) (q (q (w 0x3b400c897f0afa 0x1594268809f039a 0xeac2a386970ace 0x18040c0401981a6) (w 0x27e30188f480c3 0x3f5a00cc01912d9 0x307c61b40b58e16 0xcf475140d3872a)) (q (w 0x3a8c3a7889c81db 0x180407741ad8e0a 0x90401e40ef8c9a 0x333448380ef1202) (w 0x42400288f7228e 0x22403e8ae2807b 0x4fc119819d131a 0x180c4bf88df02b6)))) (q (q (q (w 0x151c2b291470c9a 0x97c05740ef800a 0x4fc1e9836703ca 0x241c2998b6911be) (w 0x17c47298fc5070a 0x13ac00285470aca 0x7368a382410b7a 0x190c4bf815b059d)) (q (w 0x9042de84eb039a 0x451c01e80ef1202 0x237a01ec00511ee 0x68410282331532) (w 0x19342e1897f02b6 0x1d542bb855f0cf2 0x62077c005228e 0x31e43a241cd8cc2))) (q (q (w 0x56c4bc42cf8bf2 0x7343d5897f07da 0x9046bd89070ec6 0x451c08480ef1202) (w 0x1ca077c019000a 0xfb446f8b0d01e6 0x159419e8979131a 0x15f40ad80410a8e)) (q (w 0x23ec077866112fe 0x451c47c88f7007a 0xf600c80050a8e 0x3be4658f5d11b5) (w 0x3f446e884f3097d 0x5f408f868718fa 0x33344af40f38c9a 0x56c8a7897c870b))))) (q (q (q (q (w 0x102600c83ab92fe 0x3ba2e3cccd11e5 0x73420481091dde 0x1d1436790428ba7) (w 0x1040b390ef0516 0x151c2be87a709f6 0x25fc30585f90ace 0x642a38763134a)) (q (w 0x3bbc78688da8d2f 0x7342e98697007a 0x174c5fd88ca8ba7 0x1f4c0e445d38032) (w 0x174c5fd88c88393 0x1fbc06545d38032 0x27ac15340cb869a 0xd3612d8f330e16))) (q (q (w 0x44c06546d18b86 0x180c2e340cb824a 0x44e119818100c2 0x44c1d58e4b12bd) (w 0x180c47741138482 0x171e11981810757 0x257c61f8b891089 0x50c34b85c7001e)) (q (w 0x90408981090266 0x7342e9803d0032 0x171e36881a48227 0x4cc0a1800f00f6) (w 0x19e44bf815b1e92 0x1b463aa85770abe 0xa6e1b3829b0865 0x27bc2fc8465137d)))) (q (q (q (w 0xe7c1e98be11352 0x353c27d82ef0536 0x43440ce81a10afa 0x25f44bf83ed02b6) (w 0x1b4400c85470ec6 0xf42e981cd0226 0x3cec5208f048537 0xd9c12c8253067a)) (q (w 0x100c5e78a1c8da3 0xa6c36883d50736 0x174c08980190f4a 0x56c2e3429b807a) (w 0x1d542bb855f12fe 0x6aa2e3c00f00f6 0x6942de893d08ca 0x117c0ad800f00f6))) (q (q (w 0xdf42a3897f0afa 0x4cc0a186970b8e 0xf4089829b0212 0x1022089c1cd0ba6) (w 0x180c0c041ab839a 0x247c039812a8537 0x59c0b482ad0afa 0x24942a3897f02b6)) (q (w 0x4ae7018ecd0536 0x9d414e82f51439 0x3c1c0835d14fa 0x4cc0a18195031a) (w 0xf40d5892d0256 0x65608981cd0ba6 0x2494030829b1051 0xbbc68f406182f6))))))))) (q (q (q (q (q (q (q (q (w 0x407c6a7885f08ca 0x8bc86885f90afa 0x247c2a3876312fa 0x640e680610dc6) (w 0x44c0ca803d0ba6 0x6ac095892c8357 0xf42e981cd0226 0x219c0e585668257)) (q (w 0x4242a3897f02b6 0x65403086790256 0x7342e9803d0226 0x16f474a403d922e) (w 0x44e53e8ade80c3 0x3042095c443206d 0x2ec20cac40f0f4a 0x107427d90430766))) (q (q (w 0x59c10587ad0516 0x237c2fd84d107ee 0x42409f89a50ace 0x15f40ad8041032a) (w 0x451c0e68cdd12fe 0x6401e80050a8e 0x43c08f87ee832b 0x72e61180188357)) (q (w 0x158c815833b22c5 0xfdc3b4812b0196 0x72c2be804116ce 0x151c80f897f01d2) (w 0xf40e6817b0032 0x170c41581a28197 0x15dc2af80cb0cf2 0x7344bf815b0eaa)))) (q (q (q (w 0xb3a065c48f032a 0x458a0e5c5470ec6 0x308c1fb816700e6 0x824343422f8082) (w 0x1344248822f0cf2 0x157c06589a50ace 0x151c2be87550aee 0xf40e6897f02b6)) (q (w 0x15f2065c1950032 0x159c268897f045e 0x6408489a50a8e 0x4242b384911656) (w 0x151c0e6857d0196 0x3ae40ca40cb807a 0x8be2de8bf08413 0x2d649a80b5001d))) (q (q (w 0x22f2117c22f0349 0x2d4415822f047e 0xecc20f8309062a 0x13ec10590431762) (w 0xfdc3b487ad22c6 0x33742bb8c2316ce 0x151c2be804102b6 0x2d6268801912fe)) (q (w 0x2d4117cdff11dd 0x4cc0a189a50ace 0x32c1048109027e 0xf42a381cd032a) (w 0x3c4446b40b58032 0xf600c803d016a 0x2d67688baf1fdd 0xd4a01ec03d122d))))) (q (q (q (q (w 0x202c2b340cb858a 0x32bc20d41958692 0xa2c19c81ca8413 0x4a43f3917a8397) (w 0x9d62b38563022a 0x11bc3678b350e89 0x17e48bd81cb10b2 0x1d8c868815b07da)) (q (w 0x1046a784fb04ea 0x29d20e5c5470afa 0x3b9c8b281150252 0xbbc0e589a90aca) (w 0x25fc2be8d4f0082 0x642a3876312fa 0x1dba0e5c1cd007a 0x1d9c266819d093a))) (q (q (w 0xfdc222915700e2 0x259213ac2ad02f6 0x9ec47689270392 0xbf415c8ada8537) (w 0xb3e1f683fb143a 0x12743fb916d123d 0x1641679157099a 0x1fd413a885b033a)) (q (w 0x1fb43f387ef193a 0x4a402082ad0fca 0x15f40848115024e 0x151c4bf815b0ace) (w 0x73401e8019000a 0x34c43342758396 0x22e2069c6790fee 0x23ac5128231088a)))) (q (q (q (w 0x1fb43f387ef1086 0x49c09480411e92 0x159c2be8109022a 0x15dc2af897f02b6) (w 0xf400c87550a8e 0xa2213ac275039a 0x1fe423783ad0e4a 0x455c03884cd093a)) (q (w 0xfdc222873d0f5a 0x21cc465910316ce 0x1fbc0e487f510ae 0x1f943f187ed0fce) (w 0x4a4189804111b6 0x15f40908115024e 0x142a3897f0ace 0x73401e83490032))) (q (q (w 0x1c633c82750396 0xc4c46d81c91195 0x210a144c3490242 0x45409480410fde) (w 0x151c4bf85670afa 0xb3e0e6803d0032 0x9d416780710329 0x458a038c03d0a8e)) (q (w 0x19e42688c3d07ee 0x3a5a0cac5470afa 0x19e45ed829b0ed2 0x9d40b3807284eb) (w 0x1040ad844308ca 0x34c3e9886680e7 0xaa2069c6790fee 0x90448f89df0126)))))) (q (q (q (q (q (w 0x117c0ca807301a6 0x151c4bf815b0afa 0x73401e8019000a 0x19e4038843f0396) (w 0x6560b188d680e7 0x1cc0e6827592fe 0xa6e51e81ac80e7 0xa2a154c68712b1)) (q (w 0x11942ec85f302ce 0x15f422f807300e2 0xa2e0e6897f0a8e 0xb3e8678bb10f59) (w 0x217c16783ad1fcd 0x2d9a167c4d12202 0x11ac167433b8ed2 0x104c13d82a8859f))) (q (q (w 0x1cf41f6835506ea 0x13cc27d87a70f5a 0x30f419d82cf2086 0x56c268856119ba) (w 0x6b44b142a98082 0xae45d842cf9272 0x100c64e87ad056e 0x3c42283ed07fe)) (q (w 0x8cc7a4813d0262 0x17cc4ad433b91de 0x157c16789290676 0x117c26887550aee) (w 0xcee553895a859f 0xaa40ad8547059e 0x151c4bf857d0516 0x72c0e6803d0032)))) (q (q (q (w 0x73413a807300e2 0x1ce411886280e3 0x455c39e81f50bb9 0x110480f91690256) (w 0x10476981150ac6 0x7d62a385650afa 0x34c0ce84450edd 0x1fb40fa88e5046a)) (q (w 0xab42be80410fce 0x73400c897f02b6 0x49c08a81090396 0x1c42a385650252) (w 0x1fb422240d3807a 0x289402088b90fce 0x3d24475857d0462 0x42408a81270252))) (q (q (w 0x25fc4d2818102b6 0xf43aa85770abe 0x1c40e680d30a8e 0x14e4048880e81a7) (w 0x10fc14484451152 0x132c294409188be 0x1a0c33f821709e6 0x7d4466809111a6)) (q (w 0x3b4c3f387ed10e2 0x4a42b1857d0082 0x644bf89a5022a 0x1c417581cb039a) (w 0x24140698547007a 0x133424b4005800a 0xf609f88088033 0x1c61ca838b1779))))) (q (q (q (q (w 0x3ce437540918466 0x16ec3ae40d38e06 0x2ebc37441818e1a 0x46c46c41cb8dd6) (w 0x1c2479441cd91e2 0x9d67ce86c883eb 0xa26475811b11a5 0x2eba145d0c9122d)) (q (w 0x40441ba82a98606 0x6b613d81ad1d46 0x151c4bf80f30af9 0x2c0c7828c1081e7) (w 0xb1c00342cf867a 0x1344880400785de 0xdf6002896885d7 0x5e21c5cb8b02a5))) (q (q (w 0x9cc1b782f50586 0x15dc1ae833d0796 0xdca161c381026e 0x524161839598b6) (w 0xcf40f98eb9026e 0x3d47bc838a8293 0x7ce2bb855f1d72 0x5bc0a942c38292)) (q (w 0x2aa21c5c0f50012 0x2e0a204c36114fa 0x12ac2e24413881e 0x7d4364875d054e) (w 0x157c09984130e12 0x3c041ca44138aee 0xadc16682d90826 0x305c204835d071a)))) (q (q (q (w 0xe0419e840f12f2 0xb0e1be81490586 0xf441cd8b891439 0xd740e38ade86bb) (w 0x29f45bf892c838f 0x305c47183810a8e 0xb0c0a481f3038e 0x52648b828b067a)) (q (w 0x3d2a0f9c7c31381 0xaa444e428b8f9e 0x1d3c1ba87031326 0x18042b242a986e6) (w 0xd763e58f1a8587 0x131a1cac2571611 0x1ec00744098a6e 0x107e38c82b68827))) (q (q (w 0x2442222cb09056d 0x2ff4222446f8f8a 0xa9c1798a7d1d86 0x24c38584458546) (w 0x8dc219449184b6 0x2ffc3ca86c28b8f 0x96c22245d386ce 0x176630788ee888b)) (q (w 0x1b14361803115d5 0x17ee451800e8bbb 0x1a5e3e785bf1c45 0x29e2367c7c90ead) (w 0x8ec03846d188ba 0x1d9e3968f6a8e8b 0x256c3b7cd8712d9 0x7d60fa89668fef))))))) (q (q (q (q (q (q (w 0x258449285c51b11 0x201623b84c68ff3 0x359a104c3f50411 0x4843bcc3b10ef2) (w 0x8d42bd48098292 0x203e22f857c8af7 0x12cc25b85050919 0x20ae39086ec9053)) (q (w 0x204241ec27b0551 0x204608482e5101a 0x121a2bdc6790af5 0x114c364483f8e5a) (w 0x34a420c70b04ba 0x1ad40fa40d384f6 0xd641248f8b0d86 0x1c242a388090e22))) (q (q (w 0x58c0a481210762 0x16fc611893f11ba 0x1c243e4875d0302 0x7e00f8a348303) (w 0x236a0c0c18106f9 0x1c243ae85bf20ee 0x6061be81810292 0x1f7a0fac60116a9)) (q (w 0x264a404c181081e 0x9ec75183750f5e 0x211e32680cc9087 0x210a425cbab001d) (w 0x6044ad48438e06 0x2bc456641f583ea 0x60640481f50302 0x24d20fac7d51251)))) (q (q (q (w 0x7d44ad480996e2 0x3a3a0fac18106fa 0x17e44f948558dfe 0x1c243ae48598c16) (w 0x2196858871490c3 0x3caa0c0c1811251 0x4a43f382fd0e4a 0xea41dd89a50292)) (q (w 0x25fc0b381691352 0x1934066883d12c6 0x18043e5814912da 0x25ac0fa837d0302) (w 0x27ac2158f448303 0x219e70c918883eb 0x19fa434c7e72311 0x2dfc478486ba20a))) (q (q (w 0x21ce0b5837290e3 0x6061be81811e35 0x9ec44e84a30549 0x11b62368f888947) (w 0xdd2415c45f1055 0x21d67f780b50606 0x3f5a43bc64d12fd 0x264a43cc8450856)) (q (w 0x22061b78343171a 0xbae2b382eb0ac9 0x131a441c21d0315 0xc7450548858e3a) (w 0x28d244dca4507b6 0x541ac41af835e 0x70e3b881c29147 0xdf40c087cf12b5))))) (q (q (q (q (w 0x240c3e185d49207 0x240a2eac18106fa 0x2fc42be490790ee 0x235c41e896313f6) (w 0xdf43e185470aee 0x241c0ad85d50302 0xdf40c0877d15e6 0x241e1158b128bab)) (q (w 0x52448185d50242 0xdf40c087d11252 0x52478d837c8293 0x58c2a38f8a8293) (w 0x17561e7879e8303 0x36da481c7091441 0xbd450549159a42 0x1d624bdc43d086e))) (q (q (w 0x1bec4b149979862 0x148c60549c18eb2 0x277e383893893a3 0x151c32689750eb2) (w 0x19844ba49e19382 0x151c4f08d99136e 0x24a44e088d70eaa 0x1d544e78a20936f)) (q (w 0x31ac321857c9383 0x265c2328e170802 0x26dc2a388dd1382 0x124e1198492932f) (w 0x18ec20085df18d5 0xccc4dd8e170926 0x25b48b984939afa 0x10ea4e0c1270abe)))) (q (q (q (w 0x1eec17f82f91f3e 0x282a200cc370802 0x8cc21b82f51f86 0x23d24e7c547148a) (w 0x151c4e789e1954e 0x273c1ed89e0939f 0x273e6be854712c2 0x36641ec87710801)) (q (w 0x27044e7855f0926 0x31aa200c9b7132e 0x124e3b887bb0a26 0x10044944997943e) (w 0xd843a58db48803 0x1d6448b89b786ce 0x273e1ea89169383 0xcfc5bc49c19382))) (q (q (w 0x245c5be82b70eea 0x1d6421b843d05ea 0x235c6cc8197139e 0x2b0449484011382) (w 0x27061148aca8803 0x3c5a4f0c1631e29 0x1c1c2e242298452 0x157c33c875b0eb2)) (q (w 0x1f44200817b0aee 0x27fe6318ba493df 0x1002503c39f06b1 0x2b0c6e44a2197f6) (w 0xbfc1ba4a2386de 0x28f61df8896944b 0x3e2a522c493098d 0x24fc4b38a5382c6)))))) (q (q (q (q (q (w 0x25843ac875f0df6 0x177c5224a698fa2 0x101a522c37f080a 0x1c1c3fc837f0d26) (w 0x157c534875b0eb2 0x10040bd85470aee 0x10064f78a210fa2 0x24a23fcc11b0ffd)) (q (w 0x1c6450f44018802 0x27be17f87348fff 0x1ad441e816f01a5 0xac3c981e49443) (w 0x2e22534c6c50d82 0x4fc5fa4a739cf6 0x10041be4a758466 0x10dc539843c953b))) (q (q (w 0x2e246008bb4887b 0x1ad421e83d9186e 0x29ce0449060887b 0x29a6229813d14d1) (w 0xadc23e82810dd5 0x1b041c386c4957b 0x684255819c870f 0x2b2e20089689583)) (q (w 0x2b3622982630d89 0x2d45c4831d0869 0x21ac769885c863b 0x1e7a435c5470aca) (w 0x410c27d87a70ec2 0x21ac2f885ff0be6 0x1934543897f0082 0x311447d4acf8a8e)))) (q (q (q (w 0x256c120843c95b7 0x235c3788acf15c7 0x426c3624acf953a 0x23bc0938a29087e) (w 0x1ad4567839f07b6 0xa92567ca9d0de2 0x24c49c4ae793d6 0x2b3e567896295d7)) (q (w 0x26ec4f184e91489 0x365a584c96d148b 0x2d168028c370e5e 0xc32584cb0912da) (w 0x40144dd8c6b0bbe 0x1ba226ac4d50482 0x2c244b14b538e5e 0x1a0a567cacf1613))) (q (q (w 0x180c326843d040a 0x2b8c53a88ef0de2 0x2a7446b89170de2 0xe5418e443d959e) (w 0x2b9414f431d8d6a 0x3ccc12d839513d6 0x10f44b14a758d6a 0x1bc418e443d9612)) (q (w 0x13544b6431d8f4a 0x3b642bb831d11ae 0x212218ec6f9120a 0x13560078b8902d6) (w 0x235c4f5900b1c86 0x3b641e483d915ca 0x10f437c8905063a 0xc765658a9d0de2))))) (q (q (q (q (w 0xe1c21f8c751581 0x23bc0ad823314d2 0x256c3268aa712fe 0x1bc41a487d30a8e) (w 0x10f63e3896d15b6 0x27d419f8abd001d 0x10483f49f5931a 0x25fc33f80e9024a)) (q (w 0x19342a38565150e 0x256c4fa88ef0c06 0x3c7c3e3896d0fa6 0x1bc435a8adb159a) (w 0x49635a843d122e 0xf641ea87951d95 0x235c4b186b5024a 0xc745658a9d0de2))) (q (q (w 0x7d407f8a38824b 0x9ec0d68b8906de 0x114c12e878681ff 0xe543e380fe887b) (w 0x2a7418e86f10d6a 0x135207fc125119a 0x24e421e84d590f2 0x3fc37886b5072a)) (q (w 0x3fe54e8125063a 0x496098816b1e91 0x258a4facaeb11ad 0x37cc26a40ff81fe) (w 0x23bc35a83950466 0x256c53a89171692 0x3b642e1890511ae 0x1f4c07f848f0df2)))) (q (q (q (w 0x2a743788acb063a 0x3fe20085770abe 0x23ba18ec2f90e69 0x149404882410676) (w 0x151c49c8491122e 0x437a048c8d7120a 0x8cc092800f019a 0x245c43c8aa711de)) (q (w 0x235c4ad84910c9a 0x1f4c6718939120a 0x1437886f50122 0x151c2bb855f1596) (w 0x24607f84010efa 0x24456586f30009 0xbe45da409181fe 0x3fe5c4836e819b))) (q (q (w 0x49619e827b187e 0x245a19dc71713c5 0x9c44b64401a2ba 0x9c6777864317f6) (w 0x57c51491310fc1 0x9c404844d582ca 0x193407989e084e3 0x9c43e9809112b6)) (q (w 0x24467082708123 0xadc5728b528123 0x21e62258a8a84e3 0x29b2048c0911251) (w 0xe840b487ed1a16 0x4540948fe710ee 0x278e04481d8822b 0x1e8251cc22b0d05)))))))) (q (q (q (q (q (q (w 0x2ec2311c7730c46 0x29a63d587a707e2 0x225a536c76116cd 0x37ec46b4a75995a) (w 0x1d8448a4a8b9272 0x1cd448849158e8e 0x2a764f088d69223 0x1d5c3af85c112b6)) (q (w 0x107a55ec9390e0e 0x2dc446e441f8eea 0x24d46be88cc9583 0x1f0c48389609597) (w 0x24fc56080910f9e 0x24fa483cabd0f86 0x37ec1724abd9582 0x18dc3cd4ac19272))) (q (q (w 0x45343544acf8e2e 0x2b044834adb9ea2 0x2b043e18abc9583 0x258a483c9070242) (w 0x1e7c3b0891514d2 0x3ff40d7839f075a 0x151c51c85ff0be2 0x8ac0c2815f02ca)) (q (w 0x3b2a48ac64d0122 0x2a2a51cc79b0e8e 0x231a48ac707122a 0x245449c4a6996e2) (w 0x2a2e1fa8896922b 0x2b2a55ed0230121 0x2af44dcc9b916de 0x24248ac907122a)))) (q (q (q (w 0x29a447d4ac1822a 0x4844dc81211582 0x235a48ac907122a 0x2445b889b9a046) (w 0x4544824a699272 0x202a560ca690122 0x1f3c5348ac11012 0x202648b8907122a)) (q (w 0x258a405c05d0311 0x151c5d3890792ea 0xcdc4f949158c9e 0x38c42df89b89583) (w 0x16fc71849b98122 0x24544ad89b905ca 0x1e7c20f87a29373 0x1ffc695441f879e))) (q (q (w 0x3b742f889a48fff 0x190c7d48e290606 0x1dc44b184650afa 0x124c4884acb8a8e) (w 0x2b8e1c683e49223 0x38a4575c4932299 0xa2c1f18acf143e 0x23aa145c95b0ee2)) (q (w 0x49c14583131afa 0x24544dc896d1596 0x19342a389068517 0x2456145895b174e) (w 0xf3c15b871d0f45 0x2422e83869373 0x2e1c3988717090e 0xac413f8bb51472))))) (q (q (q (q (w 0x157c37d86b5083e 0x2454317848f0aee 0x235c03788829473 0x38c42df888391de) (w 0x28e648a80911472 0x110c3f687fb14e9 0x3e2c24c816502be 0x1bdc232806f05be)) (q (w 0x151c4b188d7083e 0x29d66be862f0122 0x242565c2d30d8d 0x28e453a8d7d1106) (w 0x4544ad4915922a 0x45648a828b0122 0x245408a8d7d05c9 0xfdc3d64115920a))) (q (q (w 0x19346e787210517 0x151c483809112b6 0x2b843e7895b0c9a 0x4564048917022a) (w 0x13ba404c72f1769 0x112c31b8535014e 0x92c1a949158e2e 0x29d608a89689473)) (q (w 0x6fa570caeb0f79 0x17ac2ae45e98bd2 0x2a5c1ce85eb820a 0xb46454aeb8686) (w 0x2d4e2d18fb89613 0x2d425bcc66f1f19 0xcf48194b518b42 0x2e362cd907296fb)))) (q (q (q (w 0x41924e6c5ab1399 0x15347df4b978b42 0x128e38284a2973f 0x70a5d2c74b1a05) (w 0x119c06341c38f8e 0x2f163e78b80818f 0x40625e7c03b2251 0xef48184bdb847a)) (q (w 0x1bec579875897c3 0x30ac3ff4be38efa 0xcf43e18c151b92 0x1ffe5f1811512da) (w 0x256a5f1cb711271 0x2af446b9155045e 0x35f446b422f8122 0x258a117c22f157a))) (q (q (w 0x8bc3ff4bef8dee 0x1bc40a4422f822a 0x1ffe3e787588293 0x8bc481c90312d9) (w 0x89c035818a97eb 0x2ffe3e785c497fb 0x256c3268a21120d 0x1e9424785470aee)) (q (w 0x15dc384875d0b8a 0x1c243ff855f091e 0x8be1178a6917ea 0x174c3ae819917fd) (w 0x666222825b1e36 0x25a22e9c74b06ed 0x14c1e1422f845e 0x10fc1a587a08fff)))))) (q (q (q (q (w 0x450453e434b8be2 0x6124e3c9e9138e 0x2fac3d64a21843a 0x2fae50d8afe94d3) (w 0x193454c4bf58212 0x286c5fa88dd118a 0x8ac4624bf58212 0x286c1448bf5044a)) (q (w 0x8bc08a80910212 0x5bc5be800e8513 0x103c6088a1b82d6 0x8bc0848091022a) (w 0x3cc46c42898512 0x23c2079c64d045e 0x29d404891551bfe 0xa244ae897101e6))) (q (q (w 0xa2626587e081e7 0x4243ac8c2b136d 0x3cc3e18a75045e 0x1bbc2c7903481e7) (w 0x9fc39786fd06ee 0x1ad457582b71012 0x3cc4b4458f943e 0x1f86040819e81e7)) (q (w 0x1ad437d872d1ac9 0x29d657e88cc936f 0x2bae70f83e117b1 0x2bac57ecaff11ad) (w 0x454079822f0212 0x3ce4b480f31afa 0x27ec08ac2e5045d 0x240c07949fb81e6)))) (q (q (q (w 0x27ee4fd89389207 0x256c4b188471079 0x20f648180f30f4a 0x20f42328a8712b5) (w 0x1a5c4fd89030a8e 0x235a08ac0f3022a 0x454117810917d6 0x5242488198845f)) (q (w 0x454079855f0aee 0x163a079c969045e 0xd2c2b241158686 0x1437885471452) (w 0x1bd4482414981e6 0x202453e858e8333 0x3c7c19e896d0ee2 0x1bc40cc89630d6a))) (q (w 0xd2e6228904845f 0x12462a3913b150d 0x21ac2ff85f32085 0x12442a3857f0082) (w 0x12462a3864d150e 0x193454386cd0515 0x2c7c0050a8e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,274855634311405921422960656412),(12,3837341644433029382212),(15,3136216737647807332357),(30,8301940156211544694937),(38,13825794191),(45,144128933447737351),(48,1013420427815624839),(56,1153027618821636253),(57,162184005533772),(72,139094060081216),(76,1121523314164293729),(77,900812294652559497),(78,105564995911824),(79,9371648620262064889941),(89,66800826099900788803485832),(90,139653480300713),(98,9335070436322008604836),(99,27204041017111690512547879),(100,292758717542432797),(101,490925348289396781),(102,127558852419759),(103,139101174136884),(104,83018967064646),(105,75264155684703896891367558),(118,127005741097110),(119,5608476799326570840088),(120,414377896640176147),(121,139096274690133),(127,106114818867366),(137,139100369043620),(138,631424986422629503456893165740),(146,1139537712271237289),(149,27203967239142594794635270),(164,9335115454169024733204),(170,954862087519273109),(172,99517144965267),(192,463918596079820825),(202,10201260055),(204,92367097765991),(212,77076142299421910446088342),(213,1842018978516606982),(214,1144041312435380374),(215,210474592314418138361150717958),(216,141304358772860),(225,77078356016810342667853976),(226,210474592314386611514491682822),(227,869294245831581846),(228,1139534413736255645),(229,9371990951566763212966),(230,9150287705672744869909),(232,102265387180181),(236,905307647540011140),(243,9298028290349525336116),(245,475422778704764485921533329460),(248,139103322218702),(249,1148557009912299708),(250,1157531218985951398),(252,1153061709319749852),(253,77380661330747888367894688),(256,423372451980943379),(257,141304359002208),(260,572024227247915055),(276,436871705521192977),(279,626462345231986532912641024105),(312,77077581330138582339649705),(314,76170886807767536089759877),(315,436895898602283028),(324,2988696837048477204484),(325,69826371108929),(326,141304358510688),(327,414377898519330841),(333,1040442026183803012),(340,9372067512756603240598),(342,8301940149613401129108),(343,216057927548972),(353,563003285440184340),(356,83568588398613),(359,139650124660884),(370,98966247743509),(373,307038147283241843596432998420),(376,98967322140813),(382,217707194990636),(386,16040902799),(390,77380661434347724711051454),(391,972865490711019652),(393,810733705034899477),(397,8707881124070914588813),(398,131407076245681),(407,864796143695265936),(408,123159329702032),(409,1148557009912176828),(413,1153061709319610556),(421,109962438058089),(422,905329640121639048),(430,140204444229801),(446,136346421878869),(447,140204712902849),(448,12617949353),(449,1157564200911634496),(450,8265010639265697071200),(451,76473118397796776538341508),(452,1157565308946088000),(453,954848893044170887),(458,1139538264241578153),(460,124258908332187),(461,106115557138606),(469,85768417288277),(479,238715522013962260),(480,9445872513898734067886),(481,140199276650646),(485,103915996954781),(487,139100905914525),(499,9298023808193998979227),(500,9298023808193663434908),(510,1139516821281841321),(512,139101173350421),(515,140204712665248),(516,1013429776953229457),(521,761192459464155268),(523,1153061709118423233),(524,9445881489759290073248),(527,1153060607593136285),(530,1153027620096704657),(536,4422080338314117699579800034803847),(542,127007083274373),(546,1139538261221646472),(566,31133160660864922755940356),(567,1148557009174143166),(570,9408884439714182586569),(576,8302007728900203028615),(584,314467601165946973069643358261),(585,1153061709319626942),(593,8523413694880100516009),(606,563000534983155748),(607,224306412503116),(618,215427259313552354673296597012),(620,127004935635091),(629,7969898762884168753285),(638,9445881522749269835967),(640,38387453479846891496267846),(641,16711852233),(658,1153060605781156000),(661,1148524020469465248),(672,1153061707843117231),(673,68725181653069),(701,76775091341556780849152072),(706,382835108740366361),(711,38387859348754407780687937),(739,7121298999746992775313),(745,138001461330070),(746,9445872513898734010525),(747,52232909922324),(748,85770296336469),(749,88859885128367218314510359),(750,8560307180278673342613),(756,122608030015634),(757,117661972979867),(765,815244451219816580),(774,4612109407376003186714),(778,59243416400319521383055493),(782,123709890871453),(785,1139540462795194525),(798,1135030266232471708),(800,436900846606229533),(812,1148557008301310109),(832,563009333223759925),(857,47832312815641),(871,1148554809748234456),(872,76170886942901916948562052),(881,8301940149613870915732),(905,67623992074276),(930,1153045212618367133),(943,140754200305865),(947,9408979015306290381007),(950,9371594577066536214561),(951,136904298406014),(956,563009331411722260),(963,127006747730084),(1008,65287897906426778783719557),(1009,213856219611140),(1010,216055242866692),(1011,218254266122244),(1012,127556503052325),(1013,213858904293420),(1014,222652312633348),(1015,224851335888900),(1016,959366236768223379),(1017,1148557008301703325),(1019,136899466346592),(1020,46731190542358),(1021,1819489987679658030),(1022,3318031),(1023,1148527317930549383),(1025,3252501),(1026,981896882443313287),(1027,3318037),(1028,140203303690415),(1029,184665178586136583),(1030,123705863905308),(1031,109407715909714),(1032,68008718564034979945480213),(1034,3219749),(1035,3252517),(1036,6678405983748827086872),(1038,3350821),(1039,127006747828393),(1041,3252519),(1043,3350823),(1044,574473699433001609407595872390),(1045,1044962118283944007),(1046,563009333223923732),(1047,222105241501740),(1048,224854020571180),(1051,81919455272985),(1052,216060075294796),(1053,99517144940679),(1055,77077839584549018143350918),(1056,129755862343813),(1057,9482775008696390197398),(1058,104464947290247),(1060,127006345101462),(1061,109413353537668),(1062,3252549),(1063,47830702170132),(1064,3318085),(1066,127004935749768),(1068,37782363340203724858834988),(1069,1013398437112578076),(1071,222657145061452),(1072,16711876777),(1073,217709342736460),(1074,490934144717930540),(1075,2398360480550706520068),(1076,2398360480549229871108),(1079,3318097),(1080,74959156763273936035790868),(1081,97867676197011),(1082,1144041310287872150),(1083,572010484829167638),(1084,1139538264241840329),(1085,3318109),(1087,65289853477479070691205180),(1088,9408884439711766380710),(1089,5756068738277277245460),(1090,1139541012484047021),(1091,9335065928324669931654),(1092,1134992872366907445),(1094,18135842856281024290144260),(1099,18135842856281025699545094),(1101,77380587498735596450586777),(1102,1044962122311188649),(1103,140202833862860),(1104,9445872513899875238061),(1105,270245116042616837),(1106,140199679328406),(1107,292763116058705949),(1155,1035879597180862537),(1160,9445881522747927412910),(1162,1139523419156750481),(1210,463922444504809545),(1211,463924093772251215),(1212,12752167062),(1213,9445872497404247769248),(1214,69827377741886),(1215,51682885672982),(1216,7969961822625404731524),(1217,69825297276990),(1218,77077323026176458423279776),(1219,108313439240333),(1220,53332152991769),(1221,382838957635182617),(1222,869294245831483545),(1223,9408812373322977894598),(1224,1076464776492998806),(1225,1071984270166614182),(1226,7859263343236157448361),(1227,1153061709319626924),(1228,1153061708313116883),(1229,66498963579883003948712076),(1230,51682885394454),(1231,959353042293014660),(1232,77380587570808037050065044),(1233,1153061709319864540),(1234,50583374045204),(1235,99516071190662),(1236,69827377725500),(1237,1013428127551529110),(1238,7969952822025367224453),(1239,968391031363379333),(1240,270245118056046617),(1241,1148557009912430812),(1242,977347095474798616),(1243,140204444541135),(1244,77380587498742194661343389),(1245,1148557007965921468),(1246,8302025742199402438809),(1247,4095636601008770613294),(1248,436871705521209361),(1249,1148557007965921461),(1250,77077323035185857238147232),(1251,77380661434351573471559861),(1252,977365238222061640),(1253,977365238222078024),(1254,8191322753158112985223),(1255,139101174472756),(1256,3837359656632179826705),(1257,8006751703236677795904),(1258,1062973770363863209),(1259,8523368657784919367830),(1260,572017632124526614),(1261,572017632124526662),(1262,9335025395928628043977),(1263,16712015944),(1264,53332152623124),(1265,110511187443849),(1266,68010047315148817164320903),(1267,9408852905719019782279),(1268,1148557008301686972),(1269,106115355779241),(1270,8117540287063462060180),(1271,131407076245671),(1272,84122639433780),(1273,3320765255823988736044),(1274,92917927051288),(1275,117110606307475),(1276,117110136283270),(1278,968384434159108228),(1279,76472860026284495696240649),(1280,11946606655),(1281,9445872513898734166197),(1282,8302007728900605714580),(1283,103907405889556),(1284,9445872513899069612189),(1285,9445872497403912134830),(1286,105007722922016),(1287,9335025395928627650708),(1288,121510330744989),(1289,70125667499474967975755911),(1290,105015844151461),(1291,7969952819276588228755),(1292,12013584516),(1293,12147957911),(1294,104465350074518),(1295,17114325164),(1296,292749920375586836),(1297,77379738826909367880007848),(1298,131404391637142),(1299,9335178524913900683425),(1300,47834460618772),(1301,68010047053911997807755400),(1302,69825498669118),(1303,14161330326),(1304,1139534415481462938),(1305,139103053660317),(1306,382843355748802580),(1307,9445746396066468855963),(1308,270245118056177705),(1309,91269532532868),(1310,18135842856279375626797062),(1311,9224371956933029240979),(1312,84122774061188),(1313,10268893316),(1314,1153061709319512252),(1315,117111210000518),(1316,119861063303365),(1317,563017030140600349),(1318,130306960736462),(1319,7969952819276588228756),(1320,972894631594893460),(1321,463918595878494233),(1322,1044959372391325892),(1323,8560307186876347433160),(1324,8117549295912521187534),(1325,7969714102104837128325),(1326,4612100396326712680473),(1327,1044959372659728548),(1328,117112150016204),(1329,45633759518740),(1330,53332153090118),(1331,83023128215684),(1332,70126220951293887028715582),(1333,69823350833184),(1334,137997232824385),(1335,1153061709319880926),(1336,900803498021822473),(1337,7416311779893550694533),(1338,7379400274594278998037),(1339,3320792278522472734724),(1340,1135034664614461636),(1341,9298226493818341236872),(1342,139100905971886),(1343,959382182504931349),(1344,3837251568591855493145),(1345,9298203972522273767557),(1346,12148048020),(1347,572010484829143110),(1348,69825498578969),(1349,2576026970911664750211264705363974),(1350,1139538264241840292),(1351,810733700538114069),(1352,106115020243117),(1353,968391031027835033),(1354,99516339626118),(1355,137454121795771),(1356,436900846605959197),(1357,3320765255824928448516),(1358,83569393983508),(1359,572010484829167686),(1360,69827377856604),(1361,1139534965237235890),(1362,414377900465627165),(1363,436895898602479645),(1364,76169411045732989051043988),(1365,139104127500494),(1366,9187550532977523703934),(1367,1153058409375523029),(1368,140204578291884),(1369,47830903496712),(1370,436896997510029337),(1371,10201341985),(1372,83015275585544),(1373,71333560125763489279221905),(1374,1139458540185002004),(1375,53327991848968),(1376,27203708975707367282163756),(1377,1153027620096827559),(1378,414377898519330836),(1379,5132006769239592416186710917120150),(1380,69825498677280),(1381,1062973770028261549),(1382,1044959371854258309),(1383,1153060609606656157),(1384,4095636594410358423596),(1385,83015275585556),(1386,563017029805252677),(1387,213312571277356),(1388,490941842641748012),(1389,77380661308244735987122336),(1390,959350843269857414),(1391,12617949348),(1392,77380661434362018831892670),(1393,7084410015749225414812),(1394,1040433780048076967),(1395,8560158547195238596744),(1396,12617949357),(1398,68725651431484),(1399,563000536661000252),(1400,141304358969468),(1401,141303955308668),(1402,851279296895164548),(1403,382843355278901268),(1404,382835107532316680),(1405,864776896871931929),(1406,85772108210197),(1408,103366241173637),(1409,99517749108884),(1410,1139548159443697837),(1411,756683907134595081),(1412,108313439338637),(1413,108307600261140),(1414,69825297104947),(1415,563003286043729945),(1416,83019436843078),(1417,47830903496724),(1418,88516524711956),(1419,38387896237737305700835372),(1420,136903762026582),(1421,382841706011574301),(1422,69823350931488),(1423,139652338819167),(1424,15503515688),(1425,1044959372659425413),(1426,109953914445833),(1427,238708374114467845),(1428,62870636653085369849487502),(1429,53332153073729),(1430,68725651243059),(1431,563000534983155732),(1432,328785314934104086),(1433,900742467610157078),(1434,12751913011),(1435,136904768676053),(1436,990910679572709509),(1437,1013430876733325513),(1438,66498779337643682792120370),(1439,137454121820307),(1440,136904768659657),(1441,136904768659609),(1442,1148557008704118973),(1443,4543769842966944693432111093366920),(1444,436896998315434013),(1445,136904768675993),(1446,68725987065885),(1447,4095636596059961507884),(1448,122060220833945),(1449,1040455223679312073),(1450,53332488675393),(1451,292766963879641105),(1452,7084252354570109820981),(1453,99517748904069),(1454,981902380739747991),(1455,35735805804552),(1456,562985691106377760),(1457,972895731307806868),(1458,562985690770677785),(1459,69827176357953),(1460,562997787881611284),(1461,562997787881807901),(1462,1000286986507414643102997331993),(1463,140754200232137),(1464,16711753881),(1465,16711950537),(1466,4058752127208035762198),(1467,562997787881611289),(1468,1148538315932745878),(1469,140754200305879),(1470,12147957893),(1471,562996688168656916),(1472,140754200305877),(1473,139650863194285),(1474,127558852591782),(1475,136904701427878),(1476,12953575596),(1477,117657945956485),(1478,1139534415213011077),(1479,77380070868302693309612176),(1480,136904298913985),(1481,76169411045732988648333445),(1482,8302007728900404797638),(1483,968391028141875336),(1484,1013430327178879174),(1485,118761685827731),(1486,14429642884),(1487,6107619353),(1488,1148555359034204353),(1489,8302003222551192674454),(1490,137998776655966),(1491,17181909223),(1492,106115557081245),(1493,13356122247),(1494,103366240952454),(1495,139654017376430),(1496,38387490413869084560539692),(1497,3837386689776091471910),(1498,130857454854319),(1499,69521204589670400624230553),(1500,972869339471618183),(1501,7969808689242353901701),(1502,1153027619291398301),(1503,77379554481080115515695264),(1504,77380587521266241387438240),(1505,77379554476576516559077533),(1506,139104932864213),(1507,7969898751339095335045),(1508,8597155632980245651604),(1509,1071983720075149383),(1510,77380661420841874503508146),(1511,342312608973602825),(1512,11946737687),(1513,972865490711134341),(1514,16711999704),(1515,9445602264932722991264),(1517,58337533764408135539343493),(1518,127006345150639),(1519,463922444504735766),(1520,68725181423645),(1521,16711360584),(1522,140200686010534),(1523,68010268703105347361185942),(1524,1013431976379195542),(1526,1035937873579024425),(1527,126450884223017),(1528,117661166788679),(1529,1044962122310688903),(1531,7969952822025031950489),(1532,619037123143232545580559597714),(1533,69824827531289),(1534,328798508603834385),(1537,117108257235078),(1538,1148541612990922909),(1539,77380587521266241387331744),(1540,1017921279804940452),(1542,1153027619425738912),(1543,127005539614855),(1544,1144019870616305812),(1545,16040476847),(1547,12148138134),(1548,9408852906269715611798),(1549,79169199677481),(1551,1153027619224289430),(1552,140199880654998),(1553,69827377684545),(1554,864788446912512165),(1555,9445872497403912102053),(1556,140200686035094),(1557,1153061709319479477),(1558,136904298922177),(1559,6494006103054195196039),(1561,12752167047),(1562,9335065929974743187604),(1563,139101174472878),(1564,562996688168853533),(1566,69823350874141),(1567,1139516820744937641),(1568,9445872513899606802629),(1569,69827377872958),(1570,109959283810345),(1571,9445872506202152796324),(1572,1134992873709256724),(1573,69827377684542),(1575,14647106647829904506884),(1576,14647138180724011745284),(1577,222657480679500),(1578,84122774159492),(1582,950352440175247492),(1583,117112149426308),(1584,66498890031610683836121220),(1585,139103321989265),(1586,4462657519994195737160312458649670),(1587,3136320334185749331972),(1588,31131979875570177766735876),(1590,106115355779217),(1591,1130522268155822230),(1592,144131132672245765),(1593,53332488708128),(1595,88520819679252),(1597,572010485097168925),(1600,53332421550112),(1601,46731391868947),(1602,1148540514956067020),(1603,1153060607593251003),(1604,25389360799403214108672004),(1606,122604070322238),(1607,65289669037080275546341511),(1608,8117540287063797440669),(1610,9408812373322977894601),(1611,1823973793681547270),(1612,8301940153461960220805),(1614,8523595835),(1615,1787975784061992985),(1618,76171477229694629965070496),(1619,990910679573217301),(1620,990910129817329812),(1621,68725651243067),(1622,292763115857453076),(1623,69827176046639),(1624,69825296998447),(1625,1148557009039663292),(1626,103366241058964),(1627,3542180230654153293840),(1628,3320778767723590647824),(1629,1040453574143418569),(1630,12617949332),(1631,999917329072070806),(1633,68725651284027),(1635,382828510462550021),(1636,3837386691975785865248),(1638,139101174407316),(1641,139101174407332),(1642,2515249074903823188992562502352900),(1643,5192923324204900820964112870932630),(1644,77380587498746592842129556),(1645,77380587498735597255950484),(1646,69825297129531),(1647,141304359002176),(1648,141304223744064),(1649,141295700901952),(1650,130857387614409),(1651,990910129817288852),(1653,103908211408928),(1654,77380587633858430154317856),(1655,3837283095438648746009),(1656,572024229395554336),(1657,572025876515348512),(1658,25389360799404313821626372),(1659,108312969494662),(1660,68723839295520),(1661,1040435979474034838),(1662,468396903785209861),(1663,1040449725718405270),(1664,122604070346814),(1666,4362461201),(1667,69826370871355),(1668,631424986680919950936589779111),(1669,1819489987478298665),(1670,1148548762098712766),(1671,999917878962176132),(1672,972894630990749843),(1673,972895731106521223),(1674,999917329072046230),(1676,50583642480708),(1677,9335115471767049961629),(1678,117110941851805),(1681,70126220906306276918108296),(1682,563017030140698653),(1683,1824027674583752780),(1684,1121517267924459668),(1685,1148557009912430780),(1686,9408965499558397796542),(1687,563003286044188704),(1688,563003284902903825),(1689,563003286043754525),(1690,999917328870326343),(1691,999917328869679127),(1692,981902929958609095),(1693,8523395679932774949014),(1694,8560262142083443769477),(1695,7969952822025031950483),(1696,9335178522162772680869),(1697,9445881521098660233422),(1698,9445881522747927675086),(1699,65289669010057028514799751),(1700,6936791021114887479429),(1701,999917878962102407),(1702,8523395679932774531204),(1703,69827377872990),(1704,66498484090639526938181777),(1705,139654017458350),(1706,3837359659931050475552),(1707,4021732521227411881988),(1708,269898736994379865885369737277),(1709,468430992672694351),(1710,292766964148019217),(1711,53331683303456),(1712,104465551450281),(1713,1148538315999994054),(1715,563017030878896181),(1716,1076488417469587590),(1717,123709890928846),(1718,119859250946199),(1719,140754200223897),(1720,11140587543),(1721,12751003671),(1722,77379554490087314904653984),(1723,139104932864215),(1724,140204444491992),(1726,139104932864153),(1727,9335065929974743072916),(1728,2408769074122807399450644627130253941163556996),(1729,38219686411668413205998678092641648788),(1730,569520428118590078569229238409),(1732,140204444418241),(1733,972875386315767943),(1734,999917878962176153),(1735,1153060609606516909),(1736,69827377766429),(1737,1153060607593250989),(1738,131404995559591),(1739,1148557009173881022),(1741,972895730300928153),(1742,1035950523265114246),(1743,569517707998579934010404946054),(1744,8486475169636828758163),(1745,972865490711117959),(1746,62870636653085369849487496),(1747,7121298999746791473297),(1749,31435871762645741338148927),(1750,38388007003775089955758153),(1751,1153060607123431581),(1752,76472675617387814239641748),(1753,61661563169435711748235396),(1755,9187550532977523703905),(1756,5903665252851260727429),(1757,136905037242564),(1758,117110136520837),(1759,14295670917),(1760,972895731307823254),(1761,990910679573143700),(1762,1121517267790143636),(1763,136904701427847),(1764,1035932379846656168),(1765,1148557007496159389),(1766,104465551237252),(1768,1842020078028251140),(1769,232759931426677612220204130308),(1770,990910679573217349),(1771,120960709206217),(1772,16711868617),(1773,1153061707239014572),(1774,99517748977797),(1775,1013430876733251732),(1776,1013430876867567764),(1777,9445872506202488479932),(1780,972895731307823239),(1781,563003285842878496),(1782,563000535318634528),(1783,137454457340082),(1784,990910679573217413),(1786,238708374383042582),(1787,436878302859436054),(1788,436895897662758937),(1790,136904700715105),(1792,8117540287063193264261),(1794,544759511306622050728527675525),(1795,9445881514501254799550),(1796,7969930299079226761349),(1797,1067452079008948356),(1798,9445872506202152771741),(1799,9445872513898734166173),(1800,1044962122311188615),(1801,633901772974199541394918645908),(1802,9335178530960543547549),(1803,140204712665261),(1805,1139548159443837116),(1806,544758906216522944908151144581),(1808,77379554490087314904318097),(1810,972895731106570390),(1811,1121518367436087446),(1813,972894631594926228),(1814,53332622934041),(1815,292768063391268881),(1816,140754200355032),(1817,77379554490089513994952861),(1818,999917878962176135),(1819,1121518367436087431),(1820,972895731106242695),(1821,1153058409711075525),(1822,633901773859697305627943149716),(1823,328780366661992465),(1824,81917643235378),(1826,1139528917520589001),(1827,9335025395928627650713),(1828,1139528917520195737),(1830,544759511306622050728527675537),(1831,9445872513898734117019),(1832,1130525566757953671),(1833,76472860125378542650794137),(1834,1013427027636887700),(1835,68010268698602297154412704),(1837,69823350931481),(1838,990909029500231833),(1839,990910679572709523),(1840,77379812613877415105822880),(1841,16913375373),(1842,972894630990479507),(1844,9335178524913699397813),(1845,9408852908469007302810),(1846,1153061706366836926),(1847,9408852908469007327386),(1848,8191327264458146988164),(1849,1153060608667254995),(1850,9445872495206566863053),(1851,138554371571901),(1852,999919528296767623),(1854,1040449724912705683),(1855,436884902144081949),(1856,534855084371945943980223701127),(1857,53332488675360),(1858,569519521424225367597751271558),(1859,53330676531260),(1860,990910129817165977),(1861,999919528296767638),(1862,8560239617486827618436),(1864,117111478493331),(1865,7969898751338826875015),(1866,972888031169290375),(1868,752158319288533062),(1869,140200685912214),(1870,9335065929974743187652),(1871,1148557009039925468),(1872,1148557009039925461),(1873,127005539770518),(1874,959366238378950809),(1875,972885831676248197),(1876,972895727280791687),(1877,1139527816666587289),(1878,1139548160517439581),(1879,3837386660635610390535),(1884,12148088980),(1886,4612122903329531928601),(1887,65289853509024612403519621),(1888,139654017433777),(1890,47834460635158),(1891,2535603286540910613948541442342918),(1892,1153058409375604949),(1893,8707908162161353261224),(1894,1139514621720789020),(1896,15503769769),(1897,1842018980395655174),(1898,563003285440069692),(1899,123709689569481),(1900,126451958227017),(1902,9445872513898734149806),(1903,1139532205316579349),(1904,29139004497942),(1905,792726454290980997),(1906,572025878662783005),(1907,563017029805056045),(1908,7859218291844841676948),(1909,53332622778385),(1910,51682885648409),(1912,1013431976379072665),(1913,1017926228882333860),(1914,1148555907514613893),(1915,563000534513369133),(1916,1153059506269577376),(1917,12027736547755672788998),(1918,69824827367446),(1919,106114818891945),(1921,129757941899301),(1922,106114818867350),(1923,35738289143837),(1924,68723839320093),(1925,1148541614467629209),(1926,139101174407337),(1927,8560149533948669903012),(1928,69824827367449),(1930,53327991848980),(1931,184665178586120209),(1932,7969961801733610061959),(1933,17181909161),(1934,83019638169685),(1935,1139538264241643693),(1936,118211795820692),(1937,4021858626415561875526),(1938,1153061705090981983),(1939,77077802650529023699435670),(1940,140204444549345),(1941,572025879535558743),(1942,140204444549313),(1943,563003285574426644),(1947,959382182840967316),(1950,990909030104375444),(1951,574474002033391393987513073798),(1952,53332488675353),(1953,8560081978854747472005),(1954,12752216230),(1956,5030592243528567645568295047970964),(1958,1130524467044843668),(1960,9445746396616225054880),(1961,105181121517887267174752284),(1962,4685909891720273322016),(1963,122609573044256),(1964,140204713033921),(1965,8560262138234817019975),(1967,8523364151435908554902),(1968,1139534415213011092),(1970,6235706646178032681105),(1971,77681453772965764817666184),(1973,1148557009174143198),(1974,9335047902374241239068),(1975,1153060606586691772),(1976,140754200207513),(1977,77379554481080115246923921),(1978,47833453633555),(1979,463918595274121235),(1981,4058752127208505663561),(1982,1148557008368713906),(1983,54432000286740),(1984,423386199231766547),(1985,1044928033289609351),(1986,118207768879236),(1987,954862087519248519),(1989,463918595878494230),(1992,563017029335531597),(1993,15717068780756244143063044),(1995,7969961813278951940243),(1996,8301994206003068993669),(1997,436899746289025041),(2001,85771571437601),(2002,77077544414117043620905126),(2003,109957673000977),(2005,9335178530961348853917),(2006,9408852905719624155286),(2007,1139534415213011140),(2008,1148544911525953705),(2010,999917878961823879),(2011,118211661512857),(2014,69826371051545),(2016,30830486416546749686530052),(2019,1013429776953213073),(2020,123709689569425),(2021,1153060609606779053),(2022,1022438075987951764),(2023,47833118089224),(2024,53332622811168),(2025,1008928926910300366),(2026,240187571441019956135555612716),(2027,1044931881915850887),(2028,126452360929359),(2029,136903760969752),(2030,86321931657350),(2031,83019436843090),(2032,191870819483724),(2033,307037240588872628475169177628),(2034,1144037465621504206),(2035,69825498456124),(2037,51682885648391),(2038,1071984270166507670),(2039,15973802153),(2041,66498963705999737574629509),(2043,21762140573662811898560516),(2044,1623493642813708484612),(2047,7969754636151019479186),(2048,563003286044024861),(2050,140204712665279),(2051,122060287959187),(2052,905316443633033350),(2054,1153060608667254963),(2055,7822122094977765023765),(2057,8744747577974843482260),(2058,67103352950413652806238343),(2059,18135842874295424141901830),(2061,1062977068563013765),(2062,9371756706103030153236),(2063,572004986935435337),(2065,47833118089236),(2066,864795044384989340),(2067,1787942797505085444),(2068,64987179116064012466552977),(2070,1783478785128718412),(2071,104465148747926),(2074,1148555359906676908),(2076,563003286044188737),(2077,8117526769666905809044),(2078,990909029500002437),(2079,66498890031625530464845957),(2080,963883583378350217),(2083,118209446723737),(2084,972865490711109768),(2085,81915763957782),(2086,314474553411819013518439956524),(2087,13745371881480),(2088,382835107062530056),(2089,9408965514403885097150),(2090,8301994210403799998597),(2091,7969952794534355206277),(2093,1071984270166507591),(2094,7342659923133277651031),(2095,954875284611965077),(2096,5903665252851260653701),(2097,7896134315035445108887),(2099,972895727750684808),(2100,108312298430598),(2101,103908211294240),(2102,707149264137011332),(2103,65287787225962336325009542),(2104,9187491977934352736390),(2106,999917878961815702),(2108,4685936917166730846270),(2109,31131795439656287464644612),(2110,4612122914324849532953),(2114,864788446912544809),(2115,436884902143983641),(2116,68726725238869),(2117,391853304118059033),(2118,118210252030105),(2119,97311141642272),(2120,3837251556495415607321),(2122,1035941177416278183),(2123,69827377856572),(2124,572025878662881333),(2126,572010485164728400),(2127,382843355748802585),(2128,7969952812676565639318),(2129,7969714099905612619911),(2130,116004651442196),(2131,1035941177416278159),(2132,810742502202318997),(2133,222852783928994738480156295172),(2134,68723436593188),(2135,572024229798355023),(2138,3837359658831538552840),(2139,1480737233094692327419541605974025),(2140,25691813696313195137073177),(2141,3837283095438514528281),(2142,68010268698602296885641361),(2143,68726725271643),(2145,68726724976693),(2146,108307734503444),(2147,436895898468458528),(2148,12148088853),(2149,105007723020320),(2150,103915861745684),(2151,1819524072808636460),(2154,1139540463197888669),(2155,990910679572783237),(2156,1062960026334036105),(2157,554003234286264358),(2158,33551012273072582468943916),(2160,468430992672546863),(2161,7969952790685863182469),(2162,53332622876701),(2163,7933005268139679883414),(2164,436895897461628957),(2165,53332153090070),(2166,391835709247488007),(2172,1148557008301703358),(2174,88255421988844984502124548),(2175,572025878461669447),(2179,68725584339004),(2182,88859885123832280323784710),(2183,76472380379406792505098386),(2186,106115020071060),(2189,13429792677399779303468),(2193,140200686010518),(2194,141304224292960),(2200,310765968152494085),(2201,391859898503315476),(2202,47834460266516),(2208,9445881522747994398892),(2212,468400752277233669),(2214,1148541615004565708),(2218,139100368904345),(2220,12148064406),(2221,9335047906772287815708),(2222,139101174407189),(2223,4021858607171692167176),(2226,69825297096763),(2238,1148515773058433174),(2244,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a08ac115056d 0xf3c08a87190c46 0x7e208ac8090ee2 0x1f1426386670c36) (w 0x23bc5a4895b0c47 0x157c2bb8475022a 0x1bc41a586b510f2 0x1448b819912c6)) (q (w 0x1d3c1b8411581e6 0x117c06888488d2f 0x9fc5da86eb0606 0x34635a80050de2) (w 0xfdc3308a690af9 0x25b4378883d8a8e 0x6644b186b5022a 0x45607980050122))) (q (q (w 0x452423c47d001d 0x142bb855f045e 0x1ad441e411581e6 0x14378819912c6) (w 0x4560798091022a 0x1eb2117c45f1d89 0x1c841bb883d87da 0x56c37586ed0e9e)) (q (w 0x1934543857f08be 0x1b36366857c90d7 0x240e53e8c87056d 0x3d6a4fdc7470f3d) (w 0x1bc45148ec5087e 0xd0c1384a69800a 0x287c1b7874f15d7 0xc0c05a4aff84f6)))) (q (q (q (w 0x117c2a38a649693 0x259a532c1151da2 0x163c4b644918922 0x12460028ed90922) (w 0x2354899822b09a9 0x28a42a3856509a2 0x2a6c115913089ab 0x3b6426a897711ae)) (q (w 0x13440028a650be6 0x24451485470aca 0x44d446944d581e6 0xf0a26ac2e509aa) (w 0xe7c0a487191e3a 0x2a6c0018001035e 0x1476c896312ee 0x17cc51484d1022a))) (q (q (w 0x24424885470aca 0x526532891701e6 0x1bc40688aff0169 0x1bc435a8395000a) (w 0x2d608a80f3000a 0xa9c068c3ed211d 0xe5412b82050d2e 0x3c743aa83c31e92)) (q (w 0x157c2bb89390126 0x143788ed90122 0x424248811501e6 0x135405a89170292) (w 0x2464ad80f30122 0x52615583a1202d 0xab47c386610af5 0x56c24686230afa))))) (q (q (q (q (w 0x29a4296853308be 0x16f404984b70966 0x15dc49c8abd11ae 0x45437885470abe) (w 0x28a421f8ed90122 0x6be0798005016a 0x245c0d781271021 0x3cc00280b51db2)) (q (w 0x2460488115050e 0x240c1398f0f06dd 0x96c36487950f32 0x2d61c083df067a) (w 0x45437885471616 0x432407980050122 0x1d5a048c1150122 0x125434340f38b6a))) (q (q (w 0x57e0af8184822b 0x3b220d7c1650afd 0xbc6e244918f9e 0x3cc36083870f26) (w 0x62a26ac44f14be 0xbc6bf457b80de 0x113c52f85af070e 0x131a2c7c6b50dfa)) (q (w 0x283a311c61f0c62 0x124a3cac1390aaa 0x2f144a34493880a 0x2f14489481192b6) (w 0x18d47064a65921e 0x2af611b8bbc94d3 0x15d24ddcb451375 0x2f6622d8b23005e)))) (q (q (q (w 0x282e21c83211415 0x22863b888a11345 0x374c5f5c54d150d 0x2fd6032851b092a) (w 0x2cd25ffc3a11a15 0x19346714b3587da 0x3d543434c018d06 0x305619a83769817)) (q (w 0x30dc1aa8b8904fe 0xada60ec39f07b2 0x8344624c3184fe 0x24942c7891e9877) (w 0x315e126910c989b 0x3dca62cd0231241 0x24462c4c5b8b5e 0x160427c8fc098b3))) (q (q (w 0x26763a18339133a 0x2a7462c90231899 0x31360b1818700de 0x3136626902311f1) (w 0x297a62cc091128d 0x1b1a635c6b50dfa 0x31aa63ac71708aa 0x267449a83570492)) (q (w 0x1b2c0c3806f00c6 0x2404489816321da 0x282a54eca9d18b2 0x29c263cc7d30c4e) (w 0x1c645c44c7d8b1e 0x378c63e8c7918ff 0x18c4ce8355073e 0x1b2c0b1818700de)))))) (q (q (q (q (q (w 0x22ba4ced0ed0fa6 0x1bc034890d18b6 0x189c4ce8163030e 0xfb4505499d8fa6) (w 0x237c2bf83db1306 0x83c1038661115a 0x26ec4848163030a 0x2c543e98627133a)) (q (w 0x235c6268c59153a 0x26763818758915b 0xaa613d88430551 0x1c0c06980531139) (w 0x2a7676082a081a7 0x3cfa17ac2f5056d 0xb5c14f4c4d84f6 0x1d2c2148b890f3a))) (q (q (w 0x149413d8ea306ea 0x31e62f8868298b7 0x31f635a825d1645 0x1c84376899320b9) (w 0x1cec4c187a707da 0x2492376c64d10d6 0x239a435d02313c2 0x2a724f0c6270c5e)) (q (w 0xd5c44e82490a1e 0x9ec19a874f1326 0x2fcc8048c4c953b 0x2a763a78345153a) (w 0x45025a4cb491fdd 0x189c3e286591142 0x1c8482d85828cb3 0x19644978fbd0cc2)))) (q (q (q (w 0x242c0b186b311c6 0x9ec04890231242 0x20ba435c86b115a 0x20ba1d9c3a30766) (w 0x21aa485c3a70772 0x316a435c8ad0dfe 0x8140c2815b183a 0x2c542924c5b8a4a)) (q (w 0x2f440c34b158fa6 0x7d41528059153a 0x7d613d8c5b0f8e 0x24720e1cb450385) (w 0x15dc0fa89130dda 0x1bfc0e18b1504f6 0x235c456857710d6 0x287c1a183768387))) (q (q (w 0x1bb619b835483eb 0xfb4377874f06dd 0x27644c1845f0e42 0x15f2435c57f0b06) (w 0x1eb44c187211796 0x15547078150915b 0x189c59d85750e92 0x244e22787d30b5e)) (q (w 0xeb41ac82bb0845 0x2a763808b40923b 0x2c563e785b11c61 0x276a2eac6350ba9) (w 0x3b447f7845f0e42 0x7947e380ae93b7 0x189c6f187190d56 0x2f4608c88ee9797))))) (q (q (q (q (w 0x107262dcf111251 0x14c1ba4c878456 0x324e52485749917 0x3f0264dc05f0311) (w 0x160c4ec84fb0076 0x1934086811d02fe 0x3bec5f58f529943 0x21aa42ec85d10fa)) (q (w 0x21f613d81630cc2 0x2f2c28685130dcd 0x8ec524845b0d72 0x15cc5078f6f0b96) (w 0x1e7c4fd87490ee6 0x23bc1ed863514d2 0x1d2479e4bcb8aee 0x23ac1ed86350f3e))) (q (q (w 0x42443e8bcb0b1e 0x21f662d81c30232 0x1c84254849f0dcd 0x15cc50787a70b96) (w 0x27ec3cf87490ec2 0x15dc5e883db0c6a 0x21f432686790212 0x2444a381c318b6)) (q (w 0x261c5c48a0a8953 0x21f61ed81e52026 0x261e62d91250951 0x172c50785451dd9) (w 0x1a1a5e5c64d0aee 0x5f46e88c0110ba 0x123c6508abf02ca 0x1b2c048877d1796)))) (q (q (q (w 0x103c08e81190212 0x15fa0bec64d0fa6 0x5f45e8485d8a8a 0x70c0488987128e) (w 0x12620becc5b0952 0x59440544a98996 0x261e0b28c9a9017 0x276427d854d1971)) (q (w 0x19342c189c10afe 0x1e7c43e8f4c957f 0xf6c3e9823b21aa 0x5f448b487d8c6a) (w 0x1c0c154875882fb 0x5f458a895a8553 0x19346fe89d8962b 0x316458a817d02c6))) (q (q (w 0x27661138e3e82fb 0x342a58ace11001d 0x2f2e211841d07e2 0x25b4477865912b5) (w 0x251c0e1811902fa 0x45042ea46598122 0x17563b886351142 0x43aa0bec17d12d9)) (q (w 0x172c507854502c6 0x42433c8577091e 0x283e0e1865917a2 0x3cf25f5c1091e79) (w 0x193c42e4c018c6a 0x4240b189391802 0x70c32c8bd1141e 0x23ba32cc091128e))))))) (q (q (q (q (q (q (w 0x5f43e181190baa 0x5f662c86590386 0x245a0e1c74d10f1 0xe441f2417d82fa) (w 0x1f8c400812c87cb 0x1f9c0b48c50825b 0x5f60be88d682d3 0x106a2eac01b06a5)) (q (w 0x21d232cccad1516 0x82243ac27b1486 0xdc1aa8a3d0e7a 0x21d44b68905001e) (w 0x4d408488ef075e 0x3c1a104c141028a 0xa0c1bb887587da 0x826104817c941f))) (q (q (w 0x1a9a545c2351ffd 0x1bbc28c8a490a26 0x67c02c804b093a 0x15d421f816f0506) (w 0xb44cd4bd18b66 0x3c1a58bd09803 0x8d45458c0112d2 0x1d342ba848f11de)) (q (w 0x189c2b785530aaa 0x21d41b74a8b8b66 0x306c482487584f6 0x3166102823f114e) (w 0xd2c62c8bd1148d 0xebc43a85530aea 0x16cc3a8874d0aaa 0x15bc5458969091e)))) (q (q (q (w 0x1362523c6270b66 0x291c4ad44d982d6 0x131a523c20902fa 0xa0c37780570a2e) (w 0x3c03e847d0892 0x1cc41e74a8b91ca 0x29247d582830dde 0x3c5f9804b0d72)) (q (w 0x35fc5458235033e 0x154c2aa874d0e92 0x28ac4724a8b986a 0x189c545903d004e) (w 0x3bf449f4a8b9afe 0x56c0b7800f207a 0x15543138a8b17a3 0x24452389c9186a))) (q (q (w 0x3a545c20902fa 0xebc2aa8751141e 0x9c62c819e941f 0x5f45e88875141e) (w 0x15543a88d7f0c4e 0x82454583af186a 0x5f40488a471392 0x283e31a8dc290eb)) (q (w 0x24d45078c3d11d5 0x291c4e4887512c2 0x8260be80910412 0x9043e98c1d12f5) (w 0x290c08486271252 0x21d60be8209028a 0x3a4e4c5b31b15 0x15543a889c91d4e))))) (q (q (q (q (w 0x27262d98d7f186a 0x190c7298661125d 0x15144e4815b0afe 0x189c2d98875186a) (w 0x245c4ad820902fa 0xcbe5c1832e8413 0x25ea05cc0b901b5 0x2e2442448758fa6)) (q (w 0x82437d8b429393 0x154c2b6420982fa 0x1acc46b4a0f8c3e 0x291e4948dcb11de) (w 0x15f2545c75106dd 0x59451e4bd18e7e 0x307608c81850232 0x2ecc2c184051ae5))) (q (q (w 0x258c49c8bf10c9e 0x154c3a94c9b8aee 0x328e5c48a229943 0x28f2660c6351c1d) (w 0x15b2662c11921da 0x42a42b94ccb8e92 0x51c1b04ccf8d8e 0x86e10d8e3e99a3)) (q (w 0x15ca4eec5b713b9 0x65e2a98a0f032e 0xdfa674cf2516e9 0x340e7508aab0cce) (w 0x39ac4de8e4707c9 0x16cc31389e90aa6 0x3c03b80b887cb 0x30dc29e813518da)))) (q (q (q (w 0x37c42b78b090792 0x1e7c6608fcb1676 0x131c3b98553141e 0x189c12086af1cea) (w 0xb7c66240b98b66 0xe7c61b88ef122e 0x1dcc3cf8cc11cd2 0x333a584c9050c4e)) (q (w 0xf641ea87470e92 0x292438b8de30f36 0x189c46b8b09098e 0x16cc1208f509613) (w 0x26644de8ae29983 0x1a9411a85091cda 0x331633685b31ea2 0x23bc68bc6b3122d))) (q (q (w 0x34861ed83d51a3f 0x61c102815b158d 0x21f44774ac78316 0x2e2456381090232) (w 0x1d2c6f18719122e 0x1d2459d893900de 0x235c48286270f3e 0x1d247098cda90fb)) (q (w 0x1bba563c6270f3e 0xa0639882810906 0x53c09d800f1946 0x1dd415b887d158e) (w 0x1e7c4fd87190e96 0x330446b8d211bc6 0x3b6449c44838c4e 0x96c3a5835e90fb)))))) (q (q (q (q (q (w 0x1a924fdc3d51406 0x2b1e2d78a038a5a 0xf961f28cc5098d 0x542651c7350f7d) (w 0x1bfc1384cc581ea 0x2cec5638a6099b7 0x34863a48e9c958f 0x35962d886271c79)) (q (w 0x31063b98c41141d 0x378c3cf86b91a41 0x39cc74e4d218c4e 0x35ce3138a491556) (w 0x12426bdcacf098d 0x24e2690c5b11a42 0x19b43b34bef97de 0x1a0c7a08c3a8ecf))) (q (q (w 0x181e30386889877 0xc2c2104d878a3e 0x1da44ba8b169b33 0x45c6e84b178a9a) (w 0x67c2aa81d89b53 0x7662db903d0ade 0x36626d4cda90451 0x83447a43f587ea)) (q (w 0x370e10688e29b6b 0x12ba505c23d1415 0x36bc477480f901e 0x113c0cb4daf922e) (w 0x124c20384c71936 0x124c7e989a30e2e 0x258c523819906fe 0x25b41ea8b45122e)))) (q (q (q (w 0x188a0cbc5771252 0x370c3b8879f0926 0x1e7c31a85f11d06 0x65e4b681970ee2) (w 0x4443a18feb0fcd 0x92c1df83530246 0x31ec16f886313e6 0xf6c1cf88ef186e)) (q (w 0x3d5464e864d1fa2 0x10ea088c64d0d0e 0x44448b4123847a 0x48a088c3d5120a) (w 0x3e8c4628b890642 0xf641ed820d0426 0x4460cb8111186e 0x24a2091c5451fbd))) (q (q (w 0x16dc2b641118222 0x22f47d38a47889e 0x1d843d583ed1416 0x1a1c2f8879f0e92) (w 0x329c2bd4a0b8d06 0x235c3aa89390b96 0x123c0b18abe9937 0x17c43cf87491936)) (q (w 0x15dc34186871fa2 0x15ea64dc8d70c9a 0x3a653c93922ba 0x2e2409d836f0506) (w 0x19345058c9a9b8b 0x65e0cb8111120a 0x3e8a505c28306dd 0x8144bd84250c6a))))) (q (q (q (q (w 0x326e665879e92f7 0x24a40cb811112f5 0x146c52389388223 0x173c2a983ef13e6) (w 0x1a1c7e883ed061a 0x108c1858311083a 0x24141cf81110aee 0x25ee0cc8962832f)) (q (w 0x25b43278c79032d 0x26242798fe2832f 0x3f441f6830d0b9e 0x107460e86830d0e) (w 0x1df448b84230616 0x235c48280910aee 0x25b410c81971856 0x65e3278111073e))) (q (q (w 0x21bc42f8b170a51 0x1a1c7e890cf1eaa 0x108c1888317083a 0x362c007430d8c9a) (w 0x24141cf830c8a53 0x65e08881970432 0x1dc43cf85f116a9 0x29b43cf430d92da)) (q (w 0xc3432686830be2 0x44410c8111032e 0x82c453411192b6 0xc360a38cbc832f) (w 0x21be5fa8c711ba5 0x5a2536cb9f1fc5 0x185a0b3cc5102ce 0x36a465c41699fc2)))) (q (q (q (w 0x3d5443784bf157e 0x87c63d8fd10d0e 0x48c0ec46178c9a 0x672091c5b70ade) (w 0x185c46b486f80ee 0x18c6e8461799c6 0x2c5e0318c70957f 0xe1a5fac063164d)) (q (w 0xe1e2278e5d207a 0x28f260ecd1d02f9 0x153c48587e70baa 0x2f7c135803f0e86) (w 0x1ca201fcbb312ea 0x1cec4c187a705de 0x443412681668bab 0x17542be8467092a))) (q (q (w 0xfe3be8ce3007e 0x24a401f8eab122d 0x151403e880e807f 0x3a44233c56d001e) (w 0x24e422785b7207a 0x217c4108893007e 0x338c605883910c6 0x1a0c2fb85f10efa)) (q (w 0x12ba01fc6870a32 0x193c01f45d5900a 0xfc3be8616807f 0x7940528848807f) (w 0x1e943ee82370282 0x201647787550cf2 0x201446b8ca702f9 0x23bc45e896307b6)))))))) (q (q (q (q (q (q (q (w 0x17c4247852312ea 0xfb43aa87a50fba 0x15342bf815b145a 0x1a0c6708c0b1fc6) (w 0x444482803f0d0e 0x20163be80910cf2 0x6540a0823303b1 0x20140ad88ef1272)) (q (w 0x1f747f1854d0afe 0x17c467087a51816 0x2443be86830d0e 0x444482803f0eaa) (w 0x15d201fc64f0cf2 0x193c7e841958282 0x1e4c1c3403f807e 0x258c22786b50d82))) (q (q (w 0x37120ecc6f10696 0x2b3478f8cbd067a 0x76435a817d07aa 0x1bd41a5892912c6) (w 0x444482803f0de2 0x35c45e403f8cf2 0x290c21989d1033a 0x15cc1f6843f08b6)) (q (w 0x36ca06bc5451306 0x8400787190e2e 0x2e940ce8b3f0f42 0x15fc4b1815b0d6a) (w 0x5040f280d712ea 0x834477863507b6 0xfc102877d19c6 0x2c7c33c8111120a)))) (q (q (q (w 0x19e408885770f8e 0x375424c40219252 0x35e4ba84650a8a 0x18d406b8c1d12c5) (w 0x235c32688ef00de 0x1df44828ce30c2e 0x15dc3aa80210b96 0x24a433c8111091e)) (q (w 0x18d40a081228043 0x81449c820d11de 0x4443be8ce30c9a 0x86010803f0cf2) (w 0x2ada06bc52f098d 0x232a010c03f0042 0x76455b41238426 0x8433c81110332))) (q (q (w 0x9ac3954021807e 0x11945d9873f0daa 0x27c4542403f92ea 0x4434124824d122e) (w 0x59c0008067007e 0x217c43188251132 0x193c04887a5120a 0x2cac2fb851b0fba)) (q (w 0x103c33c875516aa 0x176c2c1403f9b0e 0x185e4ba84650e7e 0x8433c803f0221) (w 0x19142fb8682807f 0xfe01f89388c8b 0x17c428c903d08cd 0x16dc22786830d0e))))) (q (q (q (q (w 0xc2c44b44679d22 0xdc1d788a7123a 0x15d400789170212 0x16dc227903d1cba) (w 0x193c23348059d22 0x15a01fc03f08cf 0x131c03b80bb0506 0x266c05080a7001e)) (q (w 0x56c1188141167e 0x15fc22f89630d6a 0x173c2a6857d12ea 0x148c28d8fe3117a) (w 0x1df434186871fa2 0x18d449c87710122 0x1f7401f864f11de 0x4443aa8021081e))) (q (q (w 0x374a01fc4670cf2 0x241446b851b162e 0x3f4434386451272 0xec2368fc088cf) (w 0x26247e7810b09e6 0x235c58b86451626 0x123c7e88687120a 0x193c010803f08ce)) (q (w 0x29b4279898888cf 0xfc048877d11ae 0x1a1c3418fd108ce 0x113c81d403f8c9e) (w 0x8410c803e88cf 0x4440cc81d8807f 0x3cf20ecc03f0cf2 0x1e4c530875306b6)))) (q (q (q (w 0x5f443c86c108ea 0x113c3b886b518d6 0x6641a587dd12c6 0x19e4088875503b2) (w 0xfc3788021081e 0x208c85788628043 0x25d430b873b0a9a 0x3a548248adc807f)) (q (w 0x247c4e980931dd2 0x15347ef819c8333 0x23bc0b481410462 0x31840b781a283b3) (w 0x245c4f885b7207a 0xd6e0bd89f51272 0x504322ca430345 0x24e447785b7207a))) (q (q (w 0x2392407c17b13ea 0x226a412c8b31eca 0x23bc4948ce30c6a 0x1ffc4b648998efa) (w 0x276c7688c4d072a 0x185c4b186b50dfe 0x146c2fb84bf104e 0x15dc34386831fa2)) (q (w 0x84106848f050e 0xfc28f8c648fff 0x2340ec403f88ca 0x3f4428d8523117a) (w 0x258a0ecc6870d06 0x18d40a089db007e 0x8414388ef1132 0x1ffc0ec82190ffe)))))) (q (q (q (q (q (w 0xfe01080910efa 0x16dc0ecc70b096d 0x5ec4fa8939089e 0x16dc04981d88a47) (w 0x239428c81d9889e 0x1ffe2f886350cfe 0x76429a8a0f01ad 0x2394455844f0b6e)) (q (w 0x1a1c28c852281af 0x290a291c021007e 0x20940f288b30142 0x35c0a083db08ce) (w 0x66410687ff042e 0x148c10c82050122 0x111a01fc021007e 0x35e24d8497002e))) (q (q (w 0x66606b884d2059 0x93a01fc64f007d 0x4343f745238036 0x12542c14535823a) (w 0x1ffe6c3902d0d0e 0x160c27985f719a9 0x209634386831fa2 0x209481685210c0d)) (q (w 0x1f943fa87ff00ea 0x1d6009810b0fce 0x1b52085c03f11ad 0x3f8a290c73f0af2) (w 0x1acc5cf898908d6 0x1df434386831fa2 0x15e648b810b0122 0x3222303c07f2011)))) (q (q (q (w 0x4c01d80750a9e 0x6240c2857f0b06 0x5f42bc896280eb 0x1fec211403f807e) (w 0xfe327803e8af3 0x24a23fac07f0699 0x1ffe01f80211e1a 0x321c1f68a1d14f9)) (q (w 0x1d40ad8381073e 0xa1c048877d0ffe 0xfc1a4810b0042 0x1d63858a5e807f) (w 0x42c109864f007d 0x113c42384b2807f 0x31f42db80931d22 0xcfc4ca87528217))) (q (q (w 0x9c63b88271079a 0x141426381c313b9 0x24c0ec8a0f0966 0x235c0e1c44f0b6e) (w 0x247a3ffc6f110fa 0x281a412c9270de6 0x1d1c7e687a10212 0x23bc0ad8df48e8f)) (q (w 0x372c70b83c3040a 0x113c05a8917080e 0x23ba423c6f110fa 0xd0c78248999bee) (w 0x242e50e889b856e 0x87c08c818502b6 0x242a4cac7191712 0x2c7c2bf490b9712))))) (q (q (q (q (w 0x56c2bb8f3d0a8a 0x27440848f1493a3 0x23bc31a890b02b6 0x1ffc4238719132a) (w 0x21f422780b5122e 0x211e010803f0de2 0x1d1c0ad86351131 0x1d3c12482571e0a)) (q (w 0x2d448b86c10d92 0x211c378887d089e 0x211e010803f0ffe 0xd6419c81651ff1) (w 0x4641aa8185123a 0x52c7e64339875e 0x1d419c88ef0c6a 0x245c143801104ba))) (q (q (w 0x1bc443e844f016a 0x1ffc42389290456 0x62a44cc021007e 0x46419c88a39146) (w 0x2fac1ab4339875e 0x43aa1abc3350ea2 0x1d4c1bb854502b6 0xdda485c771143e)) (q (w 0x3cf24cac74919da 0xd5c1158995106e 0xddc06882a0932b 0x3c0ad805904f2) (w 0x42409c81850316 0x3463a786b71f9a 0x1f7420f82731329 0x1c6433c87550786)))) (q (q (q (w 0x18d406880750492 0x2264143833911de 0x245c42389290456 0x1bc43ff844f016a) (w 0x1ade010803f10fa 0x15fc13c890b163d 0x3cf42a28555001e 0x1adc0ad81850212)) (q (w 0x34403a824906ae 0x23bc31a88990e32 0x211c494822b0672 0x21f422780b5122e) (w 0xa1c2bb87ff0de2 0x1d1a068c03f0042 0x34436086c90492 0x8ac19c88ef0c6a))) (q (q (w 0x2d448b88471252 0xa1c43e87ff089e 0x2d601f86f10042 0x5f2068ca1f1691) (w 0xce6635810b04b6 0x3b40be80d11089 0xe5419c848700a6 0x3fbc76886b50a1e)) (q (w 0x8401f86f1016a 0x119454040218aee 0x2d62db8194807f 0x2d9c330873b12e9) (w 0x333a076c93501a3 0x844ad41959596 0x10fc2a28e9c86af 0x1464321849712ea))))))) (q (q (q (q (q (q (w 0x9042d986af0d52 0x340a2bfc4650c4e 0x15fc46b46b78926 0x2c223a3c34b1272) (w 0x1d1c0bd88478906 0x228438b83e48e8f 0x22663138ea113d2 0xd5c4b187471251)) (q (w 0x22863e989288e8f 0x25b23a3c3570e8e 0x103c44c890b81a2 0x24124cac93911ae) (w 0xd5c3a389952116 0x374442949959272 0x24e43e2890a93a3 0x1d1e3a38357132a))) (q (q (w 0x992485c1410add 0x10fc623402b8056 0x1d1e3a38962932b 0x2e241bc8371bbd) (w 0x24a446b87d30906 0x1adc44c88ca8173 0x5ec42389288907 0x23ba05cc8a10172)) (q (w 0x131c05a8f5118b2 0x2442d788d713e2 0x16bc2278a0f1bbe 0x1d243cd87170172) (w 0xd5c31387471676 0x189c6ef81092046 0x211e3a383570172 0xd5432c84151619)))) (q (q (q (w 0x31643538643100a 0x23bc01b8ed7075e 0x25b481e80b5001e 0x113c2d788d713e2) (w 0x377c0848b3b0aaa 0x16bc2278a0f0122 0x1f1481180b90c4e 0x377c08480b9108e)) (q (w 0x1d1c48283570c4e 0x30dc2138d608173 0xebc78344158ea2 0xd6c61e880e8cb3) (w 0x7424c40d181a2 0x153e2a78f8086b7 0x10ea3a3c2392179 0x2374120887507fa))) (q (q (w 0xd5c3138483125e 0x25821fec0210706 0x1e6a402c925200a 0x31045078e610d7e) (w 0x21d433b8c370ee6 0x16cc1208cc11ca6 0x189c241892f11ba 0x15dc1c183fd100a)) (q (w 0x1c2c0e143838042 0x27a43e283e48387 0x3a8438c87170c4e 0x1f1438b8ae087cb) (w 0x1c6450f87711d42 0xff61ab896d1d42 0x24e449487d30afd 0xd5c46b80b90386))))) (q (q (q (q (w 0x234c0e180ec8aff 0x15fc1fe80b90042 0x189c04880d081db 0x2e4076857f07fa) (w 0x34605c87ff11ae 0x2582076c7d313f5 0x72468f41c39e22 0x7261ab83491252)) (q (w 0x189c49480ed122d 0x2e406881c906ae 0x3b619b81488173 0x34405c8f1107f9) (w 0x81c0c440b992c6 0xa0426340d182c6 0x72661389028293 0xff648487c5138d))) (q (q (w 0x7222bfcb251f9d 0x3a409641c994fa 0x2e41018208825b 0xd9a101c0210222) (w 0x1ffe1ea8cd11b62 0x20163d086bf06c9 0x80c492877d0709 0x81c2bd43858042)) (q (w 0x53446988eb101f 0x24041c28109028e 0xe1601089350406 0x29f459f8c55182d) (w 0x1ad41868b7d0f1a 0x80e05c81110406 0xe14101908b11a5 0x80e01089351202)))) (q (q (q (w 0x8240bd87a50705 0x2e4492812502fa 0x2bfc10441258042 0x1ad437f83950042) (w 0x104c222430d8172 0x9c40e1415982b2 0xc3440f815911a6 0x1bfc63e8395024a)) (q (w 0x2e435a80210406 0x5ec1c48482824b 0x2e4010817d0412 0x7ac35f87a082b3) (w 0x3c263828114fa 0x15542a9845508b6 0x1ffc6bf87490ea2 0x1df42d98147137a))) (q (q (w 0x70e1a486270d6a 0x3a0f5c06f01a1 0x7ac47c41498292 0x189c66c83d51d9a) (w 0x1df405c81c301de 0x3be09281590692 0x3ba101c45b0d8d 0x722077c1251142)) (q (w 0xcf46698dcd0806 0x58c0c341c991f2 0x1c640a482b684e3 0x1e8c3ba87730e2e) (w 0x52635a83d51cd2 0x52446581eb11c5 0x203c47141498392 0x5243e988f91196)))))) (q (q (q (q (q (w 0x42409d814f029a 0x5640e1862701de 0x240a077c0b9024a 0x1c6400784c70502) (w 0x1dcc09d814f0e2e 0xf547348cd90f46 0x564077891f0fa6 0x49431380b90d6a)) (q (w 0x5f41f2820881df 0x29f20a4c0b90042 0x2924402800f0502 0x1d442aa855308b6) (w 0x51c4de8d7f0e92 0x56631386b50b66 0x70e4638f1107f9 0x103c0a4815911ad))) (q (q (w 0x15fc07780b9024a 0x2e40ac86270386 0x494077840f0292 0x566131820281df) (w 0x8240a487c70d6d 0x8609280b90042 0x2fcc4c982f90541 0xcfc0078ae5056e)) (q (w 0x3ae401041258682 0x1e443a9414981de 0xe5412d81250d86 0x15ac1c086b50dfe) (w 0x1bfc40f8c7d0292 0x8605c80ef0042 0x163c1c387930221 0x1ad422786c102fa)))) (q (q (q (w 0x8405c86fd0672 0x3b5c23e84ac81df 0x377c507813b001e 0x98c1ab86270b5e) (w 0x31ac22786fd01de 0x1cd2010c0b90042 0xbfc37280b98a1e 0x1efc3a485d30b32)) (q (w 0x178c31c40ef8f7a 0x4960b98f5e8223 0x1d2433585a30b21 0x210c3ac41499742) (w 0x1ebc3ac41c38e06 0xdd20e4c99306ea 0x22487141eba12a 0x8262d28d788407))) (q (q (w 0x30ac56f86bb1a55 0x1f1476e42818eb2 0x15442cd8590861b 0xcfe2ac8d848673) (w 0x15921abc7cf0ebd 0x4840c2438394c6 0xe1e3888d66870b 0x2f421c4c4d30e29)) (q (w 0xd621f2cd5b09ea 0xbec5eb43fd875e 0x11163e28d448827 0x3f41c881d30371) (w 0x2444a941d38f3e 0x1aa40e985928907 0x1dcc24185571462 0x8449141d38c36))))) (q (q (q (q (w 0xe440e844ad9242 0x1dcc2a98c350bde 0x1dcc3cf89470c36 0x7460e9861b0d52) (w 0x74e0c48d370935 0x12fc0ae81610fdd 0x178e01089468b1f 0x1ade108820f1161)) (q (w 0x23dc45782430a49 0x81c0c5806f00d6 0x1c0e3e9890d11c2 0x6e23c6c05506ed) (w 0x1ffe3b987919c9e 0x20165c48cfb056d 0x122440283d90f3d 0x3f40db81030b32))) (q (q (w 0x131411d87ff001a 0x155c3b98a310c36 0x1f4c33281d10b46 0x40c402848881fb) (w 0x40e262800d036e 0x40c0dc839119ad 0x1dcc2c58fcb1712 0x1f4c51881d10b46)) (q (w 0x1e42081c6650c36 0x1dcc081859902ea 0x199430d85571462 0x1f4c3b98e0f0fa6) (w 0x105a07ec0fd0c36 0x3f44a941038cce 0x6de04885e281fb 0x24433c88111291)))) (q (q (q (w 0x6e45e289688373 0x3f404885e301fa 0x2994010891881fb 0x1acc4f041b9921e) (w 0xe4633c81b9119e 0x1e7c1ed86b311cd 0x233c33c81b90722 0x2e2421b41b98fa6)) (q (w 0xe4666983d504be 0x2aac7a885b112d1 0x6e401086270f36 0x6e63e980fd0722) (w 0x1f4c3a58c0d186d 0x178c69089688bc7 0x6e44a387d30042 0x16bc10d893a8373))) (q (q (w 0x8ec4788243117e 0x2f1401088d902c6 0x378c35f8c9a8bc7 0x189c3e98cd307aa) (w 0x14b4286903e8d7f 0x189c3e98ac71226 0x38fc49d47918982 0x1f4c35f8d730f22)) (q (w 0x845e288d901fa 0x1e464f584348d7f 0x22fc0b185e30d7d 0x8140108bc511b2) (w 0x6e64a381b90486 0xcb42f1cac306dd 0x1f4c12f8b89086a 0x318c669833d07aa))))))))) (q (q (q (q (q (q (q (q (w 0x1afe239859087ab 0x1e8c62383d90055 0x14cc225871709de 0x19a4501402b8fa6) (w 0x343c3348d728f37 0x254c2a8859b171a 0x6e44a387d301fa 0x443c0ba8f048373)) (q (w 0x6f23ffc33d187e 0x5d41b8810707fe 0x1e8a1ffc3450ab2 0x26ac2c9868d110a) (w 0x1a746c948058b46 0x2e8c84a86690b26 0x1f4c29280fd100a 0x20143a48d8e900b))) (q (q (w 0xdc47828373084e 0x20163e985251d46 0x203e2138a1d186d 0x203c5138be70f3d) (w 0x1494402874b0ea2 0xda43c848058fa6 0xe744f543698686 0x6ec3ce8c7f086a)) (q (w 0x1f4c1b480fd0e8a 0x95477182dc8377 0xdb46c9878f001e 0x1dd44f584351712) (w 0xffc0bb87d30376 0x201407e87d30e8a 0x144428783068377 0x1a3434e8591098e)))) (q (q (q (w 0x138426343698c56 0x1644352839d8a0a 0x1a361aa88ae87ff 0x1a3403583551219) (w 0xffc3348aaa8d1b 0x1a340c143ff86d2 0xda480683ff0b46 0x1054139836f066a)) (q (w 0xe7c213842f186e 0x2a3c402815b0376 0x318c10287ff02aa 0x3f43e987450a4a) (w 0x6ee46b81b90abe 0x6ec1b4c4830371 0x1b0c16a8eca8377 0x19a42d186be87ff))) (q (q (w 0x109e3e98b7a882b 0x352c8038d3d001d 0x19a42d1852d08e6 0x1c5c07e84c6885f) (w 0xa4057468da1aa 0x16646b681e103be 0x19a435585310a0a 0x1c643a487750d1a)) (q (w 0x435411d879f0e2e 0xda407e87d307b6 0x83c77088aa815f 0x16640ad88d7030a) (w 0x1a763cf87490d1b 0x1afe35a8c310ddd 0x92401a8e8d0d19 0x1c3c51a8359087e))))) (q (q (q (q (w 0xf241ec80b10d7e 0x141404d869d073e 0x1f4c35585310a12 0xc4c2af8155084e) (w 0x6e40dd83d5015e 0x2c61b486690982 0x62c5838a7111f5 0x81412188d702ab)) (q (w 0xf5405783130162 0x2652058c1b90376 0xe7c1ac8a350492 0xc4c26387170f46) (w 0x2bc07e87d30162 0x2c60dc81bb07aa 0x2c41e4c7031191 0x6ec1ea80af0626))) (q (q (w 0xc4c1e440af8372 0x6ec1ea80af0c5e 0xee412740b18372 0x15244318355102e) (w 0x159422184410e86 0x23ec2788ac50ad2 0x23921dcc4c711be 0x6140c3806f040e)) (q (w 0xee44ff818a8793 0x17c407e862b0162 0xf54057862f0626 0x4aa1ecc1b90376) (w 0x5848ad84c709e2 0x3c42a483d9040e 0xee41e485690aca 0x18ac2f880fd0cf2)))) (q (q (q (w 0xf54057862f0626 0x235c05881b90376 0xae315802a815f 0x1e6c20a85f12149) (w 0xc4c01584c70b46 0x6ec07e87d307aa 0x8ec0dc80af06d2 0x168c3348d748057)) (q (w 0x3c6034904e8163 0x2f040dcc0b1098d 0x168c07e87d30056 0x6e2015c369015e) (w 0x251c04889530482 0x9043e98bc101fa 0x2be313802b0b7a 0x2f040578f51098d))) (q (q (w 0x90407e87d30b7a 0x5cc33b40af8056 0x14f46038c37183e 0x1f4c3548f510d5e) (w 0x2bc120840701fa 0x251a07ec02b18c6 0x3f42d381b98906 0x16cc07e41bb8056)) (q (w 0xe4207ec02b0376 0x6ee01582410fa6 0xda607e86270371 0x5cc0d08bd31b01) (w 0x318c0dd83690b4e 0x3f4313862f0a4a 0x1f4c0158241015e 0x16443a686ee8057)))))) (q (q (q (q (q (w 0x3f628284c6815f 0x26aa0ddc6691c41 0x19d2058c0b118ee 0xda62cb85950bca) (w 0xe46361825715d5 0xee66a7882b0af9 0xf260c480130309 0xf5618883b50845)) (q (w 0x330c17e43d98456 0x145405f44079bda 0x110e444891a884f 0x1f72292c66b21f1) (w 0x14f63d187a10ee2 0x164a2f2c3bb1471 0x19de3a48761191a 0x319a346c7511c55))) (q (q (w 0x15a42b28039002e 0x378234ec1850316 0x5d408346a9829a 0xd2a355c559068a) (w 0x1449147038896 0x3f9a3c8c4ad0e8b 0x1bec362479b875e 0x2ac41c78bcc8fa7)) (q (w 0x10ec21b82cd056e 0x3fb21c7c4050a82 0xac413f88490606 0x82c3278d328fff) (w 0x414c28989ee900b 0x20461a18c6c901f 0x25d240fc0f502f1 0x1b22415c54d0cae)))) (q (q (q (w 0xd54124873d070e 0x3a1c3c3b106b2 0x9ec1518f83010e 0x46451044d989b2) (w 0x24401089429087 0x21d61d88352908f 0x10a406c8141048d 0x21147eb8e950346)) (q (w 0x764259882900a6 0x24c385844f0216 0x42e3388c8481b3 0x1ab20ecc7c31221) (w 0x17442be48458b4e 0x134400c48858a9a 0x22663358f6a8033 0x1652450c4550e3d))) (q (q (w 0x15440b98b511b3a 0x1c5c36348b18b42 0x23263168e56918f 0x237e28885171e4d) (w 0x1222470c4890671 0x18945df48f78a0a 0x2406576856491f7 0x21163e6866b1089)) (q (w 0x240e3e08d690b31 0xd52484c5f11bad 0x15d23bfc73d0efe 0x19ac5f4490f8c52) (w 0x131433288e09227 0x183c5768b7e91c3 0x246e1138f169233 0x6ba354c6290d51))))) (q (q (q (q (w 0x184c3f6854d0cae 0x4740908119021a 0x10143df41af90f6 0x1f3433584890a1e) (w 0x195e1d88e5a8c27 0x21ee2c88f57095d 0x3df249dc7c3155d 0x47c3f64995867a)) (q (w 0xbfc39b49bd821e 0x15c24e3c6eb0dce 0x1bc82849d38b3e 0x62402c887a93b7) (w 0xdc243dc59502b6 0x277620284170e96 0x15b24f0c70714f1 0x304c35f49f18b6a))) (q (q (w 0x27ee1658c0893eb 0x15f62a690bf0af9 0x243a4ffc64f0cfd 0x199471a490f8b66) (w 0x271612089c49407 0x11fc3a985ed098d 0x39dc65a4a078d6a 0x283e35a826302b2)) (q (w 0x28863f885550731 0x742513c7771941 0x295453c41d18f8a 0x12c601284b09463) (w 0x1b0416b84e104ca 0x5142b84a3994f2 0x30a40288be4947b 0x5bc41d4051867a)))) (q (q (q (w 0x295603b800e9077 0x2d5a52fc10d0fc9 0x38ec4d0422d845a 0x181434449a18aea) (w 0x8ac0c54a618a3e 0x39428580da94c7 0x29b61908ba894cb 0x1544019802f13a5)) (q (w 0x274e689800e8067 0x2a0637385130b21 0x2ade28785130b2d 0x2e52563c06f03a5) (w 0x19942c94acb88fe 0xafc21145938aa2 0x155469f4add858e 0x2b9642e8b3a95c3))) (q (q (w 0x20d40b2805b0631 0xb8c41782af0fda 0x424202dc423083a 0x18247cd41658df2) (w 0x2c26521819e95d7 0xf9e0ee83e703c9 0x111a111c22315d5 0x19947454aeb8996)) (q (w 0x2d5e21f8386964b 0x2d9e0028a290de2 0x28f23e9c6b50fa5 0x50447a445188a2) (w 0x2dfe310856e947b 0x29ea487c141121d 0x114c42084b70a66 0x29ee35a8aac9083))))))) (q (q (q (q (q (q (w 0x3e601780f9001d 0x69c2b7802718bd 0x8d4314890f1b46 0x2e5610a8e2e955b) (w 0x1a225d1d1890841 0x18fa5dfc6010a86 0x38125e6c4c1098a 0x67a5e8c4c30c5a)) (q (w 0x2e3c3dd4bd7827a 0x1ffc5d78fec971f 0x240a84be78b16 0x2fae675879c82a3) (w 0x1ae655786b914d1 0x10d2534c21114d5 0x3d0218ec7bb063a 0x39b435644358c02))) (q (q (w 0x2ef453684248d5b 0x310c0fe8d4e884b 0x41e1a3810694db 0x12221a3c21f0af5) (w 0x1f9a5decd631cf2 0x1d2603c06500be 0x16ac6c6407584ba 0x14144cc898e9813)) (q (w 0x213406b49998a12 0xa2e32a828a909b 0x1662249c7c70925 0x1baa60ec75106d6) (w 0x11e435a86fd05fe 0x1112399c7330e6e 0x369c42444458cd6 0x113405584ee984f)))) (q (q (q (w 0x30fe64e8bb09863 0x146c3d384fb092d 0x146c33f44fb8ca2 0x1c6a74c478ca2) (w 0x25f44d4837b0f02 0x12142ca40078ec6 0xd140ba837286f7 0x316632489f298a3)) (q (w 0x267a515c1411455 0x299c713499f8296 0x18942634a679c6e 0x1e10f800698bf) (w 0x1a630c6551c59 0x542003c6830456 0x41a42f74151801a 0xaf421045ef8ada))) (q (q (w 0x126c575849898c7 0x319e5d4843295d7 0x350a635cba903bd 0x116c6734c6d8eee) (w 0x31de19884ee98e3 0x167c6f88a671a51 0x8e43534c7d8aa2 0x323628d8d5e98ff)) (q (w 0x375a64dcc0710c5 0x161c3e04ca19ad6 0x329e18187368b0f 0x8d4005813d17a1) (w 0x4cc12f8a8497a3 0x1bfc1ca4cb59842 0x139c22e43958d6a 0x47452f4cb9805a))))) (q (q (q (q (w 0x33063a5836e94bf 0x13cc1f24ccb8f82 0x302e3268c0a87cb 0xbd61c682cd05e9) (w 0x22ba18dc31b09dd 0x86e08c890d0436 0x25aa457c5b311ad 0x1434696490d8042)) (q (w 0x5844344cd5890e 0x624188886982ba 0x335e108841d0846 0x1faa66cc15d204d) (w 0x38423f5c3f307de 0xc0c1bb4ce188fa 0x2ed613f8bb519d7 0x25e21c6c38d1979))) (q (q (w 0xe3607d838d0202 0xe5c65e80f512f1 0x1ad41c687530726 0xb6456f438d867a) (w 0x9fc15b825f0d86 0x329a1cbc38d0d6a 0x3ec1bb87530f6a 0x1bac287833d01ea)) (q (w 0x33b635a83970dd2 0x97c36182d906c9 0x340e60982b699f7 0xe5c3748ced19f6) (w 0xe3619e86b5071a 0x98c56685dd16b5 0xe5c4258b14872f 0xe5e1c6833d0d6a)))) (q (q (q (w 0x3c1318b23001d 0x1ad437482830bbb 0x1b1258ac397071a 0x1d4c12f8cfb0ad6) (w 0xddc5d787b5143e 0xa0c3758053176a 0xe3419e86b50bba 0x12621c6cb15072e)) (q (w 0x38421cbc06f0df2 0x3144007456b890a 0xe3424286e10bbb 0xddc0ad8b5e962b) (w 0x1d4c2ab84c696bf 0x102c50f8ef50e36 0xe5c21f86c716be 0x1b8422f833d0d6a))) (q (q (w 0x24e4037826308fe 0x25a45be88d70dfa 0xe3437f89050df6 0x2d7c5f2892896bf) (w 0x2d7e1c686e1067a 0x183c1cf8d4911dd 0x1b1c3888aa1212e 0x2d7c4b68397087e)) (q (w 0x117c19e86b512d6 0x235c13186fd1272 0x241437d896916fa 0x2a8a5afc38d0dfe) (w 0x11644634aa38aae 0x2d7c55188c7898e 0x1ad44a38b1504c6 0x231a58ac47f067a)))))) (q (q (q (q (q (w 0x1adc0aa48c784c6 0x5e41b9415591ae 0x212a5afc33d1756 0x21ce19e8b7d10e6) (w 0x62a676c6fb12d1 0xdf44a94cfb8422 0x1bc458a837d928e 0x235a58ac38d0df6)) (q (w 0x241437088732116 0xe3437e89390dfe 0xdbc201839a9a1f 0x2d7e19e8b5f13ee) (w 0x2d7c4a98d0f1251 0xe343708873162a 0x5642f08a4c8dc3 0x18cc0de45e198e2))) (q (q (w 0x17b4439c4550ae6 0x5d43f88a21140e 0x27e43a985e1001e 0x1b84242847f0aa2) (w 0x178619e86b5162a 0x1b862f6855110e5 0x1c6466686350a79 0x1afc3bd81bd07c6)) (q (w 0x1b8426385130ce2 0x2e6c2cc85ed0b36 0x1bec0ba87f11442 0x15443a985e1071a) (w 0x39da0dec6b5067a 0x5641b2878f09d2 0x329a2f6cc7104c6 0x1bbc1bb85130f66)))) (q (q (q (w 0x1b860bb82830b32 0x6f22f6c14f0bd9 0x1b842f6800f0276 0xcf435a85510ea6) (w 0xf7c1b241bd8bc2 0x9fc67545ed84be 0x178419e82b70d7e 0xf144fa839a8d7f)) (q (w 0x178419e8cbd1606 0x1e3e4fa82b68dc3 0x27dc58183938726 0x2cfc09d85e1067a) (w 0x131439b47f18d6a 0x33b41c648738ef6 0x2c0c1c9836093ef 0x178419e86b50ea6))) (q (q (w 0x281e31887a08727 0x1e3e2f0833d0f1d 0x235c4a9857f1209 0x6f41c686ff0dfa) (w 0x238c30e8e4c9443 0x84c35b8207124a 0x58c0378189040a 0x248c47c88cb123e)) (q (w 0xe3437f86fd1442 0xe4c2a987f1037a 0x97c77943938982 0xddc0b7839291f3) (w 0xa0c3778737143e 0xad426085e1067a 0x1ad422a88f90f1e 0x2df41c94a218dc2))))) (q (q (q (q (w 0x1fc43708a21001e 0x1cdc50f836e8727 0x2886141833d056a 0x340a526c6b70309) (w 0x3c14186ef1442 0x178419e8393029e 0x115447c84c10fe2 0xe6c57443938d6a)) (q (w 0x289c6534a219712 0x310c4b54a27898e 0x844a94ae992da 0x1cb44b48ae9162b) (w 0xe4c19e83ed144e 0x1ad414186ef0e42 0xe3437d81bd0bc2 0x6f6141833d06de))) (q (q (w 0x1e3a513c16f181d 0x283c1b28719079a 0x3c0a7826302b2 0xcf435a8393037a) (w 0x304c51041bd8fe2 0xa0c377833d1416 0x28821c9c5e10d6a 0x27d21e6c979182e)) (q (w 0x2c041e2839b07a2 0xe4c1e680f5001e 0xe4e2f0833d0dc2 0x235c1e2c06f19f5) (w 0xb6436343cd82e6 0x2e4c13180311602 0xf346078979001e 0x241419e86b50212)))) (q (q (q (w 0x24a437e89390dfe 0x303a1e6c393071a 0xf345ad800f02ee 0x1bc40028953067a) (w 0xf361c681bd128e 0x42409981371105 0x32d433585cc826f 0x4dc35583990ef6)) (q (w 0x2e6c3a985990bce 0x254c1e681750ab2 0x241449c8929000a 0x1bc419e86b5128e) (w 0xe3437f86fb0dfa 0x4de1c981bd0bc2 0xcf45be8a27001d 0x2c0c4528c108733))) (q (q (w 0x4cc1cc43cd867a 0x290c1cc8cb51822 0x25a2370c39316fa 0x4de1c686fb026e) (w 0xd7a089c27f0225 0x44c377873114fa 0x5dc0078263118e 0x178419e86b51546)) (q (w 0x2444684113826e 0x422c4a0478f919e 0x120e3c784831262 0x120c47e809111fd) (w 0xe6408984838f22 0xe3437f86fd0de2 0x27dc09b8393037a 0x5d40b584828227)))))))) (q (q (q (q (q (q (w 0x1bfc37e86f10226 0x4dc1c981bd071a 0x3dbc47c411393ee 0x19a435f84c707be) (w 0x16642e687750d22 0x2a8c2ac8b9b0ea6 0x27dc08986e10906 0x1bfc2f081bd0726)) (q (w 0xe3437886fd0df6 0xe6635a833d026e 0xa0c3778ca706ed 0x120c55188c7001e) (w 0xe4c4fb81130dc2 0x1bf437f85e1037a 0xcf409b838d0de2 0x251a348c3990d6a))) (q (q (w 0x25b43d4876905d6 0x1e7434d87a085d7 0x55401480de8d7f 0xbac0e081530046) (w 0x1c641b2832b0212 0x29f41f686bf0d76 0x1cc428b850906ee 0x1df419e87210dbe)) (q (w 0x1d2433c84f10732 0x19a42cb85990a8a 0x44c37084830d22 0x1bf40de8393026e) (w 0xe3437f86f10bc2 0x306c494402393ee 0x29f4580800e82ab 0x8c377827f0506)))) (q (q (q (w 0x1ad419e81370bc2 0x2a541b240238732 0xf04007863b04c6 0x1bbc13f828314fa) (w 0x1f742e68c6f156e 0x2a8c34884c10046 0x27dc08986e10906 0x1bfc2f081bd0726)) (q (w 0xe3437886fd0df6 0xe6435a833d026e 0x1bbc3db83768047 0x231c007828305d7) (w 0x1b842418aa30ce2 0x6f41c989f70226 0x1bc437e86ff0bc2 0x1ad419e8137071a))) (q (q (w 0x17b2195c0230732 0x282450f88c702a6 0x173429287670f8a 0x8c3b8832b0b2e) (w 0x1b842418aa30732 0xe4c09b89f70226 0x1bec37f85e1037a 0xcf41c686f10dfa)) (q (w 0x2bd406240238d6a 0x1ebc0fc879d09c6 0x31638b87710f6e 0x157463a8af5140d) (w 0xe5406286ef090a 0x1ad47be8377143e 0x1c5c3b882830046 0x1afc50385c28227))))) (q (q (q (q (w 0x170c271830c826f 0x4dc57a8c750d8e 0xe5406286e90df6 0x8c35a840b143e) (w 0x170a0a9c7170ee2 0x31d437d86dd08de 0x6f638b86b50d86 0x4de3b88333026d)) (q (w 0x4dc57a82d319b5 0x121423e8153037a 0x1c5c14180230d6a 0x1bbc0628374826f) (w 0x44c1a181371da2 0x131c14180230d6a 0x172475085ca818b 0x5dc3758b870dfa))) (q (q (w 0x1c5c062805302de 0x31626382830d6a 0x86c0c48b0711c9 0x1d2420b86b7149a) (w 0x22bc0f08cc50ae6 0x1a8434f868f1ada 0x99427782b30a6e 0x18943638af505e2)) (q (w 0x5dc2e485cb1492 0x131c011815b02de 0x1bac37e8b871da2 0x15a089c2830d6a) (w 0x13bc29b809b017e 0x1edc1ba409b8c4a 0x26c2e585510b32 0x1cbc37586fd170e)))) (q (q (q (w 0x1b1c17882830dde 0x26e76880230d6a 0xd4c4448b591259 0xcd420280bf922e) (w 0x4de1418c0f06ea 0x54e3a987b506ed 0x2fa0dec2151171 0x18cc09b421b866a)) (q (w 0x193c5a6430d898e 0x24b4491892511c6 0x39fc69284428657 0x2fc39e895b11de) (w 0x86c1bb83ed0656 0x6fc06a81e10a56 0x13bc198807700ae 0x26c2d085b3061a))) (q (q (w 0xbc413282b313f6 0x2924363824915ea 0x1bf476884c70046 0x44c14186b50dd6) (w 0x25a204dc00f018a 0x3eb205fc283170e 0x3562e485cd145e 0x86e0028f0b12a5)) (q (w 0x3b4c12588910711 0x3b5448084bd0f12 0xec4482895b0c02 0x24a44b58917006e) (w 0x3a6c06a86f10436 0x2e1c35a86eb0dfa 0x8c00782831da2 0x44c04d80bf128e)))))) (q (q (q (q (q (w 0x3d1204dc00f018a 0x26c38d82b7143e 0xa0c35a86ef0e5e 0x1b0204dc00f098e) (w 0x7d415b40bf9492 0x1e1c404825701ab 0x1a8427741138dfe 0x5440ca80ad03c2)) (q (w 0x287c2b981bf0e36 0x2eac1ba8a2f0686 0x172452486250226 0x11f402980230d6a) (w 0x65614184c7090a 0x25ac4778b6b12a5 0x1f245d341f5928e 0x656007809b032a))) (q (q (w 0x29243e98e0b1b75 0x172c2e282a90437 0x11f42428023032a 0x656007809b00a6) (w 0x4dc3198b4718ed 0xbc413282cb0e36 0x31426380230492 0x13c029804b08fa)) (q (w 0x16cc524800f0136 0x287c42440c5832a 0x292406286c70e36 0x26c02984c70d6a) (w 0x7245d540c5801e 0x4de02982830df6 0x251a0e4c34b12d1 0x254a186c953000a)))) (q (q (q (w 0x7241be432b800a 0x11f424280c50667 0x316007809b026e 0x1bfc1e182571f05) (w 0x14c0ca80c50697 0xcca04dc00f0136 0xd2c242813708fa 0x1c6c35a80bf00a6)) (q (w 0x202406a800f098e 0x2fe00780530506 0x13b42738ccf02ad 0x1a2c0cf80dd014e) (w 0x27433986990d2a 0x1d441a182b7060e 0x174c1bb87c10f76 0x131c01186b5143e))) (q (q (w 0x13c02584850136 0xa0c0298e9b0696 0x27605f86dd001e 0x724242845506f9) (w 0x14c23e81370696 0x37c12340bf801e 0x15b40a0862509be 0x75c198831a818b)) (q (w 0x3140ab8231046a 0x27ec0d281a305e2 0x2fc42587510d8e 0xd2c74d809d0e36) (w 0x131c14180230d6a 0x14c025847d0136 0x254a04ec00f009e 0x2f5419940bf82fa))))) (q (q (q (q (w 0x3c04d847d090a 0x15b43198150818b 0x292442587510d1a 0x26c2638023018a) (w 0x44a04dc09d001e 0x13941c8409d9492 0x1bfc35a811302a6 0xc4c62440c59fde)) (q (w 0x157406240d5928e 0x1214029809b013a 0x26e00784c70506 0x27627684e71b75) (w 0x3165d782b50ef5 0x44e2a485f90c19 0xb9c27f85d1137d 0x135c20d87ab0f52))) (q (q (w 0xec44d487631ace 0x75e1a18a14832b 0x27ca101c5b70405 0x10743c482e3099e) (w 0xc1e6f68cc30846 0x3f5218dc6fb14f5 0x3f4434186870bea 0x1f343358ca28663)) (q (w 0xcce77f84051f62 0x386a137c26f0db5 0xafc3c1434b873e 0x3c8a1a9c3b50836) (w 0xdf600c8aa1099e 0xe264be82ef1a9d 0x35ba180c301084d 0x199c0e8438d8fa2)))) (q (q (q (w 0xe462018a1c83a3 0x35921c9c2b317b5 0x1f3c69043958f9e 0xf0612088448733) (w 0x237a081c7770205 0x155c50143c38a2a 0x110e3e589dc884f 0x2662237c59b0b25)) (q (w 0x16cc51544838ce2 0x13be2018a2089cf 0x310228ac6371371 0x1f0c14045938c3e) (w 0x178623f8a808503 0x3c6201fc6f7007d 0x193c61d460d82de 0x1a2e2668fe28ce7))) (q (q (w 0x360a06cc5b701b1 0xc4600468f9c4a 0x1a5604588408d23 0x335a245c6130915) (w 0x4e44f6461380de 0x37417b80c08d3f 0x1bcc4b240dd81ca 0x10f400742f7927a)) (w 0xc411784b2887b 0x56c0d380050de2 0x290c2de8241034a 0x8be12085bd034a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,38388006895683750760710169),(12,468425493705203782),(15,3136216737647807332357),(16,139102516093015),(17,1892533),(21,16980385985),(25,1121514519010779269),(30,8301940156211544694937),(31,3800421132488487018521),(38,13825794191),(40,140200686035079),(45,14456672959355533238530143528209760260),(48,1013420427815624839),(56,1153027618821636253),(57,162184005533772),(58,1017930627264356485),(72,16979255381),(76,1121523314164293729),(77,77077544378092645520654468),(78,136904701485197),(79,9371648620262064889941),(87,71939609662750368669941926),(88,77379554458557169306640404),(89,66800826099900788803485832),(90,8117526769666905841817),(92,131407076188334),(95,1139537713680515224),(98,9372081034555299676359),(99,27204041017111690512547879),(100,292758717542432797),(101,490925348289396781),(102,127558852419759),(103,139101174136884),(104,47830702170120),(105,75264155684703896891367575),(106,9298113875237133287506),(107,97926828689898649003040838),(108,8265105232453615034521),(110,62871743399174749788635270),(118,2398342471099999207430),(119,9445881505704490549398),(120,22541666271249),(121,1153058409375506633),(124,98417364869254),(126,119860794851527),(127,106114818867366),(129,1153061707440677057),(131,7748474768760792842387),(133,140202699579596),(136,9298167940976408625307),(137,563001636575420442),(138,3579091728801565245449),(145,864774697848930337),(146,1040449725517078681),(149,27203967239142594794635270),(150,25388475337674377253666820),(155,1148554809680912519),(164,9408852905719020175553),(168,810733705035423879),(169,77077839562028819506577558),(170,105562780344361),(172,1062973771169046661),(175,391830761445163027),(178,4464440855001540362265),(179,1787980734951661572),(180,37480131907821365579317276),(190,1139537711398584407),(192,463918596079820825),(202,4686036000755103023157),(203,35737685065757),(204,2109610787862593415526467190202438),(212,77076142299421910446088342),(213,1842018978516606982),(214,1144041312435380374),(215,8214690355266556165292223898001429),(216,141304358772860),(219,16979533911),(220,16980295892),(221,77379554463065167384281233),(222,1008885487811174433),(225,1148554809680666774),(226,210474592314386611514491682822),(227,869294245831581846),(228,136352864993385),(229,9371990951566763212966),(230,9150287705672744869909),(232,1148557008301678808),(233,4503227309700006360497964179464200),(235,105015374389413),(236,9408979025202230313134),(243,9298028290349525336116),(245,8486430125394151063702),(248,139103322218702),(249,1148557009912299708),(250,1135024768069894197),(252,1153061709319749852),(253,77380661330747888367894688),(256,423372451980943379),(257,959377231817392261),(260,140204444491991),(269,616563963073941917854376198276),(273,563003284634443793),(276,436871705521192977),(278,436884902009708561),(279,557133773321989096790421069909),(311,727941992397229680522189668358),(312,47830433693704),(314,76170886807767536089759877),(315,436895898602283028),(320,140204713124021),(324,2988696837048477204484),(325,69826371133505),(326,141304358510688),(327,414377898519330841),(333,1040442026183803012),(340,136904701190294),(342,8301940149613401129108),(343,216057927548972),(353,563003285440184340),(356,83568588398613),(359,139650124660884),(370,98966247743509),(373,631419243840559417930611474582),(376,98967322140813),(378,12819341489),(379,9298194951023394496617),(382,217707194990636),(384,122608365469839),(386,16040902799),(387,309512818435974972918651650080),(390,117661972242536),(391,972865490711019652),(393,810733705034899477),(397,136905171460222),(398,633902378359523111389961371836),(405,117655865196629),(407,1144019871287615632),(408,309514329740787404001386004512),(409,77077323003652961721532585),(412,1013431976379195590),(413,1153061709319610556),(415,569520428118590073068315631753),(419,3578997135614385790996),(421,1139548159443836989),(422,905329640121639048),(425,563017027993190445),(427,139104932864201),(429,3837251568588701106181),(430,140204444229801),(436,76775054659769705311027350),(445,8523368657784918950023),(446,4686036001855420047430),(447,140204712902849),(448,12617949353),(449,414377898989232148),(450,382835107532316694),(451,8560172024452035813396),(452,69827377741871),(453,954848893044170887),(454,1139547609352380569),(455,9445881511752878268576),(456,106114617516182),(457,7121222419309793493125),(458,1139547610023633044),(459,4464440867097980248089),(460,1139547610023633084),(461,106115557138606),(462,130306759336135),(469,85768417288277),(473,1819489987679600669),(476,574473999819390250738065793106),(479,238715522013962260),(480,9408852905719489896601),(481,9408807865323961368719),(482,328798509677617172),(484,17593863946245),(485,103915996954781),(486,105565264199828),(487,139100905914525),(490,562985690569449504),(492,4612122903328390979609),(498,468430991934496847),(499,5111711971772587458231506138464396),(500,9298023808193663434908),(506,571992889958408224),(510,292763115253374996),(511,8707908162161353228429),(512,139101173350421),(515,14610384306913283522592),(516,1013429776953229457),(521,1153027619224346784),(522,1013428127752904905),(523,1153061709118423233),(524,9445881489759290073248),(527,1153060607593136285),(530,1153027618217631889),(531,1013430327178879111),(535,1044958823038181577),(536,4422080338314117699579800034803847),(538,563003285574426649),(542,1040442026183770246),(545,1148554809076883606),(546,9408979014756534509774),(552,7969952822025367265413),(563,990909029500002452),(566,31133160660864922755940356),(567,1013430327111753878),(570,9408884439714182586569),(576,8302007728900203028615),(577,9445881502405955821775),(581,77077507516126396958646406),(584,1139547610493493461),(585,140204712779969),(593,8523413694880100516009),(596,3837287601237500936200),(598,9335016377178527531072),(600,70125372288515545213739141),(606,563000534983155748),(607,224306412503116),(618,626472924070980610593578713256),(620,1044962118485704857),(627,8301994186211859808392),(629,7969898762884168753285),(631,12953575605),(637,38387896246746154290192452),(638,9445881522749269835967),(640,38387453479846891496267846),(641,16711852233),(650,9445872489157440684189),(656,4058752127208572772435),(657,1315075283132653589),(658,1148557008301646014),(660,7969795164698771079300),(661,1148524020469465248),(666,1842001386330562566),(670,76473708738658527365038268),(672,1153061707843117231),(673,68725181653069),(679,51682885181459),(693,1044962122311327879),(700,14905261974673376526368),(701,328785314934104084),(702,563009333156831302),(703,900767758592319513),(706,382835108740366361),(707,77078245444445487419154622),(711,3320765255821773955076),(713,9445872504552818409685),(739,7121298999746992775313),(745,138001461330070),(746,539807146797449369332682391687),(747,52232909922324),(748,85770296336469),(749,88859885128367218314510359),(750,118208641155204),(752,70126220951342823417462991),(753,9445602264933595496623),(754,562979093835259945),(756,122608030015634),(757,117661972979867),(758,1139510223473844372),(759,5071152112789361040432389019574406),(765,815244451219816580),(771,110512261185673),(774,972895727750684807),(777,2693517401725474119684),(778,59243416400319521383055493),(779,88859885128365020432375848),(782,123709890871453),(785,139103053717710),(798,1135030266232471708),(800,436900846606229533),(802,972861642084778116),(811,572025876515299353),(812,35738289086493),(825,702645111263821911),(827,9261238420729274294334),(832,563009333223759925),(837,37480131907821365780660252),(838,972894631259168916),(839,4665489063924366819391797042790548),(840,66498963746517840032841861),(842,76170886938400516142866565),(843,15235268758),(846,27808430148951556166459412),(847,66498890031623881197068435),(852,1013428127954018461),(853,118207835963539),(854,633902377437149884405962490016),(857,47832312815641),(859,105562780213273),(860,633901773859652265782103515293),(870,4095650118955552137298),(871,1148554809748234456),(872,76170886942901916948562052),(881,8301940149613870915732),(886,32989308690452),(897,923346236781568105),(905,67623992074276),(921,1144045711421718729),(930,7896071221203576725568),(931,68010268698602296885616785),(943,140754200305865),(947,1148557008704381135),(950,9371594577066536214561),(951,136904298406014),(956,563009331411722260),(959,563017579627978772),(966,896320791397974151),(968,9335016377178527694912),(970,1139529467276009619),(973,572010483352510493),(1001,136904701411492),(1008,65287897906426778783719557),(1009,213856219611140),(1010,216055242866692),(1011,218254266122244),(1012,127556503052325),(1013,213859374194732),(1014,222652312633348),(1015,224851335888900),(1017,1148557008301703325),(1018,905329640121639047),(1019,136899466346592),(1020,46731190542358),(1021,1819489987679658030),(1022,3318031),(1023,127558852403350),(1025,3252501),(1026,563003285574262813),(1027,3318037),(1028,140203303690415),(1029,391835709717291015),(1030,123705863905308),(1031,631424987086784353752124473511),(1032,106114886017169),(1034,3219749),(1035,3252517),(1036,6678405983748827086872),(1038,3350821),(1039,963853893275656326),(1041,3252519),(1042,8486403099393105141824),(1043,3350823),(1044,574473699433001609407595872390),(1045,572013783632502857),(1046,563009333223923732),(1047,222105241501740),(1048,224854020571180),(1051,68010194880092550667444249),(1052,216060075294796),(1053,99517144965255),(1054,105011884179550),(1055,77077839584549018143350918),(1057,292763114783580182),(1059,1139533859148005463),(1060,127006345101462),(1061,109413353537668),(1062,119989724897865631441428550),(1063,47830702170132),(1064,3318085),(1066,127004935749768),(1068,37782363340203724858834988),(1069,1013398437112578076),(1070,116004785676310),(1071,222657145061452),(1072,16711876777),(1073,217709342736460),(1074,490934144717930540),(1075,2398360480550706520068),(1076,2398360480549699772420),(1077,8523143429417253658646),(1079,5903647236803349586055),(1080,74959156763273936035790868),(1081,9372081034555299414190),(1082,562985691106394148),(1083,572010484829167638),(1084,1139538264241840329),(1085,4381532852081675537796960681721881),(1086,126457259958377),(1087,65289853477479070691205180),(1088,9408884439711766380710),(1090,51133398310982),(1091,9335065928324669931654),(1092,1134992872366907445),(1094,18135842856281024290144260),(1099,18135842856281025699545094),(1100,1148557009174143191),(1101,106114550431894),(1102,1044962122311188649),(1103,140202833862860),(1104,1135037412521058476),(1105,2213847997219260760069),(1106,140199679328406),(1107,292763116058705949),(1110,69823804758733514997424190),(1112,8486470664937689784454),(1124,68010268680581851062206621),(1136,69521536649080877033783430),(1147,1035942826683719814),(1149,77379554463064067738771616),(1153,42374213544992267989436474462215258246),(1155,1035879597180862537),(1156,118211795820637),(1157,8117540287063797244057),(1158,117106310848599),(1159,1013427027301343385),(1160,9445881522747927412910),(1161,1148541614467752086),(1162,1139523419156750481),(1164,562996686692261908),(1165,292756517445337105),(1166,292763115857379348),(1181,9408979025202364735701),(1210,463922444504809545),(1211,463924093772251215),(1212,12752167062),(1213,126455112474729),(1214,69827377741886),(1215,51682885672982),(1216,7969961822625404731524),(1217,69825297276990),(1218,77077323026176458423279776),(1219,391853301903335431),(1220,53332152991769),(1221,382838957635182617),(1222,869294245831483545),(1223,9408812373322977894598),(1224,1076464776492998806),(1225,1071984270166614182),(1226,1148557008368713909),(1227,1153061709319626924),(1229,66498963579883003948712076),(1230,140754200354985),(1231,117108525670534),(1232,77380587629354832205881492),(1233,1153061709319864540),(1234,50583374045204),(1235,99516071190662),(1236,69827377725500),(1237,1013428127551529110),(1238,7969952822025367224453),(1239,968391031363379333),(1240,270245118056046617),(1241,1148557009912430812),(1242,977347095474798616),(1243,140204444541135),(1245,1148557008704340161),(1246,1824004580007124998),(1247,4095636601008770613294),(1248,436871705521209361),(1249,1148557007965921461),(1250,77077323035185857238147225),(1251,9371990951566763475142),(1252,127006546428054),(1253,977365238222078024),(1254,8191322753158112985223),(1255,139101174472756),(1256,1463717709329129476),(1257,7969961829224621949060),(1258,1062973770363863209),(1259,8523368657784919367830),(1260,328798508603850769),(1261,3136275284443231625238),(1263,16712015944),(1264,9298280533715335061700),(1265,110511187443849),(1266,68010047315148817164320903),(1267,9408852905719019782279),(1268,1148557008301686972),(1269,106115355779241),(1270,8117540287063462060180),(1271,131407076245671),(1272,9187469457737461080260),(1273,3320765255823988736044),(1276,117110136283270),(1278,968384434159108228),(1279,53332488675408),(1280,11946606655),(1282,8302007728900605714580),(1284,9445872513899069612189),(1286,105007722922016),(1288,121510330744989),(1289,70125667499474967975755911),(1291,7969952819276588228755),(1292,12013584516),(1293,12147957911),(1295,17114325164),(1297,77379738826909367880007848),(1298,131404391637142),(1300,47834460618772),(1302,69825498669118),(1303,14161330326),(1304,1135034664614502596),(1305,139103053660317),(1306,382843355748802580),(1307,9445746396066468855963),(1308,5111741692610174654446930568216741),(1309,91269532532868),(1310,9371905340287721914396),(1311,9224371956933029240979),(1312,84122774061188),(1313,10268893316),(1314,1153061709319512252),(1315,990909030104375449),(1316,119861063303365),(1317,563017030140600349),(1319,7969952819276588228756),(1320,972894631594893460),(1321,463918595878494233),(1322,689131017068421252),(1323,8560307186876347433160),(1324,8117549295912521187534),(1325,7969714102104837128325),(1326,4612100396326712680473),(1327,1769943792292634630),(1328,563003284903239712),(1329,436884899660726280),(1330,7637744768020833730696),(1331,9187478466036428349572),(1332,69823350833177),(1333,69823350833184),(1334,69827377872919),(1335,1153061709319880926),(1336,900803498021822473),(1337,7416311779893550694533),(1338,7379400274594278998037),(1339,3320792278522472734724),(1340,1135034664614461636),(1342,139100905971886),(1343,959382182504931349),(1345,9298203972522273767557),(1346,12148048020),(1347,572010484829143110),(1348,69825498578969),(1349,14161526950),(1350,1139538264241840292),(1351,810733700538114069),(1352,106115020243117),(1353,968391031027835033),(1354,99516339626118),(1355,137454121795771),(1356,436900846605959197),(1357,3320765255824928448516),(1358,136904701550793),(1359,572010484829167686),(1360,69827377856604),(1362,414377900465627165),(1363,436895898602479645),(1364,76169411045732989051043988),(1365,139104127500494),(1366,8302007727797335957652),(1367,1153058409375523029),(1368,140204578291884),(1369,47830903496712),(1370,436896997510029337),(1371,1076479072627450006),(1372,83015275585544),(1373,71333560125763489279221905),(1374,1153027619291373713),(1375,15089828488003660734473),(1376,27203708975707367282163756),(1377,1153027620096827559),(1378,414377898519330836),(1379,4503227309700006360497964783501337),(1380,69825498677280),(1381,8523409190731657134287),(1382,1044959371854258309),(1383,1153060609606656157),(1384,4095636594410358423596),(1385,83015275585556),(1386,563017029805252677),(1387,213312571277356),(1388,490941842641748012),(1389,77380661308244735987122336),(1390,59927746158624),(1391,12617949348),(1392,972894630655205523),(1393,7084410015749225414812),(1394,68010194880092551137386518),(1395,8560158547195238596744),(1397,97926828689894800309157892),(1398,68725651431484),(1399,563000536661000252),(1400,141304358969468),(1401,141303955308668),(1403,382843355278901268),(1404,382835107532316680),(1405,864776896871931929),(1406,85772108210197),(1407,1148545463831855273),(1408,103366241173637),(1409,99517749108884),(1410,1139548159443697837),(1412,7969714099905478328452),(1413,108307600261140),(1414,69825297104947),(1415,563003286043729945),(1416,83019436843078),(1417,47830903496724),(1418,139102583955577),(1419,184665178854596613),(1420,136903762026582),(1421,382841706011574301),(1422,69823350931488),(1423,139652338819167),(1424,15503515688),(1425,1044959372659425413),(1426,1013430327178879126),(1427,238708374114467845),(1428,62870636653085369849487502),(1429,53332153073729),(1430,68725651243059),(1431,563000534983155732),(1432,328785314934104086),(1433,900742467610157078),(1434,10066845747),(1435,136904768676053),(1436,990910679572709509),(1437,1013430876733325513),(1438,66498779337643682792120370),(1439,137454121820307),(1440,136904768659657),(1441,136904768659609),(1442,1148557008704118973),(1444,139653480439977),(1445,136904768675993),(1447,4095636596059961507884),(1448,122060220833945),(1449,1040455223679312073),(1450,53332488675393),(1451,8559852238092166930452),(1452,7084252354570109820981),(1453,99517748904069),(1454,981902380739747991),(1456,562985691106377760),(1457,972895731307806868),(1458,562985690770677785),(1459,37783396366882900608983060),(1460,562997787881611284),(1461,562997787881807901),(1462,1000286986507414643102997331993),(1463,140754200232137),(1464,16711753881),(1465,16711950537),(1466,4058752127208035762198),(1467,562997787881611289),(1468,1148538315932745878),(1469,140754200305879),(1470,12147957893),(1471,8080646798916378140820),(1472,140754200305877),(1473,139650863194285),(1474,127558852591782),(1475,136904701427878),(1476,12953575596),(1477,117657945956485),(1478,1139534415213011077),(1479,633902378359356469405977673872),(1480,136904298913985),(1482,35738288988177),(1483,968391028141875336),(1484,1013430327178879174),(1485,118761685827731),(1486,14429642884),(1487,6107619353),(1488,1148555359034204353),(1489,1783461189788205088),(1490,137998776655966),(1491,17181909223),(1492,106115557081245),(1493,13356122247),(1494,103366240952454),(1495,139654017376430),(1496,38387490413869084560539692),(1497,3837386689776091471910),(1498,1044962119089774742),(1499,69521204589670400624230553),(1500,972869339471618183),(1501,7969808689242353901701),(1502,631418941461512557183219908808),(1503,563003285440143392),(1504,77380587521266241387438240),(1505,77379554476576516559077533),(1506,139104932864213),(1507,7969898751339095335045),(1508,8597155632980245651604),(1509,14905541204448148529184),(1510,1135030266232430748),(1511,342312608973602825),(1512,1013422626637553797),(1513,972865490711134341),(1514,16711999704),(1515,65287897924442826694787205),(1516,8560307184677793996933),(1518,127006345150639),(1519,463922444504735766),(1520,68725181423645),(1521,16711360584),(1522,140200686010534),(1523,76775349875229979190026406),(1524,1013431976379195542),(1525,77380587633867217791598624),(1526,1035937873579024425),(1527,126457259827241),(1528,117661166788679),(1529,1044962122310688903),(1530,238713322386694149),(1531,7969952822025031950489),(1532,619037123143232545580559597714),(1533,69824827531289),(1534,328798508603834385),(1535,14905261979071758606377),(1537,117108257235078),(1538,1148541612990922909),(1539,1787969185918369801),(1540,999917328870744217),(1541,572010484829118496),(1542,1153027619425738912),(1544,1144019870616305812),(1545,16040476847),(1546,104464745938995),(1547,12148138134),(1548,9408852906269715611798),(1549,79169199677481),(1550,999917328065257639),(1551,1153027619224289430),(1552,140199880654998),(1553,69827377684545),(1554,864788446912512165),(1555,69822587381744580758257809),(1556,140200686035094),(1557,1153061709319479477),(1558,136904298922177),(1559,6494006103054195196039),(1560,71334740861516989435453573),(1561,12752167047),(1562,9335065929974743187604),(1563,139101174472878),(1564,562996688168853533),(1566,69823350874141),(1567,38387490413871284523466796),(1569,69827377872958),(1570,109959283810345),(1571,572010485164662857),(1573,69827377684542),(1574,70126220951341722898866310),(1575,14647106647829904506884),(1576,14429765779),(1577,222657480679500),(1578,84122774159492),(1579,727940178934488086356751859717),(1580,29319956358351318570876972),(1581,105561639804953),(1582,950352440175247492),(1583,1013431426824708302),(1584,69825498677273),(1585,292768064733552672),(1586,4462657519994195737160312458649670),(1587,7121298993149788815517),(1588,31131979875570177766735876),(1589,66498041305731363125805204),(1590,9445881510103007060174),(1592,990910129816895621),(1593,53332488708128),(1594,1139534964834541732),(1596,121502545199136),(1597,572010485097168925),(1598,1121518367771648213),(1599,68010268698602297355378833),(1600,53332421550112),(1601,46731391868947),(1602,1148540514956067020),(1603,436884902144081945),(1604,25389360799403214108672004),(1605,109414159007879),(1606,53331616145440),(1607,65289669037080275546341511),(1608,8117540287063797440669),(1609,8117549295912521154708),(1610,9408812373322977894601),(1611,1823973793681547270),(1612,8301940153461960220805),(1613,27203708975718360653381641),(1614,8523595835),(1615,1787975784061992985),(1616,1013428127954223305),(1618,76171477229694629965070496),(1620,990910129817329812),(1621,68725651243067),(1622,292763115857453076),(1623,69827176046639),(1624,69825296998447),(1625,1148557009039663292),(1627,3542180230654153293840),(1628,116561655931021),(1629,1040453574143418569),(1630,12617949332),(1631,999917329072070806),(1632,16845881510),(1634,6641530511650326749316),(1635,382828510462550021),(1636,3837386691975785865248),(1637,1148548761762906278),(1640,959370086871089305),(1641,139101174407332),(1642,77078245336349749439611014),(1644,218254736023556),(1646,69825297129531),(1647,141304359002176),(1648,1044962122311213191),(1649,141295700901952),(1650,130857387614409),(1651,990910129817288852),(1652,5192928265382676990855906528378902),(1655,3837283095438648746009),(1656,572024229395554336),(1657,572025876515348512),(1658,25389360799404313821626372),(1659,108312969494662),(1660,68723839295520),(1661,35735805788168),(1662,468396903785209861),(1663,1040449725718405270),(1664,122604070346814),(1666,4362461201),(1667,69826370871355),(1668,631424986680919950936589779111),(1669,1819489987478298665),(1670,1148548762098712766),(1672,972894630990749843),(1673,972895731106521223),(1674,999917329072046230),(1675,98961885208601),(1676,50583642480708),(1677,9335115471767049961629),(1678,117110941851805),(1681,70126220906306276918108296),(1683,1824027674583752780),(1684,1121517267924459668),(1687,563003286044188704),(1688,563003284902903825),(1689,563003286043754525),(1690,999917328870326343),(1692,981902929958609095),(1693,8523395679932774949014),(1694,8560262142083443769477),(1696,9335178522162772680869),(1697,9445881521098660233422),(1699,65289669010057028514799751),(1701,999917878962102407),(1702,8523395679932774531204),(1703,69827377872990),(1704,66498484090639526938181777),(1705,139654017458350),(1706,3837359659931050475552),(1707,4021732521227411881988),(1708,269898736994379865885369737277),(1710,292766964148019217),(1713,1148538315999994054),(1715,563017030878896181),(1717,123709890928846),(1719,140754200223897),(1720,11140587543),(1721,77380587521267341637361870),(1722,77379554490087314904653984),(1723,139104932864215),(1725,9445872513898600054941),(1726,139104932864153),(1731,436891499951816733),(1732,140204444418241),(1733,972875386315767943),(1734,999917878962176153),(1736,69827377766429),(1738,131404995559591),(1739,1148557009173881022),(1740,292768063793995808),(1741,972895730300928153),(1743,569517707998579934010404946054),(1744,8486475169636828758163),(1745,972865490711117959),(1746,62870636653085369849487496),(1749,31435871762645741338148927),(1750,38388007003775089955758153),(1751,1153060607122374684),(1754,1144000075715584033),(1755,9187550532977523703905),(1756,5903665252851260727429),(1757,136905037242564),(1758,117110136520837),(1759,14295670917),(1760,972895731307823254),(1761,864776896872185889),(1763,136904701427847),(1764,1035932379846656168),(1769,232759931426677612220204130308),(1771,120960709206217),(1772,16711868617),(1773,1153061707239014572),(1774,99517748977797),(1780,972895731307823239),(1781,563003285842878496),(1782,563000535318634528),(1783,137454457340082),(1784,990910679573217413),(1787,436878302859436054),(1788,436895897662758937),(1792,8117540287063193264261),(1795,9445881514501254799550),(1796,7969930299079226761349),(1802,9335178530960543547549),(1805,1139548159443837116),(1806,544758906216522944908151144581),(1810,972895731106570390),(1813,972894631594926228),(1817,77379554490089513994952861),(1818,999917878962176135),(1820,972895731106242695),(1824,81917643235378),(1826,1139528917520589001),(1827,9335025395928627650713),(1828,1139528917520195737),(1832,1130525566757953671),(1834,1013427027636887700),(1837,69823350931481),(1838,990909029500231833),(1839,990910679572709523),(1841,16913375373),(1842,972894630990479507),(1847,9408852908469007327386),(1848,8191327264458146988164),(1854,1040449724912705683),(1855,436884902144081949),(1856,534855084371945943980223701127),(1857,53332488675360),(1858,569519521424225367597751271558),(1859,53330676531260),(1860,990910129817165977),(1861,999919528296767638),(1862,8560239617486827618436),(1864,117111478493331),(1865,7969898751338826875015),(1866,972888031169290375),(1868,752158319288533062),(1869,140200685912214),(1871,1148557009039925468),(1873,127005539770518),(1874,959366238378950809),(1876,972895727280791687),(1878,1139548160517439581),(1879,3837386660635610390535),(1884,12148088980),(1886,4612122903329531928601),(1887,65289853509024612403519621),(1888,139654017433777),(1890,47834460635158),(1891,2535603286540910613948541442342918),(1893,8707908162161353261224),(1896,15503769769),(1898,563003285440069692),(1899,123709689569481),(1902,9445872513898734149806),(1903,1139532205316579349),(1904,29139004497942),(1906,572025878662783005),(1907,563017029805056045),(1909,53332622778385),(1912,1013431976379072665),(1915,563000534513369133),(1916,1153059506269577376),(1921,129757941899301),(1922,106114818867350),(1924,68723839320093),(1925,1148541614467629209),(1928,69824827367449),(1930,53327991848980),(1931,184665178586120209),(1933,17181909161),(1936,118211795820692),(1940,140204444549345),(1941,572025879535558743),(1942,140204444549313),(1943,563003285574426644),(1947,959382182840967316),(1953,8560081978854747472005),(1958,1130524467044843668),(1960,9445746396616225054880),(1964,140204713033921),(1968,1139534415213011092),(1971,77681453772965764817666184),(1974,9335047902374241239068),(1976,140754200207513),(1978,47833453633555),(1979,463918595274121235),(1981,4058752127208505663561),(1982,1148557008368713906),(1983,54432000286740),(1986,118207768879236),(1989,463918595878494230),(1992,563017029335531597),(1993,15717068780756244143063044),(1995,7969961813278951940243),(1996,8301994206003068993669),(2001,85771571437601),(2002,77077544414117043620905126),(2003,109957673000977),(2007,1139534415213011140),(2010,999917878961823879),(2011,118211661512857),(2016,30830486416546749686530052),(2020,123709689569425),(2024,53332622811168),(2028,126452360929359),(2029,136903760969752),(2030,86321931657350),(2034,1144037465621504206),(2035,69825498456124),(2039,15973802153),(2041,66498963705999737574629509),(2043,21762140573662811898560516),(2048,563003286044024861),(2051,122060287959187),(2055,7822122094977765023765),(2057,8744747577974843482260),(2058,67103352950413652806238343),(2061,1062977068563013765),(2062,9371756706103030153236),(2063,572004986935435337),(2065,47833118089236),(2066,864795044384989340),(2068,64987179116064012466552977),(2071,104465148747926),(2074,1148555359906676908),(2076,563003286044188737),(2080,963883583378350217),(2083,118209446723737),(2085,81915763957782),(2086,314474553411819013518439956524),(2088,382835107062530056),(2090,8301994210403799998597),(2091,7969952794534355206277),(2095,954875284611965077),(2096,5903665252851260653701),(2097,7896134315035445108887),(2099,972895727750684808),(2101,103908211294240),(2102,707149264137011332),(2103,65287787225962336325009542),(2104,9187491977934352736390),(2106,999917878961815702),(2108,4685936917166730846270),(2109,31131795439656287464644612),(2110,4612122914324849532953),(2114,864788446912544809),(2115,436884902143983641),(2116,68726725238869),(2117,391853304118059033),(2118,118210252030105),(2122,1035941177416278183),(2123,69827377856572),(2124,572025878662881333),(2126,572010485164728400),(2127,382843355748802585),(2128,7969952812676565639318),(2129,7969714099905612619911),(2130,116004651442196),(2131,1035941177416278159),(2133,222852783928994738480156295172),(2134,68723436593188),(2138,3837359658831538552840),(2139,1480737233094692327419541605974025),(2140,25691813696313195137073177),(2141,3837283095438514528281),(2145,68726724976693),(2146,108307734503444),(2147,436895898468458528),(2148,12148088853),(2149,105007723020320),(2150,103915861745684),(2151,1819524072808636460),(2155,990910679572783237),(2156,1062960026334036105),(2157,554003234286264358),(2158,33551012273072582468943916),(2160,468430992672546863),(2161,7969952790685863182469),(2162,53332622876701),(2163,7933005268139679883414),(2164,436895897461628957),(2166,391835709247488007),(2174,88255421988844984502124548),(2175,572025878461669447),(2179,68725584339004),(2182,88859885123832280323784710),(2186,106115020071060),(2189,13429792677399779303468),(2193,140200686010518),(2212,468400752277233669),(2214,1148541615004565708),(2218,139100368904345),(2220,12148064406),(2223,4021858607171692167176),(2226,69825297096763),(2238,1148515773058433174),(2244,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c4350cbe111dd 0x3c0b5896b0342 0x16f4117808900fa 0x8be04889170482) (w 0x1aee002802312f5 0x8bc35d80930699 0x1aee3fa800e845f 0x17ee35d800d0bf5)) (q (w 0xd042fd80f5038d 0x22c1a641c78d76 0x2f3c76241c7838e 0x151c2b284d1030e) (w 0x13e454d45fb9452 0x3b142fd897f0006 0x2a6a35fc1630d77 0x25fc00184f90bae))) (q (q (w 0x13440b18ec50bf6 0x235c2a385670aca 0x8bc0e382e5091e 0x13442fc86be8007) (w 0x245c0908a290aca 0x25ec4b588d70046 0x151c048822f0006 0xe1a001c48f000a)) (q (w 0x143788121218a 0x17ee0118916845f 0x25ec048896b045e 0x25ea35fc0051252) (w 0x12f236ec0050bf6 0x10fc2b086810fd2 0xb4c0f245618762 0xf9a178c2f107ce)))) (q (q (q (w 0x2c221f3ce632026 0x11d48a644a7894e 0x129c35786a70fb2 0xf9c364870308a6) (w 0x15842b185f105e2 0x23bc11a8b670212 0x16f436e83491872 0x1ad449486bf11ae)) (q (w 0x1bc42a3897b12d6 0x1d540488003000a 0x25aa1f3c6e305e3 0x424494891716ce) (w 0x244001803d07ce 0x424371403d85e2 0x244477896b16d2 0xab201ec03d05e2))) (q (q (w 0x12cc22f858102b6 0x183c0848563087e 0x14378854716d2 0x25ac17880930b7a) (w 0xf6048803d101a 0x235a156c09112d5 0xf41568929045e 0x134435d40038006)) (q (w 0x432451485650bae 0x123c2a3897f122e 0x10f2001c00305e2 0x58c001422f868a) (w 0xc01e88d68007 0x42246ac8d188007 0x151c25d85f9220e 0xbc63668d4e807b))))) (q (q (q (q (w 0x26a1f3c3b51ab9 0x3b44626800d0012 0x10f626184c10d6a 0x10f223ac7cd1c65) (w 0x1d540e486f10aee 0x10f6002800310fa 0x1ad462680090da1 0x15dc0e4887d087a)) (q (w 0x1bc43aa80910abe 0x313221ec003000a 0x1bc43aa81c90aee 0x129e002887d0d6a) (w 0x129c13e86610771 0x72443e896b12da 0x1bc42a387550122 0xe001843d000a))) (q (q (w 0x1e120e4c2b107d1 0x431a13ec7650ba2 0x1cd481a43b98a3e 0x248a1f4c2b3056a) (w 0x10f649589210006 0x353c33f8bb1169d 0xef44d844a792fa 0x1bf422986c48977)) (q (w 0x175e3358e348b7b 0x26922fcc1391cbd 0x24f40e0860f14ea 0x1aba307c17b0122) (w 0x6ee5e181bb0812 0x102604880211289 0x14c629886690d4d 0x39442c885330911)))) (q (q (q (w 0x1a9e3a484c10d4a 0x149a27cc4f921fd 0x133626684bf0bea 0x149e27b84f51a9d) (w 0x1aee1d882150839 0x1b6a35fc17706ed 0x2f92174c2e905de 0x5bc1c78c0d050a)) (q (w 0xe3e50d891685df 0x271a366c08917ad 0x130c2ae46dd890e 0x1d3474689e10016) (w 0x18a470046df8e0e 0x1b8e4648d388dc3 0x1bbe2a986191675 0x3d0a381c5ab1a75))) (q (q (w 0x2f9c82047178116 0x27ac573850f0946 0xd0c4c9875d113a 0x128e13d8f2d0e9e) (w 0x1314398863918d5 0x3be419647658982 0x10ec21b82cd171e 0x36ac83c42cd880a)) (q (w 0x212a196c4650c9a 0x1e1e19e81430266 0x15942a4854b0255 0x16ac749478f8ad2) (w 0x156460c479d82e2 0x203a3dac5a702da 0x110c8918e9b0e96 0x20441774443880a)))))) (q (q (q (q (q (w 0x110c0c8843b059a 0x3c6c5d38d890eb2 0x161a0c8c7cb080a 0x2afc0c542cd9b2a) (w 0x19341c442ef830a 0x301c254849a8887 0x1cac44988951072 0x161e21f83968953)) (q (w 0x46223dbcc9f1745 0x115c2ba47d9993e 0x1fa66098dc888af 0x42e23f8c2191591) (w 0x23c83747f587ea 0x217a406c59708f6 0x151c2b1480f8c0a 0x162c76845638c02))) (q (q (w 0x146c34341c38386 0x12fc38a90888b17 0x1be467748119122 0x11fc3348ef09073) (w 0x1bfc12b84d89083 0x254013901a89b3 0x215419282d121b2 0x2bfc12b84d9053e)) (q (w 0x9ec76886ff00a6 0xb462e987c0812b 0x2a5a081c7cd0205 0x1f0226cc2b71562) (w 0xbf22e9c5990dca 0x5840d546e58616 0x218c603818b0312 0x1e020d5cc83097e)))) (q (q (q (w 0x1c5417082e721b6 0x37b44f983f30842 0x211642f888f19f2 0x6aa406c5ab1019) (w 0x6ae64083b9191a 0x12fa3f0c13d0fc1 0xc1c344485587ca 0x220e30483b7060f)) (q (w 0x108417082e70db5 0x105465046db85d2 0x1c8413382d0913b 0x160a168c6d50db2) (w 0xf2423646d582c6 0x19fc267878088db 0x153c23648af8c0a 0x193c109898902c6))) (q (q (w 0x36343a582cc88db 0x3edc8918e9b0b32 0x6aa166c40502e6 0x19ec0cc41ab8426) (w 0x19ee2d78a508333 0x5243a584730665 0x195477541499742 0x22e630289fe8667)) (q (w 0x31fa441c2251105 0x131463648c78c52 0x1b8e2d186e291bf 0x429a47cc6fd1a79) (w 0x290c4bc45118a22 0xaf486e48fd96fa 0x28b464e8fd10d0e 0x108458e828b1962))))) (q (q (q (q (w 0x245a15ec3f70432 0x134456a48ff8736 0x240667e8c8889a3 0x252a4ccc7770f79) (w 0x8ac21149b18c06 0x1ea427f8ad89373 0x2545a449dd92fa 0x25613d836f1d46)) (q (w 0x115a1bdc37b001d 0xcf475249e18c4a 0xad455e83ea93eb 0x37241798d970562) (w 0x10141b787e91446 0xfae6ec895285e7 0x2bf23f4c9df0eb9 0x7ea4fbc109222a))) (q (q (w 0x21dc4b641fb8f96 0x21de4ad8953128e 0x1064796870103f5 0x254c0b188770f96) (w 0x16ec2d485b511ae 0x7ee5f187e91272 0x245a20cc43507d5 0x1f543af41fb83f6)) (q (w 0x35d426347019272 0x19bc46f4877913e 0x244797896a93f7 0x251c503c1211407) (w 0x2dbc2d485b512a6 0x251a505c95b11ae 0x16a42da89531e5e 0x26b60a589ac941f)))) (q (q (q (w 0x285649c8503128d 0x25ac4ad88d70832 0x24e43808a0b0fa2 0x2ec20fdc1fb17c6) (w 0x193469744198776 0x27dc507896a8e03 0x256c4a989470122 0x1fa42dd85a90b6a)) (q (w 0x28523f4cbe31272 0x245c5f188d7140e 0x4645b44a078fd2 0x2e04477896b128e) (w 0x256c3ea823b0056 0x2f8c46b81fb140e 0x24e41f587e9122e 0xfae78b88bc83f7))) (q (q (w 0x48476f8ca9128d 0x84c43d47e98212 0x112434f800f08f6 0x154464a8a111c02) (w 0x28fc4fe469f8b3a 0x355a43dc7770cde 0x19bc74544d389a6 0xa3447d8876940f)) (q (w 0x18944f648fb92b6 0x3e5c3ce800e93db 0x186473744eb89d6 0x19e414688fb146e) (w 0x23ee79089528c33 0x2912505c5ab09d5 0x251a507c40f19be 0x13bc47e4a159532))))))) (q (q (q (q (q (q (w 0x412c5ad48fd922e 0x56c0bb8175001e 0x2876277833d12f2 0x251c68e8b0f11dd) (w 0x6dc327800512d6 0x235c4bd8a1d12a6 0x71e0e3802312d2 0x24e40fd891711fa)) (q (w 0x2cb2510c20512b6 0x288e25d83bd0c12 0x4844a98f21128d 0x270411481630212) (w 0x288c4778237117a 0x8a6482893912d6 0x2414102823707d5 0xd5419a82f287d7))) (q (q (w 0x283c1a4839f168a 0x251a179c40f19be 0x2a64513c5f11bae 0xbcc4b6865518c2) (w 0x1fa41f588ef048a 0x24e411481b712a6 0x25a446b8a21040a 0x21fa114c95b03f6)) (q (w 0x1e14124873d1c82 0x251a179c5b7097a 0xef430482f317c2 0xb344b642f392d6) (w 0x2862166c6430caa 0x33fc1018bb71a26 0x28542d581730aa2 0xbcc0db8953059a)))) (q (q (q (w 0x25a4114823311de 0x8144ad893903f6 0x190c54c42299442 0x23bc4ad82051812) (w 0x2b244b642cd8466 0x5cc16687512246 0x23bc4ad8603040a 0x34bc4b542cd8466)) (q (w 0xb344a981b70c9e 0xb36102895b12d2 0xbce5cb820313a5 0x16dc06c81730aa2) (w 0x36604982cd128e 0x190c166c9090d05 0x4645698939197e 0xfae4ad88d7040a))) (q (q (w 0x34e243fc9ad001d 0x1aac5cd8a4f036a 0xfac477887f0272 0x24e42ce85511a26) (w 0x17fc61f87ac836b 0x25b432a8a2d0d06 0x258c15c83ed080a 0x5d414d8f0506e2)) (q (w 0x166214dc00b068a 0x11ec02b83750602 0x15e0078c5d04f2 0x10a4180c70b0e2d) (w 0xc0415b43eb9712 0xfac1b8834313d6 0xa6c303839100ae 0xe1202bc237040a))))) (q (q (q (q (w 0x15e102805702b6 0x62c0b080151fed 0x30c5628ee11906 0x15c47782450c06) (w 0x8140da89470242 0x8a406c88d7050e 0x256c0fd89391442 0xec2368fc080af)) (q (w 0x30e3438fd109e6 0x6241e485830a9e 0x193c0b1896b1bd6 0x235c02b8953036e) (w 0x25a4102822901b2 0x15e4ad893903f6 0x193c6f580c31311 0x30e10983c90312))) (q (q (w 0x131c7008b9d140d 0x16742a88c951422 0x43406189530d3e 0x24e41c28185128e) (w 0x25ac51188ef0426 0x3640ad81a881b3 0x15c03887d7080a 0x256c4b58a2311de)) (q (w 0x194c34e407183f6 0x4843008d2f177e 0x28446eb41a98426 0x254c2ce85511c4a) (w 0x13320dac15b02c6 0x353c6308a8909ee 0x1fbc4b6886d0caa 0x364086805d0fca)))) (q (q (q (w 0x3c40c281890792 0x24140d48947036a 0x24e451188ef00e2 0x1c64ad896b0426) (w 0x71206cc3db141d 0x218c678873d0e76 0x19547e88c83193e 0x84c0c281611902)) (q (w 0x2ec441e8432836b 0x258c44d82b90646 0x6d44828391035a 0x32747e88c8102b6) (w 0x3644b68655030a 0x254c3f4821307b6 0x24e40fd8969036e 0x6b632a8a9881b3))) (q (q (w 0x84c0d641b599c6 0x71661b8a0e835b 0xbfc8be90cd0871 0x56c0e282b105f2) (w 0x25b40c284051b2e 0x36447781b5035a 0x1fa43be8213081e 0x7ec4b481b712a6)) (q (w 0x32141bf40d99272 0x195416641ad8926 0x251c72281ad12da 0x1c40db895301b2) (w 0x15c4ad89390426 0x2eda038c1fb12d2 0x3c1a28e7d0ab2 0x16ac3ce90e717a6)))))) (q (q (q (q (q (w 0x2f1c52140d982e6 0x1c044a385b72142 0x23bc21288bd042e 0x256c3d287d71b22) (w 0x3644a981b712d6 0x34bc4a341ad92d2 0x69c4778c03041a 0x251a0dac089178e)) (q (w 0x3c0da85b712fe 0x25ac0ad816f02d6 0x3644a981b70c9e 0x9e4141897a836b) (w 0x2a9c4778a73001e 0x3644a980050a8e 0x80c74a800e838b 0xd140e289470b6e))) (q (q (w 0x25b40da91231d36 0x25a403888d7035a 0x15c4ad893903f6 0xe6c277843680e3) (w 0x254c0db87d7183e 0x6b661489691416 0x6d646b8213038d 0x6d20d6c95b035a)) (q (w 0x6b450d893903f6 0x7ec02b8071122e 0x68202bc95b1272 0x1c62db8e951806) (w 0x425c3f184d715ad 0xef4876901d077e 0x3dd46df89170232 0x3afc30c845f12da)))) (q (q (q (w 0xac4b585390486 0x16bc37088ef0022 0x6b64b48003128e 0x6b445e806901a1) (w 0x251c2d786e111de 0x2b920d6c9690006 0x18644b681630cc2 0x345c477823b0c52)) (q (w 0x6d600189470b5e 0x71602a8049095d 0xdd40238053095d 0x1bbc2278ed7038a) (w 0x16bc688800f09de 0x6b40da8003128e 0x154444e41ad92d2 0x430c8448418836b))) (q (q (w 0x190c3888d4f212e 0x8ec464862d1862 0x14cc2648be111de 0x377410388ee838f) (w 0x25b2101c33d143a 0x8ec3168985038e 0x12ea0e3c5330b46 0x71c47780d50e86)) (q (w 0x25ac4b18203122e 0x3564a3817b0056 0x14cc06a847911f1 0x83c45e40d58b46) (w 0x56c02c80850312 0x34e429689ab095e 0x71e22985a3098e 0x22f429c80a101b9))))) (q (q (q (q (w 0x3c4102805911de 0xb940c290511dc2 0x2c940ad8203122e 0x5ec06a81c7098a) (w 0x6d400489470b46 0x179442c856481ab 0x1b647ec87410e7e 0x99c48b82e51a9e)) (q (w 0xfe41fd837712f2 0x258c4bd897d07da 0x275c321845f12da 0x15648038b9b1832) (w 0xa1c015896b068a 0xb9458540dd8b46 0xfb41bb8979038a 0x25b432187630f56))) (q (q (w 0x279c6a587510a8a 0x14cc06e800f1a26 0x2e744d58b25098e 0x168c0da894701aa) (w 0xac4b581ad12a6 0x25f206ac17b12d2 0x401c1b8864307da 0x260423d800f068a)) (q (w 0x5242d18b9d12da 0x25b206ec02b12d6 0x25ac1f684051896 0x3c1a283708293) (w 0x5241ba8279035b 0x71e01580dd12a6 0x16bc08080f514a1 0x3744a98003128e)))) (q (q (q (w 0x251a101c905038e 0x2cea103c0030cf6 0x2a2c00189470c52 0x3744a9814904f2) (w 0xd34662420f8056 0x9e45458207041e 0x5ec101800f0c0e 0xac06e89530292)) (q (w 0x1a5206ec905038e 0x71e01585a30e16 0x5244a3869700e9 0x71c4a98b8b0006) (w 0x5ec06a890501ba 0x290203ac02b12d2 0xc4a3807120aa 0x90403080d912a6))) (q (q (w 0x18403a88d680c3 0x7ec4b4893900ae 0x245c547900e80af 0x255c001894c80c3) (w 0x1d63888f0280e3 0x356474800311cd 0x376024804706e9 0x5d45cd8b251a71)) (q (w 0x5dc4f241498b46 0x16bc4f641c78b46 0x254400189448407 0x129c0f48112840f) (w 0x25f48b28683115e 0x2a8416387630caa 0x38e474d41138c02 0x83e68e891683d3)))))))) (q (q (q (q (q (q (q (w 0x425c114c2c506b1 0x182447342458776 0x10244a8429b8c02 0xb96423894e859b) (w 0xa4a17cc6031281 0x1f2c39b43018496 0x1f4c45086c2869b 0xe1613286fb0d6a)) (q (w 0x262a1c8c11d2155 0x8ac57c439b8742 0x1fec5e543eb80de 0x322c6e3440987ea) (w 0x426446e44198506 0x254a214c9170b72 0x10de37d86b50ad6 0x24e221cd07d128d))) (q (q (w 0x129e482846d956a 0x2e9a266c56115dd 0x19e46e381370fb6 0x1ebc3ed4137881e) (w 0x19e40b58ba706e2 0xd1437d86b51b6e 0x1ddc4db821a89e7 0x171459f84290437)) (q (w 0x8c09b800f09e6 0x2f5420786b50cf2 0x34e06982a8826f 0x1ad4069813712d5) (w 0x2cfc10d8872826f 0xe1415982b10d6a 0x129c21b421b8046 0x5ec2e2821b001e)))) (q (q (q (w 0x36dc33c80d3026e 0x4de5ea86fb0d6a 0xaa63bb855b1bdd 0x13641328101205d) (w 0x36ec3e9871b143e 0x202415484c70896 0x8c37d86b5136e 0x1c7c76542a9868a)) (q (w 0x78c14d8680870b 0x10a63888e6305b2 0x78c21bc29b0d05 0x10a436183ff05a6) (w 0x18e458f8219070a 0x41436f80fb0896 0x16d44b586fb0d6a 0x19e43ed899d17aa))) (q (q (w 0xb4e0118917081e 0xacc4e384c10709 0xb4c3a9877b018a 0x1bec35a8db70046) (w 0x19e43ed899d068a 0x127c53c40c5881e 0x31426284c3138e 0x4dc670800f0552)) (q (w 0x3165ea86fb0d6a 0x54c3d980990b31 0x1d4c36884c10e6e 0x3c1a28559176a) (w 0x16a42cf856b173a 0x1bec35a8db7018a 0x10e44b5409997aa 0x16b42cf80c591ae))))) (q (q (q (q (w 0x4de011891717aa 0x22f40a9c3b10459 0x1f4c12e896b120a 0x26422c8023122e) (w 0xaa402680de8553 0x121c375827f184a 0x1f4c12e8025026e 0x130404e845914ae)) (q (w 0x103c33c86fb0d6a 0x1a02012c0990012 0x1c444b589470c02 0x29e45418cf70d86) (w 0x1ad40118917004a 0x264004800b0df6 0x17042da80c4804b 0x8c48b8bd5004a))) (q (q (w 0x34c0e18be6804b 0x1ad413d88611da2 0x36545f340998df6 0x24e41f58904813b) (w 0x376401189170132 0x5f44a988d7128e 0x6e2069c0250046 0x1bec069875d0b5a)) (q (w 0x218426a40d3804a 0x2f6400741378b6a 0x3b2c3c58793167e 0x15442f087370562) (w 0x2642cf8aaf0ad6 0x1ad437d8023026e 0x8c05f8024826f 0x6e449d81368373)))) (q (q (q (w 0x1ad46db80d31686 0x37ba012c0250df6 0x33dc069c3450ab2 0x4de37d86b50ad6) (w 0x3a012c0251251 0x13046e38a830436 0x1bec35a834d175e 0x6e65d387cb0fa2)) (q (w 0xc0c5c38419090d 0x2a740dc827f0e62 0x7ea0dccbd50b3e 0x10645f38487091e) (w 0x9fc3988303170e 0x36dc5d387cb17aa 0x10da0e1c6fb0d6a 0x2c7c3b280e31f46))) (q (q (w 0x3ec1b8842d0856 0xd143a98101020a 0x25ac22984ab001e 0x1f445ea86790b8a) (w 0x145c0bd8ba70f96 0x40637d86b51b6e 0x78c0308567128d 0x2c0df854505b2)) (q (w 0x32e482f87530d86 0x376460e81370da2 0xacc21f88730202 0x371c1c28a790c72) (w 0x130426285130dd6 0x70c1a68baf1aa6 0x36dc33c80230372 0x1f2c3e886fb0d6a)))))) (q (q (q (q (q (w 0x252030c025174e 0x235a080c6fb0946 0x1c02082c6fb1696 0x26d446e88d11f46) (w 0x2dc4255876501c6 0x1b44216842b091e 0x17ac00580fb06e2 0x1d4c082855d16ba)) (q (w 0xe1453c82b310e6 0x354c26084c50a2e 0x8c3aa8c13069a 0x6e43e58bd50cf2) (w 0x25ac35a8db70202 0x3ee37d8ba70fa2 0x114c2de845f1471 0x2374468800f153e))) (q (q (w 0x8c35a8b7119c2 0x2436e41058df6 0x29e416b82650982 0x1bec35a8dbb0fa6) (w 0x81458f8d2e826f 0x2ebc375836b033a 0xc401383850562 0x1ad46db802308b2)) (q (w 0x2e9c3e587d10df6 0x1ffc39b40318202 0xc43688a430982 0x8c08285c5026e) (w 0x6e43e58bd50cf2 0x25ac35a8db70202 0xd1437d8ba70fa2 0x144c60e403181f6)))) (q (q (q (w 0xc404e86eb138e 0x6e403080fb128e 0x2f545d387cb0202 0x1bec35a8db7004a) (w 0xc63ea895a804b 0x16944ad4061974e 0x1164263409d97aa 0x276012809c81f7)) (q (w 0x238a080c73d1acd 0x251c4cd8be11846 0x2c5d386a30d36 0x131422e905f1972) (w 0x16ec83881370982 0x1b9c01189170b62 0x1bec37482830636 0x1845ea895b0d6a))) (q (q (w 0x1a6c4cd81f480c3 0x417c0058ba70d46 0x271c26084c50da2 0x32e448b86fb0d6a) (w 0x16ec2d88023026e 0x3b2c2728384820b 0x4dc0828baf0562 0x8c37d86b50b76)) (q (w 0x25ac5ea806112b6 0x416333899880c3 0x1bec0308f2912b5 0x2744a98025013a) (w 0x4de52181ac80c3 0x2d0c4a38091129d 0x2f5403080bf0b7e 0x9401186fb013a))))) (q (q (q (q (w 0x254670822e8047 0x1ad437d80230132 0x9629b86ae8047 0x3012030c3b51061) (w 0x16c461640958476 0x239c04888e88133 0x2fe2058bdc813b 0x108c188830b0661)) (q (w 0x6b6327821919f2 0x239a0dccb9d06f5 0x10d44b541bf952a 0x4440ed41c38122) (w 0x67c3f08a548223 0x7d63328a4883c7 0x7ee2a8859f0ad9 0x86e2638a1108ad))) (q (q (w 0x18041d884cd165d 0x9ee0b8800e845f 0x3532154c72d1c0d 0x5b46a6427b84f6) (w 0x154c5bf427b84f6 0xc0e3e181f885a7 0x34f218dc63511d1 0x8e4012434d9dae)) (q (w 0x6ee11c81ba804b 0xdae49080911245 0xdee49285a51245 0xe16396867114dd) (w 0x2b6a1f5cfa71179 0x32c3c14025804a 0x18a42fc40cb8776 0x10663e7875687ff)))) (q (q (q (w 0x1dcc30f85ef0add 0xf4e1e989168853 0x10b6011866711bd 0x19c44c7850f14dd) (w 0x10e622d8b62886f 0x324a225c64321c9 0x3cda22bc5a10282 0x58c06144598282)) (q (w 0x2c0448b40c38a9e 0x19408e8186893f 0x129e64b882e8947 0x26a2255c48f00ad) (w 0x3a02089c6010226 0x2d4c1a644c388e6 0x36c02588f6869b 0x133628880a51652))) (q (q (w 0x133215ec6550579 0x193c06144cd8612 0x135635489168187 0x162a0a6c14d122d) (w 0x11542ba44f38c96 0x14b60a084f78c66 0x245a09fc13f122d 0x19bc5de453392f2)) (q (w 0xd0448b4537898a 0x247456083548683 0x14e620e842305c6 0x32a2a7c5f50d05) (w 0x5144f040cb8e86 0x834473455b8b66 0x87408c891c8abb 0x359c15d87128ac3))))))) (q (q (q (q (q (q (w 0xaee1d68add0846 0x16a61e087cd0905 0x245a2ddcafb0309 0x94c48b43dd87ba) (w 0xd7e1af891684a7 0x245a1b1c363122d 0xf4448b436186c2 0x51e0a3891687a3)) (q (w 0x245a1b2c365122d 0xd240ab436786ce 0x4ce099891682af 0x245a09dc13b122d) (w 0x53c48b41438286 0x96612c8916829f 0x245a19ec33d122d 0x97c48b425b84b6))) (q (q (w 0x98e131891684bf 0x245a132c34904c9 0xf7c48b43e187c2 0x170656f891687bf) (w 0x245a1e5c3cb122d 0x2fdc48b45c5950a 0x17ae54989168bc3 0x245a2f7cb03122d)) (q (w 0x29f448b45f99552 0x186660889168c0f 0x245a30fcc2b122d 0x308448b4633975a) (w 0x199e5dd89168c73 0x245a33dcb5b122d 0x32f448b469599a6 0x1a7e4e189168d37)))) (q (q (q (w 0x245a351c9f9122d 0x30cc48b46a99412 0x1abe72e89168d57 0x245a368ca95122d) (w 0x26bc48b46dd934e 0x1b8675c89168dbf 0x245a37dce89122d 0x2df448b4713982e)) (q (w 0x1c6e1a490248e2f 0x245a39bd155122d 0xb3c48b4753a2b2 0x1d5e4c68916859f) (w 0x245a189c3490625 0xe0448b47659032 0x1dce56689168703 0x245a3bdc34915c5))) (q (q (w 0xa0448b415982b2 0x5f61a4817c8503 0x245a3c5c3491989 0x20ec48b479399a2) (w 0x1ebe57089168f3b 0x245a028c051122d 0x13bc48b47b3932a 0xf361e6891689df)) (q (w 0x5422f6c5ed122d 0x36f448b41518692 0x1e1e3c389168693 0x245a3e9c9f5122d) (w 0x27dc48b44eb89d6 0x6fe0df89168fc7 0x245a3f2cc91122d 0x1d0c2c247e99522))))) (q (q (q (q (w 0x5600b80150ace 0x5e4a480231289 0x126a2b3c6b50b79 0xd6224dc52709f2) (w 0x25f200fc129003e 0x1ab22c2c1ef03da 0x16f633684050f9a 0xdcc5dc82990509)) (q (w 0x2444a8466d834a 0x168c6914017802e 0x166c2a88a588d5b 0x20662d98aac8fdf) (w 0x2e3461a80f51ce1 0x166c489866b0aa2 0x1861d2806081eb 0x1cb4057836d0f81))) (q (q (w 0x11e42c887490b2e 0x15442ce8c94815f 0x5160a28b3886db 0x202c3f38c9702bd) (w 0x2c5c1f890cf05fa 0x89473f80c907ea 0xe966a38dc082bf 0x24a21f8c7632099)) (q (w 0x18ac69c483b80ae 0xef425e461b8c36 0xa4415f90968c57 0x292215fc24b0776) (w 0x166c7d78e25164a 0x1ccc672483d8aa2 0x211e0b983cc8e67 0x2b2242cc0d511e1)))) (q (q (q (w 0x92c8af486d841a 0xf0426f89c48497 0xc6c4aa43c18cd6 0x1c5218dc3b1075e) (w 0x1e146b3871589ae 0x8f421948738762 0x4fc1b043218642 0x1e6438f443387c2)) (q (w 0xd861a083608f33 0x1c5615587152185 0x98436382db0069 0x92425e896a84c3) (w 0x254c010871f0d8e 0xc6e18d892285b7 0xec4444862912bd 0x243c31588e290ff))) (q (q (w 0x92443f8925125a 0x84543871f0d8e 0x25b42f882db0636 0xc6e1d889a885b7) (w 0x23c238fc5f112de 0x221c31a895d0f36 0xb6c49589710e3e 0x119c260845f0a8a)) (q (w 0x3c3a68261206a 0x143c23b850d1806 0x113c25784b70e0e 0x1d242a88e9113c6) (w 0xb6e24780570b6e 0x98c0ac879906c9 0x3c233826105b6 0x1d4426084771806)))))) (q (q (q (q (q (w 0x278c2db84af0e9a 0x1e0a0acc44f1d22 0x14c1b942db8e7a 0x1bf40ac848d038a) (w 0x16dc22784b7095e 0x3a444f185510ea2 0x71626f863e82b3 0x1236106864f0d09)) (q (w 0x54e41d81531209 0x256c0a989ff116d 0x137c263852f12d6 0x14642a8848f0be2) (w 0x54e2a981591dae 0x18fe1de8609165d 0x1a164b5895b11de 0x54c23380b50212))) (q (q (w 0x154c0ac8ed7089e 0x27541ce84b2816b 0x1d342db844f0e16 0x56474889e30aa6) (w 0x12cc43c80fc82a7 0x2c544b4439d8e9a 0x2d41ce87070aa2 0x5644f185b7089e)) (q (w 0x2d60a98e910aa6 0x1a2484e876d125d 0x840e2875712b6 0x54e4a985f10a32) (w 0x840e287570fbd 0x25a40a987b912a6 0x131c284852f0a0e 0x2d435784df16e2)))) (q (q (q (w 0x154c2a881591dae 0x2f3205ac7490ea2 0x54e26f853f162a 0x253c474863f12a9) (w 0x11dc311868482b3 0x17520a9c153095e 0x113c37786251dae 0x3a44007807d148e)) (q (w 0xe762db80b508a2 0x3a0a233c52f191d 0x13c05944df840a 0x14644ff404f895e) (w 0x5644ad84df009e 0x16dc0a984670c46 0x13e03e85f10212 0x12bc31185df0389))) (q (q (w 0x5c423d84c30b2e 0x13c059c07d0b6e 0x3c1ce8a510bc2 0x291c2db84511d22) (w 0x13e22780b508b2 0x2dc44ae848d11e1 0xe7405985f112a6 0x16dc2288e91001e)) (q (w 0x1464027844f08b2 0x25a2059c0b5148e 0x13c05984b70e0e 0x113c748800f00fa) (w 0x13e05a85b708a2 0x1e32059c62705c9 0x4e473240b580a6 0x54e5ce85328273))))) (q (q (q (q (w 0x3c8436f813b001d 0x15442ce8d130277 0xbbc405853482b3 0x1dc43d884fc85df) (w 0x116612f836488a3 0x20cc4f9851d0631 0x153c67c87eb05c6 0xaec5b0841d1fa2)) (q (w 0xfec4ee44679656 0x130e32a8c9c891b 0x2e7226fc6711491 0x3b5c35244fd98e2) (w 0x14be24a86da8a3b 0x427a29fc12117f9 0x16de1d8812116ae 0x12222eac5a71b19))) (q (q (w 0x177e2d28b99084e 0x3f22f0cc630839 0x1d242c886a50d4e 0x219427f8d0681fb) (w 0xb8486d44ff95b2 0x8644224685995e 0xab2357c6490d4f 0x13142ef46ef96d6)) (q (w 0x98c1b245df8046 0x15640ba85988e3f 0x1db639e8ef68eaf 0x18f465c84e30221) (w 0x192432986a68223 0x15a4265869c89c7 0x168c38384188c7b 0x1a76704800e8833)))) (q (q (q (w 0x19ac3e281d10a39 0x1c6c3cf451d8b46 0x1ee2353c7711222 0x102238dc5070a12) (w 0x2d82204cbf50fda 0x235c4ad896b0456 0x32dc426478d9252 0x1974280479990c6)) (q (w 0x2e72280c5270e46 0x3fbc48247b988b6 0x1d1e2d187469067 0xe7c1c0c3811209) (w 0xcc46468c58908b 0x4c01d8f92909b 0x20b2009c49d092e 0x16341bb403b8c02))) (q (q (w 0xa6c4d888f2892f 0x253404889568537 0x1ba441f86ea893b 0x31606289288b1b) (w 0x2412088c11103c9 0x207c299425b84b6 0xa9c482482d8d56 0x1a7c2748cb2854f)) (q (w 0x1384257469f939e 0xd041b1483f89ca 0x13bc29943418266 0x21fe0b9819c90f3) (w 0x24fa443c3eb047a 0x180c436489b8226 0x226e44d893090db 0x1c4a1b0c13306c1))))))))) (q (q (q (q (q (q (q (q (w 0x27f42ca489d82e6 0x237e11e90a29143 0x24122b1c5630559 0x149c632486190c2) (w 0x1bd400245278cba 0x1ee03d890491e3 0x1d6a1aec35d1209 0x241a47cc95b0b7e)) (q (w 0x8c483c96d0c9a 0x2f8c47c81910a8e 0x8c4838be291f3 0x23e401881910a8e) (w 0x16b46c4896c8063 0x3a0c8c03112a6 0x8c6d08bd311be 0x30246fc23d0b5a))) (q (q (w 0xc9c1c980e50a16 0x306040823d0562 0x180424783eb0cfd 0x5cc46f43938caa) (w 0x2f8c24781910726 0xc44a98b9112b6 0x254c1c6896a8063 0x3dc2018c031055a)) (q (w 0x251a0c8c96b0fa2 0x6460c880318062 0x6421c6c02312c5 0x2fc42c141919b22) (w 0x56c247817312a6 0x19540c888ef2142 0xe345f180310b72 0xe4e0a088188323)))) (q (q (q (w 0xc40c8809912b5 0x142e38489048323 0x16e46c4819112d9 0x18243c440318062) (w 0x5c40f44191877a 0x25f44b541e9801e 0xdd41f684031dba 0x19d47f285e71ece)) (q (w 0x38d471c8e250c86 0x69412081e912da 0x7a65cb800f02e2 0x3a151c2a31209) (w 0x10a469c45e79cfa 0x10a623d85511c8a 0x22322d4c5a70b51 0xe420e856105c6))) (q (q (w 0xebc0c581850846 0x46c48c45618232 0x4b600d812c8237 0x4244b589190ec9) (w 0x50c12c85c48ceb 0x5ac09983cc8e13 0x103c384800f0267 0x235a384c8d70f3a)) (q (w 0x16fc42c4765871e 0x4fc0a388eb1e16 0x12402a8bb9033a 0x1d943898753050a) (w 0x86446b87090416 0x231202ac211040a 0x234a384c20b0422 0x1523b2c2190422))))) (q (q (q (q (w 0x82c42c40558bf6 0x16fe2d985bf0b4e 0x85400780811155 0x368c0d3816b0416) (w 0xdca040c2050342 0x51c36e838b1772 0x81419e85bf0102 0x22fc00188b48103)) (q (w 0x4fc30c438b916e 0x20402a840f0b7f 0xcf4333800e8c33 0x18640b7816b0326) (w 0xe3c0ce4193840a 0x20409f82050326 0x64e10c81bc8103 0x82c10c85bf11d5))) (q (q (w 0x1542078081071e 0x35202ac21111ae 0x149a040c8e90042 0x45c30940d588c2) (w 0x99c1bb41178af6 0x9f42a741bd82b6 0x2e7c1e48dd2871f 0x149e10981630c9e)) (q (w 0x15ca2a7c6e11209 0x6fa2dfc1090c46 0x1f2421641bf8d46 0x18665bb82ac885b) (w 0x76200bc2cd002d 0x8c43f041d98046 0x1b861188db88dbb 0x86a380c7010559)))) (q (q (q (w 0x19c4057421b8296 0xf062d383c0815f 0xab23cec0231a85 0x6d447047e19a5e) (w 0x109611b84249033 0x13aa07fc33d01fd 0x23f442344eb8b56 0x30600480c0908f)) (q (w 0x1f8a01ec03d0559 0x8e401247e38592 0x8e61738684804b 0x78a005c00b0d21) (w 0x11ac28041e38462 0x5608f801485cf 0x241208fc3231209 0x9544824323864a))) (q (q (w 0x94e129890484ab 0x2412192c3291209 0x1bfc48243298e1a 0x1406385890488d7) (w 0x2412342c7051209 0x234482431f863e 0x24e0498904811b 0x2412043c0871209)) (q (w 0x1e448240838106 0x1fe03f890480f3 0x241212cc2591209 0x9cc48242998532) (w 0x95e12b890484e7 0x241212ec25d1209 0x9e4482408b8116 0xa7e14f890484f3)))))) (q (q (q (q (q (w 0x241214ec29d1209 0xa8448242a5854a 0xa1614382848543 0x1c3a132c28704c9) (w 0xa1c04b4691850e 0xeec1259096812f 0xa1e2fa8c728497 0x1b1436082d704c9)) (q (w 0x1bae59086ea85af 0x1bfe39290e10f51 0x1c1648f804f1241 0x319a385c279001d) (w 0x40443a470d9712 0x12f453f83588203 0x17c439e8b3c897b 0x1b1c38887890f06))) (q (q (w 0x1e4a25ec4bd0492 0x122c19c470f867a 0x101a245c1b50cd6 0x1fb43f38d0b0e2a) (w 0x2fd44488897021a 0xbbe1d882ef1016 0x1a2427a827d060d 0xa8612b82a084fb)) (q (w 0xa92203c0870bb9 0x24c15145dd8126 0xc8c04180e48f13 0x228c2b047938146) (w 0x8742b0c119075e 0x448c3a585d28f53 0x366a2e9cfb71d36 0x114c13a485984f2)))) (q (q (q (w 0xa6451d427584ba 0x2f9214cc08700f6 0x15c48f48979642 0x121c02988489147) (w 0x210a243c6eb1712 0x114070484382c6 0x4d40d0404581ca 0x22de0438f989157)) (q (w 0x3a455c16b1155 0x290a45fc30f01ba 0x50485081a7004e 0x9e2d98241121e) (w 0x39413980a50e19 0x5a386c325053a 0x5e2bb817d0042 0xdcc1f6874f1159))) (q (q (w 0x2c84435815b06ea 0xc3c03d800e90d7 0x40338c56915b 0x24c2033c82302ce) (w 0x148c1aa41678042 0xea419b90ad0a47 0xa7a157c815055e 0xfdc0ca433784ba)) (q (w 0x205603d81e8832b 0x237e13c817706e9 0x15446e08e2503d5 0x23866b58df083d7) (w 0x41b247cc08d0349 0x5cc0d281a11d52 0x3802483cbd3120b 0x188443d49099422))))) (q (q (q (q (w 0x18861b689091ac6 0x31441b8840b0509 0x1f40078e7d068a 0x5cc0d180890126) (w 0x1d34175859690f7 0x5cc09284790ea2 0x41e0d9810685d7 0x42541ba87b10eb5)) (q (w 0x8c0b98d8d0b2a 0x3ed414241b39c4a 0xdc4285840b0f62 0x5cc3ad8b4b06e6) (w 0x142c5a545958046 0x4847908942922f 0x142c59b49198212 0x7ae0b981ea9277))) (q (q (w 0x14a63a885550a51 0x17e40e4828506dd 0x23f419e870f1b16 0x21c87141c9828e) (w 0x17ae22d85ea8aab 0x50c0c687511141 0xd7e1b0836706be 0xd860b782791d35)) (q (w 0x2c8a1b3cd9f1b81 0x97623586b504ba 0x1d720a9c40502a5 0x3aa40f445f98652) (w 0x15ba0f4c5510012 0x154440a48a19fca 0x2c8451748158012 0x21624b7c173024a)))) (q (q (q (w 0x415c187485993fa 0x14362869094861f 0x51c3e985291791 0x37a400749798eba) (w 0xcc2e2497b9096 0x18d46eb4033829e 0x26063a682d692ff 0x37021b3c55106cd)) (q (w 0x101a023c0470096 0xbec142404b9642 0xd140ba8c5106e2 0x25e638b897885f7) (w 0xdd41b981d70549 0xdd413982b683af 0x26164528a1f0686 0x14a23acc50b0eb1))) (q (q (w 0x1f4a4c5c56f21ae 0x198430b498d84b6 0x302413c4bf104e 0xd1489140a38146) (w 0x1bb61d486ec8183 0x1072060c16b0181 0x3e2c4ba81fd03de 0x2c842358b8483df)) (q (w 0x265639c878283fb 0xa7a0ebc1d70545 0x17e24ccc36f05ea 0x3ddc60345f98b6a) (w 0x113c4c089f0933b 0x124c26347078e0e 0x56c60a469f8d3e 0x23ac08c8ee106aa))))))) (q (q (q (q (q (q (w 0xbfc19d839f07b6 0x1a7c2028f591222 0x3fa34fc2e513f6 0x3fe1e888ff04e6) (w 0x12242e6816d16f1 0x101446f44898a6e 0x1ddc2448bf891ff 0x122626285570cde)) (q (w 0x3c5cd850d200d 0x1ec043819b080e 0x19bc55589a28337 0x101e249837f0c46) (w 0x14362ac89cd0d39 0x248234ec787108d 0x120c28647778056 0x22640f88517086e))) (q (q (w 0x147430d85a30cd6 0x19ac2eb8e848a1b 0x27ec1e084c68a2f 0x156c26343c18b52) (w 0x90406085bd117e 0x40e08184050b66 0x4161548105098d 0x10ec0a886930d19)) (q (w 0x1ef45d0811f02f2 0x1d2c1a28343056e 0x225c2a0809506ea 0x101408281031642) (w 0x22ac45b88ac82f3 0xe0221dc5b30482 0xd245ce454181fe 0xd5459a841c8ab7)))) (q (q (q (w 0x17c43d0839f0b53 0xfac0c985bd8d12 0x15643388d088327 0x3c02683050a22) (w 0x9e4191879301c6 0x146410c85bc8a23 0x64c191829d0a22 0xb720c9c9850ee2)) (q (w 0x144612b80a50646 0x4244ad81931251 0xa640ce871904ae 0x1d543ef8173130a) (w 0xe0438986068327 0x1d543ef819302e6 0x166422f86d88327 0x1a5c82387b104ce))) (q (q (w 0x5cc3a7874d0d62 0x1c6412b86c2833b 0xd142ac8f7c8b7b 0x1ec043800e8c37) (w 0x299402680da80f7 0xc8c15382a505aa 0x16f44c240db811a 0x21f40ce819302e6)) (q (w 0x64e4b187550fbe 0x91c34483e31d59 0x1a3638c820507d6 0xf0c60e88f701bd) (w 0xfb407d83710ce2 0x1e5c007841d0912 0xa7416e8279073e 0x1dc434683230462))))) (q (q (q (q (w 0x1c640cd82050566 0x261412b87550fbe 0x256c4948cb902e6 0x1c6412b861b0d8e) (w 0x5cc4c287550fbe 0x64c4b1887d033a 0x3ee14c81a481bf 0x86448e88670cb1)) (q (w 0x42409e809d07fa 0x1ec00781a70022 0x4607d816f02d6 0x1a2459582f90139) (w 0x36c03d83eb0262 0x8644c281a50342 0x27418488a681b7 0x69c017813d054e))) (q (q (w 0x5bc0b5807b001e 0x46008821901b6 0x36e1f58b2b12a5 0x8c404e90e9128d) (w 0x44172879101b6 0x4617287910b86 0x1d543ef887d01be 0x36e12985c0813b)) (q (w 0x5cc38986390c0e 0xcf433388ac81bf 0x1d4c0a1870a81f7 0xd8a0c9c133079a) (w 0x634007819d84b2 0x4cc07d819302de 0x27419e80df0b86 0xa7204ec7550fbe)))) (q (q (q (w 0x24e206fc27900f2 0x251c46b81a78356 0x27604e825392b6 0x1d4a14cc1b712a5) (w 0x36a17cc27902ee 0x2346d240db87be 0x131c45e871b06c7 0x23bc4f985151a0a)) (q (w 0xac43b88c81191a 0xf0e1dc82b90566 0xf0c47782310d19 0xe8487489fb0ee2) (w 0xfb42108309083a 0x251c49c82b11222 0x5cc4c289290432 0x1d54008895b013a))) (q (q (w 0x3234183401190fa 0x25ac1d891070c02 0x24a44a382191272 0x2482008c95b0022) (w 0x187c1c0409d8e8a 0xf7e0b981928787 0x94c43e830d0022 0xee427189628023)) (q (w 0x94e30082192072 0xec4300827d0d05 0x63c0c680fa861b 0x3ee2a781930266) (w 0x15a41cf81090221 0x180421f8cb91daa 0xc6415788348223 0x3af45b082bb05c6)))))) (q (q (q (q (q (w 0x1d42b4418d8456 0x1804090828f0076 0x22640b98ab68077 0x107203ac5a7088a) (w 0x81411a83ed1112 0x5cc3a881a506e2 0x1ec2d3866b0baa 0x64e03a818f8f6a)) (q (w 0x1f143f98acf113d 0x64c4a9428f8ee2 0x2a920c9c0110006 0x10dc2f88f6d0a8a) (w 0x169c3e2844503f2 0x64c21e892d0cd6 0x64e00886790eaa 0x2f84477823520cd))) (q (q (w 0x254c3da807b0b4e 0x64e0c980110006 0xa3e008828f12d5 0xfb4384871917d5) (w 0x1dc42228525132e 0x1ea447943fd8f8a 0x64c14783fd11b6 0x18bc012428f8022)) (q (w 0x1ea404043fd8f8a 0x25ac29f838b07fa 0x1d5414785c911a2 0x2060c980110006) (w 0x93c40e889110e5 0x1de43bf8359058a 0x7c46b812114ba 0x24a40c980810762)))) (q (q (q (w 0x1f141e140819272 0x64e040801112d6 0x19d2147c08107bd 0xbe41c0854f073e) (w 0x29c05d84c6858b 0x3f24022c04501c6 0xb163be82c48177 0xe2e2a782f90da1)) (q (w 0x2114162811b11de 0x2060c98081051e 0x2040c9c00312a5 0x21ca008c9470022) (w 0x1fac3de888b0ec2 0xec4108841d07da 0x7e60f881f88103 0x2dd436d865f0951))) (q (q (w 0x58c10886d5173e 0xa3e7bb84650de6 0x101439a82ff2119 0x240a162c4931eb2) (w 0x28c4608eeb0c86 0x95408f874b054e 0x3c03d898506e2 0x23fc06081731f6e)) (q (w 0x44162895f080a 0x28c162893c8147 0x1ec83040a38022 0x304162c173001e) (w 0x2f84477823311fe 0x28e00880a311fa 0x1dc424983db0639 0x131a18ec4050f8e))))) (q (q (q (q (w 0x234c3e384930d3e 0x6ac46b43c392be 0x190c87288e487fb 0xff449e837f063a) (w 0x173429b80110786 0x235a18ec7550146 0x15044ad81a98352 0x28e18e80a30022)) (q (w 0x1fe218ec02b11b5 0x25407788f302b6 0xc74335802b080a 0x23ba18ec7cd0782) (w 0x150418e8be1012a 0x464a380110146 0x251c008887d0655 0x4f442c800e8023))) (q (q (w 0x16ac43d80a38262 0x256c00890e911de 0x341417e431d9252 0x320c0b08cd91fee) (w 0x61448e8015802a 0xe6c090822b0316 0xe6c00a43c191ae 0x62c0c28121123a)) (q (w 0xf0449440158242 0xf0e10880148783 0x123c1e0892511a6 0x143218ec31d0022) (w 0x4418e818f0f8a 0x17c418990a4831f 0x111428e862f082a 0x114c08483868627)))) (q (q (q (w 0x3c280808b04ea 0x9d646d8d4b200e 0x19ac13a848f0785 0xc740c783130b46) (w 0x63e4a389290022 0x9d637688650ef1 0x219440b824f0201 0x47415d8cf92312)) (q (w 0x20d418c8d3104ea 0x26e420e82e3055e 0x4061d8822b0576 0x256c4a9822f0559) (w 0xc6619586f1049f 0xab43f0860104f9 0x64c0c78318863b 0x150c4ff4319831e))) (q (q (w 0x280c4bb801d1536 0x151c247803d0ac6 0x248c492896b0c02 0xc64493843d06d6) (w 0xf60c780110eaa 0x18520c7c7190a21 0xf44a3431988a6 0x127c1398606807b)) (q (w 0x229450f8b9d06de 0x46a06dc33d01b6 0x36c4b5411b876e 0x150c3574387807a) (w 0xf06344868309ea 0xe1c4ad860100aa 0xcac4948963007a 0x105634e8f0a870f)))))))) (q (q (q (q (q (q (q (w 0x1dcc21787351a19 0xdbc139866b0a02 0xbd4153442f867a 0x22c2808381085e) (w 0xbe4803800f04b2 0x4412cc5a30cd6 0xf2a1c3c03d070e 0x96c1c0899904e6)) (q (w 0x1aa2217c33d0a02 0xe1c19544378ee2 0xd7c184906a8657 0x16ac27582a7040a) (w 0x24a437880110126 0x235c01e832b04b6 0x1a2427a863c86bf 0x23bc57e86030c82))) (q (q (w 0x24a44ad822b0716 0x164153438782f6 0x424211818b0612 0x96c1c0854f073e) (w 0x180457682c2854f 0xf41c3835e8587 0x4401e825886bf 0xe7c18e425986be)) (q (w 0xe0415388d311a2 0x1bc401e805501f6 0xb0a18ec2590656 0xe042a7839f0212) (w 0xc741b58925125a 0x9640c98259007a 0xb0e302830684b3 0x4207dc03d01f5)))) (q (q (q (w 0xa9a18ec03d085e 0x3ec467821d0a02 0xf4008831d11ce 0x35ea01ec2591242) (w 0x1f1c3b8849313f6 0x29c64287c081f7 0x96607180e5060a 0xc1412c86710f81)) (q (w 0xc942e3425981c6 0x123c02b803c854f 0x138429d40118022 0x2940728a6505ba) (w 0x5cc02581d6807b 0x11ac35a856b1642 0x4418ec8d7060b 0x13643a884968657))) (q (q (w 0x202435a85bd143e 0xd7e590846b170a 0x441af907d12d5 0xcae195892912b6) (w 0x16345f9805303ad 0x2c8435a846b170a 0xe2e1568952870f 0xcae008832b070d)) (q (w 0xc7423585b712d5 0x41d218ec01106be 0x24a2217c5a702e6 0x12260c9831d863a) (w 0x1a14127432b8656 0x93e18e832b0022 0xa941658a1f1101 0x2c8434280930f12))))) (q (q (q (q (w 0xdac496803b1196 0x1a1418e824f124a 0xee24480110656 0x136408f8255053d) (w 0x3c23589930e5e 0x23fc6288a8b0e9e 0x442028b21112e 0x28cc31d424f8076)) (q (w 0xdfc4dd833b0cde 0x9563e38385168a 0xb2e44b874f0dd5 0xdd416580530b19) (w 0x225c3a78b21080a 0x14e01d801108d6 0x1364045811f0549 0x264c23e872f001e))) (q (q (w 0xb2c545874f068a 0x1a142028b21112e 0x93c01d801100a6 0x14e08d88ee8077) (w 0xee01d85fb0021 0x7e633587c503f1 0x10ba01dc03b128d 0x289481a424f8cd6)) (q (w 0x1072165c2b10816 0x15e218ec42117fe 0xc741f783f31a16 0x32041dc8c8d10be) (w 0x3072195c2191272 0xdd41b887c10172 0xec195895a8173 0xe7c7f980348677)))) (q (q (q (w 0x18dc1f4844d0156 0x27f44f18fdd0846 0x352c60d8d3908e6 0xec40690070b2e) (w 0x5cc2d58a070ee2 0x23c1188258806b 0x107445e830907da 0x14641a5822d0846)) (q (w 0x19c434384c71466 0x5cc50380350c86 0xd601d87710b56 0x32b417e91891b31) (w 0x235c164839b193e 0x86487488ef006a 0xb2c05c40358076 0xd601a833a811f))) (q (q (w 0x256a055c7650f6d 0xd60488953006a 0xd410c830d12d5 0x112c477403592b6) (w 0x254c49480fb06fe 0x23a05cc0350122 0xbc0ee40fb8e96 0x17a416b8e6309d2)) (q (w 0x1b0404786c514f2 0x1a5c3a583430222 0x5cc06091230466 0x1a4449481a9080a) (w 0x2f844778755091e 0x2e44b5800512a6 0x20ec01d89630dea 0xa12017c95b006a)))))) (q (q (q (q (q (w 0x2d43e0837705fe 0x106c26688bc806b 0x8d41d88b950dc6 0x23bc49483ed143e) (w 0x155c5f08ba1006a 0x5cc4b587490ea2 0x19ac03a8f0b0baa 0x1d61e28938806b)) (q (w 0xb2446b896b0626 0x9d439386d6816b 0x182c56c874120f6 0x1de400f910706aa) (w 0x32b405a83b114ba 0x2d616488d70dea 0x10144ed815b01dd 0x2e6494883b051a))) (q (q (w 0x235c3358679016a 0x258c017803b006a 0xd40c9802e806b 0xd61188d50805f) (w 0x2d60b984050ba5 0x23bc1e78a330f41 0x131c13f8aa7107e 0x2bc175854513c6)) (q (w 0x16ac73e812516f2 0x2be0b9877108f2 0x2bc19582551251 0x25ac4ad802f0076) (w 0x24748c4831c815f 0x58403187e70fda 0x84c0c2818b02ba 0x84c2bd883b01df)))) (q (q (q (w 0xec05782c911ae 0x86418640af92b6 0x76a088c0af12b6 0x131c2f480ad1fba) (w 0x19bc1a183d70506 0x8cc4e48e9b0ce2 0x24a405a80c12246 0x23bc01781730222)) (q (w 0x2bc0d480af17c2 0x1d9c0fc40af92b6 0x131c5e886a0816b 0x25ac4208173140e) (w 0x2d433585a704f6 0x134a088c02f015e 0x84400f8a350af6 0x2e41d88779195a))) (q (q (w 0x25ac08882c911ae 0x2bc33c866b016a 0x20ea017c02f0076 0x256c37886f9045e) (w 0x254c0018005055a 0xdc2017c03b005e 0xcf402a8173141a 0x352c0a1800e815f)) (q (w 0x2d62d5887b200e 0x462205ccacb098d 0xf7422c4111876a 0x50e3e28436824b) (w 0x54c6ed83d1093d 0x10cc1d988ee8327 0x32341dc896b10be 0x154640833d04a6))))) (q (q (q (q (w 0x8c432088ee8353 0x24e405a80d90c86 0xc2c1f6841d0352 0x5cc05785331836) (w 0x1bd4017805512b6 0x256a057c03b12c6 0xb0414b40b5834e 0x55411680690156)) (q (w 0x235c494895b117a 0x2e74368871e80d3 0xa4413383770d7e 0x2ac84382c107da) (w 0xada055c33d1372 0x36650f90351322 0xf8412f87191575 0x25ac30083c082ab))) (q (q (w 0x25ac48a8068834f 0x256c321810b1a5e 0x98c04283188353 0x3640bb8b9d0da2) (w 0xc440aa82fd06f2 0x1a405583090616 0x24a402a833d193e 0x1dc401d895b11ae)) (q (w 0x2d40d4802f07c2 0x1544b186f511ae 0x1a601d802f1252 0x21649481a712b5) (w 0x152c01c82890d11 0x16ec0c586031bf2 0x1a457e88ef04ee 0x331c05a848f010a)))) (q (q (q (w 0x258c37a80af11ae 0x24a402a803b12b6 0x1a601785fb005e 0x1a447e83fd00ad) (w 0x2db2034c02f12b6 0x5841da8c69137a 0x331c37a861319f2 0x15ec087806f0312)) (q (w 0x108c0888420810b 0xc2464c8c1a8157 0x352c803800f0156 0x327c04289390b46) (w 0x154335814312d6 0x21620a88d712c6 0x25ac0d880b10889 0x23bc2bd811b1272))) (q (q (w 0x105446b808515fa 0x1a401d85fb00aa 0xa340c94085805e 0xbc19e80851252) (w 0x1a6034866b0cf2 0x1f140e88bc110ed 0x1bd42fd8962810b 0xbc0348953000a)) (q (w 0x1743f3402f8076 0x176530884c8077 0x5dc5ce81bf0e3d 0xbc4a34069867a) (w 0x2ae0b98532805f 0x1e143c1860b10c9 0x1e141638780815f 0x2d61d48caa8163))))))) (q (q (q (q (w 0x62206cc2e300b9 0x43443491890076 0x4468a488688077 0x62c0c2806310d1) (w 0x3c13386be8237 0x94413180e70522 0xe7c8a48365025e 0x39e084833d0846)) (q (w 0x27cc43289951991 0x50c25c82c28287 0x204c08d80e70822 0xa1c1f787eb1002) (w 0x3362073c3f30456 0x18e0c5818500c6 0x3ac0ff8653016d 0x2de0978cd90402))) (q (q (w 0x2dc67e81bd0791 0x4241b282491d5e 0x1ff4403833d00c6 0x2fd401d406385fa) (w 0xf541f680e70236 0xc2c177403b8432 0x39e1f7884c816f 0x2e5448d811101e1)) (q (w 0x29842c740eb862e 0x84c1438b31191a 0x84c0378b2701e3 0x46e52485be8223) (w 0x117c24a8ab91a29 0x55603590b68287 0x20e03c8083001d 0x391408584290b21)))) (q (q (q (w 0x12ba0c9c59d0aa2 0x7144fe800f00fe 0x1b7c2b687af1422 0x131c224859d0aa2) (w 0x2e7469a8018834f 0x157c0e0814b02d2 0x13f42cc414b8aa2 0x2d4446b41a988be)) (q (w 0x16840f541bd805e 0x222412b8c74837f 0x504102841d0e9e 0x68c0d283ed1096) (w 0x246f48047130a 0x5cc0df83df001a 0x235c01788b10b42 0x62004c1bd0216))) (q (q (w 0x17440b4814b0352 0x15442af86870d12 0x1fec446401991de 0x5840ae80650fda) (w 0x11e48e81850316 0x2254410872b04dd 0x126402f8c0714be 0x4240868ce7087e)) (q (w 0x640a186db008e 0x158401787a5191a 0x158447786350456 0x1df406d89631272) (w 0x24115887d005e 0x33 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123703179010133),(2,66527433515093),(3,38388006895683750760710169),(4,5172583966336389599706457907200024),(5,8117549285463603519621),(8,1148544363044741160),(9,2109568691251464584298080327868434),(10,25692330290720599659773977),(11,9334737114967692730421),(12,347130055760227849901591955502065328332840),(15,46733271146501),(16,139102516093015),(17,2040039),(18,77380661308244735986737297),(19,1013427027100016793),(21,16980385985),(23,17114497145),(24,16711688345),(25,1121514519010517044),(26,66498484090637877402304657),(29,292663606849066861636433268231534733918233),(30,37222440829417028666069541997725753480),(31,3800421132488487018521),(34,539804727765020336780639010951),(35,22065294523412635845861396),(37,8523364120095532040232),(38,13825794191),(39,14295834777),(40,140200685658164),(41,702630267051319321),(42,4362502177),(43,1581128),(45,14456672959355533238530143528209760260),(46,37782510860102123085201440),(48,1842040971433844782),(49,166616878775924377702783168342914738579218559504353841264841662480),(51,982955827027461095863823540265),(52,7932946711443818315804),(56,9371959417022582866041),(57,162184005533772),(58,900755662353670164),(60,79723788034088),(61,84122438541352),(63,110510113611816),(64,633902377326032487776386383897),(65,80274080735272),(66,9408979012007151345824),(67,84121834528808),(69,110510113595432),(70,84122371432488),(71,77078245408419439179186326),(72,16979255381),(73,110511187370024),(74,140202833617053),(75,7379346223155702169641),(76,136904298897601),(77,77077544378092645520654468),(78,7896161332229927927872),(79,9371648620262064889941),(81,65289927264451517574455336),(85,118210251923508),(87,37783433251350104408178732),(88,68727664771117),(89,9335047914476721348704),(90,68725651234869),(91,2535516621670294603471349908504601),(92,69823768099481484590203084),(93,557138910629564697202163515527),(95,140203236147375),(96,140200685805715),(97,563003285574320153),(98,9298113881833934168117),(99,27204041017111690512547879),(100,292758717542432797),(101,563017029201076269),(102,127558852419759),(103,139101174136884),(104,47830702170120),(105,137454457381011),(106,4462657519995044427008637865156681),(107,97926828689898649003040838),(108,309514328965979116909512458272),(109,1148557007629221928),(110,12751806599),(111,792723704102576168),(115,2535541383796364256848066237530144),(117,3837215525499373297681),(118,2398342471099999207430),(119,3578961113415241900052),(120,4612122907726168924164),(121,1153058409375506633),(122,1148557008301646037),(124,98417364869254),(125,77077507502623843809648790),(126,5192918373956085552022920720220375),(127,106115556081704),(128,4612122903328927842329),(129,1148541614333370521),(130,9445881510652964077758),(131,7748474770410060284051),(133,140202699579596),(136,4612122907726974361625),(137,69827377766485),(138,3579091728801565245449),(139,22065294554935084458418201),(141,9335034403127882792981),(143,106114751766568),(145,864774697848930337),(146,801735851965055028),(149,27203967239142594794635270),(150,25388807397082652425232390),(153,105563385126964),(155,104463873392772),(156,972894630990553235),(157,968391031362994228),(159,86321931657268),(161,549710365064190935480377016345),(162,990910679572750469),(163,117108257234996),(164,1013428127350202515),(166,117108525670452),(167,117107988668468),(168,702645114753835061),(169,1148536115432554548),(170,180754056774254434499455762441),(171,7822122130718134927413),(172,118211795820596),(175,314466089639638480371205775385),(178,4464440855001540362265),(179,9334953287748799856712),(188,633902377658524322439151132712),(190,1139537709519003701),(192,463918596079820825),(198,37782510824070576884359184),(199,9334899273145271853096),(200,563009333559205917),(201,1148557007630541001),(202,572025878998425653),(203,35737685065757),(204,2109610787862814789968349610188870),(205,69521167628601319081713704),(206,801722106458308648),(211,5111721883152211025526831077294120),(213,53332018798617),(214,37782510923160765480796201),(215,8214690355266556165292223898001429),(216,141304358772860),(217,631424683637776780089233711254),(218,123709488275657),(219,16979533911),(220,8523368657784918917252),(221,77379554481080116186423441),(222,1148539965199556632),(223,8486470664937690087577),(225,53332153114649),(226,9298167940976811319452),(227,1013428127350202503),(228,623991301004412292062035476521),(229,9371990951566763212966),(230,9150287705672744869909),(232,1148557008301678808),(233,4503227309700006360497964179464200),(235,1044926383082504232),(236,1148557009912053934),(241,65287787225962336526418065),(243,9298028290349525336116),(244,7969961830873352577159),(247,3800421137436625084476),(248,139103322218702),(249,1148557009912299708),(250,8302039254097997709509),(253,1121517267924459716),(254,15503769640),(257,1013427027905683604),(259,8486515701484524347494),(260,140204444491991),(263,117110941655092),(269,8043753310768690602117),(273,563003284634443793),(276,490925348289355796),(284,572014334193311791),(290,572025875709927444),(293,38388006927186405009727496),(295,1148541614467367065),(299,11611185192),(301,11073388584),(302,127007888285736),(303,11611185204),(304,8338811121961370976389),(306,774709854475821097),(312,47830433693704),(313,11745419304),(316,11208286248),(318,37782510959200007860224032),(320,140204713123892),(322,1035923583015108649),(323,68725987041312),(325,69826371133505),(327,38085627893845251989184537),(332,16980295801),(333,1135023664799686749),(334,792724804889280552),(335,1044931881714614312),(336,8560081978854546145320),(337,1044926384022028328),(338,1044931881714384936),(339,7121298999745717608488),(340,9445881510652964102334),(342,8322211925),(343,14499703821029274386472),(349,562985691106353184),(350,8523620417),(351,38388006927186405009727526),(354,64985666469539169132658728),(356,83568588398613),(358,1139537163924217958),(359,139648044269620),(360,631416522428970897253002395718),(361,986407079945412756),(363,8560307171478016008233),(365,68726724984883),(370,1139533865389334624),(371,572025879065714767),(372,468430990793498671),(376,38388006931717495716503634),(377,534855084593347406907766390920),(378,12819341489),(379,9298194951023394496617),(380,118206560108584),(381,1035946121661300777),(382,217707194990636),(384,3837161482853600772104),(385,1148557009912316124),(386,127008022667304),(387,309514329667076999896604573728),(391,972894628239057032),(397,572025878327337013),(399,97318524297256),(400,7121298999746925633681),(401,97318390079528),(402,106114751537192),(404,136904835670056),(405,7379134525381282275369),(406,4685941425714831745097),(407,1144019871287615632),(408,309514329740787404001386004512),(409,69825498521617),(411,1044931881714360360),(412,1013431976379195590),(414,1466420),(415,569520428118590073068315631753),(416,90170222338100),(419,3578997135614385790996),(420,117109934825524),(422,574474001996506921287833665669),(425,563017027993190445),(427,139104932864201),(429,3837251568588701106181),(430,140204444229672),(431,1148557008704299048),(432,1148524018120319016),(433,515036255462075349807538511912),(435,69521204589672051367919750),(436,76775054659769705311027350),(438,1148536116775346377),(445,9187455935386055524416),(446,4686036001855420047430),(447,140204712902849),(448,12616892456),(449,414377898989232148),(451,1148544912935419944),(452,69827377741871),(453,14362312789),(454,2039910),(455,563003285842657312),(456,27203708975707365537128454),(457,123709353599129),(458,1139547610023633044),(459,4464440867097980248089),(460,1139547610023633084),(462,123709353959577),(466,534855084593338399711531925639),(469,85768417288277),(473,1819489987679600669),(479,238715522013962260),(481,3136270787441479450649),(482,328798509677617172),(485,103915527053364),(486,105563183808564),(489,106115556941876),(490,562985690569449504),(492,4612122903328390979609),(498,468430991934496847),(499,562985690569318417),(501,109960827248721),(504,38388006922695450907066412),(506,571992889958408224),(510,83569393967177),(511,1013428677709635731),(512,139101173350421),(515,9445881522746920968385),(516,314456416978594864540265103366),(521,1153027619224346784),(523,1153061709118423233),(524,1139547610023649481),(527,1153060607593136285),(530,140750441652369),(531,1013430327178879111),(534,140204444491995),(536,4422080338314117699579800034803847),(538,563003285574426649),(540,972895731307413637),(541,1013427027099983912),(542,9150598488138068787264),(545,572025878663061551),(552,1148557008167469247),(555,66498963827611773672071321),(563,2535541389237046953946312593440800),(565,15638257704),(566,900773257626853401),(567,1013430327111753878),(570,77077323035185856701276317),(576,8302007728900203028615),(577,9445881502405955821775),(579,4706091024657542326584349107257384),(581,77077507516134644235378822),(582,314474553411846042813725007916),(584,1139547610493493461),(585,140204712779969),(589,4686036001855554265096),(590,1144053407936053374),(591,103366039478324),(593,328791911534084101),(595,17531121683041232512786438),(597,1646785),(598,9335016377178527531072),(600,70125372288515545213739141),(605,562979093835128857),(606,68312168067065630916313141),(607,224306412503116),(609,8523620411),(616,68727664648261),(617,490931946432856068),(618,1013428127953821748),(620,1148542163887702188),(623,9408843900169972523205),(627,8301994186211859808392),(631,12953575476),(633,436896997912944672),(635,972894631258988692),(636,69827377619015),(637,38387896246746154290192452),(639,314469716712357828226470756396),(641,16711852233),(645,16712015912),(651,631418941572179510276503748808),(656,4058752127208572772435),(657,88253798679875045894193189),(659,3579060206353288601625),(660,7969952822571901812868),(661,1148524020469465248),(662,972894631258988697),(663,257522660999915512331294212105),(664,68010194893611054184792209),(666,1842001386330562566),(667,9408875425917187055816),(668,222852783929048800919285923860),(670,76473708738658527365038268),(671,3136275291041106698257),(673,68725181653069),(679,9932537896),(682,7969952790685863157800),(685,968391029819629620),(686,954848889419759649),(689,53332153114692),(691,127007083233413),(693,1044962122311327879),(701,328785314934104084),(702,563009333156831302),(703,900767758592319513),(706,69827377242135),(707,7268562140733347536921),(709,436900846203641888),(710,631419546256495281921452195974),(713,9445872504552818409685),(714,9408960992660772241561),(724,5534315989077550432276),(735,9335011883480209981461),(738,11007066164),(747,9408852906269715611783),(748,85770296336469),(749,88859885128367218314510359),(750,8560194570494497988648),(751,1121520016971981000),(752,35738289020960),(753,9445602264933595496623),(754,562979093835259945),(755,8523364146484884848772),(756,122608030015634),(757,968391028141760564),(758,1139508573870653492),(759,97868145918004),(764,136903493492776),(765,1892404),(771,139100905914420),(774,972895727750684807),(775,7379089489385478135833),(777,2693517401725474119684),(779,88859885128365020432375848),(780,47834460299289),(782,123709890871453),(784,77077101647232625978974365),(785,139103053717710),(789,563000534513254429),(793,103364227547188),(799,563003283292266516),(802,972861642084778116),(811,572025876515299353),(812,35738289086493),(822,576949579511410225524986028182),(825,702645111263821911),(827,9261238420729274294334),(829,97866468073524),(832,563009333223759925),(834,128108608430120),(837,37480131907821365780660252),(839,4665489063924366819391797042790548),(840,1117020816129196073),(842,139101174267956),(843,15235268758),(845,12617678900),(849,117107988676660),(851,5192928284427907756267380466221109),(853,12751790132),(854,70126220946838673564442760),(857,47832312815641),(859,105562780213273),(860,633901773859652265782103515293),(861,562985691710398481),(870,65289410570969868984828037),(871,1148554809748234456),(874,51682885550105),(877,3837386676580475330592),(878,7969700589106730508421),(879,968391031362986036),(880,707149264204210309),(882,14610114072242869862441),(885,1044962122311188520),(886,68723436593172),(887,47834460495901),(893,990910129816936500),(895,4686022491058282971183),(896,572010484829167648),(897,8523395679382079217814),(898,864775246732394560),(899,75263749797780328735481897),(902,515041393064767318654222139432),(903,117110606078004),(906,1639378990081204277),(907,10268745780),(921,1144041313375207625),(923,139098758258740),(931,68010268698601747129802897),(937,11141300276),(939,122060220711059),(940,17181909032),(943,140754200305865),(946,123155503390753),(950,563017579560869933),(951,136904298406014),(955,1139534415010627648),(956,563009331411722260),(957,7084410015748688412725),(963,109411675840564),(965,5756068781163868618805),(966,9298167925029462253616),(967,3394583758416736583686),(970,1139529467276009619),(972,2109608310471246862759391677431824),(973,572010483352510493),(974,9445881521099935301838),(980,35737684910105),(983,972894630654926900),(985,1148557008368713780),(988,118211795787927),(1001,117108995465268),(1004,25692072027291420736094233),(1008,436900846740611104),(1009,106113073324053),(1010,8117540287063797243956),(1011,218254266122244),(1012,106114818875444),(1013,213859374194732),(1014,222652312633348),(1015,8302025744948517314766),(1016,69825498677313),(1018,314462462050491363246976794649),(1019,136899466346592),(1023,127558852403350),(1025,3252501),(1026,563003285574262813),(1028,140203303690415),(1029,391835709717291015),(1031,14942425702990713929806),(1032,15053106160834894725164),(1034,65289927318514504312086568),(1035,3252517),(1036,8486515704233505497222),(1039,963853893275656326),(1041,3252519),(1042,8486403099393105141824),(1043,2576123542325094163804502534725672),(1044,574473699433001609407595872390),(1045,572013783632502857),(1046,963874784063692852),(1047,222105241501740),(1048,224854020571180),(1049,15973802024),(1051,68010194880092550667444249),(1052,4464472393944773500953),(1053,589888),(1054,1139534415213011094),(1056,1040455223410811033),(1057,391848905266143257),(1060,127006345101462),(1061,109413353537668),(1062,309514329076704617347842146336),(1063,47830702170132),(1064,3318085),(1066,123314270987379752888311884),(1069,1013398437112578076),(1070,116004785676310),(1071,222657145061452),(1072,16711876648),(1073,217709342736460),(1074,490934144717930540),(1076,2398360480549699772420),(1077,1040401339219894312),(1078,69825498619933),(1079,5903647236803349586055),(1080,74959156763273936035790868),(1081,13429792702688546693164),(1082,562985691106394148),(1084,12953239604),(1086,126457259958377),(1087,968361891083747464),(1089,4612122917074501115933),(1090,51133398310982),(1091,532374670304826594233221390417),(1092,1134992872366907445),(1094,18135842856281024290144260),(1101,9371900862525006946376),(1102,118209245290548),(1103,140202833862860),(1104,628941248031092350388593606804),(1105,13422362688),(1106,140199679328406),(1111,563017030140936269),(1112,8486470664937689784454),(1116,563003285574385741),(1123,68010268680586249578455185),(1124,68010268680581851062206621),(1135,118210251776040),(1136,8302007727800893161605),(1144,544992185599828009),(1148,7969714099905612619816),(1149,117111478452310),(1150,12953264180),(1151,1148536115432579112),(1152,2109578588423922127133101053329414),(1154,7969961801733878521988),(1155,7969961801733878522006),(1156,7969952819826344042629),(1157,8117540287063797244057),(1158,117106310848599),(1159,1013427027301343385),(1161,1148541614467752086),(1163,136903627317288),(1164,67707778903647234107318293),(1181,136903627808808),(1207,1040449724912705576),(1210,463922444504809545),(1212,1121515068766494772),(1213,7969961830872345886852),(1214,69827377741886),(1215,1139528917520556189),(1217,69825297276990),(1218,140199276494888),(1219,391853301903335431),(1220,53332152991769),(1221,8117540287060240441492),(1222,117108256440360),(1223,9408812373322977894598),(1228,8560140528398481260584),(1229,66498963579883003948712076),(1230,14647178713120658104329),(1231,117108525670534),(1232,77380587629354832205881492),(1234,50583374045204),(1236,69827377725500),(1237,1013428127551529110),(1238,7969952822025367298181),(1241,1148557009912430812),(1247,4095636601008770613294),(1248,436871705521209361),(1252,127006546428054),(1253,977365238222078024),(1255,139101174472756),(1256,1463717709329129476),(1260,328798508603850769),(1263,16712015944),(1268,1148557008301686972),(1271,131407076245671),(1272,9187469457737461080260),(1273,3320765255823988736044),(1277,1153061707776221399),(1278,968384434159108228),(1280,11946606655),(1281,53332153114644),(1282,8302007728900605714580),(1288,121510330744989),(1289,70125667499474967975755911),(1291,7969952819276588228755),(1292,12013584516),(1295,17114325164),(1297,563003283292266521),(1299,118210989629524),(1302,69825498669118),(1304,1135034664614502596),(1305,139103053660317),(1310,9371905340287721914396),(1313,10268893316),(1316,119861063303365),(1317,563017030140600349),(1321,463918595878494233),(1325,7969714102104837128325),(1326,4612100396326712680473),(1327,1769943792292634630),(1328,563003284903239712),(1329,436884899660726280),(1330,7637744768020833730696),(1331,9187478466036428349572),(1332,69823350833177),(1333,69823350833184),(1334,69827377872919),(1336,900803498021822473),(1339,3320792278522472734724),(1347,572010484829143110),(1348,69825498578969),(1350,1139538264241840292),(1360,69827377856604),(1363,436895898602479645),(1369,47830903496712),(1370,436896997510029337),(1377,1153027620096827559),(1379,4503227309700006360497964783501337),(1380,69825498677280),(1381,8523409190731657134287),(1383,1153060609606656157),(1384,4095636594410358423596),(1388,490941842641748012),(1397,97926828689894800309157892),(1398,68725651431484),(1400,141304358969468),(1401,141303955308668),(1403,382843355278901268),(1410,1139548159443697837),(1414,69825297104947),(1416,83019436843078),(1417,47830903496724),(1418,139102583955577),(1419,184665178854596613),(1420,136903762026582),(1421,382841706011574301),(1422,69823350931488),(1424,15503515688),(1426,1013430327178879126),(1431,563000534983155732),(1432,328785314934104086),(1433,900742467610157078),(1440,136904768659657),(1445,136904768675993),(1448,122060220833945),(1449,1040455223679312073),(1450,53332488675393),(1452,7084252354570109820981),(1456,562985691106377760),(1458,562985690770677785),(1463,140754200232137),(1464,16711753881),(1465,16711950537),(1466,4058752127208035762198),(1469,140754200305879),(1473,139650863194285),(1476,12953575596),(1478,1139534415213011077),(1480,136904298913985),(1482,35738288988177),(1485,118761685827731),(1486,14429642884),(1487,6107619353),(1490,137998776655966),(1492,106115557081245),(1493,13356122247),(1496,38387490413869084560539692),(1497,3837386689776091471910),(1506,139104932864213),(1513,972865490711134341),(1519,463922444504735766),(1522,140200686010534),(1524,1013431976379195542),(1526,1035937873579024425),(1527,126457259827241),(1528,117661166788679),(1530,238713322386694149),(1533,69824827531289),(1537,117108257235078),(1541,572010484829118496),(1545,16040476847),(1549,79169199677481),(1553,69827377684545),(1555,69822587381744580758257809),(1558,136904298922177),(1559,6494006103054195196039),(1562,9335065929974743187604),(1566,69823350874141),(1569,69827377872958),(1570,109959283810345),(1571,572010485164662857),(1575,14647106647829904506884),(1576,14429765779),(1577,222657480679500),(1578,84122774159492),(1581,105561639804953),(1583,1013431426824708302),(1584,69825498677273),(1596,121502545199136),(1597,572010485097168925),(1598,1121518367771648213),(1601,46731391868947),(1603,436884902144081945),(1606,53331616145440),(1612,8301940153461960220805),(1613,27203708975718360653381641),(1615,1787975784061992985),(1618,76171477229694629965070496),(1623,69827176046639),(1629,1040453574143418569),(1632,16845881510),(1635,382828510462550021),(1637,1148548761762906278),(1642,77078245336349749439611014),(1646,69825297129531),(1648,1044962122311213191),(1650,130857387614409),(1651,990910129817288852),(1652,5192928265382676990855906528378902),(1657,572025876515348512),(1658,25389360799404313821626372),(1660,68723839295520),(1661,35735805788168),(1662,468396903785209861),(1663,1040449725718405270),(1664,122604070346814),(1667,69826370871355),(1669,1819489987478298665),(1670,1148548762098712766),(1673,972895731106521223),(1677,9335115471767049961629),(1683,1824027674583752780),(1684,1121517267924459668),(1689,563003286043754525),(1692,981902929958609095),(1696,9335178522162772680869),(1703,69827377872990),(1706,3837359659931050475552),(1719,140754200223897),(1720,11140587543),(1721,77380587521267341637361870),(1723,139104932864215),(1726,139104932864153),(1731,436891499951816733),(1741,972895730300928153),(1750,38388007003775089955758153),(1751,1153060607122374684),(1754,1144000075715584033),(1760,972895731307823254),(1761,864776896872185889),(1769,232759931426677612220204130308),(1771,120960709206217),(1772,16711868617),(1773,1153061707239014572),(1780,972895731307823239),(1781,563003285842878496),(1784,990910679573217413),(1787,436878302859436054),(1792,8117540287063193264261),(1802,9335178530960543547549),(1805,1139548159443837116),(1806,544758906216522944908151144581),(1810,972895731106570390),(1813,972894631594926228),(1818,999917878962176135),(1826,1139528917520589001),(1827,9335025395928627650713),(1828,1139528917520195737),(1834,1013427027636887700),(1837,69823350931481),(1854,1040449724912705683),(1855,436884902144081949),(1859,53330676531260),(1868,752158319288533062),(1871,1148557009039925468),(1886,4612122903329531928601),(1887,65289853509024612403519621),(1888,139654017433777),(1891,2535603286540910613948541442342918),(1899,123709689569481),(1903,1139532205316579349),(1904,29139004497942),(1906,572025878662783005),(1907,563017029805056045),(1909,53332622778385),(1912,1013431976379072665),(1922,106114818867350),(1924,68723839320093),(1928,69824827367449),(1930,53327991848980),(1941,572025879535558743),(1958,1130524467044843668),(1960,9445746396616225054880),(1968,1139534415213011092),(1976,140754200207513),(1979,463918595274121235),(1981,4058752127208505663561),(1983,54432000286740),(1986,118207768879236),(1989,463918595878494230),(1992,563017029335531597),(2001,85771571437601),(2002,77077544414117043620905126),(2003,109957673000977),(2020,123709689569425),(2024,53332622811168),(2029,136903760969752),(2034,1144037465621504206),(2035,69825498456124),(2048,563003286044024861),(2058,67103352950413652806238343),(2063,572004986935435337),(2065,47833118089236),(2068,64987179116064012466552977),(2080,963883583378350217),(2083,118209446723737),(2097,7896134315035445108887),(2099,972895727750684808),(2102,707149264137011332),(2114,864788446912544809),(2115,436884902143983641),(2117,391853304118059033),(2123,69827377856572),(2124,572025878662881333),(2134,68723436593188),(2138,3837359658831538552840),(2141,3837283095438514528281),(2145,68726724976693),(2149,105007723020320),(2151,1819524072808636460),(2174,88255421988844984502124548),(2179,68725584339004),(2182,88859885123832280323784710),(2189,13429792677399779303468),(2244,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x376a040c2bb0101 0x20419e814d0bde 0xa1c646888311de 0x643ef893912d6) (w 0x24115802f0eaa 0x62c29780468033 0x36c4b189390236 0x19bc338802f0aa2)) (q (w 0x8ac43e86430d0e 0x5342c483cc8103 0x40040c688ef0fca 0x3e9c2f8808112d6) (w 0x6432186870d06 0x2401785510456 0xbca004c92912b6 0x16742a881730126))) (q (q (w 0x375c50888ee8033 0x235c040c96b1446 0x1f7c4fd81a70032 0x240c9836d0eaa) (w 0x9f2004c95b005e 0x661db90010c12 0x74c67a814306b5 0x15442af81890316)) (q (w 0xcf40ce40db805e 0x52e351811b973a 0xcf407f849f02a5 0x22f446388ee82d3) (w 0x24a449c89d91dc2 0x1414489815b037a 0x166c2a885170672 0x175c0a58009005e)))) (q (q (q (w 0x154400489130b36 0x3ec1b8414b805e 0x6245308c9a81f7 0x84c0868287191a) (w 0x6f44ad896b1e2a 0x101407d815b06fe 0x23fc24589390296 0x52c0b4814b005e)) (q (w 0x6d402b80088297 0x52e0a5848f005e 0x286200cc2250031 0x2e742cc8377090a) (w 0xd7c0a5418d9642 0x9740c6419d92d6 0x33e415d805c831b 0x1e341158ebd05c6))) (q (q (w 0x52c65d89291272 0x1df40178b51037a 0x63202ec19d12b6 0x52c2a8805d080a) (w 0x9745ce405d805e 0xbc0a5805d1226 0x3c0a7811a80bb 0x2c8417c8c510ea6)) (q (w 0xbc0a5805d0237 0x27f450b8d3880bb 0xdb42ce89090c42 0xaac56c90c28297) (w 0x21a40aa8188831b 0x11c15d811d021a 0xec45b0841d05c6 0x50c2c38ce682ab))))) (q (q (q (q (w 0x15ec56381091dbe 0x235c1bf89290456 0x2d442a8896b1272 0x67602e8c45005e) (w 0x64e017819312d5 0x64e0c9819d12b5 0x17449c811111ad 0x6760c9802f16a2)) (q (w 0x52c46b8a2311dd 0x15440ce859d0b22 0x256c0c9802f16a2 0x24dc01d8c868297) (w 0x2d44466855f17da 0x17b450f82d08327 0x624084814302b6 0x154358857b158e))) (q (q (w 0x25ac49489630f66 0x154446b806f0bf6 0x1be419e802f16a2 0x50e0a5893900ba) (w 0xdfc0f3833d0ab5 0x52c01787a50286 0x167471a813a8287 0xbc2a881430277)) (q (w 0x2c5c06d41438296 0x1bc10980f10002 0x4ea06dc05d0df2 0xfcc030413b8aa2) (w 0x217c68584230842 0xa1c67c8c8d097e 0x232c02a819d94c2 0xbc0a58b5100ba)))) (q (q (q (w 0xd240a941a78286 0x52c19e81a702a7 0x52c0a180db005e 0xc2c0318d0a81b7) (w 0x64c01d839f210e 0x642af8cf901d6 0x24dc02a83d517da 0x287c5a888cd0bf6)) (q (w 0x64472814d024a 0xee017805d067a 0x36c01d8153123d 0xbc0a1813b067a) (w 0x45a01dc95b0296 0x2b2c4704063876e 0x3ae351843881b7 0x10fc0c381090ae1))) (q (q (w 0x15440de839700de 0x244c0ad859b00ba 0xec017833908be 0x166c2a880da80bb) (w 0x116c68684bc81b7 0x145c287841d07da 0xce41d8821101b6 0x175c4898175001e)) (q (w 0x2d44466859b0aa2 0x6d407a805d127a 0x238206dc02f0076 0x1f34202848b0552) (w 0x175c4898175001e 0x3aa07ac59b0aa2 0x17407a891f01b6 0x166c2eb8175001e)))))) (q (q (q (q (q (w 0x154401d81b51226 0x1f1c203403b805e 0x6fc590837480bb 0xd7c00440db82e6) (w 0xec335802f00ba 0x3d65248ce681d7 0x6e2075c0eb12d5 0x5cc590855518a2)) (q (w 0x154446b80090b42 0x45e01d866b005e 0x4ee508899f01e9 0x45c20280db11ad) (w 0x213206dc48f005e 0x3a1c1f983ef0576 0x132410989290762 0x3ac338866f098e))) (q (q (w 0x23ba08bc03b01b6 0xec338866f0276 0x288c08b88ff005e 0x19ac4ad80db01d6) (w 0x8440aa40db8076 0x16840a38e2a81d7 0x46c00441178aa2 0xbc01d80db0cd6)) (q (w 0x2406d81688013 0xebc2fb85388013 0x39242b788ef0212 0x25ac494851b0be2) (w 0x190c2a886870d06 0x19c433784c70992 0x36e01785a10076 0x8344968e4911c5)))) (q (q (q (w 0x36e01780db0432 0x238a08dc19d1251 0x46c10c820d0a5a 0x131c01785a101b6) (w 0x2401d86710cde 0xe7c2728e1481b7 0x184c47787710b7e 0x2fd408c896b1252)) (q (w 0x48a09dc02f0af6 0x46c09d41238456 0x154406d88d70246 0x19c433784c7005e) (w 0x3d206dc0090076 0x46c084896b0c62 0x45c46b81230af6 0x19bc263802f01b6))) (q (q (w 0x36e004803b0ce2 0x36c017805d12d5 0x17c422b88ee80bb 0xbc3418d3311ae) (w 0xec338866f0c86 0x2844485405d80ba 0x168401d86710aa2 0x17410688ef005e)) (q (w 0x17c407a405d91ae 0xbc2bd86830212 0xec33786710c86 0x174109800900ba) (w 0x24e401d866b12b6 0x1761d88b588013 0x235c017804f0011 0x3d610c8dc281b7))))) (q (q (q (q (w 0x1a8c4fe81c50749 0x38ac3d7856d029a 0x167436f8e450892 0x391404080da822f) (w 0xec338866f098e 0x22040c009005e 0xbc2a88081022e 0x19c433784c70cd6)) (q (w 0xec335895b0076 0x24a415e896c8013 0xb545c4403b8012 0xc9438682a701ca) (w 0x195477588bd011a 0x8cc4b5896d07b6 0x2b6201dc0090076 0x1d8c6238aa11dce))) (q (q (w 0x29844a3896d0c02 0xee2e780090076 0x20603d8d410539 0x23ba04fc09f1299) (w 0x251c06dc96d10da 0x235c01d81178012 0xee33c84c50a76 0x46e004865512d9)) (q (w 0x15640b68131020d 0x29415b80a1001e 0x11407180e5017a 0x8c415e8929064a) (w 0x1a1c28c83eb011a 0x235c004896d0236 0x286004896c808b 0xec2638045022d)))) (q (q (q (w 0x6ac4a3403b9272 0xee49c803b008b 0xc9405ec2bd1251 0x234053823101ca) (w 0x46c343851907d6 0xec00488d712da 0xee08b8939008a 0x21fa022c79b11cd)) (q (w 0x29e04686e120da 0x237c1b883450589 0x9e405388ba81c7 0xdc00740a79642) (w 0x424098813d0f1e 0x45e10c803a820f 0x32940538c510101 0xae408f83d71762))) (q (q (w 0x1d5410b89291712 0x17fc2f985f10cf2 0x1eac3b587ad174a 0x8140b980e307da) (w 0x28408b803b0cfa 0x24a404688868103 0x41c32a867f07d6 0x45c04080a1188e)) (q (w 0x63c459408191ae 0x226c1eb893d042e 0x8140b980e31712 0x86448f8009119a) (w 0xec10980810076 0x2e241ed8b048103 0x2e944a582191242 0x5cc2f8867d12fa))))))) (q (q (q (q (q (q (w 0x14641b140a787da 0x195410b867f116a 0x8644908b89023e 0x8140b980e3014e) (w 0x2044a6803b119e 0x20601d82130012 0x1954053c0091b69 0x2802071c03b0102)) (q (w 0x15940ab8983068a 0x21fc07281090052 0xc9446b8173011a 0x14641028fa301ea) (w 0x29c07183ab0cfe 0xec109803b0102 0xa601d80810aba 0x10ac0528c2f0509))) (q (q (w 0x1a5c78283730806 0xaf4050403b8e9e 0x9240848af68103 0x117431b8a8d006a) (w 0x1b8401d82d7087e 0xf6c0b98231084a 0xec19988bc8077 0xa4348892907fa)) (q (w 0x24e404080a10eaa 0xee050811312d6 0xe9c22086ff13e5 0x15a47bf873b0a92) (w 0xefc5538c470706 0x23bc4b18603024e 0xa401d893912da 0xb84149403b8012)))) (q (q (q (w 0x92402c8ad1052e 0xb7453287ad188e 0x2941f685f11466 0xae438c8b05064e) (w 0x8cc4e48c27174a 0x3bac49488bd07b6 0x1b2c32a832b0986 0x20601483fd02e6)) (q (w 0xec040811312d5 0x36a01dc9390142 0x3a01dc03b0012 0x111c27d408185f6) (w 0x223c1268ad910a2 0xaac8618715215a 0x29e2fa86050ec6 0x14f4047871d0215))) (q (q (w 0x1dc41ba8b2103b2 0x26141f189850562 0x2bcc3ad84510b12 0x17c433c89690606) (w 0x23e4b6840f0c02 0x36e3b88acf0215 0x25aa071c3030f86 0xa2a047c601011e)) (q (w 0x3f9c1d683a11762 0x25a4011896301cb 0x23e04785ff0be6 0x3d632887230f59) (w 0x41e2388a5f10ad 0x36a047c08f128d 0x31f43be896d15e6 0x25a449d808e81b7))))) (q (q (q (q (w 0x1a9c38e877a811f 0xc0c0f987c30216 0x27a08bc0231366 0x17c42078117008a) (w 0x11604789690756 0x1e2c0a88dd706cd 0x34a46f88917013f 0x8c02285510b3e)) (q (w 0x1162f8808f12d2 0x137a047c46b0d85 0x167c011811b8a6e 0x42640fd8c7d12da) (w 0x112408587da823f 0x7ec08f832901e6 0x103c33c85f118fa 0x18044a340f392d6))) (q (q (w 0x1144b480f3023f 0x392022c04512d6 0x39a072c5ff0be6 0x39e75e83f30456) (w 0x24fa079c06f14c5 0x8c84c80f30236 0x7ec69481090b3e 0xf6407340f398fa)) (q (w 0x18144b480f31262 0x1162f880450c02 0x1160228601144d 0x42c84c8a3d11b9) (w 0x31f40fd8d2908aa 0x18244b48045128e 0x1a1a022c5f10c02 0xfdc07a8a2d0d16)))) (q (q (q (w 0x40a2073c6550456 0x16b448340f38462 0x42e1c6896881eb 0x36e06d80e31299) (w 0x70472480e711ad 0x251c2f8896b01b6 0x25b43cd88ee81b7 0x25ac2f8840f022e)) (q (w 0x42c4b4804501b6 0x39e0b980f481b7 0x6ca071c0e312d9 0x2dc40b985950ea2) (w 0x38c4b540f58b5a 0x180c47780e50be2 0x42c4b4804501b6 0x34a46f8809e808b))) (q (q (w 0x27e01185510b3e 0x1e7206dc66903e9 0x19ac352848301fa 0x256a071c7c9085a) (w 0x14fc49c40e5808a 0x16940dd88bd0832 0x35dc07240fd8f9e 0x8c00682fa8217)) (q (w 0xec472d88d6822f 0x169401180e28237 0x25ac2f8811b12da 0x39a071c0e50216) (w 0x39607280e3046a 0x251c63e80db03f5 0x17644b540db92b6 0x25aa073c95b1afa)))))) (q (q (q (q (q (w 0x39c06d410b9afa 0x1142f880e501c6 0x2e345ce883c808b 0x116022896881b7) (w 0x1262071c23f11f1 0x1ae2072c06f0dee 0x7ec04f89290fa2 0x3302073c0450be2)) (q (w 0x107c201879f1586 0x46e3e888ef07b6 0x46a091c4030bc5 0x24a42f889470c06) (w 0xada073c04501ce 0x1d2c3ba87190246 0x46e3e8879f0f46 0x258a073c0e712b5))) (q (q (w 0x37a422f883b01ca 0x267c0fd843f0046 0x27c2cf85f11a52 0x218402288d70be2) (w 0x47c4b5409f8b3e 0x78407b81e481cb 0x95c01e80a50106 0x8dc19282a71712)) (q (w 0x27c072895a807b 0xa145f2408381ce 0x1efc0bb874b1826 0x1f2c01180fb082e) (w 0x27bc3dd409f880a 0x2961b883750e96 0x19c405285890eb5 0x1f2c0118405013e)))) (q (q (q (w 0x118c2348390813f 0x20e041896881cf 0x3de33286690fdd 0x11fc0078ec1066d) (w 0x1bac2b58c510dd2 0x3ee23586b51642 0x24a40418b9112d1 0xc44944083808a)) (q (w 0x116022808312d2 0x1e042a4844115b1 0x131a041c5650ad2 0x47e2d189ab164a) (w 0x3892091c4790699 0x4d403d41279f0a 0x68c07c829c826b 0x366c03d832f090a))) (q (q (w 0x93c628837506e6 0x3e60b98b2101c6 0x6940d0813100f5 0x1a3c2ac81e28263) (w 0x50e2d384808277 0x256c0228c6111ad 0x52e4b689690b4a 0x54613582390529)) (q (w 0xb240a9c2130af5 0x167c4a388d71272 0x55e3e1875882ab 0x3120b4c14b12d2) (w 0x25a42cf816906ba 0x29741bd40c58296 0x250c0ab895f06ba 0x1142bb80c511a6))))) (q (q (q (q (w 0x52c4b485a50b3e 0x55e090857a818b 0x55a0b4c9470426 0x250c04f837b0eca) (w 0x3140aa88d3126a 0x15dc2cf85a50296 0x21844b4409f92d2 0x117c24c40c5813e)) (q (w 0x15c421f8a49131e 0x25b429b81530212 0x1bc0118bef18c2 0x31446b81690aa2) (w 0x24e404f8969008a 0x52e52e8928818b 0x2e3431380f714cd 0x54e2a8895b186a))) (q (q (w 0x3de3348c5f01ed 0x2e4402e89a912d9 0x177c07b8c7d0c52 0x1140a9896b12b6) (w 0x27e4b480c5013e 0x54e09083af0705 0x54c477862f01f9 0x256c4a38b911252)) (q (w 0x25a402280c5013e 0x251c5c8814a81fb 0x1144ad80fd12d6 0x235c04f8969018a) (w 0x824062895a813f 0x24a204fc969013e 0x25b44ad80310fe2 0x35f418d896a818b)))) (q (q (q (w 0x1144b68929018a 0x3d44b4809f0062 0x25a46ec8969013e 0x27e247883a808b) (w 0x1ba41588731090d 0x1ad42358b210396 0xbf43308066818b 0x11d426e8f4c81fb)) (q (w 0x1ad4047414b882e 0x15ea047c2490e22 0x20ac28f84bf0a6a 0x13cc32689870d0e) (w 0x1bdc5d941538456 0x55e0b5807a82ab 0x78a0b4c2650d91 0x13140058a4307fe))) (q (q (w 0x50448785b3046a 0x235c08c8b128017 0xc43cd892882d7 0x1140b5895282db) (w 0x5ac10f88d682d7 0x25a20b5c95b11de 0x256c477896d02da 0x2c44052416b82d6)) (q (w 0x8c20284930c9e 0x24a2052c7c312a6 0x235c5f880a51086 0x254c0b5802312c6) (w 0x296477804512d2 0x1f0c0528f71128d 0x1144a9809102d6 0x254a048c95b12d2)))))))) (q (q (q (q (q (q (q (w 0x288c46b40a5808a 0x24a20b5c09112d6 0x5ac018896b100a 0x23bc0488969014a) (w 0x13c46d409192b6 0x17e43cd894c82d7 0x5b604f8969055a 0xebc0b6815f12d9)) (q (w 0x13c46b415f813e 0x57e156815f128e 0x2bc44a385b516dd 0x2444b4815f055a) (w 0x2dc446b415f814a 0x57c04889691446 0x1d62048c95b11de 0x21820afc9690faa))) (q (q (w 0x63e4b4816d8b62 0x57c0c786191241 0x1bc138415f814a 0x24c20d3c1190327) (w 0x69e04c81a70c1e 0x57c0d38193123d 0x2444b48119014a 0x24a401888d6814b)) (q (w 0x29605289690063 0x15ec377816d128d 0x46410e89531272 0x2940488969008a) (w 0x8fc046830e82bf 0x42e0858968811b 0x42c33c8c230fed 0x2940af895311ae)))) (q (q (q (w 0x2960488969008a 0x2444b4835712d5 0x27c052410b814a 0x57e3e4875e813f) (w 0x57c0b6cc2312d9 0x294085809f12a6 0x23bc0488969008a 0xf6c31a811a8123)) (q (w 0x244494896b128e 0x1144b48953055a 0x27c43a68a30813f 0x2962da844f096e) (w 0x16d4085ce010e0d 0x5160a285288237 0x160a0afc16b1279 0x2bcc3ac416b8c9a))) (q (q (w 0x17e45f8816302d6 0xab44a3802312c6 0x25a4022895312b6 0x54c08d893882d7) (w 0x25ac31a802312c6 0x2cca08dc2ad128e 0x61408489a10b6a 0x25ac31a811b15e6)) (q (w 0x254c04882ad128e 0x27c115804512d2 0x254c0b1816b12b6 0x13c49c409f808a) (w 0x391c0a081448237 0x18d404f88d71fb6 0xab4048896b128e 0x27e022896912a6))))) (q (q (q (q (w 0x164c0ea8f511ae5 0x16c43e7862f0732 0x251c4b583950922 0x1144a982ad013e) (w 0x3a04fc09112d2 0x284203fc08b00fe 0x294259882908ee 0x8c227813900fe)) (q (w 0x254a03fc5b50652 0x2622045c0450c9e 0x25a4011896317e2 0x1fc4ad804512a6) (w 0x1df40488969008a 0x11b44a9407f813e 0x31e408540a5808a 0x20ec115808b0b6a))) (q (q (w 0x1fc4ad80a5091e 0x262a03fc09112d2 0x86432786830be2 0x1144ad803112a6) (w 0x25a47ed88d70282 0x1fe048855f00fe 0x264494408b831e 0x9435b8ab28133)) (q (w 0x5b431485b10f92 0x235a012c40f00de 0x26404580250726 0x24403f809f1272) (w 0x96022895312d2 0x16c419486cf02d9 0x94085848f1076 0x1fc2d8862912a6)))) (q (q (q (w 0x27c0488969008a 0xc409089a4804b 0x251c022895312d2 0x27c3be895b01ca) (w 0x3945aa407f804a 0x256c03f804512a6 0x1fe012809f0efa 0x24a45fd809512d9)) (q (w 0x254c01289471846 0x24404f807f008a 0x1d7c0c089388117 0x1fc045896d0f92) (w 0x8c4b18025128e 0x8e022895312d2 0x254c0118c230061 0x1dbc4b4809f008a))) (q (q (w 0x25a403f802311ae 0x960218aea8047 0x5c326886b12c9 0xfac54440438046) (w 0x3b943eb88ef084a 0x11601187550efa 0x11402180fb12a5 0x10e24789631252)) (q (w 0x10a03fc0fb0189 0x326a021c96d057a 0x37dc63d818b02ba 0xf2045c119043e) (w 0x23ba01ec63507b6 0x146c1f5803d0116 0x254c0148a890a3e 0x24a4022832d12d6)))))) (q (q (q (q (q (w 0xaf401186f3091e 0x1fa01ec04312da 0xf44ad4043891e 0xec4a3403d91ae) (w 0x104083403b8046 0x339c21f83971aaa 0x15ec59881091dbe 0x1be40db89530076)) (q (w 0x25ac109848f0046 0xd1a020c03d0222 0xc0417e40458232 0x130c3d383fb0da6) (w 0x1f9c3248769145a 0x10fc1cb846901ce 0x42d4084810d19ce 0x1be40378bf50af6))) (q (q (w 0xec31a82130046 0x8c37c81b712a6 0x11602288ef091e 0x25b4022811112d5) (w 0xa4a01ec03d0082 0xd4442887ed004a 0x1be405a8785105e 0xf44ad40258046)) (q (w 0x13cc293403d91ae 0xf4004895314c2 0x5c109802312d6 0x8c01e800912a6) (w 0x11616689648083 0x2622045c90d12a5 0xf4004895308ca 0x294a01ec0230082)))) (q (q (q (w 0x33a45ef40418e86 0x153453b409188ca 0x256a04fc4a31f16 0x370201ec8d7007a) (w 0x1e405d40a588be 0x2941cb4079884e 0x23b2052c575087e 0x29431486250172)) (q (w 0x2e62cd855108de 0x281205dc7771295 0x1f340bc40c58b36 0x218c627849881cb) (w 0x274457540e794ee 0x1de4047835881f7 0x136419182a0811f 0x4104006809b0aa6))) (q (q (w 0x7f42c688090e5a 0x1ad412e846b1066 0xb6c1aa409b9642 0x3ee0bf80fa820f) (w 0x72c16f8211008d 0x24a435a846b1642 0x42e01180090056 0x15445c687950371)) (q (w 0x42c4b141118b36 0x251a085c03d12d6 0x4e608481211ec2 0x42e01e896b0216) (w 0x258c01180090085 0x10c32b89288087 0x8c004896d0216 0x42e2c281868087))))) (q (q (q (q (w 0x8c004896d0af6 0xac4b5814580de 0x251c06288ee82a7 0x31608481210232) (w 0x1ee42ba415382a6 0x251c2cd86290172 0x23bc1e281090242 0x10c0a989290f52)) (q (w 0x1fa021c023007a 0x251c4b1848f01ca 0x258a03fc0230006 0x6dc4b583b1011e) (w 0x316c4a9408f8046 0xf9c076805a8173 0x163445e8037044e 0xec435a846b0136))) (q (q (w 0x8c4a981b712d6 0x43405c896d1642 0x1fc494808f023a 0xc4a38963091e) (w 0x8c0218953007a 0xd3c1348ec6806f 0x19740b2829506a2 0x8c37c8389195e)) (q (w 0x1fe3b1810d00de 0x1c5426b81af111d 0x1be401280fd2186 0x43408e806f0046) (w 0x1be4125807f0ec6 0x1b52012c06f0046 0x2e7c3218dd308c2 0x101408284c90296)))) (q (q (q (w 0x18a4012896d0f9a 0x42408e811911de 0x251c4b186790326 0x8c0db896b0006) (w 0x948458928804b 0xf40218953006e 0xde085818a804b 0x3b84446872514d9)) (q (w 0x86c5ce4043877a 0x1e4298881906ce 0x123203cc59b0c52 0x2bc88390970c16) (w 0x20a03fc763165e 0x25f41f886630c16 0x1fc1cf82a707da 0x10c4778079128e))) (q (q (w 0x1ac45e8243064a 0x91401b805f00ca 0x1d8c365848f0dda 0x244b6802b12d6) (w 0x11a01bc0c50046 0x4e41088a690472 0x24a4004896d0de6 0x9401e8953006e)) (q (w 0x3ac4b540438046 0x254c01b89290086 0x310a01bc025007a 0x9145d889f305d2) (w 0x1bcc173882b06fa 0x10e01186ed08ca 0x25402084bb11dd 0x10601181b712d6))))))) (q (q (q (q (q (q (w 0x218c08e899d01cd 0xb9c415837d0086 0x8c7bb84650de6 0x10414789288087) (w 0xc4b5804312da 0x9401e8037036e 0x4e41e240378046 0x6dc01589531252)) (q (w 0xae01b8023007a 0x61c0a2816312a5 0x266a020c96b00de 0x5dc0ba802d1032) (w 0x166c0528575173a 0x8ec08480230d96 0x251c08c88ef0c52 0x27a016c0410242))) (q (q (w 0x20e41f284cb01f6 0xb44a98bf1007e 0x123c0208121023a 0x184a016c0230de6) (w 0x24a41d883c5023a 0xdc015896b005a 0x9646b803d004a 0xae4b9800912a9)) (q (w 0xb649780091245 0xde4a7800912c1 0x193c10981150311 0x41a01ec1631312) (w 0x217a020c3bb0452 0x361c63d8d270b16 0xd147824043844a 0x20ac413404782ea)))) (q (q (q (w 0x1d8c0658a8680bf 0x1be405380b480cb 0x16142c1406b8046 0x1ac1988ad109f2) (w 0x14221864d1e56 0x20ba03cc0230df2 0x1be4002844300d6 0x5444f9406b8046)) (q (w 0xdf43cc818d00da 0x217c03580230df2 0x1441582e706fa 0x1ae23280230df2) (w 0x219406b857d10a9 0x214c2328023000a 0x147c45c407f9062 0x23e01186f900fe))) (q (q (w 0x664096826d1765 0x2d485686050c12 0x8c37c80050dda 0x1b43cc409588ca) (w 0xdf4035824b00ca 0x1be4002882b05ce 0x62a035c4650046 0x250a01cc1850072)) (q (w 0x44449a406d8176 0x249a04dc8e51262 0x9441d409f80ae 0x1ab402c8cfa814b) (w 0x1a1409c8b531dae 0x24e44b5895312b6 0x29401282bd12c6 0x2e60508952814f))))) (q (q (q (q (w 0x251a053c023014e 0x31649c80bb836a 0x8c053801712d5 0x1140be8952802f) (w 0x32e0128056814f 0xaf42af80250135 0xe4204409b8f52 0x48401cc2111906)) (q (w 0x247c04d893101af 0x258c00b80250196 0x114c25885668137 0x14242898757001e) (w 0x339437e873319c2 0x11e401180090d6a 0x1fd204dc9630136 0x28401140cb8422))) (q (q (w 0x2404d896c81cb 0x146475f409b8046 0x257c4e08a891182 0x6d42ce815b173a) (w 0x15dc015847919fe 0x15c49640e78046 0x48401c809b004a 0x259401580e71296)) (q (w 0x942bb809b127a 0x8c05380170046 0xaf4052401792d6 0x25fc00a894c8057) (w 0xac49f87a911ea 0x8ac01180250012 0x2c540114015814a 0x26e017849c8073)))) (q (q (q (w 0x8c00a802b0072 0x26b46898080802b 0x3ba01cc5510b3a 0x23d401c894d0242) (w 0x1b2c004893f0f52 0x2c5404d40398046 0x5401580230072 0x5600b8025014a)) (q (w 0x256a015c9191269 0xf0c0128015018a 0x8c14c80251076 0x23ac4d680808073) (w 0x1ea42ce85511a26 0x20636589351286 0x20405d80db1261 0x20641d80d71076))) (q (q (w 0x254a053c1671265 0xe441d80811e22 0xe60128017002a 0x24fc4b081b51299) (w 0x1dec35340818012 0x1a9444f820303aa 0x1f1404282d91dae 0x255c74f89e903a2)) (q (w 0x29c01080b30b5e 0x8c040809b05ca 0x157c017896c8103 0x20ec20780390102) (w 0x5c3658025002a 0x20da00ac96b0046 0x2449f40178c52 0x2447440399266)))))) (q (q (q (q (q (w 0xbc4a6408191ea 0x5408080a4810b 0x192c1f286868137 0x2ce3b68ee6814f) (w 0x84467c82bb00b5 0x408c086811d0762 0x21202dc015014a 0x2ee01c80811caa)) (q (w 0x31605286570029 0x16c01180250176 0x2ee08c81210212 0x9405d802b129d) (w 0x254a015c05b0136 0x21a420e40bb836a 0xec40c28041003e 0x2ec017894d0422))) (q (q (w 0xac0628039006e 0x9404d80a500b6 0x2e200fc0150046 0x23ba015c023018a) (w 0x214359883b002e 0x9449c80230006 0x2da00bc0c50056 0x256c3c6822b0622)) (q (w 0x7c00a877d081e 0x9441d80170056 0x3b04152401591ae 0x24cc1ce8093005e) (w 0x7f4182850f12b6 0x540118b211066 0x18340259066802f 0x290c0438a5a803f)))) (q (q (q (w 0x3e2012c0150262 0x7a015c0150b4e 0x542d3802b0482 0x123c83187fe803f) (w 0x7f400b81cb0e62 0x11ac00a8b211066 0x5e4a887a50d6a 0x255c017804f070d)) (q (w 0x540118951002e 0x5e4ad8963003e 0x143c82080cd0549 0x2c8441981fd0396) (w 0x7e1c386b508d6 0x5400b8577009e 0x68409a81a48057 0x3b042ee4041802a))) (q (q (w 0x2c84419850f003e 0xbc235801503fa 0x15dc01580230097 0x148c43a402b802e) (w 0x205c44588730e7a 0x1aec15d91890fd6 0x16cc04688bb042a 0x15dc10380450762)) (q (w 0x5c015801512b6 0x10ec493405b8046 0x256c015820700b6 0x5401180170aee) (w 0x54182801e802f 0x119a00fc015009e 0xa2015c2190c9e 0x7c025405b92de))))) (q (q (q (q (w 0x5c00f805b0046 0x7e00a80230d96 0x5418781570081 0x2d8406c841c8097) (w 0x24dc10c8cf90576 0x16e1d8801f002e 0xae49483b10055 0x2bb415d861100fd)) (q (w 0x7bc1058cf905c6 0x1fe1d881970cb2 0x7bc32f872b0a41 0x208444986170762) (w 0x81415d86db055e 0x542d984650096 0xac4ad887d1272 0x8c00f892900b6))) (q (q (w 0x221427980728057 0x2d5410c86171fa2 0x242043c4650c9e 0x46240d888230bb6) (w 0x7bc18a83ed0e7e 0x23cc44481970cb2 0x23402588c1046a 0x1194043895b0b66)) (q (w 0x1144968973127a 0x7c00a802b05ee 0x5402780230042 0x21e00f89628057) (w 0x1cfc3908e991995 0x2f7c7c58b750c86 0x10140ad893908ca 0x116c130408d810e)))) (q (q (q (w 0x3c04689850d2e 0x3042028c0300f6 0xac4b6801506c2 0x13c00f802310fa) (w 0xae01180b9002a 0x16e00f805b124d 0x8c6d682bd123d 0xb9c0398616811b)) (q (w 0x19841be89a90bfa 0x17448f885b08ca 0x542d9804b046a 0x308c412404b9846) (w 0x16c046895b0096 0x13c0158023003e 0x36b402b404b802a 0x10ec4ad8023010e))) (q (q (w 0x25ac00a802b0096 0xae4a980230042 0x25b2025c54705e1 0x8c00f802b0022) (w 0x16e08989448023 0x8c490804b0139 0x7c02d90990c9a 0x10f2025c0110056)) (q (w 0x1d54025895b1846 0x12e008802b0046 0x25aa02ec6f30659 0x8c0258073836e) (w 0x7c02d80168097 0x17a00bc0110056 0x1bcc232837d05ce 0x15c01180170022))))))))) (q (q (q (q (q (q (q (q (w 0x17402b40178096 0x5c02282ad00da 0xac008804b081e 0x464a98023003e) (w 0x68a00bc04f127d 0x5cc2d580930146 0x5400888ef0057 0x11461e8928808b)) (q (w 0xc7c35e80de808b 0x15b40a0840d048e 0x3f9432281d70686 0x38940cd82791756) (w 0x6fc5a88dc10aaa 0x16842a880411162 0x2400f86790052 0x4400a81730046))) (q (q (w 0x9411a895a8083 0x12e0228041002a 0x5402585a712b5 0x11600880450082) (w 0x5cc00f833f00f5 0x23ba025c011002a 0x114494805b987a 0x81408485a8808b)) (q (w 0x540b990670346 0x8d4012405f8022 0xac02080370b4e 0x442bb80150046) (w 0x25342d0805e804b 0xcd41a28b1b00f6 0x8c0088009002a 0x169c071402b875e)))) (q (q (q (w 0x39fc11080371186 0xac1b883ed083a 0xb40128081075e 0x8c0048577008a) (w 0x96008801502e6 0x22c2015c48f00ae 0x8c0158029102a 0x94008801f002a)) (q (w 0x24c025401f92b6 0x4400a824120ce 0x256a00fc01f004a 0x169c2d085ab0052) (w 0x4400a8023003e 0x7e60188a08023 0x9607280bd12b5 0x79405684ed02d1))) (q (q (w 0x4400a8235073e 0xfdc58640298c5a 0x1284252802906aa 0x232400786431736) (w 0x67c08f807d0d9a 0x9411a85a702e6 0xd42634029802a 0x5411a85a70a62)) (q (w 0xad42768d1a8057 0x40542f484c70566 0xac04b800d0286 0x18bc70e81e503be) (w 0xd4460d8296801b 0x85445e40358022 0x3cc01a8c1b0846 0x8d42d3819f00b2))))) (q (q (q (q (w 0x9400a81730022 0x210430e40298052 0x2e54460813b0056 0x5cc592801107ee) (w 0xe7c00a82350b4e 0x441cf800d0762 0x169c0b9819f164a 0x42006c015046a)) (q (w 0x34c007402b9836 0xac36e813b00ee 0x67c1fb86770836 0x540b982350b4e) (w 0x3940128029001a 0x8d42d38904801b 0x54006813d004a 0x8c2bb80b900b6))) (q (q (w 0x1f4622400d9252 0x9600880150046 0xa64ac82bd12cd 0xae25a850706d1) (w 0x1bc4004847b0b2e 0x9400a81710046 0xd60118011188a 0x2240078e7d0051)) (q (w 0x8c37a8009002a 0x48c2f340418022 0x8c37a8028808b 0xac38140298022) (w 0xd4020802908f2 0x1bc40118009002a 0x1bc40128a128053 0x940228962804b)))) (q (q (q (w 0x8c37a86f1023e 0xa400a81730022 0x8c622801502e6 0xe2012c00d0022) (w 0x942d589cb057a 0x3437c8577002a 0x3649480230022 0x2c9407b40258956)) (q (w 0x7a4712801e8053 0x5cc2d0855116a2 0x2400a86790076 0x256c012800d0046) (w 0x131c05480e0803f 0x314423f8327009a 0x3f245cd82fb008e 0x6943068097001e))) (q (q (w 0x9042d38b2517a6 0x340128011003e 0x94622801502e6 0x31a006c0230022) (w 0x19415f8ee70bea 0x1d8c008806b00f2 0x1d0c80f401f8886 0x225417e87290bca)) (q (w 0x353c1c4806b00ce 0x96008897d07f2 0x2543a185e5011d 0x254a015c15505da) (w 0x8c4868035801a 0x2e314800a8073 0x6b401dc11b0029 0xd44ad80390762)))))) (q (q (q (q (q (w 0x306c20d40418022 0x139c024837707da 0x290c007800b0ea2 0xb4c22d8a490ade) (w 0x504487862907fe 0x16cc01c83b10022 0x2e47780150082 0x11600a804f1145)) (q (w 0xd43278eeb1179 0x1934457801e8097 0x11200fc0350ec6 0x12e4ad800b0096) (w 0x2f7c4ba802b1ef5 0xd4008801502f6 0x56c42e84d88057 0x14ac6138321064e))) (q (q (w 0x1362028015006a 0x5bc3a58cd51f49 0xf1c42480bf04fe 0x1ad402683d71752) (w 0x25b44948963080a 0x8c4006801f0056 0x12c022864f002a 0x256c00580350072)) (q (w 0x7e4778015009e 0x5400f80271251 0x57a005c8ef0016 0x8400a817b0032) (w 0x20ec01180350016 0x9ac36c401992b6 0x24a200fc465011e 0x7c01a40278082)))) (q (q (q (w 0x21bc09b401f8022 0x1014363845b1486 0x22f44b686b5047a 0x3b94013801f12c6) (w 0x2d405980190446 0x644388863f0212 0x18ac1248a4b0e72 0xe400a895b0c12)) (q (w 0x198401240198016 0x136c340401f806a 0x314c0fb8611039e 0xc4468582fd00ce) (w 0x65c10583ef07e6 0xef401d807f1e12 0xe401a80110016 0x40c00f896c8017))) (q (q (w 0x6401c800b1252 0x144a3803b002a 0x3112005c023006a 0x44011800b009e) (w 0x44c4ab4015802a 0x1cc01140199282 0xbc00c801f806a 0x660068023002a)) (q (w 0x15344df81ed1815 0x1b9c22f8a870b06 0x1ad44be88af0e42 0x1d8c32684431e56) (w 0x1bd4378894d128a 0xbc008801f0016 0x9600c8023002a 0x4a42698aa112d9))))) (q (q (q (q (w 0x180450185630166 0x2c37c8019004a 0x8c00a802f0022 0x6540384019803e) (w 0x1be402b843d005e 0x644ad801f0eaa 0x8c37a800d002a 0xb3a005c00b0022)) (q (w 0x49c311400d82e6 0x16842a886fb0bd6 0x46045800b12d6 0x25e200ac00b1319) (w 0x25a400cc00b0b72 0x156c43c40118022 0xbe4351854e803f 0x8400888d10047))) (q (q (w 0x8a012c00b12d6 0x35c40c240238016 0x42402a8273083a 0x153c256839f0c0e) (w 0x9401186950702 0x2c4b5855f04b6 0x24e40058158804b 0x4600888d6804f)) (q (w 0x3241d990cf190d 0xae11583f50086 0x103c01587dd1b5d 0x2c33c80090eaa) (w 0x2c03488788057 0x87c200857a806b 0xac49489cf006a 0x8405c800b0abe)))) (q (q (q (w 0x94013801112d6 0x8406d895a8043 0x25ea010c08b12d6 0xcf40198025822e) (w 0xae0a78438804f 0x9a010c02112d1 0x2c01180210b3e 0x266413c86a2804f)) (q (w 0x96c19e83810a9e 0x84019c00b0a16 0x277c5a08938806b 0xe455a895a8073) (w 0x9c4a98011006a 0x464b58021178a 0x2c06784ef1059 0x9e06a89be8043))) (q (q (w 0x2fa2015c00b0055 0x42ea014c59b0052 0x2c456c84cf09a2 0xd637c87631542) (w 0x235a01cc00b1201 0x51c0064015802a 0x254c00488d70016 0xac5ce80288013)) (q (w 0x8640ce400d8b36 0x2c0a68e548053 0x433c40783068057 0x29c1c7841d002e) (w 0x154452839f07aa 0x1c3c49b8bed04be 0x1f4c38287171486 0x17ec2af88fd009e))))))) (q (q (q (q (q (q (w 0x5e0058011067a 0xee46286090ce5 0x5e00a801711ad 0x22bc2f885f5004d) (w 0x110c326805d1352 0x51c37c87631e56 0x9e005870f073e 0x25b4452813318a9)) (q (w 0x1f4c38b825f004e 0x2c19e801111fa 0x27cc447911a804f 0xf5436d8deb10be) (w 0x131c02a84f114c2 0x53427b82d31196 0x119437c8011041e 0x17ec00a802711aa))) (q (q (w 0x172c01d800b002e 0x256c00b848f004e 0x440048577002a 0x16cc1c981c88013) (w 0x2446b800b0efa 0x2c00a80110bf6 0x7436983968013 0x1be453680f119fa)) (q (w 0xd200acb310af6 0x1bc24d80070c8e 0x372003c00b0df2 0x9e414f82a305ea) (w 0x8e0118952802f 0x424011884f11dd 0x8e005854f029a 0x2c0a688fb1271)))) (q (q (q (w 0x44343698a6c804f 0x7400d8cfd072e 0x200c411812f0002 0x33cc0c482fd01d2) (w 0x1542bd83d507ea 0x52000c00b00de 0x249c26a89250426 0x442af80011246)) (q (w 0x8c10781c10bf6 0xda00ac00b004e 0x44107802d0052 0x240118027002a) (w 0x99c01c401b8016 0x255c50f837702c2 0x56c074801b09aa 0xb402a857b0312))) (q (q (w 0x83c0e0855f002a 0x1bc0a6833d024a 0x2c0048023004e 0x24e40ac8952802b) (w 0x4040401b8016 0x6005805500c6 0xcf4474801f11c5 0x21e4016401d8016)) (q (w 0x87c598800702b6 0x2492003c00b0c12 0x2c19e800d003e 0x400e800712a6) (w 0x442af80150036 0x42000c0090046 0x1e00480010186 0x1c49c802b12b5))))) (q (q (q (q (w 0x408c67c84a6800f 0x202c4778b650616 0x8c02a801107aa 0x24003883b0016) (w 0x401e80078002 0x1514529400d8012 0xfc314843f0ae6 0x83c0a68927124a)) (q (w 0x23ba008c00b0bf6 0x34008806f01a2 0x8c00080072116 0x1bd44b140018012) (w 0x17ec0118001000f 0x64b4800b0012 0xcc00040098a06 0x2c19e8024801b))) (q (q (w 0xcf41a4800d12a6 0x458c800b0002 0x24e455a88d68023 0x640048011001a) (w 0x15fc46b40158002 0x400680090032 0x2644ad40098022 0x600080150012)) (q (w 0xf2a004c00b0679 0x2c2e2400d8016 0x5600586068023 0x19ea00cc00b0c65) (w 0x2c34d401b8016 0x7e00586aa803b 0x1cda011c00b0e2d 0x2c87e40258016)))) (q (q (q (w 0xa60058280804f 0x13ba015c00b00a1 0x2c1e6402d8016 0xd600585fa8067) (w 0x1e1a01bc00b0ea5 0x2c3f440398016 0xf6005813e8077 0x96a01fc00b07a5)) (q (w 0x2c47e40418016 0x11600588788087 0x152009c00b0025 0x2c44e404b8016) (w 0x13e0058340809b 0x153a028c00b0701 0x2c09940558016 0x16e00582f880b3))) (q (q (w 0x2aa02ec00b01fd 0x441c27f400b8016 0x17e4088061212e 0x1eac26387611c35) (w 0x1860f886430cca 0x4a031cc99001d 0x13442a180830a96 0x1c8c02f860b1f22)) (q (w 0x1d8c621897d06a6 0x17e04289488027 0x19646c802f11b9 0x235a033c001128d) (w 0x19c1568953208e 0x244b5801504e6 0x432c1b8406980a2 0xe7c004818502b6)))))) (q (q (q (q (q (w 0x12c02a810900a2 0x13c007406980d2 0x235c027c0410046 0x19202dc05b00d7) (w 0x1bc43808017009e 0x1d54001800512b6 0x254c02880410002 0x142c00b806a809f)) (q (w 0x19c02d804f12d2 0x5e02580510082 0xdd4139800d00a5 0x6140ad841d07da) (w 0x1540848051073e 0x1a403380170096 0x5e21a895c801b 0x34028805d1251))) (q (q (w 0x6c5ce8032801b 0xaf44ad40418012 0x25a42bb80b9009f 0x1b4c095839680a3) (w 0x337401387230cb6 0x1fb4065881b1a0e 0x1bd41fb81610bc2 0x43c0378189198e)) (q (w 0x19c006804b0af6 0x3bc40a18060804f 0x212c1f6800f002a 0x8c0058059009a) (w 0x1d1a00ac40f0012 0xe8c32188ef0c5e 0x306c49c80cb19ba 0x29ac58e80270bc2)))) (q (q (q (w 0x5446b804b07ee 0x19c006803512c6 0x2844b4805112d6 0x212c778401592d2) (w 0x1a013c0090046 0x9a003c00d006a 0x2c02c83ed1a02 0x5240e3806280a3)) (q (w 0xc2426488cd1152 0x29ac1f88013172a 0xedc46288d507ee 0x33cc3b183d5015e) (w 0x12c033803507ea 0x34027800700a2 0xf543fa4007881e 0x12c033800719e6))) (q (q (w 0xedc0404007801a 0xcc1f6803d083a 0x103c0118a430016 0x4e2bb80070096) (w 0x327c67c86e50841 0x4c03283d50fb2 0x12c0068001000e 0x1e4b48067002a)) (q (w 0x131484285070861 0x165c02482470982 0x19b401b83691706 0x2c0268039001e) (w 0x2d2c52180250b5a 0xa446b80410046 0x3408b80350012 0x3d43ed8d6e8017))))) (q (q (q (q (w 0x1c207800b11ae 0x24e4084857a8017 0x3764025840f0082 0x2e006800b000e) (w 0x13401386990cd9 0xd400480231486 0x235c6ec80748027 0x16945bd875d0026)) (q (w 0x104084800d022e 0x1e003800b081e 0xd44b388f112e1 0x2e000805f001a) (w 0x256c32787e1128d 0x1c4a9804b0002 0x415689468027 0x17a00ac00712a6))) (q (q (w 0x1c4a980011846 0x8c00189688047 0x4c0038953002a 0x254c61182ac8007) (w 0x560008947000e 0xc00a876f11ad 0x2fc42c040138026 0x58c0e1895b16e6)) (q (w 0x1c4a985470026 0xd44b1800300ce 0xc02189288007 0xc494400791ae) (w 0x3c084801a8027 0x1bc0ad8177030e 0xec0238057008a 0x2b22007c00d0012)))) (q (q (q (w 0x3c49440158536 0x3e00389530006 0x24844a18ab500ad 0x6e00680030002) (w 0x1437a86f9013d 0xc00680350036 0x252400b838a800b 0x15dc0038001000a)) (q (w 0x2f7c02b4005801e 0xd4103866102c6 0x10f44b480010aee 0x40078577000a) (w 0x21c2002c0070006 0xac00c803f039a 0x151c017892b008a 0x17c007800b055a))) (q (q (w 0x5ec0018001000a 0x84c0c14005800e 0xc44ad87e300de 0x34000894700ae) (w 0x1140ad80430006 0x52003c0050026 0xc44ad877d0426 0x207c00e803f0006)) (q (w 0x25ac022802d003e 0x4c00280430042 0x6000800f0aee 0x104c1218a710525) (w 0x45b987d517de 0x10c40f80110492 0xdbc1428267008a 0x7c00680350012)))))))) (q (q (w 0x15dc0028013005a 0x376c4b64001801e 0x30b43ea84130d26 0xdbc1428001000e) (w 0x4c016803b003e 0x2401a800d000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h56 h58 h59 h64 h91 h92 h114 h120 h122 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u15 Z747 15) u143 143),Z1583,Z2341⟩,⟨⟨Z178,Z3765,Z178,Z178⟩,Z981,Z1809,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u65 Z447 65),Z4025,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1169 85),(R u37 Z1974 37),Z2681⟩,⟨Z576,(R u21 Z1456 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,Z791,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2362⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,Z1038,Z1848,Z2479⟩,⟨⟨Z475,Z4068,Z475,Z475⟩,Z1216,Z2026,Z2806⟩,⟨(R Z614 u92 92),Z1501,Z2253,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3601,(R u1 Z103 1),(R u1 Z103 1)⟩,Z822,Z1723,Z2381⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3916,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1081 21),(R u101 Z1889 101),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,(R u121 Z1271 121),(R Z2062 u120 120),(R u57 Z2927 57)⟩,⟨Z671,Z1521,Z2269,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z151,Z3663,Z151,Z151⟩,(R u114 Z928 114),Z1770,(R u15 Z2401 15)⟩,⟨⟨Z403,Z3944,Z403,Z403⟩,(R u21 Z1130 21),(R u101 Z1934 101),Z2630⟩,⟨⟨(R u15 Z517 15),Z4140,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1337 u92 92) u122 122),Z2135,Z3105⟩,⟨Z721,Z1545,(R u101 Z2310 101),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u15 Z779 15),(R u91 Z1592 91),Z2345⟩,⟨⟨Z182,Z3774,Z182,Z182⟩,Z990,(R Z1814 u97 97),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,Z1182,(R u101 Z1987 101),(R u114 Z2688 114)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1467 21),Z2203,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,Z795,Z1640,Z2368⟩,⟨⟨Z289,Z3895,Z289,Z289⟩,(R u21 Z1044 21),Z1858,Z2484⟩,⟨⟨Z479,(R (R Z4075 u56 56) u120 120),Z479,Z479⟩,Z1225,(R Z2034 u56 56),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u15 Z619 15),Z1507,Z2257,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,Z883,Z1749,(R u15 Z2386 15)⟩,⟨⟨Z364,Z3923,Z364,Z364⟩,(R Z1102 u150 150),Z1905,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z502,Z4121,Z502,Z502⟩,Z1288,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨Z684,Z1530,Z2273,Z3296⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,Z942,Z1775,Z2413⟩,⟨⟨(R u1 Z408 1),Z3951,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R Z2642 u123 123)⟩,⟨⟨(R u15 Z530 15),(R (R Z4162 u56 56) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u91 Z1379 91),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u15 Z727 15),Z1550,(R u101 Z2317 101),Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3475,Z35,Z35⟩,(R u15 Z783 15),Z1608,Z2349⟩,⟨⟨Z186,Z3817,Z186,Z186⟩,(R (R Z1011 u28 28) u148 148),Z1819,Z2467⟩,⟨⟨Z465,Z4040,Z465,Z465⟩,Z1193,(R u101 Z1997 101),Z2753⟩,⟨Z598,(R u85 Z1481 85),(R Z2217 u123 123),Z3193⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,Z814,Z1647,Z2372⟩,⟨⟨(R Z297 u69 69),Z3903,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1060 85),Z1867,Z2488⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,(R Z1233 u120 120),Z2046,Z2851⟩,⟨(R Z643 u5 5),Z1513,Z2261,Z3247⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z908 u17 17) u50 50),Z1753,Z2390⟩,⟨⟨(R Z377 u136 136),Z3930,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2610⟩,⟨⟨Z506,Z4126,Z506,Z506⟩,Z1305,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨Z698,Z1537,(R u37 Z2278 37),Z3303⟩⟩,⟨⟨⟨Z162,Z3696,Z162,Z162⟩,(R (R Z962 u17 17) u27 27),(R Z1791 u33 33),Z2425⟩,⟨⟨(R u1 Z421 1),Z3958,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1154 u151 151),Z1958,Z2647⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2167 u122 122),(R u121 Z3132 121)⟩,⟨(R u15 Z734 15),Z1557,Z2329,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3493,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u15 Z787 15),(R (R Z1627 u28 28) u160 160),Z2356⟩,⟨⟨Z191,Z3824,Z191,Z191⟩,Z1025,(R (R Z1842 u44 44) u164 164),Z2471⟩,⟨⟨Z471,Z4047,Z471,Z471⟩,(R Z1205 u56 56),Z2011,(R u114 Z2797 114)⟩,⟨Z606,(R u85 Z1490 85),(R Z2222 u123 123),Z3204⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3557,(R u1 Z90 1),(R u1 Z90 1)⟩,Z818,Z1656,Z2376⟩,⟨⟨Z332,Z3909,Z332,Z332⟩,Z1076,(R u37 Z1873 37),(R u114 Z2579 114)⟩,⟨⟨Z492,(R (R Z4110 u56 56) u120 120),Z492,Z492⟩,(R u57 Z1245 57),Z2055,(R u57 Z2923 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1517,Z2265,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,Z923,(R u114 Z1757 114),(R u15 Z2395 15)⟩,⟨⟨Z399,Z3937,Z399,Z399⟩,(R u85 Z1111 85),(R u37 Z1914 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z511,Z4134,Z511,Z511⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z715,Z1541,(R u37 Z2290 37),(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z173,Z3746,Z173,Z173⟩,(R u91 Z970 91),Z1799,Z2435⟩,⟨⟨(R u65 Z440 65),Z4019,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z2667⟩,⟨(R Z560 u79 79),Z1447,Z2181,(R u121 Z3144 121)⟩,⟨(R u15 Z741 15),(R u15 Z1569 15),Z2335,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u15 Z748 15) u143 143),(R u91 Z1584 91),Z2342⟩,⟨⟨Z179,Z3767,Z179,Z179⟩,(R u91 Z982 91),Z1810,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1170 85),(R Z1983 u167 167),Z2682⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1458 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,Z792,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2365⟩,⟨⟨Z285,Z3870,Z285,Z285⟩,(R Z1039 u92 92),Z1853,Z2480⟩,⟨⟨Z476,Z4069,Z476,Z476⟩,Z1219,Z2029,Z2823⟩,⟨(R Z615 u92 92),Z1503,Z2254,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,(R u1 Z104 1),(R u1 Z104 1)⟩,Z823,Z1727,Z2382⟩,⟨⟨Z353,Z3917,Z353,Z353⟩,(R u21 Z1082 21),(R u101 Z1891 101),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z499,Z4115,Z499,Z499⟩,(R u121 (R u91 Z1274 91) 121),(R Z2063 u120 120),(R u57 Z2928 57)⟩,⟨Z677,Z1524,Z2270,Z3291⟩⟩,⟨⟨⟨Z155,Z3665,Z155,Z155⟩,(R u114 Z929 114),Z1771,(R u15 Z2402 15)⟩,⟨⟨Z404,Z3946,Z404,Z404⟩,(R u21 Z1131 21),(R u101 Z1936 101),Z2636⟩,⟨⟨(R u15 Z519 15),(R (R Z4150 u56 56) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1338 u92 92) u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z722,Z1546,(R u101 Z2311 101),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u15 Z780 15),(R u91 Z1597 91),Z2346⟩,⟨⟨Z183,Z3810,Z183,Z183⟩,Z992,(R Z1815 u97 97),Z2464⟩,⟨⟨Z460,Z4035,Z460,Z460⟩,Z1187,(R u101 Z1988 101),(R u114 Z2689 114)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2205,Z3186⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,Z796,Z1641,Z2369⟩,⟨⟨Z291,Z3896,Z291,Z291⟩,(R u21 Z1046 21),Z1859,Z2485⟩,⟨⟨Z480,Z4076,Z480,Z480⟩,(R Z1230 u120 120),(R Z2035 u56 56),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u15 Z621 15),Z1510,Z2258,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,Z894,(R u114 Z1750 114),Z2387⟩,⟨⟨Z370,Z3925,Z370,Z370⟩,(R u85 Z1103 85),(R u37 Z1906 37),Z2594⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,Z1293,(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨Z689,Z1532,Z2274,Z3297⟩⟩,⟨⟨⟨Z159,Z3689,Z159,Z159⟩,Z943,Z1782,Z2414⟩,⟨⟨(R u1 Z411 1),Z3952,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R Z2644 u123 123)⟩,⟨⟨(R u91 Z541 91),(R (R Z4163 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1381 91),Z2152,(R u57 Z3118 57)⟩,⟨(R u15 Z729 15),Z1551,(R u101 Z2320 101),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u15 Z784 15),Z1609,Z2351⟩,⟨⟨Z187,Z3820,Z187,Z187⟩,(R (R Z1013 u28 28) u148 148),Z1822,Z2468⟩,⟨⟨Z466,Z4041,Z466,Z466⟩,Z1194,(R u101 Z1998 101),(R (R (R Z2774 u50 50) u53 53) u56 56)⟩,⟨Z600,(R u85 Z1482 85),(R Z2219 u123 123),Z3198⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R u65 Z71 65),(R u65 Z71 65)⟩,Z815,(R Z1653 u92 92),Z2373⟩,⟨⟨(R Z298 u69 69),Z3906,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),Z1868,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,(R Z1234 u120 120),Z2048,(R (R Z2853 u117 117) u120 120)⟩,⟨Z650,Z1514,Z2262,Z3251⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,Z920,(R u114 Z1754 114),(R u15 Z2391 15)⟩,⟨⟨(R Z379 u136 136),Z3931,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2613⟩,⟨⟨Z507,(R (R Z4129 u56 56) u120 120),Z507,Z507⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z700,Z1538,(R u37 Z2284 37),Z3306⟩⟩,⟨⟨⟨Z163,Z3742,Z163,Z163⟩,(R u91 Z967 91),Z1796,(R Z2430 u79 79)⟩,⟨⟨(R Z429 u137 137),Z3959,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1156 85),(R u37 Z1959 37),Z2655⟩,⟨⟨(R u91 Z548 91),Z4167,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨(R u15 Z735 15),(R u15 Z1561 15),Z2330,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,Z788,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2358⟩,⟨⟨Z192,Z3825,Z192,Z192⟩,Z1027,(R (R Z1843 u44 44) u164 164),Z2473⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,(R Z1206 u56 56),Z2016,(R u114 Z2798 114)⟩,⟨Z609,(R u85 Z1493 85),Z2250,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R u1 Z92 1),(R u1 Z92 1)⟩,Z819,(R Z1657 u92 92),Z2377⟩,⟨⟨Z333,Z3911,Z333,Z333⟩,(R u21 Z1077 21),(R u37 Z1875 37),(R u114 Z2580 114)⟩,⟨⟨Z495,Z4111,Z495,Z495⟩,(R (R Z1256 u17 17) u27 27),(R Z2058 u120 120),(R u57 Z2924 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1518,Z2266,(R Z3259 u123 123)⟩⟩,⟨⟨⟨Z146,Z3649,Z146,Z146⟩,(R u114 Z924 114),(R u114 Z1758 114),(R u15 Z2398 15)⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,(R u85 Z1112 85),(R u37 Z1915 37),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z512,(R (R Z4137 u56 56) u120 120),Z512,Z512⟩,Z1322,(R u121 Z2109 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z718,Z1542,(R u37 Z2296 37),(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z175,Z3747,Z175,Z175⟩,(R u91 Z971 91),Z1800,Z2437⟩,⟨⟨(R u65 Z441 65),Z4022,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u114 Z2675 114)⟩,⟨Z565,(R u21 Z1449 21),Z2188,(R Z3155 u117 117)⟩,⟨(R u15 Z742 15),(R u15 Z1573 15),Z2336,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R u1 Z9 1),(R u1 Z9 1)⟩,Z777,(R u91 Z1586 91),Z2343⟩,⟨⟨Z180,Z3769,Z180,Z180⟩,(R Z985 u81 81),Z1811,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u65 Z450 65),(R (R Z4030 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1171 85),(R u101 Z1985 101),Z2683⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2198,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,Z793,Z1634,Z2366⟩,⟨⟨Z287,Z3871,Z287,Z287⟩,(R Z1040 u92 92),Z1854,Z2482⟩,⟨⟨Z477,Z4070,Z477,Z477⟩,Z1220,(R Z2032 u56 56),Z2824⟩,⟨(R Z616 u92 92),Z1504,Z2255,Z3211⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3604,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z825 u79 79),(R (R Z1735 u33 33) u50 50),Z2383⟩,⟨⟨Z354,Z3918,Z354,Z354⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z500,Z4117,Z500,Z500⟩,(R u121 (R u91 Z1277 91) 121),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z678,Z1527,Z2271,Z3293⟩⟩,⟨⟨⟨Z156,Z3666,Z156,Z156⟩,(R Z930 u81 81),Z1773,Z2409⟩,⟨⟨Z405,Z3949,Z405,Z405⟩,(R u21 Z1132 21),(R u101 Z1937 101),Z2639⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,(R Z1339 u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z723,Z1547,(R u101 Z2313 101),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3449,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u15 Z781 15),(R Z1603 u79 79),Z2347⟩,⟨⟨Z184,Z3811,Z184,Z184⟩,Z1001,(R Z1817 u97 97),Z2465⟩,⟨⟨Z462,Z4038,Z462,Z462⟩,Z1188,(R u101 Z1995 101),Z2693⟩,⟨Z592,(R u85 Z1475 85),Z2211,Z3188⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,Z797,Z1642,Z2370⟩,⟨⟨Z293,Z3900,Z293,Z293⟩,(R u21 Z1050 21),Z1865,Z2486⟩,⟨⟨Z481,Z4077,Z481,Z481⟩,(R Z1231 u120 120),Z2042,Z2849⟩,⟨(R u15 Z622 15),Z1511,Z2259,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,Z897,Z1751,Z2388⟩,⟨⟨(R Z375 u136 136),Z3928,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1104 85),(R u37 Z1907 37),Z2600⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,Z1294,(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨(R Z692 u142 142),Z1533,Z2275,Z3300⟩⟩,⟨⟨⟨Z160,Z3690,Z160,Z160⟩,Z946,Z1785,Z2416⟩,⟨⟨(R u1 Z414 1),Z3954,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R Z2645 u123 123)⟩,⟨⟨Z542,(R (R Z4164 u56 56) u120 120),Z542,Z542⟩,(R u91 Z1384 91),(R Z2164 u122 122),(R u57 Z3124 57)⟩,⟨(R u15 Z730 15),Z1553,(R u101 Z2322 101),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u15 Z785 15),Z1614,Z2353⟩,⟨⟨Z189,Z3821,Z189,Z189⟩,(R (R Z1014 u28 28) u148 148),Z1825,Z2469⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,Z1196,(R u101 Z1999 101),(R (R (R Z2776 u50 50) u53 53) u56 56)⟩,⟨Z602,(R u85 Z1487 85),(R Z2220 u123 123),Z3199⟩⟩,⟨⟨⟨Z87,Z3546,Z87,Z87⟩,Z816,(R Z1654 u92 92),Z2374⟩,⟨⟨(R u15 Z308 15),Z3907,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1066 85),Z1869,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z489,Z4105,Z489,Z489⟩,Z1235,Z2050,(R (R Z2855 u117 117) u120 120)⟩,⟨Z651,Z1515,Z2263,Z3252⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,Z921,(R u114 Z1755 114),(R u15 Z2392 15)⟩,⟨⟨Z388,Z3933,Z388,Z388⟩,(R u85 Z1108 85),(R u37 Z1912 37),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z508,Z4131,Z508,Z508⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2100 121),Z3052⟩,⟨Z709,Z1539,(R u37 Z2285 37),Z3309⟩⟩,⟨⟨⟨Z164,Z3743,Z164,Z164⟩,Z968,Z1797,(R Z2432 u79 79)⟩,⟨⟨(R u65 Z434 65),Z3960,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),(R u37 Z1960 37),Z2656⟩,⟨(R u91 Z554 91),(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨(R u15 Z736 15),Z1562,Z2332,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,Z789,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2359⟩,⟨⟨Z193,Z3854,Z193,Z193⟩,(R Z1036 u92 92),(R (R Z1844 u44 44) u164 164),Z2474⟩,⟨⟨Z473,Z4049,Z473,Z473⟩,Z1213,Z2020,Z2799⟩,⟨(R Z612 u92 92),Z1496,Z2251,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,Z820,(R Z1658 u92 92),Z2378⟩,⟨⟨Z336,(R (R Z3914 u56 56) u120 120),Z336,Z336⟩,(R u21 Z1078 21),(R u37 Z1879 37),(R u114 Z2583 114)⟩,⟨⟨Z496,Z4112,Z496,Z496⟩,(R u121 (R u91 Z1265 91) 121),(R Z2060 u120 120),(R u57 Z2925 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1519,Z2267,(R Z3260 u123 123)⟩⟩,⟨⟨⟨Z149,Z3651,Z149,Z149⟩,(R u114 Z925 114),(R Z1760 u97 97),Z2399⟩,⟨⟨Z401,Z3939,Z401,Z401⟩,Z1128,(R u101 Z1932 101),Z2626⟩,⟨⟨(R u15 Z513 15),Z4138,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1331,(R Z2112 u97 97),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z719,Z1543,(R Z2299 u173 173),(R Z3315 u120 120)⟩⟩,⟨⟨⟨Z176,Z3749,Z176,Z176⟩,Z972,Z1801,Z2439⟩,⟨⟨(R u65 Z443 65),Z4023,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R u114 Z2676 114)⟩,⟨Z566,(R u21 Z1452 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u15 Z743 15),(R Z1575 u27 27),Z2339,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3418,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u15 Z778 15),Z1588,Z2344⟩,⟨⟨Z181,Z3773,Z181,Z181⟩,Z989,(R Z1813 u97 97),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z455,Z4032,Z455,Z455⟩,Z1180,(R u101 Z1986 101),(R u114 Z2687 114)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1464 21),Z2201,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,Z794,Z1635,Z2367⟩,⟨⟨Z288,Z3872,Z288,Z288⟩,(R Z1041 u92 92),Z1857,Z2483⟩,⟨⟨Z478,Z4072,Z478,Z478⟩,Z1222,Z2033,Z2825⟩,⟨(R Z617 u92 92),Z1506,Z2256,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3609,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z827 u79 79),(R (R Z1737 u33 33) u50 50),Z2385⟩,⟨⟨Z359,Z3922,Z359,Z359⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z501,(R (R Z4120 u56 56) u120 120),Z501,Z501⟩,(R u121 Z1280 121),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨Z683,Z1529,Z2272,Z3294⟩⟩,⟨⟨⟨Z157,Z3668,Z157,Z157⟩,Z936,Z1774,Z2411⟩,⟨⟨Z406,Z3950,Z406,Z406⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R Z2641 u123 123)⟩,⟨⟨(R u15 Z525 15),Z4153,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u15 Z725 15),Z1548,(R u101 Z2316 101),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3471,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u15 Z782 15),Z1606,Z2348⟩,⟨⟨Z185,Z3816,Z185,Z185⟩,(R (R Z1010 u28 28) u148 148),Z1818,Z2466⟩,⟨⟨Z463,Z4039,Z463,Z463⟩,Z1190,(R u101 Z1996 101),(R Z2698 u120 120)⟩,⟨Z595,(R u85 Z1478 85),Z2214,Z3192⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,Z803,Z1646,Z2371⟩,⟨⟨(R Z296 u69 69),Z3901,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1866,Z2487⟩,⟨⟨Z484,Z4078,Z484,Z484⟩,(R Z1232 u120 120),Z2044,Z2850⟩,⟨(R u15 Z634 15),Z1512,Z2260,Z3246⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z906 u17 17) u50 50),(R u114 Z1752 114),(R u15 Z2389 15)⟩,⟨⟨(R Z376 u136 136),Z3929,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1105 85),(R u37 Z1908 37),Z2606⟩,⟨⟨Z505,Z4124,Z505,Z505⟩,Z1296,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨(R Z695 u142 142),Z1536,Z2276,Z3302⟩⟩,⟨⟨⟨Z161,Z3694,Z161,Z161⟩,(R (R Z957 u17 17) u27 27),(R Z1788 u33 33),Z2420⟩,⟨⟨(R u1 Z420 1),(R (R Z3957 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1144 21),Z1957,(R Z2646 u123 123)⟩,⟨⟨(R u91 Z546 91),Z4165,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2166 u122 122),(R Z3129 u53 53)⟩,⟨(R u15 Z731 15),(R u15 Z1556 15),Z2325,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u15 Z786 15),Z1620,Z2354⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2470⟩,⟨⟨Z470,(R (R Z4046 u56 56) u120 120),Z470,Z470⟩,Z1199,(R u101 Z2000 101),(R u114 Z2796 114)⟩,⟨Z604,(R u85 Z1488 85),(R Z2221 u123 123),Z3200⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,Z817,(R Z1655 u92 92),Z2375⟩,⟨⟨(R Z323 u5 5),Z3908,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1870,(R u114 Z2574 114)⟩,⟨⟨Z491,Z4107,Z491,Z491⟩,(R u57 Z1242 57),Z2052,(R (R Z2856 u117 117) u120 120)⟩,⟨Z663,Z1516,Z2264,Z3257⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,(R u114 Z922 114),Z1756,Z2394⟩,⟨⟨Z391,(R (R Z3936 u56 56) u120 120),Z391,Z391⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z510,Z4132,Z510,Z510⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R (R Z3099 u122 122) u123 123)⟩,⟨Z710,Z1540,(R u37 Z2287 37),(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z172,Z3745,Z172,Z172⟩,Z969,Z1798,(R Z2434 u79 79)⟩,⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1158 85),(R u37 Z1961 37),Z2657⟩,⟨(R u91 Z558 91),(R (R u91 Z1393 91) u123 123),Z2170,(R u121 Z3143 121)⟩,⟨(R u15 Z740 15),(R u15 Z1563 15),Z2333,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3498,(R u1 Z45 1),(R u1 Z45 1)⟩,Z790,(R (R Z1630 u64 64) u160 160),Z2361⟩,⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1037 u92 92),Z1846,Z2478⟩,⟨⟨Z474,Z4067,Z474,Z474⟩,Z1214,Z2022,(R (R Z2803 u117 117) u120 120)⟩,⟨Z613,Z1500,Z2252,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3599,(R u1 Z102 1),(R u1 Z102 1)⟩,Z821,Z1712,Z2379⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3915,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1080 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2586 114)⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,(R u121 Z1268 121),(R Z2061 u120 120),(R u57 Z2926 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1520,Z2268,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z150,Z3661,Z150,Z150⟩,(R u114 Z927 114),Z1765,(R u15 Z2400 15)⟩,⟨⟨Z402,Z3943,Z402,Z402⟩,Z1129,(R u101 Z1933 101),Z2627⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,(R (R Z1336 u92 92) u122 122),Z2117,(R (R Z3103 u92 92) u123 123)⟩,⟨Z720,Z1544,(R u101 Z2304 101),(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z177,Z3756,Z177,Z177⟩,(R u91 Z980 91),Z1808,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z446 65),Z4024,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u114 Z2677 114)⟩,⟨Z567,(R u21 Z1455 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3168⟩,⟨(R (R u15 Z745 15) u143 143),(R u91 Z1580 91),Z2340,Z3390⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
