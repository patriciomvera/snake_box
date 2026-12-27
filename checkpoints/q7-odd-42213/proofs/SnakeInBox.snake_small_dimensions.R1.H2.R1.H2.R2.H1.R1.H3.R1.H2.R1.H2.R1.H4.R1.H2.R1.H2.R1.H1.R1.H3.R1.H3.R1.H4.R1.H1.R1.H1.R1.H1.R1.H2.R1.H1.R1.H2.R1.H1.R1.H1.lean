import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2742545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951999451166) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 1794255) (lf 1859795)) (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 123709085524113) (lf 3293453)) (node (node (lf 10537312389) (lf 1925240) (lf 10537312389) (lf 10537312389)) (lf 12148088985) (lf 140202833862815) (lf 3457353)) (node (lf 846764701413228692) (lf 1441187619047702576) (lf 132506789159081) (lf 3441023))) (node (node (node (lf 2483200005) (lf 15436374118) (lf 2483200005) (lf 2483200005)) (lf 57727649128487) (lf 13758931085) (lf 1711436585126035516)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 91880723694654925561987088) (lf 1605780) (lf 3522847)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 193520556802128) (lf 3490135)) (node (lf 105014031999119) (lf 11953940561512599404548) (lf 139104396091597) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 126455112319016) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 14966972615) (lf 1153061709118554302)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827363070096) (lf 16846119067) (lf 3326251)) (node (lf 7895918115861830975622) (lf 35738356244511) (lf 1612345848116068390) (lf 3391845)) (node (lf 106113677893777) (lf 118211393167559) (lf 132507192058031) (lf 131951596797976))) (node (node (node (lf 40133852209159) (lf 105565330604086) (lf 40133852209159) (lf 40133852209159)) (lf 1433647) (lf 53331750363153) (lf 3187075)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 69825498701903) (lf 3326271)) (node (lf 87421711769747) (lf 106115691307167) (lf 66527500755017) (lf 3506545)) (node (lf 55528357437477) (lf 12101532530700077023300) (lf 13577312605488242360368) (lf 10469859356)))) (node (node (node (node (lf 1335429) (lf 11275624488) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 1679437) (lf 1024121)) (node (node (lf 110511187435657) (lf 15772155968) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 8855446076609906933904) (lf 3457297)) (node (node (lf 1237015) (lf 16107110512) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 140202699579599) (lf 3195211)) (node (lf 52231030431767) (lf 12953559201) (lf 131957033337000) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 983075) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 6376005711) (lf 140754468946108)) (node (node (lf 918828891648401540) (lf 16913031292) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783057) (lf 188022797295638) (lf 3309863)) (node (lf 87421443301511) (lf 139100906021021) (lf 123709957996704) (lf 3277149)) (node (lf 88521357631641) (lf 918844288368394372) (lf 1080994218401956012) (lf 92369177608216))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 16040714383) (lf 141304359002353)) (node (node (lf 10035389090457605750796) (lf 15772336214) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12550856883) (lf 68725718605853) (lf 3326257)) (node (lf 153933305790484) (lf 69823350956087) (lf 1071984270166999206) (lf 3506535)) (node (lf 123708011454617) (lf 118210990497927) (lf 140203773452495) (lf 86871887822876))) (node (node (node (lf 40133852209157) (lf 123157516910646) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 101553901283135817486237712) (lf 3260675)) (node (node (lf 15944596496403) (lf 16107044964) (lf 15944596496403) (lf 15944596496403)) (lf 170427993604118) (lf 52232909938719) (lf 3440961)) (node (lf 837756402579759250) (lf 140200551866551) (lf 62129454227529) (lf 3424633)) (node (lf 88255274378863047984037892) (lf 12101532530700077006856) (lf 132507057856721) (lf 139648446742556)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 6241755205) (lf 827445)) (node (node (lf 7379454317793767399558) (lf 139650862661696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 35737416605737) (lf 1728659) (lf 3375385)) (node (node (lf 17044108140551) (lf 17046683768) (lf 17044108140551) (lf 17044108140551)) (lf 35738222026781) (lf 8265145767599913156766) (lf 3342667)) (node (lf 88521357615255) (lf 581699) (lf 1958123) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 7449731143) (lf 69826438225983)) (node (node (lf 9961593105864873598982) (lf 123158724870216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030833321) (lf 122060220809414) (lf 3457321)) (node (lf 100615985488019) (lf 139101174472861) (lf 140752589553824) (lf 3293535)) (node (lf 88521357598865) (lf 56630687899719) (lf 62129856897103) (lf 13087473688))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 62127843434569) (lf 141304358904001)) (node (node (lf 7674566190327676371080) (lf 139652339056726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136010772) (lf 12839492372788972978204) (lf 3473719)) (node (lf 88520954912905) (lf 69823216705591) (lf 1908841) (lf 3260783)) (node (lf 8265006124671490523280) (lf 127007486173319) (lf 8855513644349823500462) (lf 100066027552796))) (node (node (node (lf 40134926016521) (lf 131953610063926) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 132506252353743) (lf 3449251)) (node (node (lf 99516339626131) (lf 15435915366) (lf 99516339626131) (lf 99516339626131)) (lf 855784546461073558) (lf 123710025195735) (lf 3547567)) (node (lf 51129237069845) (lf 140200551833759) (lf 57731139051561) (lf 3539321)) (node (lf 774711505958748292) (lf 1044945627757707400) (lf 9445818464107210014928) (lf 100066161770526)))) (node (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 14027432133) (lf 16980598971)) (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 1720516) (lf 3522841)) (node (lf 47830433718279) (lf 35738221912093) (lf 1585320401457348688) (lf 3211601)) (node (lf 88521357582479) (lf 1859779) (lf 68727060930661) (lf 9664495632))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 14027448519) (lf 1720444884026638398)) (node (node (lf 96217938927759) (lf 131954818023496) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 999917328870719638) (lf 3195179)) (node (lf 118208171532423) (lf 139100905906333) (lf 1892455) (lf 3473761)) (node (lf 123705863954577) (lf 56630687883271) (lf 110620845065368920025317422) (lf 10201366552))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 44535388905489) (lf 141304224555201)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058197) (lf 53332690034719) (lf 3277117)) (node (lf 17044376608787) (lf 96114251522628260181950494) (lf 57731273498665) (lf 3408241)) (node (lf 1368227) (lf 8486466154191170060422) (lf 62129454063665) (lf 117658213859356))) (node (node (node (lf 92918464454791) (lf 12885450816) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 114912724066449) (lf 3383707)) (node (node (lf 10537345173) (lf 139653412798566) (lf 10537345173) (lf 10537345173)) (lf 12953510041) (lf 140202833862871) (lf 3342663)) (node (lf 10478020865789331144716) (lf 9371810785588483047582) (lf 66527500509225) (lf 3391869)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 123155906297886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10604183582) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 1925327) (lf 1859763)) (node (node (lf 92918464454789) (lf 12885721152) (lf 92918464454789) (lf 92918464454789)) (lf 16040452239) (lf 132505178546321) (lf 3326221)) (node (node (lf 12147990677) (lf 16912449643) (lf 12147990677) (lf 12147990677)) (lf 105565331456152) (lf 140202699612375) (lf 3490121)) (node (lf 846763051944411276) (lf 175926223028284) (lf 131957033582792) (lf 3473791))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 57727112241161) (lf 15906480269) (lf 141304224653501)) (node (node (lf 112711552868493) (lf 16107724912) (lf 112711552868493) (lf 112711552868493)) (lf 91882494582086001678942224) (lf 1761367) (lf 3178789)) (node (lf 84023517546408279781031942) (lf 139101174472891) (lf 141302345490593) (lf 3359067)) (node (lf 8191075032088930599054) (lf 13758963909) (lf 139104396091565) (lf 85772107743256))) (node (node (node (lf 4764917767) (lf 11275165736) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 16040714439) (lf 1153061709118423230)) (node (node (lf 1187857) (lf 14362116182) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 1126021967331868826) (lf 3178801)) (node (lf 1253401) (lf 69823350956091) (lf 13208364209916567142438) (lf 3359079)) (node (lf 123705863938193) (lf 127007486189767) (lf 140203907735759) (lf 10201530392))) (node (node (node (lf 40134925950983) (lf 13087719478) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 62127843385361) (lf 3195139)) (node (node (lf 10403094675) (lf 15435874404) (lf 10403094675) (lf 10403094675)) (lf 1396149973036613654) (lf 53332689936415) (lf 3350935)) (node (lf 102815008792731) (lf 140200686117039) (lf 66527500754985) (lf 3539313)) (node (lf 55528894308389) (lf 12101424440460528091144) (lf 13577312604388730732592) (lf 131951865233436)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 5436448837) (lf 991333)) (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 8855446076609772716176) (lf 3522833)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 9224227824150620029082) (lf 122609976598687) (lf 3244363)) (node (lf 10551960982613777399830) (lf 17248559265) (lf 893035) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 1335416) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 7449747535) (lf 139105000063164)) (node (node (lf 918828892453707908) (lf 17046683715) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607919) (lf 188022327394326) (lf 3326247)) (node (lf 118208171548823) (lf 106115557138589) (lf 140752589668512) (lf 3211615)) (node (lf 88521357631633) (lf 1630279) (lf 1135037413930401964) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 8781650092566125265038) (lf 141304359002337)) (node (node (lf 10035389090457605750792) (lf 131955757547606) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282388627) (lf 68725987057741) (lf 3391797)) (node (lf 1261021641035644936) (lf 35738356146207) (lf 1044962122311188646) (lf 3539303)) (node (lf 123708011454609) (lf 127007083520135) (lf 140203773452463) (lf 10940022812))) (node (node (node (lf 40134925950981) (lf 12214632502) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 123709085573321) (lf 3293443)) (node (node (lf 15944596496389) (lf 983140) (lf 15944596496389) (lf 15944596496389)) (lf 1396149973036613654) (lf 69825364418639) (lf 3473729)) (node (lf 981886983818403986) (lf 140200551866527) (lf 62129454227497) (lf 3449251)) (node (lf 88255274414894044026257412) (lf 128106595147973) (lf 132507057856689) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 7315497029) (lf 25233924200)) (node (node (lf 7379454317793767399556) (lf 13423370312) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 62125695672361) (lf 14698602707) (lf 3424537)) (node (node (lf 30238650343447) (lf 139654889193596) (lf 30238650343447) (lf 30238650343447)) (lf 68723839311931) (lf 9371950412022486253726) (lf 3490125)) (node (lf 88521357615247) (lf 1614019) (lf 1925347) (lf 109960827043856))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (lf 483373) (lf 5302181903) (lf 210015244632158)) (node (node (lf 87420906365063) (lf 13422592072) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 122060220809366) (lf 3506473)) (node (lf 118208171532435) (lf 103915996946589) (lf 1053968771877191842) (lf 3318163)) (node (lf 106113677910169) (lf 47833655336967) (lf 62129856897071) (lf 109961363914776))) (node (node (node (lf 13355901063) (lf 12080414772) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 62128917192783) (lf 141304358772929)) (node (node (lf 7674638247921714299016) (lf 15033204832) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170917) (lf 1826911) (lf 3506487)) (node (lf 10805780629) (lf 69823216672815) (lf 62129454243941) (lf 3285391)) (node (lf 303139) (lf 127008023044231) (lf 9372026984762365821102) (lf 105563585773596))) (node (node (node (lf 40134926082057) (lf 12214796342) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 123709085573265) (lf 3482023)) (node (node (lf 10537312403) (lf 131956831289446) (lf 10537312403) (lf 10537312403)) (lf 12953510069) (lf 140202833862875) (lf 3178821)) (node (lf 51131384569883) (lf 140200551768223) (lf 66528037642313) (lf 3187075)) (node (lf 1368103) (lf 1044949476249747592) (lf 9445818464107210014896) (lf 105563719991326)))) (node (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 15906513101) (lf 17114816731)) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446953) (lf 1720468) (lf 3522845)) (node (lf 47832447000599) (lf 68723839311917) (lf 1585320401457348688) (lf 3359063)) (node (lf 105014166282391) (lf 1613893) (lf 62129722662989) (lf 126453501706256))) (node (node (node (lf 1006706695) (lf 109962437656616) (lf 1006706695) (lf 1006706695)) (lf 1925293) (lf 14966989007) (lf 141304358756543)) (node (node (lf 113810124972175) (lf 13422755912) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607889) (lf 1794139) (lf 3244331)) (node (lf 118209782210711) (lf 7084401006900703232156) (lf 61029808136231) (lf 3490145)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 110621361574202983892762670) (lf 126454038577176))) (node (node (node (lf 13745036271623) (lf 12080578612) (lf 13745036271623) (lf 13745036271623)) (lf 15906349229) (lf 62128917192781) (lf 1157564758318907584)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 12148056213) (lf 53332690001999) (lf 3326269)) (node (lf 32437673631771) (lf 106115691405471) (lf 66528037642343) (lf 3441009)) (node (lf 1466531) (lf 8486466157489704943750) (lf 13577312605488510992464) (lf 123155772080156))) (node (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 132506252353741) (lf 3178761)) (node (node (lf 10268876933) (lf 16107044971) (lf 10268876933) (lf 10268876933)) (lf 12282306713) (lf 123710025162911) (lf 3375433)) (node (lf 10478164980977407000588) (lf 1581121) (lf 132506789404873) (lf 3416479)) (node (lf 56628540153895) (lf 1695949) (lf 2056419) (lf 10604019742))))) (node (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 1794243) (lf 1728691)) (node (node (lf 110510650499205) (lf 126456722931776) (lf 110510650499205) (lf 110510650499205)) (lf 8781505959783715618958) (lf 132506252353681) (lf 3211535)) (node (node (lf 12147925125) (lf 17046683755) (lf 12147925125) (lf 12147925125)) (lf 4228358203) (lf 122610245099679) (lf 3539273)) (node (lf 846764701413179532) (lf 175926223028272) (lf 131957033582760) (lf 3506559))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929636) (lf 1695823) (lf 140754468946156)) (node (node (lf 112710479093893) (lf 983107) (lf 112710479093893) (lf 112710479093893)) (lf 97318524493969) (lf 52232641372183) (lf 3211559)) (node (lf 87421443301523) (lf 103916399665309) (lf 141302345375905) (lf 3178845)) (node (lf 8191210140627843072142) (lf 13490495621) (lf 132507057627309) (lf 86871619387416))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 16040845519) (lf 1153061708313116862)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 68725987057755) (lf 3211569)) (node (lf 1261021641035644936) (lf 35738356211759) (lf 131407143526599) (lf 3424615)) (node (lf 123708011454621) (lf 113812943986823) (lf 140203907735727) (lf 138548666662936))) (node (node (node (lf 13745036271621) (lf 109963377180726) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 62128917192721) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 876644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463505446) (lf 69825498701855) (lf 3375425)) (node (lf 120407194837147) (lf 140200686117023) (lf 57731273269289) (lf 3252619)) (node (lf 55528088969221) (lf 12101532526851584983048) (lf 132507192107241) (lf 10469965852)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 6241787981) (lf 991285)) (node (node (lf 110512261243017) (lf 12885884992) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622097) (lf 1761491) (lf 3277077)) (node (node (lf 30238247673875) (lf 139654083887216) (lf 30238247673875) (lf 30238247673875)) (lf 1548349) (lf 140202699579551) (lf 3260747)) (node (lf 10551960982613777399822) (lf 9445602264933595480224) (lf 909419) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 16912769148) (lf 11074117765) (lf 11074117765)) (lf 11879653543) (lf 5436465167) (lf 140754468831420)) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 1540282755446259734) (lf 3375401)) (node (lf 118207768879239) (lf 139101174472885) (lf 1153045214564843680) (lf 3244383)) (node (lf 106113677910173) (lf 47834058006599) (lf 1957999) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 1712209) (lf 141304359002305)) (node (node (lf 10035389090457605734408) (lf 14362280022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550824083) (lf 53332555702301) (lf 3359031)) (node (lf 153933305790472) (lf 69823350956079) (lf 1071984270166769830) (lf 3309933)) (node (lf 7084274890716363292816) (lf 127008023109831) (lf 131407143362735) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 4228243471) (lf 132505178595529) (lf 3326211)) (node (node (lf 10182836931262867980292) (lf 16912449636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819292311) (lf 69825364418591) (lf 3506497)) (node (lf 1286173) (lf 105015642808479) (lf 66527500738633) (lf 3473785)) (node (lf 99517413531813) (lf 1044949476249747652) (lf 141303419314385) (lf 92369580261406)))) (node (node (node (node (lf 1597587) (lf 13423108168) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 7315628109) (lf 17114833147)) (node (node (lf 42333143965709) (lf 14362001475) (lf 42333143965709) (lf 42333143965709)) (lf 35737416605713) (lf 14430134419) (lf 3473689)) (node (lf 47830836387863) (lf 35738221977645) (lf 1843297) (lf 3359055)) (node (lf 105014166282395) (lf 1630403) (lf 2056427) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 7449862223) (lf 210015244632126)) (node (node (lf 96216999387271) (lf 126457259802696) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 118211594469526) (lf 3522857)) (node (lf 118209782145171) (lf 139100905971885) (lf 59930162274341) (lf 3375457)) (node (lf 123705863954585) (lf 56629748359175) (lf 69826572574799) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 53331750395977) (lf 141304224686305)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170901) (lf 53332690034775) (lf 3522871)) (node (lf 720660063086346376) (lf 69823216672799) (lf 66527500755045) (lf 3342703)) (node (lf 319523) (lf 7896134315035445444742) (lf 1974385) (lf 13087506460))) (node (node (node (lf 79791760605864921497911300) (lf 138550679928886) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702671) (lf 132505178595473) (lf 3514795)) (node (node (lf 12147925139) (lf 15436021862) (lf 12147925139) (lf 12147925139)) (lf 12282405033) (lf 123710025195679) (lf 3227975)) (node (lf 33537050976269) (lf 7084410014100092207262) (lf 66528037642281) (lf 3219847)) (node (lf 30239724216359) (lf 1044949476249731208) (lf 9445818464107209818288) (lf 109961766567966)))) (node (node (node (node (lf 2483101701) (lf 819235) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 14027432077) (lf 17114816699)) (node (node (lf 112709673787525) (lf 819267) (lf 112709673787525) (lf 112709673787525)) (lf 62125695639569) (lf 14094467220) (lf 3359007)) (node (lf 47832446984211) (lf 68723839311901) (lf 193520556818524) (lf 3424599)) (node (lf 122606352326807) (lf 55530505183301) (lf 62129722662957) (lf 131951059927056))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 16040730831) (lf 140203773386943)) (node (node (lf 96217938911367) (lf 138551887888456) (lf 96217938911367) (lf 96217938911367)) (lf 7084346957107568115856) (lf 6376104027) (lf 3260715)) (node (lf 118209782145159) (lf 1564735) (lf 1612349146718330950) (lf 3514795)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 140203907735783) (lf 10201423896))) (node (node (node (lf 22541129293831) (lf 138550545711156) (lf 22541129293831) (lf 22541129293831)) (lf 15906218125) (lf 53331750395921) (lf 1157563658807279808)) (node (node (lf 1812111379) (lf 15033368672) (lf 1812111379) (lf 1812111379)) (lf 846776247694688404) (lf 69825498701911) (lf 3211583)) (node (lf 50029859676187) (lf 140200686117051) (lf 62129454243913) (lf 3457393)) (node (lf 1859747) (lf 1646665) (lf 13577312605488510992432) (lf 10469802012))) (node (node (node (lf 110511187370119) (lf 109964048269376) (lf 110511187370119) (lf 110511187370119)) (lf 16040452263) (lf 132505178579089) (lf 3211529)) (node (node (lf 12147957909) (lf 16108052592) (lf 12147957909) (lf 12147957909)) (lf 12953493673) (lf 140202833862863) (lf 3408201)) (node (lf 103914654638229) (lf 35738356260913) (lf 132506789404841) (lf 3359103)) (node (lf 56627600613383) (lf 1679555) (lf 2056403) (lf 126454441230366))))) (node (node (node (node (node (lf 1204357) (lf 139648580960286) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 1053962173398220994) (lf 137454121795762)) (node (node (lf 110512261111941) (lf 12885778496) (lf 110512261111941) (lf 110512261111941)) (lf 1450033) (lf 8855446076609906966728) (lf 3293455)) (node (node (lf 6641530511650192507012) (lf 17047576702) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124059) (lf 140202699612319) (lf 3162443)) (node (lf 1302559) (lf 175926223011888) (lf 128108541313192) (lf 3539327))) (node (node (node (lf 10000343173) (lf 16107462768) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 5436465223) (lf 1153060609606910140)) (node (node (lf 918820095555379332) (lf 1597560) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030849705) (lf 188022797295686) (lf 3227943)) (node (lf 118207768879251) (lf 139100906021045) (lf 140752589668560) (lf 3244381)) (node (lf 8191210140077751713934) (lf 13758931077) (lf 139104127393965) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 11275272232) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 14966972559) (lf 1148555359906676926)) (node (node (lf 10035389073414974177288) (lf 14362173526) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12148170899) (lf 53332555816989) (lf 3244337)) (node (lf 1261021641035644936) (lf 35738356211743) (lf 1071984270166999238) (lf 3457383)) (node (lf 123705863905425) (lf 127008023060679) (lf 132507191861423) (lf 139648178307096))) (node (node (node (lf 22541666164741) (lf 117659958689846) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 101553310987325458780586000) (lf 3252619)) (node (node (lf 1220629) (lf 1925220) (lf 1220629) (lf 1220629)) (lf 170428463505430) (lf 69825364451415) (lf 3408193)) (node (lf 102815008776339) (lf 105015911309471) (lf 66528037642341) (lf 3375481)) (node (lf 88253503491431971867082756) (lf 12101532530700077023240) (lf 132507192074417) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 7315529805) (lf 1024101)) (node (node (lf 7379454317793297612932) (lf 138551351017536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62126769446959) (lf 1794259) (lf 3277079)) (node (node (lf 47830433718291) (lf 16912449656) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026805) (lf 140202699514015) (lf 3293515)) (node (lf 10551960982613777367054) (lf 565315) (lf 1941739) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 17046986878) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 6375989319) (lf 2089087)) (node (node (lf 9961593105863934074886) (lf 117661166649416) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318390276241) (lf 1540282755446259734) (lf 3424553)) (node (lf 118209782161559) (lf 139101174472877) (lf 1153045214564843680) (lf 3277151)) (node (lf 123705863954589) (lf 56630151028807) (lf 69826572574823) (lf 105563317338136))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 53331750412361) (lf 141304358904033)) (node (node (lf 6493974569610265067656) (lf 138552827412566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 68725987057693) (lf 3424567)) (node (lf 153933305774088) (lf 69823350956063) (lf 1071983720075411622) (lf 3244399)) (node (lf 8265006124671624773784) (lf 118211393151111) (lf 140203773255855) (lf 98966515908636))) (node (node (node (lf 40133852274697) (lf 15772074038) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 114912858284177) (lf 3350935)) (node (node (lf 10268876947) (lf 17046683748) (lf 10268876947) (lf 10268876947)) (lf 105015642742935) (lf 105785658223678075989245982) (lf 3522881)) (node (lf 33537051025429) (lf 140200551833775) (lf 66527500738601) (lf 3506553)) (node (lf 99517413499013) (lf 936859236700815496) (lf 141303419314353) (lf 98966650126366)))) (node (node (node (node (lf 873787397950718084) (lf 14362001443) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 100344827939109294114897932) (lf 16980599003)) (node (node (lf 9887797121270329483268) (lf 14362894422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446957) (lf 14161584277) (lf 3490073)) (node (lf 30238247673863) (lf 35738221977629) (lf 53332690051153) (lf 3178833)) (node (lf 122606352326811) (lf 1728707) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 100949364644900102929432590) (lf 210015244501054)) (node (node (lf 113809185431687) (lf 13422649416) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 122060220711062) (lf 3162411)) (node (lf 100615985488007) (lf 139100905971869) (lf 13134568226422339960868) (lf 3440993)) (node (lf 106113677910161) (lf 56630687948871) (lf 69826572574767) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 62127843418185) (lf 141304224686273)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058213) (lf 69825498701915) (lf 3178813)) (node (lf 1269787) (lf 96111964126363120197550110) (lf 57731273498697) (lf 3375473)) (node (lf 1351843) (lf 8486430125394151096454) (lf 62129856716849) (lf 109961632350236))) (node (node (node (lf 84122371432583) (lf 139650191573046) (lf 84122371432583) (lf 84122371432583)) (lf 16040468655) (lf 123709085556937) (lf 3547567)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 12282405017) (lf 123710025162959) (lf 3293511)) (node (lf 51131384569877) (lf 9371810785588751548574) (lf 62129453998121) (lf 3375485)) (node (lf 56628003282983) (lf 647245) (lf 9445818464106941382832) (lf 117658348077086)))) (node (node (node (node (lf 1409392645) (lf 1335396) (lf 1409392645) (lf 1409392645)) (lf 26940786663433) (lf 15906480325) (lf 2072701)) (node (node (lf 95118293082253) (lf 1597540) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 14094467220) (lf 3490079)) (node (lf 47832447049751) (lf 95509714830349899919687724) (lf 193520556818512) (lf 3473751)) (node (lf 122606218076311) (lf 55530236715013) (lf 110016824868412175078228012) (lf 9664659472))) (node (node (node (lf 4764852231) (lf 11275108392) (lf 4764852231) (lf 4764852231)) (lf 1532067) (lf 14027448463) (lf 1153061709118554334)) (node (node (lf 113811198828687) (lf 139651399532616) (lf 113811198828687) (lf 113811198828687)) (lf 8855301943827497287824) (lf 1558297154291458074) (lf 3309867)) (node (lf 6715326495144419672198) (lf 35738356244535) (lf 1612349146718330918) (lf 3539297)) (node (lf 123705863938201) (lf 98531217821735768159698950) (lf 132507192058063) (lf 15771828248))) (node (node (node (lf 22541666164743) (lf 139650057355316) (lf 22541666164743) (lf 22541666164743)) (lf 8707709976289488437388) (lf 62128917192777) (lf 3162371)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 53332690001951) (lf 3277119)) (node (lf 50029725442067) (lf 140200686117047) (lf 62129454243881) (lf 3482023)) (node (lf 1351717) (lf 44535120453641) (lf 13577312605488510795824) (lf 126454307012636))) (node (node (node (lf 110512261111943) (lf 117660629778496) (lf 110512261111943) (lf 110512261111943)) (lf 12819226767) (lf 132506252353737) (lf 3326217)) (node (node (lf 99516339626117) (lf 983147) (lf 99516339626117) (lf 99516339626117)) (lf 12953493657) (lf 123710025097375) (lf 3424585)) (node (lf 720662262378037388) (lf 1441187619047702576) (lf 128108608430249) (lf 3383707)) (node (lf 56628540203047) (lf 1794253) (lf 2056371) (lf 10604077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x129a48ac3470705 0x123c28849178762 0x1cda288c49b091a 0x18da48cc6930ed6) (w 0xd8c120491b86aa 0x194c298435d86ba 0x1d063bd8740923b 0x1a4433c871b0959)) (q (w 0x248626f891f829a 0x12c2054c4210151 0x1dfc38d49238a12 0x19cc3a38540924b) (w 0x1dfc36646738e3e 0xb9c494c691124f 0x246a496c1491257 0x19c001492f89ca))) (q (q (w 0x7d4172493180be 0x1aec0f4823506a6 0x199433086670d46 0x15220f4c0030cbe) (w 0x16bc31a49338c06 0xb740f685a8926b 0x125e3028497083e 0x101c05580b701a5)) (q (w 0x24e62fe863e926f 0x126424d80330751 0x2494348493b891e 0x53449fc4a9127b) (w 0x19c43c086369283 0x17f424d46718e3a 0xb9a4a2c6251287 0x18543124947823e)))) (q (q (q (w 0x4ae09584b29293 0x12a24a5c77f0ef9 0xf0425b494d8ce2 0xe9424e494f89ee) (w 0x254e2fe8951820a 0x255618082ff1069 0x255e1ad83610481 0x256630a864d0c51)) (q (w 0x22324adc0fd0935 0x257646e88030376 0x1c22373c77b0dcd 0x6cc3fc477b8eea) (w 0x185431441b38392 0x2586196895892bf 0x1df44b1c77f0e69 0x185419a862892cb))) (q (q (w 0xdcc12049678c96 0x123428684b292d3 0x2444326888c92d7 0x1d7c38f496d921e) (w 0x258c38d471f8e8e 0x152a4b7c4a712c7 0x1cf439d49718416 0x147c4b9c6ed0e77)) (q (w 0x1b2e37386ca92eb 0x1eba4bbc6750f09 0x25564aa87a905fa 0x189a4bcc3a30931) (w 0xf2425b497b8c2a 0x18da4bfc50d12fb 0x1dfc37249818692 0x2616325895e9307))))) (q (q (q (q (w 0x1b924c3c55511a5 0x3f43e74989924e 0x26361d184a09317 0x18aa4c7c47f0a61) (w 0x1dfc3ab49918b2e 0x3f442d49938e86 0x265e07e885e932b 0xfe435f87330e1d)) (q (w 0x3d400b4999846a 0x267621984a69337 0x18a24cfc3c9002d 0x19bc36049a1865a) (w 0x123424d46c1846a 0x269619b86289347 0xe124d3c6190481 0x143409549a9867a))) (q (q (w 0x262e07c898a8257 0xbee41882fb1095 0xbec18082f71065 0xfc420c83f285f7) (w 0x93e12782409063 0x212e41588a7002d 0x12d2453c5a10c59 0x3cc25049ab8792)) (q (w 0x159c3dc49ad8746 0xda412049af8f82 0x1df64c1877c9363 0x1b2c1c34983870a) (w 0x267e1ca899e8d97 0x26ce46081c910fd 0x1da24dac5970c59 0x26de37487698ed6)))) (q (q (q (w 0x130a4dcc77f0e85 0x1afc11a49bb8c2e 0x6d4280852e8d7f 0x26fe3be8934937b) (w 0x1c6e33c871b0951 0xf0c45749c18e6a 0x26241c149c3879a 0x19e436682e8938b)) (q (w 0x1b36082899a8cf3 0x78c14d86cb05a1 0x213c30888c285a3 0x213e04481548d97) (w 0x12ca4cdc287070d 0x262417149c7891a 0x272630787b885c7 0xb924e5c34905c9))) (q (q (w 0x27361a489c5938a 0x1ba2373c6e70ef1 0x129a3bcc6af0ed6 0xb9436986750e42) (w 0x1c7233ac34909ba 0x273e3c0871d8ed6 0xd3c1c249d1894e 0x27563b586fe93a7)) (q (w 0x27661f389d78e6e 0x185431f49db8a3e 0x1b3e3b586ce93bb 0x18dc17289df8f02) (w 0x1aec3b2866493c3 0xcd412049e38006 0x1abe3b586ae93cb 0xc9c4f249e78eb6)))))) (q (q (q (q (q (w 0x27a626e84a693cb 0xe124f5c1650985 0xce412049ed8692 0x259431b43298652) (w 0x19b6337866c8673 0x181a337c2c701c9 0x1cf439042c98592 0x181a4f7c6d30e43)) (q (w 0x25cc1c149f18c2e 0x25bc28e49f38a3a 0x27d622f852092df 0x17cc21c85a5080d) (w 0x17c22f9c3950bee 0x17c42d585f704aa 0x9c411682168be3 0x27de30e8240845b))) (q (q (w 0x24824f7c9ef05d1 0x266c2fb4921822a 0x1c0e39e87029337 0x8a41f386b38d66) (w 0xa6c2bb845f13f3 0x1a6633b869893f7 0x147a4fec1090299 0x199400149ff88ca)) (q (w 0x9c41c64a018cce 0x15c41f24a0384f2 0x281e036814c940b 0x1d52502c0731409) (w 0x19dc35a4a098d82 0x1b5633b86d48d6b 0xf9a505c2090481 0x2836039845f0aee)))) (q (q (q (w 0x14824f1c9e30469 0x117c1f04a0f93ae 0x1aee35d82349423 0xfe2509c07307c9) (w 0xc94120470b8e16 0x1d7c3ae43258666 0x178c50ac7390ebb 0x17fc16e4a178a42)) (q (w 0x186c28389ea9433 0x178c33b87629437 0x1d7c38046778dde 0xe1250ec6950e03) (w 0x19944984a1f8dd2 0x44c1754a218cce 0x2896494814c9447 0x197e330865f0005))) (q (q (w 0x1ac2330c3551445 0x288e34a86b18ebe 0x12b2513c9ef0955 0x16544fb4a298212) (w 0x186c28386468b2b 0x28ae08b814c93ef 0x199c33289310006 0x199e3b586928ccb)) (q (w 0x24c60a486938dd2 0x28b608480e70291 0x1902517c34705d5 0x7641164a318c2a) (w 0x28ce08a87f0845b 0x9bc2dc83431411 0x53a504c6330c6e 0x175c28f4a3580d2))))) (q (q (q (q (w 0x28e6349814c946f 0x1cc0a64a3b870e 0x28fe0b08180947b 0x258e25689630a3d) (w 0x1fb250eca1d0299 0x18da520c7f500e6 0xb2c3034a4389ca 0x58407242cb8922)) (q (w 0x291e1b58646948b 0xe14524c9730a41 0x29363bf86ac9497 0x201a527c4910935) (w 0x5940c04a51868e 0xfe43bd872a82cb 0x1874523472b89de 0x30613d80c08ef7))) (q (q (w 0xe12523c299070d 0xe6c25042e385c6 0x279e4f3822894a7 0x1272498c931070d) (w 0xd3c31b4a55891a 0x1cc1144a5789da 0x50252dc57714b3 0x35a0a0c013001e)) (q (w 0x16bc3194a5d8172 0x298624083ee94bf 0x18da531c76b0f01 0x6124bbc69712ee) (w 0x172c1204a65813e 0x4d424a84b494cf 0x29ae24684b494d3 0x190a536c1351095)))) (q (q (q (w 0x1a640a34a6f8a02 0x29c622185d2828f 0x14f2366c3950d99 0x1d6a4c9c5dd1326) (w 0x1d5c2f0476b8ed6 0x29d6276891a94e7 0x1d1253bc4770a61 0x1d7c3a3474594c6)) (q (w 0x298e238852e8e8f 0x29e623884f70a5d 0x1d0a53dc4f10a55 0xeac2a74743949a) (w 0x1bfe3b586fe949b 0xa123b5c3e90bc6 0xeac2a54a7d8172 0x24943b34a7f83e6))) (q (q (w 0xc2e0b1830a9503 0x2a0e2bc85631169 0x9e41778051042d 0x232c1d888b880a3) (w 0x93e139824e85df 0x1272542c04d0a95 0x17ec320449d81fa 0xe6c1f44a878a9e)) (q (w 0x2a2e246849c9513 0x2aa546c41b0a61 0x19b40014a8f8846 0x2a460fd88f48cdb) (w 0x2a4e2ba856f11d1 0x18e24d8c36f1361 0x1bfc1f34a958efa 0x1bfe23185af0bc2))))))) (q (q (q (q (q (q (w 0x191a54bc5af0bb9 0x2a6e19e8a998b5a 0x612377c6f10ddd 0xec42a04a9d805a) (w 0x295c4e784a8953f 0xa643cf49cf89da 0x2a8e05d844a9543 0xfca552c5950c81)) (q (w 0x1e62553c47f0af6 0x902554c8e9053a 0x1a82191c32f0646 0xf2c55346a18de2) (w 0x190c2e285949557 0x15d445c4aad8c8a 0x25a45564aaf8af2 0x190a4b4c5bd0ef6))) (q (q (w 0x2ac62ca824106d6 0x2ace016825703e1 0x302054c02f0151 0x76402840c1809e) (w 0x2ace0eb8ab280a3 0x17421edc39507b5 0xe541eb45d18b22 0x14ce1cc853287af)) (q (w 0xea21eac39507a9 0x76410b43a98726 0x86e0ec821a842f 0xf6210cc1d90431) (w 0x16442e943d9872a 0x16a62c785a88ba7 0x7c22d5c58f0b55 0x75c12741f183ae)))) (q (q (q (w 0x29c62c88a70849f 0x8122cfc58b0b3d 0x754101420583aa 0xe3e1c783a08407) (w 0xefa1d0c3910775 0xe441de43bb8722 0x79e0e981e6877b 0x16e21dfc58d0b75)) (q (w 0x74c0f545b98b1a 0x16ee09c897e83d7 0x28ba4bfc557153d 0x8ec2f94a9f823e) (w 0x1016202893a8477 0x267224bc58f092d 0x157437f45f389d6 0x24de00889368dff))) (q (q (w 0xa0f4c1d303d1 0x198c001466b8cd6 0xe33480028cc7 0x8d2334c6b70469) (w 0x1af411a46b78d72 0x1ae638383f8846b 0xfe235ec70907f1 0x1c3c1fc47078e1a)) (q (w 0xfe638883f88e13 0x10da20bc713082d 0x1c8c25f44378e2a 0x1a763bf869c897f) (w 0x12fa21bc77f086d 0x1d7c34444bf8efe 0x1a5e39e86968d13 0x105a34fc73d0d3d))))) (q (q (q (q (w 0x1bc434d44178e7a 0x1a2e378868a8d37 0x1ae2334c7730cd1 0x1dd433146b98ee6) (w 0x1ade3ba86b68cc7 0x1a9a35ec7750d79 0x1d9437a46a78eca 0x1bd63a987508de3)) (q (w 0x8d2001c7530005 0x1d4c38342358ea6 0x1a0639986808e0f 0x1bda343c7330d0d) (w 0x1ccc39846f78e66 0x19ae399866a8e1b 0x1b82384c7330e11 0x1b8c35546e18dc6))) (q (q (w 0x19fe371867e8d57 0x1a0a36dc6e30db5 0x1b8c36446838dc6 0xe5e1cb80168d93) (w 0x5a1c9c393002d 0xe6400b4395872a 0xff61fe80168733 0x5a371c839002d)) (q (w 0x224c00b470f913e 0x1c4e43d80168e23 0x5a38ac8a9002d 0x228c00b4723915a) (w 0x1cce44b80168e63 0x5a39ec863002d 0x1ec400b47519142 0x1d7e44d80168ea7)))) (q (q (q (w 0x101a00bc7d5002d 0x204c2034015802a 0x2e00584068ecb 0x1d92008c011080d) (w 0x7742994407904a 0xe660ee83988a67 0x1c3a371c8090dc5 0x2054388470f903e)) (q (w 0x1c4e40887128e23 0x1c8a38ac82d0e29 0x209c3984723905e 0x1cce40c87328e63) (w 0x1d4239ec80d0e79 0x1e9c3a947519042 0x1d7e40d875e8ea7 0x101200bc7cb002d))) (q (q (w 0x1449b440587fe 0x4400583968ecb 0x124449c85c30ee7 0x1dd427e87728eeb) (w 0x1244247858f0b42 0x2aaa2c7c49b128a 0xe941cb477380fa 0x1dd624d84a10922)) (q (w 0x1dfe2bc856f1165 0x2c00880151095 0xd1c4a347b19202 0x1e1c36a82e68fab) (w 0x47c1aa8a751027 0x13cc27e8010904b 0x218e12d86289073 0x107c2fe887b8b52)))))) (q (q (q (q (q (w 0x224e4a2849b0942 0xfca44bc9b70705 0xdd244dc47f0b02 0x18544ee86430502) (w 0xd3c1a38876913f 0x23bc2b3890c9143 0x21ac2b388709147 0x159c2b988b29153)) (q (w 0x15542b388f2915b 0x21ee43d8624926f 0x24ee304860b11d9 0x13f44a3c4710a4d) (w 0x256c2488392933b 0xd1c4324a758942 0x18344294ab58fea 0x21ea55cc60b156f))) (q (q (w 0x252430a8499083e 0x2af62d686349577 0x12d255fc5fb0a9e 0x283445d4ac18212) (w 0xe1a561c3ab078e 0x2acc0c24ac5861a 0x2b2622f83e8958f 0x16a2507ca0f07d1)) (q (w 0x134c25c4acb84b2 0x18a412a89a6959b 0x7f44f149a78c5a 0x185432149e383ee) (w 0xacc1548240959f 0x2b4e0868a0095a3 0x16bc56ac1fb0a7d 0x8940f086be95af)))) (q (q (q (w 0x2b661a982e106a2 0xfe256dc4d70c6d 0xfe256ec45308b6 0x147c2f184e10b36) (w 0x19ac56c8adb15ba 0x19c02f810d0cda 0x2b7256fc14f0292 0x18aa570cadb0cda)) (q (w 0x28416e85a90bfe 0x2b8e0c28ab3013e 0x18ca572c59b0bb5 0x2b9e2eb8add09ae) (w 0x135c3188ae507f1 0x1b04573851f09c2 0x175c31a4ae586a2 0x2bae075814e95d3))) (q (q (w 0x26442f14aed9402 0x131c26c851c95df 0x1b74190835909b3 0x19a435b8add0dae) (w 0xc2a36bc3050d82 0xb841144af1858a 0x18c428f4af3829a 0xa6c1c34af58bc2)) (q (w 0x162c2c685dc95ef 0x7540e9822495f3 0x141424989ea83a7 0x4cc07241d58c2e) (w 0x58416380e5892a 0x20345684afb81e2 0x2bca437c78f10de 0x1e62579c6b50d32))))) (q (q (q (q (w 0x2b6257ec7fb036e 0x19c02f810d0cd6 0x2b6634c8af30292 0x48e09180030d1d) (w 0x1d342cf468f8082 0x45c336459f8e12 0x19c02f866c8e9b 0x25964b2851c95ff)) (q (w 0x19b4580c10d05cd 0x8ac11481e503f2 0x21ca581cb0115fe 0x15ac4754b0585e6) (w 0x135c28e456b8aea 0x2c261028224960f 0x1ec24dac9b50bc5 0x77c16e4b0b8a06))) (q (q (w 0x18643144b0d81ce 0xc8411a86d8961f 0x53c586822a8643 0x2a236cc6af0cce) (w 0x61424f8ae304ba 0xe62054c1030c56 0x12d41d281390266 0x181c29983c707de)) (q (w 0x2acc16e4b11891a 0x2b8a589c103030a 0x1e643ee8ae38206 0x1fa457187a0962b) (w 0x1e5457187d8962f 0x2b8e3058b148f2b 0x2a658985ff0151 0x45c001c0030d19)))) (q (q (q (w 0x8ac580802101da 0x1b54579814f029a 0x126a346c6b50d32 0x2c562468b138206) (w 0x2b7c58cc0e70935 0x123458a87e90fba 0x2c1a58dc6b50d32 0x19b456e8b07898e)) (q (w 0x17c0338adf01d2 0x108415980aa95bf 0xf2406880d707de 0x3d408287230166) (w 0x2c640a442b39346 0xacc4038113163b 0x1a6424687a1117e 0x1cc02c816d0ee2))) (q (q (w 0x2aa159c44d00da 0x3441f782430842 0x2cc1e4822503d2 0x524387810d05c2) (w 0x268c07380f5020a 0x2b7c3fd87991166 0x1134159835506a2 0x252c35a86990daa)) (q (w 0x1d743b7873b0ece 0x1cc02c816d0eda 0x2bcc036805f00ce 0x3d41c941e98ee2) (w 0x126c24c89530792 0x20bc45f84d30962 0x7a457a8aef0a3e 0x2c6c2468af300e6)))))))) (q (q (q (q (q (q (q (w 0x1dbc39d876d0eba 0x7a63b887671296 0x5240c581710a39 0x2c0c3fd811309ca) (w 0xaca0b8cadb15ba 0x53c08b806715c2 0x1a644d180e70292 0x1b5458087671296)) (q (w 0x19c33642b38ee2 0x92c112822b03f2 0x10d41fc8b030b3e 0x148428f84c7099a) (w 0x2c0415985e30bc2 0x1ad436a861f03d2 0x1cec3b6875d1636 0x1dc43b3894b0ede))) (q (q (w 0xd5456f8afc83d3 0x182c47742b388ca 0x1a6457982b3163f 0x1d9c4a587710d6a) (w 0x1db43ae876f0e76 0x2c0c57e42b38c26 0x2b6c0b88add030e 0x1364403417188ca)) (q (w 0x1e8458181b715ba 0x1194159817111de 0x1a8435a86990daa 0x1cec3b3894b0ee2) (w 0x26d20b8c6130ede 0x2c6c0f481710716 0x1db44a5873b0eba 0x184c3b887670ede)))) (q (q (q (w 0x3a4075868e82e3 0x1a640a7814d0452 0x4244d541e98d6a 0x3d408281490e7a) (w 0x1a6424689a301ce 0x182c43542b38ee2 0x1a3e1e384b089b3 0x16bc0f487fd1482)) (q (w 0x134c246821d09ca 0x74c0b884d89357 0xbcc3b6875d15f2 0x15ac30987710d6a) (w 0x27b43e9417192b2 0x2b7c4414a41962e 0x74c34c834915e6 0x220a56fcaf90d6a))) (q (q (w 0x2b7456f83851606 0x74c36a86ef160e 0x5ea56fcaf90d6a 0x131c04b815f01d2) (w 0x17c56e86810cd6 0xc6436086bf00ce 0xe1c19f834515e6 0x1bbc56f8891070a)) (q (w 0x2be435a81d30d36 0x29020bdc45b08ca 0x6ac3e946818152 0xd543c887f31483) (w 0x2c045704b178692 0x2942570c465162e 0x1e843f483850356 0x17c3408ae11122))))) (q (q (q (q (w 0xb3c0bd868d00ce 0x1b5437785d5043a 0x1dbc39d87671296 0x2be43b886b503a6) (w 0x1194309876d0eba 0x1a0610e8ae282f7 0xc1418f834d0d81 0x1a0c36d809702f2)) (q (w 0xd5c18c8386812f 0x37c04b82330462 0x17c33680e90292 0x1a6437781e900ce) (w 0x1b8435a81d30d36 0x37e3058882812f 0x11943b88097069e 0x1cec5838add08b6))) (q (q (w 0x1db43ae8af90ede 0xf2438940978c26 0x4ec07a8105096a 0x1fca0bcc48d1346) (w 0x21840bc82339486 0xb3c04b838510fa 0x252c3b886ef0c3e 0x1d744da845f0ece)) (q (w 0x1c8a0bcc6130eda 0x3d408284b50792 0xd2c40389a30276 0xe141c383190dae) (w 0x5e44488877117e 0x187c2ea82cf0d02 0x1dc435a81d30dde 0x5ec232845f15f2)))) (q (q (q (w 0x1cec3b6875d136a 0x5e624686130ede 0x14fa18fca410f21 0xf1c0f987df0b5e) (w 0xb0c09d84b505e2 0xcf424687d10fae 0xd5e3f487d3070a 0x12cc340c4d30c6d)) (q (w 0x25c1c288610276 0x252c377861f059e 0x184c3b8848d0ece 0xf2413082188d07) (w 0x12d417886d7078e 0xb0c09d833d0632 0x21dc45f8385070e 0x73c1ab86831122))) (q (q (w 0x117c0bd8179162a 0x14540a1865b136a 0x187c2ea821d059e 0x1cec3b389b90dde) (w 0x1dc435a81d30ede 0x184c3b6875d15f2 0x5e60b8848d0ad6 0x1854577846515c5)) (q (w 0x1754309876d0eba 0x414389417b843a 0x21f44d185bb01ea 0x434074814886af) (w 0x2bcc51086ba8b77 0xe1419f83450d1b 0x74c37783870632 0x1a6e34c85bb0d6a)))))) (q (q (q (q (q (w 0x50c36dc2df0605 0xb0c15946e1843a 0x61c0f480591622 0x15ac3b886b503a6) (w 0x12e42a285328567 0x2194161813b0c0e 0xcf432385910566 0x1bbc2868357070a)) (q (w 0xace370848d0ee2 0x4240a480e70a21 0xf1c25884b51246 0x218416186070a66) (w 0x123428a888910fa 0x14464c885dc86af 0xb3c36b854584de 0x2bbc57c81d30c3e))) (q (q (w 0xe1c18c83850daf 0x5ec37082b306ae 0x1dc435a86990dde 0x117c226862f02e2) (w 0x1cec0bc861515de 0x184c3b6875d0ede 0x934190417b8ad6 0xcf432385ad0bba)) (q (w 0xe141c3833f068a 0xace57c850d063e 0xb3c1598b13039d 0xace30a848d0c3e) (w 0x1442370c13b0965 0xe1419e86470b5a 0x1854286831f0a23 0x107c12185a89323)))) (q (q (q (w 0xe1c315849f0dae 0x73c1ab8103070a 0x14540a182b31322 0x18bc24681d30baa) (w 0x1854577846508be 0x7ec2a042b38ad6 0xeac1e388850daf 0x1dc434d887d0962)) (q (w 0x123430987671372 0x21841618b109323 0x164288888910fa 0x61c286899103d2) (w 0x5ec159816d039e 0x1854577844d08be 0x14540a1817102f2 0x1dbc39d86990dde))) (q (q (w 0x2be43b886b503a6 0x15ac309876d0eba 0x5e6560814882e3 0x5ee1aa84e50c71) (w 0x5c4159c60b1139 0x12f458183f882e3 0x178457a8415086a 0x74c290851f0bc6)) (q (w 0x182c461451195f2 0xe4a0b8c1711443 0x126409c8133020a 0x23d41e384b50936) (w 0x1b042ce85dd0b5e 0x20a4415835306a2 0x2c0a520c48d11fe 0x12c2521c6d50d6a))))) (q (q (q (q (w 0x23d41e386818d02 0x290c3a5878715ae 0x2b7422f88bb1052 0x294645288ff160e) (w 0x29441aa8a411005 0x229447f8b0715ba 0x290622f88bb091a 0xf1c3408b1915b1)) (q (w 0x26e44a58ad711ea 0x20a439f87350d6a 0x1a0624688a511fe 0x1a6457985bb15fd) (w 0x290456e87631486 0x117c45d8681160e 0x1a0645288ff1052 0x1c14520cac30961))) (q (q (w 0x2bd41fc84d31486 0x23fc4148b070a3e 0x178c2cd848d114a 0x16bc47a85b511d6) (w 0x1a32528c56b0bc2 0x290c1fc468d86a2 0x252c2dd868d15b6 0x294439f87350d32)) (q (w 0x16742cd85b70b6a 0x20a42b585e30bc2 0x1a3647588a511fe 0x147c47a84d31481) (w 0x26e44ea873b15ae 0x1a343ab875b0ec2 0x1234475856b0d02 0x123458987e48d1b)))) (q (q (q (w 0x1a36488868d1483 0x267a491c3c11245 0x126c25880e3020a 0x25e43d885030986) (w 0x1854246882b1246 0x165c1cd876a94a3 0x1dae081862b093e 0x187c34d896d12bd)) (q (w 0x1a6e31788a511fe 0x1f9434d876315dd 0x22ec039845f0ed6 0x15ac346861514a2) (w 0x142c3d8468d891a 0x2b7409d84bb0966 0xd341a786c11006 0xe1c1c283050632))) (q (q (w 0x20a437782f3111a 0x126a25dc8a511fe 0x4f41cc869b820a 0x14cc5618a69096a) (w 0x212a3b5c48d1202 0xf0453484b5027a 0x181c30b89530f62 0x1f9425d87050ed6)) (q (w 0x117c45d8b1312f2 0x1a3443982c3091a 0x142c28287b08977 0x2b0e09d84b31583) (w 0x1bbc17989d31119 0x2b66272851f0e7e 0x2b0e24689791585 0x1cc0f487631369))))))) (q (q (q (q (q (q (w 0x2c1432d8ac31176 0x2c543f28ad91006 0x15ac28a89110976 0x21cc2ea88a51052) (w 0x12ee0b888cd0d1a 0x117c36c875b15dd 0x185452888bb00e6 0x1a3443982c30976)) (q (w 0x5c60b888cd0ad6 0xe5225dc0e90cd5 0x12cc1e481330d36 0x2b04346c82b0962) (w 0x14f234dc48d12f2 0xf1c47a86d98b5e 0x2b7c28849b58756 0x1c4a561c6b50daa))) (q (q (w 0x140c0058011002a 0x264449189790e27 0x123443c888907ba 0x8ac29a85e29323) (w 0x2b66039845f07d2 0x252c4c88ac31121 0x21e457c873b0ece 0x1d744418ad910fa)) (q (w 0x1ad43b787030eda 0x8ca4c8c6130ee2 0x187c16780970d06 0x184c43c87671296) (w 0x26aa04bc87f1322 0x147c2f084d30dc2 0x2644430848d012e 0x74c3b6875d10f2)))) (q (q (q (w 0x1f4c3b7873b0d6a 0x1dc4377838710fe 0xcdc186856b0c26 0x1b8204bc171065a) (w 0x224430a83570a1a 0x2b644c88861012e 0x220c43f87d3091a 0x1ad4381875d070e)) (q (w 0x1dbc3b686ef0d32 0xc342b586130ee2 0x25e0b8832d066e 0x8ce45286810a21) (w 0x181c09e89531095 0xb0c3b58a69096a 0x24444da823310e6 0x2b6445d848d14a2))) (q (q (w 0x1d7439d88eb0ad6 0x249c4dc86af13aa 0x1b9437486eb0dda 0x233444687e5070e) (w 0xc341968337012e 0x44391409782e2 0x3620b8c9070016 0x21aa119c099010a)) (q (w 0x1a06441851185e6 0x532341c45b0a41 0x176a370c05f0222 0x2b4a3b5c58b0b1a) (w 0x175c3194953822e 0x4ec3f949918a3e 0x264426984e5138e 0x4ec4b549ab8536))))) (q (q (q (q (w 0xe6c073849e92d7 0x117c4dac3e9029e 0x7e45764ac380e6 0x133438582e5043e) (w 0x2ba41a886c095a7 0x4244be4ad995ce 0x3d408281490726 0x22fc24d849901ce)) (q (w 0x147c2698959105e 0x39c0bc4adf891a 0x2b5447c849b078e 0x5e62468959117e) (w 0xd5a570cadf0bae 0x26ac448861512d6 0x1d9c4a5829b10c2 0x1c0c39d848d1586))) (q (q (w 0x184c3b886990ede 0x28b425943578ad6 0x123428f84d30936 0xf1c38984b092d7) (w 0x25ac2eb8ad5110a 0x25aa389c8911246 0x239434089ab95b2 0x21aa340c89d103a)) (q (w 0x19340bc838d06be 0x1a0456f88ef0bae 0x1234561860b1106 0xa4c145829b050e) (w 0x252c4dc87710d32 0x1dbc39d87030ece 0x14820bcc56b0c26 0x16ec56c8ae515a6)))) (q (q (q (w 0x2c1c27082f310ce 0x1b54149828b1322 0x1d9c4a587710d32 0x1db43ae876f0e76) (w 0x231c44a88170c26 0x2342340c29b10fe 0x21fc3ca868112b2 0x175410e81791186)) (q (w 0x15ac04b829b053a 0x18cc2728afc82f3 0xd5c4b585d70c16 0x1cec3b3894b053a) (w 0x184c3b886990ede 0x182c57e46818ad6 0x28dc0bd4795853a 0x1e5406f417b89ca))) (q (q (w 0x252c14d868102f6 0x184c3b7873b0ece 0x256458f417b8ad6 0x1e560bd83570d03) (w 0x2b5425883c71109 0x25ac0e785d70a1a 0x2b8443e88911626 0x1234561817b0f2a)) (q (w 0x1a6414d85150286 0x1c0c3b389b90ee2 0x15ac309876f0e76 0x1e5608982e682f7) (w 0x25c0bc817b1441 0xa4c14589aa82f3 0xa6c443880f10f2 0x2b0c43e89790e26)))))) (q (q (q (q (q (w 0x222443f848d06ae 0x1c0c39d8179065a 0x1dbc34c89b91296 0x15ac30987710ece) (w 0x25f20bcc0970536 0x1234346417b8272 0x534075874c86af 0xeea346c14f0b76)) (q (w 0xb9456b8a0d03f2 0x1a5449389b90e02 0x22ec039868d0d22 0x1bc435f835106ae) (w 0x1384385870907f2 0x148428f84cd09a6 0x233445288ff1052 0x87c34641f9960e))) (q (q (w 0x1b5434c835105ca 0x2b6456e87870d82 0x200a389c2930516 0x1c4c28f81f909ca) (w 0x20a4149828b160e 0x26d20fcc8a511fe 0x123434d88bb00e6 0x198410f814c8e27)) (q (w 0x2b6438988030226 0x1b5434c894b13aa 0xa2c39f87350e6e 0x229447f88290526) (w 0xcb40e080a88527 0x233414981f88153 0x7e6350818a8383 0x702149c94b0c6d)))) (q (q (q (w 0x1f9417988730ad6 0x1e7c466848d0152 0x25c14d888d053a 0x2a60bc821d0baa) (w 0xcb405489591221 0x25c14d8179111a 0x108401783a8812f 0x2a60818185093e)) (q (w 0x23aa0bcc0971275 0x1d3648781c18c1e 0x212a04bc09702f2 0x29b20bcc1330272) (w 0x99c31a480f827a 0x39c0a7481784ca 0xb7416183029113 0x534020822692d7))) (q (q (w 0x89e35a869900be 0x25f62d189570719 0x1c5a4c8cabd0be9 0x29f2234c4690d72) (w 0x19244ee471786da 0x26d61b88ace9357 0xba2506c109138d 0x1a6436a814d043e)) (q (w 0x164413e89e4843f 0xcfc35f4a2d83b2 0x1b2636483f894db 0x29f6132826305d5) (w 0x25aa001c00301d9 0x10d429e40ed83be 0x1a643b84abd885e 0x2b4e2de85f69587))))) (q (q (q (q (w 0x1c2a56bc9e505b9 0x3a42684ad9889e 0x1c2c3838a010e52 0x2b862d1895695bf) (w 0x18a24bec97d0c59 0xcb4571c2dd0bfe 0x2b9e2c6863295cb 0x222a574c3430c6d)) (q (w 0x2432576c6490c9a 0x2bd657688910cae 0x242c44786511225 0x2b0c3094af595ea) (w 0x191257ec14d1587 0xc1c0c64aff8b7a 0x280435d83410706 0xc1e091818d8dc2))) (q (q (w 0x18ca370c07307cd 0x2c0e270851f0856 0xa588c3430705 0x10b428f4b1781b6) (w 0x48c1fc84e3031a 0xd41c9418d8cda 0x2c66039814e885b 0x2c6e18983410705)) (q (w 0x1f72590c46107d1 0x182c2678b23962a 0xf2407a870e964b 0x123425a89510936) (w 0x36c075818c964f 0x2c9c4598073029e 0x227440e88e50212 0x2c762468b1c831b)))) (q (q (q (w 0xf9c351844f0d71 0x10c11388b303d6 0x634593800100be 0x131c2668b1d0212) (w 0x1c0c39d8b150fba 0x1dbc37786990d42 0xa2414886130ee2 0x63644e88e5059e)) (q (w 0x21ac0c682f31105 0x2c740848b26831b 0x19ac536838283d7 0x1cc0a780eb02ee) (w 0x2c543ee81eb1166 0x1a6458e810d022e 0xa4430987710dde 0x227440e88e50512))) (q (q (w 0x2804033868c94db 0x2c0c08b870b07f2 0x252c39d8b1d0b76 0x1dc43b3876f0d32) (w 0x1f7426384cd0c26 0xcb44ac8b1511de 0x23940c68a6d1106 0x53a0c6c89d103a)) (q (w 0x1a6402f8227161a 0x16ee02f8a2a844f 0x182c592818d11d9 0x1cc4a888b2831b) (w 0x4f409a814d0e1e 0x1a644e3848d0212 0x21ac506821e9457 0x134c30987711456))))))))) (q (q (q (q (q (q (q (q (w 0x184c3b7873b0a3a 0x54008870e843f 0x63410f4a0d8016 0xe6c52a418d8c16) (w 0x794033822a843f 0x53c0208b169457 0x74e0e98229029a 0x522536c1050e29)) (q (w 0x288c1154b0d9586 0x1c0c3b74b25829e 0x8ac07380ec9653 0x40c24f4b2b829e) (w 0x2b1c4b54b2d891a 0x10b60eb842c958f 0x26de1c389b70c25 0x50c34c86b51655))) (q (q (w 0x138431b4b2b843a 0x2cc62e189dc965f 0x2cce19a85a312f5 0x35259ac609111d) (w 0x257a59bc0bb08ea 0x1a640f54b398c92 0xbc259dc6130ee2 0xe5259ec10903e6)) (q (w 0x2cec4594b3f802a 0x26dc1868b2b00e6 0x220c0c686130ee2 0x258449d4b3b8c16) (w 0x2d0e3aa85b89683 0x8a4346863503f6 0x7ac459807315e6 0x1a6444e881d1646)))) (q (q (q (w 0x2c0c12082610d6a 0x18b431485a30c32 0x23a432b88e7103e 0x23b419682f310d6) (w 0x1dc45a088ef0c12 0x1dbc39d87671296 0x6343058b3b0c26 0x11341f9418d812e)) (q (w 0x1cdc26980490a3e 0x126c25880e10726 0x2c9c24c866712a2 0x154440f848d03d6) (w 0x1dfc2b188e3078e 0x17e20c6c18d0ade 0xfe20f5c38d15c2 0x36c58b866d160e))) (q (q (w 0x2c8e2e289e495c3 0x1afa588c3131621 0x25aa593c2890522 0x152259dc103066e) (w 0x2cca5a0c5c10422 0x443994b458c92 0x232646480150016 0xfa20c6c18d1441)) (q (w 0x1b924ebc51f13ae 0x1b7c1ac42938526 0xe143bc82288dbf 0x1ad40f481d2968f) (w 0x283c39f839f0d32 0x26020e9c0730a42 0x133c52041e992ca 0x2d262fd864692cb))))) (q (q (q (q (w 0x12ca5a5c18d0381 0x25442698303101e 0x4f425a480f891a 0x3d424d4b4d8792) (w 0x25445a6884b169f 0x26c43214b51891a 0x2d4e30a86491666 0xd0c18886ef0705)) (q (w 0x13341f389990e0a 0x2c5425c87e50756 0x229447f8829091a 0x15c444682890522) (w 0x2d5645d807311d6 0x2cae3778ac51655 0xeac5abc48d0971 0x2cac38283e716b3))) (q (q (w 0x23ac2b8851716aa 0x223426988bb00e6 0x14825aac4d709c2 0x39c10f49d993b2) (w 0x199c4ea814f07ca 0x1f9418883830dd2 0x11544cc8343162a 0x123425c83ab13b2)) (q (w 0x15c445288ff1052 0xa44144807311d6 0xd3418c86be96b7 0x2d761c283870686) (w 0x53c114804115c1 0x1ba433386af029a 0x2c541cf87e516ba 0x1c1439f870907ca)))) (q (q (q (w 0x74c59583ab08aa 0x2d542468b5b0972 0x135c27288030276 0x134c5a9891109c2) (w 0x23fc414882b059e 0x25c48488a51202 0x15c45a5890f111a 0x21cc45d807311d6)) (q (w 0x257a0e9c18d119a 0x2ccc4d88a311646 0x2b86480882b0c92 0xa4c1c14b23921e) (w 0xd0c2688b538622 0x2d5635c89990e4a 0x2d54520c4c71481 0x29525aac40d089e))) (q (q (w 0x1cfc1cd86991112 0x2d545adc51f13ae 0x15c445288ff1052 0x2444144829111d6) (w 0x22ec03989091646 0x10456f4b55911a 0x5340a78a2b0452 0x2d7437486670d5e)) (q (w 0x1ae4384872509a2 0x20a452080730ae2 0x113c47588a511fe 0x2cac39f851f081a) (w 0x1cc475857116aa 0x242459189111176 0x10cc05746b9911a 0x10c33183070d0a)))))) (q (q (q (q (q (w 0x15c450789d9073e 0x53c06d86a10dde 0x147439f8699029a 0x2ba44cc430780e6) (w 0x60c0ab84be8d0b 0x55e19b82dd1566 0x2794108854111e9 0x48c0f982270086)) (q (w 0x20ac19e834f05e2 0x15c445289011052 0x36c08488730586 0x1cc34c814d029e) (w 0xe0c0b784be8247 0x26e437780eb0246 0x48e0398699029e 0x1a1409181570fc9))) (q (q (w 0x39c183844f08aa 0x53c14c82890522 0x1cd434c8b2b1296 0x244435c851d0e7e) (w 0x21cc16181d31646 0x229447f8829043a 0x223404b8909119a 0x23ac2b88b4b121e)) (q (w 0x48e0c688bb00e6 0x1a643858b010cc9 0x1cfc1cf839d0daa 0x1cc2b88521141e) (w 0x1cd44a5898082af 0x50c36d812282df 0x2c8c1814123843a 0x89e349814e83a7)))) (q (q (q (w 0x21ca183ca950709 0x634466866596a2 0x50c40746b98246 0x2b041ab46db843a) (w 0x62c0b9838286af 0x1a44333869d0dd2 0xd5c40181130292 0x7a4246849b01ce)) (q (w 0x123458989790fca 0x48c35c86db0692 0x24245a581d31222 0x50c10e88cd012e) (w 0xb9a091c18d111a 0x1cec29041d3924e 0xd5e2a78a9083d3 0x1ae6328835d1559))) (q (q (w 0xfa236dc7430451 0x2a92392c6950e02 0x194415a82ab06ba 0x203e2fe84988e87) (w 0x704487832d12bd 0x63448489110ca2 0xf92520c123012e 0x12e450083ab073e)) (q (w 0x2a46084810d022e 0x14840ab8af30e7d 0xba254ac0730ae2 0x1a5449387011522) (w 0x1c2c1fc868d0d22 0x6b40f987e5099a 0x2fc2e3838d050a 0x255c12087b10556))))) (q (q (q (q (w 0x168c2fe86190c2e 0x20ac31686290b42 0x229448088ff1052 0x1a3632b80730ae2) (w 0x2b5437885bb0775 0x18c438586991372 0x55c1ce873f0e6a 0x15c44ec8a0f0a42)) (q (w 0x20a426b84e100e6 0x2c1434688a511fe 0x138426b84e51006 0x243c19684d31482) (w 0x242409188bb1696 0x63447588cd012e 0x25f60db897c82af 0xa1c0ab84610f3e))) (q (q (w 0xcb445d89011056 0x48c5a5890f0cae 0x139440180971212 0x2a520abc18d1482) (w 0x23ac45288ff1052 0x276626b84e11176 0x290c2d187871321 0x6dc1c6833d12ae)) (q (w 0x11543cf83f90576 0x55c4ec844d08c2 0x13944018b050d1a 0x20ac26984e109ae) (w 0x229448088ff1052 0x23ac45d8571119a 0x243c32b832d1482 0x63448481231696)))) (q (q (q (w 0x6b43f24157812e 0x255c346838d098e 0x16843d884251582 0x168c12082ab0c2e) (w 0x195c31486190c5a 0x532346c82b1202 0x200c1aa811312ee 0x1a3603988cd0d1a)) (q (w 0x53408987131005 0x1cfc39b869913aa 0x146e03985710a36 0x44c389c92b0299) (w 0x25f4401497786aa 0x11843cf82bb12ee 0xbcc439868d0a36 0x243c196865702ae))) (q (q (w 0x22ec0398a411696 0x233447589011056 0x48c04b818d1212 0x146e307890e82af) (w 0x240426986b91666 0x1a3648486511056 0x244235cca2505d5 0x1a6c401468d8d1a)) (q (w 0x6dc1c6469b89ca 0x1a6c46649778576 0x6dc0f5468d8d1a 0x7ae32b82bb0906) (w 0x25c0c6868d11d5 0x146a346c1570246 0x1a6e48488eb0cae 0x212a347c48d0d1d))))))) (q (q (q (q (q (q (w 0x168c07a86170eca 0x2404316849b0c52 0xf04258497d9626 0x25f24ecc7b11323) (w 0x183c487832d12f2 0x23ac24689510d36 0x1e7c24182bb00b2 0x48c466890900da)) (q (w 0xaee0ab8097031a 0x1a6e06c819901a5 0x25f62ac868f11e9 0x5342a0810916b1) (w 0x1cfc39a86991372 0x14744b2890e944b 0x259428e4a438cae 0x276630b89d892cb))) (q (q (w 0x19860a689290cc1 0xcb44bc89d90c51 0x28945218965121e 0x123434788f503f6) (w 0x198608986609253 0x25f448489291199 0x233447586650576 0x55c0918097031a)) (q (w 0xd540e940978d1a 0x5e40a688030d22 0x12344a884b50212 0x12344bc4123878e) (w 0x19844018ac102f3 0xaec09188f503f6 0x23340ab80970cca 0x24ba04bca41031a)))) (q (q (q (w 0xa04558412393be 0x55e5998acf13ba 0x9044f285a30c4d 0x12c4029813e831b) (w 0x2c1d442bb8966 0x189e1a482e6878f 0x151a330c5fb0a91 0x1c22332c63f0bf6)) (q (w 0x1c2a346c4e109ae 0x13ba494c4e109ae 0x540b8492f897a 0x123424c4171920e) (w 0x259607389a2920f 0x25f645f850d0fe9 0x15024ecc9730a39 0x1b6e2ac81fb0db6))) (q (q (w 0x8a4511ca230299 0x290622e8520944b 0x902521c4cf0a39 0x12e215ac2b50556) (w 0x147a548c1090756 0xf4c25a4a959232 0x40c0828016954b 0xf041e48b3e9583)) (q (w 0x54008873095ab 0x74c372473191fa 0x1b941a381d295e7 0x25462468950960b) (w 0x101a560c0f51581 0xe641ca81db13e2 0x2c8e1a481d28733 0x152c2a3827d042d))))) (q (q (q (q (w 0x287e3338a1e9657 0xe12299c5930a65 0x164e1a48b230dca 0xb8a149c2930709) (w 0xa042e84b3383f6 0x2d2e56789dd167f 0x244a24ac495072d 0x170c2f84b518c1e)) (q (w 0x2d562d089488be3 0x2d76559860505b9 0x2c825afc1130fed 0x10bc28f4b2180de) (w 0xbd44354b6187c2 0x113c5b04b63907e 0x44c1a382e696c3 0x2d9e20f83a896cb))) (q (q (w 0xe8255ecabd0a3d 0xd1c0c743a1808a 0x7fc1724b698226 0x109c29e4b6b868a) (w 0x2af655e8b6d8856 0x2dbe06b802501a9 0x147a14ac295070d 0x140c2584b7189c6)) (q (w 0x28be0898a2e96e7 0x147a5bac73b0edd 0x940554b7788c2 0x14ba012c0d501ae) (w 0xde2297c4ff08d6 0xf6a1bbc377047a 0x195431243798882 0x2dee26984a696f3)))) (q (q (q (w 0x1bfa5bec5bd0e85 0x12c54246ff8762 0x27064e0851c950b 0x21125bfcb750a3d) (w 0x28c25c0c83f0ace 0x11942f14b838c9a 0x2e1e03e8396970b 0x2e2614f8465142d)) (q (w 0xebe2d883af0a79 0x21025c5c5af0c71 0x7c25c6c83b0ac2 0xe940f84b8f806a) (w 0x2e4e04f80d89723 0x21125cac48f093d 0x137c28f4b978ae6 0x4c409b86e29733))) (q (q (w 0x2e465c884a09737 0x1b8e08280f50dc5 0x12a25cec33112b1 0x4643364b9f8236) (w 0x2e861fc84a9021e 0x16d41d685f3086d 0x1c7c29e4437924a 0x1bc37f45f3895a)) (q (w 0x1c7e37d83e68dff 0x5fa5d1c47f0bf1 0x27020bfc19d033e 0x12aa0cfc4c509aa) (w 0xcc24d4ba58236 0xd243384ba78932 0x17143224ba989ba 0x2eb623f85269757)))))) (q (q (q (q (q (w 0x40608083a50941 0x19545d7c4850a59 0x2ece30a86469763 0x17245dac3c30a8d) (w 0x2ee62de863e976f 0x1912095c48d0255 0x2ef62e18bbb89fa 0x19125dfc5c90a9d)) (q (w 0x143c3224bc18a02 0x24945d24bc38b86 0x12345d34bc58ece 0x24f649e8148978f) (w 0x12ba427c1b1109d 0x2bcc1c1493d927a 0x2f2e14c83849793 0x1e525e6c11b095d))) (q (q (w 0xd2449a479586aa 0x2f4624684b0979f 0x2f4e25880530965 0xe125eac41f0b51) (w 0x1a7c3694bd7868e 0x2d941a3818b17b3 0x4e425c4bdb8226 0x1134269852697bb)) (q (w 0x2f862d083a897bf 0x190a5f1c06f0299 0x278259fc63f167e 0x26025f2c34903f6) (w 0xacc4524be789ba 0x2fae1e784b897d3 0x130630c84c102d5 0x184a5f6c5fd0c51)))) (q (q (q (w 0x17f45e94bef8ece 0x2a36546862c97e3 0x262648a89890fa9 0x149a5f9c4fb02f5) (w 0x13fc2944bf589f2 0x2fe632c89a097ef 0x2fee279861b0985 0x106c24c85fd0c49)) (q (w 0x6d42894bfd8832 0x30062498bd297ff 0x18d2601c29b0bc1 0x4241734c058692) (w 0x19d60fd8674980f 0x302623e80a101b1 0x161a0abc64902ad 0xf0c1f94c0b843a))) (q (q (w 0x1104221863e981b 0x304626f851c981f 0x268a609c3d70961 0x124c2594c1581fa) (w 0x4be09789c6982f 0xbc260cc47f07e9 0x11342964c1b9352 0x307e3258948983b)) (q (w 0x2cc2610c29906fd 0x1a9c1024b3189fa 0x30961b882f09847 0x17c2613c08507dd) (w 0x17c632783fb08e2 0xc94578c36b15e1 0xadc15682410b2a 0x12cc1e984949853))))) (q (q (q (q (w 0x9dc2e94495896e 0x30ae19b87d284ef 0xeba551c46f1545 0x15cc30943af8aba) (w 0x4400a8752985b 0x19ba3dfc7bf0016 0x29ba337c49101ea 0x11dc0084a6f8c96)) (q (w 0x15cc4794c2f88d6 0x26c45184c318ac2 0x249c08d82e69867 0x96c1848240986b) (w 0x1cc261bc6290c4a 0x2dca398c8fd0016 0x11242e848fd8926 0x109c1de4b738506))) (q (q (w 0x30ee26e84a89873 0x30f603983b11241 0x2076414860b1039 0x1d3a414c115139d) (w 0x1b40a749cf8de2 0x1b443a3853e987f 0x71c24285309883 0x31162de8a309887)) (q (w 0x165c623c30d0c55 0x11942f189b71893 0x277c31a4c4b853e 0xeac56649df8692) (w 0x152422183d4959b 0xf2c2a5497192e2 0x9742d44c4d841a 0x19fc56e4c4f8846)))) (q (q (q (w 0x17f424f467f80ea 0x314e5d48c3a98a3 0x2fb424d4c558236 0x10ee21d853097db) (w 0x17e62d0847b0bf1 0x2672622c6491889 0x15542a0499d8c9e 0x1b662a986d88a83)) (q (w 0x163a201c4030be1 0x192c55d458f8c9e 0x29d607e8a748be3 0x10da2cfc58b0b3d) (w 0x14049443789d6 0x8dc16040918122 0xfec2444093857e 0x12445a742bf8916))) (q (q (w 0x10de22884368583 0x12262b1856f11c5 0x122e423808b0f3d 0x12ee40e80eb0975) (w 0x2aee08189431349 0x612541ca831719 0x192c4ee4b4f989e 0x2ebe3278bae971b)) (q (w 0x18b262bc6171349 0x12042984c59883e 0xec408784aa98b7 0x317e18282e498bb) (w 0x14f2630c2670a7d 0x46c0a54c638762 0x28364738a0c98cb 0x18b2633c6150c0d)))))))) (q (q (q (q (q (q (q (w 0x2ab2634c5a3066a 0x27742e2825b186e 0x18942d08a0d09e6 0x207c4738b31130a) (w 0x43c2544c6b8c2a 0x31be1d884aa98db 0xba2638c6cd0935 0x24ec4874c73823a)) (q (w 0x31de1d4849e98eb 0x22b4474856d1171 0x1c3c305884a98f3 0x31f62e5864698f7) (w 0x239e473860b1201 0x12a2480c60b11a5 0x320608f8c7f89da 0x237a641c90111b9))) (q (q (w 0x16445334c858c12 0x10ec29545918a9e 0x299e23d852c8877 0x309a1c0caf30701) (w 0x139c3194c27874a 0x31fe08a8c7e990f 0x13a608a84e90951 0xef2450c8a10ce1)) (q (w 0x13ac4cc46f98df2 0x26d2644c81d09ce 0x180424f4c8b8c96 0x323e08a814c991b) (w 0x324628f840d0a39 0x278a504c81d1411 0x207432f49e3903a 0x198e40e86628cbf)))) (q (q (q (w 0x2802336c81d0cd9 0x20743354a01903a 0x1afe40e86be8cd7 0x1aea360c81d0d81) (w 0x207433446bb903a 0x1ade40e86b68cd3 0x1a1211ac81d0469 0x20744cc4685903a)) (q (w 0x2c9e40e8b269333 0x2b7a190c81d0641 0x20740014adf903a 0x2c5e40e8b168007) (w 0x2e824a9c81d12a5 0x113c4cc481d903a 0x324e1a783829743 0x325633586a90405))) (q (q (w 0x21b6435855510d9 0x1d3a383c7070e51 0x10c41d985b91402 0x19ea394c91713d2) (w 0x178233dc0750cbe 0x443af4c9788be 0x1d7e46c80150016 0x2c9a46cc66d07f1)) (q (w 0x32661c18387067e 0x326e22783ad07c1 0x65e0c181970309 0x327612e825b0309) (w 0xe32505c1d91415 0xcea64fc25b04aa 0x152a650c237047a 0x1c2a651c20d07a6))))) (q (q (q (q (w 0x16e2652c4db09aa 0x3ec2504ca784ce 0x9c1f74ca9874a 0x127a013c3a50942) (w 0x7cc52643ef820a 0x32ae02683d4949b 0x32b638586f10779 0xf825eec3d317b9)) (q (w 0x46c33c4caf8762 0x2a260398a889963 0x28a237cc66d0df1 0x28a62a782f10756) (w 0x12a2659c60b1419 0x47c2c94cb5823a 0xcc0718394996f 0x38e08d85928067))) (q (q (w 0x26622c9c33d0c81 0x249448b4cb9868a 0x1b540fd89ca9977 0xc6c4cc49cb8ee2) (w 0xcf408482f0997b 0xee409084aa997f 0x330e08a891e9983 0x184a662c0730455)) (q (w 0x1b043aa4cc79396 0xd2440986389993 0x31ba409c4dd0236 0x134c5cf4ccb924a) (w 0x33361d48498973f 0x26624ecc9d9070d 0x323a667c59d0b36 0x2602349c3850d26)))) (q (q (q (w 0x89c1c349839306 0xec44e88a5e844f 0x3346011800293a3 0x8aa5e6c4dd1799) (w 0x1502669c1e10522 0x14820fec1fd0772 0x150622a83e90822 0x1a403086630d89)) (q (w 0xd0c31a46c58546 0x335e21384a699ab 0xfa2233c06d08cd 0x46433643e980e6) (w 0x13ec4e34cd9821e 0x91c2ed413b8276 0x10542ed42478bc2 0x337614786be99b7))) (q (q (w 0x337e08d803d05d1 0xf82670c6b70d49 0xe6c671c429085e 0x3386670820299cb) (w 0x339e1a683430d7d 0xbaa5f7c9b917dd 0x252c52f4ce983e6 0x132c5204ceb8ece)) (q (w 0x33b60908a009483 0x178a44bc8970c25 0x4640a54cef849a 0x10a42f04cf180be) (w 0x14046454cf3886a 0x33d6090866c9917 0x234c4768c6b11dd 0xfe42738ae898d7)))))) (q (q (q (q (q (w 0x129c218863299ef 0x33ee0dc853099f3 0x2eba61ccc39094d 0x193c3224cfd8a02) (w 0x33fe2de850106e2 0x30aa563c337158d 0x1b41154c2b865a 0x340e2ed88fa9a03)) (q (w 0x341631a853b05d5 0x22fa683c29f0bc5 0x342643287f51916 0x1aea57cc29b15f1) (w 0x25843e34d0b9846 0x8aa686c7ab0f8a 0x176a010c01b0042 0x15a687c4270862))) (q (q (w 0x322c3fd4d118166 0x344e43588d311de 0x28c4619835f1021 0xd2c35d435f91ce) (w 0x14444294d158682 0x2c613680b09a2f 0x2384428896111bd 0x204456b888e84db)) (q (w 0x5c256bc8e7109a 0x195c44041718c2e 0x19644704d198caa 0x193432588809a37) (w 0x347468d88909a3b 0x34762de86409a37 0x2bba68fc1fb0a85 0x172c5c64d21861a)))) (q (q (q (w 0x349608e82e69a47 0xd72693c1770705 0x239c120435d91ce 0x1d9647387648483) (w 0xca24abc8e712ad 0x239c192432991ce 0x25a64738968864b 0x26c2127c8e7049d)) (q (w 0x239c19149b191ce 0x279647389e48647 0x2a558c8e71561 0x239c4d3400b91ce) (w 0x2b464738ad0934f 0x52008c8e70021 0x239c41c401591ce 0x7ae47381ea9073))) (q (q (w 0x1d0a0abc8e702ad 0x239c0c6474391ce 0xf1e47383c6831b 0x2df215ac8e70569) (w 0x239c56a4b7d91ce 0x30de4738c3695ab 0x30a2619c8e71865 0x239c6174c2991ce)) (q (w 0x239e4738a0a985f 0x1eb2505c2491611 0x1e92584c2f305fe 0x6ce0d987b70376) (w 0x1afa694c29b0bc5 0x9b44404d2b868a 0x108c64e85a884db 0x32760c28b390c56))))) (q (q (q (q (w 0x34b600580150e79 0x3272697c1af158d 0x1d4264ec3370c2a 0x34c600580150022) (w 0x3de07b81a91939 0xc7c0db81ad0f15 0xc7e20985da835b 0x9025d5c3731755)) (q (w 0xb1444f4d3386e6 0xc3c18a86be913f 0x226e046889a861f 0x31f269ac5c513c9) (w 0xac41204c7d86e6 0x58c1204d37854e 0xca40c28181013e 0x34e60dd87f08303))) (q (q (w 0xd9e1b683670481 0xf6a69dcd0d0f5d 0x2f402b4c0f981e 0x4400b4207840e) (w 0x141c287800b002a 0x1f2c3248b5502ae 0x34f62e58a30802f 0x34fe23f85810bed)) (q (w 0x1782696c0111a59 0x9a41014d418b66 0x34e669c88689a87 0x80a6a2c2f310d1) (w 0x19545314d478d56 0x352e20683e09a93 0x212a6a6c2b50719 0x1522098c1370262)))) (q (q (q (w 0xdbc61b4a7194e2 0x285650a85e086df 0x212a6a7c4d31531 0x15226a8c1250252) (w 0x16545784d538b82 0x172c3304af18482 0x1986104857f18fa 0x522339c6731749)) (q (w 0x13fc3d84d558236 0x356627f8d489aaf 0x21ec312841b0a59 0x356e30a864b0a02) (w 0x1c7a6aec5070f61 0x149a38fc437075a 0xffc20d853117fe 0x357e43d862507f6))) (q (q (w 0x258a6b0c6ef0ec5 0x358e26d8453076e 0x16ce2d981ff0a7d 0x21326b2cd610709) (w 0x5326b3c7cf0662 0x1bc14f8d69943e 0x35b614783849ad7 0x5326b7c5cf0c8d)) (q (w 0x332c34847258e4a 0x13cc27e87b09997 0x35762878d5c9ae3 0x52a6b9c3c50021) (w 0x10e41ed414b80c2 0x1b621f8c3f107ea 0x2dcc32344398762 0xcfc65c4b73834a))))))) (q (q (q (q (q (q (w 0x35d623285209973 0x89a6bbca011a29 0xbc26bcc06f053e 0x11ec2984d7b86da) (w 0x35fe27987b09afb 0xede1dc83b711b1 0xe1246cc4650bc1 0x11944ba8d81853e)) (q (w 0x196426e88dc9b07 0x361630f888d12da 0x22ea6c3c3d50a9d 0x2e126c4c8dd14ee) (w 0xcfc6954b85853e 0x362e1a78b8a9a57 0x134c26e89b51221 0x5226c6c4df1006))) (q (q (w 0xca43144d8f822a 0x27be4f784a89b23 0x2b3a6c9c3c30a95 0x365630a8641088a) (w 0x1fc26cbcd390a55 0x34b2297cd390a5e 0x1fc42978d9709ea 0x28665598a188a5f)) (q (w 0x902696c5a306b9 0x34b44bd4d398616 0x15a4484497b988a 0x15bc40f4d2d91d6) (w 0x2a4c5c0456f9012 0x2e06557883a9527 0x152a5c1c5cb1705 0xf0c2a64d9794e2)))) (q (q (q (w 0x366e08a88029b33 0xc8c197835d1705 0xbc41088d38865f 0x310662082e89707) (w 0x238a4abc9571a99 0x2e0a69cc8e90ab6 0x168c1204b8386ce 0x17ec30c8b410c5a)) (q (w 0xdac1204d4d8c52 0x367e1568a5c9b3b 0x17da2dfc5bf1769 0xd9c178827d04e2) (w 0xdac699427d8482 0x18645a08240976b 0x17445184d338bf6 0x368627f85268ba3))) (q (q (w 0x1b45924da388d6 0x369602f814c964b 0x17426d3c41b10f5 0xc2419d45d19b2a) (w 0x18966d386248677 0x89a6bdc2111af5 0x8541ea422780e6 0x369e2e985490a8e)) (q (w 0x29ca6d4c6310bc1 0x29ce22884370b6a 0x1a426d5c28f061d 0x1acc5644dad986a) (w 0x3452359c01b0042 0x308e1a3834b1846 0xe1a68acd7f0a55 0xa0c6c3497592ea))))) (q (q (q (q (w 0x2cc205ec0bf017a 0x19542fc40bf8c96 0x2cc60dc8cfc8bf3 0x16fa57cc57515f1) (w 0x14340ab45bf8af6 0x35fe2ad8a9699fb 0x2bc237cc3910df1 0xe446564af1864a)) (q (w 0x227e161889e995b 0xeda667c58b199d 0x9ec05e43b78722 0x31860ff8c60817b) (w 0x228238fc4510e3d 0x10a466b48a185be 0x14be28a852e8853 0x318a504cae71411))) (q (q (w 0x18bc4504cd78aae 0x14be32c852e9143 0x361e5678d23186d 0x1efa632c07318c9) (w 0xdac0c64daf8a0e 0x207c3fd8373031b 0x13d4293436b8c2a 0x15dc2b288f29b63)) (q (w 0x11b42e385f69b67 0x36d630b8d5e88db 0x355a2ffc5ff05e1 0x10fc2e94d5789ea) (w 0x15c10383f30a9a 0xfca103c3cb041a 0x2c64423407d80fa 0x174e6738384887f)))) (q (q (q (w 0x16e258cc1f31835 0x34d461949cf939e 0x14040ab4d359672 0x143c2e48aa29b6f) (w 0x36e62af82249547 0xefa6ddc6790d21 0x10ec68a4cc99992 0x345646e864b1b12)) (q (w 0x35ba6b4c06d1ad1 0xc1a6b7c50f06e6 0x28643154d898b6e 0x355a50ccb4f030a) (w 0x6d4298852b08f6 0x36fe61a86e49b7b 0x337c0a64dc1870a 0x1ba449386671b87))) (q (q (w 0xa3c3604dc58dca 0x1dfc41d4dc7852e 0x20fc2aa88409b93 0x158c42244898912) (w 0x15b441f4dcb8ab6 0x2e026e4c77f1b92 0x20fa557caaf172e 0x28325c0c56d0af2)) (q (w 0x13d42954b979b62 0x2fde2358bf689eb 0x23e6477855511f1 0x18e24c3c98711a9) (w 0x180c2d682f1067a 0xeac084854b0a9a 0x24944a589e90952 0x9ac64a4db189ba)))))) (q (q (q (q (q (w 0x1ee42aa87ba9b9b 0x279458782409b9f 0x207c2aa8820961f 0x15b42aa88b49043) (w 0x22cc2b088e29ba3 0x16f42a44dd19ba2 0x374e0ec81dd105e 0x18a249bc9371a71)) (q (w 0x13ac37c4d398bf6 0x209c2b3881e9bab 0x376637b83bc9baf 0x156e45c855b1169) (w 0x32fe1c18cbf0291 0x216c6edc61111d5 0x363c08a893e9bbb 0x2c1c21384689bbf))) (q (q (w 0x1e7a6f0cc910a3e 0x252c5044de380da 0x379e308885a9bcb 0x1afa6f4c93f0291) (w 0x37a26c4cce71b12 0x12445224de9821e 0x30e637b8c38948b 0xb446f5c30d0c51)) (q (w 0x37b6562898485a3 0x14a26f7c61710f5 0x285428f447388e6 0x37c60798a4e942b) (w 0x4dc6f9c07b1a21 0x5226fac2150796 0x45428f8df79232 0xcbc4ac4df989be)))) (q (q (q (w 0x37f62e085f69bf7 0x316a018c0310941 0x1b408a879f12ba 0x10fc0a781491176) (w 0x14aa6ffc8dd108e 0x25744018a771aae 0x380644688dd0cb2 0xaa61c682a9134d)) (q (w 0x15e4561cac3029d 0x218c4a44e0380e6 0x2ae46ee48638c2a 0x381e26f8dde9c0b) (w 0x217a704c3df13d1 0xe444f44e0b8c1a 0x8541e58df29c1b 0x1e842408cfa9be7))) (q (q (w 0x1e864708807117e 0x33ee32a864911c1 0x339c1c18dab0709 0x383e083849a9b57) (w 0x1b7a428c60d10a1 0x9cc1204235846a 0x185c4bc87b08dbf 0x82c4b84e118bfa)) (q (w 0x261452b89108417 0x384e22b85da92e3 0x339a6efc4ed1bbd 0x77461b4e15852e) (w 0x29c455f4e178bf6 0x29c619e8c371c2e 0xe1270bc3d10021 0xcf4188831919ba))))) (q (q (q (q (w 0x42437782f1197e 0x1afa65fc6990292 0xe1a66ec3110632 0x105a70ac3831c2a) (w 0x105e2cd839d08ae 0x321c1fc859b1c25 0x384e4928c3a8b37 0x2de220cc4190751)) (q (w 0x38662d089790bfa 0x185432585011b0d 0x3854118830e9b0f 0x8c626e8c391b56) (w 0x28fa03cc0791a21 0x46c38d4a3f81e6 0x36ae1d18d569a23 0x344270dc4090b51))) (q (q (w 0x37ec4244e1d89ba 0x384c3484e1f9012 0x2f9e5f387c69c43 0x23aa711c373186d) (w 0x2ec2712c6110c1a 0xa641154bb18372 0x541cb849e9c4f 0x101c008800b078e)) (q (w 0xe461c884a6878f 0x129e03083b3123d 0x321c56d834d0e51 0x1ca626e844f103a) (w 0x2b224ebca5313ad 0x294e039857714a6 0x2dfa714cab910b5 0x36925bfcc2d08be)))) (q (q (q (w 0x4642534da58232 0x185c24789ea894f 0x2e961d58ba493d7 0x1d9a715c11b1875) (w 0xcf461a4e2d9646 0x1504394851e9c5f 0x137457387030e76 0x1ca6186899a8a83)) (q (w 0x3622718c6910299 0x385414d83190622 0x38ce1a18b269b13 0x1fa43ed8c8b0f91) (w 0x192c4494e358fa2 0x2e41b982849c6f 0x6042e58209054a 0x180c5db4e398356))) (q (q (w 0x28ce08d8a329c77 0x1cc22f8a950299 0x30b45ba89f49c7b 0x390627384a89c7f) (w 0x2b620c0c1ab0301 0x2b66648851f160e 0x18c256804113f5 0x8c35943b38766)) (q (w 0x13344cc40238aee 0x117c14d89748aef 0x1e346f987ec8d67 0x390e14d829f1076) (w 0x391614d829f0f19 0xf442a7844900ad 0x391e05980d08893 0x2532103c57f040d)))))))))) (q (q (q (q (q (w 0x12a24a6c355023e 0x2286276811f1142 0xe5c724c3930931 0x392e0058015080e) (w 0x101423d8e4d8022 0x19544c785310876 0x2d0e3608b429c9f 0x18b430c85a312ad)) (q (w 0x2d3c31549578c52 0x255e4ab8802969f 0x522728c1fb0cf1 0xcbc4bd4e539b76) (w 0x15ec22083d4865f 0x7640ee8dd30a9e 0xec42f9497b801e 0x32ec37d45f39176))) (q (q (w 0x53c65d86909cab 0x394608f8e509977 0xcbc2de897b1771 0x2ae2197c6150c5e) (w 0x207a4bdc959065a 0x182c4714e578c16 0x396630587fa91c7 0x2c9a72dc11b140d)) (q (w 0x10cc01f80af0d0e 0x62c0c784ad02b6 0xdfc34f87210532 0x394454f86e50da6) (w 0xfe1a3811f03f6 0x256a057c9270fa9 0x56e22085910c02 0x1ec42c8c48f12b5)))) (q (q (q (w 0x2d145aa882b02b6 0x311413c86151772 0x1cc24188ba82b7 0x1f0c0e7814d004a) (w 0xdfc14c879f02b6 0x23d4622827304fe 0xc9c4f28261007e 0x20ac47f8515061a)) (q (w 0x2d5455d87e509be 0x1b941a3811f168a 0x223442380af0d22 0x257c4018ae110e6) (w 0x1bc45d403f90b6 0x1343b2415b8f3e 0x2d546ae815684e7 0x123c30342799056))) (q (q (w 0xc9e0ed81dd080e 0xdd206ec0dd17b5 0x388a1bac2370472 0x28741f344838c2a) (w 0x1cc630b87308e43 0x1d961d881fb144d 0x12824afc33d05cd 0x18544a4887b083e)) (q (w 0x289e00a8106943b 0x289a5edc1c91c9d 0x11ec1e38a278016 0x263c298843b080a) (w 0x35765ed83310712 0x3082711c4f31771 0x71c401879f069e 0x323a610ce4f1b7a))))) (q (q (q (q (w 0x397645d8e5180e6 0x2eaa72fc1fb12fd 0x182c41f4e618a1e 0x2b945c7849e9cc7) (w 0x37fa732c9a10bfa 0x255a6ffc3551b5a 0x255e415837b12ba 0x399e2c7899d064d)) (q (w 0x25142fe841f163e 0xc0c07e895b0942 0xc9c69a4e6985be 0x2d5430a8c69017e) (w 0x187c3058c6a9a6b 0xbac0f9835698d7 0xbdc4394357823e 0x149c22083571cd7))) (q (q (w 0x1b9423885c7124e 0x24441a78c210f62 0x1804247830d0b42 0x2fb44a2858f1006) (w 0x211c07e8dbd12b6 0xd5e634882b161e 0x13b408a893f1cb9 0xd8e1b18bba927f)) (q (w 0x30863dd8cd70f65 0x10144a285a1078d 0x13cc0be8a26878f 0x289e5aa89850b1e) (w 0x5a400380f518ed 0x36dc659848f17f6 0x2c3c11e8abb16aa 0x3f41e3416998d2)))) (q (q (q (w 0x5a60b48b1e878f 0x5a469f85c5163d 0x5a66348b0f054e 0x144c24781530935) (w 0x9cc1ec4153836a 0x35240e6827f0896 0xfec27e8db70c8a 0x2c3c2e384710802)) (q (w 0x17dc2be8b1f18d2 0x128c58782a70b8e 0x20ba139cc6908e2 0x2aec1808273017e) (w 0xca40e642739572 0x226c15382b9134e 0x1114220882f1a7e 0x263c5d6899d1b46))) (w 0x2e9c666427384e6 0xca60e4891c84ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,77078356138400933590827036),(16,10920940892388331790341),(17,34155733401252737667211269),(18,515044718053547161499015979150),(19,114362699792517),(24,13154689157),(25,7342691439533838475398),(31,348491518001453005637390736557018165469236),(40,105014636109975),(60,59848063818106017361830023),(62,8560226109437932413063),(72,900812294652559497),(73,1080969475564830864),(75,815204864639705113),(84,7748533334249726804125),(87,1860034479222349855),(88,9961593115210722435078),(94,69823804974946434722029711),(95,1148557009375469775),(96,113260906021007),(110,28412155085388391460806675),(111,12885893184),(113,4685864843627626627097),(114,7932901679850289528979),(118,58035376132517816909856805),(123,9408978987814069969049),(128,13490167941),(145,1400689309610598431),(149,140202162249881),(151,122060220588185),(152,824246153117728888),(157,123709488029855),(160,963859941059395735),(163,1950072384023330824),(165,10330505457795518857223),(169,76775091584782500365607065),(171,77078356138423475055640735),(173,900799098364567561),(178,8080520668986331078804),(180,42540427911502140419319502796496027769),(183,1589840493758914615),(184,9372085538152712339582),(188,14430085321),(189,999917328266420359),(191,8227964015537009361036),(192,76470978287233507569860753),(198,42540468506039465743199196474737180831),(203,8228094621026117386380),(207,563003285842878486),(214,725166955476254736),(217,869283245211238424),(224,1024120),(233,227053312335894),(234,1139531116677685405),(243,10773132750418941878276),(244,235851754471504),(245,5132046386947922168615372374401169),(248,94569275629700),(252,15975303740284385574934),(254,108203325431501441642864647),(257,10847144907794660253702),(258,10847144912193109417990),(259,5152326320369263705272777752772743),(261,574474002033391393988452622470),(267,819750800968704134),(268,1035923583082487942),(269,1035927981531652230),(271,14429618245),(275,22065294554938933353062420),(278,100067437764742),(280,31243165790062034667771597465085746602278830645254),(281,62871559003799854209179781),(282,311992928758686608703401328670),(285,633898146676441616215547707565),(288,102266259734690),(291,13577312605488242360365),(295,105015844151461),(310,8264708866751091703860),(313,42540427911502140456262530537400246359),(315,1144046262788145329),(316,77380661434357068076408952),(318,348489191426448074502500003894478792548502),(319,14094532808),(329,572008834085142576),(330,1441187618913361937),(340,633901771793504325789705044113),(345,991299),(346,1085473625552068770),(349,67103316034419602213765266),(351,1080987069898621072),(352,1482899),(356,1126024165750956215),(357,137454121574547),(360,5192923331756739175923877113307156),(369,2398355982998929981462),(375,8855401035659521876039),(381,84116263829544),(387,4685968442362645954608),(389,75564874335441879278280861),(391,14905446628856040955950),(399,111225344864159681416372293),(400,307041168527758110209454997532),(401,1139516821281816738),(402,851279847053607069),(403,137452779569315),(404,1148541613997826201),(407,77380661434357071432302785),(412,194072325898302),(413,7084410015749225414812),(427,42540427911502139496923743516950716481),(430,1148524020670759074),(431,77380661434355418943291456),(433,77380661366794279317938351),(435,860288145685758111),(437,633902378470253107180976504862),(439,77380661434362016550019234),(442,864796144030818462),(443,1144019871287656606),(444,1035950524204638342),(448,2398355985748178894870),(455,1459221259950268420),(456,188022797295683),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,626461136084909589234153734276),(464,12027664488512367419431),(468,112163609419908),(471,1612350795918467145),(473,6936863888217669286326006142279687),(475,262474421489161483201370275844),(477,12027736550504854511622),(478,12027736546106405347334),(479,13503584176538181550126),(483,77380587593318337531519129),(490,963883583378350214),(491,1035941177416278150),(493,1035945575865442438),(500,99135754491495030840434713),(503,115461875736709),(504,70126184003803232857030790),(508,15053020595190753755202),(510,923326993851793540),(513,9408974517204690936015),(514,1794248),(515,119860593524899),(523,129661463572743782413180940),(524,114912388489348),(532,188022327484495),(534,108312969494662),(539,15237582624165011775561),(540,108203546837467422882717769),(541,140752589545632),(543,10330933351990343966740),(548,69823804943402543954854023),(563,6815127335798129937043953392230409),(564,2271892346101135253292025345753104),(566,77380144830928721678827695),(569,1013431975841890449),(577,9445881522745309937823),(580,126455112474729),(581,905298849701363728),(586,8523395679379461947524),(587,72544293883936524698296489),(590,115461875736729),(595,423386198627786759),(605,14942159953224739758086),(607,1860038329325281306),(608,1139548704904274066),(620,12214804534),(628,1540281106178498585),(634,1153045214363123871),(648,106115019604022),(653,16912416869),(663,626465669482932653703718944798),(665,1884387),(672,2630048225703114755991216331392294082327467280043341840388),(674,7464553207368493329081662366416943),(685,8855473093254163800136),(693,7584161833),(695,92369916469353),(699,17614238568165740544017971682778382365),(711,9408979020803848028308),(712,14698324121),(713,1153061709118554175),(714,1148555905367113890),(717,37272551695187691657453164375678201947836954255426),(719,307042076661112988414421516332),(724,131957301805228),(725,138554371571884),(729,13208377720715449131055),(732,13503521126143398363182),(733,1261038134985170951),(735,1085494518957596873),(744,77380661434356521609183406),(745,122113314269300151913152556),(760,1148557009308360914),(761,495212287547492676043396538390),(764,9335137996365679403184),(767,1130507972356915350),(786,1153060609606942929),(787,1396185707835744278),(815,1751936540138848260),(816,77077544396104293640642719),(817,1769950938648330244),(818,77380661366798129219485894),(819,3449113),(820,1751958533056086060),(821,1823994134176776196),(822,1842008532686258180),(823,99516138307731),(824,188574767759422),(825,31435871731111196889497625),(826,314467903397401868480129982505),(827,11843318661460032880688),(828,227052842434582),(829,178283314408939000453610389508),(831,1260136399559269751729759626670037723579990020),(832,1139516821214314617),(833,1585329197751697485),(834,519972560299795235629690440237428496515116),(835,3318031),(836,3481873),(837,3547409),(838,122408425186410819356295234),(839,127008492937417),(841,26296534932597334048186376),(843,3514649),(844,3547417),(845,62870636590030026458628232),(846,3383583),(847,3514655),(848,3547423),(851,3252519),(853,3350823),(855,3449129),(856,3481897),(857,34155733495842075348271145),(858,3547433),(859,1769972931565568044),(860,2287643984011888607240),(861,1783483730447679532),(862,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(866,152458630924802334858062705820768063848457),(868,11252991316006586122306),(869,14362771542),(870,896315842521899142),(871,3449143),(874,3547447),(875,13208337187766832390185),(876,13208440776058035019846),(877,31133566412661804285370376),(879,860289795288826018),(880,99135754491495030974652441),(881,815243901531111464),(883,3121473),(887,3547457),(888,3252551),(890,3285359),(891,3318087),(892,30830486416546749686530052),(895,314470925933311835585707712529),(896,3481929),(897,3514697),(899,12876304794493026664514),(900,14942340130748496445506),(901,14610298737421724516418),(902,3318111),(903,80273342496868),(904,900800198816596040),(905,279253415144636424),(906,1134987379439861884),(907,71937838568131166416920721),(909,227055460081686),(910,3449175),(911,38387564205347329960124424),(912,31435023117833409453539336),(913,1143994578694602878),(914,31435023117832309941911560),(916,792359005287501339999247769665),(917,2555846082063747991168796903096350),(920,9335183036758724542576),(921,963850593599782998),(925,3514721),(926,819735405523927094),(928,3416421),(929,9408924975956904779938),(930,3137895),(931,3481959),(934,2064504),(936,1035908187637710950),(937,684627416702812184),(942,3481969),(943,1008926177124515936),(946,3800421132487614603286),(948,3449209),(949,1657386792460812368),(953,8892371098750474723463),(954,110511791440006),(956,2629929),(957,1148548761762881695),(958,3137857),(959,109959283810345),(970,1396185707164459033),(976,77380623968832046072315920),(984,119860593524856),(991,981897982155882520),(1002,1396163717603188767),(1031,2056388),(1033,38387453493357689371549721),(1035,210015244132399),(1038,56826646987983072070380302455355416580),(1040,126454776930409),(1042,69824827285535),(1044,572004985794191385),(1048,1044947826982305928),(1052,1148541615004549255),(1061,80273342496888),(1063,7416307274094698725521),(1064,123157382897760),(1073,140754603188397),(1078,1035927977974374454),(1079,7121280982050014674960),(1085,1153060609606942924),(1092,153941627314184),(1097,140754468864148),(1099,544992733879058492),(1101,8892344063958369771673),(1103,633902378470167539337812926622),(1104,572004985794387999),(1105,1144046255204147305),(1107,1153060609002676412),(1108,1080963974248079414),(1110,109959283875945),(1124,981902380337037398),(1132,111225344864159682556985361),(1137,15436030054),(1139,1040433780048076967),(1148,1144040757646008425),(1150,140202431144134),(1152,15033376864),(1155,1761476),(1162,1441187618913443871),(1163,1540287703718486089),(1164,2892057),(1165,1720444882952577055),(1167,3468379737509561810952),(1168,3579060201952221798408),(1169,1148536116574019785),(1170,3383639),(1171,3383607),(1172,119688342092277903713206338),(1173,154485544902678),(1174,279253415144636436),(1175,105785658223679725256687646),(1176,2398346971949840908308),(1177,1071984270166614182),(1178,1720444884228038718),(1179,131956831363177),(1180,1153061708313116883),(1181,2064505),(1182,3468379737509561810964),(1183,60450976994205967753404441),(1184,423386195406536712),(1185,2056340),(1186,140754468831380),(1187,1153054010859307215),(1188,140754603188460),(1189,3383679),(1190,572008835561480223),(1191,1013428127551529110),(1192,118210990350469),(1193,14647012062339038109700),(1194,99510097608728),(1195,633901773564405267661885014046),(1196,140204712665276),(1197,14094344345),(1198,725145517147291678),(1199,170437120548886),(1200,140204712665269),(1201,3579091736498750930966),(1202,1761301),(1203,1148557008301367469),(1204,633902378027486230457500319903),(1205,58035376132517817715196052),(1206,1157494381789249600),(1207,436900847076171846),(1208,945862662874002731194011623455),(1209,2892097),(1210,3579091732649453518896),(1211,77380144655278989489987729),(1212,14094541001),(1213,140204712665209),(1214,8228216240753963761694),(1215,13208332683068834390054),(1216,1720444882952658999),(1217,4685896368825488039984),(1218,140204712927420),(1219,1035951067718557792),(1220,391848905736118303),(1221,84122639171612),(1222,13758963860),(1223,1153054010859135136),(1224,999917328870793417),(1225,34156213174255431560249392),(1226,84122639728692),(1227,1143998427991883828),(1228,262470492037476332793191841836),(1229,792359005287501339999246753852),(1230,140203907621071),(1231,7933005284632488460420),(1232,1153060609606557877),(1233,1761428),(1234,1153060609606459549),(1236,175934678769712),(1237,1148557009375576286),(1238,112713432014995),(1239,1080947481573662744),(1240,1148522920622260386),(1241,7895931627206777421888),(1242,9445881522747390484639),(1243,544992733879042096),(1244,3383655),(1245,1139532766213980314),(1246,9445881507353287975065),(1247,1445725306958438462),(1248,436900847076171798),(1249,1040445326731427912),(1250,292768064666525734),(1251,14899929238),(1252,10201571352),(1253,13909417045358889328681),(1254,571992890830938150),(1255,12064675088394053337134),(1256,4685981958111276752969),(1257,1441221704109391903),(1258,3449161),(1259,44734092685409457321615368),(1260,3579091739246523285552),(1261,31435650401713008532832264),(1262,1153061709319880926),(1263,1400689310483095607),(1264,572008833883758630),(1265,2150190453584585897409895756611588),(1266,1139514621721690274),(1267,13614165527149926465544),(1268,1540300898059345990),(1269,1139532766213562525),(1270,1441221704109449264),(1271,423386197419933718),(1272,1139534965237235890),(1273,3579091739246523301948),(1274,1585329197751697481),(1275,1148548761561579679),(1276,257515709381291302889053274120),(1277,279803768023161519357078847496),(1278,153941761531912),(1279,1585329197751713809),(1280,1787965337157812228),(1281,9445602263833211363488),(1282,99135643779503741924089881),(1283,1261030437330010129),(1284,945824577541333385854440710188),(1285,402943173672859393384863905456401867415558),(1286,119860593524836),(1287,31435650392705809278074888),(1288,99136086640987943144570948),(1289,99135754459968184181399577),(1290,34156213156237184156172336),(1291,34156139369260889183748144),(1292,626470202364370312466500133012),(1293,1148538315596882077),(1294,1153061709319897236),(1295,154485746286640),(1296,14362288214),(1297,163279154626568),(1298,31433842382079911780335624),(1299,348491518001453015613058106431588732772504),(1300,56829324605287432133439569433671221335),(1301,89464348029139843910148101),(1302,1139542110049312935),(1303,11437274089914821238809),(1304,1153061709319880894),(1305,819741999438700567),(1306,1261048029516038149),(1307,12987016795678822875185),(1308,176473294159880),(1309,2398346971949840908296),(1310,1261048030589820950),(1311,846764701547470995),(1312,1585335794821341201),(1313,1585335794821480477),(1314,6567757048903082606739),(1315,1441187618913329169),(1316,176478126571600),(1317,3579082725450198794288),(1318,1071983720074371111),(1319,1212563),(1320,9408979006508586410104),(1321,99137377953605499459280921),(1322,14430011540),(1323,1720444882482896927),(1324,89464347903039054343880729),(1325,89464679944432381115809817),(1326,62870636662092569238446216),(1327,1720444884228038750),(1328,8301940165559205372040),(1329,9445818456959444705440),(1330,6936754982421794029713),(1331,9445818456959444689056),(1332,118210789040275),(1333,14430027926),(1334,9297974246605583335548),(1335,9408979025751650582687),(1336,4259790824271196971102056600763205691773304959),(1337,38387564205347329960124464),(1338,815240603264663684),(1339,1153045213423935648),(1340,9445818456958974943392),(1341,1153045214363574432),(1342,1396146124343336982),(1343,1044962122310148135),(1344,3088727),(1345,1035937876733272169),(1346,1044962122310688903),(1347,77380661366797577248817318),(1348,99139185693982980500168729),(1349,118210654806169),(1350,9445872500153832145056),(1351,1067447680156934276),(1352,999917328869679127),(1353,131952670613609),(1354,154487894032464),(1355,111225861386506744800010288),(1356,1148555358832672879),(1357,1148555358832025663),(1358,6936718953624775065733),(1359,11437373174605322436639),(1360,648584321401495593),(1361,77077544328550300773507217),(1362,1040449725516660871),(1363,8892371098750475092104),(1364,1080943082117406761),(1365,8892371098750474584199),(1366,77380661380303427791585442),(1367,1080973873006977129),(1368,77380661294708645384437919),(1369,11275640973),(1370,7379517371482253041727),(1371,12080586852),(1372,1474681),(1373,140754468380829),(1374,13209454081026391023695),(1375,115461677079162465094197310),(1376,99515802632220),(1377,544992731194359816),(1378,175934544551984),(1379,626455694996221968691066241172),(1380,99136086640987943144554504),(1381,131957301805221),(1382,968389378672681031),(1383,1153061709319749822),(1384,869296994543485073),(1385,77380661380308928101482672),(1386,65894390187793823386845316),(1387,475422778704764485921533329460),(1388,8032705751221024315005589015511069),(1389,1720444883154198590),(1390,123314603042287727034376258),(1391,168797668150216573936684183442075429158916),(1392,9408979020801029611640),(1393,9445872479811256221844),(1394,9445872482560035291284),(1395,210015244607582),(1396,1720444882952659003),(1397,1261023840260128773),(1398,1157565308946219072),(1399,911200342696349283335164002352),(1400,77075699505508196780597405),(1401,176475777458198),(1402,1157494381789184064),(1403,1441214007528095785),(1404,13577348635934729969705),(1405,968373436358566035),(1406,544992731194376200),(1407,9445881516150925017278),(1408,1396149973036507155),(1409,1720568580225638479),(1410,1445691218205073430),(1411,1585336894333083677),(1412,106115019227160),(1413,9408843898520101027960),(1414,544992731194376212),(1415,9445872475962495828130),(1416,1441221708136063035),(1417,14094344349),(1418,14429888669),(1419,19949194611138482535448580),(1420,96720817879224513078886439),(1421,1441220604597854239),(1422,153946056499222),(1423,17046683769),(1424,99135754568056224505602065),(1425,1860056469454905366),(1426,31433842382078812268691473),(1427,14905446628855839596585),(1428,3088713),(1429,70126220951332925597876358),(1430,118210654806173),(1431,1720444883154100286),(1432,1148550411231420561),(1433,31132238211059700178690070),(1434,138551350992960),(1435,72845418376549429549342860),(1436,140204713058492),(1437,76471642455593502305919128),(1438,855784546460033047),(1439,77380661420845722727334094),(1440,8892375605650314944687),(1441,277332120402588641210264829996),(1442,1148557009375109293),(1443,31434469665959508711882760),(1444,1148548762098712766),(1445,77380661434356521609445582),(1446,968389382095954055),(1447,76473782543629425476608148),(1448,139654889193573),(1449,4685896368825488072733),(1450,1153061709319905485),(1451,122060220711062),(1452,122060220317767),(1453,532345652543115231215155879944),(1454,7785372775352454250637),(1455,7895918079571503816727),(1456,106397573658627413702680644),(1457,99512513642536),(1458,1396151622303997977),(1459,130305551278212),(1460,86441664383096057816621070),(1461,1396172513696210991),(1462,1612345848116158543),(1463,7674638256168252850309),(1464,1585320400517718047),(1465,5172633491494854327299237135769750),(1466,3088737),(1467,1585320401457192977),(1468,1139548160853377249),(1469,188031454339142),(1470,9408924972108614082722),(1471,544997683829129289),(1472,92367097765961),(1473,41543060570417834259477853543242899606),(1474,111225344855152483302383633),(1475,63778253305456582278062212),(1476,34156139369260889183625233),(1477,14093884491596093440062),(1478,1148557009174143198),(1479,108313439436965),(1480,905318094377099412),(1481,62870636653085369849487496),(1482,14698446996),(1483,77379554427031422361657444),(1484,1585320400987488287),(1485,6752265023136403062824),(1486,140204712665245),(1487,1540353673946128409),(1488,17614238560735380151456110419145769004),(1489,77380144848956865694474416),(1490,1540340479806595097),(1491,1720453),(1492,12655038445049581412407),(1493,9445881516150320652447),(1494,1153054010859307209),(1495,9408924968812025217169),(1496,9335137992517187002513),(1497,1148557009174118590),(1498,1148522919883980959),(1499,9408884439714182586569),(1500,9445881521099398504670),(1501,9445881514501254799550),(1502,9445881516150522241214),(1503,9408879933364501004454),(1504,9445881514501254660255),(1505,9445881516149314142367),(1506,1697904892972556313),(1507,1761413),(1508,292768064666525718),(1509,1441187619047546897),(1510,103367843486942513972305945),(1511,14093884491596093202487),(1512,14899929286),(1513,122060220809351),(1514,131957301747884),(1515,1441187618577842207),(1516,2547999),(1517,1139543211976958105),(1518,8523395679382683246727),(1519,140752588628049),(1520,9335137999112780685444),(1521,1261048029516054545),(1522,4685936917165254303785),(1523,945862962411823154380201713688),(1524,67),(1525,8191322758109539254407),(1526,140754468438164),(1527,24093073512),(1528,138003609215111),(1529,1013428127148531847),(1530,1153061707440644304),(1531,1013423729102028959),(1532,1139548159779283125),(1534,140754468610253),(1535,628941550262556261794629034137),(1536,122060489285767),(1537,111225344864159681416273961),(1538,1720444884026400823),(1539,170434436251703),(1540,72845344589573134576918664),(1541,128108541313065),(1542,8560329696078257004680),(1543,77380661420840224095264902),(1544,1585320401323089951),(1545,69521425950599287018160262),(1546,14429888665),(1547,122060489285782),(1548,8892375602350102446216),(1549,96720817879233314876301360),(1550,1153045214564450385),(1551,140204713017569),(1552,886434588742342355112417746968),(1553,262474118335261271873208705030),(1554,9408663734191356371094),(1555,936859236700397701),(1556,631422264494694302494345109649),(1557,1139514621720789020),(1558,206716307120201),(1559,1013429776953188487),(1560,1080990362527146057),(1561,77380661434355418943291554),(1562,1860034479021023257),(1563,9445872513896787853474),(1564,1002834798742294250698641571846),(1565,1540300898059345942),(1566,31133418915280303409061913),(1567,1261030437329993745),(1568,4058752127205888016406),(1569,1153054010858741905),(1570,1148557009375518910),(1571,139105000063037),(1572,139104999022653),(1573,7464553207366021465375787568341009),(1574,8560329705973458739335),(1575,16108069005),(1576,16845930644),(1577,4685909891719199383574),(1578,4685909891719199383577),(1579,1153060607526084765),(1580,1153060606586691772),(1581,1153045213155164305),(1582,12618036865012607426579),(1583,1396149423549374502),(1584,13208337187765825708079),(1585,13208364209916567281737),(1586,84628017435285879810891796),(1587,1148557008368713906),(1588,1153060609002479789),(1589,9445872508944623018080),(1590,1540282755445891091),(1591,1540287703248609302),(1592,945865335302799494),(1593,1396163716931960851),(1594,2064508),(1596,131954818097257),(1597,9798992004),(1598,9408965504507206557855),(1599,1540300897387798553),(1600,1540300897387995167),(1601,1835104),(1602,138553498476640),(1603,1720444884026613847),(1604,2576128491667288936085707345477676),(1605,1148557008301383839),(1606,15235317908),(1607,1261055726500126728),(1608,193520556818509),(1609,1441221704109490207),(1610,252559716987521837668862312452),(1611,111225344864159682557190192),(1612,122113314174702019414515753),(1613,99135754568063921825587268),(1614,9408978987814137077908),(1615,9445800424966601416864),(1616,864795044384989340),(1617,8560329705974398263431),(1618,119687567288493311217205314),(1619,13503521126143398363185),(1620,13490135173),(1621,963883583378350217),(1622,262474119257666047147497807878),(1623,99135754595085519656919108),(1624,1860034478551121945),(1626,1540282755446136851),(1627,4685864843627626627103),(1628,2150158270771006118245676999958572),(1629,31133308234815860077920264),(1630,20771337592410081520240230993746149422),(1631,589436189232974271266978700873643457716244),(1632,1540287703248461831),(1633,3468379737509964488712),(1634,89464347903039054343864345),(1635,38387859353261304466300969),(1636,311994441502579288907440308268),(1637,1265568125979009046),(1639,279807395833728110513388732462),(1640,20856405592772658119983110),(1641,89464348029149190027550728),(1642,1720444884026400827),(1643,13208364209366677250121),(1644,15089828501747556081668),(1645,111225344864159682288812109),(1646,14905446628856040898589),(1647,11437373169105750794247),(1648,262474118076930293647676858374),(1649,12101532538946816909380),(1650,12101951378661038481481),(1651,14905541226988472623148),(1652,1396207697866973206),(1653,1697926886091186270),(1654,119989097627488584571437060),(1655,111225344837124888237309997),(1656,10330568516986596392967),(1657,13577312602189103489072),(1658,123615875086332472095555588),(1659,67798375979968114178987276804064550971),(1660,14094852773211955454031),(1661,1157564208629399648),(1662,77078356138419626764943519),(1663,9408924972110761615519),(1664,89464347790445215033270289),(1665,111230030337156604477898832),(1666,945879886450987568304639893526),(1667,111225344855152482161532945),(1668,76472860026247664137322526),(1669,262474118076966323544475885574),(1670,7121127828872801714200),(1671,13577312604388730724423),(1672,1860038328989442073),(1673,9334620009832106082334),(1674,9408978976266580131912),(1675,106109583409204),(1676,1157564208629153856),(1677,1157564200911634496),(1678,9445881521099398504638),(1679,108202919607636518030991401),(1680,911200342696011508413698121776),(1681,9408979015306290380975),(1682,1396163717401862163),(1683,11806335077677747380245),(1684,111225344855152482161532969),(1685,14905446628856175190060),(1686,131949449257033),(1687,5132006760776668857931401534832788),(1688,1035947774888738918),(1689,626473528865958842727098843298),(1690,77380661434357071029395637),(1691,1085469776657326242),(1692,140754468757692),(1693,5608377720134768689176),(1694,9445881522747994521775),(1696,111225344837137533896097839),(1697,10847144917140509089798),(1698,1008912431550562358),(1699,15089896044747857125382),(1701,99135754550044025355288644),(1702,633901773564580931691416576162),(1703,1148555356684542047),(1704,716156463525953656),(1705,8892375605650314879142),(1706,1261055728110739476),(1707,1013432525396369528),(1708,9335137992516180377759),(1709,9408979020254092198047),(1710,77380587593328782422286516),(1711,633902076238838762861317767321),(1712,3023169),(1713,4169428084752130891798),(1714,202864257908784),(1715,9334903780586948034588),(1716,19647332181198187853430801),(1717,34154847921516098097430545),(1718,1441214007528112175),(1719,1148555357825917087),(1720,1148541615004549240),(1721,981896882443313287),(1722,1585329197751697425),(1723,2150098845719631791801134055735300),(1724,34154847921514998585786385),(1725,8523220018653901873302),(1726,1153054010859167904),(1727,111225861422538290866479152),(1728,1441214007528112145),(1729,4169401061503622692881),(1730,9482765930569507987520),(1731,9408979015306289889439),(1732,8194885799887981709009001524830237),(1733,115457101755155197461012511),(1734,77380587332062273231118423),(1735,1261055726500126740),(1736,9445872513895646904477),(1737,8560329705973861654694),(1738,1153061709319626942),(1739,76775645027646455489609894),(1740,8781695141206782714022),(1741,711634717660880919),(1742,9408699760789754757279),(1743,72845455265533977341075592),(1744,1153045213625311391),(1745,1153045213558153375),(1746,1261055727171215367),(1747,42207857218949957398989018792338055342),(1748,911162256478245234053829091376),(1749,8302039246400342188152),(1750,1265559328208117785),(1751,77077249176143168443449368),(1752,1022608598670481767612419940439),(1753,1080990361453142057),(1754,633902076238793718618304200857),(1755,77078356138425124323082399),(1756,89464680079540369936924708),(1757,154485075001366),(1759,1445703313302937625),(1760,3210026236889792905241),(1761,93702081588658444217532423),(1762,11843201538727361036295),(1763,15089945617330784911409),(1764,109962438058089),(1765,1080956277666685031),(1766,274853518764904977228000968708),(1767,1035911485299957784),(1768,126457259958377),(1769,1085495069048594558),(1770,2576118588146974635031855737389060),(1771,131952335069289),(1772,14942322109752514502662),(1773,983093),(1774,1474680),(1775,572004983512440852),(1776,479138676391006790313148821140207495782416),(1777,648584319790686217),(1778,1022576859977026962898186412076),(1779,12080578661),(1780,423386195406520339),(1781,140754468945981),(1782,11807064764182413451312),(1783,1153060608935682252),(1784,1286291),(1785,69822882498108619129757831),(1786,8523301086194899755143),(1787,194065480204308),(1788,3579060207449779937300),(1789,1148557008704118946),(1790,77380144830941916288123055),(1791,348477060091115624110446905546213695889428),(1792,9334957790799275229214),(1793,544975689837912084),(1794,180),(1795,436896994691325972),(1796,103367843486942514710650889),(1797,139650057355385),(1798,1540300898059345987),(1799,7748443244663047078020),(1800,1139548708260094072),(1801,1860056471602651158),(1802,122113314269304002955452476),(1803,1040451374381850759),(1804,1139543211977056457),(1805,131957301542989),(1806,15237582615368918556697),(1807,9335092938925103104040),(1808,1265581320789745686),(1809,77380661420846272550281435),(1810,53),(1811,89464347867006408698503176),(1812,1474612),(1813,12618144956902162227225),(1814,1697926882869567510),(1815,1860091655303389209),(1816,226501073223688),(1817,122106193731489567728869417),(1818,76470314042282625911210012),(1819,1148557009308360852),(1820,5172640916412756172437958048252049),(1821,9408884439712907468979),(1822,34155733495842073737371670),(1823,544997683829112905),(1824,1540300897656692758),(1825,38385170475240106985038178418990391326),(1826,756683909819277361),(1827,62870046294216368882516103),(1828,945844991988646020),(1829,119860593524870),(1830,14631420108),(1831,139104395993248),(1832,10330568534579856269337),(1833,247718871904206868),(1834,1481740908562669641),(1835,1335417),(1836,10604191774),(1837,10330568524684251570193),(1838,84632186611133312842063897),(1839,108202661339699891323461673),(1840,9445881516149314019487),(1841,11275280424),(1842,77380587377131809643233428),(1843,77078356178966320015573140),(1844,42540427911502139902810668180456808503),(1845,99516070953014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742545,get4 s2742545 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742545 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ca1ecc0fd1439 0xec4339444583f6 0x44724491d83f6 0x3ec0778bfd080e) (w 0x224c2988db50bfa 0x21ea07dc1c91abe 0x182c47447318e62 0x5c60b8887a934f)) (q (w 0xd8a5fdc1c90875 0xbbc33943638b9e 0x153a177c4a303f6 0x84e2e6821307a2) (w 0xca630a86250651 0x22ea2adcc310ab5 0x2fec07d45cd923a 0xe3413b854881f7))) (q (q (w 0x31de23b85269863 0x32ce61a8691191d 0x185431482d91439 0x34fe2fe827e999b) (w 0x357431686290b42 0x35761c485309a93 0x31626dec6290c4a 0x9fc24c8bfd1aba)) (q (w 0x35266a48dbd0bfa 0x34fa6aec4711b41 0xe5a6d0c62517fa 0x36b46c74dbd880e) (w 0x157c45a4dad868e 0x21026d9cdb31172 0x36cc422883b0aba 0xcec65085d09b67)))) (q (q (q (w 0xcee4c2886302fa 0x1a442a689251749 0x46c35c814d03e6 0x1ae66348b0e8ba3) (w 0x24725d2c4ed1985 0x39846ce4ca18aca 0x25ec06f4cc39786 0x39261868b389b3b)) (q (w 0x39b6506850702ad 0x2bc3fd836b1786 0x214c5c086130ece 0x2d54305881f1166) (w 0x10146ca8a0c86d7 0x21ac4298b451362 0x36741b5860b103e 0x2c9a1b5cb550c1a))) (q (q (w 0x46c0a64d9d8e12 0xab40124e6f80e6 0x98466e4025846e 0x1c246348b0f1932) (w 0x1474648844f098e 0x337464c4e718a3e 0x39ce26685209933 0xa241c24e7588aa)) (q (w 0x326664c83451cef 0x389a73cc0eb19b1 0x1ee2713c1df00e2 0x1dc434c82ff1cde) (w 0x345c5c0883f0c26 0x33744db4d1790a6 0x1c2435c8b2704c2 0x324428f8b07089e))))) (q (q (q (q (w 0x1dbc4a5873b15d2 0x345c44186130ece 0x2e0455d84dd0fba 0x22cc41f885311de) (w 0x234c472881f113a 0xdae1b5860d0c16 0x126c0aa8491170d 0x4941c94b879952)) (q (w 0x32a45c384a10252 0x345e73c8c3e970f 0x39be441897b11dd 0x1cec5038de11799) (w 0x1d9c3b78699124a 0x2f3608d84dd0ee2 0x27bc70e82231c61 0x1ee408d8bcd0c26))) (q (q (w 0x20fc44e88e505fe 0x1f742ea851109ba 0x39bc30688531576 0xdac1ee860b1106) (w 0x39840c642239202 0x35ea0c6c6151786 0x273c1de45118212 0x27a429d826b0862)) (q (w 0xd24090863905ca 0xa52218c4dd1876 0xa5623489990632 0x3e45c349cf9606) (w 0x207c0c68e6c93df 0x2f0c4c487fa9787 0xc342e28c3310d6 0x2d1440f8b390d72)))) (q (q (q (w 0x2d5430688531313 0x10c25e1c2230c16 0x10c649389251296 0x1d9c309822113c1) (w 0x13741a482930862 0x324458389ce8443 0x1dbc377873b0a3e 0x13744a58ae90ee2)) (q (w 0x12241088db08863 0x98421886130aa2 0x4dc638854c8863 0x35ec2e082110c02) (w 0x184c2a884891682 0x20a43fd84310ece 0x239435c82f70f72 0x2aec3ee889d103e))) (q (q (w 0x20fc110886b0586 0x183442985d507ba 0xdac3058bc311de 0xd3473b42238446) (w 0x88e111890086d7 0x902218c0af0e69 0x3ac56f49cf855a 0x46c2dd814913c3)) (q (w 0x2ae419680de9787 0x1a0634080de979b 0x13744a68e071611 0x1e946aa87f0929b) (w 0x1f044ff87889b63 0x30fc08d878e9bc3 0x1e3e26e8de10292 0xaa44378d550f4d)))))) (q (q (q (q (q (w 0x1e3c06181b7071a 0x18a430c894d1b62 0xcf424d80e705e6 0x1a644a5873b0c6e) (w 0x184c3b887670ede 0x18a42fe8ab905fe 0x1a0426e8e631526 0x30e06f8223179a)) (q (w 0x28b406a819d1849 0xb0c61989b50172 0x34ac1a088330fda 0x21ec38489990846) (w 0x114c30a8949098e 0x1f344f282971c8a 0x202442188451092 0x2aec1328287106e))) (q (q (w 0x269a0cec44d066a 0x32440ce82658536 0x1dbc39d851d0a3e 0x1dc437783870706) (w 0xc3455c8a930c26 0x32e20cec2230186 0x26d443d88330812 0x21243f682970c2a)) (q (w 0x99441b8843108a 0x134c26d84d509be 0x1bbc1c38383033a 0x2a4c06186130ee2) (w 0x1c220cec30d0446 0xe1c70a85d7190e 0x147c6488b03134e 0x1dbc39d87710dde)))) (q (q (q (w 0x137457389251c1a 0x2a4c30987671296 0x30c186819d04cb 0x185458f419d8446) (w 0x9bc2ee42a98c52 0x1c2219ac59f1332 0xd066488d89160e 0x30e419086a91415)) (q (w 0x27a425480430462 0x269c5bf8a5f0682 0x2c0c31b898106fa 0x187c132836b0a3e) (w 0x1cec3b886b50dde 0x24947068e630ede 0xaa426e8ae915ce 0x2a4c30987671296))) (q (q (w 0x10e11180c3033a 0x18a2061cc2b1acd 0x84c008419d901e 0x9960fd8c408463) (w 0x32445838b030e11 0x1d9c3b7894b0e76 0x225c309829119ce 0x26da154c4dd136e)) (q (w 0x24021a0c29b0aea 0x16bc13240438086 0x40c1c58a1886fb 0xe0c14b8d2a8717) (w 0x2bac40e438d870e 0x151466e44239c12 0x15164db8385061a 0xc34384845b15dd))))) (q (q (q (q (w 0x39ca2a2c9b70a8a 0x40c64e457588b6 0x2a45ae81848d03 0x1c1e38384d08f1f) (w 0xfe461d8d1708d1 0x324428f8b030846 0x37a211c4dd160e 0x203e28a80430cae)) (q (w 0x220c30682ff10a5 0x1934477481d8c16 0x20de26e860b1106 0x21be035839f1591) (w 0x23ec57a84230f81 0xe4465a8cf490f7 0x116c26685189293 0x25360338aea8a33))) (q (q (w 0x2f0c43582f31571 0x23bc28e8b071606 0x239444187b90c9a 0xe4443d85190c16) (w 0x24943b886990c3e 0x1dbc39d87671296 0xe4641b8a930c26 0x1d9c28cc94b1605)) (q (w 0xe2a326c76f0e76 0x220c3ee8e050662 0x203c40e83910c16 0xe2e28a80431cc6) (w 0x23ea1c8cae71209 0x2e4012480f95f2 0x207666c84aa804b 0x2b1a41bc2991a01)))) (q (q (q (w 0x2cec42f487b8206 0x1a120f1c1df03c6 0x252c39d836b160e 0x1dbc32683190dde) (w 0x184c15487710ece 0xbdc42942a989ba 0x884326c86b0c1a 0xe2c4c0864c90bf)) (q (w 0x10c32488ef09ba 0x1d9c4a5860b0a2a 0x2e0442f464d8c26 0x17541c58e630c9a) (w 0x1454021864911de 0x199c211464d8c16 0x1b9437489251296 0xa4c1a1834d052a))) (q (q (w 0x2c1c28f84690532 0x33643aa429389ba 0x253431984a90b72 0x1a64492894b06d6) (w 0xa4c39f87350dde 0xa4e154856309ba 0x109c3c0871d13d1 0xa5626e851f1606)) (q (w 0x1cd4492894b19f1 0xa4a14ac4dd052a 0xa4e14a82a91702 0x6ac0ef88370f31) (w 0x40c19b887b12d6 0x1dc435a860d10a6 0x20a43fd837b0c26 0x19343dc82930fba))))))) (q (q (q (q (q (q (w 0x1454021864911de 0xe2c472889d0baa 0x1c3a14ac60b1cc6 0x35ec120821503de) (w 0x6440b1816105e2 0xb0c5598183032a 0xcdc43d886b12d6 0x2e0470282210206)) (q (w 0xa4c3ee82950912 0x19343dc88290ff6 0x23941c5837b1cc6 0x23bc2ea889d103e) (w 0x182c28a80430c92 0xc64148838682c3 0x184c2b18a090323 0x1cdc377894b0ed2))) (q (q (w 0x1374648873f0e6a 0x34cc5c1429387ee 0x1fec12181090586 0x295c50484a910d6) (w 0x2e042b183370442 0x184c42985510912 0x24944a587690c1a 0x1f7464887350e6e)) (q (w 0x13740b083f70526 0x10c2ea864911de 0x207c1c58e630a2a 0x131c2a241618c16) (w 0x1db43ae87710dde 0x135419a42218c26 0x2bbc22982210a3a 0xe1418683190622)))) (q (q (q (w 0x2274472861f0682 0x10c1bd865b0c2a 0x182c474829b0a2a 0x1dc43778e630716) (w 0x1db43ae876f0e76 0x8860b08a930c26 0x3e607c81bd169d 0x1b7442983150d6d)) (q (w 0x46c0d583590d02 0x1c1c27484a90ff6 0x2274472861f0a3a 0xa4e18287dd0c5e) (w 0xc3c0d5868110a5 0x135426f87090ff6 0x9bc07c87b90526 0x18ac22985970bba))) (q (q (w 0xd041c2830d15de 0x1bbc14d889d11ca 0x1e643b389250ee2 0x23a43b6875d1896) (w 0x1854309876f0e76 0x196c73182210fba 0xe2c28a804306f6 0x3e630581611526)) (q (w 0x116c69484150a41 0x1db439d875d01f2 0x2a4c47486130ede 0x398c1c5860b02c2) (w 0x58632f86f281f3 0x88626a84c70a39 0x319a149c1a913dd 0x131c56e42958586))))) (q (q (q (q (w 0x2ae2154c51f0a3a 0x87417d430f85fe 0xd146b642fb8c1a 0x1c2418ac38d19ba) (w 0xd6630588b2866b 0x28021c5c11d19d9 0x335c4784423807a 0x163468144e98b1a)) (q (w 0xc0442945458b16 0xe3666e838c8b17 0x183407c860b0b15 0x16e65ba86128b17) (w 0xcd2319c46f1819 0x46c637464d8aea 0x176c20a87068cbf 0x147c1ef84ac8d6f))) (q (q (w 0x221c17e88568dbb 0x39d465286dc8de7 0x109c2638ade8e3b 0x147c28e8c91095a) (w 0x329422e8e72884f 0x19f438e8075084e 0x6c0748a010cc6 0x222c54c85da80eb)) (q (w 0x2b7c59c8959082a 0x109e30a861f0a42 0x117617e8b9d0f9d 0x2bb45a78d750359) (w 0x1f4c4268abb1672 0x109c28b845d0fe6 0x136c26a84df067a 0xc65a8b0109a6)))) (q (q (q (w 0x337c37980750186 0x5240a680e70036 0x18545f4821d0c3e 0x125c25040c38236) (w 0x30a0d6c1031626 0x1a64492873b0eba 0x1d9c3b7876d0daa 0x183469d86130ee2)) (q (w 0x18bc2c580f90c3e 0x55c0c68dae8187 0x6363d3864916aa 0x8865f482210c99) (w 0x1e8c08181ab1939 0x119422987890442 0x1bbc28f818d0f82 0x1ef43b7873b0ee2))) (q (q (w 0x184c3b380af0f4a 0x18342c587ab0186 0x109e3d38156831b 0x6b619b81ad0c55) (w 0x109c3e082210f46 0x1eac0c684d309b6 0x185407c87bd0f4a 0x1d9c05787710dde)) (q (w 0x30c309876f0e76 0x26da0c6c60d0b16 0xc33d8177018a 0x32d428f851d0dba) (w 0x1cec3b3892517d2 0x109e00d86130ede 0x1d422ec60b11c9 0x249407c821d0c3e)))))) (q (q (q (q (q (w 0x5343b7873b0ece 0x125e30987710d32 0x20043e486491575 0x36443e7467d8fde) (w 0x2aec00b46dd9016 0x18543248bab0dba 0x21640d687e2802f 0x2fa424b867d002e)) (q (w 0x109c26980af0c2a 0x5343b386d519be 0x184c3b886990292 0x30c306818d0236) (w 0x1daa00bc0f9043a 0x3a403a867b08be 0x1dbc39d8767124a 0x1d600d876d0eba))) (q (q (w 0x1dbc39d86b70a41 0x19fa24bc76d0eba 0x1f8454c849708be 0x2c0419e8e05035a) (w 0x175462580750006 0x134c26d84d5002e 0x53466f801b084e 0x187c0c6811b0292)) (q (w 0x18545f480f9043a 0x1d743b886990daa 0x183406186130eda 0x18344aa87aa802f) (w 0x1d62c580f9043a 0x137444882fd1c15 0x184c3b389250952 0x5c07c80750236)))) (q (q (q (w 0xef437b86a880eb 0x5c5f340c38406 0x1d430987671296 0x38ac58f40758b16) (w 0x184c3b3892500ea 0x182c3dc4017802e 0x37a0c6c58b00eb 0x3e40d6cab905fa)) (q (w 0x5e00b84d8877b 0x109e07c82f51571 0x2ae407c82f5002d 0x125e17a8876802f) (w 0x1ee22c5c5671105 0x155407c867b8602 0xbf4441467d802e 0x19fe00b855501f2))) (q (q (w 0x15543248b551311 0x23ba35bc67f002e 0x5c08d855518a6 0x2ae435b867d0cfe) (w 0x19f600b853910da 0x19fe3728deb0705 0x19fa33dc60b0cf5 0x1924622833d186a)) (q (w 0x315458f467f8c2a 0x63426c88e30cfe 0x222a0c6c67d077a 0x38e43fd458b8b16) (w 0x1e6411083470fba 0x176423284531b82 0x1cd40a4851f01ce 0x3e468886e50d22))))) (q (q (q (q (w 0x5c2b388e50236 0xd1402280c28443 0x249c17382e90956 0x46c07c821d124a) (w 0xb7471d8a0c8187 0x2bc431581ed0b4e 0x5243ee80e713d6 0x1b9434887350c9a)) (q (w 0x1fec33089e50186 0x134c26d84d509be 0x269c2b388e50442 0x46c62a88a30c2a) (w 0x14e41ee8301135e 0x3e449b8c791bae 0xef445480170aa2 0x2fa400b8ab9031a))) (q (q (w 0x30e2b687dc802f 0x3e635c82a71bf9 0x37a00bc427002d 0x88c03a818d97b6) (w 0x34fa110c0171a32 0xef64d082ab0bf2 0x2184442891d10f9 0x2ae435c83bd106a)) (q (w 0x5c68c82230442 0x331c67d42218912 0x2354021883d10d2 0x1ca45f643bd802e) (w 0xf1c07e84710b8e 0x397c3dc44278caa 0x1ecc3d487ad0f76 0x1bbc21383028b8f)))) (q (q (q (w 0xef41bd86130ee2 0x195435c8ab90912 0x12241108ab9077a 0x185c23685128443) (w 0x26844b082ab0376 0x2ae435c80df0557 0x3464111898f175a 0x88e11080170946)) (q (w 0x144a1dec0171201 0x163c247807d078a 0x3f44ad81b50eea 0x19545d6898f08fe) (w 0x182c6ae8b96884f 0xef4213830288db 0x884111837b1572 0xef2110ce570946))) (q (q (w 0x2e7c5d6418d831a 0x184c54082238caa 0x12240c6807509b2 0x6361de82210b0e) (w 0xdec32a89cd1cd1 0x111c14281f309b2 0xc342f285eb0a26 0x25142c7848f06ee)) (q (w 0x3f44ad81b517da 0x195435c837b0946 0x2eb44c7830306ef 0x161c0c68ab906f6) (w 0x395c1de86550442 0x8861d88a12831b 0x38ca213c01710a1 0x53c44b83870976)))))))) (q (q (q (q (q (q (q (w 0x184c3b886990dde 0x19ac08781488913 0xe1c1a18b270976 0x1dc434c86ef112e) (w 0x6ac43d45d98c26 0x198617980de8bcb 0x1d233ec18d1572 0x63433fcab905ee)) (q (w 0x278c3368cf68d6f 0x13a4669839f16da 0x7f620581fd12fe 0x5341c7811902c1) (w 0x102c0fe87dd129a 0x1cc62e82210dc2 0x1ad434c8be90762 0x252c4dc89250ee2))) (q (q (w 0x184c3b787030ece 0x31ac471835902c3 0x19f400b8e630d6e 0xef455c86551576) (w 0x20a472c438f9506 0x386403a8c6b08da 0x11fc33e8ab905ee 0x6341de8655071e)) (q (w 0x26e4631418d802e 0x35145f78d1e871f 0x346c44085af084e 0x22c41d8883d0086) (w 0x26a4323440b802e 0x335c2d6891709a6 0x26e430a88d511a6 0x1dc43b386ef124a)))) (q (q (q (w 0xdec14d865b0c26 0x20f446d88b10816 0x2abc00b88d50086 0x10e44244043831a) (w 0x1d9c4dc883f12f6 0xe3a205c845185a 0x184c3b3838f8b5e 0x346c442888b10fa)) (q (w 0x102c41d44278cb2 0x46c1be88be8817 0x102c26c82ef123a 0x26e44b082f30b8e) (w 0x17f44ad86130ece 0x634557804317f2 0xd7a177c8e31572 0x224443085ad12ce))) (q (q (w 0x220c21c8e5f19ae 0x21f430987671372 0xbbc41a88851116 0x2ae4021818d155e) (w 0x6345578017084e 0x3f444942ef8086 0x1f1c4b38c3286bf 0x171c61084390b5a)) (q (w 0x1ee43e087a70f66 0x323c3058d1286fb 0x1a640b0891d00e6 0xd640b0c6130ee2) (w 0x184c3b389b906fa 0x2ae455d8e6306be 0x10c0c68aaf002e 0xa6c6f6437d85de))))) (q (q (q (q (w 0x3f45628bec8817 0x109e14d87710dde 0x1bbc2138ded0f8d 0x2122213c29b0ee2) (w 0x11b6422883f0db2 0x1cc11081fd0dc1 0x21c417b87c118ba 0x1ad4474890d1cbe)) (q (w 0x1c0c4a589250ee2 0x26e42368be90ede 0x7f61d886130ece 0x1cc0b081e30455) (w 0x397c43b82f70f8e 0x1ad41bd801711de 0x2ae40fe829b0ee2 0x1d9c4dc846d05de))) (q (q (w 0x192c1d88aaf0c26 0x5860c6804306fa 0xbdc1258cc50f71 0x321c435840f0b3e) (w 0x10e421b8d7f1806 0xa6c0b089cb0b5e 0x1d742368be903fa 0x1db435a89b91296)) (q (w 0xec430987710ece 0xbbc0c68aaf0c3e 0x2ae4021837d0c96 0x9341c3404386b2) (w 0x300c20784290b3e 0x252c3ae8c871afe 0x1d9c3b686ef124a 0x16bc14d86130ee2)))) (q (q (q (w 0x10e02188e282c3 0x14c20f1c4bb19b9 0x28741ec86250676 0x8aa0fec6150c96) (w 0x1af4125871908ce 0x178420784290b3e 0x24943b886b51afe 0x16bc643876d0eba)) (q (w 0x92e30987671296 0x37a126c48f1435 0xf1450642ef8cb2 0x123c61783a300fa) (w 0x3f44ad8a750942 0x1ee4654860d10a6 0x10c1de860b103e 0x178203ec18d0b0a))) (q (q (w 0x1db43ae8ceb17be 0x6ec62d433b8b5e 0x31fc12587fb1552 0x2394441897b11de) (w 0x187c4d3860b113a 0x398c02183dd002e 0x1f43098767124a 0xbbc0c68dcb077a)) (q (w 0x1341f6424b877a 0xe8c1fe82ef87ea 0x1cc407a810508ee 0x20043088da310b2) (w 0xdf6449882711d2 0x102c19d8c3f0f41 0x39c6c7837d0536 0x1bbc1ee80171126)))))) (q (q (q (q (q (w 0xcee30987710d32 0x23ba1bec18d134d 0xdf4305889d02c2 0x1f4125833b0c96) (w 0x372c021861f0b0a 0x10e1de8e63031a 0xbc203ec9970f8d 0x10c4714161826e)) (q (w 0x196419480fa8087 0x6360d6804281f7 0x214a125c3170705 0xd1c125827302d2) (w 0x6d43ee87fb1142 0xdec32a8e4f037e 0x2f3c477424b903e 0x182c12581fd11d2))) (q (q (w 0x1bbc1de837b0086 0x184c3b3894b0ee2 0x9cc0b441fd831a 0x7f403a41698caa) (w 0x92e0b48ab883fb 0x1d4a18bc11f1645 0xde444d4329820a 0xbec021433b975a)) (q (w 0xcec1e2815285f7 0x393c32a8bad1136 0x7f417d807482a7 0x54c41c833a83fb) (w 0x373c32a8e19175a 0xef40fe89371ba2 0x2f120a9c0430946 0x1b5408d83491a0a)))) (q (q (q (w 0x7f63b3894b0ee2 0x20bc1788c8b0281 0x5060ed81d9101a 0xdec305881f0495) (w 0x76e021818d077a 0x386423f8da3172d 0xbd455b424b8caa 0x76c0fe860b10d6)) (q (w 0x6340a980430c26 0x9cc0b48a2683b7 0x92c3fd882911f2 0x208432a8bad131e) (w 0x76c4c385551ba2 0x6341bd8043002e 0xe320edc1530286 0x3304125c1490976))) (q (q (w 0x1f74130886b0236 0x214c55d8b0f05ea 0x192c4c2825b0c1a 0x239447488ef183e) (w 0x182c469889d103e 0x1a643778043002e 0x184c3b389250ee2 0x6340a981db126e)) (q (w 0x18345b1885284e7 0x184c13981fd0c16 0x6340a981db126e 0x197a021c043043a) (w 0x12ec51a4153924a 0x63635286a90cc6 0x105a021c04311c5 0x3854385817702ea))))) (q (q (q (q (w 0x12a43358a0109ce 0x53400d80e900c2 0x375425441758292 0x3a43ba80390956) (w 0x5240a680e70036 0x7f66e1824a83b7 0x30d2139c29d1a01 0x15fc626429d8692)) (q (w 0x2fe406f42fb8c02 0xef455c895b0bfa 0x11041bb8b2a8677 0x2d9c2938009000a) (w 0x393c1e38b7908e2 0x128417b80430caa 0x256c30085fd01fa 0xdde19d83bd1572))) (q (q (w 0xddc1af864b163d 0x225a1bbc3bd1572 0x3f401a82dd061a 0xde61a4895b0c0a) (w 0xc341bec349112d 0xddc1bc8b670c56 0x256c2fe80fd0942 0xbdc26c833b1572)) (q (w 0x399c5ff433b9572 0x19547278bad0b7e 0xb721bbc4a10746 0x27921bcc62b1596) (w 0x395c118c7750462 0xcec1d1837706f2 0x17f43028601091e 0x128c07e895b0942)))) (q (q (q (w 0xcee1de8ab90086 0x399441a8a3d10f9 0x184c3b886990236 0xcec03a865518d2) (w 0x13621bbcab9077a 0x2ae41bb83c78cc2 0x195400b8c6a86ef 0x4640a643d9877a)) (q (w 0x1cc18683fd8912 0x103e1bd83028817 0x266a20bc33b00e9 0x2d9c00283d508e2) (w 0x15345bc8c8d061a 0x128c6998b411a9a 0x10a610885c10caa 0x1c5c0848be30f19))) (q (q (w 0x84441d87ed1af6 0x53403987f48883 0xbc414281090332 0x1dc434c8897067a) (w 0x1cc1fe41998c26 0x182c1c888b30fba 0x11040cc852d09a6 0x18a42f485eb061a)) (q (w 0x252c3b8869916f2 0x18bc32a86130ece 0x66641482110b82 0x2f41c382870509) (w 0x284c10887f506da 0x2e3c4b5830d1cc6 0x153c24f83ab0736 0x10a40cc85fb0bfa))))))) (q (q (q (q (q (q (w 0x170410884171052 0x1dc437784a30d72 0x31a4309876f0e06 0xf6420782c30086) (w 0x195455d837706f6 0x66655c83bd0676 0x20543e5840b12d5 0x75c41188090f4e)) (q (w 0xddc1bd83d90332 0xcec30987710d32 0x2ae41de86551576 0x20d4632887c8333) (w 0x1d46aa83c686ef 0xcec30987710d32 0x84c3df43919572 0x18b469c86170b42))) (q (q (w 0x1d4c35c82d90c52 0xe521ecc6550f4e 0x185c2d0854f1c2e 0xb64314862d1a72) (w 0x102e35c85c10422 0x102c4048e031029 0x4141c8840f07b2 0x19540cc80e701ea)) (q (w 0xef419d8ab90086 0x16a462c849e8333 0x18b41c8c2590bfa 0x19641968ae517f2) (w 0x2ae4205c30307b3 0xb7c0cc83bd0676 0x387c63288be8853 0x30c2220c0e700fa)))) (q (q (q (w 0x84e501821306c2 0x14402784ff0345 0x327c2d38a710f7e 0x1e940d98213161e) (w 0x18b44b087a70ea6 0x185c32c832d1a72 0x11046408d5517f2 0x5c4b08bf90982)) (q (w 0x1dc434c82cf0086 0x184c3b3894b124a 0x39c2c483bd0676 0x2ae4081810501ea) (w 0x13c1bb87ae809f 0x1dc434c842901ce 0x13e0cc833b0c26 0x2c244198e0310c9))) (q (q (w 0x361c424405185e6 0x192c21341a38fda 0x3b411541b38f8e 0x3b614d8073158a) (w 0xd8625d8a350cd5 0x385466e834d1ad9 0x5d408c810f06c2 0x1fb421b8d2f0f9a)) (q (w 0x210c41f883b108a 0x5d6414837b124a 0x184c3b8869907f9 0xff630587dc86ef) (w 0x1d74407807306ee 0xcdc18686130eda 0xddc57b88b886ef 0x184c3b886ef061a))))) (q (q (q (q (w 0x1ea40d987c086ef 0x68e40481a28367 0x68c6aa8e031a11 0x1a6402181b31b1e) (w 0x32fa0d9c6130ee2 0xd841618427842a 0x5246aa810f1066 0x20ec42287cd0072)) (q (w 0x39c34c88430dc6 0x2fa40cc44298206 0x8542168ad68883 0x21841d5854b0422) (w 0x6640278a050b12 0x1ebc41a888310fa 0x18041cd8bf910f2 0x126c25085fd0c0a))) (q (q (w 0x1c0c16780430c3e 0xef419d86130ede 0x37a0cccab90582 0x6640738ab900a2) (w 0x1445f4804e80a3 0x14620f862a809f 0x3b4424419986f2 0x224c325890d117e)) (q (w 0x39c0d940ed86f6 0x1ad43778ab901da 0xef419d86130ee2 0x662076c441009e) (w 0x5d42fe860506ee 0x1dbc55c849b0942 0x3b43b886990dde 0x1d9c0278441082e)))) (q (q (q (w 0x5d61de833b0c26 0xa6c10a81371835 0x1fd445c87110586 0x4142148e0310ca) (w 0x20a414e817501ce 0x1d9c021841701da 0xb0430987710dde 0x2fa4220804f1572)) (q (w 0x249411183c6809f 0x13c03a86130ece 0x3b61de8ab90676 0xb7c20580e71aa9) (w 0x8c41bc4175877a 0x123c1d188110333 0xf642fe86050c02 0x14ba0d9c49b0942))) (q (q (w 0x67462c82f31b1e 0x39c06f8659065a 0x1a6407681750366 0x10c03a86130ee2) (w 0xef4027833b1572 0x16fc20389e481db 0x123c1818ae31682 0x386424d8b910c02)) (q (w 0x5d632a8c690af6 0x164555860b0e1d 0x39c07a8105029e 0x184c3b8869902ea) (w 0xcec55c8043082e 0x3b41bd83bd009e 0x123c1d181988367 0x12842fe86050c02)))))) (q (q (q (q (q (w 0x8540b041998936 0x88e14d8ac482c3 0xe8c413880906f2 0x12840cc85fd0c0a) (w 0x33343d041998936 0x243421387228463 0x103c16182310c96 0x53c087806d0cd6)) (q (w 0x203c6788149129a 0x10c00b81a31c6a 0x363c081810501ea 0x5e34c83bd01ce) (w 0x2e6c1788e431351 0x20cc3f682150586 0x68e08286e3108a 0x1e2a118ccdd0bb1))) (q (q (w 0x2b043e887c91be6 0x424087866b0462 0x53c0a4806d00ce 0x363c08186ef06d6) (w 0x1dc434c80e719e2 0x5c0d1880f0c26 0x6640738d8f1aaa 0x1db437786990eba)) (q (w 0x6cc03a86130ee2 0xf7419d8ab90086 0x5e15980ed009e 0x13e11f823d0d71) (w 0x15f46e982fd02d1 0xef455c8043002e 0x3b60d6801680cf 0x15fc32a847f01f1)))) (q (q (q (w 0x32ac16b822e82d3 0x34dc2e084710a9a 0x1e9c07cc6b901f2 0x239c2be86290602) (w 0x66632a8c69009e 0x354c4ad87a7161d 0x15f40cc85fb0bfa 0x1954634804f11ce)) (q (w 0x239c2be80f88333 0x3e632a8c69009e 0x3c0ee820b1019 0x170469c85488347) (w 0x68c07cc6b901f2 0x6643098767053a 0x31a4033804f11ce 0x10c251857d0caa))) (q (q (w 0x3b400b8ab9077a 0x2ae433d801680cf 0x19e03389a68333 0x27942e58593112d) (w 0x201c3f586150c96 0x7f43f441a3861a 0x6b65f4811b120a 0xd140d6861514dd)) (q (w 0x24540d18897067a 0x1b54377830d066e 0x68e30987710d32 0x19c0d18985163d) (w 0x3b455c83bd0086 0x184c3b3829d0332 0x34f2033c19901da 0x279417a88770c96))))) (q (q (q (q (w 0xcf444b41418282 0x50c251830d0282 0x5044c284968283 0x19c17a84d88283) (w 0x1d4a033c0171572 0x124417d83a50602 0x8ba0ccc49b0942 0x11ac2f8827705b6)) (q (w 0x1fc17d83f30a9a 0x1d4c0b483cb041a 0x3f407a81050f4e 0xc9a0ccc57f0332) (w 0xe8c3ba81d91b26 0x12842fe860105f6 0x20320d1c57f0936 0x81a0d6c16905ea))) (q (q (w 0x1f440ed807f0212 0x14e440687f10e7a 0x68c0738d8f07ba 0x6b417a862f0086) (w 0x4140818d550282 0x24940d180e701ea 0x184c3b887670d32 0x5c07680670332)) (q (w 0x5e1de80431572 0x3e440f856d1029 0x3814634804f11ce 0x128c63c86551b92) (w 0x5c2a883bd0086 0x5441ca8aa680cf 0x263c3b9877501de 0x32a42b78a930caa)))) (q (q (q (w 0x15341e586cc81db 0x17040ba85f704e2 0x2eb423f86b90556 0x2a4c0768655131e) (w 0x5a2076c5510ade 0x5c55c80ed1cae 0x10c1de80670946 0xbec2f888a281f3)) (q (w 0x182c348870f053a 0x41407a80e71aaa 0x68c07c82fd0b16 0x128c00b80ed0332) (w 0x10c1de8ab900ce 0x50417a88a88283 0x19c55c80ed01f2 0x10c25183bd002e))) (q (q (w 0x10e32b888c802f 0x2742033c0171bb9 0x22ec47a89091b0a 0x3b6021861f12da) (w 0x216c07cc0171bb5 0xfe4263896e8283 0x54665d80eb19b2 0x144a0b4c0171119)) (q (w 0x17f40da827f07f6 0x36d46af85270a62 0x9e401f41759b42 0x39aa01fc2cf002e) (w 0x223401f89110cea 0xec446e87c305fe 0x66600b8067108e 0x113c22a8151123d))))))))) (q (q (q (q (q (q (q (q (w 0x11144398d8d13b6 0x211c3f2855900e6 0x237445288ff11d6 0x19c55d83b1002e) (w 0x31cc33541998332 0x18c37786d51932 0x397c36d874b00d6 0xa6c17b887303f6)) (q (w 0x22941d882ff111a 0x242442388eb11fe 0x68e55d80170fca 0x11144ed8d8d10e5) (w 0x117c0d187c300e6 0x5c46e88471212 0x19c0cc8db30762 0x17940a887e48333))) (q (q (w 0x113c22a84610f3e 0x1cc401891f13b6 0x21cc17b87c3187a 0x24442ac84dd0cea) (w 0x229447f88eb108e 0xec4033864911ba 0x5c0cc80ed06f6 0xf8429a8d2882a3)) (q (w 0x1ad43818757044a 0x397c3a587491372 0x21cc14d83b103f6 0x1c841b88b3c8347) (w 0x30f4039880313f6 0x68c16182f70f86 0x211c484865b08be 0xec403388dd11d6)))) (q (q (q (w 0x5c0cc80ed06f6 0x1a12076c1511b66 0x1bb419a4151889e 0x5c07688f48333) (w 0x5a2076c0171176 0x19c3e1835717b6 0x9f20b4c01701da 0x42472a86e1089a)) (q (w 0x31a40278559123e 0x2e9440182c31056 0xec40398ae11222 0x18c466b404f802e) (w 0x1bec37789b9070a 0x336451d41a38e0a 0xe7c38483f919ba 0xa640d18221073a))) (q (q (w 0x13ac2738bb10f3e 0x2e94401804f09a6 0x2b841798911111a 0x5a403985cd10e6) (w 0x229407686b904c2 0x1f942c3882b11fe 0x23ac2ac80671576 0x22ec47a83b1108e)) (q (w 0x134c2f9404f802e 0x200c56785ad022a 0x259c64589b11866 0x6e460e41699056) (w 0x68c401879f0dc2 0x27445d286ff09a6 0x223414d81691222 0x1cc2e6887305e6))))) (q (q (q (q (w 0x13c1af89090f86 0x211c47a85590762 0x3b400b88bb11d6 0x339c31a404f80ce) (w 0x115c228859d0e12 0x1e0c60185dd190e 0x10e44dc87470eae 0x2424488829b0b5e)) (q (w 0x211c47a888d1b66 0x229447f88bb11d6 0x13c32c86550c96 0x379a027c01701da) (w 0x46c4a040ed802e 0xbcc3e1887300e6 0xcbc48884dd05fe 0x5a600b88470946))) (q (q (w 0x27a434283df19a5 0x113c492894b0d5e 0x147c64886e50dd2 0x9840b78e71160e) (w 0x229426e85710d72 0x2aec3f2882b11fe 0x170435c416f802e 0x4544a041a39056)) (q (w 0x6ce710814c835b 0x6cc0848d7b0d71 0x1f0c03981ad1006 0x5bc43982c305ee) (w 0x223401f891109ba 0x211c475882b02d2 0x22ec0278067002e 0x131c25f403f802e)))) (q (q (q (w 0x34a45008ccf02be 0x1d7435d83b310de 0xc64188892513aa 0x1cd439b87390b6e) (w 0x117c28f8a150d66 0x15c414d8a7309ba 0x1f9455d8de682bf 0x23ac47f88a502be)) (q (w 0x19020afc0171212 0x1cfc2d686ef1352 0x5a626f8b99142a 0x2b3c2d684d31429) (w 0x200c24186150c82 0x5c415861502d2 0x5a40af891082d3 0x117c47585710536))) (q (q (w 0x21ca0afc0171212 0x147c39a82f31c3a 0x117c0b4c2ff0f86 0x211c0af888d1212) (w 0x23ac07684dd002e 0x37ec48840ed802e 0xfc0af888d01da 0x22ec41588dd009e)) (q (w 0x34a201fc017108e 0x1bbc3ae83871892 0x185414d873f0e72 0x296c3e140ed9222) (w 0x3374439826905ee 0x1ad41c283870c9a 0x279457787630dde 0x1354401870918fa)))))) (q (q (q (q (q (w 0x15d45cc84d309b6 0x23fc45280ed0a3e 0x185414d845f1056 0x1f0a076c0171222) (w 0x2e6440181a914a6 0x1d6c3b089d50e76 0xcdc31585971a52 0x23ac2b881030d02)) (q (w 0x185400b88dd08be 0x57c07687e482bf 0x237430f896d1222 0x5c42388eb0ae2) (w 0x13740b4865a81db 0x242422f80ed0c5e 0x2e62076c01711ba 0x3b40a0415f8862))) (q (q (w 0xfc00b88bb009e 0x1cc08a81b281db 0x6f40d587c31006 0x118403889d68283) (w 0xcdc3c781410f3e 0x211c47585710206 0x50626e80171176 0x276c39a83ad1bc9)) (q (w 0x5a626e85710a3e 0xe0a0b7cde50e69 0x39aa0d6c36b19ba 0x1b94492871b1292) (w 0x1c241fc8ce7035a 0x113c22a816f160e 0x13740f281e102d2 0x229447f88eb108e)))) (q (q (q (w 0x2c1c144815083b3 0x8ac6698e750a3e 0x1bb44a586af0e76 0x5462b886e50dd2) (w 0x2c1c3848ce70359 0x5a4227845502de 0x5440b4c19109ba 0x23ac47f88a503b2)) (q (w 0x39aa0b7c4dd108e 0x32d20ecc9110692 0x13740d6866b1752 0x1cec1c58ad8835b) (w 0x6b437286ed0e36 0x18c0ec82f710e6 0x229429c816f00d6 0x244426e884711fe))) (q (q (w 0x252c0f2854080c7 0x1b943768151124a 0x5a403984dd0ae2 0x1f0c03981b3021e) (w 0x14e40a087e500c6 0x22ec47f88a5009e 0x5c488884711d6 0x192402180f910b6)) (q (w 0x237401f80ed0baa 0x14d4115403f802e 0x117c14d8ac91a52 0x10e3ae87010d62) (w 0xaa2031c3170dc9 0x33a4538406b8cda 0x252c5878c9f067a 0x25743488213124e))))) (q (q (q (q (w 0x46c6ff8c651006 0x20ac44682f310e6 0x34e470287c3108e 0x369a076c0171222) (w 0x8540988d7b0892 0xdec6ef83031006 0x34e44888a8501da 0xb5442589850c5a)) (q (w 0x39c07a810505b2 0x1f0c70285150946 0x25aa076c0171176 0xf6431686290722) (w 0x4640c6820481f3 0x1abc333814d14b6 0xe1c13080e90dd2 0x3e418689e5044e))) (q (q (w 0x2234181829b05be 0xfc29c80ed07b2 0x1624484882b114a 0x22ec42387c300e6) (w 0x13c7028abb0fca 0x39c16840ed802e 0x224c446861510b6 0x3b407d817506be)) (q (w 0x23ac01f84a31212 0x3772076c017108e 0x5c5ed888d06ae 0x21cc570891081f3) (w 0x25c418689151926 0x1a4434b894b0dda 0x2ec455040fb9cba 0x250437684d3070e)))) (q (q (q (w 0x35ec084814d0d2e 0x211c18180730586 0x1f0c446882b0d72 0x50607c8e05002e) (w 0x8441b385eb0509 0x34e41818d33017a 0x504186862d0c52 0x128c44680fb1006)) (q (w 0x31a40d187c3108e 0x22ec07c8e050d72 0xfc00b882b009e 0x209443940bd81da) (w 0xcb417989571222 0x3b470280bd065e 0xfc28a804f0946 0x144440140bd802e))) (q (q (w 0x1ba4333893f029a 0x20ac18689e5070e 0x3b616188bb00e6 0x77c098810512d5) (w 0x1ac452b822b1006 0x53434886951296 0x1f0c44688470212 0x1bb458c8a5a81f3)) (q (w 0xa6c34a86970d62 0xe143188d8881f7 0x252c37587630b36 0x8ac35686b10d6a) (w 0x33644b584bb03be 0x25340a680e70232 0x3b407c80fb087e 0x15c438f88ff114a))))))) (q (q (q (q (q (q (w 0x1f0c03983030586 0x211c446829b1176 0x3972076ce05002e 0x6bc07c880301f6) (w 0x3b43f2887b066e 0xc0c16188eb0ae2 0xa6c45d87c300e6 0x211c32a8909111a)) (q (w 0x196400b864b1222 0x13c702803f017a 0xac5428a7481db 0x2c8a07cc95b0c02) (w 0x6d407c81550212 0xe1437283171006 0xbdc0ec84a110e6 0x1624415804f01fa))) (q (q (w 0x223414d864b1222 0x2f432a89090cb2 0xfc0768017108e 0xd4431b403f9c0a) (w 0x2f627c89c6809f 0x3b647d845f0a89 0x18d207cc45d11fd 0x6240a440fb8efa)) (q (w 0xa6c2af89928233 0x50627f84728263 0x18920a8c3470d25 0x55630b840508fe) (w 0x35842ef41698a4e 0x5d600b887e82df 0x1c0c0a68a9107cd 0x6263b8876f0d32)))) (q (q (q (w 0x5a20c6c05505e1 0xe2431441a389e2 0x14c20d6c6590c2e 0x55632c81ad02aa) (w 0x383a033c2f300cd 0x101a0d6c48d178e 0xcc40e28c590876 0x4c40c8907035a)) (q (w 0x29a41c941ad8cb2 0x35240bc8b4d15aa 0x19642468907178e 0xbcc0d686cb02aa) (w 0x2332033c15500ce 0x13dc4c841558c16 0x19e17c8066835b 0x4fa0d9c6010a9d))) (q (q (w 0x16d431c41c5800a 0x157465741d989c2 0x53400d814883b7 0x8041dc86728037) (w 0x7861a48bc883bb 0x199c580801b0cd9 0x81637286e9124e 0xf45b48bd9153d)) (q (w 0x31428f403b8076 0x30d43488735029a 0x108c0a6403d8236 0x1a6458082eb0036) (w 0xfe4520873f0daa 0x1aec360803d09b6 0xe1418d8313051a 0x36fc08d819f0706))))) (q (q (q (q (w 0x18ac30a865a807b 0x98c17242078c5a 0xe541cb84b08417 0x137c26789f28427) (w 0x896665814c8443 0x258a118c07315f9 0x352a11ec3b108be 0x1824416423f8822)) (q (w 0x202a138c82b002e 0x4c399860d182a 0x20ac138800f0012 0xed42a142718f4e) (w 0x359464b42798402 0x19145d9865c84fb 0xa761a886348513 0xaae29f83a10a79))) (q (q (w 0x24009800f18f5 0xace14f8386801f 0xb9a168c6d50c4d 0x1bc415542d58d9e) (w 0xbe637a872e85af 0x2f4a17dc4f717a5 0x192c0b4431789e2 0xc6e30487c482d3)) (q (w 0x17ec0284327802e 0x11dc6178e4a80a3 0x18843738af6865f 0x156455e4331863a) (w 0x4341b0838c8677 0x8ae511822a86a3 0xd5e22a84cb0a41 0x342018c0350061)))) (q (q (q (w 0x36e21afc0bb08ea 0x292452343678536 0x113c4b1437788c2 0x36ec0a6438989b6) (w 0x532100c0610402 0x6221c5c0610082 0x15e4662439180e6 0xe8632c8d48872b)) (q (w 0x2b4a1d9c4f1182d 0x159c30943b58c9e 0x2b541e0800a8773 0x32c453f84ac877b) (w 0x126a1e0c11b124a 0x30421e3c4cf1316 0x1aea1eccc350e6a 0x3ec1c242d785ae))) (q (q (w 0x101614d834f01f7 0x125409c81330425 0x103e64a8c5e8817 0x2a52208c005020d) (w 0x8b220bca0708ca 0x1562a3854900aa 0x127a116cdf70a41 0x30041eb44239112)) (q (w 0x18450043d791fa 0x16e4290442780d2 0x31c00f814e8853 0x252c49a401f80ca) (w 0x10c6272851e818f 0x10fe2e185091355 0x2d52220c0771c8d 0x17b406c44498c92)))))) (q (q (q (q (q (w 0x3960b380e488bb 0x130a208c00d0821 0xe12019c4990066 0x38b43094467848a) (w 0x11ce4948ad888db 0x2cfa241c06f0e41 0x194457f44898c36 0xe1c1a58cbc892f)) (q (w 0x2772255cb1b070a 0x18543218c370502 0x12b62278b708503 0x1b6225fc6490501) (w 0x1b7a260cd8b0e8a 0x184a128c30904a2 0xc9c3e143098af2 0x182c00b88ec864f))) (q (q (w 0x42c0888d7689d3 0x1a641c3814d0522 0xc2444b87710dde 0x44450044f18af2) (w 0x3d416e410b8216 0x144624989f089ff 0x242a289ca3915ed 0x13b4183452f8c12)) (q (w 0x3c407f8c7a860f 0x14d651c89d281e3 0xf4610a83d1177d 0x2802194c0f50651) (w 0x2eba29fc94d1b4a 0x13145d041c38386 0x1506648851d0a3e 0xba61738d4305d1)))) (q (q (q (w 0xd8a2a2c39f07c1 0x13cc0b443638ca6 0x39616680e482d3 0xc5a166c0fd0651) (w 0x192469a43178926 0x124e2c68b428653 0x21ba1c7c55d071d 0xeb41c445498ae2)) (q (w 0xeb614c8b248713 0x394a2a5c2991ad1 0xd4c105454f8236 0x88618e82208417) (w 0x10a100c1170401 0x1cc27840438ae2 0x13c62b4859a86a7 0x388a2aac47f0769))) (q (q (w 0x2ab22aec64f0c36 0x2df41da45699362 0x15b632789bc876b 0x2f4a2b7c30505cd) (w 0x1954316458789f2 0xc1e1a783068b17 0x164e3a387831809 0x32ca2cdc29f13d9)) (q (w 0x2a5a2cfc34700e6 0x1cfc28c45a18abe 0x34a2d4c6910d32 0xa645a342838506) (w 0x186c28386428b6f 0x19b465282a88b73 0x225a2e0c0031402 0x43458645c7868e))))) (q (q (q (q (w 0x1bbc64c866b0976 0x184c3b88699129a 0xa8c0ec864c8b9b 0x12ec3618ac300ca) (w 0x82c66e86690cd6 0x252c39d89ed15b6 0x45c08686ef0daa 0x1d9c3b783110632)) (q (w 0x184c1be846d0ee2 0xa6c65340658692 0x2fa44a98c950e9e 0x6cc25c41d9822e) (w 0x76400c871507a6 0x2cbc0f984d30b5a 0x2bec62f804f19aa 0xd2458087e70642))) (q (q (w 0x42447b8903048a 0x76642e8113100a 0x764032c5cd00c9 0x233c23681170c1a) (w 0x82c1be8be91206 0x1dc437789ed0daa 0x1d9c492894b1c56 0x45c03241d98c26)) (q (w 0xe62032cbe908da 0x2afc4e180150022 0x8fc31485fd0c2e 0x175456e865b0852) (w 0x1d5420483bb194e 0x1aa435586bd0dee 0x325410180190d4a 0x317c66a8b2f03e6)))) (q (q (q (w 0xdec28a81d90642 0x1dbc381830d0c5e 0x252c56d89251c56 0x45c30682450ece) (w 0x27b41058be908da 0xd2436a8b010dde 0x1941be86130ee2 0x1e6a1ddc6090a72)) (q (w 0x34c414f83cf00f2 0x1af43aa8409194e 0x6435286ab0ea2 0x2cbc0f98c950406) (w 0xc840ea8c5f19aa 0x210457d860903b2 0x23143fe88550fbe 0x252c56d89251c56))) (q (q (w 0x44c08482450ece 0x2fa423681170c1a 0x2c0437789ed0416 0x184c3b883490daa) (w 0x1e61dd806506fa 0x26342fe860506f1 0x76608183370936 0x15b2101c3c507e5)) (q (w 0x193c5d6437988fe 0xeee1898bc886fb 0x12821e2c11b1b89 0xadc4e743cf874e) (w 0x1bb439d851888db 0x13544b745198dca 0x17f45bd86468adb 0x9042ca82c88b9b)))))))) (q (q (q (q (q (q (w 0x113e227851e8bb3 0x2a3a2efc3450cd1 0x45c0a5425d84ba 0x122620084888297) (w 0xef22f0ccb10ecd 0x13f45314407880e 0x106c0b488c88bcb 0x106e60f85310876)) (q (w 0xed623f857b0769 0x24ea196c32d1c51 0x3d45364531802e 0xc5c17d80108bd3) (w 0x8c608d823085f7 0x22ba293c6550a4d 0x1a2c38245eb802e 0x17ce2848b0a8bdb))) (q (q (w 0x31ea308ca1f0291 0x140c2444625954a 0x189e4a989288913 0x2422091c1230f29) (w 0x3f44c6462d802e 0x18d64d389088c63 0x38a231cc0171215 0x4d463d42f385e6)) (q (w 0xecc1de413d827a 0x4209ac13514d2 0x22f218bc317129e 0xc41cb46438c12) (w 0x1c1a018c49b0582 0x5c460465f9922 0x198e00b88c28cc3 0x31ea0b7c16f070d)))) (q (q (q (w 0x14fa334c1011be2 0x4e4552467598da 0x89e14d82268cf7 0x4f65d3813d0c49) (w 0x18961e6850b0971 0x308a04bc0971c51 0xa6451d4045808a 0xb1c27f467d80da)) (q (w 0x1a4e26a84a889ff 0x144a17fc2ff1c51 0xeea289c31d00e6 0xa7c4ba43bb867e) (w 0x1aa64a58c048d4b 0x2eea355c12d18f5 0x1aac24a46ad8b92 0x1aac09384948d57))) (q (q (w 0x12e02581b2824f 0x2a8a0d9c48f0935 0x6c422044958786 0x19be3378e288883) (w 0x57a07ec0fd1c51 0xa6c4c1415f88be 0xce451b46ab8692 0x1af608d8b5e8d6f)) (q (w 0x2aa005c00b1b79 0x2ae06b80d104a6 0x1bf42288d0f07c1 0x44c0a640d18eb2) (w 0x40e0818e2884a7 0x2702005c0110015 0x522008c4d5098e 0x1b0e37286911a4e))))) (q (q (q (q (w 0x1b2e66e811706c1 0x98e131826b04f9 0x80a135c3390861 0xd9a101ce4d185e) (w 0xcfc2ef436783f6 0xfc61d283f08863 0xce30b80330935 0x9a2efc46d16dd)) (q (w 0xffc6f74027981e 0xb141ad830a87ff 0x15ec2aa42c58656 0xcae35487668617) (w 0x149a1adcb151c51 0x13142b6452788f6 0x155626d844e898b 0xf5e200850307ad))) (q (q (w 0x16e2163c2c71c51 0x36a41c2440186e2 0x1db43ae87710dde 0x1aa600b89028adb) (w 0x38a2199c3331c51 0x7b471441ef83de 0xb7616e8e2883db 0x38a2083c2cf020d)) (q (w 0x3d471440ff81fe 0xb6616c8e2881eb 0x38a2082c1051c51 0xbf471442db85b6) (w 0xc061808e2885fb 0x38a217ac2f51c51 0xb0c71442f785ee 0xb4e1698e288587)))) (q (q (q (w 0x38a219bc3371c51 0xc9471446cf92b6 0x127624e8e28864b 0x38a236cca8b1c51) (w 0x2c4c71446db93ca 0x1b7e57d8e288dbb 0x38a2370ca511c51 0x33f471446e3968a)) (q (w 0x1bc65968e288dcf 0x38a2054c0a91c51 0x258471442c18582 0x1bd65608e288de7) (w 0x38a237ec9a51c51 0x305471446ff9342 0x1c564a88e288e23 0x38a238bcc291c51))) (q (q (w 0x315c714471998e2 0x1c7e55d8e288e3b 0x38a2366c6cd1c51 0x227c71443ef87de) (w 0x55e0ab8e288e43 0x38a2391caf11c51 0x3dc7144729993a 0x1cbe6db8e2881ef)) (q (w 0xe82194c3291c51 0x1a0471443a1859e 0x1ae635c8e288d03 0x38a214ac2951c51) (w 0x3c471442cd859a 0xb3e167841081e3 0x38a2208c5911c51 0x13fc71441d983b2)))))) (q (q (q (q (w 0x16462f48e2889ff 0x38a2018c0311c51 0xb1471445e98c62 0x8a452683e6858b) (w 0x2a3421d8e4c87cf 0x38dc48746318cb2 0x166419847318382 0xcbe235832e8e67)) (q (w 0x11ae1928a650e45 0x84a36bc9b90dad 0x2f1c24d80e117a6 0x2f605e84f9091a) (w 0x19d2109c48d1245 0x1b9437489250cce 0xe0c0c88ce68ceb 0x1374384870b0cea))) (q (q (w 0x37a239ec4cd098e 0x1aec6d28a010976 0xdac4a6834319ce 0x14642d483830322) (w 0x1a1239ec4dd0e7a 0x252c39f8b071922 0x64434886990b52 0x3a46f445a986d6)) (q (w 0xcec62288f48d0b 0x291c1c18469067a 0x23ac01f830d07ba 0x229447f89091672) (w 0x15ac2ee433b843a 0x18ac360859704de 0xaa41c2830d0622 0x131c19d829b15ee)))) (q (q (q (w 0x64428e851f1922 0x2444521890f0c2a 0x16a44dc875d0e7e 0x14fc34886950d32) (w 0x1a1445288ff0cea 0x4c0bc813484df 0x2d345e38c7a8027 0xcaa009c013091a)) (q (w 0x101c25a41358b5e 0x6b417d813f0766 0x4e0bc8013091a 0x3844a783b30029) (w 0x183c2c8401582f2 0x5e438a83990e1e 0x2f4424681ad17e6 0x2e9c08340e189f6))) (q (w 0x123400a801301c2 0xe4c09683168027 0x32a407782710932 0x560bc848d0286) (w 0x31ea070c0750f85 0x4c08080f305f6 0x126c0bc848d002a 0x13891a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,981900731069595794),(7,163),(8,436899197472710678),(9,15101255881),(11,16979533911),(13,153933305790469),(15,84634842762101855451463685),(16,10920940892388331790341),(17,34155733401252737667211269),(18,596749970605233053198351302801),(19,5192928283521213364543607652008069),(24,743183008891191348),(25,76472749431397802812129414),(29,232759023920552554471440326663),(30,20771337609743961784390301034488209425),(31,139101644062807),(33,1052283189273656539128162230280),(34,262474118556631218402674139167),(37,8781690626611434561671),(39,1720444882952609847),(40,1139535514053419196),(42,8781695141208057626801),(49,11843381700307326525471),(50,2576165633193640785307732891901977),(51,139103321989303),(53,58488323989294119294436829104760209412),(58,10201538584),(60,21103948867122305497852509274935459865),(62,1143996227424518168),(72,900812294652559497),(73,1080969475564830864),(75,436896446344929305),(84,7748533334248317493300),(85,515044717463179285298995593348),(87,1860034479222349855),(88,9961593115210722435078),(94,140202833797282),(95,1148557009375469775),(96,113260906021007),(97,702628069370306588),(99,1860056472676524094),(104,125732454690528032190963780),(110,28412155085388391460806675),(111,12885893184),(112,1245208),(113,4685864843627626627097),(114,968376734893375635),(118,13577884560991651110985),(120,86321663098932),(122,10000425012),(123,9408978975719307812916),(124,107),(125,572017630178164784),(126,10268876852),(127,86321663090740),(128,13490167941),(129,10537312308),(130,10000310324),(133,14647012049144898576388),(140,10330604557878645956628),(145,572010482681241625),(147,8523395679379461972100),(149,140202162249881),(151,122060220588185),(152,34156213174254879589802025),(154,13909417050858997686327),(157,123709488029855),(158,1040449725516931218),(160,1013423726350557329),(163,1950072384023330824),(165,10330505474288394600455),(168,26296534901072136656592904),(169,15237474523479364001817),(170,14362124374),(171,77078356138423473780547636),(173,900799098364567561),(175,34155733464316877956636703),(176,8523251546600273862791),(178,8080520668986331078804),(180,140204712927451),(183,34156213174242234870497328),(184,77380624540868372579582078),(186,1139528366354800704),(188,14430085321),(189,999917328266420359),(191,8227964015537009361036),(192,76470978287233507569860753),(196,7647018130941633363885791708913672),(198,7342659925882862485639),(200,1441187617906696221),(203,8228094621026117386380),(204,71115989949248703876587916558055432221),(206,140754468503740),(207,563003285842878486),(209,1153060607929049303),(217,1794196),(224,1024120),(225,9408924968812025192593),(226,6715326495144419672197),(233,227053312335894),(234,1139531116677685405),(236,1139542660610236468),(237,99136086636478846428848196),(238,3837386685925652897799),(240,571992890830938134),(241,2150098845719558013830939430526982),(243,10773132750418941878276),(244,235851754471504),(245,5132046386947922168615372374401169),(246,95119098552372),(247,95118829854772),(248,94569275629700),(252,15975303740284385574934),(254,29233489743258859057703015209929316687933861994518),(256,463910897484767239),(257,70125999554378543873982599),(258,1012731970867714610003559235590),(259,9335133494965008072892),(261,1396185707164606511),(265,140202162643145),(267,819750800968704134),(268,1035923583082487942),(269,1035927981531652230),(271,14429618245),(272,37782510923156367232720925),(273,1441255792191217705),(274,3800421132485601181704),(275,34154847921514999659569172),(277,31433842382078812268707848),(278,3579082725447514112020),(280,36573843357963167568568345),(281,62871559003799854209179781),(282,311992928758686608703401328670),(285,633898146676441616215547707565),(286,34155954870293305093595158),(287,12101532537847171063878),(288,102266259734690),(291,13577312605488242360365),(293,3568500366793346693032449944603238202729480198),(294,140202430685341),(295,105015844151461),(296,105016045478050),(297,1261038134314082312),(302,130302598029444),(305,279805884528803071296484532263),(306,4058752127205888040982),(309,4685909895568496771103),(310,8264708866751091703860),(311,8052413747579061154962553893527577),(313,89464680084040120937947153),(315,1144046262788145329),(316,108202919607636518232317959),(318,279807698175895001061485166640),(319,14094532808),(320,1153061709319749794),(321,72240992360238507778736264),(324,77077876509567861988524222),(329,905312596214915225),(330,9408979012556504358964),(334,1720444884026351671),(340,1010265461698437987236542169117),(341,886463599641382996313480216648),(345,1441214007528095761),(346,1085473625552068770),(349,67103316034419602213765266),(351,1080987069898621072),(352,1204276),(353,12282388532),(354,9224241334397867106356),(355,12013690932),(356,1126024165750956215),(357,137454121574547),(358,81922609283096),(359,702645114753835061),(360,1950128462002315286),(361,12013838388),(362,231451358846998),(363,487302628465918862921066335602695125450796),(364,12684795956),(365,11074183220),(366,846774597487591476),(369,2398355982998929981462),(372,93702598165046503502168070),(375,1044949476249731207),(377,12953509940),(378,12282306612),(379,12282175540),(380,3006815),(381,1013428127752880263),(382,12953395252),(383,12953264180),(384,11342651444),(387,4685968438514355142687),(388,206716306792489),(389,9408924972110761762992),(391,12953264249),(394,122113314206249757130022941),(397,138548666638360),(399,111225344864159681416372293),(400,307041168527758110209454997532),(401,1139516821281816738),(402,851275997957562420),(403,10201260056),(404,9408979020803848200244),(406,139101174472756),(407,123709689569481),(408,37783101313557161721536541),(409,103915459944500),(410,53171412006152339592386521244270780445),(411,139100905775156),(412,194072325898302),(416,544997681681367081),(424,29233155004771096251301176074476658078233057746950),(425,20106723552424035064771149813984206852),(427,1585335794821341257),(428,13422764104),(429,14429691956),(430,1148524020670759074),(431,72845418304491284816035976),(432,1002816059322052934992117514246),(433,1148541613930717359),(435,89464680079549716725309476),(437,1441221704109383721),(439,77380661434362016550019234),(442,864796144030818462),(443,29319845655362830996938769),(444,9408924968810615922841),(446,1148550411231936713),(448,2398355985748178894870),(452,436896997912944662),(453,1261048030455603207),(454,1000352269977598010409148071965),(455,15237582624166085582921),(456,7647018130941633363885791709044761),(457,887298196832829572),(458,89464975092337560468619289),(459,950348591616016516),(464,1139534414206214197),(468,112163609419908),(470,31434469571377318393446417),(471,1612350795918467145),(474,77077913371531360362569890),(475,262474421489161483201370275844),(476,206716307120229),(477,562985691509088278),(478,8043748802220925706402),(479,13503584176538181550126),(480,1022608598670675382811293573145),(482,1445703312832929799),(483,7748321630426986422324),(487,13758529669),(488,9408879933364500881543),(490,963883583378350214),(491,1148544363515273416),(492,29319845718411576177057817),(493,1035945575865442438),(499,446499651663900788226638423720145010892808),(500,99135754491495030840434713),(503,115461875343412),(504,70126184003803228830482565),(508,15053020595190753755202),(510,10469974044),(511,140754468864219),(512,1153061707037728927),(513,9408974517204690936015),(514,4685981961957620916255),(517,8523395679379462021252),(519,421967083977700032731452289480930111832068),(520,14698094644),(523,34155733495824480477560849),(524,114912388489348),(525,77380661434348274197987414),(529,1261123357538197512),(531,14647043593583743614985),(532,544992736026787920),(534,108312969494662),(536,14352044306644888641580),(539,15237582624165011775561),(540,108203546837467422882717769),(541,140752589545632),(543,1148557009375387855),(544,7674561691126296838279),(546,31435871731111196889522201),(548,140204713058509),(551,1585320401457242185),(558,636374026570292702559656312968),(563,1441187619047710765),(565,5172445301032246639096944953270324),(566,1085469776657268881),(569,8032705751221024314995693410861085),(577,31435023117833409453539345),(580,9445881515601102069975),(581,905298849701363728),(585,33854018585804027250196524),(586,9408879922918737567889),(587,9408924972110560370878),(590,115461875507252),(595,423386198627786759),(597,53171655395067583412431608611286155295),(598,1585320400450560031),(605,14942159953224739758086),(607,1148557009375445154),(608,314470925933374897526839713823),(610,563003285842878534),(620,12214804534),(628,8322490455),(632,4549872033103966266778950729439387015143039042),(634,1153045214363123871),(639,103365100068916),(648,1139534965237276850),(649,309519164669266573278274854934),(652,176480139878479),(653,16912416869),(659,1139543211977195725),(663,138554572218480),(664,991319),(665,1884387),(666,38385793065683884760547336),(671,983009019209995691254937231378),(672,58488567378209363114513462012817031212),(674,99135754586074471641694213),(676,99136086627477144262221829),(677,2398355975300804952081),(679,391843406701338644),(682,1585320400987480137),(685,1080990367828877417),(686,1148550411634614491),(692,77380661380303427321823394),(693,7584161833),(694,933445177185382079002013343792),(695,1396149423549374486),(698,1585329197751574557),(699,17614238568165740544017971682778382365),(707,1148541614467727495),(709,1139543212715417788),(711,9408979020803848028308),(713,1616862092596879415),(714,1148555905367113890),(717,11806488226453558583313),(719,26296830094017161244958745),(720,111225861386506744732450857),(725,138554371571884),(729,13208377720715449131055),(731,31434469665955660219686920),(732,1153061707037786271),(733,1261038134985170951),(735,1085494518957596873),(736,3925084980185476490402000250748499459504652292),(739,4464580475937112907807),(742,103372566488501108851007558),(744,589329584920166268654061821960),(745,122113314269300151913152556),(748,77077359874610465344946338),(751,596749969941091719748711989381),(752,1697904891965784089),(754,9445881516150522241184),(756,112713431982132),(757,1139528366891671624),(758,2695441),(760,1148557009308360914),(761,1148540514956050552),(764,9335137996365679403184),(767,1130507972356915350),(776,2398355979149095649300),(786,8523364151436311257238),(787,21103644608692608973194863281422131204),(790,139104327958615),(792,9335065931072912457888),(793,8560329695528098078856),(794,1966192),(796,1080932088410931287),(801,138551887863880),(806,479170744036687511012086748975743252226077),(815,58488547095799759462933123253595029532),(816,1139533865389334624),(817,139102583201892),(818,77380661366798129219485894),(819,3449113),(820,13490167942),(821,1823994134176776196),(822,1842008532686258180),(823,84672462872628),(824,188574767759422),(825,31435871731111196889497625),(827,11843318661460032880688),(828,227052842434582),(829,1040449725516734599),(830,2398346968101550211089),(831,12281913368),(832,1148557003939094580),(833,1585329197751697485),(834,423386195674996755),(835,3318031),(836,3481873),(837,3547409),(838,122408425186410819356295234),(839,127008492937417),(841,1540284404982276118),(843,3514649),(844,3547417),(845,62870636590030026458628232),(846,3383583),(847,3514655),(848,3547423),(850,34155733495845923638968337),(851,3252519),(852,68177841971287),(853,4685981953161528008745),(854,9445881510652964102334),(855,3449129),(856,3481897),(857,34155733495842075348271145),(858,3547433),(859,38387564236878025916399665),(860,9445872508947844579380),(861,1783483730447679532),(862,963857185367072791),(863,1819512527466643500),(864,1842030525603495980),(865,124522790807472577557241878),(866,152458630924802334858062705820768063848457),(868,11252991316006586122306),(869,3122248619648405979245350634697130091508588562),(870,896305396288897076),(871,14094114868),(874,3547447),(875,15237479035874883067945),(876,118210654576692),(877,1139514621251829812),(878,14094147636),(879,968361341596360756),(880,9408979006508585910324),(881,1148557009375043636),(883,77078356138419625489850420),(887,3547457),(888,118210654609460),(889,140204712665140),(890,81922609283100),(891,3318087),(892,30830486416546749686530052),(894,1153060609606262836),(895,1153060609606557748),(896,3481929),(897,3514697),(899,307041169708493860410606764060),(900,14942340130748496445506),(901,14610298737421724516418),(902,3318111),(904,14429659188),(905,279253415144636424),(906,118210989957172),(907,631422264347052794260856381492),(908,945865334027501620),(909,227055460081686),(910,1153060607525888052),(911,140754468184116),(912,633902378470167539337678536756),(913,77075441242078467832651828),(914,31435023117832309941911560),(916,9408978976269063585844),(917,2555846082063747991168796903096350),(919,77078356138425123047989300),(920,1148549861475516536),(921,37783101282031964329943069),(925,3514721),(926,172881056634404904272801227475779668123673),(928,3416421),(929,9408924975956904779938),(934,2064504),(942,3481969),(943,1008926177124515936),(946,3800421132487614603286),(948,3449209),(954,110511791440006),(956,2629929),(957,1148548761762881695),(959,109959283810345),(984,119860593524856),(1002,1396163717603188767),(1033,38387453493357689371549721),(1035,210015244132399),(1038,123625283020393905364606980),(1042,69824827285535),(1044,572004985794191385),(1048,1044947826982305928),(1063,7416307274094698725521),(1073,140754603188397),(1092,153941627314184),(1097,140754468864148),(1099,544992733879058492),(1107,1153060609002676412),(1110,109959283875945),(1132,111225344864159682556985361),(1150,140202431144134),(1152,15033376864),(1155,1761476),(1162,1441187618913443871),(1164,2892057),(1165,1720444882952577055),(1167,3468379737509561810952),(1168,3579060201952221798408),(1170,3383639),(1171,3383607),(1173,154485544902678),(1174,279253415144636436),(1175,105785658223679725256687646),(1176,2398346971949840908308),(1177,1071984270166614182),(1178,1720444884228038718),(1180,1153061708313116883),(1181,2064505),(1182,3468379737509561810964),(1185,2056340),(1187,1153054010859307215),(1189,3383679),(1193,14647012062339038109700),(1199,170437120548886),(1202,1761301),(1204,633902378027486230457500319903),(1207,436900847076171846),(1209,2892097),(1211,77380144655278989489987729),(1212,14094541001),(1213,140204712665209),(1214,8228216240753963761694),(1216,1720444882952658999),(1218,140204712927420),(1222,13758963860),(1223,1153054010859135136),(1226,84122639728692),(1228,262470492037476332793191841836),(1230,140203907621071),(1231,7933005284632488460420),(1233,1761428),(1235,16107118704),(1238,112713432014995),(1240,1148522920622260386),(1241,7895931627206777421888),(1244,3383655),(1245,1139532766213980314),(1247,1445725306958438462),(1250,292768064666525734),(1252,10201571352),(1256,4685981958111276752969),(1257,1441221704109391903),(1258,3449161),(1260,3579091739246523285552),(1262,1153061709319880926),(1263,1400689310483095607),(1264,168797668150216573936684183444274720972806),(1265,2150190453584585897409895756611588),(1267,13614165527149926465544),(1270,1441221704109449264),(1274,1585329197751697481),(1275,1148548761561579679),(1276,257515709381291302889053274120),(1278,153941761531912),(1279,1585329197751713809),(1280,1787965337157812228),(1287,31435650392705809278074888),(1288,99136086640987943144570948),(1291,34156139369260889183748144),(1296,14362288214),(1298,31433842382079911780335624),(1300,56829324605287432133439569433671221335),(1301,89464348029139843910148101),(1303,11437274089914821238809),(1304,1153061709319880894),(1305,819741999438700567),(1310,1261048030589820950),(1311,846764701547470995),(1314,6567757048903082606739),(1315,1441187618913329169),(1317,3579082725450198794288),(1318,1071983720074371111),(1319,1212563),(1322,14430011540),(1324,89464347903039054343880729),(1326,62870636662092569238446216),(1328,8301940165559205372040),(1331,9445818456959444689056),(1333,14430027926),(1337,38387564205347329960124464),(1339,1153045213423935648),(1340,9445818456958974943392),(1341,1153045214363574432),(1342,1396146124343336982),(1346,1044962122310688903),(1347,77380661366797577248817318),(1348,99139185693982980500168729),(1357,1148555358832025663),(1358,6936718953624775065733),(1359,11437373174605322436639),(1365,8892371098750474584199),(1368,77380661294708645384437919),(1370,7379517371482253041727),(1374,13209454081026391023695),(1377,544992731194359816),(1382,968389378672681031),(1383,1153061709319749822),(1384,869296994543485073),(1389,1720444883154198590),(1390,123314603042287727034376258),(1391,168797668150216573936684183442075429158916),(1399,911200342696349283335164002352),(1401,176475777458198),(1403,1441214007528095785),(1408,1396149973036507155),(1410,1445691218205073430),(1411,1585336894333083677),(1416,1441221708136063035),(1419,19949194611138482535448580),(1421,1441220604597854239),(1422,153946056499222),(1423,17046683769),(1424,99135754568056224505602065),(1425,1860056469454905366),(1428,3088713),(1431,1720444883154100286),(1432,1148550411231420561),(1433,31132238211059700178690070),(1434,138551350992960),(1435,72845418376549429549342860),(1438,855784546460033047),(1444,1148548762098712766),(1445,77380661434356521609445582),(1447,76473782543629425476608148),(1448,139654889193573),(1449,4685896368825488072733),(1450,1153061709319905485),(1451,122060220711062),(1452,122060220317767),(1453,532345652543115231215155879944),(1456,106397573658627413702680644),(1458,1396151622303997977),(1459,130305551278212),(1461,1396172513696210991),(1463,7674638256168252850309),(1464,1585320400517718047),(1465,5172633491494854327299237135769750),(1467,1585320401457192977),(1471,544997683829129289),(1474,111225344855152483302383633),(1475,7416320788742475554964),(1476,34156139369260889183625233),(1477,14093884491596093440062),(1478,1148557009174143198),(1481,62870636653085369849487496),(1482,14698446996),(1486,140204712665245),(1489,77380144848956865694474416),(1491,1720453),(1494,1153054010859307209),(1498,1148522919883980959),(1499,9408884439714182586569),(1500,9445881521099398504670),(1502,9445881516150522241214),(1504,9445881514501254660255),(1507,1761413),(1508,292768064666525718),(1509,1441187619047546897),(1512,14899929286),(1514,131957301747884),(1515,1441187618577842207),(1518,8523395679382683246727),(1520,9335137999112780685444),(1521,1261048029516054545),(1522,4685936917165254303785),(1524,67),(1525,8191322758109539254407),(1528,138003609215111),(1530,1153061707440644304),(1531,1013423729102028959),(1533,1153045213558087833),(1534,140754468610253),(1537,111225344864159681416273961),(1538,1720444884026400823),(1539,170434436251703),(1540,72845344589573134576918664),(1541,128108541313065),(1542,8560329696078257004680),(1544,1585320401323089951),(1545,69521425950599287018160262),(1548,8892375602350102446216),(1554,9408663734191356371094),(1555,936859236700397701),(1558,206716307120201),(1562,1860034479021023257),(1567,1261030437329993745),(1569,1153054010858741905),(1570,1148557009375518910),(1571,139105000063037),(1573,7464553207366021465375787568341009),(1575,16108069005),(1576,16845930644),(1578,4685909891719199383577),(1580,1153060606586691772),(1583,1396149423549374502),(1584,13208337187765825708079),(1593,1396163716931960851),(1594,2064508),(1595,1153045214564819145),(1596,131954818097257),(1597,9798992004),(1598,9408965504507206557855),(1601,1835104),(1602,138553498476640),(1604,2576128491667288936085707345477676),(1605,1148557008301383839),(1606,15235317908),(1607,1261055726500126728),(1608,193520556818509),(1610,252559716987521837668862312452),(1612,122113314174702019078856733),(1613,99135754568063921825587268),(1616,3800421132487614603289),(1617,8560329705974398263431),(1622,262474119257666047147497807878),(1627,4685864843627626627103),(1633,77380661380295180246335647),(1636,311994441502579288907440308268),(1639,279807395833728110513388732462),(1640,20856405592772658119983110),(1641,89464348029149190027550728),(1643,13208364209366677250121),(1644,15089828501747556081668),(1645,111225344864159682288812109),(1646,14905446628856040898589),(1648,262474118076930293647676858374),(1649,12101532538946816909380),(1650,12101951378661038481481),(1651,14905541226988472623148),(1655,111225344837124888237309997),(1657,13577312602189103489072),(1663,9408924972110761615519),(1667,111225344855152482161532945),(1669,262474118076966323544475885574),(1670,7121127828872801714200),(1674,9408978976266580131912),(1678,9445881521099398504638),(1680,911200342696011508413698121776),(1681,9408979015306290380975),(1682,1396163717401862163),(1683,11806335077677747380245),(1684,111225344855152482161532969),(1685,14905446628856175190060),(1686,131949449257033),(1693,5608377720134768689176),(1695,16845996232),(1696,111225344837137533896097839),(1699,15089896044747857125382),(1703,1148555356684542047),(1704,716156463525953656),(1706,1261055728110739476),(1707,1013432525396369528),(1708,9335137992516180377759),(1709,9408979020254092198047),(1712,3023169),(1713,4169428084752130891798),(1717,34154847921516098097430545),(1719,1148555357825917087),(1720,1148541615004549240),(1721,981896882443313287),(1724,34154847921514998585786385),(1725,8523220018653901873302),(1726,1153054010859167904),(1728,1441214007528112145),(1729,4169401061503622692881),(1738,1153061709319626942),(1739,76775645027646455489609894),(1740,8781695141206782714022),(1741,711634717660880919),(1742,2150158270771006118245676664365097),(1743,72845455265533977341075592),(1745,1153045213558153375),(1746,1261055727171215367),(1749,8302039246400342188152),(1750,3210026233039891406868),(1757,154485075001366),(1763,15089945617330784911409),(1766,274853518764904977228000968708),(1768,126457259958377),(1772,14942322109752514502662),(1773,983093),(1777,648584319790686217),(1784,1286291),(1786,8523301086194899755143),(1788,3579060207449779937300),(1789,1148557008704118946),(1792,9334957790799275229214),(1793,544975689837912084),(1800,1139548708260094072),(1801,1860056471602651158),(1802,122113314269304002955452476),(1804,1139543211977056457),(1805,131957301542989),(1806,15237582615368918556697),(1810,53),(1811,89466598545441380863647761),(1815,1860091655303389209),(1822,34155733495842073737371670),(1823,544997683829112905),(1824,1540300897656692758),(1828,140204713058365),(1830,14631420108),(1831,139104395993248),(1832,10330568534579856269337),(1836,10604191774),(1837,10330568524684251570193),(1839,108202661339699891323461673),(1841,11275280424),(1850,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742545 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fa00ac1af14cd 0x184a077c61b0a06 0x2f8448340f38ac2 0x41e009858b178e) (w 0x7645a785fd0151 0x1502096c3370206 0x2884466413f8d1a 0x9c61638a44835b)) (q (w 0x15da18bc28b1a81 0x47c171432b898e 0x1af4433433b83f6 0x123c00543999466) (w 0x1984642400b8922 0x14e029818c8767 0x184a0c6c2c70c0d 0xb1e2b181fb0bc2))) (q (q (w 0x2d22203c60911ed 0x20a440144698a1e 0x185431d836e896b 0x15063278bbc86df) (w 0x26638b8099166d 0x15863098b291641 0x211a2bbcce5093d 0x11442ed458b9cc6)) (q (w 0x119e23388968b23 0x2442162c6190589 0x16a600988d1002e 0xb3c2488027072d) (w 0x1ec45fe898d12f2 0x37ec191816906c6 0x20ac4c28b9d0de6 0x25ec0a186150cb2)))) (q (q (q (w 0x106a013c0130b52 0x145400b87b51366 0x1f0c0b4c65906f6 0xb3c0e48d14859f) (w 0xf7428a801302d2 0x2fec727817082d3 0x5a43e381c914ee 0x3932013c659004e)) (q (w 0x29dc5fd8e4f07fe 0x1f0a0b4c6590392 0x5a40b8c7b5002e 0x1c0e241698026) (w 0x1e1c0368146800f 0xd540e586370f3e 0x380408d843b09da 0xdec28a88cd0f62))) (q (q (w 0x185c0098169004e 0x39c196819d0746 0x196437f85fd0936 0x5c51040278b16) (w 0xbf40098027028f 0x5a61d080279c4a 0xcb431841c585fe 0x6ec32c86ff0c2e)) (q (w 0x5a417e41bb82d2 0xe641aa87128393 0x1ed446887f700e6 0x71401382df115e) (w 0x6ec0b4832d130a 0x9c0e4858b007e 0xb0417d8392804f 0x9c4838bc718b2))))) (q (q (q (q (w 0x196437f85fd001e 0x5c2013c169065a 0x5a631485fd0d9e 0x27b440b806103c5) (w 0x1e1c6aa814d0706 0x249c36a86970dca 0xd2408d8be90da6 0x1f941a4817185ce)) (q (w 0x46c47f888d1222 0x26140d6871f002e 0x37320b4c169004e 0xbac69284f10036) (w 0x10dc1c786670eba 0xf1410289271296 0x2fa437286e90dd6 0x1f920ddc3490236))) (q (q (w 0x1e7c0dc812d02e2 0xd244128d6b1006 0x223448889090236 0x6b400b87c311fe) (w 0x5a432a864b0602 0x6ec1c1412d804e 0x23ac48889090692 0x5a63e188ff111a)) (q (w 0x20ac401872f1221 0x5c61c189150692 0x249c39787d51005 0x2c8c48841bb9056) (w 0x1b94484811b0376 0x5c6484830d02e2 0x23d425484d31a45 0x46c372892502a6)))) (q (q (q (w 0x1e7c0dc8d5a82a7 0x54c48a82b31006 0x175410e802702d2 0x1f0c0b8800f0db6) (w 0x2234096830d002e 0xd82096c027002e 0x4b40d6410d821a 0x6d4727412d8602)) (q (w 0x18346ed812c82a7 0x316469f412d825a 0x23320b4c19d0c52 0x51c09683dd007e) (w 0x4b66ed8994807f 0x15442b88ca30b15 0x5c603885b6828f 0x11ca0cec4310d45))) (q (q (w 0x52473a806912a6 0x6ee34b873b029e 0x29aa0e2c4631a0d 0x30c3eb41c9809a) (w 0x1c5c5c987228187 0x7ec4fc42059b3e 0x5760ae870a859f 0xbee17f830f1bb5)) (q (w 0xb72187c11f0cf1 0xcc1de43238d9a 0xce1e4848d02f2 0x1d9a1aace110c51) (w 0x4c3fa40c7818e 0xe3e17a858a86c7 0x25a1c9c4a3012e 0x380c1b143978946)))))) (q (q (q (q (q (w 0x162c00b87f712ca 0x1fe21b1c8051006 0x200c00b8363012e 0xbd617a858b100a) (w 0xd4e70180eb06a5 0x39321b1c01710cd 0x2fd21d0c5030a12 0x16042c543bd8c9e)) (q (w 0x10c617f8d0c8837 0xc20a0c1b90281 0x3c093403183ae 0x75e2c68cc8824f) (w 0xc5a21bc0090bbd 0x119435243178abe 0x98e13482628877 0x11aa004c0090131))) (q (q (w 0x16bc20240998356 0xabe157858a880b 0x162a158c2b10b15 0x15f42c541ed83da) (w 0x12a62bf858a88d7 0x162a17ec2fd0b15 0xa9c2c542b98572 0xa96152858a854f)) (q (w 0x162a045c08b0b15 0x20c2c5408d811a 0x1fe03f858a8107 0x162a104c2090b15) (w 0x21c2c5420d841a 0xc06180858a810f 0x85a117c22f0b15 0x87410c4217843a)))) (q (q (q (w 0x7c610e81f08433 0x242049c21d0125 0x87415e4091843a 0xc0e10e8302857b) (w 0x1612278c21d0b11 0x874047455f843a 0x86e10d822e811f 0x36210ecc91076d)) (q (w 0xede04d82af0106 0x15f61b985cb0511 0xac615882a70481 0x190a1f8c00507e1) (w 0x247a2bfc8af002e 0x160626985011b36 0x3522c2c5b10b21 0x1f12023c0d9008e))) (q (q (w 0x49463d40d5802e 0x8342a641258252 0x25e43af41298796 0x1626109848d11fa) (w 0x206c2c483c90e31 0x1240e443c9891a 0x237425183b28093 0x179c2f786408393)) (q (w 0x1c8429985108767 0x2d543af85031772 0x10fc30a881b0dce 0x144630688df0cc2) (w 0x17d224bc365092d 0x10762d2825f083a 0x304a27bc4f7128d 0xaf22c4c4f90b0e))))) (q (q (q (q (w 0x13cc296427584ea 0x11c62388e4c857b 0x14b623d85a50be9 0x11ec2fa841f0931) (w 0x1874726800f056a 0x157468e86ad0bfa 0x35f472642b58b7a 0x393224cca7914f6)) (q (w 0x29dc29584fd09e6 0x14ae1d5823e89e7 0x23022c5c0ed116d 0x371c1fc458d8392) (w 0x33ba255c4ab0b23 0x10bc29e45a9848a 0x176c12384151332 0xcfc1a286470b5a))) (q (q (w 0x12f42698be9067a 0x16c66048e4c885f 0x39322dbcb551c99 0x11c06b80a1016e) (w 0x15042dc8e4c8143 0x2ec72640b78c9e 0x17762298b708b73 0x1bf22efc29f11b1)) (q (w 0x3bc72645e18c2a 0x3be21f864916aa 0x362117c20d045d 0x27e0d5809f055e) (w 0x2fe32780bf0b6d 0x8ea21fc45107f1 0x1dec4b486650562 0x157423585bd0a02)))) (q (q (q (w 0xbe4497423b8c9e 0x602158c435077e 0xa9414240f181e2 0x172c10483730172) (w 0x1aec4a9824a8413 0xbe62698b72850b 0x42425b83ab0dad 0xbac54d8264886b)) (q (w 0x7ec30987710daa 0x3fc54e82dc84cb 0xbae32585e081ff 0x9962b1843504c9) (w 0x31f221ac4cb0d05 0x32b440e417f82fe 0x1146229845b15ba 0x12de288864911bd))) (q (q (w 0x144644182ff0f71 0x2600480810b61 0x2f422b1c60d0601 0x3c0bc83a10066) (w 0x4e609c8bea8743 0x191c56f85ad19b5 0x185430f833d0232 0x1c2a08cc4d3097a)) (q (w 0x42408584b90a56 0x39c5ea8a548217 0x191c1ba810b0292 0x81c2cb85db0b5a) (w 0x12b408c8897061a 0x3e430a8be90fe2 0x1c0c3b88699097a 0x1db43ae876f0e76))))))) (q (q (q (q (q (q (w 0x134c0c4806900c2 0x2184616848d16fe 0x42e434887108be 0x176c20a83af0e55) (w 0x156c5f4852b8b5a 0x317a2d8c4bd08be 0x1c1c190823f0a76 0x165c2c285db0c9a)) (q (w 0xe14186828f040e 0x12f4217889708ce 0x185430f8b7f0852 0x26e43b886d50dde) (w 0x1dbc39d87030ece 0x117c309876d0eba 0x14ee3e087bb047f 0x1aec353895305d1))) (q (q (w 0xd1432385ad048e 0x1afa174c33d067e 0x119c335828f081e 0xba45808897070a) (w 0x8fc0c4806100d2 0x1bbc30a848d08be 0x1db43ae87710daa 0x173c72642e98c26)) (q (w 0x264126862b083e 0x3c3788103066e 0x2af4395440f8c2a 0x1e7420787e31cea) (w 0x10a40c484bd00de 0x1234251862f0a3e 0x1cec3b389b917d2 0x1db43ae858b0ede)))) (q (q (q (w 0x2004479855b0c26 0xf7c4fe8b568b0b 0x161429e83df8756 0x185419e86470b5a) (w 0x23cc3b389b90d32 0x184c3b886d516ca 0x1bc36245858ab6 0xf940f18cd08b6f)) (q (w 0x12e41d585b71586 0x31841738109022e 0x2c0444b838508ce 0x14ec17488f30b0a) (w 0x13643068be9091a 0x1dc436a86ef0cba 0x1dbc38187671372 0x184c3b6875d0b16))) (q (q (w 0x10a21f2c55b0ac6 0x1d9c4dc851f085e 0x1db43ae876f0e76 0x114c155442f8c26) (w 0x1f5c1c686f7085e 0xd1432385ad081e 0x1d9c4dc84a3067a 0x1fd430a8c4b0f26)) (q (w 0x1d742c588b916ca 0x1dc437786d50eda 0x175c29e42ab8c26 0xf961f28358885f) (w 0x14f63e08b651001 0x117c4be8b650f65 0x134c286851f0a7a 0x1b5426c862f07ca))))) (q (q (q (q (w 0x184c3b7873b0ee2 0x1f6a1f2c55b0ac6 0x16b42078247050a 0xcf419f83450c8e) (w 0x143446d88d70c2a 0x40c0d58728848f 0x19ac147838d0fb6 0x1e5c1238b01070a)) (q (w 0x624037806100d2 0x1a6436a86ef091a 0x235c3b6875d0ee2 0x92a123c50d11b6) (w 0x9e42a187db05c2 0xd1432385ad081e 0x236c46b8615067a 0x10bc1c242858a1a))) (q (q (w 0x118c1ef8797050a 0x1d9c4dc8699048e 0x2d943fc850d11b6 0x184c3b886ef0daa) (w 0x235445887b7048f 0x156c2b18be907ca 0xa1632e84d90c1a 0x2b7c5808e750005)) (q (w 0x44c25681490232 0x27d425e845f0c3e 0x1b1c63082a08233 0x1b6c121842715de) (w 0xcf41b98bb51602 0x4643f985b10c8e 0x624037806100d2 0x18bc5bf89f509a6)))) (q (q (q (w 0x2fa4007848d0946 0x197426c860d0c2a 0x21f422f8885110e 0x1a6436a88811116) (w 0x1cec3b389b90ee2 0x184c3b6875d0ede 0x156c2b182850f5e 0x2fa4306823e850b)) (q (w 0x184c3b6875d0b16 0x1eb43dd87c10ab6 0xe6c378423f8ac6 0x8fc18d42a196c2) (w 0xa843e4423f8ac6 0x20141ab84cf0e56 0x12f439d87030946 0xcf429586448543))) (q (q (w 0xb8626984bd0c5e 0x24bc18983f709a1 0x1c9c39686bb071a 0x119c213866b051e) (w 0x18bc5808897070a 0x1a40308b7f097a 0x1dc436a86ef16ca 0xb8420340698c26)) (q (w 0x2d9430682e900d2 0x2dfc269818909b2 0x12342518e3f08be 0x1dc436a828517d2) (w 0x1d742c587671372 0x8fc2ad86130eda 0xd846308cdc80d3 0x2c0444b838504f2)))))) (q (q (q (q (q (w 0x1c7c19e85ad0fc6 0x1b543778acf13ba 0x1d9c4dc87710d32 0x1434306852f0c26) (w 0x1a447988710a7a 0x1b541428be9047e 0x1db43ae858b0ee2 0x1a62ad85630c26)) (q (w 0xaac2218c0716ad 0x25f445a8b4b13ba 0x1dc436a886516ca 0x190c317855b0c26) (w 0xa1403487b30c1a 0x91c64240698ac6 0x22c446a8be90c1a 0x156c2b187b710d2))) (q (q (w 0xa0459a406980d2 0xa140078b7f09a6 0x1a4440887d1116 0x6260bc8e4c80d3) (w 0x84c1d0865d0912 0x18341c7406980d2 0x2c6c255406980d2 0x110c5c6893a847f)) (q (w 0x1234034858917a2 0x91e304843080d3 0x1a413cc60d05f9 0x1b3410f8a1080d3) (w 0x63210fc00f0756 0x6244cf861b0a66 0x84c258860d0e2a 0x1a6007848d00d2)))) (q (q (q (w 0x49e2468ba7024d 0x317c3aa80411a8d 0x176c0eb83bf0ade 0x16a414782070b2e) (w 0x171c5eb84ad061a 0x1edc22f87af0f4a 0x1cec3b886d50dde 0x30b43b6875d0ede)) (q (w 0x338c39541898f82 0x10a42ba839b097a 0xb343d18a5516fe 0x61c2be8bdd01e2) (w 0x1d7462587890312 0x1dbc3b687030e76 0x1eb43d7845f185a 0x1edc3d987c10f7a))) (q (q (w 0x18bc2518615024e 0x1a43478539091a 0x24ec0078be90c1a 0x3c6306862f048e) (w 0x27d42c582e90215 0x2fa430680690d1e 0x1db43ae876f0e76 0x1fe2085c0f10c26)) (q (w 0x62636a886916ca 0x42c4328b650fe9 0x184c3b881890daa 0x42e034868f01e2) (w 0x42c0c6c53d10e1 0x184c3b886d50286 0xa3c158410b81e2 0x2dfc22f85e30bb6))))) (q (q (q (q (w 0x7b4120421393ea 0x3c07a80e509fe 0xedc0c980d281cb 0x312c10987928327) (w 0x1db43ae876f0e76 0x7143cb41ed8c26 0x1db43ae81ed1162 0x2c8445c41c58c26)) (q (w 0x64c0e2879d11b6 0x393424382550986 0xbc015839b17aa 0x39463d83ef074e) (w 0x2f7436d82070b2e 0x128c08581870afa 0x1a3c29c848d0c5e 0x1dbc381860d00d2))) (q (q (w 0x3c30a80f10c26 0x2dfc0308118838b 0x1b54089801b029a 0x1dbc39d87710d32) (w 0x466309876d0eba 0xa1c243869b0f21 0xe9c017802b17c6 0x31ec08485e307de)) (q (w 0x81c07284b90b2e 0x15f45ee86db043e 0x220422f81190fe6 0x218443e888b110e) (w 0x1a4347848d038a 0x1dc434c8be90c1a 0x1db43ae876f0e06 0xbe00780f10c26)))) (q (q (q (w 0x177443a8435047d 0x2dfc25e82a116ca 0x1bbc5f4862f13ea 0x1dbc39d87710daa) (w 0x162c321818d0c26 0x1dc436a81430312 0x396309876d0eba 0x4cc1cd83ef18f5)) (q (w 0x87c39584b919c6 0x2dfc10984bd082a 0x14e431784a313ea 0x1dbc39d87030c1a) (w 0x162c2468bdd030e 0x1a3c309876d0eba 0x1a4347864300d2 0x6361a8824a8313))) (q (q (w 0x3945f481891909 0x3c4034868f0c1a 0xbe0178b350a5e 0x20c04d82af019d) (w 0x4cc2258c7b057e 0x4e40cd81a1176a 0x3c1e684b90b92 0x183408580e48107)) (q (w 0x1724144808301e2 0x1234034868f005e 0x182408c888e819f 0x21f444588871102) (w 0x20c06787f310c2 0x123401785c90512 0x2fa430680690d1e 0x2f42017c27901e2)))))))) (q (q (q (q (q (q (q (w 0x3c24685870e32 0x20c63c802e8107 0x1a4347860d071e 0x69c006816a805f) (w 0xbc25f893a801b 0x117c1c8402f801e 0x123443888650f5a 0x21c413288f280d3)) (q (w 0x1b641d5839b1422 0x1c0c3b3857917a2 0x20e01783090ede 0x20c034853b1a75) (w 0x18343178c750c2a 0x1d742bc80ed17d2 0x1a601783090eda 0x18340348397005d))) (q (q (w 0xbc093830280d3 0x33e0a183028107 0x31d2034c08300d1 0x3c0348083897e) (w 0x22d40848b3280d3 0x4ac0938ab50966 0x22e414d8865091a 0x1eca076c00f097e)) (q (w 0x22f443e80ed012e 0x183401784a300d2 0xd043ae8d2080d3 0xc2422f829b0eda) (w 0x31d43e08d3b0c2a 0x128c04b85790c5e 0x3c041802f025e 0x20c1c987b28107)))) (q (q (q (w 0x1a63068069025e 0x128c03480970861 0xbe306802f0c5e 0xbc258803318e9) (w 0x2404304800f091a 0x183436689a2805f 0xbc2468bd10b0e 0x3c05e402f801e)) (q (w 0x11245bf88708067 0x13e4269886910ea 0xbc28485031c9a 0x20e5bf880080d3) (w 0x2f63db8b7f0f81 0x31e420f8c47112d 0x24ac0a480e714aa 0x112430a8113068e))) (q (q (w 0xbc28485031c9a 0x3b404187f881db 0xf7428684f909a6 0x14242818e4d0892) (w 0x2dfc4454083805e 0x1a405e808304da 0x18bc22486f30e22 0x140c72684f909a6)) (q (w 0x183449d802f0a12 0x3022034c60d071e 0x18240344083837a 0x1c4404b80bc80d3) (w 0x13e426984a30c1a 0x24ea05ec069005e 0x393405e80f18892 0x2f601785090a06))))) (q (q (q (q (w 0x2f43db860d0e21 0x342a085c02f09f2 0xc14124826913c6 0x29641ca83850042) (w 0x380c2bc829b15ee 0x236c30484b68043 0x21a417988810042 0x53406d81130222)) (q (w 0x1fe444c88d71c06 0x1a6437780730a1a 0x42c30987710d6a 0x13e405e80690af2) (w 0x1eca010c60d005e 0x1234306871112f2 0xbc28485031c9a 0x112432140698042))) (q (q (w 0x3b443240bd98f2 0x143443e838f01ca 0x25f4034860d09f2 0x36e017862f0042) (w 0x183406d86f30c85 0x140c72680f10042 0x393206dc02f0a12 0xbc2848503017a)) (q (w 0x128c04b80db0042 0x12344bc80690c1a 0xbc28485031c9a 0x840bc88b080d3) (w 0x1a428485031c9a 0x35a010c02f09f2 0xbe0d58c090b72 0xbc034c4751c99)))) (q (q (q (w 0x177a017c2b91812 0xba05ecd811ac2 0x11242f9402f8356 0x2d6a06dc00f097e) (w 0x22ec3cf815b08c2 0x3b6133849281cb 0xa22078c4e504d5 0x154c475410b8b92)) (q (w 0x1414726411191ea 0x49e286857c8233 0x41c32a817d0931 0x13dc726412f9346) (w 0x4ce32a85270346 0x11ec726855d07ad 0x4e61de899d08fe 0x5ae21389530299))) (q (q (w 0x5f6013806710e5 0x626358870107cd 0xd720cdc5b305ad 0x3c12041a1801e) (w 0x6f60078594834f 0x26c20e2c00f0649 0x3c36d41ed801e 0x84e0078ab0840f)) (q (w 0x2b4210fc00f0b1d 0x3c3ba423f801e 0x7ae00781ea8483 0x1c5a123c00f0e85) (w 0x3c0ab4249801e 0x92e007872282af 0xa4a0c0c00f0301 0x3c5c34265801e)))))) (q (q (q (q (q (w 0x9ae00786b884d3 0x2ed2136c00f0815 0x3c25f4279801e 0x94600782508503) (w 0x1762142c00f0ad1 0x3c2364293801e 0xaae00783b48543 0xdba04cc00f0131)) (q (w 0x3c19142af801e 0x81600782048563 0x8ea15fc00f1985 0x1b40a2400f801e) (w 0x8ee09d8802828b 0x279a166c04119c1 0x7de18b828b03ee 0x1fca145c3491259))) (q (q (w 0x5f428d42d78246 0x1d5c18f81da85c3 0x115c3a489b90e06 0x2664121821285d3) (w 0x145426984db0afa 0xc4e33b83868427 0xc5e5f1891916ed 0xbe02c802f02b5)) (q (w 0x193c1b88015016d 0x2de32a8bac802b 0x244218dc0bb0155 0xc7e26984dd092e) (w 0xc8e5bb8973148d 0x25ba051c0a301b1 0xb240d34325899e 0x2c2e288630a66)))) (q (q (q (w 0x18546228d951462 0x32a164c4490c92 0x1bac0d28689015a 0xa641918a4709a6) (w 0xb22065c07108c2 0x3662140c281055e 0xec416742af8b92 0x140400a42c98aca)) (q (w 0x5f60be888c802b 0x11bc72642cf921e 0xd0632f851c8647 0x21e043807f18f5) (w 0x39c4ea8a890941 0x118c1598d790dd2 0xd4623e8e4c8567 0xf6a1aeca4f18f5))) (q (q (w 0x6ea1b7c3ed05de 0x19c43b41bb97d2 0xd945e04373804e 0x8443b43878ca6) (w 0x84467438d90ce 0x8447043919226 0x13ec09943939182 0xe5623d84708267)) (q (w 0x22aa1cbcd591c99 0x237a1dac8950042 0xd8c43a43b7802e 0xef60ba888e86c7) (w 0x2c1c346844f0e11 0x104c31043bf9cea 0xf3622a84cb07c2 0xf5e469806711d9))))) (q (q (q (q (w 0xf6e47780211185 0xf7e46580211219 0xf965db85c908d1 0x231a191c4790645) (w 0xa9452e43e78d52 0x9340d581810646 0x1ec05041818116 0xc8c11f823318f6)) (q (w 0x46628581188143 0x8ce1f2824d1c99 0xdc463b85411c99 0x8fe32785010802) (w 0x306455583a518f5 0x732152c41b010e 0x393427982b9135a 0xaac18582a50806))) (q (q (w 0x106c2ae864f001e 0x35f42f28e4c854b 0xc2e32781b509ea 0x17946be82bd1c99) (w 0x71c24282bd8c9e 0x389419b862a838f 0x12f467984ee87cb 0x32645bf84290e1a)) (q (w 0x234430a83e50fb2 0x2f5c694859713da 0x1dc43b686ef0eba 0x17ac2bc845f0c26) (w 0x5d400b88cb0536 0xc64188832a82eb 0x1e21f6c313142e 0x1b2a1f7c349126a)))) (q (q (q (w 0x27b410582e71602 0x1dc437786d50d32 0xfde1a48613112e 0x1f2433d81350fbd) (w 0x268c1ad86f50fc6 0x1b5407c83f716ca 0x2fa424686130ee2 0x337470a41359c4a)) (q (w 0x15b43e8828f077e 0x117c32d851f0e3e 0x1bbc4388be90a2a 0xdec3b7873b0ee2) (w 0x181416e43f79c4a 0x389408183370dba 0x102e4a183e4880f 0x1b940a48d2713e9))) (q (q (w 0x1b4c49386970e76 0x103e089834716ca 0x8b434b84cd0331 0x102a0ccc11b1aaa) (w 0x9c2205ce250206 0x20c03442719c4a 0x9c463d8077040a 0x3f41248009024a)) (q (w 0x26712824d0352 0x2c6c2aa8d9d0709 0x67c37287351922 0x2fa42c680af09be) (w 0x1a61a3811f0946 0x118403882990591 0x20e0fd89c480ef 0x8161d885650dad))))))) (q (q (q (q (q (q (w 0x1bec0c883cd1331 0xcfc10286e50eee 0x131426d8083068a 0x243f2831d064a) (w 0x15941d880770f3e 0x223448888ff17d2 0x257a041ce2505fe 0x389417b4205924e)) (q (w 0x9c6712835a8493 0x3262164ce250db9 0xbde377873b077e 0x31ea162ce250589) (w 0xcca042c07b010a 0x38940f742ff9c4a 0xbce71282f283df 0x40a16ece2505b9))) (q (q (w 0x389407a41039c4a 0xb6671282d881eb 0xb6a082ce250209 0x38940f342db9c4a) (w 0xb0e71282c283cf 0xcb2169ce2505a5 0x389419b43259c4a 0xcce71286ce865b)) (q (w 0x12720e2ce250389 0x389410343379c4a 0xd6e71286de840f 0x1b8a1e6ce250dc1) (w 0x389405444139c4a 0xb0671282c08153 0x1bca190ce250641 0x389400144159c4a)))) (q (q (q (w 0x109e7128b168007 0x19ba04bce25012d 0x389438a44299c4a 0x10d67128710885f) (w 0x1c7a221ce250e39 0x3894218444f9c4a 0x55e71281568863 0x3da125ce250495)) (q (w 0x389419440f79c4a 0x115671286808653 0x9aa03ece2500f9 0x38941e3426b9c4a) (w 0xa567128294878f 0x1bc222bce250b81 0x38940ec44639c4a 0xc6712803083b3))) (q (q (w 0x1042233ce250bd1 0x389407e44119c4a 0x266712809881fb 0xbf2180ce250601) (w 0x389417a42fd9c4a 0xac671282b085eb 0xf221c7ce25071d 0x389428843c99c4a)) (q (w 0x3fe71280fe88d3 0x22ea175ce2505d5 0x2372236c8cd1942 0x7260e484718726) (w 0x30fa23cc29b13a5 0x11d41a8447b8d32 0x182c43940d381a6 0x182c446435190d6))))) (q (q (q (q (w 0xb6c11744899106 0xb0424d8c7b010e 0x124e21a80e0845f 0x6b224bc5bf1c99) (w 0x48c43a44938926 0x18240e0449d900a 0x12b609184d88957 0x1a4458e44b19cb2)) (q (w 0x21cc40181131646 0xb5c43044b18962 0x219c09187f685af 0x320c24982d70962) (w 0x10bc0bd8c7a8247 0x1d621a807482f7 0x5ea16bc4350f85 0x268c0bc80f50232))) (q (q (w 0x22cc2b087988233 0x10b415841798c16 0x3744499854d17ba 0x134c2d681790aa2) (w 0x317c027829d03e6 0x205c07c82450642 0x1b544a589ed0706 0x12343b887670dde)) (q (w 0x13e1cd81190692 0x1441e98a8500ad 0x7c7268c7b015a 0x7cc64a86250032) (w 0x2c041728109022e 0x1b5434c868b05a2 0xa3430985510692 0x180c21682dc803f)))) (q (q (q (w 0x134c2d6854717ba 0xf8c5bb8c050756 0x1234382873f0f0e 0x27b20bcc4610736) (w 0x1bc0bc86ef003e 0x15446e880f308c2 0x182c30988b30f32 0x118c05481ab009e)) (q (w 0x40c1ad832d03aa 0x464246809702da 0x1941fe401f8c3e 0xb34173404f81f2) (w 0x1961a4820b05ca 0x277c3c38b2f01d9 0x91418880650daa 0x23941a489ed0706))) (q (q (w 0x1046e640658c16 0xb941738c0501d6 0x249c4a581bb1602 0x22cc03286e50dda) (w 0x30c29c860b11ca 0x24ec00f804f1ba2 0x136404b83490232 0x4fc35f401f97d2)) (q (w 0x64213404186ae 0x1a64204814f0752 0x1c943828707022e 0x2c8426b84e1141e) (w 0x6ac3cf80e508c2 0x118c054802f0736 0x23fc246816d03aa 0x254a027c90f1176)))))) (q (q (q (q (q (w 0x1aec1b0814d0002 0x2c0440b8cdd0b6e 0x27b412286d50d32 0x61a483830622) (w 0x1961df881719b9 0xe0c4f680010e7e 0x189c53e406f8692 0x3ac6938cdd0a3a)) (q (w 0x1cec0dd83bf1cea 0x1e1c3c286d50187 0x23fc02787e500de 0x70408c88bb1212) (w 0xd241c1830d13da 0x31ec0288146809f 0x325431280191c9a 0x2c0462f8109022e))) (q (q (w 0xc840bc86d505a2 0xbc0d5879f051a 0xd6c0ea84630152 0x23fc246816d0206) (w 0x15441868245121e 0x22ec475855711ea 0x1e12028c3490232 0x27b436a80010186)) (q (w 0x192000c3490706 0x1f94000873f0f0e 0x27b41c1804f00a2 0x46445d890911fe) (w 0x11ca000c1c10692 0x6ec73a80eb02d6 0x2b341f1404f8e76 0x1e7c084846116ee)))) (q (q (q (w 0xbc1cd81ab029a 0xcb40ea84630152 0x1cec580804f0fca 0x1bb449389d50cce) (w 0x243c00086e50dd2 0xd2408c88bb0382 0x7c43988ff1212 0x124c04b8be9091a)) (q (w 0x624481ad0246 0x320a00fc32d0151 0x25c1c740018002 0x31ea028c67f005f) (w 0x1f0a032c0f5020a 0x40288249005e 0x31c03c40019906 0x1ffc2b383b90692))) (q (q (w 0xd62017c7fb0fe2 0x12b404b802f0232 0x21d45888040805f 0xa3c07c83ef07ee) (w 0x1bbc4a5873b052e 0x1dc43b3876f0ada 0x30b422f857316fe 0x18bc03a8097005e)) (q (w 0xbe0008be90baa 0x66a020c3010f85 0x1a842b7818f0866 0x13042c987870daa) (w 0x23d408885af1716 0x1be1a488eb11fe 0x18cc1aa860f0939 0x22ec245806f0952))))) (q (q (q (q (w 0x166c3cf809711d6 0x245418689ed052e 0x44c2728b230dca 0x3c2037c80310e6) (w 0xd24401806f08be 0x24641df406f90e6 0x13a03ac315031a 0x1bb449386671602)) (q (w 0xb52027c6e50dd2 0xefc03a8737022e 0x13c4f68315051e 0x113c28d404f8692) (w 0x46445d804f0fca 0x23fc47582d700de 0x175432d802f10e6 0x6b40008be90c5e))) (q (q (w 0x2402000c4891906 0x25c3e1402f80a2 0xe3c124802f11ba 0x16c05840018002) (w 0x532017c0cd0192 0x1a4428f8385018a 0xd2459183390dca 0x1463058468809f)) (q (w 0x7c202dc2fd0001 0x10840234035806a 0x11e00283a90832 0x41bd809700a1) (w 0x16a037c90100b6 0x1bc46e87c3012e 0x31d2000c00105f6 0xc04193405b8c1e)))) (q (q (q (w 0x31541de406f8002 0x10ac36440758946 0x147c1518c911c82 0x91413383390ce2) (w 0x204c1a481e1009e 0x137447f888d01c6 0x1d2027c11b17d2 0x4037804f0c12)) (q (w 0x1d61248872809f 0x13c274838f10e5 0x704304804f8002 0xf1c3d1404f809e) (w 0x168c0f84079899e 0x123c1d184968163 0x30e19984a10c02 0xd2062cbe511ea))) (q (q (w 0x102c20384a10b46 0xb7407f80b0806b 0x7c2fe860507ca 0x1e1200fc1a9065a) (w 0x1f944c0878705ee 0x200c06288bb003e 0x242447f84dd104a 0x1d40008017025a)) (q (w 0x31d400b888d0f86 0x7e000804f17d2 0x32441a0853f0e15 0xc6439e89d880eb) (w 0x1aea058c4dd0522 0x1d2062c34d0686 0x252c333873b15b6 0x1b9437486ed0a32))))))))) (q (q (q (q (q (q (q (q (w 0x1a145a986bb06d6 0x2c406280b109ba 0x23fc45284dd04de 0x1f94081803480eb) (w 0x463a801700ea 0x223400b888e806b 0x31d401a862c8163 0x13c000801f0162)) (q (w 0x3543e1401f8956 0x13e32b844e806b 0x31648782c711ed 0x442a780eb0439) (w 0x111439a811b0d0a 0x23d42ac81fb1c26 0x13c47f88eb0fca 0x46c26e80c5002e))) (q (q (w 0x1e7a027c2fb006a 0xc9400b880303d6 0x1c6c3488e5b18ea 0x46c412804f0af6) (w 0x13e17d803509ba 0xbcc062c36310e5 0x18d417e804f018f 0x13e000801f0946)) (q (w 0x1e7c3488e2f12ed 0x22ec4018317147a 0x31d419280170cae 0xd4412811b09ba) (w 0x18e448440c985f6 0x33406480c6819b 0x7c251804f05fa 0x204a00fc4ab0002)))) (q (q (q (w 0x426e80e30d6e 0x1ba027c349003e 0x1374058804f0d56 0x23b2027c01f0002) (w 0x312037c8eb0cc6 0x4251804f071e 0x35612480348193 0x5c22780750fc9)) (q (w 0x2c406480d518ea 0x18bc00f85d50cb6 0x4251804f018a 0x1d630488ea809f) (w 0xbf4027c4ab009d 0x16ec00d806a8193 0x1a1470e86910e6a 0x1ae5f4811b09ba))) (q (q (w 0xb1451f81650141 0xc9403587e50206 0x209440181b711fe 0x46c20b80170f3e) (w 0x38f445d406b89ba 0x46c63a801700d6 0xd4064801f09ba 0x31c000804f05f6)) (q (w 0x12ac02780010946 0x7fc0f18d54803f 0x19cc5e481dd0d22 0x46c1d8855703a6) (w 0x41db88dc809f 0x7c469860f003e 0x268c16c81068003 0x23b400088c311d2))))) (q (q (q (q (w 0x7c251806e803f 0x134c48d401f8c12 0x286009800080d7 0x182c00fc01f11d5) (w 0x326307801e818f 0x31c071c2d71199 0x123416082ba81cb 0x1f0c17d888c81db)) (q (w 0x3ce09d82f481e3 0x3d632a8443072d 0x9b2082c0650481 0x46624684fb174e) (w 0x12405a82ad01a5 0x81c2108065039a 0x241c4d1849904fe 0x19540d1848d020e))) (q (q (w 0xdec009890f025e 0x243c09980010286 0x243c072817d0002 0x31c4668001018e) (w 0x2422024c01f0c1e 0x12602480b5818e 0x3d2069c0c70081 0x39632a832d114e)) (q (w 0x355c0e6825d0505 0x2e8c2fb800500fe 0x386408280b7131e 0x22ec153847f0836) (w 0x195401f826b089e 0x3d61c7887305fa 0x50c07a80c9121d 0x31c00080490946)))) (q (q (q (w 0x6bc07240c981a6 0xb7412b81f081a7 0x396081818501fe 0xd3c5e5806310e5) (w 0x310c401879f0492 0x2234000865502a6 0x124064805b05f6 0x18e06387c3003e)) (q (w 0x32407fc37b0605 0x392083c0630286 0x7a054c0a90c0a 0x31c083888d05c2) (w 0x12d444641078002 0x12400f800105c2 0x2da091c063018e 0x7c28d8e191aae))) (q (q (w 0x2de06380010246 0xb0c0b88b3d0a95 0x584605412f86da 0x367c5b785f9011e) (w 0x6e415680b9004a 0xdb406982c3090a 0x12ec0f283ac804b 0xd0c35d8ce71402)) (q (w 0x334c3bc8190811f 0x1a14253808e8173 0x23e00f85710092 0x2541f485ed005d) (w 0x13ac6448459073a 0x2e46738687011e 0x1e7c14c812f0686 0x34c13087e5004a)))))) (q (q (q (q (q (w 0x23fc024865504d6 0x22340c38143114a 0x41c000812305e6 0x22ec039801f0ae2) (w 0x32403180c7016e 0x2d4063801f0a36 0x400981ac803f 0x10d401f88ae804b)) (q (w 0x941a880e10002 0x3f4134402598ea 0x187c49d402f836a 0x92425580248093) (w 0x4d4459402581c2 0x175443580a1115a 0x18e012860b003e 0x11c315852317e1))) (q (q (w 0x241c0328b6702d2 0xa1c18689a3178e 0x166c3cf838313da 0x7c1a48001121e) (w 0x7c4df804790e6 0x632047c8730692 0x28402340958296 0x1ac401404780c6)) (q (w 0x50c000811901da 0x11c372894b10e6 0x94050808f11ea 0x18c0e0404780c6) (w 0x11e40794047808e 0x9400f8001071e 0x4c1ac4025808e 0x943748769185a)))) (q (q (q (w 0x4f2012c01f0002 0x18e47a848d0582 0xe3c03184050475 0x11c00f8001004a) (w 0x940e08609004b 0x9c4354025835a 0x1454476888307ae 0x9c30582ce804f)) (q (w 0x9601280278002 0x9601281c10c12 0x92023c60b00dd 0x23ac031c60909d2) (w 0x23e031804080d7 0x164c2d981e30515 0x46c47f8be90b5e 0x7c2ea81d90fca))) (q (q (w 0xfc45d81050072 0x18c01284a310e6 0x9dc11740a18002 0xfcc418843d0016) (w 0x18bc25483cb0252 0x1fc002801f0baa 0x44405081e0816b 0x22ec08280b511ea)) (q (w 0x128c439803f0236 0x400f8063004a 0x183c035408f811e 0x18c047890f0143) (w 0xbc65b8802811f 0x21cc3e1803f1176 0x403180250946 0x146c00f808f0536))))) (q (q (q (q (w 0x23a017c06b00c6 0xbe017814301fe 0x9e01780a1004d 0xe3c013402f8492) (w 0x39341d1836e80d7 0x17541ff8da3065e 0x401284a3003e 0x126c34c8888811f)) (q (w 0x11dc601800b0ec6 0x7c2d78001089a 0x14a46d582ee816b 0xbd42ea855f020a) (w 0x7c03588f5080a 0xbc01a82cf004e 0x2de01280630002 0x2dc2408de30169))) (q (q (w 0x23d420282f517ee 0x9c00f806b0ad6 0x40178035059e 0x69a05ac02500c6) (w 0x97c30c85ff041e 0x2de16d82d90c56 0x18ac103820f05e1 0x9c16180b71286)) (q (w 0x39c23d40b7820a 0x9642d082dd0ec6 0x17542cb862317aa 0x7c14d80270586) (w 0x2dc19e80fa818f 0xbbc1d180a7018e 0x6e429280930f3e 0x19c0ec829b016a)))) (q (q (q (w 0x41409b85af000a 0x23d420282f5011e 0xbc01a82cf004e 0x7c2ea806b0abe) (w 0x4031890f004a 0x56437c84ae80cf 0x2494357818b1456 0x16d437286e90d3a)) (q (w 0xd3c08a830708f2 0x7c14d802509da 0x77c44482dc811f 0x1ba4357866704e6) (w 0x1e7c103838500da 0x5846fa8d7b067a 0x14e404782f5026e 0x4143f2803900ce))) (q (q (w 0xb0c2ea83dd03b2 0xbc01a802711d6 0xb3c14d8025121e 0x1ac2b5800100c6) (w 0x16742e94039803e 0xba409887090dde 0x10e41d884e70e96 0x229447f85af13a2)) (q (w 0x15ac45d8a7311d6 0xe4167806b0536 0x940008063003e 0x9408a853480cf) (w 0x199c5b38422811f 0x17ec30086e90c56 0xcf41038d97070a 0x4dc10a81611af6))))))) (q (q (q (q (q (q (w 0x7c2ea862f000a 0x1e7a049c0270586 0x2c18681410566 0xc424d83cf05ba) (w 0x1942b582c306ba 0x9c04782f50126 0x22ec039806711ea 0xa6c01c85d509e2)) (q (w 0xbc01a806b003e 0x94000890f059e 0xcb45a7400180c6 0x60508000803f) (w 0x4475853107b5 0x1ed401087c6804b 0x41808041004f 0x242406d8910805f))) (q (q (w 0xd2018c001119a 0x1f44d140398602 0x182c012406391a2 0x12841d1800a80cf) (w 0x1f6096833300d7 0x9a017c039005d 0x173424f40278002 0x335c0ed85ad0736)) (q (w 0x1ba449289b913aa 0xe61d8845f0dca 0xafc726850702ad 0x23e22486490826) (w 0x134c1f0800716b1 0xf9428f839b16ce 0x1f94380873b08c6 0x2d9420786d10da6)))) (q (q (q (w 0x185443981431006 0x24241e688bb08be 0x1e000891101b6 0xac11b82550435) (w 0xb4c5b38bd5000a 0x147a049c46307ca 0x1a6439f89f5125e 0x117c2d983af031a)) (q (w 0x28600083150e1a 0x1b5434c8b6b0129 0xc5425d80a10e96 0x131c39540958402) (w 0xebc4fa851f0aea 0x1b9437689b90e76 0x61c04987e5012a 0x22ec2a9845f000e))) (q (q (w 0x181c484858308e2 0x123406d8033079a 0x945f485390a66 0x243c30a88ff005e) (w 0x19c48888cd10e6 0x1b9469340078002 0xd1c1ec80af1b5a 0x24c07a88dc8127)) (q (w 0x23c22788030fca 0x128c48881430c92 0x6c00140958002 0x2bc6d6869101ba) (w 0x24e08d84df0126 0xc8456f82431c35 0x52400d86930b66 0x1a6449289b90ade))))) (q (q (q (q (w 0xc4c3b187570daa 0xa7c2328b89170a 0x6041f2879f0b2e 0x185447f87e50206) (w 0x200c08d8d631222 0x3342a981dd0126 0x1c4878025012a 0x19c5f4802f10e6)) (q (w 0x116c0cc40a18002 0x29e18a83350976 0x6c2ba80e908ad 0x1bb4333873b0292) (w 0x28400880a70dd2 0x23fc5f48d6303ba 0x25406685530236 0xbc0338873121e))) (q (q (w 0x1cc2050c025000e 0x237405ac98505b2 0x244401780950142 0x19c487800710e6) (w 0x6ac22a40958002 0xcf407380388143 0x1f9402780a70332 0x1354241879f0142)) (q (w 0x23c066823d08be 0x237404983891006 0xfc2ab83b103ba 0x128c08d80951176) (w 0x2444439890f000e 0x2fa4017806711fe 0x943078001004a 0x458f4007871e)))) (q (q (q (w 0x430583da804b 0x82404f824a805f 0x303201cc08b0646 0x262027ce4d065e) (w 0x80c334408b8412 0x37c40d9898d010e 0x19c02040878206 0x16f4077874c8083)) (q (w 0x19c47a8911119a 0x233204ac001000e 0x1cfa04cc06704e2 0x27e2ee84e303f2) (w 0x19c46683a11221 0x5cc04f40a18002 0x1a640b5409f8656 0x8b439f80eb01d2))) (q (q (w 0xa3c35d809f13ea 0x24545eb83190622 0x27e1a3811308be 0xe2c13180e91929) (w 0x199c51781490036 0x27c37286e9124e 0x6746c0401b8226 0x64c29b879f03ce)) (q (w 0x393424387411376 0x90c12a80190056 0x2d9c20f842501a2 0x165c627839b17aa) (w 0x131c315849f066a 0x81c30a88eb099a 0x2f74032837b024e 0x6c401850d091a)))))) (q (q (q (q (q (w 0x22ec696803308e2 0x2643f2890f0142 0x21cc02080951212 0x23d44888be911fe) (w 0x403388cd000e 0x53403084ba8033 0x45c086402b845a 0x27d439f86990056)) (q (w 0x23fc5f483150032 0x10404c87e510e6 0x2444019847108be 0x243c05088bb119a) (w 0x403380951212 0x131c2bb872a8033 0x1cec73a89f50a3e 0x6437486ed13aa))) (q (q (w 0x200c2868bdd00ca 0xcc238845f0036 0x21cc47f8be9091a 0x1f94484800711ea) (w 0x22ec04a8d2d0132 0x2334020890f0142 0x70400080671222 0x392448a401980ce)) (q (w 0x2bc11086e5121e 0x6e0008911068e 0xe7c39b89d51935 0xc5419a866b0aaa) (w 0x131c266811d0242 0x12942a2866c8057 0x1cec2aa851f07f2 0xac37486ed13aa)))) (q (q (q (w 0x48422f84cd098e 0xec2e8402b823a 0x1861a384df0126 0x256401808f0a35) (w 0x2fa423585bd00c2 0x244400388f511d6 0x64020806710e6 0xec12940618002)) (q (w 0x137c04980af0d22 0x27fc1e087348077 0x10241d18213191a 0xf419e83450466) (w 0x243c32e83bb033e 0x145448888ff06f6 0xec40189090236 0x8ca01ec0010206))) (q (q (w 0x6542be81a70b4e 0x313c0c1819702c6 0x1854196801f07ca 0x40c01c879f007a) (w 0x1454488837b049a 0x10401d880300c2 0x12a45f488730032 0x4003806711ea)) (q (w 0x46c61a86c2803f 0x1b5434c81fc8073 0xf608d873f0dde 0x24c4049c3c513c1) (w 0x1b042c883350632 0xf428f82a908a6 0x4401c8345067e 0x66201cc4cd0236))))) (q (q (q (q (w 0x145c26d83350126 0x46c00884cd0072 0xf41a28c348073 0xf2049c51d0e6a) (w 0x2662908a4b051e 0x26422d8af30669 0x24c26d811b0022 0x24940758450813f)) (q (w 0x337437283c51262 0x148438483350b22 0xd1419f803d0aea 0xe404984db013e) (w 0x1f94008874d0c3e 0x1c47f88bb003e 0x10403089090236 0x19c5f488730032))) (q (q (w 0xe6c0ad8724803f 0xf7448884a10116 0x1c47a80010206 0x21cc01d88030236) (w 0x242422f8d2d17d2 0x6400f806700c2 0xd1401e408b8082 0x183c01c89f50132)) (q (w 0x7c22f808b0fca 0x23fc5f480611212 0x104033887311d6 0x2634027401f8032) (w 0x104407e84a9011a 0x22ec01f851a8073 0x23ac3e18039007b 0x128c00388f510e6)))) (q (q (q (w 0x19c00f88dd0032 0xae40ad81508073 0x200c2fb82a5050e 0x193c2ae8395017e) (w 0x21cc23585bd001e 0x64488800711ea 0x50c033801f11ba 0x5ba007c0010072)) (q (w 0x243c14f8599063a 0x113424085f10f3e 0x20c41f985ad0016 0xf2c03f8129055e) (w 0x1cc43f28065041a 0x244447584a9010e 0x7c46e800711ea 0x4033800f1212))) (q (q (w 0x237400c84a3007a 0x19c4758873003e 0x2c7c4884007871e 0xbf4446400f8002) (w 0xbf400380de8033 0x7c0038018803f 0x23ac010806e800f 0x10d406688ca8033)) (q (w 0x1c22783030c92 0x128c0108030803f 0x24540b98c108073 0x1a7c39d86e50316) (w 0x47c26f86d3124e 0x23c4018347153e 0x5c06680b10fca 0x72421881fb02aa)))))))) (q (q (q (q (q (q (w 0x40038c750072 0x10607e80c2807b 0x232c3da88c5115e 0x22ec02088f4809f) (w 0x13c00b80cd006a 0x10c400f8039007a 0x4007801918ea 0x31d40078039018a)) (q (w 0x7e02e866a8033 0x6201cc0270f85 0xd1c19d40198956 0x92401c403d800e) (w 0xc9c12480188073 0x112a00cc0190072 0x16ac1f585f504ea 0x100c49c8375066e))) (q (q (w 0x71c1bc85410b86 0x13f419782fb0c9e 0x1c20884671c9a 0x242412480fd043e) (w 0x3c00c80671176 0x14c404b401981c2 0x240400380190083 0x17604b8006809f)) (q (w 0x23ac5f4803b0129 0xee00c800f00ba 0x2234030c415121d 0x21cc01d800f0382) (w 0x13c46e804f1212 0x2424140890e8077 0xec027800f0382 0x13e179888c8077)))) (q (q (q (w 0x1c1bd80cf0031 0x21e6b8837c80ff 0x36ec0a2408b931a 0x1e7c0fd808b01ce) (w 0x46c15581cb11ea 0x13cc2988873111a 0x1fc31a81ad0c9e 0xec009800f0032)) (q (w 0x2674005407f800e 0x2e08182c9131a 0x1fc046c3291275 0x21a049c00f0076) (w 0xa8420e40878746 0xb6416d8d710c7a 0x14c1be836903da 0x19403d808714c2))) (q (q (w 0x8fc0e680930116 0x50c32784f30016 0x3c03f82c30032 0x2e31a837b0076) (w 0x18d400cc08d009d 0xec007807f0016 0x22ec010857e8017 0x12a005c00b001e)) (q (w 0xee1ae849b009a 0x314464683b300a9 0x1104059842101ae 0x12e23e85bd01fa) (w 0x127c150842101b1 0x31ec248842902ce 0x11f407e81250096 0x12e2de89f71c9a))))) (q (q (q (q (w 0x13615b847d0145 0x1341d48b951c99 0x12e07e804b04f2 0x12c1fd84750635) (w 0xee2de80fd0076 0xde1d3809d006d 0x85c04d845d0a99 0x31f45dc82790542)) (q (w 0x141c30d89f70ef6 0x142de83d51c9a 0x1dec21b404b800e 0x12c23a850f0176) (w 0x3f401d8081006e 0xecc2a640378b7a 0x367c06c8217037a 0x16f41ea804b08fa))) (q (q (w 0xd7c0038279000a 0xec014802d03de 0x19242274005806e 0x1a44d188cc8053) (w 0x40c47f88731006 0xa6003802918ea 0x1f9400d803100b5 0x72447588731006)) (q (w 0x32a00dc0010052 0x1c18682ff04f2 0xb605480068053 0x6a41ee8d510052) (w 0xa4628817e8063 0xb41d380a5038a 0x93408183dd1c9a 0x1bac5a481888053)))) (q (q (q (w 0xc3417f8a4704f2 0xc4014850f005a 0x15c403b88f50b7a 0x233403884610532) (w 0x1e7c0e488eb10e6 0xf7400481a90256 0x263e18001000e 0x23d43cf81b10009)) (q (w 0x133c18e808306ee 0x72443987e5119a 0x23c63a83dd0256 0x244e48001000e) (w 0x19c00d808f18ea 0x1f0a002c00f0016 0x1433f80098492 0x6e047893a800b))) (q (q (w 0x50c1bd8303000d 0x1fe2016c0050053 0x1dc434c83931ca2 0x10400080070612) (w 0x6c00380050016 0xa043a64005801e 0x16007802d000a 0x1400dc05101e1)) (q (w 0x1dfc1188874805b 0x5c304800707ba 0x2a1a018c021035a 0xc3c61a81f3067a) (w 0x16f40a683ab0d22 0x200c47a86511242 0xe64439846d111a 0x1cc1ee80070946)))))) (q (q (q (q (w 0x29342a74037800e 0x17f424d80e7123e 0x16f418f8d1d0bf6 0x46c47a865106ca) (w 0x128c439846d111a 0x17401b800700ba 0x1c018807307ba 0x2c016803111ba)) (q (w 0x2c2016c005001e 0x840d682f30c12 0x3c002802d009e 0x1448489a7000b) (w 0xb609c88cc800b 0xc6298802f805e 0xd1c3f2831d0701 0x200c0df8299023e))) (q (q (w 0xaf4439890f0f3e 0x71c185821f072a 0x1f0c00380fd0822 0x14007802f0062) (w 0x412487c6805f 0x31d412489c88063 0x1401780310652 0x16f41028644805f)) (q (w 0xbe017801a806f 0xee003859f1005 0x5345e082050d21 0x46c32788f50b7a) (w 0x1c0398ca10076 0x2c033802d10e6 0xb6002800f005e 0x3a01dc2870a59)))) (q (w 0x106002802d011a 0x3094060800d0431 0x8e400a83710802 0xa144018b31046e) (w 0x100c2c08109022a 0x23d460583b1044a 0xb0c327807307ba 0x6c0070652))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,2435096330065307287556),(2,1835120),(3,40),(4,12281905176),(5,917576),(6,5172611205551647998298105645178905),(7,254),(8,436899197472710678),(9,15101255881),(11,16979533911),(12,1148550411231617088),(13,524312),(15,122406174390856415067578372),(16,17114521721),(17,34155733401252737667211269),(18,2080889),(19,83571004588056),(20,12214345753),(21,10323037394719272093021225586135656825505437687831),(22,132503365877825),(23,16174153752),(24,17047150616),(25,17114603735),(26,83571205922840),(27,1022615853111104415444417044502),(28,12281626648),(29,77380144857960215316111409),(30,3800421128089568149535),(31,1139534415144755255),(32,132499272237121),(33,1052283189273656539128162230280),(34,262474118556631218402674139167),(35,14362312825),(36,1024121),(48,140200685568120),(49,139646433148952),(50,1220742),(51,121),(53,116012302803092),(55,14362312804),(58,1024100),(60,7748335141225868533784),(62,113263187796088),(66,110510717673609),(72,900803498022608937),(75,53332085645337),(85,515044717463179285298995593348),(88,105561438478400),(90,1148557009308360824),(92,31435797845041965414195208),(94,34156213156237182209867793),(98,117659959001142),(103,105565330415641),(106,100613636153368),(113,8053768216),(114,846774597219229737),(123,1148557003871985817),(124,107),(126,1253525),(128,13490167941),(129,1286293),(133,631421964108125508379063353534),(146,87421443301508),(156,140203907621079),(174,980480550526275350749570637851),(175,34155733464316877956636703),(176,8523251546600273862791),(186,42041703674901631070702852877240950825),(208,140200686117036),(214,1753174),(224,1024120),(225,9408924968812025192593),(226,12685000861),(228,15033417824),(235,38085258954455229361668140),(244,235851754471504),(246,140200551833772),(248,94569074032681),(251,34155991790795351010910216),(259,16980091054),(273,1441255792191217705),(275,34154847921514999659569172),(277,31433842382078812268707848),(282,311992928758686608703401328670),(291,1148550412104114353),(292,1499289),(295,105015844151461),(296,12819341489),(306,110511590187161),(312,1761437),(318,279807698175895001061485166640),(324,77077876509567861988524222),(329,9408857406568660320428),(330,1148557008368713911),(336,132503634845841),(346,77380661380308377942892734),(353,1499315),(357,137454121574547),(359,123703380607040),(364,1548437),(366,103366039732372),(369,2398355982998929981462),(373,140204712927389),(378,824245601549139993),(380,5172633491494854183167556318314591),(383,12684992669),(393,34156139369251541522808880),(394,122113314206249757130022941),(401,119860794826897),(404,1148557009375469751),(408,37783101313557161721536541),(425,20106723552424035064771149813984239641),(435,89464680079549716725309476),(441,1144053408674095230),(451,1148548761964257439),(452,436896997912944662),(454,819724409534857270),(456,1134976383652405334),(457,1008875593884500054),(458,132506252427473),(464,140204712845513),(474,69277353427011),(484,1148541064711839840),(488,9408879933364500881543),(493,69277353541718),(495,1080933187922559062),(498,139105000063133),(499,117656066662507),(502,1260139123313870607846448365679991737173786653),(504,8560325195776761331845),(515,16979886237),(523,34155733495824480477560849),(538,1761433),(541,4169401061503622676497),(543,1010193228122389529720080900162),(566,64684910587500728492040217),(568,123153758814294),(586,9408879922918737567889),(597,125),(628,8322490455),(649,309519164669266573278274854934),(662,77380144857960215316136109),(664,991319),(665,1884387),(671,983009019209995691254937231378),(672,1148550411231813822),(676,99136086627477144262221829),(686,1148550411634614491),(687,131957033582633),(693,7584161833),(702,631421964108125508378056581279),(704,631417430340685599752828690440),(710,15034138720),(750,1585329197751590943),(757,1139528366891671624),(776,2398355979149095649300),(816,1139533865389334624),(819,3449113),(821,1823994134176776196),(830,2398346968101550211089),(831,12281913368),(843,3514649),(846,3383583),(856,3481897),(857,34155733495842075348271145),(858,3547433),(874,3547447),(887,3547457),(921,37783101282031964329943069),(925,3514721),(934,2064504),(942,3481969),(946,3800421132487614603286),(1063,7416307274094698725521),(1097,140754468864148),(1168,3579060201952221798408),(1170,3383639),(1176,2398346971949840908308),(1181,2064505),(1182,3468379737509561810964),(1202,1761301),(1218,140204712927420),(1258,3449161),(1274,1585329197751697481),(1298,31433842382079911780335624),(1300,56829324605287432133439569433671221335),(1317,3579082725450198794288),(1399,911200342696349283335164002352),(1403,1441214007528095785),(1410,1445691218205073430),(1448,139654889193573),(1500,9445881521099398504670),(1515,1441187618577842207),(1524,67),(1554,9408663734191356371094),(1555,936859236700397701),(1593,1396163716931960851),(1594,2064508),(1597,9798992004),(1605,1148557008301383839),(1607,1261055726500126728),(1608,193520556818509),(1639,279807395833728110513388732462),(1644,15089828501747556081668),(1646,14905446628856040898589),(1663,9408924972110761615519),(1678,9445881521099398504638),(1685,14905446628856175190060),(1703,1148555356684542047),(1719,1148555357825917087),(1720,1148541615004549240),(1721,981896882443313287),(1728,1441214007528112145),(1729,4169401061503622692881),(1746,1261055727171215367),(1772,14942322109752514502662),(1788,3579060207449779937300),(1793,544975689837912084),(1811,89466598545441380863647761),(1830,14631420108),(1839,108202661339699891323461673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742545 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x844512803b0525 0x17ec2fe8a2903e6 0x191468e8e4d09a6 0x16f4161864f0a82) (w 0x1e7a00ac0070aba 0xbfc0e182dd1c4e 0x1c47585710206 0xf4403282dc8077)) (q (w 0x17d4726825904b6 0xc741bf82870a5a 0x2ee42fd803b0fca 0xca448782c30c9e) (w 0xee2ae83950b7a 0x7cc176805700c9 0x944512809105ba 0x2b414382a1049e))) (q (q (w 0x16040c7852d0756 0x7b401d84d31ae2 0x1bb400a833d06d2 0x1a5c34e89250d62) (w 0x45464786910d2a 0x342de8cff1006 0x23ac2b88139119a 0x1cc0a183dd0082)) (q (w 0x3c327800b005e 0x1c01682c3000a 0x23bc1b98b50801b 0x3400288910002) (w 0x11b447a40158002 0xb600383dd10e6 0x323c6b880370d21 0x200c2fa81a10b4a)))) (q (q (q (w 0x91c1ca811b056a 0x1574439888d070e 0x6b4298802d0b7a 0x1c32780730272) (w 0xbc002800b002a 0x6400a400b801a 0x16002800d0016 0x14484853107bd)) (q (w 0xfc409240058002 0x1e8c03c87328017 0x10d41e48c750f72 0x1c24682710742) (w 0x7400f400d9176 0xc5463983670452 0xa6c37786d50d6a 0x213a00ac00703f6))) (q (q (w 0x2e07e80890016 0x1d8c5778d6f040d 0x2c3cf8465002a 0xf440182650fca) (w 0xa6c2ea88f50abe 0x1f430a88ff0ad6 0x2c145eb400b800e 0x1d745774015823e)) (q (w 0x119419e8d810dd6 0x35bc3cf8647040e 0x5440184950a1e 0x185403e800b0b92) (w 0x1d34003856b0536 0x21cc3e188cd0b1a 0x19c45d800d17d2 0xa4005c00f000a))))) (q (q (q (q (w 0x562b58006801b 0x2c004867f0015 0x224c07e80268013 0x175449d864b002e) (w 0x2e0128009000a 0x224a00cc0011221 0x31d4325898505b2 0x2400580190382)) (q (w 0xe4a004c0050baa 0x14c40008007012e 0xe8446f400b8012 0x1c04b88b11182) (w 0x76005890e8033 0xe941d18d7318f5 0x21419183f307ea 0x157c14a82cb091e))) (q (q (w 0x7e00386150a66 0x4041f2825903e1 0x572012c007080e 0x14fc0c585dd1922) (w 0x3a434e86670e76 0x184437286e90dda 0x45426f829b070a 0x1ac24d4027800e)) (q (w 0x28940228920805b 0xbe00381150172 0x309c14484470155 0xfec1e185c908de) (w 0x33742298dd8806f 0x39c4988df9127a 0x16402f8037005a 0x9c19e834b005e)))) (q (q (q (w 0x1e7c00f8539039e 0x61c26f8115082e 0xa6c1bd80150baa 0x23ac47f88dd0286) (w 0x185401287e5114a 0x353c6c14027800e 0xbe2017c015017a 0xc1433e843b0212)) (q (w 0x2e40fb802f046a 0x1e7c0e8806d08ca 0x542ea8539003e 0x237416f814306f6) (w 0x943f288eb11fe 0x1c40183710c2a 0x143c085401f8002 0x23d40b08065005a))) (q (q (w 0x9c4018371003e 0x7e161837b0baa 0xb72012cccf07d9 0x1a5c0ef86ed0446) (w 0xa6c00a814d0456 0x7c0064027800e 0x3c00c800b003a 0x2c45d8009000a)) (q (w 0x2400581c08013 0x23444c283908013 0x4c023400b8002 0x2d4487400d8012) (w 0x175400680011222 0x17aa006c0050012 0x22fc45e88bb0066 0x12ac0008009001a)))))) (q (q (q (q (q (w 0x41ed88ea8013 0x841f38174801b 0x31d41bd80e3000e 0xe3443940138baa) (w 0x7a2009c0010026 0x397c3b287490056 0x66003845f002a 0x34ac4ea85490cd5)) (q (w 0x4842908a4b0e6e 0xa6c00a802b023a 0x75a00ec00708be 0x5413e82e303ea) (w 0x7e00080070536 0x4400f83450049 0xc4418c801d0712 0x6422f829b002a))) (q (q (w 0x81c5774011800e 0x134c375857d0eba 0x23d400886b315ee 0xa6c1bd80150032) (w 0x23fc30a845f0baa 0x1f94003815f1006 0x1bc0af880301ee 0x128c00b8035018a)) (q (w 0x140e4800f0026 0x31d45f4800907ba 0xe2007c0290002 0x11c2007c00f01aa) (w 0x460038001012e 0x8c0bb88a50005 0x53c4fa860b021e 0x1ce457b8da5029a)))) (q (q (q (w 0xa6c02186eb0d2a 0x1c0048073000a 0x237c33088dc8007 0x44251806f0006) (w 0x18a001c4ab001e 0xfc062400f8002 0x128c019800e8027 0x32007cc750026)) (q (w 0x1d4007400d8c1e 0x3c30780090006 0x2332007c0030012 0x33c00740138066) (w 0x1ed2007c00706f6 0x12ac0198249006a 0x5e00780030062 0x244446889651c05))) (q (q (w 0x1f6200cc001000e 0xbac18682f506a6 0xe441da800b1916 0x400380f90042) (w 0x2400680190026 0x2e00b800f0006 0xbd408a82d9004d 0x24444878c8b130a)) (q (w 0x1cc161806f0c16 0x3600380010946 0x3c00b800b0c12 0x4e00280090006) (w 0x694072827b0389 0xdc428081af184a 0x9c08481151006 0x1c48882c30206))))) (q (q (w 0x336421f40198002 0x3ac18984c9081a 0xc741988513044e 0x22942cc80190fca) (w 0x3400988ff11d6 0x3c00b80730016 0x24002829b002a 0x6c001c0070006)) (q (w 0x142748010800b 0x1c0308910800f 0x1400180110162 0x70402480018002) (w 0x70416740018002 0x3380010006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h92 h106 h108 h110 h114 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3977,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨⟨Z178,Z4070,Z178,Z178⟩,(R u85 Z1170 85),Z2055,Z3378⟩,⟨⟨(R u106 Z503 106),(R Z4157 u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1434 92),Z2418,Z3656⟩,⟨(R Z720 u110 110),(R (R Z1628 u28 28) u64 64),Z2692,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,Z996,(R u101 Z1938 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,Z1203,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3467⟩,⟨Z532,Z1525,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3722⟩,⟨Z767,(R Z1737 u42 42),Z2793,Z3917⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R Z3259 u123 123)⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1234,(R u101 Z2322 101),Z3525⟩,⟨Z560,Z1556,(R (R Z2618 u49 49) u59 59),Z3776⟩,⟨Z817,Z1796,Z2839,Z3936⟩⟩,⟨⟨⟨Z150,Z4050,Z150,Z150⟩,Z1129,Z2029,Z3318⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1358,Z2390,Z3612⟩,⟨Z645,Z1587,Z2655,Z3831⟩,⟨Z896,(R Z1839 u44 44),(R Z2884 u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,Z1905,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z185,Z4074,Z185,Z185⟩,Z1187,Z2062,Z3395⟩,⟨⟨Z512,(R Z4162 u124 124),Z512,Z512⟩,(R u85 Z1475 85),Z2425,Z3663⟩,⟨Z743,(R u92 Z1644 92),(R (R Z2699 u114 114) u124 124),Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u37 Z1960 37),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4100,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1216,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3505⟩,⟨Z543,Z1536,(R (R Z2483 u108 108) u110 110),Z3746⟩,⟨Z804,(R Z1761 u114 114),(R Z2802 u114 114),Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z3292⟩,⟨⟨(R Z377 u16 16),Z4128,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u121 Z1274 121),Z2339,Z3551⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1560,(R Z2642 u123 123),Z3791⟩,⟨Z822,Z1800,Z2849,Z3940⟩⟩,⟨⟨⟨Z156,Z4056,Z156,Z156⟩,(R u21 Z1140 21),Z2034,Z3323⟩,⟨⟨Z460,(R Z4144 u114 114),Z460,Z460⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2395,Z3616⟩,⟨(R Z665 u69 69),Z1592,Z2659,Z3860⟩,⟨Z906,(R Z1844 u44 44),Z2897,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u37 Z1910 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z192,Z4078,Z192,Z192⟩,Z1193,(R u121 (R u106 Z2100 106) 121),Z3432⟩,⟨⟨Z517,(R Z4166 u124 124),Z517,Z517⟩,Z1503,Z2430,Z3670⟩,⟨Z751,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4017,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u37 Z1970 37),Z3231⟩,⟨⟨(R Z326 u5 5),Z4105,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1221,(R (R Z2217 u108 108) u123 123),Z3512⟩,⟨Z550,Z1542,(R (R Z2487 u108 108) u110 110),Z3755⟩,⟨Z808,Z1773,Z2812,Z3927⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),Z2017,Z3299⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,(R (R Z1309 u25 25) u28 28),(R Z2354 u42 42),Z3577⟩,⟨Z602,Z1566,Z2647,Z3822⟩,⟨Z829,Z1810,Z2855,Z3945⟩⟩,⟨⟨⟨Z160,Z4061,Z160,Z160⟩,(R u85 Z1156 85),Z2045,Z3333⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,(R Z1393 u123 123),Z2409,Z3620⟩,⟨Z678,Z1598,Z2663,Z3864⟩,⟨(R Z932 u114 114),(R Z1868 u108 108),Z2906,Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,Z985,(R u101 Z1932 101),(R u121 Z3138 121)⟩,⟨⟨Z284,Z4085,Z284,Z284⟩,Z1199,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3439⟩,⟨Z521,Z1514,(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨Z755,(R u101 (R u65 Z1704 65) 101),Z2764,(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,Z1227,(R Z2222 u123 123),Z3519⟩,⟨Z556,Z1546,Z2594,Z3761⟩,⟨Z812,Z1785,Z2829,(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,(R u85 Z1109 85),Z2024,Z3306⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,(R u92 Z1326 92),Z2386,Z3602⟩,⟨Z619,Z1579,Z2651,Z3827⟩,⟨(R u85 (R u65 Z868 65) 85),Z1815,Z2878,Z3951⟩⟩,⟨⟨⟨Z173,Z4065,Z173,Z173⟩,(R u85 Z1166 85),Z2050,Z3341⟩,⟨⟨(R u106 Z498 106),Z4153,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u92 Z1426 92),Z2414,Z3651⟩,⟨(R Z692 u16 16),Z1604,Z2667,Z3874⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),Z2911,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3978 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R u101 Z1896 101),(R u121 Z2943 121)⟩,⟨⟨Z179,(R Z4071 u114 114),Z179,Z179⟩,(R u85 Z1171 85),Z2056,Z3380⟩,⟨⟨(R u106 Z504 106),Z4158,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R u92 Z1445 92) u124 124),Z2420,Z3658⟩,⟨(R Z722 u110 110),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2694 u114 114) u124 124),Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,Z999,(R u101 Z1941 101),Z3199⟩,⟨⟨Z289,Z4096,Z289,Z289⟩,Z1205,Z2170,Z3488⟩,⟨Z538,Z1530,Z2471,Z3733⟩,⟨Z772,(R u106 Z1749 106),Z2794,Z3918⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1996 101),(R Z3260 u123 123)⟩,⟨⟨Z353,(R Z4125 u114 114),Z353,Z353⟩,(R u121 Z1265 121),(R Z2325 u110 110),Z3545⟩,⟨Z565,Z1557,(R Z2619 u59 59),Z3784⟩,⟨Z818,Z1797,Z2840,(R Z3937 u124 124)⟩⟩,⟨⟨⟨Z151,Z4052,Z151,Z151⟩,(R u21 Z1130 21),Z2030,Z3319⟩,⟨⟨(R u65 Z437 65),(R Z4141 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1362 u25 25) u28 28),Z2391,Z3613⟩,⟨Z647,Z1588,Z2656,Z3832⟩,⟨Z898,(R Z1840 u44 44),(R Z2885 u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u37 Z1906 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z186,Z4075,Z186,Z186⟩,Z1189,Z2063,Z3399⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1496,Z2426,Z3665⟩,⟨(R Z747 u16 16),(R u92 Z1651 92),(R u37 (R u21 Z2710 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u37 Z1961 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4101,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1217,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3506⟩,⟨Z545,Z1538,(R (R Z2484 u108 108) u110 110),Z3752⟩,⟨Z805,Z1765,(R Z2804 u114 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z2009,Z3293⟩,⟨⟨(R Z378 u16 16),Z4129,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1277 121),Z2343,Z3564⟩,⟨(R (R Z589 u28 28) u44 44),Z1561,(R Z2644 u123 123),Z3792⟩,⟨Z823,Z1801,Z2850,Z3942⟩⟩,⟨⟨⟨Z157,(R Z4057 u114 114),Z157,Z157⟩,(R u21 Z1142 21),Z2042,Z3325⟩,⟨⟨Z470,(R (R Z4145 u114 114) u124 124),Z470,Z470⟩,(R (R Z1366 u28 28) u59 59),Z2399,Z3617⟩,⟨(R Z669 u69 69),Z1595,Z2660,Z3861⟩,⟨Z908,Z1847,Z2898,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z981,(R u37 Z1911 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z193,Z4080,Z193,Z193⟩,Z1195,(R u121 Z2102 121),Z3434⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,Z1504,Z2434,Z3677⟩,⟨Z752,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4018,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1046 21),(R u37 Z1971 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z331,(R Z4106 u114 114),Z331,Z331⟩,Z1222,(R (R Z2219 u108 108) u123 123),Z3514⟩,⟨Z551,Z1543,(R Z2537 u114 114),Z3756⟩,⟨Z809,Z1774,Z2813,Z3928⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4042 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1105 85),Z2019,Z3300⟩,⟨⟨Z402,(R Z4133 u114 114),Z402,Z402⟩,(R u92 Z1316 92),Z2382,Z3578⟩,⟨(R u92 Z603 92),Z1571,Z2648,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2856,Z3946⟩⟩,⟨⟨⟨Z161,(R Z4062 u124 124),Z161,Z161⟩,(R u85 Z1157 85),Z2046,Z3335⟩,⟨⟨(R u106 Z492 106),Z4150,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 Z1421 92),Z2411,Z3632⟩,⟨Z681,Z1599,Z2664,Z3866⟩,⟨Z936,(R Z1869 u108 108),Z2907,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,Z988,(R u101 Z1934 101),(R u121 Z3143 121)⟩,⟨⟨Z285,Z4086,Z285,Z285⟩,Z1200,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3458⟩,⟨Z522,Z1515,(R (R Z2457 u16 16) u44 44),Z3716⟩,⟨Z756,Z1712,Z2765,Z3911⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4022,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z3247⟩,⟨⟨Z335,(R Z4111 u124 124),Z335,Z335⟩,Z1228,Z2276,Z3521⟩,⟨Z557,Z1547,Z2613,Z3762⟩,⟨Z813,Z1787,Z2832,Z3933⟩⟩,⟨⟨⟨Z146,(R Z4047 u124 124),Z146,Z146⟩,(R u85 Z1111 85),Z2025,(R Z3315 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1328 92),Z2387,Z3604⟩,⟨Z621,Z1582,Z2652,Z3828⟩,⟨(R u85 (R u65 Z873 65) 85),Z1817,(R Z2880 u64 64),Z3952⟩⟩,⟨⟨⟨Z174,Z4066,Z174,Z174⟩,(R u85 Z1167 85),Z2051,Z3351⟩,⟨⟨(R u106 Z500 106),Z4154,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u92 Z1428 92),Z2415,Z3652⟩,⟨(R Z693 u16 16),Z1606,Z2679,Z3875⟩,⟨Z945,(R u101 Z1889 101),(R u121 Z2939 121),(R Z3973 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z962,(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨⟨Z180,Z4072,Z180,Z180⟩,Z1180,Z2057,Z3384⟩,⟨⟨(R u106 Z505 106),Z4160,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1449 21),Z2421,Z3660⟩,⟨(R Z723 u110 110),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2695 u114 114) u124 124),Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1011 u28 28),Z1958,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z291,(R Z4097 u124 124),Z291,Z291⟩,Z1214,Z2188,Z3500⟩,⟨Z539,Z1532,Z2481,Z3742⟩,⟨Z775,(R u106 Z1753 106),Z2795,Z3919⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R Z3262 u123 123)⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R u121 Z1268 121),Z2332,Z3546⟩,⟨(R (R Z586 u16 16) u28 28),Z1558,Z2632,Z3787⟩,⟨Z819,Z1798,Z2841,Z3938⟩⟩,⟨⟨⟨Z152,Z4053,Z152,Z152⟩,(R u21 Z1131 21),Z2031,Z3321⟩,⟨⟨Z455,(R Z4142 u114 114),Z455,Z455⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2392,Z3614⟩,⟨Z648,Z1589,Z2657,Z3854⟩,⟨Z899,(R Z1842 u44 44),Z2886,(R Z3958 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u37 Z1907 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z187,(R Z4076 u124 124),Z187,Z187⟩,Z1190,(R u121 (R u106 Z2093 106) 121),Z3417⟩,⟨⟨Z515,Z4164,Z515,Z515⟩,Z1500,Z2427,Z3666⟩,⟨(R Z748 u16 16),Z1656,(R u37 (R u21 Z2716 21) 37),Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1020 92),(R u37 Z1962 37),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z300,Z4102,Z300,Z300⟩,Z1218,(R (R Z2195 u44 44) u59 59),Z3508⟩,⟨Z547,Z1539,(R Z2485 u110 110),Z3753⟩,⟨Z806,Z1770,Z2806,Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z2011,Z3294⟩,⟨⟨(R Z379 u16 16),(R Z4130 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1280 121),Z2344,Z3572⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1562,(R Z2645 u123 123),Z3816⟩,⟨Z824,Z1808,Z2851,Z3943⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,(R u21 Z1143 21),Z2043,Z3327⟩,⟨⟨(R Z484 u42 42),(R Z4146 u114 114),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u92 Z1373 92),Z2401,Z3618⟩,⟨Z671,Z1596,Z2661,Z3862⟩,⟨Z920,(R Z1865 u108 108),Z2902,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u37 Z1913 37),(R u121 Z3132 121)⟩,⟨⟨Z262,Z4083,Z262,Z262⟩,Z1196,(R u121 Z2106 121),Z3436⟩,⟨Z519,Z1511,Z2435,Z3680⟩,⟨Z753,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z332,Z4107,Z332,Z332⟩,Z1223,(R (R Z2220 u108 108) u123 123),Z3515⟩,⟨Z554,Z1544,Z2560,Z3758⟩,⟨Z810,Z1775,Z2814,Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),Z2022,Z3304⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u92 Z1317 92),Z2383,Z3579⟩,⟨(R Z613 u108 108),Z1572,Z2649,Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),Z1813,Z2859,Z3948⟩⟩,⟨⟨⟨Z164,Z4063,Z164,Z164⟩,(R u85 Z1158 85),Z2047,Z3337⟩,⟨⟨(R u106 Z495 106),(R Z4151 u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 Z1422 92),Z2412,Z3645⟩,⟨Z688,Z1600,Z2665,Z3868⟩,⟨Z941,(R Z1870 u108 108),Z2909,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4001 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u101 Z1935 101),(R u121 Z3144 121)⟩,⟨⟨Z286,(R Z4087 u114 114),Z286,Z286⟩,Z1201,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3460⟩,⟨Z528,Z1516,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3719⟩,⟨Z757,Z1724,Z2766,Z3914⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u101 Z1987 101),Z3257⟩,⟨⟨Z343,Z4112,Z343,Z343⟩,Z1229,(R u37 Z2278 37),Z3522⟩,⟨Z558,Z1553,(R (R Z2615 u49 49) u59 59),Z3763⟩,⟨Z814,Z1788,Z2837,Z3934⟩⟩,⟨⟨⟨Z147,Z4048,Z147,Z147⟩,(R u85 Z1112 85),Z2026,(R Z3316 u124 124)⟩,⟨⟨(R u1 Z411 1),(R Z4138 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1339 u122 122),Z2388,Z3608⟩,⟨Z622,Z1583,Z2653,Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),Z1818,(R Z2881 u64 64),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z176,Z4067,Z176,Z176⟩,(R u85 Z1168 85),Z2053,Z3352⟩,⟨⟨(R u106 Z501 106),Z4155,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u92 Z1431 92),Z2416,Z3653⟩,⟨Z709,Z1608,Z2680,Z3880⟩,⟨Z946,(R u101 Z1890 101),(R u121 Z2940 121),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z183,Z4073,Z183,Z183⟩,Z1182,Z2058,Z3388⟩,⟨⟨Z506,Z4161,Z506,Z506⟩,(R u21 Z1455 21),Z2424,Z3661⟩,⟨Z724,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2697 u114 114) u124 124),Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),(R u37 Z1959 37),(R Z3206 u122 122)⟩,⟨⟨(R Z295 u69 69),(R Z4098 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1215,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3501⟩,⟨Z542,Z1533,(R (R Z2482 u108 108) u110 110),Z3745⟩,⟨Z776,(R u106 Z1756 106),Z2799,Z3921⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4031 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R Z3263 u123 123)⟩,⟨⟨(R Z375 u16 16),Z4127,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u121 Z1271 121),Z2333,Z3547⟩,⟨(R (R Z587 u16 16) u44 44),Z1559,(R Z2641 u123 123),Z3789⟩,⟨Z821,Z1799,Z2842,Z3939⟩⟩,⟨⟨⟨Z155,Z4055,Z155,Z155⟩,(R u21 Z1133 21),Z2033,Z3322⟩,⟨⟨Z459,(R Z4143 u114 114),Z459,Z459⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2394,Z3615⟩,⟨Z656,Z1591,Z2658,Z3858⟩,⟨Z904,(R Z1843 u44 44),Z2892,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,(R u37 Z1908 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z191,Z4077,Z191,Z191⟩,Z1191,(R u121 (R u106 Z2096 106) 121),Z3427⟩,⟨⟨Z516,(R Z4165 u124 124),Z516,Z516⟩,Z1501,Z2428,Z3668⟩,⟨(R Z749 u16 16),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R u37 Z1969 37),Z3211⟩,⟨⟨(R Z323 u5 5),Z4104,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1220,(R (R Z2196 u41 41) u59 59),Z3510⟩,⟨Z548,Z1541,(R Z2486 u108 108),Z3754⟩,⟨Z807,Z1771,Z2811,Z3925⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),Z2016,Z3298⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,Z1288,Z2345,Z3575⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1563,(R Z2646 u123 123),Z3821⟩,⟨Z826,Z1809,Z2852,Z3944⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,(R u21 Z1144 21),Z2044,Z3328⟩,⟨⟨(R u106 Z489 106),(R Z4147 u114 114),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1384,Z2408,Z3619⟩,⟨Z677,Z1597,Z2662,Z3863⟩,⟨Z926,(R Z1866 u108 108),Z2903,Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,Z1931,(R u121 Z3137 121)⟩,⟨⟨(R Z270 u5 5),Z4084,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1197,(R u106 Z2152 106),Z3437⟩,⟨Z520,Z1512,Z2437,Z3689⟩,⟨Z754,(R u101 (R u65 Z1703 65) 101),Z2753,Z3909⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,(R u85 Z1060 85),Z1983,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z333,Z4108,Z333,Z333⟩,Z1224,(R (R Z2221 u108 108) u123 123),Z3517⟩,⟨Z555,Z1545,(R Z2564 u49 49),Z3760⟩,⟨Z811,Z1782,Z2815,Z3931⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R u85 Z1108 85),Z2023,Z3305⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,(R u92 Z1325 92),Z2385,Z3598⟩,⟨Z618,Z1574,Z2650,Z3826⟩,⟨(R u85 (R u65 Z862 65) 85),Z1814,Z2869,Z3949⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,(R u85 Z1159 85),Z2048,Z3339⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,(R u92 Z1423 92),Z2413,Z3649⟩,⟨Z690,Z1602,Z2666,Z3873⟩,⟨Z943,(R u37 Z1873 37),Z2910,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4002 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,Z995,(R u101 Z1937 101),Z3158⟩,⟨⟨Z287,(R Z4088 u114 114),Z287,Z287⟩,Z1202,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3465⟩,⟨Z531,Z1522,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3721⟩,⟨Z763,Z1728,Z2778,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4026 u114 114),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1069 85),(R u101 Z1988 101),(R Z3258 u123 123)⟩,⟨⟨Z346,Z4113,Z346,Z346⟩,Z1233,(R (R Z2299 u41 41) u61 61),Z3524⟩,⟨Z559,Z1554,(R (R Z2616 u49 49) u59 59),Z3764⟩,⟨Z816,Z1791,Z2838,Z3935⟩⟩,⟨⟨⟨Z149,Z4049,Z149,Z149⟩,Z1128,Z2028,Z3317⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,Z2389,Z3610⟩,⟨Z625,Z1586,Z2654,Z3830⟩,⟨Z883,Z1825,(R Z2883 u64 64),Z3954⟩⟩,⟨⟨⟨Z177,Z4069,Z177,Z177⟩,(R u85 Z1169 85),Z2054,Z3359⟩,⟨⟨Z502,(R Z4156 u124 124),Z502,Z502⟩,(R u92 Z1432 92),Z2417,Z3654⟩,⟨(R Z719 u110 110),(R (R Z1627 u16 16) u28 28),Z2683,Z3881⟩,⟨Z954,(R u101 Z1891 101),(R u121 Z2941 121),Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
