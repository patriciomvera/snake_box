import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1245208) (lf 57349) (lf 57349)) (lf 29140078338053) (lf 117111747322053) (lf 9150666052578913616040)) (node (node (lf 79791760605864921497911300) (lf 117659958689846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417261) (lf 6241787981) (lf 1007667)) (node (lf 46730922074117) (lf 132503030833321) (lf 8855378520966094717072) (lf 3211529)) (node (lf 84122774184073) (lf 139101174472885) (lf 122609976598687) (lf 3195205))) (node (node (node (lf 9463472261) (lf 1376296) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 56629748359175) (lf 132507057823917)) (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 1695823) (lf 17181909224)) (node (lf 1237015) (lf 29140480991253) (lf 14832804037) (lf 3211543)) (node (lf 119859250946194) (lf 34638307647519) (lf 6913040483) (lf 3178833))) (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 1035945575865442438) (lf 7449927759)) (node (node (lf 44533509398543) (lf 125358687682646) (lf 44533509398543) (lf 44533509398543)) (lf 11745419407) (lf 1712209) (lf 1153060608667254972)) (node (lf 47832446984199) (lf 104465886920854) (lf 6241869907) (lf 3162407)) (node (lf 1318945) (lf 35738356162593) (lf 61029808136231) (lf 3228003))) (node (node (node (lf 13745036271623) (lf 125355600674856) (lf 13745036271623) (lf 13745036271623)) (lf 97318121824393) (lf 1044949476249747652) (lf 62129789599792)) (node (lf 1204243) (lf 62126769446957) (lf 101553901283135817486237712) (lf 1157563659344281824)) (node (lf 100615985488007) (lf 12685107355) (lf 12839366271999406669900) (lf 3326257)) (node (lf 123705863954585) (lf 1153027620231053472) (lf 132506789404873) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 10773348923201055662084) (lf 117111478853765) (lf 62129722662957)) (node (node (lf 110510650499207) (lf 131953610063926) (lf 110510650499207) (lf 110510650499207)) (lf 4094009381) (lf 7315628109) (lf 67076786634802)) (node (lf 10182981044251920580612) (lf 132504104607913) (lf 5704933395) (lf 3244301)) (node (lf 84122707067016) (lf 35738356244535) (lf 53332555735073) (lf 3342661))) (node (node (node (lf 10000375941) (lf 1638472) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 12027664488512367419398) (lf 139104127590605)) (node (node (lf 1207006484530044932) (lf 126457259802696) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449485359) (lf 5302181903) (lf 1007707)) (node (lf 17044108140551) (lf 29140413874196) (lf 47834326425623) (lf 3326231)) (node (lf 34636696870935) (lf 96111964126363120197550110) (lf 59930162520101) (lf 3162451))) (node (node (node (lf 2582715319200744800263) (lf 123155906297886) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 819750800968704134) (lf 44535120453641) (lf 132507192058063)) (node (node (lf 44533509529617) (lf 125359358771296) (lf 44533509529617) (lf 44533509529617)) (lf 16040452239) (lf 53331750412305) (lf 999486)) (node (lf 87421443301523) (lf 104465886920854) (lf 14967087323) (lf 3326247)) (node (lf 35736342749201) (lf 292768064666468384) (lf 60480052314150) (lf 3195245))) (node (node (node (lf 40134925950983) (lf 100067638165556) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 1044949476249747592) (lf 141303419347177)) (node (lf 3422740499) (lf 62126769446929) (lf 132505178595529) (lf 1157561459784024256)) (node (lf 6715326495144419672198) (lf 68723839311931) (lf 12839492374438441812044) (lf 3178813)) (node (lf 123705863905425) (lf 55530505183301) (lf 128108608430249) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 1026932878649892996) (lf 68726792429645)) (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 14832771277) (lf 2039989)) (node (lf 99516071190661) (lf 3691421747) (lf 12470404365078758055954) (lf 3211535)) (node (lf 1270064576834289691) (lf 35738356211743) (lf 53332488618016) (lf 3293511))) (node (node (node (lf 13221666949) (lf 1867876) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 127007486189767) (lf 1080994217999302828)) (node (node (lf 9961593105864873598982) (lf 117661971955796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243471) (lf 14966989007) (lf 68727732019293)) (node (lf 47830433718279) (lf 34638307680279) (lf 5839044630) (lf 3244321)) (node (lf 122608365609119) (lf 106115691372703) (lf 59380406698020) (lf 3178845))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 40136872591368) (lf 131957436039342)) (node (node (lf 2951695242168969052172) (lf 126459138850916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 26941189333009) (lf 44535388905489) (lf 141304224751809)) (node (lf 100615985504407) (lf 4094124059) (lf 1810525) (lf 3260715)) (node (lf 53328528744465) (lf 106115691421857) (lf 130857454854310) (lf 3162479))) (node (node (node (lf 40133852209157) (lf 117659824472116) (lf 40133852209157) (lf 40133852209157)) (lf 385069) (lf 745551) (lf 9445818464107210014928)) (node (lf 10403094675) (lf 91882494649641645491191824) (lf 132505178579145) (lf 3227907)) (node (lf 13745439023113) (lf 68723839311917) (lf 139103322218709) (lf 3326269)) (node (lf 1008894837821472912) (lf 55530236715013) (lf 136904835899561) (lf 109960827043856)))) (node (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 56630151028807) (lf 13429788193594314162220)) (node (node (lf 110511187370117) (lf 126456722931776) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 13758931085) (lf 1876181)) (node (lf 954846693886673028) (lf 3691405331) (lf 50583239802948) (lf 3227925)) (node (lf 120409073901723) (lf 4362592287) (lf 1153045214564941984) (lf 3244363))) (node (node (node (lf 1543577607) (lf 2064508) (lf 1543577607) (lf 1543577607)) (lf 10847144912193109417990) (lf 127008023109831) (lf 7584211047)) (node (node (lf 783713206245908614) (lf 131955623329876) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819243183) (lf 13893165199) (lf 68727664902204)) (node (lf 47832446984211) (lf 34088551858198) (lf 14899929238) (lf 3195173)) (node (lf 122608365592719) (lf 860289795624386718) (lf 1892455) (lf 3293533))) (node (node (node (lf 11208417415) (lf 109962437656616) (lf 11208417415) (lf 11208417415)) (lf 26391030841380) (lf 128106595147973) (lf 62129856946225)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 53331750363153) (lf 141303956250849)) (node (lf 118209782161559) (lf 8254906427) (lf 53332555767885) (lf 3211569)) (node (lf 10625756967207516225560) (lf 869299194305052832) (lf 130857387475110) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 138550545711156) (lf 40134926016521) (lf 40134926016521)) (lf 1433773) (lf 1794255) (lf 9445818464106941382832)) (node (lf 29138736029715) (lf 106114751783057) (lf 132506252353737) (lf 3318163)) (node (lf 17593863946260) (lf 11658900734477227950124) (lf 123710025162959) (lf 3309887)) (node (lf 55528357437477) (lf 11953868503918762827780) (lf 132506789159081) (lf 125353990062096))))) (node (node (node (node (node (lf 155653) (lf 86871619387416) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 125907840344261) (lf 1941613)) (node (node (lf 79791760605869319544422404) (lf 123157516910646) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3288703013) (lf 7315529805) (lf 811091)) (node (lf 46732801155093) (lf 106114751766673) (lf 8855446076609906966672) (lf 3293449)) (node (lf 720660063086346376) (lf 139101174472877) (lf 1008928926708908190) (lf 3227973))) (node (node (node (lf 10000343173) (lf 1474612) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 56630687948871) (lf 139104396091597)) (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 5436465223) (lf 1024123)) (node (lf 17044108140563) (lf 33538661720085) (lf 121510330671253) (lf 3227927)) (node (lf 1302559) (lf 4228309039) (lf 194620404039779) (lf 3211601))) (node (node (node (lf 2617434119) (lf 109961766567966) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 1646665) (lf 7449927727)) (node (node (lf 26940249612301) (lf 126458199326806) (lf 26940249612301) (lf 26940249612301)) (lf 16040452263) (lf 53331750412361) (lf 8255299647)) (node (lf 84022336846697872777953286) (lf 12752183462) (lf 8255152219) (lf 3211559)) (node (lf 18144022437905) (lf 35738221944865) (lf 60480052543558) (lf 3309923))) (node (node (node (lf 40133315338247) (lf 126455112319016) (lf 40133315338247) (lf 40133315338247)) (lf 128104447402121) (lf 936859236700815496) (lf 62129655382064)) (node (lf 1543675923) (lf 35737416572945) (lf 101553901350691461298487312) (lf 1157563659344281792)) (node (lf 118208171532423) (lf 104466222637210) (lf 12839492374438441861204) (lf 3195187)) (node (lf 106113677910161) (lf 1153027620096835744) (lf 132506789404841) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 10773348927599370608644) (lf 125907571875973) (lf 68727060930637)) (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 3020201997) (lf 6241755149) (lf 2072825)) (node (lf 10182981059645083369476) (lf 132503030800529) (lf 6107619411) (lf 3260685)) (node (lf 87971199107208) (lf 35738356244511) (lf 6510313552) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1736788) (lf 11074117765) (lf 11074117765)) (lf 56627600613383) (lf 12027736546106405347334) (lf 139104127590573)) (node (node (lf 112711552868493) (lf 131954818023496) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 7449731087) (lf 1007675)) (node (lf 30238650343447) (lf 32988905898004) (lf 5839142982) (lf 3293467)) (node (lf 144132232251097102) (lf 106115691405495) (lf 55531981545509) (lf 3227987))) (node (node (node (lf 9597689991) (lf 125354929586206) (lf 9597689991) (lf 9597689991)) (lf 1035923583082487942) (lf 44535120437257) (lf 132507192058031)) (node (node (lf 1771031555610981269512) (lf 126458870415456) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8781505959783715618958) (lf 62127843434513) (lf 901182)) (node (lf 100615582834835) (lf 1531963) (lf 14832853147) (lf 3162411)) (node (lf 53328528793617) (lf 35738289045536) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 13745036271621) (lf 105565196386356) (lf 13745036271621) (lf 13745036271621)) (lf 1044928033423917192) (lf 1044949476249731208) (lf 132507057856721)) (node (lf 5570224147) (lf 91880723694654925561987088) (lf 132506252353743) (lf 3162371)) (node (lf 7895918115861830975622) (lf 68723570860085) (lf 123709890978005) (lf 3244349)) (node (lf 123708011454617) (lf 42336097181701) (lf 132506789388489) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 1026937276964839556) (lf 68726792429613)) (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 3984766962290204639244) (lf 15906513101) (lf 2072805)) (node (lf 117108257235077) (lf 3959857203) (lf 1744981) (lf 3244303)) (node (lf 1270064576834265106) (lf 4362592311) (lf 123710025212065) (lf 3342663))) (node (node (node (lf 13221798021) (lf 1884262) (lf 13221798021) (lf 13221798021)) (lf 10846928735012546469894) (lf 127008023060679) (lf 1135039063399170220)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 16040730831) (lf 68727732019261)) (node (lf 47832447000599) (lf 30239992635415) (lf 122609976533143) (lf 3293473)) (node (lf 105014032031895) (lf 106115691307167) (lf 55531914428452) (lf 3195229))) (node (node (node (lf 10134610055) (lf 98967321215016) (lf 10134610055) (lf 10134610055)) (lf 22542605918217) (lf 43985364631560) (lf 131407076245678)) (node (node (lf 97317584773257) (lf 131956697071716) (lf 97317584773257) (lf 97317584773257)) (lf 62125695688745) (lf 62128917192781) (lf 141304224686305)) (node (lf 118208171548823) (lf 8254890043) (lf 53332555817045) (lf 3309867)) (node (lf 53330676293657) (lf 106115691323553) (lf 1071984270166769830) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 123157382692916) (lf 40134925950981) (lf 40134925950981)) (lf 483373) (lf 181425459019852) (lf 9445818464107210014896)) (node (lf 10403111059) (lf 106114751783081) (lf 114912724066449) (lf 3252619)) (node (lf 18143619768329) (lf 68723570810925) (lf 139103322218701) (lf 3211583)) (node (lf 1351717) (lf 55531042086981) (lf 128108474212521) (lf 116557896908816)))) (node (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 43435608825863) (lf 13429788191944442740780)) (node (node (lf 110512261111941) (lf 131954281152576) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 15906611405) (lf 1876149)) (node (lf 954862087250813074) (lf 11289668611578937106450) (lf 50583239802900) (lf 3277077)) (node (lf 102265185853586) (lf 34638576148511) (lf 9445746397716005126304) (lf 3260747))) (node (node (node (lf 2617319431) (lf 92369580261406) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 127008023044231) (lf 62129856897103)) (node (node (lf 927828394321764486) (lf 136353669906516) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702671) (lf 16040845519) (lf 68727664771132)) (node (lf 30238650327047) (lf 30239925518358) (lf 14430027926) (lf 3227941)) (node (lf 7010483411371519295630) (lf 1581121) (lf 61029808365639) (lf 3342685))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 22542538801160) (lf 114912455614601) (lf 62129856716849)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 62127843385361) (lf 141303956250817)) (node (lf 100615985488019) (lf 3959840795) (lf 68725987057749) (lf 3244337)) (node (lf 10625756967207516225552) (lf 1153027620231151792) (lf 128108608659657) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 105565330604086) (lf 40134926082057) (lf 40134926082057)) (lf 1532077) (lf 14631420108) (lf 9445818463007429755056)) (node (lf 46730922074131) (lf 132504104607919) (lf 123709085524113) (lf 3326211)) (node (lf 13745371906056) (lf 106115557187765) (lf 123710025162911) (lf 3326271)) (node (lf 29139809902597) (lf 11953940561512800755716) (lf 136904835670185) (lf 126453501706256))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 55528894275589) (lf 112713432342661) (lf 68727060930661)) (node (node (lf 84122371432583) (lf 125356540198966) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 6241755205) (lf 811059)) (node (lf 46732801122309) (lf 132504104607917) (lf 5839167571) (lf 3326217)) (node (lf 720660063086346376) (lf 1135011022429913260) (lf 1004422578034032798) (lf 3260741))) (node (node (node (lf 11074084997) (lf 1490998) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 7449747535) (lf 8389615707)) (node (lf 30238247673875) (lf 32988906012708) (lf 120960574849172) (lf 3277079)) (node (lf 34636831121435) (lf 4228309023) (lf 1876069) (lf 3293521))) (node (node (node (lf 4764917767) (lf 116558836432926) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 44535120453701) (lf 7449731119)) (node (node (lf 26940249612297) (lf 131955757547606) (lf 26940249612297) (lf 26940249612297)) (lf 12819226767) (lf 62127843434569) (lf 999534)) (node (lf 84023517438318590189256710) (lf 12752183446) (lf 6241869851) (lf 3227943)) (node (lf 35736342749209) (lf 35738289143856) (lf 60480052543526) (lf 3342691))) (node (node (node (lf 22541666164743) (lf 131952670539816) (lf 22541666164743) (lf 22541666164743)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 132507192107217)) (node (lf 5570207763) (lf 62126769446953) (lf 101553901350691461298454544) (lf 1157563659344150720)) (node (lf 118209782210711) (lf 1548349) (lf 12839492374438441861196) (lf 3227955)) (node (lf 123708011454623) (lf 1613893) (lf 136904835915977) (lf 1179664)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 117111747289221) (lf 68727060930605)) (node (node (lf 110511187370119) (lf 138550679928886) (lf 110511187370119) (lf 110511187370119)) (lf 7315234853) (lf 3984911095072614285324) (lf 2040037)) (node (lf 99516071190675) (lf 132504104607889) (lf 5839151123) (lf 3293453)) (node (lf 87971199090824) (lf 4362592315) (lf 6510313504) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1753174) (lf 13221601413) (lf 13221601413)) (lf 30239724199943) (lf 12027736550504854511622) (lf 139104127393965)) (node (node (lf 112161729912964) (lf 136352864600136) (lf 112161729912964) (lf 112161729912964)) (lf 3154436111) (lf 495439944778039310) (lf 8255135803)) (node (lf 47830836387863) (lf 103366241058964) (lf 5839142934) (lf 3326235)) (node (lf 279240771163602958) (lf 106115691405471) (lf 59930162274341) (lf 3277139))) (node (node (node (lf 10134560903) (lf 126454441230366) (lf 10134560903) (lf 10134560903)) (lf 1035927981531652230) (lf 43985364631620) (lf 131407143362735)) (node (node (lf 2951623176328392572936) (lf 131956428636256) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1450033) (lf 53331750395977) (lf 141304224751857)) (node (lf 118207768879251) (lf 4228358203) (lf 14967070875) (lf 3195179)) (node (lf 53330676293663) (lf 35738154827808) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 40133315338245) (lf 109963242962996) (lf 40133315338245) (lf 40133315338245)) (lf 1044931881915957384) (lf 647245) (lf 132507057660081)) (node (lf 3025491222364862709779) (lf 91882494649641645491191848) (lf 123709085573265) (lf 3187075)) (node (lf 1253401) (lf 35738221977645) (lf 139103322218715) (lf 3277117)) (node (lf 123708011454609) (lf 55531042054213) (lf 132506789388457) (lf 100065222246416)))) (node (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 1630279) (lf 13429788193594314358828)) (node (node (lf 110510650499205) (lf 123158187999296) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 14832738501) (lf 2072789)) (node (lf 117110136316053) (lf 3557187603) (lf 51132995624981) (lf 3293455)) (node (lf 102815008776339) (lf 35738356146207) (lf 1153045214564942032) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 1966192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144912193109426215) (lf 118210990497927) (lf 1135037413527748780)) (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 4058562945784431820814) (lf 14966972615) (lf 68726792364093)) (node (lf 30238650327059) (lf 34638307581975) (lf 14899929286) (lf 3326241)) (node (lf 105014032031887) (lf 105015911309471) (lf 59380406452260) (lf 3244381))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 26940786663433) (lf 43985364615176) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 136354743648356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 62127843418129) (lf 141304224686273)) (node (lf 100615582834823) (lf 4228341811) (lf 68725987057755) (lf 3326251)) (node (lf 53330676293649) (lf 141300197744801) (lf 127558852591782) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 483375) (lf 1695949) (lf 8892402629997261095088)) (node (lf 84672462880915) (lf 97318524493969) (lf 132506252353741) (lf 3260675)) (node (lf 18143619751945) (lf 11658630518499585720364) (lf 123710025195735) (lf 3244351)) (node (lf 29140078370853) (lf 46734412128261) (lf 136905372803273) (lf 117657408552976)))) (node (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 56630687899719) (lf 139104396091621)) (node (node (lf 92919001391241) (lf 136352327729216) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 15906480269) (lf 1745077)) (node (lf 954862087049461892) (lf 1482805) (lf 46734747664404) (lf 3326229)) (node (lf 119857371898002) (lf 4228341815) (lf 1153045214564843680) (lf 3293515))) (node (node (node (lf 4764803079) (lf 98966650126366) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 963883583378350214) (lf 7584211023)) (node (node (lf 927837190414786694) (lf 138552693194836) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 16040714383) (lf 563017030879117372)) (node (lf 47830836371463) (lf 34088551759894) (lf 122060220711062) (lf 3309861)) (node (lf 8191075032088930599054) (lf 35738356260913) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 26391030841352) (lf 128106595147913) (lf 62129789829200)) (node (node (lf 7674638256168252850312) (lf 138554572243056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695672361) (lf 62128917192721) (lf 141303956119745)) (node (lf 118208171532435) (lf 4501284810151336230938) (lf 68725987057741) (lf 3260721)) (node (lf 88521357598865) (lf 1153027620231151776) (lf 128108608659625) (lf 3342703))) (node (node (node (lf 79790579942186610048679940) (lf 109963377180726) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532079) (lf 1679437) (lf 1007715)) (node (lf 46732801122323) (lf 132503030849681) (lf 132505178546321) (lf 3350935)) (node (lf 17593863946248) (lf 139101174472891) (lf 123710025097375) (lf 3350935)) (node (lf 55528894308389) (lf 11953940565910847266820) (lf 9150666052579048063144) (lf 136349106503696))))) (node (node (node (node (node (lf 141838207991812) (lf 98966247473176) (lf 141838207991812) (lf 141838207991812)) (lf 10773132750418941878276) (lf 125908377215173) (lf 62129722662989)) (node (node (lf 92918464454791) (lf 126456051843126) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 7315497029) (lf 679987)) (node (lf 10182836929063844724740) (lf 106114751733905) (lf 6107603027) (lf 3178765)) (node (lf 87971199107220) (lf 1564735) (lf 1843297) (lf 3293509))) (node (node (node (lf 13221568645) (lf 1572928) (lf 13221568645) (lf 13221568645)) (lf 30239321546759) (lf 12027736550504854519879) (lf 132507057627309)) (node (node (lf 1207006482650996740) (lf 125357748158536) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4228259887) (lf 7449731143) (lf 8389615675)) (node (lf 47830433718291) (lf 32988906012692) (lf 1761367) (lf 3293463)) (node (lf 34636831121431) (lf 4228243487) (lf 59930162520133) (lf 3342673))) (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 40136939708425) (lf 13503521126143398363182)) (node (node (lf 44533509398537) (lf 138552827412566) (lf 44533509398537) (lf 44533509398537)) (lf 16040583343) (lf 62128917192783) (lf 8188182590)) (node (lf 84023517546408279781031942) (lf 12282282134) (lf 549489738181656602) (lf 3309863)) (node (lf 53328528793625) (lf 35738289143840) (lf 56631426072614) (lf 3178861))) (node (node (node (lf 40133852209159) (lf 138549740404776) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915957412) (lf 1044945627757707400) (lf 141303419363537)) (node (lf 1812127763) (lf 62125695639569) (lf 123709085573321) (lf 1157563658807279808)) (node (lf 118209782145159) (lf 35738222026805) (lf 12839492372788973043788) (lf 3309875)) (node (lf 106113677861009) (lf 46734412161093) (lf 136904835915945) (lf 86871082516496)))) (node (node (node (node (lf 9798992004) (lf 116558433779736) (lf 9798992004) (lf 9798992004)) (lf 95119098552453) (lf 954875284611965060) (lf 62129722466349)) (node (node (lf 110512261111943) (lf 109964048269376) (lf 110512261111943) (lf 110512261111943)) (lf 4094009357) (lf 14027432133) (lf 2040021)) (node (lf 117108257235091) (lf 8855301943827497320592) (lf 6107586579) (lf 3162383)) (node (lf 1270046982769172498) (lf 35738356211759) (lf 6510215200) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1835104) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 118211393167559) (lf 1135039063399366828)) (node (node (lf 9961593105864873607183) (lf 138551887888456) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 7449468967) (lf 14027448519) (lf 2072701)) (node (lf 30238247673863) (lf 1499191) (lf 47834259308566) (lf 3211553)) (node (lf 88521357615255) (lf 106115691372719) (lf 59380406698052) (lf 3293523))) (node (node (node (lf 11208302727) (lf 131951999451166) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 360328107062231048) (lf 131957436235982)) (node (node (lf 2951695233922430500872) (lf 138553498501216) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416622121) (lf 62127843418185) (lf 141304224751841)) (node (lf 87421443301511) (lf 4094124083) (lf 122060556427418) (lf 3244331)) (node (lf 35736342700049) (lf 106115691421873) (lf 130857454854342) (lf 3342701))) (node (node (node (lf 22541666164741) (lf 116560312827956) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915941000) (lf 745549) (lf 141303419314353)) (node (lf 10134659219) (lf 91882494582086001678942224) (lf 123709085556937) (lf 3195139)) (node (lf 18143619768341) (lf 68723839311925) (lf 123709890928845) (lf 3309885)) (node (lf 864779649745617040) (lf 46734143692805) (lf 136904835899593) (lf 105562780467216)))) (node (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 47834058006599) (lf 13429734148748914294828)) (node (node (lf 92919001325701) (lf 125357211287616) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 15906480325) (lf 2072757)) (node (lf 810731505810817156) (lf 3959873587) (lf 51132995510293) (lf 3178773)) (node (lf 120407194820755) (lf 4362592303) (lf 1013431976714698912) (lf 3195211))) (node (node (node (lf 1006706695) (lf 2031736) (lf 1006706695) (lf 1006706695)) (lf 10847144907794660253702) (lf 127007083520135) (lf 1957999)) (node (node (lf 113810124972175) (lf 126458065109076) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 16040714439) (lf 68727664902236)) (node (lf 47830836371475) (lf 34088551858214) (lf 122060220711062) (lf 3178789)) (node (lf 122608365592731) (lf 105015642808479) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 114912455614661) (lf 62129856946257)) (node (node (lf 7674566190327676371080) (lf 138553766936676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 62128917192777) (lf 141304224555201)) (node (lf 118207768879239) (lf 4228341787) (lf 68725718605909) (lf 3178801)) (node (lf 10625612834976808763408) (lf 106115557105825) (lf 1071984270166769830) (lf 3260783))) (node (node (node (lf 40133852274697) (lf 131953475846196) (lf 40133852274697) (lf 40133852274697)) (lf 163831125229612) (lf 1794253) (lf 9445818464107209818288)) (node (lf 1220629) (lf 132503030849705) (lf 123709085556881) (lf 3293443)) (node (lf 144128933447761928) (lf 11658900736126696767532) (lf 123710025195679) (lf 3277119)) (node (lf 24741763391493) (lf 55531042021381) (lf 136905372803241) (lf 123154966773776)))) (node (node (node (node (lf 4630814725) (lf 1294366) (lf 4630814725) (lf 4630814725)) (lf 1026919682631049348) (lf 47833655336967) (lf 132507057823949)) (node (node (lf 110511187435657) (lf 138551351017536) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 8707854109071898083468) (lf 2039929)) (node (lf 954862087250813060) (lf 33538661834773) (lf 50583239688212) (lf 3162391)) (node (lf 119859250970779) (lf 4228341791) (lf 1153045214430625952) (lf 3342667))) (node (node (node (lf 1543626759) (lf 100066161770526) (lf 1543626759) (lf 1543626759)) (lf 100616656707719) (lf 1035941177416278150) (lf 7584210991)) (node (node (lf 927837191354310790) (lf 123159664394326) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 8781650092566125265038) (lf 68726725247036)) (node (lf 47832447049751) (lf 105015642742935) (lf 1794139) (lf 3326245)) (node (lf 8191210140627843072142) (lf 35738356260897) (lf 56631493189671) (lf 3162467))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 26391030824968) (lf 114912455598217) (lf 62129789829168)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 101553310987325458780586000) (lf 141303419248833)) (node (lf 118209782145171) (lf 12819341499) (lf 68725718556749) (lf 3309873)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 136905372803303) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 116560447045686) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12483674284) (lf 5436448837) (lf 1007699)) (node (lf 29138736029701) (lf 106114751766697) (lf 132506252353681) (lf 3178761)) (node (lf 17593863929864) (lf 106115557138605) (lf 122610245099679) (lf 3178821)) (node (lf 55528088969221) (lf 11953940565911115702276) (lf 9150666052579047833768) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14aa46fc41d0a55 0x1a8c36448e18846 0x14b2472c3a511c7 0xfb42da48e78a0a) (w 0x19fc36448e98c0a 0x23b604c800e91d7 0xc44477c103064d 0x23ce081817891e3)) (q (w 0x9dc1d18223066d 0x1bcc39b874f0412 0x1c37586f10dda 0xb2616480bc91eb) (w 0x66a47bc6390d8d 0x1dc0be48f981e2 0x1b24340833891f7 0x23fe343852c91fb))) (q (q (w 0x4fc480c3110671 0x2416282851a9207 0x241e0868111001d 0x3a484c6a30d75) (w 0x14b2485c149029e 0x14da486c505027e 0x14c2487c579085e 0x1b3c44a4911825a)) (q (w 0x1b7444f46cf8da2 0x2142367c6cf119e 0x244e467889f03ca 0x9fa48ac1e10315) (w 0x62a1d6c3ad0766 0x16842e143b383be 0x24663f18796922f 0x246e0f581df1091)))) (q (q (q (w 0x1f8c3a6491d8316 0x247648e8894923f 0x24740f581e11081 0x17ec350491d8316) (w 0x248e445887d1243 0x225a492c6830b65 0x249e42b888f0be6 0x14ea494c4330ba9)) (q (w 0x1a8c362492b8866 0xca2497c4ab125b 0x15ec29c49318026 0x24d633f86c49267) (w 0x1a8c36349378a56 0x24ee21a85369273 0x1a8c49ec3930d91 0x25062fa86a0927f))) (q (q (w 0xca24a1c2ff04fd 0x5400989458622 0xac41568336928f 0x252e20085249293) (w 0x167a4a6c3930795 0x1a04362494f89f2 0x254e33e85b292a3 0x1c9a4aac61d0d81)) (q (w 0x1a5443746f98df2 0x1ef43ce47278d2e 0x255e13b84730ea6 0x12ae25484ab126d) (w 0x3a49bc30907b5 0xe1c1a24959886a 0x9dc37e875492b7 0x257609f88248eab))))) (q (q (q (q (w 0xec44afc23f0681 0x258e34285b292c3 0x1c8a4b2c4150a55 0x18e436547238fbe) (w 0x119c247846892cf 0x1ca637e872892d3 0x14ea4b5c6230d81 0x8ec1a0496d886a)) (q (w 0x25c631c865c92df 0x21aa4b9c55b1039 0x22424bac87303d6 0x1b024bbc8b303d6) (w 0x15d449d49798c06 0x25ee2bd85369277 0x1b224bec6a90d91 0x3c40dd497f8d02))) (q (q (w 0x260e343851c9303 0xee23a9c75304ed 0x9b24c2c35f057e 0x194a4c3c5e90486) (w 0x125c3384989896e 0x152424a847a9317 0x26362ce859f096a 0xca24c7c6370d95)) (q (w 0x23ac29649918d02 0x26560a6800e9327 0x265e0aa814b001d 0x26662fc830904d9) (w 0xf1a4cdc1fd0655 0xc44193499d8726 0x2686087800e933f 0x27c0c249a38226)))) (q (q (q (w 0x269e04f818a934b 0x24224d4c6a30d71 0xe4c19b49ab86de 0xc9a4d7c311135b) (w 0x24643e949b18d0e 0x24f248cc64708e6 0x26d64d689b38d02 0x7344dbc3990795)) (q (w 0x1e643ef86f09373 0x96a4ddc473000e 0xc4419249bd803e 0x27063ef8798937f) (w 0xcda4e1c67d0b61 0x7f42d949c58622 0x1bee37e86fa938f 0x146437ec6830b5d))) (q (q (w 0x272e32386c69393 0x14aa4e6c1fd04b1 0x1a8c35b49cf8a0a 0x274e341851c93a3) (w 0x14624eac1fd0b69 0xfb444749d78d0e 0xd941ef49d9912e 0x2214302888893b7)) (q (w 0x12bc313847a93bb 0x19c24efc6790ce6 0x19c431a8679052e 0x278e03d845293c3) (w 0x4cc29849e589ae 0x27a630686b893cf 0x20aa4f5c12d02f9 0x13742c749ed8d1e)))))) (q (q (q (q (q (w 0x27c61f6851893df 0x146a4f9c6911045 0xdbc35d49f58cfe 0x1a8c4fcc55b13ef) (w 0x1d3e3a7827693f7 0x27f600386f10de6 0x1bc637986f1000d 0x1a82379c6870a35)) (q (w 0xadc1ed49ff8b96 0x1bcc1944a01857e 0x280e1f684508de7 0x21d2502c07b08a1) (w 0x281243ac86d07da 0x1d543ee4a07882a 0x282e09081789413 0x283644283ed10f9))) (q (q (w 0x21d2507c4870d6d 0x1a8c4fb868d0d22 0x972508c55b0866 0x281c4294a1380f6) (w 0x27dc2198a1110da 0xcda503c6a30ab6 0x904434839313ae 0x27dc5088221140e)) (q (w 0x275e34886a30ab6 0x2002503c23d04fd 0x40c28f49d793ae 0x28561c386c69423) (w 0x208a50bc1031289 0xfb44184a119422 0x156c081851f1052 0x286e34083269433)))) (q (q (q (w 0x27de4fb836f0206 0x287628d867f0d6d 0x21f250fc6810d6d 0x16ba510c8590482) (w 0x1b6c4134a238cfa 0x1e663cc8472944b 0x11321bdc37b04fd 0x20a426b8a2787da)) (q (w 0x1054514c831106a 0x27fc21989d7144a 0x19fc35d49d78d1a 0x260c1944a2b8a32) (w 0x28be0818328945b 0x209a518c12b11e5 0x40c4114a3383a6 0x28c60e38a30946b))) (q (q (w 0x28de26b84dd0fe1 0x1a51cc5590a31 0x4bc375c6ed0dd6 0x28ee03d825a8ddb) (w 0x275c51ec68b1071 0x28fe081890493af 0x4842984a418ab6 0x20b428289649487)) (q (w 0x4bc0be496593ae 0x27ae0e389ea93af 0x2822522c9051059 0x1b241598647071a) (w 0x25944154a478d8a 0x2926188833a92cb 0x5f2525c3a5109d 0x181435b4a4d80f6))))) (q (q (q (q (w 0x294607f817e949f 0x2592529c1fd04b5 0x1a0435d49658d1e 0x290a52bc32714ab) (w 0x1ec5294a43882a 0x296e2aa858c94b3 0x20d235ec6a30d79 0x10cc4164a5d85ca)) (q (w 0x29860e0818694bf 0x484482858d01ee 0x156c20a852f14c7 0x28f44b2882d0a0a) (w 0x6f607881bc94cb 0x28a2532ca6513d9 0x299e34684150db6 0x1a8c533893d104d))) (q (q (w 0xe444e24a6793da 0x29942198a6694d3 0x7342c64a65947a 0x2996532882494cf) (w 0x1aea535c5391059 0x27e44154a6d8ab6 0xec4351868f104e 0x9da4fcc151068a)) (q (w 0x191a3a6c7e30e9a 0x129432b8a6f9412 0x1054298882c94e3 0x29d60ac812114e7) (w 0x291253bc55b1055 0x28a40c3843301ee 0x20ac41386db07aa 0x10541a28a7714ce)))) (q (q (q (w 0x207c53a868f0d1a 0x28f44b28a6513f2 0x18341b986b892cb 0x2f616080bc93f3) (w 0xf32514c0a30319 0x25944f94a4585c6 0xdee1bf837a92cb 0x1b124b2c96513fd)) (q (w 0x15ec2cb49ff8c7e 0x299e33f851c94cb 0x1b2253ac3e50a49 0x1a142d84a798732) (w 0xb0405f4a7b8652 0x29f620e85308583 0x29fe29786830b85 0xf841ee82f906f5))) (q (q (w 0x2a0e26d84529503 0x1b12542c0b501b9 0x247c3a14a878c72 0x2a2611c891f84ee) (w 0x5ae005800902d5 0x14d2545c5790a69 0x57c29d4a8d8aea 0x2a460af800e951f)) (q (w 0x16bc549c67d0d6d 0x2a5e4ec851c952b 0x1e0254cc5a10b89 0x1741a347818fc6) (w 0x7cc1964a9b80b6 0x2a7e017800e953b 0x255a550c4b70ca1 0x171a551c6410c86))))))) (q (q (q (q (q (q (w 0xafc1254aa58d06 0x2aa6027818a954f 0xd1c1a28a9b154d 0x170a553c1590a76) (w 0x18e432f4aab8c72 0x2abe33e85c2955b 0x2ac62b984ef0b3d 0xf741f183050759)) (q (w 0x2ad62bd859c9567 0x2ade27585790b39 0x238a55cc6050d71 0x18142da4abb870e) (w 0x14ec2e58346957b 0x4841a34abf82b2 0x61a561c2211583 0x1492562c18b0046))) (q (q (w 0x177c3504ac78aa2 0x1152564c6d90bbf 0x2b3603c8acb89b6 0xeb4567c2b707c1) (w 0xeb2568c37f06f6 0x2b4e1ee83e30606 0xeb417c80b50595 0x2b4c1bf837b15a2)) (q (w 0xebc182827e816b 0xb2e1ee83e30756 0x14ba568c2450685 0x10542e34ad5954a) (w 0x2b661d5827e95af 0x2b6e01180250659 0x22da54ec0f71539 0x14ba56ec8b90c72)))) (q (q (q (w 0x1442ea4adf883a 0x17fe2ec85fe95c3 0x19e2571c4930b3d 0x1a572c5eb09f2) (w 0x15d429b46fb8df6 0x2ba603c845495cf 0xdea575c2fb06f5 0x2bb61f183e1075e)) (q (w 0xd0a059c0b301b9 0xafc1a34aef8586 0x10dc2344af1868a 0x8841c3834095e7) (w 0xd0257bc6cb15eb 0x136c3314af9856e 0x2bf62d085c695f7 0x1a8c53c4aff883a))) (q (q (w 0x1fcc17388b89603 0x13e42f084689607 0x7941d683e0960b 0xe0c1be827e960f) (w 0x9e413e83849613 0xebc57c83e0870b 0x2c2e1d8834095f3 0x1e0a586c4371609)) (q (w 0x27061fd84731382 0x2bb65768aeb0595 0xdfe1bf830507c5 0x2c3e45783ed11ad) (w 0xb02164c4bd0591 0x15405e42c180aa 0x2f636c894080ab 0x261a0b0c16112c1))))) (q (q (q (q (w 0x4b453e44bd811e 0x261e0f18ad292c3 0x1a05ac1e30169 0x1bbc00346f78dee) (w 0x1e37a80068ddf 0x9da37ac74b04ed 0x1d9418d42778ea2 0x1d463b1831a8e97)) (q (w 0x11ca18dc7670635 0x1e5c23947638f2a 0x1d9e3cd84728ecb 0x11ca3cac79d08e5) (w 0x1ebc28844738f3e 0x1e6e3d585108f2f 0x14423cec7ad0a21 0x1f042d145118f52))) (q (q (w 0x1ea63e285a28f3f 0x168a3d5c7c30b45 0x1f8438745a38f7e 0x1c7e3f0871e8e1f) (w 0x1e2a3a0c7e10e81 0x1f843e8478b8fc2 0x1bd63f086f48f5b 0x14423b1c7e10ec5)) (q (w 0x1f842d145118fc2 0x1ce63f187388b47 0x1f223d7c7e30f65 0x1f8c37747b38fc6) (w 0x1d463f187508ddf 0x1c623b2c7e30ec9 0x1f7c39d47198fbe 0x1d163ef87448e77)))) (q (q (q (w 0x1e3a3c1c7df0f05 0x1f7c3a5478f8fbe 0x1e6e3ef879a8e97 0x1f5a3cfc7df0f3d) (w 0x1f643c247bf8fb2 0x1c2e3ec870a8f0b 0x1a3aec7d90eb9 0x1f6413b40078fb2)) (q (w 0x1d9e3ec876684ef 0x1c32381c7bd0e05 0x1ef438a470d8f7a 0x1cae3de872a8e2b) (w 0x1e1a399c7bd0e65 0x1ef43c847878f7a 0x1e963de87a48f23 0x1bda3dcc7bd0f71))) (q (q (w 0x1ef43ca46f78f7a 0x1e5e3de87968f2b 0x1cfa3bdc77d0ef5 0x1df4396473f8efa) (w 0x1d263be87488e5b 0x1c72382c77d0e09 0x1df43b8471d8efa 0x1cd63be87348ee3)) (q (w 0x29ea3b0c77d0ec1 0x258c192477d83fa 0x23458647bd83fa 0x1f0e204800e8f83) (w 0x27f23e2c36f1071 0x7ec3e4c3150626 0x11aa3e8c32b064e 0x1f5e2f584f90816)))))) (q (q (q (q (q (w 0x2a623ecc2410ba9 0xc3a3efc63915ee 0xa5410f430f8572 0x90c2f484bd04d6) (w 0x1f861d28902897b 0x3a3f1c399078d 0x17e423449038226 0x121c4ab4a7b89f2)) (q (w 0x2b4e2d885b3050e 0x143457bc41f0de1 0x3a588c52d0a62 0x7f41924b1382aa) (w 0xbe41818ad8962b 0xf8256cc3e307ba 0x2c2417c8b17875e 0x1a0458a4ad995b2))) (q (q (w 0x35258dcab91633 0xfe215cc2b9058a 0x16bc3b181ff0efe 0x2a4c2d84b1d8b62) (w 0x142428389ba9527 0x2c8626b8454963f 0x1642591c381104d 0x7cc2d94b2589a6)) (q (w 0x146407b8683065a 0x260c1934b278a3e 0x89411589fc9653 0xc0c17c827e9657) (w 0x2cb609286f085f3 0x11ca597c38707b1 0x163c598c4c709a6 0x2cd635485469667)))) (q (q (q (w 0x5ea59bc6c30d11 0x1b1259cc25d066a 0x2cf65988b3b8d52 0x181c32e4b3f8cb6) (w 0x1d5459f858a9683 0x196c3654b43873a 0x5ec12a833c968b 0x1b1c3558754968f)) (q (w 0x2d264be865b1662 0x23f25a5c1251375 0x27f25a6c3a50256 0x1da41bc4b4f862e) (w 0x3ec4fe4b518dea 0x2ce40fc81ff044e 0x3d259cc25f04ba 0xbe43f64b5382ba))) (q (q (w 0x2d5e003872496ab 0x1f3430d4b59828e 0x121c28f4b5b8f2a 0x2d7e283851a96bb) (w 0x4945b0c3190671 0x2d9635586c896c7 0x5945b3c3b10689 0x2dae09486fa96d3)) (q (w 0x282a5b6c5a70d11 0x154c28c4a0b8382 0x2dc62a9858c96df 0x2dce2d5823904b1) (w 0x1a225bac55112f1 0x48c0bc4b778b56 0x2c7c28e4b7981f6 0x2df602f825e96f7))))) (q (q (q (q (w 0x3a5bfc5591649 0x2e0e0b18b8182ba 0xfe25c2c0070e35 0x2e1e2d785b103fe) (w 0x2e263b187b10acd 0x11ea5c5c3a50d95 0x2e3e2c08b8d8afe 0x198a555c5a11555)) (q (w 0x115412f8b918b5a 0xcda5c9c07b09ae 0x15644ab4b958d02 0x1b242c5863d0d56) (w 0x20ca5cbc97d0d96 0x89c37d4b998866 0x2e761f684549737 0x89c19d4b9f80f6))) (q (q (w 0x4041138b4e9743 0x2d8c5a3833d0672 0x22604480b2968f 0x2ce3bd86ab0751) (w 0x28cc5a7cb691049 0xf62519c1c7103e 0xe7c3644ba38762 0x194094817c974b)) (q (w 0x2cb60978b2c974f 0x42c0bd4ba98676 0x7fc5d483310632 0x1d5238cc71904b6) (w 0x2cfc5a486c506b2 0x210232dc58f0cb6 0xb4c32d4b3f82ca 0x2e64414465b85ba)))) (q (q (q (w 0x2eb609583389757 0x2e5a5d7c55b13a1 0x2d165a282dd05a6 0xf8a5cbc6050b5d) (w 0x195437082cd0382 0x2d242c74bb18b0e 0x2ec416683db070e 0x195437082dd05a6)) (q (w 0x28cc32d4b498b0e 0x2ec63518ab88cb7 0x2d0a5d9c8bd116a 0x196c5a288390ab6) (w 0xb4c5a483651766 0x18145d7465b85ba 0x227c44b88911687 0xdd232dc2e50cb6))) (q (q (w 0x2d2637a8b458ed2 0x1d545984bb586a6 0x1adc2c886a506a6 0x156c5494bb78d7e) (w 0x1a5c32d4bb98c0a 0xd4c3b18b448cb7 0x1adc26384d30d4a 0x18140fc86630d7e)) (q (w 0x20c45a2c55b1772 0x1a5c41c83bb063a 0x1a9458e4bbb8cb6 0xd344714b1d8cfa) (w 0x88412c81f906ea 0x168445b84330bb2 0x1d8c3b8877f170e 0x2ae435b85551662)))))))) (q (q (q (q (q (q (q (w 0x131c2698637163a 0x2e4c331865f1142 0x2eec45e88b50c0a 0x196c34b831d0776) (w 0x74c5a28896963b 0xf2c1598bb69727 0x18145a281f90cbe 0x2e4c418855b1772)) (q (w 0x2cca5a2c31d1072 0x1d545db8b338aaa 0x197c1b483710566 0x18140e983cd0796) (w 0x2d1445e88b51122 0x196e34b865b163a 0x2c7635f8bb50d6d 0x25b232dc69d0cb5))) (q (q (w 0x160429b496d82c6 0x2e4e35386ba968b 0x274232dc65b1059 0x59c5484bb58c0a) (w 0x1d641ce874c9523 0x2d1e14382f1168e 0x2ede15382a90d8d 0x2eee15382a90d95)) (q (w 0x1940be804304b5 0x2efe3b287a2977b 0x1ecc3ac4bc189c2 0x120c5e1c2f10c32) (w 0x1f1c30c4bc5850e 0xa1c2418bc78ec6 0x2f2e1f688289793 0xf7a5e6c06f04b5)))) (q (q (q (w 0x1a5c41c4bcf875a 0x2f4e1438bc697a3 0xa9c1528b95176d 0x2f5632386c4972b) (w 0x2b4c5ebc67d0b42 0x1f4c17882730506 0x1d5a5ecc7650eb2 0x2f761788bdb8dea)) (q (w 0x14d25efc01d0b69 0xa1c30c4be18866 0x2f96217847a97c7 0x741fc86fb0f11) (w 0x5f412a833a97cf 0x2fae00e817e97d3 0x2fb61aa874b0e9d 0x11ca5f7c1650a71))) (q (q (w 0xa9419e4bf18ec2 0x16843444bf3854e 0x1afa5fbc64717eb 0x2fee3098bf9850a) (w 0x2ff630883f31391 0x2a525ffc3691725 0x1d7a54ac61108fe 0x2e140854c018f0e)) (q (w 0x2eec1a68bdc970b 0x74c0e8890911c6 0x196c5e88bfb0b1a 0x300e02285c697f7) (w 0x301615482a51531 0x301e037810102fd 0xcb2604c5a10b61 0x1bc5f54c0b86f6))))) (q (q (q (q (w 0x5f407186fa97d7 0x303612b81ff02fe 0x300a607c3811071 0x1bc43ad4c038086) (w 0x1a145e285b09823 0x5f45f48bf304ae 0x305623f83f89827 0x16d460bc48317c5)) (q (w 0x1bec3e58789182a 0x16842d74c198de2 0x28ee11c8a3a9837 0x2f325efc1ff17bd) (w 0x1f1c3e786eb181a 0x302c34b889e979b 0x16d2605c17f01ee 0x1b1a60ec4850912))) (q (q (w 0x3942884c1f8752 0x2f0a072c5150a82 0x12945fb4bc3850e 0x39436486c517da) (w 0x1d5c35580e30f5a 0xbc45ee817d02fe 0x2eec18e828304ae 0x1d2451d8c1497db)) (q (w 0x1f4c3ee85530f02 0x1b14252864717b2 0x16c42da867d17d6 0x2f145f68bbd1812) (w 0x28ee2c784811776 0x5f40908af11815 0x4943774af180ea 0x5f43ac8bd9825e)))) (q (q (q (w 0xa0c12b81ff05e2 0x2fac5a58be897db 0x2f4c2d885b50d0a 0x16ba5a5cbbd183a) (w 0x1c643428517168e 0x95c0bd833d0676 0xa0c178875b04a2 0x7fc178875917b2)) (q (w 0x10b422947198506 0x1f6c3c0879107f2 0xfe23c0c6470fa6 0x159c22987b70f0a) (w 0x145c3c08471094e 0x954113817b17be 0xcd412d42558676 0x1b24362825502e6))) (q (q (w 0x16c42da86850cfa 0x1c6460e8bc31812 0x9565ca81d10b12 0x1b143ea84a50c8d) (w 0x49433e8beb0de2 0x30242d885b5177a 0x2e545e28bed1826 0x2e1c28b85ae8e33)) (q (w 0x1f7460b8bd70f03 0x9446068bcd0f12 0xcd44be4b478902 0x2d1e5a3825b1696) (w 0x196c18e82551465 0x1c6451d425597f6 0x1a5c44647198b1e 0x3062578caf11477)))))) (q (q (q (q (q (w 0x2d2e5ef85b50a2e 0x1c7c37a839f028d 0x305c5e487c712fa 0x2bc40f98bbd1696) (w 0x38c26484d905b6 0xb6e03a817d02fe 0x38c16d812f168d 0x1364264817d02fe)) (q (w 0x2eec2c7871900ea 0x95612a8bfb0cb6 0x272a16dc48917a5 0x255c3b2838d0fa6) (w 0x30742d88c090cfa 0x1c7e3aa87ce8e33 0x154c0854af197c6 0x1e0433e86c4968f))) (q (q (w 0x2d1c4ab84c3094a 0x9dc3aa871b0f12 0xd941e3838d15e2 0x5fc07b80e3065a) (w 0x7cc12b81ff02fa 0x120416c82cf063a 0x25f23c0c1d30b1e 0x2d1e57882db071a)) (q (w 0x16c4604867d148d 0x2bc42d84b47968e 0x1b2c362838d0cfa 0x1e042408b47094a) (w 0x74c5fd865b0b1e 0x95612a82d9059e 0x16ba3c0c38d16c9 0x10cc2e74af18912)))) (q (q (q (w 0x2d2e2d08c02968f 0x144407280eb02f5 0xd3435c85a90d12 0x238c3ab8bdd06aa) (w 0x15542ad81d105e2 0x2e1e14186a3176e 0xbc406684c917a9 0x1eb4385875d0152)) (q (w 0xfc5a587170e36 0x5fc0718b850216 0x95c0ff8b8702fa 0x2edc2ae855b0506) (w 0xe7c471470b8d46 0x1d1c3a686f9028e 0xa1c2d082390e86 0x2e145f58bdf0b66))) (q (q (w 0x96c0be817f01c6 0x1c6e5de86a3176e 0x1d762c784a50d89 0x1eb630982850d71) (w 0x28cc5ee839d11c5 0x2e1e3518bb703a2 0x1c6c11483351395 0xbc403a825b02fa)) (q (w 0x1d8c3b287570fa6 0xc743858b870eba 0x2edc2aa855d0ab6 0x1c5a385c6a30f5a) (w 0x5fc071810b0ec6 0x42e12b81ff02fa 0x1ad412bc38d078d 0x1d74085871912ae))))) (q (q (q (q (w 0x156c18e870b03a6 0x1eb45db85550aba 0x16a4344410b8d46 0x1ae238cc6b10e17) (w 0x130c229471b9446 0x184c4e187ac9397 0x2fec08582548f5b 0x275a085c8310cb6)) (q (w 0x6c12d425580ca 0x2e1e1438bf88cb7 0x97a5dec75d12ad 0x20aa5e1c1ff00de) (w 0x156c5e84bc58d3a 0x129c3654bc9978a 0x2f4e1c386c8979b 0xd225eacbc90b19))) (q (q (w 0x1f543234bd782ca 0x2f7e1a686c897b3 0x1bc4148876b06ea 0x19fc28486b70d76) (w 0xc7403281750a36 0x2ce21bacbc303a6 0x1a1c0b78339069a 0x16b428c851f1456)) (q (w 0x7e412e8223163a 0xc741ba8a3304be 0x2f545e28bd103a6 0xf2a085cbc90216) (w 0x1aac3634375872a 0x2e9c5bc89ba9673 0x185a5e4cc0716e2 0x191a5eac7950f9a)))) (q (q (q (w 0x42c4184be38fba 0x2e9c5bc89fc8217 0xdc44fe4be9980e 0x2fb62ad858c97d7) (w 0x1d4a12bc36904ad 0x17425fbc2cf05b2 0x2fee3258bf9848a 0x14ea085c10b1059)) (q (w 0x303621a8c0b82ce 0x1462609c78112ad 0xed413f4c158a0e 0x26ce4d98338876b) (w 0x16c260bc39d0ea5 0x10cc2344c19850e 0x1bc2611c5e11843 0x2de65d38b79180e))) (q (q (w 0x2dba5d3c4c30b1d 0x13342c84b6f8a0e 0x135c2c74c258ab2 0x30a63028662984f) (w 0x2d454082c706f5 0x9fa05ac1e3130e 0x20d2540c30505f6 0x20a4615c58f09ae)) (q (w 0x2c9c1b28a2a985b 0x156c30289c89457 0x2c9e202846a9393 0x119a617c6a50d6d) (w 0x26ca618c9690826 0xb0c12449b38726 0x1182124c5d50b9e 0x1182619c469004e))))))) (q (q (q (q (q (q (w 0xe643654c358826 0x118a61cc639186f 0x13cc2314c3b809a 0x23da61ec095080a) (w 0x18e44964c3f8d46 0x10d40b385369883 0x42e348810a9887 0xdd2622c4b30ca1)) (q (w 0x18442d742d585aa 0x11c214437587d2 0xfec3c387cc988f 0xcda625c6171893) (w 0x313e1c78c4d845e 0x2cb4628c2310675 0x314e3a9874f0dee 0x315625284a30b85))) (q (q (w 0x24c0074c578b1e 0x1132043c0870127 0x8ec1a14c59882a 0x3176146820698b7) (w 0x317e1fb81010a3d 0x11ea630c36f0d71 0x1f1c30b4c638ad6 0x1c940a14c658dea)) (q (w 0x1b6c3504c67800e 0x13642c745f58bea 0x1672635c1d118d3 0x31be2be8c6d89ce) (w 0x197a638c4b50881 0x2340074c738c0a 0x61c0c5810d18eb 0x264088818c98ef)))) (q (q (q (w 0x47400680a498f3 0x31ee56281870316 0x2c5a63ecb0907b9 0xb2c1be8b091502) (w 0x28ae1f68a2a98ff 0x10fa640c159030d 0x14ec2bc8c8380a2 0x54c4994c858a72)) (q (w 0x2b860278ae09267 0x31fa643c1590a71 0x2440c64c7f8daa 0x322e0ac853a9913) (w 0x10fa646c4dd0b21 0x14ec29c8c8f896a 0x324e0a7818a9923 0x170a64ac08503ba))) (q (q (w 0x3a31dc63b0832 0xfb428f4c978292 0x61c026818c9933 0x1bac3bf83fa9937) (w 0x327e253842a993b 0x884552caa511bd 0x29f41c381210682 0x1742650c41d11c6)) (q (w 0x163a651c5cf12ca 0xb1c5774ca5839a 0x329e02c824a95df 0x1bea654c63d0d89) (w 0x2c44655c1270262 0x12b2656c79908e6 0x18f420b8caf8956 0x32ce39d87989963))))) (q (q (q (q (w 0x2b2a65ac3ed0b65 0x4b44734cb780ee 0xd0415b824a9973 0x32f627c867a9977) (w 0x2b62541c0771505 0x2e1c1e64ad983da 0x13e42ce4b8786e2 0x3306099852e997f)) (q (w 0x2c6a661c3930671 0x1a8c3444cc586de 0x33260e98178998f 0x1652665c3910795) (w 0x8541964ccd89f2 0x333e0e489b6842b 0x61a0d0c3610341 0x28c0c44cd183be))) (q (q (w 0x30d66198c3499a7 0x335665e84f90c46 0x14ea66bc73b0411 0x61a66cc539096a) (w 0x7744d24cdb83d6 0x2eb61888bac99bb 0x25a2171c2e30795 0x1a8266fc4330bca)) (q (w 0xe945d64ce18dba 0x14d402d853899c7 0xe440e683ca99cb 0x33a602c853a99cf) (w 0x1a3c3468ae11861 0x33ae00485e5086e 0x27ba4dac2291369 0x7042c649ef83a2)))) (q (q (q (w 0x33be0e3858c99db 0x1662571cae30d81 0xf1a678c6d703d6 0x101c2924cf3838a) (w 0x243c49d847a99eb 0x1f5e04c87d69277 0x153a67bc57d0b2d 0xe4c1e24cf98aea)) (q (w 0x33f604c846299f7 0x16722ebc4330bad 0xdc44f44cff83d6 0x34061888cc293d3) (w 0xb943304d038266 0x92467485d49a0b 0x14d2683c5e50866 0x13e42354d09887e))) (q (q (w 0x3436046818a9a17 0x180c3314d0f82aa 0x344e0ea83cc9a23 0xd0268ac6d312a9) (w 0x15242c14d1797a6 0x346e12083469a33 0x160a645c0511915 0x28c0c54d1d88ee)) (q (w 0x34861b783c69a3f 0xcea04ac09508c5 0xaf43284d2391fe 0x250e17989429a4b) (w 0x11ac25b80510881 0x148c2094d2788c2 0xe8c4ab40318062 0xabc1194523873a)))))) (q (q (q (q (q (w 0x1132694c5c30b8e 0x182c26786b7090a 0x34b60b9858e9a57 0x34be0ea81cd0fcd) (w 0x34c607e81050df5 0x34ce0fe836f0c35 0x33e20dec0ef0379 0x13bc23d4cf98ada)) (q (w 0x23fc19c4d3589ce 0x54405d4d378266 0x14e02a834100a6 0xae015802104c9) (w 0x156017802304c9 0x1aea05dc7c9064d 0x72c2c747c986e6 0x4b42964d3989b2))) (q (q (w 0xc5400f8c669a77 0x145c193832b0622 0x34fe2ee87d89a7b 0x1cec0a08ba10411) (w 0x35063a9874f0dee 0xdcc192828d0d7d 0xcec023852e9a87 0x128c2154d458282)) (q (w 0x35261cc89929a8f 0x27aa6a5c50515bd 0xebc62d49eb80f6 0x2afe55f8aa69a9b) (w 0x35226a7c5511211 0x24d42964d51825a 0x13843d287da9aa7 0x1204362875d0c8e)))) (q (q (q (w 0x35560e9858f0b1a 0x62a6abc07502fd 0x1c1403f4d599916 0x3576243844c9ab7) (w 0xf823cec7670f39 0x185c35c4d5f83d6 0x358e2ad89049ac3 0x35962e884b70879)) (q (w 0x9ba6b3c16f0a61 0xd944bc4d69841e 0x127414f86309ad7 0xfec3c2876c9adb) (w 0x3dc53a476d86ee 0xbd617a8a8494eb 0x167a6b7c0a30309 0x1aa43444d718962))) (q (q (w 0x159e24085669ae7 0x1d74251867f0a55 0x35de260858e9aeb 0x35e6302836f1351) (w 0x2dd26bdc0970319 0x5344954b7586ca 0x19ec25986529afb 0x13d433d4d7f8ce6)) (q (w 0x15cc5714d818c46 0xc624a803095c7 0xb5224ac55f17f9 0x2425e42d58392) (w 0x2b6636b8ad8897b 0x1eb25fec2891a65 0x1b4c66a47ad8506 0x46c005811e99ab))))) (q (q (q (q (w 0x47e04784bc8237 0x32c225ec4811529 0x3bc29d4a95898a 0x34ce0fe89449963) (w 0x360e2a9855908e5 0x21ea4e3c5a1138d 0x2dd44ea4b3f967e 0x27f26c2c7bd13e2)) (q (w 0xa9c1a680e31806 0xcec12c8329064a 0x361e1148311138a 0x361c12c82850649) (w 0xc4449882290622 0x24c62d0822904b6 0x1ea43444d8783fa 0x4e419886fb1b13))) (q (q (w 0x14b4471841f083a 0xfb41f78d8b8a56 0x363628285190a0a 0x96a6c7c2050651) (w 0x239a6c8c22b00ca 0x1ec0bd4d938266 0x49c2974d958266 0x1d4a6cbc41d0a1a)) (q (w 0xc4c36286f70c7e 0x16b41948681062a 0x30441774d998c12 0xd341a783369b37) (w 0x367e20e85c29b3b 0x4cc0bd4da18b42 0x369601d82329b47 0x4726d3c1270a59)))) (q (q (q (w 0x26ea6d4c00d0012 0x14ac0938dab8846 0x181c2d74dad91ce 0x14626d7c68307d2) (w 0x1bec64e84730aae 0x4e418c833a9b63 0x157c50785189b67 0x1aec00e8bea9b6b)) (q (w 0x41a5f5c51b0a32 0x82a083c6eb0e2e 0x4446444db78506 0x53408681869913) (w 0x36ee0998d229b73 0x20e26dec1eb0319 0x1a0c2964dbf91c6 0x4fc1d289929b83))) (q (q (w 0x270e4e18ab89327 0x1f926e1c8e5119d 0x22aa6e2c81f0396 0x16626e3c4dd09b2) (w 0x15042c54d719ae2 0xa9415786609b93 0x373633f8ca89b97 0x2d6a6e7c1030ef9)) (q (w 0x374632e8661050e 0xce419b80430289 0x13402885369ba7 0x15ec0ae85389bab) (w 0x121c304895682bb 0x2a326ebc5b30b62 0x102404a4dd98866 0x376e0968d52812b))))))))) (q (q (q (q (q (q (q (q (w 0x377637d87930855 0x11ea477c31311dd 0x16326efc4f709da 0x255a6f0c58f0902) (w 0xe646794de38986 0x37964bf832699e7 0x379e37b8747046d 0xf1a6f4c5db168d)) (q (w 0x255a6f5c399039a 0x163c6f08bc105be 0x37be09e852c9bdb 0x37c646081fd10b9) (w 0x19d26f9cd3108e5 0x1bfa6fac29b052a 0x37e60408df78dd6 0x37ee10486f70e79))) (q (q (w 0x37f63a787450465 0x19c26ffc4d70cc1 0x2712338c62309e2 0x380e1178e018746) (w 0xca2702c15f0a71 0x941334e0783fa 0x70c40f4e0984da 0x3836081882a9c17)) (q (w 0x1582707c1eb0b3d 0x1514708c7630f62 0xc9c00d8dfa9c27 0xa5c1ef4e15864a) (w 0x86c2db4e17853a 0x24e415789c48437 0x157c2ab852312ae 0x14aa70cc37306d6)))) (q (q (q (w 0x34c43d44e1b882e 0xc9270ec41d083e 0x10ec2ea4e1f8406 0x38c0834e218486) (w 0x388e1548646820f 0x1492712c3e71375 0x118a713c4090226 0x38a620485250046)) (q (w 0xce2715c1fd11d1 0x1bca716c3110266 0x14421e4e2f83fa 0x38ce07b89449c63) (w 0x10aa71ac1fd04bd 0xd1a71bc7990f1e 0x1a8c6c64e3982b2 0x62c077818c9b1b))) (q (q (w 0x38f611489c49c77 0x5f271fc63918e5 0x40c0bd4e418386 0x391630689569c87) (w 0x36ea2f7c5ef0d41 0x329c1a24e478452 0x44c6de4ca78686 0x392e089818c9c93)) (q (w 0x972726c1ed0b3d 0x290c1a44e4f80ea 0xcec3438cc09487 0x394e28686889ca3) (w 0x14b272ac79f0d11 0x1645544e578272 0x534087818880b3 0x39660ac818a9553))))) (q (q (q (q (w 0x33ea72dc1c5136d 0x25fc19b4e5d859a 0x1d0c144874c9cbf 0x398e0a883409cc3) (w 0x16c2732c3230a3d 0x60a733c2890522 0xdb43aa4e6982a6 0x39b66c18e6b86ce)) (q (w 0x2732737c8eb11bd 0xc545954e718452 0x156c4fb4e738626 0x34266728d089ceb) (w 0x2a9273bc3ed138d 0x37dc03f4aa5883a 0x10940a08ad49bef 0x39e60e983ca95ab))) (q (q (w 0x1ada73dc73b0e9d 0x97a73ec6a50aae 0x320c0c24e7f80f6 0x1746744c838a76) (w 0x3a0602e843e99d3 0x3022741c3230799 0x3a1e3028e8583fa 0x40c1f685050a39)) (q (w 0x3a2e1c986ca9d13 0x1d1a746c229135d 0x15545514e8f8dee 0x2aae20e8aaa9d23) (w 0x3a4e46f86831b3d 0x2ca274ac4d70b15 0x1a1c46f4e978206 0x182430389569d33)))) (q (q (q (w 0x3a760a985389d37 0x62a74fc4cf0cc5 0xf945634ea1810a 0x15e02b843e9d47) (w 0x314a752c3ed0a39 0x1d3a753c0ff01f2 0x156c5154ea9965a 0x16cc62e85ae9d57)) (q (w 0x3ab607c89ba98bb 0x1b12757c3130649 0x3fc1fc4eb18c82 0x1bec3c483fe9d67) (w 0x40c1f68b289d6b 0x1eb63d689fc9d6f 0x30561f685571829 0x3ae620e850b0a55))) (q (q (w 0x96a75dc31516b1 0xb6412f4ebd8b82 0x2efc2714ebf83f2 0x3b0607d817a977f) (w 0xfdc2d94ec3824e 0x109457e4ec583fe 0x12142c84ec78456 0x16ca764c4cd08aa)) (q (w 0x2cb40bc4ecb8036 0x1c40338c109d9b 0xe3459c4c1185de 0x128c6e6852a9d9f) (w 0x3b4e1b588ee9da3 0x1ada76ac73303b5 0x18f43304ed78abe 0x3b6e03d84549db3)))))) (q (q (q (q (q (w 0x1bc276ec2ab04b9 0xf1276fc74f044e 0x5bc4824ee185ca 0x2ccc2c64ee391ce) (w 0x1a9c1b586b89667 0x1d3a773c9571dcb 0xb841e24ee98c7e 0x1984143865c9dd7)) (q (w 0x34860e98d209ddb 0x3bbe3b387b70ac9 0xec7284ef1890a 0x642779c133007a) (w 0xf04330419186ae 0x1adc240865c86af 0x247c11b4ef58c16 0xe5c1c68752923f))) (q (q (w 0x3be61d883e09def 0x36d209fc13f1365 0x136c6e54efb8a0a 0x9e01385249dfb) (w 0x19da77fc4a708e5 0xa0c1924f0189fe 0x3c1633e85c49e07 0x255a783c639150e)) (q (w 0x1da41bb4f09894a 0x5043784f0b8dea 0x2b561188ad49e1b 0x3c3e15582b30b89) (w 0xc92788c1130311 0x3c4e1e289c504a2 0x198a5abcb571ba5 0xfb44924f158522)))) (q (q (q (w 0x3c5e0ea82e2924b 0x198278cc1050de1 0x351c2158f1b894e 0x49c09886ef0f1a) (w 0x3c7628288e70a56 0x3c7e032813102f5 0xf4790c04704b9 0x32ac2978f238856)) (q (w 0x3c963b284730f1a 0xb942dc8bc31e39 0x3c9e02281069787 0x3ca628288e70a56) (w 0x3ca400981ff04bd 0x7fe18e82e51786 0x2cec344863f16e5 0x1d943a480e90d52))) (q (q (w 0x3c8c3c687930dde 0x3b4478d4b73808a 0x239c5e1c52b16e6 0x14741fb851b090a) (w 0x97a768c2e50a0a 0x351c78d4f2b803e 0x11437d87931e46 0x3c6e28288e70a56)) (q (w 0x20c42dc81ff1da1 0x7fe41a84431042 0x3b4647381391e35 0xaac1a682890ea5) (w 0xf3412e825f0dee 0x5bc0b881310796 0x1bec212852e9e37 0x3bdc3654f2d9956))))) (q (q (q (q (w 0xf12797c3fb0f0e 0x3cc618d8355069e 0x81c34486b31811 0x1cf43b78f3106f2) (w 0xf3437b834d1cce 0x16840b78b4b0796 0xd6e1ad8546840f 0x1ace1f98af10a31)) (q (w 0xb6437b87810ea5 0x1a22799cec7059e 0x3cc42b28f358a86 0x3cc679686f70f76) (w 0x3cc479bc12711cd 0xfdc28d8485063a 0x3b1c2d085050a3a 0x3ce62828dac9e63))) (q (q (w 0x2a6412c81f91545 0x3b1c2ab8f389e77 0xfdc28d84851e62 0x24b2763c5050a3a) (w 0x3cf62958f31894e 0x3cca79fc1cf0101 0x141428e83f71e6e 0x3b1e76388329e67)) (q (w 0x3b1e7638f331065 0x3c8c79bc4710ac9 0x239a791c7930f76 0x12144e78f231956) (w 0x3c8e282851b0a3a 0x3c8c2ab8f3d1e49 0xfdc1f6851b090a 0x3c8e2dc85050a3a)))) (q (q (q (w 0x1eec2b284710855 0x5ec0988cab0f26 0x273c20a846700be 0xfb428d848507ca) (w 0x16e4282851d07ee 0x16b435c4f258bc2 0x1d4c11c86a704b6 0xf0c37786f70e86)) (q (w 0x3b0c0bd817f0262 0x3b0e16782d907ee 0xf1c2d383550d11 0x1d4c35383690d72) (w 0x14bc09381730dee 0x17c0328467082a 0xf942f08f251d86 0x16e4282851d07ee))) (q (q (w 0x3c8c0ff82cf05b2 0x14720ffc5a51d8e 0x7fe0ff85051796 0x399c33e85a11aa9) (w 0xf341a6837904e2 0x14aa1bcc1d31cf2 0xde4799858f1a8e 0x1d428d855b07da)) (q (w 0x1dbc655879302fe 0x5e409881270dee 0x141428e83f703a6 0x3c744708d8286f3) (w 0x5e4655837905ca 0xfdc1f6851b03a6 0x239a1bcc5050a3a 0xde40ff45a78242))))))) (q (q (q (q (q (q (w 0x1aea0ffc821063a 0x1e045fb43798d4a 0x2f2e09886f71e36 0x7fc07d810111ce) (w 0x128c2a9879883ff 0x163c2958de10b1a 0x30542154d558a0a 0x3b0e37d879308e6)) (q (w 0x2082763c6130d71 0xc6a0ffcd9303fe 0x1a94344868106b6 0x3ce434b88390aae) (w 0x168476286b30dee 0x4c4093831d0a0a 0x2eec76e435b91ce 0x163c35583a902e6))) (q (q (w 0x1abc2b286c50d96 0x3c761aa831a9e37 0x121409681ff1e35 0x1dcc65587bb0a36) (w 0x129c25184710dde 0x14741f683f71bba 0xd6c47381270262 0x2142791c5050a56)) (q (w 0x3c96446889f16ce 0x37742538f23125a 0x7fc28e83ed07ee 0x49c09085050a56) (w 0xd6c473812d0262 0x97c15282389e47 0x129c78d4f3384b6 0x7fc591832c9e37)))) (q (q (q (w 0x1d0c79981f301ee 0x5c409381010dde 0x239c098835b1e46 0x12547988ec29647) (w 0x3c8c0808b231e4a 0x49c098812d06b6 0x1414473852b0242 0x1940bd41ff83fe)) (q (w 0x96a1adccab0df6 0x364c0ff4b23808e 0x1ec42b241ff9042 0x1abc59d8eee9d87) (w 0x1b1405986ca9e47 0x17047918f399b06 0x5c00f825b044a 0x49c20e8423193a))) (q (q (w 0x1474242852b0262 0x4b409985050a36 0x9cc18d4f2391ce 0x150c79986890416) (w 0x105c65687430e7a 0x1bbc37b87a900f6 0x49c0998cab193a 0x3d06242852b0262)) (q (w 0x176c7a1c2210ba9 0x5c00f888f04b6 0x105444c8f4107de 0x3d1644b85050a56) (w 0x141428d851d1e46 0x227a791c31d11ce 0x96c2e08f23125a 0x107464e8017003e))))) (q (q (q (q (w 0x4c4093831d1e8a 0x1474242852b11ce 0x1b2a791c5050a36 0x97c2e08f458782) (w 0x5c00f8c0704b6 0x1d3a7a3c41d193a 0x97c152874505b2 0x5c00f825b1e66)) (q (w 0x4c409987811e82 0x1f1c3538d609e93 0x35862ab876312ae 0x1ae27a3c4851e8d) (w 0x11c42b28f4b8d4e 0x1e4430b842b0e9a 0xb9416c87af0f66 0xf0c15287430e8e))) (q (q (w 0x96c799825f03a6 0xfbc00b801f180e 0x12147918f471e82 0x14ac18e851b0a3a) (w 0x4c409381330a0a 0x121c4e84f2391ce 0x36c66d8855f0a32 0x82c12e82710471)) (q (w 0x2f2a105cf331b6e 0x4044138bcb824e 0x3c8e47381ff1e46 0x2e8c1f186d71091) (w 0xeec79c88250702 0x70411285c1059a 0x7c603825b04be 0x10742118c9d002e)))) (q (q (q (w 0x4b409881270266 0x1474242852b11ce 0x3c6a5d1c5050a36 0x1dd42158d4708e2) (w 0x1d1c3a287af0f22 0x5c00f8f330e86 0xc745d18f4107de 0x239c09681310266)) (q (w 0x147424283bb0a56 0x32723d7c5050a36 0x4c40938f41083a 0x20e25d1c4850a56) (w 0x2c2c4284f1b925a 0x1d247994b0b911a 0x3c6c2e084a708e6 0x96c1108b0b0aae))) (q (q (w 0x1ebc5d18017003e 0xc7428d851d090a 0x4b409881330242 0x1ebe282852b11ce) (w 0x108c34b8db11071 0x1d0c39e820b083a 0x4040b886ef0dee 0x49c0988f230f5e)) (q (w 0x1414473852b0266 0x3b0a0ffc1ff063a 0x1b1a3d7c7631ac2 0x1cf41054b0b8726) (w 0x358637786f70e86 0x36c612d8db704b9 0x32720ffc1ff1041 0x5fa6dbc017088e)))))) (q (q (q (q (q (w 0x2a1c6ee4ec3802e 0xc4c73383769e47 0x3ce643581fd0656 0xc6c59d85c11399) (w 0x1a2479c878117ee 0x11c42a18ddd0b42 0x3ce637b876f0aca 0x11ca7a0c6b50655)) (q (w 0x3d362ab8f479e62 0x4c409983ed1e72 0x1eec28d851d090a 0x49c282852b06b6) (w 0x3bdc3644f3991ce 0x3d3e41385650a86 0x7d47a7855708e5 0x327420e84171e66))) (q (q (w 0x1d0c79c8ba31b6e 0xd6c37786f70f76 0x239c09881270266 0x146c28e84850a56) (w 0xa14785435b8a0a 0x3ce6517832b0626 0x17043654f4f90d6 0xf0c1958f491ea3)) (q (w 0x239c7a7852b0782 0xa94282851d0a36 0xd043408bd29e93 0x21ac43d8a2f17a7) (w 0x3d3c1e088e29e9f 0x96c12f82211e92 0xfdc00b801f180e 0x484282851d06b6)))) (q (q (q (w 0x21aa1adc8e70266 0xd6c08181011796 0xdda1adc1ff11ce 0x28bc19582910626) (w 0xeec4118dcf03fa 0x4c409386f70ede 0xab40674bcb91ce 0xc4c3a982d104ba)) (q (w 0x2a40ed85430d12 0x1eac79981f50aca 0x32740bf841d088a 0x4cc5e58ba31b6e) (w 0x1eec37b83bb025a 0x1bbc3a1872f1956 0x14ac09386eb0e0e 0x147424288e70262))) (q (q (w 0x3d1a156c5050a36 0x14741568557090a 0x14ac4738cab0a36 0xacc1d442ad8a0a) (w 0x242449688e3069a 0xab651a82ac85a3 0x1c1e1dd8f391045 0x24b45d1c5c11e65)) (q (w 0x14ac5e5cf4d0e92 0x255a6e7c25b0a0a 0x255a79cc92d094e 0x373c3834f478846) (w 0x7c12d825f054a 0x1bc28d851d090a 0x4c41ad82ad0202 0x7fc28288e70266))))) (q (q (q (q (w 0xc6e37b831a855b 0x11cc6e887491745 0x34b4799435b84b6 0x360c3a18dad0946) (w 0xfdc0fe8cab0dde 0x239c09881270266 0x15642a9851d0a56 0x1c1e28281030a36)) (q (w 0x32ac64e841708e5 0x3c2a5d1c131024e 0x97c1898285054a 0x7c517832b04b6) (w 0x36dc0bf81d31746 0x154c2ac855b0e0e 0x208c081851b0a3a 0x239c29581270262))) (q (q (w 0x7fe0ff82ad0a0a 0xab61b682030655 0x1b2436585431dfd 0x2e8e37b87079dee) (w 0x40c1fb82ad1956 0x34b60988127090a 0x3ce20ffc1ff1041 0x373e49688e30566)) (q (w 0x3cfa6e8c55706e6 0x14bc0bd8179007a 0x191a77fc7051956 0x1e443ed8bf71786) (w 0x3a434485a10856 0x24f453c839718ce 0x1143c086c91676 0x150c41384710a56)))) (q (q (q (w 0x121447381ff0a0a 0x3b1a79cc3ed07ee 0x343c0074ec786e2 0x21ec42081e118f2) (w 0x3cfe0708139026e 0x21ec1a283870d95 0x3d26282852b094e 0x1d4c0fc8c1904b1)) (q (w 0x19f435583350746 0x129c7a486c50d96 0x3cfc37b86fb08e6 0x1140908895111e) (w 0xfb41fb85050a56 0x3cfe0fc82589833 0x1d1c3838bf70472 0x1b4c4a747078f02))) (q (q (w 0x2f0e1728bc29e93 0x7844468f491111 0x16941a28a0d107e 0x3d341a288829e9b) (w 0xe1c1c983991786 0x3bbc25384230d96 0x12142a881211832 0xfdc47385050a56)) (q (w 0x2fd42154c1987da 0x1e6437d878f01d2 0x24b435184a708e6 0x7847a44bf5808a) (w 0xe645e1883d10ee 0x129c21186cb0726 0x21d443588791dde 0x20045fa8c1910e6)))))))) (q (q (q (q (q (q (q (w 0x12142a881ff1e72 0x1694473852b0a36 0x141428e83ed07ee 0x178427c84609787) (w 0x3ce634b881c9833 0x31e463b4f4d900e 0x31de0f58697161e 0x48463b8697119d)) (q (w 0x2dca63bc5a511ce 0x198425386391da2 0xfdc282852b11ce 0x13ec3f582e707da) (w 0x1b5c43b859f0982 0x21d443c89751e92 0x7fc7a68c7710e6 0x2fd25b9c3bb0b4a))) (q (q (w 0x239c5e18b730aae 0x146c24285510a56 0x141428e83ed07ee 0x10ac2dd868896e7) (w 0x2f0e23885431676 0x1e0c3c587b50aca 0x32741fd80e90efe 0x2fd62958045090a)) (q (w 0x1e6439b87450415 0x17ac33d4c778ec6 0x4e41054c798c3a 0x11cc39f87490df6) (w 0x3b4620b8447083a 0x111c20e8d8b0415 0x1d2439f86a31382 0x3af471b4d8b88e6)))) (q (q (q (w 0x362c1f78017003e 0x3d3e2ab892d094e 0x1142428697103a 0x201c47385050a56) (w 0x3d4e282851b0a3a 0x3d5634483331b61 0x1ea439b87490415 0x10743448f578b46)) (q (w 0x319c5fa80e9088e 0x14ac0228a79127a 0x150c7688bf49eb3 0x14ac02284851eb2) (w 0x2fd628288e7104e 0x174a768c221068d 0x22642ed898f931e 0x3b4443d83350452))) (q (q (w 0x10540908897111e 0x3b4611085050a56 0x1d2c11c8bc31e8d 0x1d2e3a687430e9e) (w 0xe4c4da8c9f0d95 0xb645fb87910e96 0x96c1528ed10f02 0xfbc00b801f04be)) (q (w 0x1142428bf50006 0x3d3c47385050a56 0x14142958045090a 0x150c63b474b91ce) (w 0x35840748f570d12 0x1cf42a18f5497eb 0x1e443d54c778f52 0x11c42a1842b0d12))))) (q (q (q (q (w 0x255c1b487ae993f 0x26f464e43698aae 0x1ebe6db841d0452 0x26f61f784171375) (w 0x141428d874b0a39 0x36c23a5c1ff16e6 0x1e24344873f0b7e 0x27041fd80e90a86)) (q (w 0x35860228485193a 0xe041bd8af91119 0x1b7c46e4db187c6 0x36c60f58db10dae) (w 0x23341c086d512a9 0x25566d888c9119e 0x97c1ad82e709bd 0x25d47a4887686b7))) (q (q (w 0x2554439886d10f2 0x1d8c3d0835b12ab 0x96c16685c11676 0x4846b0801f04be) (w 0x239c02284850aa2 0x14ac211841d0776 0x16ec59d435b8a0a 0x270407485430d12)) (q (w 0x108c1ad80171b6e 0x14ac0228485083a 0x82a1adc8e70a0a 0x1dfc3c487410e7e) (w 0x186c32e420b87f6 0x351c253895505ba 0x1d1c3d987910856 0x97c79982cd0e86)))) (q (q (q (w 0x1e861dd820b003e 0x1e841f7841717e9 0x12142a881210a0a 0x1a5c79247a1808a) (w 0x20f24aac3bb0f67 0x36dc09b89550766 0x4841ad87a100be 0x14142958045090a)) (q (w 0x2f3471b435b91ce 0x96c19a8333193e 0x1ebc6db8c9d003e 0x1e8624280450272) (w 0x26f437d86f718ed 0x1ebc6db850507de 0x255624280450272 0x1414295835b0f42))) (q (q (w 0x3af4215435b91ce 0x362c3c783ef003e 0x11449684a70f32 0x121447385050a56) (w 0x27023d0c35b0aae 0x1e8400b84471e62 0x3d4c3a5835b0aae 0x146c28e848503fe)) (q (w 0xd6e5b985050a56 0x20023a5c6fb1745 0x3d142c747a183fe 0xb3c4ab84a3094e) (w 0x8944ab49758f02 0xe5c5444b738846 0x2dcc71b84a70d96 0x1e0475f897504ba)))))) (q (q (q (q (q (w 0x7e412d4ba3904e 0xe8c1ce83350ea6 0x1bdc6c184a70d96 0x1145d181390df6) (w 0x154c47385050a56 0x25d616c89749747 0x1c147338d1300fd 0x108c79d8d8316e6)) (q (w 0x1c1a5b9c5530b42 0xe5c03f87050e06 0x129c2c786cb03aa 0x25d45b98e370946) (w 0x14ac02288270f02 0x2e8c2a988e70a0a 0xcd479f874e80ff 0x1b2c06283a3073a))) (q (q (w 0x360c25184a70b1e 0x4e46fb86fb0de2 0x14ac0228ba300fe 0xfdc24288e70a0a) (w 0x50a03fc1ff07da 0x360c4e087290006 0x111c4aa8bf4818b 0x141446f83ef082e)) (q (w 0x1b2a382c045090a 0x7c253825b066a 0x1ebc6db8c9d1c6e 0x312383c0450272) (w 0x1e22062c553090a 0x82e1fd820b1ab6 0x82c3d7c0171e55 0x2384251858f03aa)))) (q (q (q (w 0x1144ba89b9018a 0x12142a987050e0e 0x209c47385050a56 0x2b4a03fc1ff00fe) (w 0x190c5518f3b03f2 0xea2105c5a10b82 0x82c54c86cb044a 0x3a409b86890d56)) (q (w 0x38dc3bd86fb0b42 0x154c02285051b06 0xe1c1a288248417 0x48410584a70d96) (w 0x82e1dd85050a56 0xf643a782cd1e7d 0xe1c1ce83a3066a 0x129c2c786cb0382))) (q (q (w 0x1bec3788d830946 0x114607820b0272 0x208c2ad85050a56 0x12141fb83ed11ce) (w 0x4dc3d9420b80fe 0xeec0228121193a 0x20924aac52b0e0e 0x170471b49758682)) (q (w 0x25d41c386cb094e 0x5c00f825b0442 0x114383812112aa 0x82c38288230a56) (w 0x141429588e700fe 0xd6c2ad8553090a 0x1fe282851b0a3a 0x82e7838af512cd))))) (q (q (q (q (w 0x9fa123c2470ba9 0xd141adc3ab075e 0x196e009865a8e0b 0x1c1e009801b04bd) (w 0xb9416c8a091c45 0x129c1578f290e0e 0x26d41c986cb1cbe 0x25563c085050a56)) (q (w 0x50c79983991ea1 0x2fdc3a786f90e8a 0x1c1c12d82cf05b2 0x11407180130036) (w 0x209c3c08955020e 0x14ac022807f03fe 0x3cca4aac8e70a0a 0x157c5e549758e86))) (q (q (w 0x6c12d80451072 0xc7403f8f290026 0x7fc47385050a56 0x26d419a8dbe936b) (w 0x4c00d825b0d2e 0x239c03f81ff1e52 0x129c32e49b5863a 0x7479349b98946)) (q (w 0x141447385190a56 0xc7403f81ff1413 0xdb4195407f936a 0xef44bf49b583ea) (w 0x7c194832b04be 0xabc3a74ad3802e 0x1b2c191836d04b2 0x319c5fb8399078a)))) (q (q (q (w 0x41407e86f10dee 0x1214569874a95eb 0x33ea569c51d136a 0x1bdc3a78bf706da) (w 0xa141954b738de2 0x1aac5d24ba383ea 0x2e8c5dd874e974b 0x2f3635484729797)) (q (w 0x2fd636586c9094e 0x97c3428e671b6d 0x1d3c0fa83290656 0x2e945e58bf5074e) (w 0x31de143825e9797 0x146c28e84851795 0x14ac02286fb0de2 0x11463388e70a0a))) (q (q (w 0x2f2e47385050a56 0xd141dac3b70769 0x344e3498896993f 0xb3c1de875517e9) (w 0x1aa42538eee877b 0x9726adc6c90d96 0xfec223841d0472 0x3bdc3a787870e8a)) (q (w 0x1e041de8d5b072e 0x7f40fa8d13077b 0x2f2c18a8329064e 0x1abc473852b008a) (w 0x141428d851d090a 0x26f41ce897c9a27 0x7f40fa8c9d11ea 0x1141888139128a))))))) (q (q (q (q (q (q (w 0x147424288e70a56 0x344c6b0c5050a36 0x1d145438f329a27 0xa9468a874f1136) (w 0x1a041898365050a 0x97c12d8895112e 0x2b4c4a283290656 0xc0fd83f7002e)) (q (w 0x146c28e85511a26 0x239c282852b008a 0xc941d3897e9a27 0x362e3b583770e9e) (w 0x114413878115e9 0x344c47385050a56 0x26f470e8d729b63 0x3f428283ed07ce))) (q (q (w 0x26bc1118b729c3b 0x14ac02288270f02 0x3f408288e70a0a 0x25546898db112aa) (w 0x15b423d495583fe 0x13e42f5846096e7 0x1fe03f88229a27 0x35864a281fb1ac1)) (q (w 0x1a4c44282cb11a5 0xf726d8c6d703d6 0x22144258e238762 0xc9c0fe83650d26) (w 0x2f2c18a81370652 0x3af60f586d711ce 0x36c43a18a870471 0xd9414282a50e9a)))) (q (q (q (w 0x97c12d86810626 0xfdc00b83290656 0x14ac0228ebd03f6 0x3584282851d11ce) (w 0x3af60f581829b63 0x108c2e08b3b08e5 0x3af402f8f3304b6 0x2dd43de4ebd87e6)) (q (w 0x7f475e851913aa 0x234a5bac6d70a0a 0x20d275ec88518fe 0x7ac75e88291a26) (w 0x121c6ee89711d7f 0x38741fd846d08fe 0x3f4082841507ca 0x3af24b8cd310f12))) (q (q (w 0x1b2a75ec1eb0d26 0x1d3c1d38ed18c7e 0x1bc40fa8ebd174a 0x414377874316ea) (w 0x11407b8d3101fa 0x239c09085050a56 0x111c20e8f329e4f 0x3afc2368f229e53)) (q (w 0x25c43408f2907f6 0x2dd43c4841507ca 0x3f408286ef0e86 0x14ac02280f71a62) (w 0x25c647381210a0a 0x2ab459d84890ac9 0xb7412c82390b82 0x3af45d28d8b04e2))))) (q (q (q (q (w 0x2dd479389710a32 0xeec357812118ce 0x34c43dd86f101ee 0x11408286ef0e86) (w 0x3f447385050a56 0x3446fb49719b62 0x2dd6142828f04be 0xddc6c5c39d1671)) (q (w 0x377425384a916ea 0x12a6378876b1a8e 0x12a46c2c3ed1b09 0x1abc0fe8931064a) (w 0x2dd419249318622 0xe743a780b103ea 0x11fc6ee8e3d0746 0x1e2470e83fb08da))) (q (q (w 0x41437887131a62 0x2d925bac31101fa 0x7d447a4df7873a 0xc341ef48f58622) (w 0x212c31887f9075a 0x159403c847d0d26 0xcd4114897d0952 0xa04142825f04b2)) (q (w 0xc941b283770d82 0x14642a88df711ea 0xc440ec893116ea 0x1cc43b58971121a) (w 0x34c437887930f76 0x7ac6d8810501fa 0x1140ff86d70f42 0x1abc47385050a56)))) (q (q (q (w 0x12a603f89550776 0xfdc19483151795 0x1e86282851d03fa 0x20ba47ac1fd11e9) (w 0xef444f44a98952 0x1214473852b008a 0xc9c282851b0a3a 0x155c1b58dce877b)) (q (w 0xc5419383bd121b 0x7ec0fe81f51796 0x146c28e84850a56 0x374444f43bd8a0a) (w 0xcac18a831315a6 0x14ac02283bd0652 0x146c28e848511ce 0x17c0c543bd8a0a))) (q (q (w 0xd04166822104ba 0x214448983b107b2 0x24341dd881d111a 0xc5409b832706ca) (w 0x121429588e70242 0xef4282851b0a3a 0x17044968376921b 0x1bd43a287691e66)) (q (w 0xc4c1528ba30e9e 0xca4195825b04be 0x14ac02281fb002e 0x24c6282851d11ce) (w 0xc5419481f51219 0xef41dd89311796 0x1e642ab8546877b 0x24b46da81a9094e)))))) (q (q (q (q (q (w 0x227c486c6a311c6 0x319c3788ba515ea 0x2556022810501fa 0x24344678cdb1039) (w 0x3f43788c6712aa 0x4841de80f7020a 0x239c282852b008a 0xdcc1d1874e877b)) (q (w 0xc9441c890d91c6 0x4143788df711ea 0xef418881391ac2 0x14ac02284a900fe) (w 0xef60ff850511ce 0x1b1478e84a70f29 0x163a254c68112fe 0x25565fa84a3034e))) (q (q (w 0x25c647088df1381 0x1b2a57ac6ab17bd 0x97477b8b75855e 0x1dc42238bbb06ee) (w 0x360c71b879512ae 0x2bd42ad85590aa6 0x105c797876c9747 0x25c457a8ba3094e)) (q (w 0x7d45e58315064e 0x239c295804503f6 0x1e842ac85530a3a 0x1db6282851b0ab6) (w 0xc5456989311795 0x11428d876d0652 0x1db647385050a56 0x1e862ac89551b05)))) (q (q (q (w 0x162c0d3847f17e9 0x319c3d085190b1a 0x1db408280fd1a62 0x239c282852b008a) (w 0xddc14282588edb 0x3772498c393066a 0x129c32385591d2a 0x27143658bf50446)) (q (w 0xc9448689311c7a 0x1f743b58df711ea 0x35840828d310de2 0x1fc3b683110272) (w 0x1414295804503fe 0x163a03fc3bd11ce 0x13d423d41ff8946 0x105c1fd43bd89d6))) (q (q (w 0x1ec43db87630f0a 0x1eaa3b6c4850aca 0x105c20e87858f2a 0xb74169874e8f6f) (w 0x157c2ab8798921b 0x25561b58eae9263 0x25c61c583950e9d 0x226c44b8d13111d)) (q (w 0x11b479b4ad3912a 0x11cc3a482389747 0x32725e5c417083a 0x2f7e28d851d090a) (w 0x344e08281fb1289 0x26f26b0c2b10161 0x207a4dec3e7083e 0xf45914db183c2))))) (q (q (q (q (w 0x10c01c825a9b6b 0x14726dacdb50a5e 0x22526e7c51b1de2 0x198a6e8c6d30daa) (w 0x3abe5988473090e 0x61a75ec13901d9 0x2222778c15103c2 0x2d8278ec8830da6)) (q (w 0x4c22a4b618272 0x319a793c4811e47 0x7944014f2981c6 0x20ba795c91b1026) (w 0x1b7c5764f2f83d6 0x3cde172866295db 0x24e203fc24f00fd 0x2db279dc2af0556))) (q (q (w 0x3cb423946b18d62 0x146c28c80fb07e6 0x1f925b6c50518be 0x146a62fc82703c6) (w 0xc446a24f3f8206 0x207a7a2cd311a8b 0x114a7a3c82f03ca 0xe4229406380c6)) (q (w 0x3d3e1be89429e93 0x250a7a8c1df103d 0x3d4e1f183dd0756 0xdf45848943162d) (w 0x40c4044b179ea6 0x14147a24f5590d2 0x3d5e6018d289e8b 0x14ba7acc5ad0411)))) (q (q (q (w 0x32ac0be86fb007a 0x3d6e28281d301f6 0x1fc27aec6810649 0xa0c1e247f1813a) (w 0x1d4a7afc3251c2a 0x3a7b0c36706da 0x40c4394f6382b6 0x28c53d4f659026)) (q (w 0x3d9e20f852e94f7 0x207c41481e11451 0x206408188769ed3 0x3db651a88009ed7) (w 0x20ba7b3c1411ecd 0x7743f24db19b62 0x32f27b8c81f1edf 0x4047ad4f738bf2))) (q (q (w 0x3dd62828cc09eb7 0x9b27b4cf69105d 0x5f27bbc30b0bf2 0x5544af4f7980c2) (w 0x2d840c88ebc92bf 0xca428e801f0de2 0x14146a283111e8a 0x58400741918e5a)) (q (w 0x5864338851113e 0x209a433c1e5107d 0x34fc44c4ebd83d6 0x3df668f888e9ef7) (w 0x3dfe1458283019d 0x3be27c0c5a11a51 0x3b8c5044f4f9e9e 0x1472771cd6317da)))))))))) (q (q (q (w 0x14147ad8cab1d86 0x3d6e0828f289d87 0x163408281cd1e51 0x14142958045120a) (w 0x282428d4f8391ce 0x298c4734a098a0a 0x80c170829294c7 0x1ab43a7836d0c12)) (q (w 0x313c2d080a70d12 0x11cc188870909c2 0x1bc464e87a71bba 0x11fc25184451f06) (w 0x754071801d1a62 0x24142c585191412 0x141429580450b1a 0x1a6c46440a791ce))) (q (w 0x1a942a3429390e6 0x27434d87f88d5b 0x13e42fc86788e13 0x2826589888c8f4f) (w 0x232264ec01f17bd 0x387a7c1c8cb1a7e 0xe1f86da 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(19,990909025943101573),(21,792726454290980997),(24,125359158239381),(41,7600914342913118437519),(42,792726454291046533),(43,1035941177416278159),(44,91819959591047),(49,360328107061813255),(63,5839167529),(67,92918531629193),(68,62871559003799854343397511),(73,761188611106349190),(74,7859249834636969386117),(83,3579082729299831693336),(89,123617203242902980055646238),(90,1153027619626934417),(93,18135842856281024290144260),(94,136905372737737),(98,1115169304938896130156976456639173448972820486),(114,1751951388109856789),(131,1918569482702643314692),(133,8412530502476195242009),(141,116560313385109),(143,8523422693281852891271),(159,47833118335007),(174,123709487833235),(176,623977093543122840681919610910),(181,963857191877664901),(200,1012754941343843609981309329438),(208,119859452272786),(222,8191075032088595030158),(255,53331616129056),(259,9409543089573630755317315991699625297100285296644),(261,100615381196903),(266,1031427680908943508),(269,8707908163811694452869),(291,1044962120432017543),(292,8560329690579020873862),(298,247720521641435143),(299,68723839295520),(315,220455974060076),(329,123152013983796),(342,454899300049461268),(348,7047444454062500708488),(352,113260906135695),(356,131401304367238),(357,9445818439364976763040),(360,11732692231414526427166),(362,35737282273297),(365,37480832969669508069965873),(369,292768063391268881),(378,62870599741582824055120008),(380,106115355779217),(391,8855301951524280041616),(397,17531416866987303042596868),(427,4169459600602197123105),(429,106115691372716),(436,170159794680888893517279396277449465905196),(442,563005485335814217),(444,68725651497020),(445,106115557138606),(447,9445818439364506919072),(450,138551150149807),(470,106115691282591),(473,869282149525799048),(474,105015642783903),(478,132506252427473),(569,224306412503116),(586,68726255427661),(596,27203635166213624130068498),(597,5839118351),(606,68726255394893),(648,14351972260597132320786),(657,3320765255824324354092),(691,12839492372788973043793),(721,213861857525859),(723,10134151253),(747,8781695141207319584934),(751,140754200436967),(759,140754200338633),(762,136905372541121),(767,614090803816425121863823589542),(797,508963389319012425),(813,22542538678277),(824,77380587593335931865243849),(854,563000537063768090),(856,37782953708079925550424114),(857,454917444139106381),(862,68726725247036),(871,1157562001754161216),(885,213856219611140),(886,14351814601070975533060),(887,216055242866692),(888,218254266122244),(889,414377898519330836),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(894,59380406575172),(897,3318025),(898,106115154411670),(899,26391030702085),(900,6678482547141717557264),(901,4501496501875354517541),(902,3318029),(903,3186959),(906,3318031),(908,37782953708079925550268453),(909,563009333827764284),(910,3350805),(911,200664764760108),(913,3252503),(915,16979230772),(916,3350807),(917,3318043),(918,3350811),(921,3318049),(922,3350817),(924,3219749),(925,3252517),(927,3350821),(928,3186983),(930,3252519),(932,3350823),(933,230279819517383825718555754500),(934,216057927548972),(935,217707194990636),(936,14499402080404399087634),(937,222105241501740),(938,224854020571180),(942,67076719501344),(944,3350833),(945,213861052039244),(946,216060075294796),(947,220458121805900),(950,2515266407878315379145049138307076),(952,3350845),(957,3350847),(958,486444288650321940),(960,532539),(961,3252549),(962,3763586205431351590988),(963,3318085),(965,3187015),(967,3252551),(968,3318087),(970,222657145061452),(971,14942268070955837972498),(972,217709342736460),(973,14647120165776485146642),(974,27204004159657838140555282),(975,218259904036963),(976,123314012687923974827663383),(978,3318097),(979,77380144857960215047700649),(980,224307217989731),(981,222108194734179),(982,309515537338333352333466976260),(983,37936372719621),(985,6678396962800979591198),(987,30226798351064124178899015),(988,3318109),(990,454900949786730537),(991,3285359),(992,8892371098750474723463),(993,959377234770149510),(994,138542827675701),(996,563017029805056045),(1000,18135842856281025699545094),(1003,8892362091551219982469),(1004,1044962120432017577),(1007,824241202765029477),(1008,47832447229983),(1009,35738154696735),(1016,7379458821942680289296),(1075,8301904127963743830046),(1082,8412616116498780954676),(1135,56630687973449),(1136,56630687973455),(1137,1024062),(1138,8389058591),(1139,5839167510),(1140,4612194980716322824228),(1141,679998),(1142,905307647540011142),(1143,382838957635182617),(1144,382838957366747161),(1145,382835107532316694),(1146,143617669242663352779558404100),(1147,67077793439806),(1148,102265185853589),(1149,328780366661992465),(1150,4161200150),(1151,5838888982),(1152,34088551882774),(1153,959350843269857414),(1154,50583374045204),(1155,99516071190662),(1156,8389361724),(1157,87421443301508),(1158,1783487578738401321),(1159,1013428127551529110),(1160,47833453682713),(1161,9297884160865784561694),(1162,1013397337601654920),(1163,60480052568134),(1164,33854018585810625662386222),(1165,869283249036984350),(1166,5645379301272462032926),(1167,30829748429675369062522886),(1168,140754200109225),(1169,9445552713788258058294),(1170,454910297179234340),(1171,8597047484457519939624),(1172,1044962121573015718),(1173,127008023060630),(1174,1024110),(1175,8389255183),(1176,1783494178157273166),(1177,123709487833241),(1178,901203),(1179,9445818439365111021737),(1180,8389509182),(1181,8302003219252859027591),(1182,8187813943),(1183,8389140535),(1184,140754200436937),(1185,106115355779241),(1186,30240126828564),(1187,30240126607365),(1188,30239925592079),(1189,990909029768831124),(1190,35737819283488),(1191,9445818456959310438560),(1192,901171),(1193,67626743660580),(1194,68723436593188),(1195,3320765255823988736044),(1196,968384434159108228),(1197,12282150975),(1198,100061396852759),(1199,855784545856987271),(1200,463918595274170393),(1201,55529901023268),(1202,1121523314164293729),(1203,7584145470),(1204,1044947826982305928),(1205,9445872508950931939516),(1206,118210990170247),(1207,855784546259771542),(1208,1783461190794838047),(1209,9297843613625530097688),(1210,118478493701241618152095750),(1211,7822144650911939199040),(1212,1153060607593250925),(1213,1013428126947205270),(1214,745534),(1215,507955),(1216,57429880105953286979477646),(1217,46733808001044),(1218,860291444891771038),(1219,1153027620096696465),(1220,131407076188334),(1221,77380144857964063808397509),(1222,9445746390018014355616),(1223,1044962120431878206),(1224,67623522172948),(1225,5838921759),(1226,968358042658717828),(1227,100615582834820),(1228,8892235973167320187016),(1229,454896551270359060),(1230,35738154885152),(1231,32989040254996),(1232,959350843269759108),(1233,117108257235078),(1234,7416311777694326096017),(1235,905311496300576913),(1236,8389492796),(1237,68725651284021),(1238,35737819299878),(1239,35737819324454),(1240,45633759518740),(1241,4362526742),(1242,292763115857453076),(1243,35737349390367),(1244,62129655373895),(1245,3320765255821304053764),(1246,27204041057644087159070738),(1247,32989040255012),(1248,30226466255621554296102916),(1249,4612194984565687156772),(1250,34088551882790),(1251,463926291520200745),(1252,4612194980717128228932),(1253,436892599463755784),(1254,454892702644117542),(1255,5839167558),(1256,8389492828),(1257,54431530385428),(1258,486444289657053225),(1259,247715573369208839),(1260,8412616123095850721344),(1261,9445602264932790042685),(1262,8855464076159572877366),(1263,633898146676441616215547707565),(1264,633901471333153050184327495884),(1265,360328107062009881),(1266,4169401049959085973529),(1267,47833453879321),(1268,563017031214440493),(1269,3579060203602160377881),(1270,2039892),(1271,62128916733969),(1272,454914145604223049),(1273,2039860),(1274,67626139820052),(1275,4612100396326712680473),(1276,563017031214342189),(1277,563003285440045109),(1278,2140029502323630850052),(1279,8188207151),(1280,1153027620096827559),(1281,454910296508121096),(1282,328801260268757017),(1283,1040433780048076967),(1284,76167972019532010070442038),(1285,88520819679252),(1286,8412616117598292582454),(1287,563017029805252677),(1288,810698516166377497),(1289,328789163828887577),(1290,12818792558),(1291,382836208453320729),(1292,68916150978666632218845209),(1293,67623992074260),(1294,563009333223923732),(1295,68726725247027),(1296,8523296573793340145704),(1297,67627213692996),(1298,141303956250688),(1299,454910296977907782),(1300,905316444572688532),(1301,6678284360167790911561),(1302,382843355278901268),(1303,382835108740366361),(1304,3579051186508106293273),(1305,968327249822752793),(1306,98961750958101),(1307,900799097895395409),(1308,436895898602676292),(1309,100067705847862),(1310,2039932),(1311,414379000178581529),(1312,4612122915425703338009),(1313,896320791733649495),(1314,292766963879641105),(1315,4501510013223724130348),(1316,30240126844950),(1317,1080950779504222263),(1318,328785314934104086),(1319,563017031214735452),(1320,238708374114467845),(1321,454892702174330888),(1322,68725651243059),(1323,563000534983155732),(1324,3726571094801937383449),(1325,68725987041312),(1326,131945757810729),(1327,127007083520086),(1328,84122707066913),(1329,689104075476361301),(1330,8302025743298779676831),(1331,67625669918740),(1332,292764215905927199),(1333,14899396694),(1334,563017030140862524),(1335,33854018585804027250196524),(1336,33551713343925724385755180),(1337,14362927126),(1338,120960573808661),(1339,116556621946973),(1340,8187813919),(1341,8892344063958369771673),(1342,56630687899670),(1343,495452589698629654),(1344,132504104681649),(1345,508946894765105169),(1346,62870636662092569238446216),(1347,8188207207),(1348,30829748465705265861550086),(1349,123709488226502),(1350,123709756727494),(1351,118210789040275),(1352,118209782145156),(1353,563009333827960868),(1354,62128246087753),(1355,68916151280401209981665300),(1356,60480052568102),(1357,13356163207),(1358,103366240018453),(1359,90719709708422),(1360,131957435981998),(1361,4095641104608263618604),(1362,56630687899686),(1363,1035946124077498521),(1364,968391028141875336),(1365,508963389520404553),(1366,62129655570480),(1367,67627347927110),(1368,9445872500153832251552),(1369,9445818439364976574623),(1370,9445746393866908729503),(1371,9445818456958974943392),(1372,563017031214735420),(1373,1564797),(1374,563012082606833700),(1375,1049456922959610009),(1376,12282282007),(1377,12281241623),(1378,87971199107205),(1379,117111142907997),(1380,136905372786913),(1381,508946894630821896),(1382,508946894631018513),(1383,9445602264932722991264),(1384,127006345191599),(1385,490283500006225888134371541056),(1386,56630687752199),(1387,109408319979558),(1388,1139534413736370321),(1389,103366240837765),(1390,1080990368634101844),(1391,463918595878494230),(1392,127558852092039),(1393,9445872500153832145056),(1394,77380144857962415681773744),(1395,1013430327111630998),(1396,360328106927792145),(1397,1085473625753428145),(1398,8892344059559316725920),(1399,16040517807),(1400,454917444675936324),(1401,8560329696077853819015),(1402,499771),(1403,14647106647829904506884),(1404,9445602261084432236694),(1405,508966136420106257),(1406,56631627399206),(1407,463926292795432998),(1408,8389140511),(1409,8855391997672062066729),(1410,8892371098750475092104),(1411,9445746381770133438623),(1412,139101174472878),(1413,67077591801911),(1414,8892371098750474584199),(1415,9298185943824139460677),(1416,1787976885721022468),(1417,824242854582960260),(1418,454896551270432809),(1419,9445872482560169549984),(1420,553998283530739753),(1421,4612194980714644938793),(1422,37782916774043436552929324),(1423,3136320334185749331972),(1424,508960089106317320),(1425,319778115947659271),(1426,508960090381459488),(1427,8560226111637156855941),(1428,382843355748802580),(1429,31131979875570177766735876),(1430,1787959290313760772),(1431,869298093987987519),(1432,1837530776884428881),(1433,1837537375027994656),(1434,50583642456090),(1435,499953440211329074),(1436,7382483003),(1437,901211),(1438,1837530777756901457),(1439,7932964725840985636894),(1440,508967237811044429),(1441,563012082607071317),(1442,968387732626989206),(1443,1071984270166909129),(1444,2361457992901419450412),(1445,56631627014151),(1446,3691241497),(1447,118210453299254),(1448,4575067281746565644332),(1449,968361341395042451),(1450,7121280982050014674960),(1451,1744440747103489872843257378029572),(1452,25993897505195122300600324),(1453,37480722248671019093557292),(1454,490942942623146004),(1455,50583642480660),(1456,47832917008403),(1457,34088551653395),(1458,507963),(1459,106115154305174),(1460,118210453495967),(1461,15089576277628300705796),(1462,255046176864339887379362463769),(1463,53332421550148),(1464,53332421550112),(1465,1139534415615606988),(1466,4161134631),(1467,4501460462632102674469),(1468,14647097623035846582297),(1469,25692551701197325070286852),(1470,75319768064036),(1471,508960089911697440),(1472,968361341193601156),(1473,118208171532420),(1474,3099287203109908037636),(1475,563000535318634528),(1476,4575211414528975290444),(1477,7382425631),(1478,1004420928229703839),(1479,122609976574111),(1480,4169419068205819101221),(1481,68725651243067),(1482,3691388975),(1483,563012082607079492),(1484,118210990497894),(1485,15089684372816524361732),(1486,454910296977907720),(1487,3726625152843020312601),(1488,247725470047715335),(1489,1567320846489067599),(1490,483359),(1491,53331616145440),(1492,14646962519995230396420),(1493,118210855485512),(1494,279253417023758361),(1495,68726725288021),(1496,68727060865084),(1497,9298185950420471021628),(1498,68727060865116),(1499,8187682863),(1500,4612194980717128228900),(1501,401455),(1502,302086689357514680561196957728),(1503,33853465129440271045066768),(1504,33853243727977340482420752),(1505,807165016497050735534307426310),(1506,1482836),(1507,37480832969667857997201452),(1508,240186060173064955812898922521),(1509,1825632288867770111421064421892102),(1510,224308627095628),(1511,77378373745322217581052063),(1512,1482876),(1513,100616455241779),(1514,33853944789827131569438764),(1515,968378385771577503),(1516,14610325770565971460142),(1517,167679415926828),(1518,33852284393686771224117264),(1519,247613700556333164107648778244),(1520,127008492937417),(1521,15053047628335000698926),(1522,981902929958609095),(1523,25390246441303524251942918),(1524,210467337800197694562903515161),(1525,20771662115917615945649282286008549382),(1526,68725986992160),(1527,122060220588191),(1528,167681563672652),(1529,30239858483222),(1530,224305472921662),(1531,1819489987478298665),(1532,1071984270166646959),(1533,1085495069048758447),(1534,901253294632539205489865859109),(1535,68725651284027),(1536,2662705),(1537,56631425687559),(1538,56631627227183),(1539,382828510462550021),(1540,59380540940324),(1541,118210789040263),(1542,118210990366855),(1543,106115557138556),(1544,18610672678221916912980718385530798089),(1545,3320765255824458498092),(1546,563005484866117705),(1547,1819488887765319724),(1548,8892371098750475092164),(1549,59380540940356),(1550,55531578957860),(1551,787366741281572059507386073118),(1552,8560329699926614810760),(1553,8892371093253386739848),(1554,436895898267099168),(1555,62128917127200),(1556,563012082606932016),(1557,131947905490976),(1558,131954817900576),(1559,68726725247067),(1560,70126110207819738898301060),(1561,1044949476249747589),(1562,70126110207823587592184006),(1563,7382507551),(1564,62129319714847),(1565,7674750867053080666247),(1566,923348437818286213),(1567,68727060881470),(1568,8389533799),(1569,999917328266616967),(1570,131957436063918),(1571,12027664488512367419431),(1572,13466573575556983988228),(1573,277331515718200808123054522372),(1574,463904850171019311),(1575,463906499438460975),(1576,463901001544548359),(1577,2089231806845254059076751080964100),(1578,56631426162767),(1579,463924644199129120),(1580,109406776270916),(1581,104465886994601),(1582,88255311515560969450618884),(1583,88521356869648),(1584,563017030878896181),(1585,1013431426489106636),(1586,33853944789819433645621292),(1587,16321605477540953080250372),(1588,53331213156369),(1589,53331213099025),(1590,9445746397715132653728),(1591,9445746389468392456351),(1592,1035950524204638342),(1593,563012083211083824),(1594,905307647540011140),(1595,490917101146767368),(1596,77380587593330982452273328),(1597,524947029589566527259999912080),(1598,9445872482560639352992),(1599,1139543209829392544),(1600,968374535937269908),(1601,569517405435038579036746072212),(1602,8486515702033475092617),(1603,122060220588185),(1604,815239503753126021),(1605,968374535467376775),(1606,508960090381090833),(1607,1035950523265114246),(1608,1035946125218201734),(1609,720663361822457991),(1610,87421443252359),(1611,716156463525970052),(1612,454914145604149268),(1613,87971199090823),(1614,2028451434957481501056686832631814),(1615,100616857968790),(1616,824227458198462537),(1617,1121527164670107745),(1618,53331683188767),(1619,1035932380182200488),(1620,8188207183),(1621,1842020078028251140),(1622,27204041026120539168776196),(1623,495443793135919174),(1624,118210788761747),(1625,161084493905996),(1626,454917444139032612),(1627,508946894630887441),(1628,47834460315673),(1629,69520245214845237038596230),(1630,77380144848956865694474416),(1631,9445818456959444656288),(1632,391858252256043033),(1633,35737819299862),(1634,4612194980714980483113),(1635,68726054076466),(1636,436884899660742676),(1637,292764215570333727),(1638,9445818456959444811977),(1639,35737349382161),(1640,869282149525799060),(1641,905316444102901908),(1642,5132046386948918436923737523142832),(1643,14647165178680061501444),(1644,14430101654),(1645,1013416029299327124),(1646,7416307274094698725521),(1647,9187518998432538239112),(1648,136904768757953),(1649,30240126787609),(1650,14899929223),(1651,436884901674221599),(1652,14429773959),(1653,136904701452423),(1654,10805321820),(1655,53332488216601),(1656,9335065933273747693721),(1657,35738154688537),(1658,1031445275242733716),(1659,8302025739450421870751),(1660,1139534415481462938),(1661,35738154885168),(1662,7674750867053080682629),(1663,9445746397715199697049),(1664,35737819324438),(1665,391848905400557593),(1666,508967236401635369),(1667,9187518998432269648040),(1668,1035949974515990728),(1669,8892375602350102446216),(1670,905311496300576903),(1671,905324141154082951),(1672,130299711848496),(1673,382836208453361669),(1674,9335137994716412084412),(1675,100616455241850),(1676,1008928926910234782),(1677,127005875314838),(1678,1008928925903593630),(1679,905316444572688534),(1680,4612122903329531928601),(1681,47832447107094),(1682,131957436039345),(1683,72241878047169870420320452),(1684,88859848212345678522023942),(1685,4612235519709502054470),(1686,16783389926304961629831412511548842007),(1687,711647912471830561),(1688,1842018980395655174),(1689,454893802491289620),(1690,123709689569481),(1691,47832917008409),(1692,53331213148177),(1693,47834258989081),(1694,1886474563802468100422300166447110),(1695,1040457421293019305),(1696,16617114660564635238629881849370001412),(1697,563000534513369133),(1698,391858251249393671),(1699,12027736547755672788998),(1700,47833118138390),(1701,463918596079820822),(1702,106115154436265),(1703,14832083004),(1704,47833118138393),(1705,7382687766),(1706,1783478784591831072),(1707,184665178586120209),(1708,7932924198398115102855),(1709,4575224926976587915326),(1710,490936345016475718),(1711,9445746381771072995481),(1712,9961593115210722435078),(1713,563003285574426644),(1714,70126220897290830721892486),(1715,391851652703002645),(1716,8560081978854747472005),(1717,1153060607592603709),(1718,131957302001805),(1719,7416352313939464470676),(1720,1153045214430617760),(1721,53882177339442),(1722,436896998047211552),(1723,14026547232),(1724,563012082606809141),(1725,761196308224704645),(1726,1040449724912705683),(1727,77380144848956866029813934),(1728,77380587593332632860598448),(1729,1837521980522930254),(1730,633901768398830479986183807017),(1731,463926290647785513),(1732,15053092659383337893938),(1733,7382458423),(1734,4612100397427566649399),(1735,454892702778163205),(1736,463893304023654407),(1737,47834460512281),(1738,3210062261837581459476),(1739,463918595274121235),(1740,279807395833633521174231171076),(1741,2271751207637107473949635981131780),(1742,33539064520742),(1743,495452590436966473),(1744,495452590638293065),(1745,391843405828882440),(1746,10846928735012546469897),(1747,47834258939923),(1748,116560313360519),(1749,255042852133805447216663412740),(1750,2089311044680466314563716462460932),(1751,508962288800735305),(1752,88520954478622),(1753,47832447107091),(1754,391858250309730311),(1755,30225949715258441121996806),(1756,968373436425642131),(1757,47832447107097),(1758,1013416029299310728),(1759,2064446),(1760,6644490262),(1761,1135030257842577439),(1762,86871083065377),(1763,1080973868241920017),(1764,53332421533776),(1765,62127776063527),(1766,7583981647),(1767,37480242588286357860892692),(1768,1157564208629153856),(1769,688320656035437137980463185938),(1770,122060220211335),(1771,279804977871408416812245041188),(1772,1040455223679312073),(1773,60478978252825),(1774,30830486416546749686530052),(1775,123709689569425),(1776,6510190624),(1777,240187571441019956135555612716),(1778,34088887427092),(1779,30829305680793252013326340),(1780,1071983720276877513),(1781,53330676514847),(1782,18611159557573160214159268957129130016),(1783,47834258989063),(1784,8412679160296561352741),(1785,27203967239144242988359686),(1786,8892402627796626940069),(1787,483383),(1788,21762140573662811898560516),(1789,30224768984008543076139012),(1790,17531416839961858464342022),(1791,508967237542551600),(1792,30240126918694),(1793,56628540252207),(1794,122060220588179),(1795,454892702778335252),(1796,1044931881915957381),(1797,86863633391633),(1798,116551789518869),(1799,9445746396615688069273),(1800,3542193746401240399948),(1801,3542193743102302847003),(1802,247606143699950350403966746630),(1803,9445800424966601416864),(1804,37782363340203725060235317),(1805,47834259382345),(1806,1764780107389889797933107610034182),(1807,454899300049502253),(1808,1044962121572753543),(1809,9445602263833748177055),(1810,222854899623056136557652131844),(1811,990909029500002437),(1812,8117526773515532419205),(1813,37783101282028116576215081),(1814,391847256133115929),(1815,3726656680787848798228),(1816,963883583378350217),(1817,81917307691044),(1818,454892702644117512),(1819,30830929165428868883472390),(1820,118209782268057),(1821,87971199082632),(1822,463904850171043881),(1823,563012082741321776),(1824,139625333820366856),(1825,382835107062530056),(1826,309519165997544756920166334510),(1827,463918594066292761),(1828,8301994206003068993669),(1829,959354691828908165),(1830,9445746396615688069265),(1831,216195324652494865),(1832,3210048751038498021398),(1833,549493036447842323),(1834,14647264289761727758386),(1835,47834259185683),(1836,968374535937269896),(1837,35737349382169),(1838,97311141625911),(1839,4161200166),(1840,1328595429071634469),(1841,855784545655709849),(1842,3394583752918373408805),(1843,55531914371117),(1844,7932820615056929751176),(1845,1842007985816510510),(1846,240188478282967622498522669102),(1847,56630687899710),(1848,3800484172986658979881),(1849,31131795439656287464644612),(1850,4612122914324849532953),(1851,3800484189480675614761),(1852,436884902143983641),(1853,161082346160172),(1854,68726725238869),(1855,328789163828871193),(1856,1035941177416278183),(1857,2398315446753254703125),(1858,486445391383273513),(1859,4612194981816908029993),(1860,3726634162791054221337),(1861,7382507575),(1862,463906499438485545),(1863,162179173105668),(1864,309518561313305554164793163820),(1865,60480052453449),(1866,62128917282889),(1867,382843355748802585),(1868,56630687899699),(1869,34156176249234388490338350),(1870,122060220391577),(1871,508966136688746544),(1872,720660063086321799),(1873,117107921231941),(1874,454910297112125460),(1875,2089231806845364757556692634509333),(1876,17531453733450004876681220),(1877,6678284360168126455881),(1878,222852783928994738480156295172),(1879,123314603001751481291939888),(1880,8188125263),(1881,802210535703367721661031981077),(1882,30226244885681618611650564),(1883,3726625148993857298457),(1884,56630956449865),(1885,212942009211234776664934236164),(1886,123705863905344),(1887,42041399399142286149732316876756287542),(1888,382819713698390024),(1889,1012664271796683030155034304535),(1890,454917444138770437),(1891,563017030409134125),(1892,436891499951816712),(1893,454917442997755909),(1894,14646962510098753290244),(1895,7382507579),(1896,7583809583),(1897,562996686625349657),(1898,14942295080455551303696),(1899,563017030879060045),(1900,62127776325680),(1901,360328106927792153),(1902,283753167957860360),(1903,143617668984422448746939432964),(1904,508942496182009897),(1905,4612122918174616887348),(1906,68726724976693),(1907,309517654139239919536151314476),(1908,1783487582295244844),(1909,508942496182009901),(1910,62129789599789),(1911,4575224926977527496780),(1912,1013410532143866004),(1913,391843405828792327),(1914,563017031214809165),(1915,222105711403052),(1916,9445602261084499345567),(1917,563017029469773901),(1918,508946893221715985),(1919,8295720954246004785564738170028036),(1920,77380144857966263972266129),(1921,270245118056210477),(1922,67627347927078),(1923,7584145446),(1924,33551012273072582468943916),(1925,4575080794195117850668),(1926,14647106637931078631428),(1927,56631426015279),(1928,959350843336884357),(1929,19647332235249081842548777),(1930,508950742452011053),(1931,436884902143926289),(1932,14647097629632178044934),(1933,2064494),(1934,9482765964655509372982),(1935,391835709247488007),(1936,319781964573900807),(1937,360328106927628293),(1938,9297834621267735920670),(1939,3431441215018022117381),(1940,16321605477540953281576964),(1941,869283245211238424),(1942,123616465476733266517180420),(1943,106113677860960),(1944,8389255239),(1945,88859811120683203371794438),(1946,441403896880578610),(1947,508966136890007593),(1948,99516003876888),(1949,8388993063),(1950,68725315878991),(1951,414377900465627161),(1952,4612176961917619044372),(1953,127558852591655),(1954,15089828512194930057237),(1955,106113677393950),(1956,360328107061862407),(1957,68726724984891),(1958,83571205636120),(1959,633901771793499819441768366239),(1960,106113677860894),(1961,9445602263833748250784),(1962,6715425574331791884309),(1963,88859848212345678522023959),(1964,88255606532848564664836100),(1965,210466129132569437224426446854),(1966,67623992074276),(1967,2028401911310838193864330094723078),(1968,1819489987679658030),(1969,824246153117745284),(1970,8264952076524132671509),(1971,391858252457369607),(1972,6235688629027119628318),(1973,8855247886883912065045),(1974,98966247743509),(1975,88521357598736),(1976,88520953937936),(1977,77380144848953015792959657),(1978,391859901523484697),(1979,8892235959972979155080),(1980,144128933447737351),(1981,69218308948382454345678912),(1982,58034675061659177300066368),(1983,2951681734118866010120),(1984,88859848225856477404135430),(1985,67707151633324070153257056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf341e382df12e1 0x7a43f242df8392 0xb547b082de9f0b 0xb7e68f88ae85ab) (w 0x2c22531c55b14c5 0x360a7c3cf5315f2 0x3b0e0e9858d1d86 0x2082771c55b1dc5)) (q (w 0xaac11b4f8980fe 0x36ce6d98b611f17 0x11ca7c6c3ef08a1 0x2dc46f08cab0946) (w 0x3e3e0b781010b1e 0x239c7c78ee31e99 0x1eca771c5050a56 0x239c0908801025a))) (q (q (w 0x1ece4118ee31ac6 0x1ecc771cd931001 0x219e43388828f67 0x2234382815b02c1) (w 0x834109869710a2 0x3534446415b865a 0x56e0ad838106f6 0xb420b0cf4f1ea5)) (q (w 0x40437887751262 0x239c02280e31002 0x14ac35186c5094e 0xd14404420d8a0a) (w 0x238c1c3820d025a 0x83677188e70242 0x1fc7a68cb902b5 0x364c79c415b81ee)))) (q (q (q (w 0x3e24106815b0427 0x1a242dd87aa82b7 0x2bd47a583550d62 0x38da106c6a30d8a) (w 0xb464de86890b76 0x1141d481370952 0x129c3ca87790566 0xd56282852b0d8a)) (q (w 0xd5409c833105a1 0x1142538795041a 0x155c28e852b0d8a 0x238c48288e70abe) (w 0x3c92168c5050d46 0xb4434b88e70242 0x32e47a6433182b6 0x84c0ad82d10662))) (q (q (w 0x56e413815b05a2 0x58636b81e502c1 0x21e40b08cb91079 0x364c4348f6d05a2) (w 0x56c439886b100e 0x1a220adcf890f66 0x53c0c142138f6e 0x298c5e8414f8116)) (q (w 0xcc60ad8f2f05a3 0xd56007808b0315 0x4840c3810d0222 0x56c7c4833111ce) (w 0x87a0adc823104e 0xcc6132826d0bda 0x38921bdc2af046d 0x133c79145ed87de))))) (q (q (q (q (w 0xfd421586470a3a 0x1d9437787910fba 0x8dc3a187470e92 0x1aa425385c1055e) (w 0x24f409c86cb1cbe 0x14ac022807f0726 0x1bea1fac8e70a0a 0x20ca358c0fb0202)) (q (w 0xa0c1e647759a36 0x1ede5a58f808f67 0xda661f864306d1 0x2052435c3f71061) (w 0x1b1a439c8171a7e 0x54440f4cb98c7e 0x389604b800e9a9b 0x17c0c18d4d1049))) (q (q (w 0x3bbc2408f6908aa 0xfb41b44d4d9b62 0x20a441986c70502 0x343c68d8387076a) (w 0x2094007815112be 0x12143518db1103e 0xda648285050a3a 0x257e34b869b11ad)) (q (w 0x229a771c69b1095 0x347c4144f2399a6 0x2faa7a5cdb11e4b 0x50c1cb87231262) (w 0x1e0458086a311c6 0x239c282852b008a 0x191c32b85b49e9b 0x1a245fa82b30f56)))) (q (q (q (w 0x1efc23785431676 0x14646a684550ea2 0x1c8439287290df2 0x50c1f780130036) (w 0x1143c08f8918ce 0x38c7a6852b083a 0x5b42828e1b11ce 0x3c9c6ad454382b6)) (q (w 0x1aa42f68519020e 0x1142a18a790732 0x239c0718f4d0a56 0x56c0b685051c36) (w 0x29e44a987088a87 0x6c2c7814309b2 0x145c39481890382 0x29c6c18187020e))) (q (q (w 0x11409080e30a86 0x3e240b688e70a56 0x150e0ad85051c36 0x141435185570425) (w 0x60c0a78e248427 0x319c0708ee303c2 0x356a0a7c16d0242 0x53c384cb010732)) (q (w 0x163a0a7c0450526 0xfb4222814f14c2 0x241428e848507de 0x484282852b0a86) (w 0x53e7c4815b11ce 0x43470d836912bd 0x3dc28e83ed0222 0x121429587090a0a)))))) (q (q (q (q (q (w 0x3dc48285050a3a 0xa4c531895e8527 0x53c07b851d07da 0x53e7c4815b0a0a) (w 0xa4e47381211e95 0x3b2a1b4c69b1e45 0x1acc23986fb003a 0x1aa436584a706d2)) (q (w 0xa4c53c83990cfa 0x14ac02281211f12 0x239c071814f0a0a 0x854418429382b6) (w 0x30410ac3c906ca 0x138433e81ad0b66 0x30e453c83990326 0x38dc0a1872d0f46))) (q (q (w 0x128c3918d830eca 0x70400d858f1aaa 0x154c0c381070a2e 0x38c14980a70ab2) (w 0x14ac02281210f02 0x5b40ad88e70a0a 0x2fd2053c14f1f12 0x3da41cc81370df6)) (q (w 0x114090836907ee 0x30624285050a56 0x2a8c6f68e670791 0x41e2d086cb0c86) (w 0xe5c36182331531 0x64c4b381068327 0x31407485a10d12 0x3162a984850286)))) (q (q (q (w 0x41c3218ded0429 0x31461c83990d96 0x128c39187451c6e 0x61c0e0858f1aaa) (w 0x147424280c10aa6 0x1e0403f80a7120a 0x141429580450242 0x3e240b6815b11ce)) (q (w 0x1c247a540a7829e 0x239c282852b0242 0x241428e82d1090a 0x3e240a780a701ee) (w 0x32aa053c15b0a0a 0x3d342ab84730202 0x38c28c86a31df6 0x30647385050a3a))) (q (q (w 0x107409087751049 0x316282852b11ce 0x3e22083c7a91ae5 0x129c06040c5818a) (w 0x306282852b125a 0x16845e182db0b5d 0x1e4c21182070fbe 0x1ac4419831b1062)) (q (w 0x1a6c79c8d1b0202 0x114090878100fe 0x147407185190a56 0x1aca0a7c8e70a0a) (w 0x53c41241938b42 0x30406280a71f12 0x145c5f540c182b6 0x3a4254414f81c6))))) (q (q (q (q (w 0x155c71b85bb0d12 0xe5c253814f120a 0x1a8c471892d1df6 0x141429580450f02) (w 0x2db20a7c15b11ce 0x20c421185a11ae6 0x2094282869b0eea 0x6b602281211e52)) (q (w 0x6b2103cd511e71 0x14ac103801d0a2e 0x7418d88e70a0a 0x1143c08f8901c6) (w 0x56c47385050a56 0x314060814f014e 0x346c34b88da835b 0x2f0a103c8e70242))) (q (q (w 0x3bfc18d8dad0f26 0x1a6c79c820710d6 0x1143c08f8900fe 0x29c47385050a56) (w 0x241424280c5029e 0x28ec060815b035a 0x6b606080c5029e 0x108c54386a91ddd)) (q (w 0x6b40938f38840f 0x3140a780a711ce 0x208c0ad83f50182 0x3062be847a814f) (w 0x14ac76181d303fd 0x3db428e40c58a0a 0x56e18e8505029f 0xc747b641ad814e)))) (q (q (q (w 0x856146832483ff 0x3bdc36386590789 0x1a8c1b786b913f2 0x1b4c275859a8527) (w 0x1b7c369889e85a3 0xc6e5db83c485b7 0xfb44de83150425 0xa3400f8f588427)) (q (w 0xda61b786b90656 0x24c21e4c63f0cbd 0x146407e81050de2 0x3cbc79244a98a3a) (w 0x184c56988010a87 0x31041b9812d0d72 0x10ac1b487530752 0x1cec3c78773041a))) (q (q (w 0x156c3b287950426 0x48428b85571262 0xacc20a86a31df6 0x24b425384a907ca) (w 0x836282852b008a 0x2bd407e810513f9 0x834484851b0f92 0x14ac49680450566)) (q (w 0x141435188e311ce 0x1fc2106c0a700fe 0x3e14240818308aa 0xe6416a8bf500fa) (w 0x20ca16accd302da 0x150c44743698482 0xe1c1a08369083a 0x18e475f45438b0e))))))) (q (q (q (q (q (q (w 0x115421582df111e 0x11f424086b3081e 0x1b2c3648bf50cfa 0x60c02f80970a86) (w 0x1ec45d182d51d7a 0x1bc437d87010f1a 0x3ca437786eb0dee 0x41420a804519a6)) (q (w 0x147429580f701fa 0x141428988e70242 0x5b410680a700fe 0x3e1c7be42d58b0e) (w 0x1e84417454385be 0x4140228c670df6 0x239c28e852b01fa 0xb540b680a70a0a))) (q (q (w 0x36220d6c1ad104a 0x319c1b683150eaa 0xe641cb86a91a7a 0x12142828d5b0eda) (w 0xfb41f78781008a 0xc545e142d5883a 0x1be43c887950286 0xdb44548ef70846)) (q (w 0x36c469e82411a3e 0xb541c383990682 0x5b42c384851ab6 0x141429580450242) (w 0xda43548d168287 0xfb420e85870eda 0x3df22bec12107de 0xb7e16f85430dae)))) (q (q (q (w 0x226c44c87df124d 0x28c53d8d1b08ce 0x15f416f81eb111e 0x48429584150286) (w 0x29c03f850511ce 0x50e0d683e5041a 0x2cea16fcc7f1069 0x1db41cb8cab17c6)) (q (w 0xfbc2428d5b05aa 0x198a2a1c41d07da 0xf04359c32b051a 0x49c0bf874b077e) (w 0x111c6ad82d50a86 0x145c1f784451c36 0x14142958045090a 0xcaa16ac0a711ce))) (q (q (w 0x2f7c0bf801f077e 0x141469681271b6e 0x111e02284850a2e 0x161c2428d5b1002) (w 0x14ac2c380a705aa 0x2a5a2a1c8e70a0a 0x15f429547019ef6 0x4b4400457d8a0a)) (q (w 0x209c41c82df1e8e 0x26e46ee42df8b0e 0x34fc44b83f71b32 0x29c40581271132) (w 0x14142958045082a 0xa043aa470991ce 0x2fd413f863f0d56 0xeac1d786cb0d92))))) (q (q (q (q (w 0xda43848341070e 0x121428b82df040e 0x14ac47381210b0e 0xaac05942078a0a) (w 0x108c7838a8708e6 0x202c384812d12ce 0x239c0d684850a2e 0x81a059c5050a56)) (q (w 0x83447385430afa 0x99a0a1c143035a 0xca2103ce09043e 0x1cfc1b683150412) (w 0x32946c18d3d18ce 0x145c053807f05aa 0xfb41f788e7008a 0x141429584451c36))) (q (q (w 0xb7e2c788ca85ab 0xda663f8d1b0382 0x3d440708ac506a9 0x4dc090816d18ce) (w 0x1c047c18553137a 0xfbc1f6841d05aa 0x6b428b820d0886 0x11420a816d0286)) (q (w 0x38647385050a56 0xb5677b8aa30d95 0xb541b68deb1a79 0xb562428eef0f2a) (w 0xb521aac553105d 0xb7a16ac0450846 0xc9c1a083bf0482 0x1b143658681070e)))) (q (q (q (w 0xb5471b84a3094e 0x121428b878106aa 0xb7e022812102da 0x163c0e08c7f1071) (w 0x28c2fc84650982 0x23321aaceef106a 0x154c4678f2f18fe 0x108c414882706aa)) (q (w 0x105424283e50eea 0x82c3ba43558242 0x14ac07082df06aa 0x29c28288e70242) (w 0x3860a181ad041a 0x3e0c2a98cad10e5 0x14ac70d8415083a 0x12141f783ed0a0a))) (q (q (w 0x204c2238d5a85bf 0xefc69e4355890a 0x129c652858f0d96 0x31416a8e370946) (w 0x12143c083550aa6 0x239c282852b008a 0xc2436a83da818b 0x25bc1058b09119a)) (q (w 0x212468d83b11196 0x204c4678895025a 0x128c1b442d58242 0x38dc44c88db11b2) (w 0x25fc78783a886ab 0x7c51786850626 0x1dec400812d1b5a 0x346c1aa84231b06)))))) (q (q (q (q (q (w 0xb542a980450242 0x31447385050a56 0x3840a182df041a 0xd5605381ad090a) (w 0xf841ec8b090dc1 0x7041c382cd12de 0x129c2c786cb0cc2 0x2cc1058e370946)) (q (w 0xb542a983550caa 0x1214106869f018a 0x141429580450242 0x38405382df11ce) (w 0x2ce41281ad0286 0x2fd434081a90a8d 0xf9c70d8e1d0bda 0x11469880fd0a32))) (q (q (w 0x20a4282851b0a56 0x334c29580451eb6 0x3dc79f88e70242 0x29c05985050a36) (w 0x3862748652818b 0x29c05981ff1209 0x155c10940b3818a 0x386c3518efb0952)) (q (w 0x2cc7c440c58a0a 0x50e14482088167 0x120422641a9864e 0x36c46b78828835b) (w 0x80c2da420d81ee 0x191c3a787a90c12 0x2cec1d1839d0d12 0xc447778bf50d52)))) (q (q (q (w 0xdec36542138fba 0xa1478142d5938a 0xe746b0874f01a2 0x115403e82d50746) (w 0x76410984810916 0x1c4c39886ff0e86 0x3d1437886eb0dde 0xc4403f851d020a)) (q (w 0x107470d83f50fc2 0x14146a289cf018a 0x2cc05388e70272 0x17b437d810680fb) (w 0x107403e83ef07da 0x14146a283111c36 0x29c4738139139e 0x83428e407d8166))) (q (q (w 0xe8c5fa40c58b0e 0xa2437d86f10e9e 0xca4068caf5003e 0x41e28b84851a7a) (w 0x48409c807d018a 0xc440b689cf11ce 0x29c3f085051a8a 0x56a062c5870166)) (q (w 0x273c4738139020e 0x351418880c51b26 0x2cc05387e10a0a 0x154c0c88798818b) (w 0x386c03e8d830ab2 0x29c6c987e10a0a 0x1214068407d8166 0xc4428e8329064e))))) (q (q (q (q (w 0x41e6d8818681a3 0x56e1478285019d 0x75c0ad8f7f0649 0xe8c1ce858f0e9e) (w 0x360c5fa84a30956 0x1cc44e783110ab2 0x56c0838f6482b7 0x1bc437586ff0106)) (q (w 0x34407b81051e8a 0x239c090813900fa 0x3146c989cf07ea 0x14146a2831d00fe) (w 0x1f605980a70fc2 0x1fe07b81071ed9 0xfec23985a11ae5 0x162c251847f1a8e))) (q (q (w 0x239c70e812100fe 0x3d143c48793139e 0x1f428c851b020a 0x14146a28311063a) (w 0x3e2405980a70fc2 0x179c6b285d480fb 0x20e55085d080ff 0x2a82059c07d106d)) (q (w 0x101423140c5858e 0xa445a440d189de 0x4620adc2b3020f 0x466077800902aa) (w 0x17420c8c0a11eed 0x124c2cd41d98c96 0x84e241844c841b 0x1a8216ac639155d)))) (q (q (q (w 0xd562fb82df8db2 0x36321b4ca23149d 0xfd6417837b8ab6 0x20ca222c8e51099) (w 0x111e414850511be 0x152240ca0d0a39 0x2edc1e444a9849a 0x150e31c8d9e8957)) (q (w 0x39122bec55b0a35 0xa641f147018c16 0x87a384c1e5160e 0x9b414a807f0012) (w 0x141446f471384d6 0x1ca633e8dd68e47 0x379a396c2af0d8d 0x129432f474b9b96))) (q (q (w 0x100c2db47518cc6 0x15cc23d476d8c3e 0x18ac1d647758ada 0xc6e1cb831a8f43) (w 0x18141f68a231571 0x1f7e16b83c88f7f 0x29c1b78ab91069 0x19c0bd486b8d46)) (q (w 0x249e36c886a90e7 0x119c23584af0881 0x2cc493883892a7 0x257e31b85d2924f) (w 0x3d7a493c9271061 0xe4c68081410272 0x1fa4dec31106de 0x7c594407f8482)))))))) (q (q (q (q (q (q (q (w 0x28ee1b7899e9447 0x249e059868d124d 0x22a2270c1d509c1 0x20ba530c5e70bf6) (w 0x1ae2531c0a713f6 0x1a8c34483250b52 0x141444188c90622 0x27ec05345a986de)) (q (w 0x249e4938a6294f7 0x20e2531ca9b001d 0xec2e34927924e 0xadc1264a9788a2) (w 0x209a15bc26f04d6 0x249c059882f0dba 0x2ae64938826955f 0x2b4e2af855712ad))) (q (q (w 0x2cba5b6c5ab0a39 0x1b6c41a4b2f86ca 0x60c51487f09787 0x2f8e2ad8e948fe3) (w 0x1fc442181cb0b19 0xd120e5c55b1452 0x146c07b81cb07aa 0x2ae42828b6717c6)) (q (w 0x205a5f5caaf0ab6 0x2fac68d86a3150e 0x2cc55c8bc30b4e 0x1fc46e3858a9787) (w 0x77c68f855b01ee 0x72c4ae8f508fe3 0x2f8c6b180f70fe2 0x2cc55c86db11ce)))) (q (q (q (w 0x75c2c641cb955e 0x1cbc2c5855b09ba 0x41447381410dde 0x20244728d6301fa) (w 0x2f0c41a85a70396 0x2abc49380a70ab6 0x20e40598ab90db6 0x169e0e88c8c8397)) (q (w 0x2abc0e58a411071 0x1bc44b841cb814e 0xede1db83488fe3 0x19ea473c4f50b3d) (w 0xd54059492789e2 0x209c435883092bb 0x25c62f386a090d7 0x2cc346895d10d5))) (q (q (w 0x62c71d8b1290d7 0x98e131834692bb 0x1c4a435c86b1071 0x179c120807f15c2) (w 0x17dc350407f8d1a 0x29060e580b30e27 0x2332557c9fb1191 0x29c4fd88cb1556)) (q (w 0x2ae44fd88a49573 0x29c18e852700fe 0x72c4908a410166 0x1a340538aaf0166) (w 0x27c44474a418166 0x225444b89210ab6 0x1a3443585051482 0x29a520c1cb0166))))) (q (q (q (q (w 0x16a653d85a50b52 0x27ec12789bd1105 0x290443585a9014e 0x24841bd888e8b53) (w 0x290443d80b30396 0x20e443585a9112a 0x7ac131818a8b53 0x352c090880119c2)) (q (w 0x24844144263905e 0x98c03f883290d7 0xc74293886b0886 0x98e2f38ce080ff) (w 0x1fc13183f51105 0x298435042639066 0x17c228426384c6 0xfb440081eb0316))) (q (q (w 0x98c6a58121083a 0x141466343f5905e 0x248c05383110b42 0x1f403f826307ea) (w 0x2cc2d481cb014e 0x1fc2ad89f080ff 0x2cc0e5886b0a0a 0x21aa03fc0a71d12)) (q (w 0x1fe03f80b30396 0x2cc053c68d1061 0x36aa03fc83900fe 0x8c44fe41cb884a) (w 0xfd620a895e84c7 0x8222d4c6a9150d 0x21ae193832906da 0x3b42491ce7b0411)))) (q (q (q (w 0x163a4afc7531dee 0xed41a449bd898e 0x2ca464e832a876b 0x29061448f0a93e3) (w 0xd6c1ed4a61869a 0x1fa53dc3090c4a 0x259a03fc0b30d16 0x133c7774aaf8726)) (q (w 0x2ce34580b29573 0x20ba589c3c30cc5 0x398411b4bc399c2 0x23d60fd88f497d7) (w 0x2fd62e784150a5d 0x319e29681210415 0x2ba2646c681150d 0xe044114ae989b2))) (q (q (w 0x32760e88d568703 0x329a652c6971045 0x328a500c3431402 0x35ac3be4cc78c6e) (w 0x28417a4cd38656 0x345e0f2883a85eb 0x388a696c6490cf1 0x18f43944d3d83be)) (q (w 0x2e9436586c90c7e 0x34fe4a1826c8e53 0x35161ad814b0689 0x351e0ef815115f1) (w 0x17525fcc2bd17f1 0x89c71b40838106 0x31e627c8c789a97 0x23c25efc31517bd)))))) (q (q (q (q (q (w 0x34b20a1ca170286 0xbf454244e989d2 0x2a16746882485fb 0x20da1fac22107e9) (w 0x5440c54d2d8d16 0x1d40e7817e9a9b 0x355637b8f609aa3 0x5fa6adc06502f9)) (q (w 0xc4c4ab4d6580f6 0xede12283b69ad7 0x1dd26b7c2d71ec1 0x7d41924d7389da) (w 0x3636034825c9b13 0x1db26ccc1f50ea5 0x1b4c6c0476d8bd6 0x31e63698c789b03))) (q (q (w 0x29ea6cfc50b1a75 0x31e466a4a7b8daa 0x160028db298f3 0x25025e5c41f1795) (w 0x1cc4dd4cd58d9a 0x103c2db49bb899e 0x36b603b817e9b57 0xa4432f4db3839e)) (q (w 0x11344dd84509b6f 0x371e0fd83289377 0xc60c6803108c5 0x20026ebc6a912ad) (w 0x7740c34deb83a6 0x387604881849bdb 0xbd2711cf0511ed 0xa043a742f589fa)))) (q (q (q (w 0x18b6316847a9c4b 0x38de17082d70ea9 0x1b2a50dc3bf1435 0x39162958e5f07ea) (w 0x153a67bc4e719ed 0x10542ea4e618332 0x4146aa4e7b8a56 0x3afe224858e9d13)) (q (w 0x20ac761c68f106d 0x334e0fe8cd29d97 0xca2771c0b31055 0x81405d4eef862a) (w 0x14b277dc2ad0656 0x2b8c23d4eff8262 0x8e601d82389e07 0xd12017c02f0a49))) (q (q (w 0x2282791c3870242 0x1df44184f258d2a 0x35d66ba858e9e4f 0x35be1e38d6f0795) (w 0x3cca79cc6951055 0x2cc79c4f3383f6 0x3d1634c88309e7f 0x6fa7a5c32903fa)) (q (w 0xa0c33140b7816e 0xa6c10f4f4d851a 0x11aa7a7c2671c12 0x29ec33d4f5389de) (w 0x290c2e94a7b8612 0x23ac36283870c6e 0x3bea521ce7b0cfe 0x142c59a4e7b9ec2))))) (q (q (q (q (w 0xcac10180ba966b 0x363c1f889629eb3 0x36bc3cc4963840a 0x2a542968b110a16) (w 0x3da61d883429eb7 0xc9a59ac18f1669 0x18dc2ec4f778626 0x17662988d53082a)) (q (w 0xe8c1ce8ef317d5 0xce419d8da3133e 0x3bce0998311128a 0x354a7bdc50d1bcd) (w 0x4cc4d94f7d87ea 0x14b41d18f7a9367 0x3dee0998d371a46 0x1ece1b687b30655))) (q (q (w 0x39127bfcab108f5 0x11c2984e4591d6 0x3e0e0a0833b1f03 0x2f627c3c1d3078d) (w 0x14c46a98b11094e 0x3e26033817c97b3 0x25d27c7c6991109 0x7040be49758dde)) (q (w 0x3e4e0ba84549f23 0x356a7cac77f07fd 0x4c47c44d5b8262 0x14b415988ea9f13) (w 0x35025eccbd91aa6 0x3dea6a0c1fd03ea 0x3dee0998d231f02 0x2fda741ce8304bd)))) (q (q (q (w 0x2fde1e683c7071a 0x18a6a0c3111a81 0x142c296406389b6 0x1bac38b81089f03) (w 0x19843078ee88e2f 0x1e6448684cf0cc6 0x1bc409e8b108c1f 0x395e2868e569dd3)) (q (w 0x1c5c794850d0a59 0x3e5e07187169e53 0x3e661d182231389 0x31fa5d0c1411741) (w 0x29d41954f9b83d6 0x35c423d4a758f7a 0x3e7e1888b149f3b 0xf841f182bf1611))) (q (q (w 0xcac18a8be69f43 0x3e96114833a9f47 0x28c4cc4fa78622 0x19cc30e8f4e9f53) (w 0x14aa30ec5e3140e 0x4cc7d34a078d06 0x3eae26c84529e9f 0x2bfa7d6c3e513a9)) (q (w 0x2b0e20e85311586 0x8a4728c1331ca1 0x8a420e8e509f5f 0x45e07781169ca3) (w 0x19da7d8c4ef0b29 0xbec5844fb38ca6 0x237c19a88ea9f6b 0xf2a7dbcaa514fa))))))) (q (q (q (q (q (q (w 0x73440f42cf859e 0x3eee34e88229f73 0xb3a274c5e109d1 0x35dc33b42cf872e) (w 0x8e611c82589f7b 0x1c5a70bce170c61 0x19fc63347179cae 0x19fc46f4c67950e)) (q (w 0x3c1a7e0ca871f7f 0x4dc7744f078452 0x3e8c3de4ee99622 0x208a7d1c1fd162a) (w 0x1bc6554bd197a2 0x3f160378a509f87 0x3f1e36282b30c8d 0x118a7e4c67f11d6))) (q (q (w 0x13342394c7598ea 0x3f3664a800e9f97 0x2c227e7c3a70d95 0xf8c1f082c5858a) (w 0xc1c04e81e701ba 0x3f4e4cb81889fa3 0xffa09cc1391e19 0x3c36229844d002e)) (q (w 0x3f5607f80f90df5 0xd0a7ebc7910e8d 0x28127eccd3f0756 0x345c42b4fdb883a) (w 0x345e655878890af 0x21f27eec4d50cb9 0x88456b4fdf94fa 0x2b144d0818695af)))) (q (q (q (w 0x3f8e1418aac9fc3 0x3f9609884250a61 0x17226d3c50d1b4d 0x354a53fca7f066a) (w 0xeac1b14fe78c72 0x10747d788249fd3 0x30ae0e98c2a9f5f 0x1f92634c1d518d1)) (q (w 0x25f43944feb83aa 0x1d341b383248e53 0x8dc6f38743040a 0x2d8419c81411c3e) (w 0x272270fc311138a 0x56449549c987da 0x32d60fe8cb49fdb 0x5ea788c0991e21))) (q (q (w 0x30cc0074fef8242 0x3fce4d8851a9fe3 0x1bc27fac5e50b9d 0x194c6fa4ff781fe) (w 0x37d613c847509e2 0x165a76fc2231dbd 0x31527fcc5770ad6 0x3b7c5d44a07940e)) (q (w 0x2ea618880f901fe 0x2c1a117c22f1531 0xdfe1bf8ab315d6 0x2b3a575c3ef0a39) (w 0xd840cd4acf857e 0xd21b0c1af01e6 0x9ec14f829b11f2 0x18c422b845b001e))))) (q (q (q (q (w 0x1b04349853519ca 0x14e407981af06c2 0x13e42cc847719f2 0x29aa22bc56d0b2a) (w 0x166479f854f035e 0x2cc416445b8ada 0x209222bc45711f3 0x20f2535c399067a)) (q (w 0x29ae535883f1a02 0x29ac44789d90899 0x19ac33285d10442 0x56420a86c10d2e) (w 0x14e429a812106c2 0x116c2608cf91a12 0x7a4280869319e2 0x15b423c85950b32))) (q (q (w 0x2cc416845708ee 0x116c0f785988ccb 0x15b42ca84ff0cca 0xfb462c85348cd7) (w 0x13044068811102a 0x1a4c22b80b30b2a 0xf6a535c6650ada 0x66c36083ab0cda)) (q (w 0x3394079836102d2 0x116c2ca8cf90a72 0x2e7262cc56d0b32 0x1fd446088a300ee) (w 0x13fc3358a6b18b2 0x15b42ca84c10d26 0x115e22b86650166 0x9ec318c6930c61)))) (q (q (q (w 0x3cc1b0819b0d82 0x115c47c8cf90a72 0x116c2b6859908ee 0x1a54448427b9e72) (w 0x11cc0918b6a86c3 0x1c41888eba88af 0x5e40bf83270072 0x1a1c18a89f088b7)) (q (w 0x73c0e287e68ccb 0x17602e83488cd7 0x9ea4f8c3ed1599 0x2dae36b8a6b8aea) (w 0x2e7631283830d81 0x21be43780b310e1 0x2dae79f8b6b1059 0x97a62cc42f0a69))) (q (q (w 0x7f403d8a53054a 0x33c60af870494a7 0xd1407a83ab033d 0x18b4360419f82be) (w 0x18b648785390b26 0x14ec74085790a71 0x1b5c58b8b6b0c5a 0xd14382834707a2)) (q (w 0x18b636b8b171a36 0x25be1e8896f1611 0xd8e1ed83631285 0xa6c132805f02ed) (w 0x83c01582a09287 0x7044a1402b801e 0xac36b8a35162e 0xd8c1ad83d3067e)))))) (q (q (q (q (q (w 0x1b5c0cf819d162e 0x59c0908b6b02c2 0xfb460d402b8c5a 0xf4462d8b0882c3) (w 0x2c5c34b811b0056 0xae79c85130dae 0x200208dcf050d8d 0x3ce4059882d0056)) (q (w 0x67e47c8f388057 0x17fa107c57918b1 0x3fc219fc4150c6e 0x139c2178c431c0a) (w 0x38bc43a43638af2 0x20844188a351422 0x2014717881487a3 0x1a5c1e888071eda))) (q (q (w 0xf462a8802b1e72 0x201440a8cd3100d 0x3db466988228bff 0x1b5c79c83d10d2e) (w 0x180c37e462d9062 0x3a5c1b286c10a3a 0x216443083ed100f 0x3db42ff862d10a6)) (q (w 0xf4434b8f390dae 0x382c3f243d18056 0x32e2316c1790bff 0x1a4c1e84943874e) (w 0x2846107847a87a3 0x1faa51ac6971469 0x310e6ab87f919a6 0x105421987b710c5)))) (q (q (q (w 0x48c37b87470a76 0x5e4030806b0242 0x218442b87e902fe 0x28442b986971886) (w 0x7040f68693146a 0x2dac19786d70776 0x3ce40cf83d10056 0x1ede2bc8c6c8057)) (q (w 0x11ea3f4c0751c81 0xac55888578f6e 0x67c1e88b6b0dae 0x2df4018402b9002) (w 0xb9c1e8c59d096a 0x23143fa84e71be2 0x218642e847b10e2 0x218242bc1eb10ad))) (q (q (w 0xf42430cab10166 0x22d458184e703fa 0x2b64430847b10b6 0x2ac442b886f1f36) (w 0x1a4c34b857116d6 0x2c5c01581eb0dae 0x3e7401581eb0dae 0x7ac5b586d71562)) (q (w 0x5642c243d18056 0x2b8c5848d4715f2 0x16646b8859f0a02 0xf440f58b6b0dae) (w 0x139e0158ad91f36 0x2b2c1f686931181 0x23143fa88a300f2 0x3e6c1e880b310ba))))) (q (q (q (q (w 0x7ac36b8b1715b2 0x15c479f88b10056 0x56463d485789ce 0x2c5c56c869710ae) (w 0x7ac1e884e70ae2 0x14d2015c6d70056 0x15e41e8c59d095e 0x15cc0f586d708f6)) (q (w 0x1a4c41844af8ada 0xc444108b1509cf 0x1b5c6b88f0306ca 0x1b5c0f585990aea) (w 0x375a2b8c02b104a 0x2e94364863d051a 0xb9c57d86cb04be 0x1e458488770546))) (q (q (w 0x11f457184f5074a 0x21b423d883d0fd6 0x15ec2b8886910a6 0x383c2cc8d710aea) (w 0x1b5c0f5802b095e 0x383c23d84f7095f 0x7ac2cc85751ae2 0x15e423d45718dae)) (q (w 0x15cc36b81eb0b3a 0x35cc25747eb8ada 0x1a5c2b887eb0ae2 0x13dc02a80ac895f) (w 0x2c247e88fa10572 0xf8c1f0818d0706 0x7ac36b8307013a 0x10fc573847a815b)))) (q (q (q (w 0xcc430e8da90302 0x9f413c86970d2a 0xbcc1f082c7159e 0x6060f584af0dae) (w 0x6042808b731c1d 0x2b636b84af015a 0x21f443f8a0d089d 0x21b443a844e8303)) (q (w 0x267c34986970e4e 0x14ec20a86930302 0x4740a68e3b00be 0x15cc70784c10d2a) (w 0x1a5c01580f7015a 0x1b5c17983e306ca 0x2652056c1eb095e 0x7ac05681871936))) (q (q (w 0x2b402a8d7a815b 0x7ac36b82f3159e 0x2c245714055895e 0x15423d81eb0dae) (w 0xf4202ac6d714d6 0x1b5c02a857903d6 0x1edc5358f7e80ab 0x15636b81eb00aa)) (q (w 0x2842056ca6b08f5 0x243a0c0c6d714d6 0x2b215cc7b71416 0x18f436540ad8dae) (w 0x5f4009817885e7 0xb641b883cc8663 0x12be1c183ac87a3 0x3ca227bc3731b11))))))))) (q (q (q (q (q (q (q (q (w 0x155423945718e2e 0xec01e85c68c3b 0x3d2393cb4b02fa 0x2fcc1e547eb82be) (w 0xc5c01d89fc907b 0xce419e833102fa 0x21fa41ecb63107a 0x224a429c8810166)) (q (w 0x21861b0885780fa 0x186a431c57704f5 0x2d02434c7550f9e 0x1a94380486d89a6) (w 0xdbc1e246a58d4e 0x2cc34a88b290df 0x21d61b7832490e3 0x21de65a86831d49))) (q (q (w 0x38420d6c4850359 0x154435e49958912 0x323c29d46bd8a4a 0x1af2505c159190e) (w 0x113235ec3e50b5a 0x2d5a51acc550832 0x2b3e18880fd020a 0x172256cc0fd1e31)) (q (w 0x146a571c2310842 0x2be607e8ae78a12 0x360c581c77106ed 0x2d5e1d28e3c9683) (w 0x21da5b5cbdb05d5 0x311c2e14b7d8206 0x15546174bdb8b8a 0x30be2ad8a1c97e7)))) (q (q (q (w 0x1662621c1e51569 0x15ac2cc4c478922 0x166262dc57518b3 0x142c77f4c6d8dc6) (w 0x40c07c85610dee 0x386263dc7b901fe 0xec0bd4c8f9952 0x15444bc85ae996b)) (q (w 0x25ee0a9897a92f3 0x3ee07d81010ded 0x17542e782c30ca1 0x346e03d8e429a13) (w 0x2b1a6a3c1c7184d 0xc8c38d4ac781ee 0x355e1f68ea50b6a 0x33926b8c57919c9))) (q (q (w 0x19fc2974ce58aea 0x35ee31e892c9ae7 0x13fe36f84ff1c99 0x30d26c4c0f90ddd) (w 0x2c526ebc5e50862 0x7545224a5594aa 0x1466492851883ab 0x1334522c55d0b21)) (q (w 0xa5414d8d7e9c17 0x7946374d7f84f2 0xbe019802e9c1f 0x14d2726c57f0a71) (w 0x5f22e7c5cf0976 0x3fda75dc0670086 0x10e45454eff81f2 0x3c662ba85389e07))))) (q (q (q (q (w 0xf32473c56f11cd 0x275a794c291050e 0xdac76f49d780ce 0x13dc07c80ff1edb) (w 0xc4419d8945137e 0x21d618888749eff 0x2ae27cdc47f07fd 0x1b642ca4ab9898a)) (q (w 0x33a415b4f9d89d6 0xa0c19542b784d6 0x7241714ce9850a 0x249e313892685c7) (w 0x375a7d0c14d0a75 0x3fd468484750966 0x16642758c629baf 0xf8c1b286b889d7))) (q (q (w 0x1a8c3028e3f059a 0xd7e1af83b89c7f 0x1d921dcc63d15a5 0x14ea2d4c78d0b52) (w 0x2e0c29c4fd197ca 0x167c2ba83bc9707 0x353c2cd43bd8b32 0x1c042b086b68b33)) (q (w 0x2adc4738c629fef 0x1c422a43bd877a 0x3be61868ef898c7 0x3b7a605c43b1815) (w 0xb9c7274ffb862e 0xe741d18b489c9f 0x3ffe36d85de9ffb 0x2f6a103c279040d)))) (q (q (q (w 0xb7433150018b52 0x40162f286a0a007 0x401e03880670de1 0x117c208c6990821) (w 0x3e2a22fc525091e 0x402619d83390e86 0x3c327fec3931ff9 0xba4667500b8f06)) (q (w 0x10462088524999f 0x1c7a806c2291cbd 0x19165e386190c8a 0x1914179863f1d35) (w 0x16ce2d785b3051a 0x3372322cc0318a1 0x71c2c7471f82a6 0x176c16185d498a3))) (q (q (w 0x193e32786510866 0x28e268ec4751a39 0x3f1c3644a3987ce 0x403e253844c9f8f) (w 0x10b2808c4c30d8a 0x404e2268455007a 0x24b280ac4c30b15 0x24241a686b702b6)) (q (w 0x14ea0adc6a311c6 0x74c4ce50178876 0x406e0e9815aa033 0x3c0280ec15f068d) (w 0x9a780c30d0dbe 0x6545a940278226 0x16d614485b4832b 0x16325a9cf0f0d8d)))))) (q (q (q (q (q (w 0xdc41d4501ba036 0x24b41598af512ae 0x1e543bc86a30d92 0x1de636f88e686e3) (w 0x20f480c82850795 0x23ea41ec1d30726 0xe4c78b48fb83a2 0x301439389fc9e2f)) (q (w 0x126420749fd8b42 0x1bf4752402d805a 0x3622207c3ed0c0a 0x134007449981fe) (w 0x30160a983b28dfb 0x26ea503c4a3140d 0x13da4ddc50b0a1a 0x25126c4c9e90d02))) (q (q (w 0x407e52880ff002a 0x14c429586831ead 0x1bd43e386149eaf 0x48c09487f08c2b) (w 0x48c09486f08fe3 0xe541c586f4a043 0x15a42378562a047 0x91e21d82468ac7)) (q (w 0x20b221dd01d001d 0x71440f456980fa 0x17762ee8820a04b 0x2172813c8f91055) (w 0x20aa814c85b0166 0x724424502b8ad2 0x155c356502d8fee 0x7847fc46ad8a0e)))) (q (q (q (w 0x40be278846a9ff3 0x120c4ab50318802 0xf341e386bf054e 0x41a35fcb8717fe) (w 0x1adc35d8107869a 0x10ac7eb8f8a970f 0x3d9e3438f6697ff 0x378a7ebc16f078d)) (q (w 0x37842c6858f0aaa 0xce47c5833a9bc7 0x27441f58212a067 0x2a8c3a981ad0dee) (w 0x395c46f850b0c86 0x107456a88e3073a 0x185c1f8844c8427 0xfae3ca8a95094a))) (q (q (w 0x6b44e884831ab9 0x12947a486f0835b 0x142c286895707d6 0x1f3c49685310a56) (w 0xfae3a987550e9e 0x238c1f8c2b31259 0x35360f08d4c95ab 0x3a725f7c57b17dd)) (q (w 0x15bc7d84d5d8afe 0x173e21c85ce9d3b 0x2ffa6acc1551ab1 0x5445b34bff808e) (w 0xdfe36f837e9e93 0x3bba28cc3ed0a31 0x1b5453d4eef81f2 0x320e66c8c8294f7))))) (q (q (q (q (w 0x201a575c10515d5 0xaec05f48078206 0x21e206bc0df01ae 0x99a06fc81d0206) (w 0x7ac65f42bb8612 0x15244a748798dbe 0x27827d8c1eb10f2 0x1e14344498b9316)) (q (w 0x2f343ee8fc68f0b 0x26a414689be979b 0x1a8c7fb503586e6 0x22423d8c7630f62) (w 0x3fde44e885790ae 0x162c55182b314e1 0x370a538c8e3125a 0x5b479581eb0166))) (q (q (w 0xd3c1a683389b87 0x24a62ed89289e57 0x2ad2196c1110659 0x22da55ac57b188e) (w 0x24b2623c0b30d2a 0xdbc1e644a5894a 0x27c08a818ca06f 0x40ee34a8838a073)) (q (w 0xacc2e4503d9056 0x3e6c228503f8556 0x15dc62c4f9b88a6 0x31662bd88508aef) (w 0x342a820c1031d49 0x17046a9498d931a 0x35a604d8d68a087 0x1bea822c21704dd)))) (q (q (q (w 0x26d45ad504783f6 0x22340a58a08a093 0x412e69a8c329413 0x146c28385090bd9) (w 0x55c68645ed8a3e 0x23f61d288fc9a1b 0x1b22826d01f1aa9 0x41341428b5106a6)) (q (w 0x25345ca883d025e 0x74c80c839316c6 0x31fa1a9c39311c6 0x122458f483d99da) (w 0x2d461f6851f1d4a 0x41362ab855f177d 0x3f62018c5eb0061 0x3f0c0bf4fd98482))) (q (q (w 0x2cc45224fc382f2 0xa7c24e8634948b 0x184c73389a8853f 0x269e0f389a6893b) (w 0x2de276bc6111dad 0x12f422a504f8386 0x105c4e544bd87d2 0x103620685249397)) (q (w 0x2c9a577caef194d 0x173c6844b278136 0x11cc30b8e7ca0a3 0x1a8c5c350538f9e) (w 0x1b7c0f2894e970f 0x37060968dc0a0ab 0x72a2c8c6bf0b21 0x120c35b46bf8662))))))) (q (q (q (q (q (q (w 0x1afa82bc55d0b16 0x71c488812d1b4e 0xc3427e80888d7f 0x411604d90448113) (w 0x14f282cc60d2005 0x21ca513ca27082a 0x416e2f68873825e 0x1ae2720c0771c81)) (q (w 0x2c4e267860b1626 0x1974330828716d5 0x15e25c805696d7 0x37842c782851e11) (w 0x30dc5dd897d174a 0xe640e683cb0fc6 0x283e2428a0e8973 0x11ea784c12518a5))) (q (q (w 0xd726b8cce51ae2 0xc5e3558317073a 0x303a1aecf671741 0x22d2607c82b0ab6) (w 0x417634a8f6780fa 0xf322b8cf830ae1 0x3734291505f83a6 0x405c007506191d6)) (q (w 0xb5616a8a86a0c7 0x1032832c60513a9 0x55c80b440d8ade 0x3fee18c8ffaa0cf) (w 0x41a641485f51069 0x325c046c08d1925 0x325e2e089e69927 0x2f72802c6dd2009)))) (q (q (q (w 0xa4412d8f9900ea 0x3a147cf8e711b3a 0x41ae47c88389ce3 0x39c611481fd1ce1) (w 0x217442a8d9310b5 0x19ec070867290ab 0x19ce607858c81c3 0x23d44a2817104b5)) (q (w 0x3e9c1ce8125025e 0x11ea114c229138a 0x415c2914c0f99ee 0x33de351903511c6) (w 0x2cb2626c3a31899 0x2e5415a4fa7a03e 0x1a5405988b8856b 0x2e4e1b58b92a0db))) (q (q (w 0x29027bfc1fd1efd 0xcec19c8f2b0556 0x41be2438c4a9e57 0x154435a8fad0a49) (w 0x7c2d68c4a9f5b 0x312e4a28a1d0a3e 0x31d2116c22d1c01 0x98a63acd7d0866)) (q (w 0xc44480833b0556 0x3806472884e84c7 0x37724a5c56f1295 0x3784251803d0d7e) (w 0xcc42988da70b1e 0x2a9a198ca5b02fa 0x347c562800f1afa 0x394a251c1591a1a))))) (q (q (q (q (w 0x17f423546bf862a 0x103471480230866 0x17f620484ef0ade 0x18d26eec5e91fb1) (w 0x32f48228b271ad2 0x1b7c01583090bf2 0xe146534b2789f2 0x5f44d4881c9ad3)) (q (w 0x7042c9849f0c06 0x28041b28d6915da 0x3442f0805f0042 0x14cc23d8c33080a) (w 0x2c9c27c85790aea 0x1c140ac812106b6 0x18d2010c02b0dbe 0x178457744058936))) (q (q (w 0x1b7c1eb8cbd0cee 0x10cc61943d789f2 0x194c33c449b8bc2 0x2a2a1b1c4f906c6) (w 0x12fa2c9c6531312 0x203a25fc42f0af2 0x3dc0bc881d143a 0x11742a8856b006a)) (q (w 0x2a342ca812108b2 0x12fc23d85751e32 0x180c313829f0536 0x2e41b185930cee) (w 0x7b41e9835b075e 0xb2c50081c103d6 0xac36f8c430012 0x2e659384f90936)))) (q (q (q (w 0xf3c14e85930ced 0x13e436f835b075e 0xf3e17d8ca68597 0xf5e36f83d707c1) (w 0xa7420280211999 0xf5a010c02b0dbe 0x35a214ec2cb079e 0x280414e80210d36)) (q (w 0x2c9c27c849b0056 0x17ac05c40218dbe 0xebc1658a8106c6 0x126c36f80210756) (w 0x3c9c410402189f2 0xa7603e882a8173 0x1612165c0212055 0xd8e74e856f20aa))) (q (q (w 0x1b7c23a84770596 0x178468542cb8042 0x38a429284410046 0x2427c847b0ad6) (w 0x10c460c43cf8812 0xf4e1e98cba87af 0x18b409689d110a1 0x11064e888c6880b)) (q (w 0x110420289d11039 0x18d414d803501ee 0x2b9422e8603053e 0x5ac1e986790cee) (w 0x33340f281ed0aa2 0x31c425b88790b3a 0xac00484f90dbe 0x10241e783d7164e)))))) (q (q (q (q (q (w 0x4b42ff817c806b 0x200402f881f02d7 0x118c04c8e0f105a 0x10241e78035012a) (w 0x167a01ac4f90dbe 0x1bca04ac59d0a92 0xd4815429f8206 0x8641a80210596)) (q (w 0x5ac4e886031e01 0x118c02f8839103e 0x253c2a884f90056 0x271c41840358dbe) (w 0x1f241a68a6f1042 0x238c496890915aa 0x2bb4411416b8d46 0x17e441c816b0597))) (q (q (w 0xd41f284071316 0x31bc2a884bb096a 0x1b7c015894f0b3a 0x208201ac4a109f2) (w 0x3d1c3f2812d0fd2 0xd021e7c5f902d7 0x5aa026c04f009a 0x33321e9c58703da)) (q (w 0x13a425d8d270a42 0xf3c1e983090f4e 0x11ec27c86df0b0e 0x40ac23d803503da) (w 0xf3e0f58800806b 0xe1c35d836507b9 0x3f821e9c6a311c6 0xf4c40e8a091a1e)))) (q (q (q (w 0xcbc1e7894f0aa2 0x40ac01a86df0056 0x194c12082ba806b 0x3dcc31a82790536) (w 0xac18485f90f4e 0x5ac400429b8dbe 0x1a6414d80950b0e 0x3ec42b584ff08f2)) (q (w 0x40ac01a84f90dbe 0xd60108835105a 0x57c5478f1917c9 0x59e0b3893a82d7) (w 0x59e0b3816b001d 0xd214dc5751999 0x3eca01ac02102ce 0xc1449386270bc2))) (q (q (w 0x13e436f870504f2 0x40aa0b3ca9108ea 0x11d423b816706c6 0x20d436f8021006a) (w 0x141c5ea40219052 0x146c01ac51f141e 0x1aec379829103fa 0x1ab20b3c6a3143a)) (q (w 0x163482b8a71034a 0xa4435188e315ea 0xcaa0d2c55b13a2 0xaee1b989a9051a) (w 0x406c1b1c55b1789 0x71c19843cf9046 0xf3c41c4331825a 0xd8e1b1858c879f))))) (q (q (q (q (w 0x208c40089a71b8a 0x238c597890887a7 0x20a45b383d287af 0x101634e867287a7) (w 0x1aea203c1c106c5 0x371481c844194ee 0x5443518365080a 0xf641868dc4880b)) (q (w 0xcb410c835b06c6 0x101c2028151132e 0xf3c41c880107a6 0x20bc4118829106a) (w 0x86641186970042 0xcb618e8f650de5 0x7f41968fed154d 0x217c46488b3117e))) (q (q (w 0x154441e432d90e2 0x20a43498021065a 0x1a5410c8551106a 0x1b541ad86250d82) (w 0x28c0f8432d906a 0x29ec07084fd1fb2 0x189419685f9162e 0x20a4010835b1502)) (q (w 0xec41d588350daa 0x3861d78b09075e 0xcb64028e851029 0x1b5407089371401) (w 0x37845c44363906a 0xf3e62388c28757 0x30d21e9c871117d 0x389c360866d14e6)))) (q (q (q (w 0x5644cb84770a96 0xd147f4819d0242 0xf6c1828a811a8a 0x178436a86931a7a) (w 0x3fa40d781f0833b 0xf6c1868a81068a 0x6760ce86d518fe 0xd8a186c9350a35)) (q (w 0x20a40708021033a 0x17845fd419d906a 0xcb6196881686c7 0x20cc2438d9117cd) (w 0x1a1418a81030b62 0x7f458a87bd0656 0xf6e1b288311042 0x91479f8a5f0ba5))) (q (q (w 0x2c241ed85e10c96 0x23046f88c08848b 0x30240fe902887b7 0xf3c1ed869520ba) (w 0x10160ac834487b7 0x2c241b1832d07b6 0xd8e7de83d2865b 0x1b121edd05d1181)) (q (w 0x4846a9885d1632 0x18dc161834107b6 0x31fc20281c106c6 0x91419686031002) (w 0x38436a88290042 0x67458482fb06ca 0x3863498219106a 0x38240478f6303e1)))))))) (q (q (q (q (q (q (q (w 0x8ec69f8fa90322 0x3842fc8b1712de 0x674584837d05f6 0x20d436a88290042) (w 0x6762ae8e9081c3 0x7c63a687730751 0x1b6c328424591c6 0xcb607f8eac85f7)) (q (w 0x5fa1b1c36711dd 0x3d845fb43db8206 0x3e470a4405859e 0xdbc4134407864e) (w 0x11763408c6088b3 0x12d641580b3117d 0xd0c3ec80c50ba1 0x224a062c2410bce))) (q (q (w 0x31441244bf80fe 0x12067aa8480818b 0x3eb2274cf0308f5 0x7f4549877d01ee) (w 0x14864ff895689ff 0x20820b1c163202d 0x27cc6628549818a 0x164e18e89f28a97)) (q (w 0x21622ffc5051aad 0x17fe30285ff0efa 0x20a441089f10fc9 0x61c0a5800f0122) (w 0x3dc75e818d1936 0x20ac2c988230bfe 0x2094347854b018a 0x164c80288268b27)))) (q (q (q (w 0xfb40a745938a96 0x202c8028691101a 0x20ac282854b0b26 0x152c413414f8d1e) (w 0x228c6f888e88a97 0x1a844118801157e 0x152c36e90050d22 0x1a34347882b029e)) (q (w 0x1a3441880c5104a 0x117622e8326829f 0x152e4188cc5104d 0x152c5be90051051) (w 0x1a3c41888211056 0x1a340a786911046 0x223a0a7ca3d018a 0x152e44b889116fa))) (q (q (w 0x29522c9c1fd14e9 0x20d22c9c5930aa2 0xebc568414f829e 0x17fe5489062875f) (w 0x18962f284331bad 0x18b64148b7d1061 0x18d64538cc5115d 0x192e45a8cc51179)) (q (w 0x192c73a8b7d11ad 0x14ea31ac54b0c6a 0x192e412834712ca 0x209432581591001) (w 0x71c61388288c97 0x210c4e488508ce7 0x2da449588310ce6 0x29dc2c546738d16))))) (q (q (q (q (w 0x228445e867789ae 0x2094345868f0ce6 0x1a34495864b106a 0x1a5e34788448ce7) (w 0x1a3c31a810b1045 0x20d4495868b0a4e 0x19cc2a4868d0c96 0x189634786248217)) (q (w 0x18d64538d471095 0x2df447981c71085 0x21146a388a08ce7 0x48434786350ce6) (w 0x1524325862502ca 0x1a44411868d106a 0x41aa085c8250216 0x2a543ca45499c56))) (q (q (w 0x162c3a9855d0aaa 0xdac26b86a313fe 0x20e44168b1b06e6 0x20a42a4882b0d2a) (w 0x1a3441888350216 0x273c20a8dd68a93 0x1a3c2f288c1116a 0x7f45dc882a8c4b)) (q (w 0x1524312868f147a 0x208434688350216 0x2a846eb40c5818a 0x4840bb410b8bca) (w 0x31606289f282ef 0x20ba2a4c6051385 0x202a062c0c5029e 0x13e44c6414f8a96)))) (q (q (q (w 0x189631688208a97 0x18d64178ac90189 0x224a2efc5df0189 0x192e73a81031ac6) (w 0x25d2339d0271071 0x105c1f5469d9d76 0x28942ef46ad948e 0x10e42e946f3818a)) (q (w 0x1b3441c45d38c92 0x31606285df0f4f 0x18d4351868f0881 0x27cc37980c506de) (w 0x11060909032818b 0x20e42efc36f11e1 0x18141b446358166 0x50420f853086d3))) (q (q (w 0x1bce2aa858a8283 0x3b9a3ecc2a51c3d 0x1fc4f647e993f2 0x1a345da88c0900b) (w 0x201434588390ab6 0xdec416480593da 0x20e4062880520d2 0x2f0a402c9ed0d16)) (q (w 0x2016402883d8bce 0x22fa42ccac91069 0x35e44f6885900fe 0x12fc34880a71046) (w 0x1fe51e880513da 0x328c31b868b1e35 0x2b3a03fc07f0bce 0x26bc19488058086)))))) (q (q (q (q (q (w 0x217e18883931a02 0xcda43cc93f0189 0x20161888339100a 0xc94194813b1d11) (w 0x23a6188885f1a02 0x2a8469285cd040d 0x174411089ae840f 0x1a344118d09040e)) (q (w 0x20ba479c0c50bce 0x3a2a49ac5e71946 0x23cc36c89350c6e 0x31434886a10b9e) (w 0x6ea479c07f0bce 0x27400780f10592 0x28540c58ac5030e 0x2fb40e081530c6e))) (q (q (w 0x18dc49c83a51082 0x3147ff889f0d46 0x328c710868b13da 0x23cc2f3807f1002) (w 0xb261038d0881e3 0x1a343488ca301e2 0x1fe03f85e70b9e 0xda420785151aad)) (q (w 0x23cc41340f18c0a 0x2ed203fc07f107a 0x1a4441190650a2e 0x1a4441186050efa) (w 0x20bc42c807f1042 0x29e51e89ed014e 0xcf619c8ffb0679 0xdbc1b4c3111e25)))) (q (q (q (w 0x179e1b98f6c8a2b 0xdee059837b1071 0xf6242cc88f1122 0x23ce58d83651ea2) (w 0x684007804b0375 0x54c5628c051b72 0x267c411404b83be 0x61c1b280f70096)) (q (w 0x77c6ae815307b2 0x1a5a025c0c5103e 0x68642788431392 0x28dc4508c951341) (w 0x18145d78c2909ae 0x77c0c38ac5059a 0x3dc43b89f28377 0x41a40ef8153030e))) (q (q (w 0x58c4d1469790ca 0x61c0dd86971172 0x12c0d081df02a6 0x1fc1978d071576) (w 0x12e05380c51ffe 0x3120b1c1531689 0x1a34418804b11ca 0x23ca025c68b1072)) (q (w 0x216c45888b50fc2 0x230447288f28343 0x10540d089cf10ba 0x42c6eb82bd058e) (w 0x1a3c3488ca31046 0x31483488290bca 0x3ffc02580a700fe 0x19dc053404b8d1a))))) (q (q (q (q (w 0x1a3c51e88270096 0x20044138fff106a 0x181427f8b1a8097 0x1c6c35e854880ff) (w 0xe4c28a40a78c0a 0x6865708af28217 0x341a025c8790095 0x20e20ddc0c5065e)) (q (w 0x11aa025c68b0096 0x239442042bd89e6 0x10dc5708466858f 0x13ce173825e886f) (w 0x207a2a4c93f104d 0x24fc41c467791ca 0x224405988928d2f 0x2af41b28a9c8d7b))) (q (q (w 0x103e1f687bf081e 0xce419e860d143d 0x1c6e31e8700867b 0x95460386b11d99) (w 0x2104518889084ab 0x1efe1b3891e8d63 0x88448f82a30105 0x79455a485b8b72)) (q (w 0x22fc31a889490bb 0x3a2c44846359166 0x20e402580c50c96 0x331c432c9f30d16) (w 0x18d2479c63510f3 0x27cc02580c510ca 0x3fd43338c34926b 0x33ac12446678bca)))) (q (q (q (w 0x31419782fb12e2 0x3fd42f285d50586 0x2420984368587 0x1a84333850285f7) (w 0x3fd461a84b30142 0x1a3434782fb0492 0x9262f280c5065e 0x24ac29a857f02d1)) (q (w 0x30c4005847b126a 0x18dc25982c30492 0x3141978ff5186a 0x1a3c17d804b02da) (w 0x312124c5e50d1a 0x17944f9804b11e6 0x4cc2828bf485f7 0x31465188bf1166))) (q (q (w 0x3dd445944138096 0xeec4324437917e 0x140e2f284130c6e 0x7f466086830b61) (w 0x81c42a46678c0a 0x224483486550cce 0xcbc6c988b50a06 0x104c2188443063a)) (q (w 0x1a2c41c84370bca 0x27cc34684150866 0x2872103c0c50096 0x39d444990690c0a) (w 0x22c446081030ab6 0x10cc41c8437040e 0x27cc3478249082a 0x110c345804b018a))))))) (q (q (q (q (q (q (w 0x1fc41842498d1a 0x328a209c9f31042 0xc7483486550592 0x1a342f2844313e6) (w 0x160a164c24908ea 0x337c29a809b1702 0x47c17d892b0866 0x1a344f9831d0d1e)) (q (w 0xb24124847708ea 0xaf605082bc823f 0xaf43fb81cf1339 0x18d444a840106de) (w 0x28f412485e513e6 0xaf6062804b023e 0xaf4161868f040d 0x47c1248475117e))) (q (q (w 0x18dc7458894857b 0xaf42198b470586 0x92423a85e5018a 0x81c161411f823e) (w 0x2302103c24908ea 0x1a3410388b11686 0x28f4417844320d2 0x41a408f868d0826)) (q (w 0x47c0dd8a3d0886 0x341c34788788377 0xcbc08f882f0376 0x20b208fc5e5018a) (w 0x31402589f31a06 0xd5468441bb904e 0x6ec2198d070b9e 0x47c2f280c5065e)))) (q (q (q (w 0xcea08fc11f200a 0x6ee18883250bce 0x81e2ad81031931 0x30ba124cbb51061) (w 0x2df441542bd8206 0xb261b9874e8587 0x28f44f98a191055 0xbee08f868f0096)) (q (w 0xbea209cc5f103d 0x47c31242fb8d1a 0x1a3441e89f30096 0x23c4415411f93da) (w 0x209c1b7868f086f 0x20e44f9804b018a 0x12e17d811f0d16 0x5e403384992011))) (q (q (w 0x316099831102fa 0x88c3a78ba91b29 0x47e18881330676 0x1ae217dc7631f29) (w 0x47a10ac373042a 0x1d3a08fc31109ee 0x13dc4cf84779752 0x310441945038622)) (q (w 0x20e402585cf906a 0x212c2bd88c08bcb 0x18d634585e48c4b 0x12c419466786aa) (w 0x20f609089008ec7 0x1fbc0c882f50499 0x2fb44b681c103a2 0x646448832f0d62))))) (q (q (q (q (w 0xd1429c81b901b9 0x2cfc05084fd0616 0x7440e387ef1082 0x6445f6887b0382) (w 0x33b468f41919122 0x38ec54f41b982b2 0x2fb40e08d0d1452 0x202c05181b9056e)) (q (w 0x156c02585fb0322 0x224425f86911046 0x64437389208323 0x1a2c333889f112a) (w 0x248436888388323 0x310436741b99686 0x64483489210372 0x232c5a188da8373))) (q (q (w 0x41a4333804b0372 0x6e60c889210da2 0x3ac45da855d2001 0x22f215bc6a30b42) (w 0x12c0dc8add125a 0x64449086d10bea 0xada0c8c68d1062 0x10244a941b98c72)) (q (w 0x86e14b821a856f 0x1b0217ac57f1cc1 0x1dbc1bb44bf8c62 0x17ee31c8b8a8beb) (w 0x5ea318c15319a1 0x2422348c07101fe 0x24020d2c55b034a 0x10bc0b146b1874a)))) (q (q (q (w 0xf847da83dc82c7 0x1b3e2d6851e885f 0x1b46471852306e1 0x28ba373ce111769) (w 0x40c342868316da 0x18fc5dd866090ab 0x1d943e98fc690cb 0x15e47ce48798986)) (q (w 0x24861b78a5691e7 0xc9a0eec1dd1c39 0xf3415387b31ad6 0x1a1c10a4935878e) (w 0x44e089840c926f 0x19824a9c72f03b5 0x101a4b2c63f176e 0x27e41b583131762))) (q (q (w 0x1b545ce496d8d46 0x23ac2e0852a92df 0xa3455649718d96 0x31841418f5c9313) (w 0x262e1b68f29079a 0x255c3d884d720b1 0x283c26784548f63 0x1e14074852e931b)) (q (w 0x112c378903f1376 0x183c77a8c730892 0x18fc5db8cb912ca 0x1cc0348a950d46) (w 0x27543d486be8a5f 0x400c79b8b490eaa 0x283c77a84cf0c72 0x26a430787b10de2)))))) (q (q (w 0x2a54351852f0e02 0x1e7a297c07300d2 0xea43448f370c0a 0x3ba409c877701d2) (w 0x1d4c3a782770dee 0x2b54296844920b2 0x142c29588e31f82 0x1cc03486a30a5e)) (w 0x1d3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(16,8301904128510815764552),(19,990909026278645893),(21,139103321989303),(22,116561655931021),(23,120960574595205),(24,4888637661339185843954703119097992),(26,170161456459304728462840461282468753145876),(37,2040039),(38,104465886683271),(41,7600914342913118437519),(42,1139534415212847257),(43,126457260597391),(44,91819959591047),(46,896320791733518471),(49,508946894765039623),(62,8120885333),(63,7858875987482875699241),(65,1080991469421314214),(67,92918531629193),(68,72845197092181738700021895),(70,905311496703254663),(73,761188611106349190),(74,1153045214363517088),(83,7858979576872180686908),(86,9335065929424517562561),(89,16979255381),(90,1153027619626934417),(91,67103020796430335752716433),(92,1026913081265397780),(93,18135842856281024290144260),(94,136905372737737),(96,1013432526336262303),(98,252566064844266556144813867033),(104,8301958181607116439685),(107,515045321926098099812703469702),(111,9297969744653746610197),(112,9334921796638550655048),(114,1751951388109856789),(116,309519165185860993329194672137),(120,37783101282028116576337973),(125,1824004580007124998),(131,4021678473083544305710),(133,562985691240636457),(137,1013427027905290373),(139,810731505945059460),(140,954863736451145863),(141,60480052248614),(143,309511306651407560689439809561),(156,1787976884513071108),(159,47833118335007),(160,47833655205895),(161,722987209224346665920328048644),(167,564564738362135384879714967593),(173,68725651275828),(174,123709487833235),(176,486445391383535689),(177,968387732828315801),(179,309518863138878036757067407380),(181,8302003219252859297939),(187,680061137596874760),(192,9335065929424383320257),(200,9187433422340619829312),(201,463926292661289037),(202,968376734893375635),(206,37783027504065619404734508),(207,2072790),(208,1044962121103253639),(210,68725986992159),(212,722987208043732520057752944644),(214,68724644716614),(220,37783101291044113534861384),(221,309501634506904309066553769988),(222,8191075032088595030158),(229,31133160660864922755940356),(234,436884902009708561),(236,1085495069048692902),(238,5866753748655930482821),(248,19345137664825822487609374),(255,83568588398613),(259,37782658542155949037494297),(261,100615381196903),(262,77379997225459182223335584),(263,123709488226505),(265,37783027504060120504393772),(266,563017027187785773),(268,7121267437711665987636),(269,8560320682279919001733),(276,463901001746030617),(278,30240126918663),(279,495452590638030895),(284,727939572700668332718904606729),(290,37781293307437064820981790),(291,1044962121572868231),(292,125352715100252),(298,123627312153226566145671193),(299,68723839295520),(305,255033179546553311831286497284),(317,1153060607929073883),(329,1819522976518250549),(333,77380144799410672321093833),(334,14228070487),(335,414377898519330841),(342,454899300049461268),(346,4058562949632722518030),(347,574473699359210129509103747205),(348,77379554458557169306640404),(349,68723033874452),(350,4612172460519162552345),(352,113260906135695),(353,7821874390950945824793),(354,1139516821416157327),(355,864777998262861879),(356,14610384289870383587374),(357,8892344059559316553780),(359,35737282355232),(360,76473450434700800018735264),(362,7584145478),(365,1157557610485874752),(367,136905372795105),(369,292768063391260689),(377,7583948862),(378,990912328974688415),(380,106115355779217),(381,30226466282644251840389124),(382,72845455265533977341075592),(390,60479314239508),(391,8855301951524280041616),(395,32989308706842),(397,67074571862063),(406,27203708975707365537128454),(408,4612122915424830742553),(414,309519165370229344977742381060),(415,614090803631809044744690851911),(425,53330676473881),(426,136905372737705),(427,4169459600602197123105),(429,106115691372716),(430,391853303446970375),(431,860291444891828382),(432,139101106503744),(433,382841706414252057),(436,2398355985748178935849),(440,37782252628212985899696158),(442,563005485335814217),(444,68725651497020),(445,436896998315597879),(447,8892344059559182336159),(448,139101174472756),(450,138551150149807),(469,37480279495288053075394592),(470,106115691282591),(471,127006546518191),(473,869282149525799048),(474,824253300950163606),(475,1040432130981879958),(476,309519166071345247860969291820),(478,9445818456958974992544),(484,62129655119919),(487,139103657705574),(488,562985690569449504),(489,139103255052384),(491,869291495844192348),(493,382835107532316680),(501,2535571097681963826411982419247148),(504,8389124143),(506,1044962114592628775),(514,1819489987142688800),(515,247606143699950350403966803974),(518,1013427027905249413),(519,6678284366765464657993),(520,8117526771316441645188),(521,88514981249040),(535,9445872508949119877280),(539,954796110042800153),(541,968374536339767428),(544,88861619117782906542817286),(546,1035914784103252023),(547,126457259679829),(555,27203708975695270909239300),(556,105561505374261),(557,212947751867141371484684099604),(558,4612172442925298786324),(559,8117526774061730963588),(569,224306412503116),(571,143617669242685874627529613333),(576,564561110920539711144528068662),(586,68726255427661),(588,1769943792292634630),(589,8892371093253386739845),(590,68726255534125),(593,968384433085481113),(594,8389271631),(596,569507430690105025280703774853),(597,67077793480751),(599,1139516821416157343),(602,1139533865390080096),(604,6510092319),(606,563005483926495240),(607,77380587588822434754035884),(624,6815166954715201037145109479039009),(627,2072676),(628,1040455223612203212),(629,633898146196781231554717909152),(633,508929300297293832),(635,562979093835259945),(639,64379912066941720128299049),(641,309503145848709327832360493081),(648,14351972260597132320786),(650,4611978786491718869033),(652,454914145604149284),(656,36876406867773700704780332),(657,3320765255824324354092),(673,508963389319077961),(676,12885925943),(677,633898146455049152787792527496),(689,1567320846489067604),(691,12839492372788973043793),(692,14362288213),(696,215426956307235119628820848644),(699,9445746396066267529375),(702,563003285440184340),(712,309514329667076999896604573728),(713,7858875980883054469161),(716,77379554490082913703403580),(721,213861857525859),(723,508960090381033489),(724,1472739207469973580),(729,2515293644070521399464072967602234),(730,486444289657118765),(743,16108011645),(745,8892375605649576943782),(747,8781695141207319584934),(748,127004733792278),(750,128108608659496),(751,4612068860133533720601),(754,16913473776),(755,309503447969474753250602401796),(758,3394583758416736583686),(759,140754200338633),(762,14905527693099577851948),(765,62129319632927),(766,41210936212205936385465825583246409861),(767,1040449723704688772),(775,119687825511375798970826793),(778,37480832969673354212917292),(782,15053106167432971141196),(786,8412728730129971986462),(790,8412616064269830922265),(792,968380033428299924),(794,2040048),(797,508963389319012425),(802,463924641380319239),(805,64684615462110250754547737),(807,8855513641600037798089),(813,22542538678277),(818,247613700187344257582085865478),(819,16711950505),(821,711647910324084761),(824,77380587593335931865243849),(825,14363033724),(827,10604224567),(840,328791911534084101),(843,16911966263),(846,138847336004556071919163742092154506379268),(850,4612240023311276949550),(854,1393962651314624340517837726606550369967652908),(856,30240126787606),(857,34155106153410185635667988),(862,1139528367697559616),(863,549493036447866899),(871,4021845122214286106644),(872,37782252628212985899614238),(883,309519165702423879936184533068),(885,213856219611140),(886,14351814601070975533060),(887,216055242866692),(888,218254266122244),(889,68725987041360),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(894,83022926913668),(896,37783101318059662709833774),(897,3318025),(898,106115154411670),(899,26391030702085),(900,9445746381770133381279),(901,4501496501875354517541),(902,3318029),(903,3186959),(905,140754200436905),(906,3318031),(907,26297235877333742808776708),(908,37782953708079925550268453),(909,37783101327077308130345006),(910,3350805),(911,7933005262641651941521),(913,56630687998025),(915,3800484196624749502471),(916,508962287391113247),(917,3318043),(918,67074370428967),(921,3318049),(922,3350817),(924,3219749),(925,3252517),(927,3350821),(928,3186983),(930,3252519),(932,3350823),(933,279805279438555332391464910852),(934,216057927548972),(935,217707194990636),(936,62129655373872),(937,222105241501740),(938,224854020571180),(942,67076719501344),(944,3350833),(945,2039910),(946,216060075294796),(947,220458121805900),(950,1085493418036633764),(952,3350845),(954,139103322218702),(956,8892344070555909496992),(957,3350847),(958,486444288650321940),(960,532539),(961,3252549),(962,302088200883787143912926838834),(963,3318085),(965,3187015),(967,3252551),(968,3318087),(970,222657145061452),(971,14942268070955837972498),(972,217709342736460),(973,14647120165776485146642),(974,27204004159657838140555282),(975,218259904036963),(976,9335119980315754881183),(978,3318097),(979,141303956250748),(980,224307217989731),(981,222108194734179),(982,309515537338333352333466976260),(983,37936372719621),(985,292763115857379348),(987,9445746393866841956512),(988,3318109),(990,454900949786730537),(991,2068966730215651793863039443591174),(992,8892371098750474723463),(993,959377234770149510),(994,138542827675701),(996,563017029805056045),(1000,18135842856281025699545094),(1003,8892362091551219982469),(1004,16949705685048860366105256507327447079),(1007,62129655259183),(1008,47832447229983),(1009,35738154696735),(1012,2535603291982183741980529763196974),(1013,968374535534575763),(1016,19647369056666439204921348),(1026,212951378718396210411173249045),(1027,633901772789227628772026916889),(1054,83017289097269),(1065,1139528367697477686),(1066,454917993894682649),(1067,963886881375723584),(1068,64080448001949290688151607),(1069,594281345077177175467853406214),(1070,9445746393866707673247),(1071,212951378829076674853833261080),(1072,1139528366354800704),(1073,1153060607929049247),(1074,7583957039),(1075,7121262956101197283358),(1076,37480722248663321169739820),(1077,722987208486467894123423760388),(1078,508967237811183693),(1079,562985691710398512),(1080,139103254085719),(1081,328793011045695495),(1082,562985691240636452),(1083,3726625148993387438100),(1084,302091223272154686376341241929),(1135,56630687973449),(1136,56630687973455),(1137,1024062),(1138,8389058591),(1139,9445818456958840709280),(1140,1744497695367796120408100035559442),(1141,679998),(1142,905307647540011142),(1143,382838957635182617),(1144,382838957366747161),(1145,9187564039927376830671),(1146,17531453764973553806098438),(1147,67077793439806),(1148,16980295765),(1149,436889297707253777),(1150,3691241494),(1151,5838888982),(1152,34088551882774),(1153,959350843269857414),(1154,50583374045204),(1155,99516071190662),(1156,8389361724),(1157,87421443301508),(1158,1783487578738401321),(1159,1013428127551529110),(1160,47833453682713),(1161,9297884160865784561694),(1162,1013397337601654920),(1163,60480052568134),(1164,33854018585810625662386222),(1165,869283249036984350),(1166,5645379301272462032926),(1167,30829748429675369062522886),(1168,563000535318700052),(1169,30225285519868054475153412),(1170,454910297179234340),(1171,77380144830927622167199917),(1172,1040457422434017446),(1173,127008023060630),(1174,1024110),(1175,8389255183),(1176,1783494178157273166),(1177,123709487833241),(1178,222852783929048800919285923860),(1179,563017029201076269),(1180,8389509182),(1181,8302003219252859027591),(1182,8187813943),(1183,8389140535),(1184,140754200436937),(1185,67077792981023),(1186,30240126828564),(1187,30240126607365),(1188,30239925592079),(1189,1013427027905683604),(1190,35737819283488),(1191,9445818456959310438560),(1192,901171),(1193,14462679734539102961680),(1194,68723436593188),(1195,3320765255823988736044),(1196,968384434159108228),(1197,12282150975),(1198,824246703007793284),(1199,1819516376227201068),(1200,463918595274170393),(1201,454903698095767557),(1202,67077793251375),(1203,7584145470),(1204,1044947826982305928),(1205,9445872508950931939516),(1206,37783101092859337825787910),(1207,1139543211641413805),(1208,56630687809575),(1209,9297843613625530097688),(1210,252556090025577527100190015492),(1211,7822144650911939199040),(1212,77380587354569826074599492),(1213,1013428126947205273),(1214,745534),(1215,507955),(1216,57429880105953286979477646),(1217,46733808001044),(1218,860291444891771038),(1219,1153027620096696465),(1220,508963385963290661),(1221,562985691106353184),(1222,4612235519709502054408),(1223,1044962120431878206),(1224,67623522172948),(1225,5838921759),(1226,4021822604766240997454),(1227,100615582834820),(1228,8892235973167320187016),(1229,454896551270359060),(1230,35738154885152),(1231,32989040254996),(1232,959350843269759108),(1233,117108257235078),(1234,7416311777694326096017),(1235,905329638242435217),(1236,8389492796),(1237,68725651284021),(1238,35737819299878),(1239,35737819324454),(1240,45633759518740),(1241,47833118335001),(1242,292763115857453076),(1243,35737349390367),(1244,62129655373895),(1246,62128917176352),(1247,32989040255012),(1248,30226466255621554296102916),(1250,34088551882790),(1251,463926291520200745),(1253,436896997912944648),(1254,454892702644117542),(1256,8389492828),(1257,54431530385428),(1259,328793011515498503),(1260,8412616123095850721344),(1261,9445602264932790042685),(1262,8855464076159572877366),(1263,633898146676441616215547707565),(1264,633901471333153050184327495884),(1265,360328107062009881),(1266,4169401049959085973529),(1267,47833453879321),(1268,563017031214440493),(1269,3579060203602160377881),(1270,2039892),(1271,62128916733969),(1273,2039860),(1274,67626139820052),(1275,4612100396326712680473),(1276,563017031214342189),(1277,563003285440045109),(1278,2089338270595290063989420543066116),(1281,454910296508121096),(1282,328801260268757017),(1283,56630687965263),(1285,8486470657789723353222),(1286,8412616117598292582454),(1287,68727664648261),(1288,1013429777355866313),(1289,328789163828887577),(1291,382836208453320729),(1293,4538191810746502094868),(1294,563009333223923732),(1296,8523296573793340145704),(1297,3136216737647807332357),(1298,141303956250688),(1299,67103315764159089451073609),(1301,6678284360167790911561),(1302,382843355278901268),(1303,382835108740366361),(1305,968327249822752793),(1306,463924642991120452),(1308,436895898602676297),(1309,562985691240636436),(1310,2039932),(1311,414379000178581529),(1312,4575080794195117850661),(1313,1044962119425245271),(1314,123315045795670693455175712),(1315,4501510013223724130348),(1316,30240126844950),(1317,1080950779504222263),(1318,328785314934104086),(1319,563017031214735452),(1320,238708374114467845),(1321,3726571094802340061209),(1322,4612140932571314167849),(1323,563000534983155732),(1324,3726571094801937383449),(1325,68725987041312),(1326,131945757810729),(1328,4575080795294830805029),(1329,109413689081988),(1330,8302025743298779676831),(1331,67625669918740),(1332,292764215905927199),(1333,1153060607929049303),(1334,563017030140862524),(1335,33854018585804027250196524),(1339,116556621946973),(1340,8187813919),(1342,56630687899670),(1343,4058747614811174461495),(1345,508946894765105169),(1346,819711761392771113),(1347,8188207207),(1348,30829748465705265861550086),(1350,123709756727494),(1351,118210789040275),(1354,62128246087753),(1355,3800470672084522532871),(1356,60480052568102),(1357,13356163207),(1360,131957435981998),(1361,4095641104608263618604),(1362,56630687899686),(1364,968391028141875336),(1365,508963389520404553),(1366,62129655570480),(1367,62129319714871),(1368,9445872500153832251552),(1369,9445818439364976574623),(1370,9445746393866707402911),(1371,9445818456958974943392),(1372,37480869804610860333277257),(1373,1564797),(1374,563012082606833700),(1376,12282282007),(1377,824215363436339273),(1378,87971199107205),(1379,117111142457365),(1381,508946894630821896),(1382,508946894631018513),(1383,1744497694461101755688331256176646),(1385,37782363340203724858834988),(1386,1024047),(1387,109412614987874),(1388,1787975784867209222),(1389,103366240837765),(1390,1080990368634101844),(1391,463918595878494230),(1393,495452588758982663),(1395,50583239294995),(1396,436889300593090577),(1397,382851053202612229),(1400,454917444675936324),(1402,499771),(1403,14647106647829904506884),(1404,50583239565331),(1405,508966136420106257),(1406,56631627399206),(1407,463926292795432998),(1408,8389140511),(1409,15089995133836673368108),(1410,8892371098750475092104),(1411,9445746381770133438623),(1413,67077591801911),(1414,8892371098750474584199),(1415,9298185943824139460677),(1416,1787976885721022468),(1417,37783433377460240830177313),(1418,454896551270432809),(1421,4612194980714644938793),(1422,37782916774043436552929324),(1423,3136320334185749331972),(1424,508960089106317320),(1425,319778115947659271),(1426,508960090381459488),(1428,382843355748802580),(1429,31131979875570177766735876),(1430,1787959290313760772),(1432,1837530776884428881),(1433,1837537375027994656),(1434,85232664893616318113366034),(1435,499953440211329074),(1436,7382483003),(1437,901211),(1438,1837530777756901457),(1440,2515258979331090100191407926362156),(1441,563012082607071317),(1443,1071984270166909129),(1445,56631627014151),(1446,3691241497),(1447,118210453299254),(1448,269901457077455982749745725444),(1449,549499634591744047),(1450,7121280982050014674960),(1451,463901001746030623),(1452,25993897505195122300600324),(1453,37480722248671019093557292),(1454,490942942623146004),(1455,50583642480660),(1456,47832917008403),(1457,34088551653395),(1458,507963),(1460,118210453495967),(1461,279807697290302658488111005712),(1463,53332421550148),(1464,53332421550112),(1465,1139534415615606988),(1466,4161134631),(1467,4501460462632102674469),(1468,14647097623035846582297),(1469,25692551701197325070286852),(1470,3726625148993387438105),(1471,508960089911697440),(1473,122060220391556),(1474,3099287203109908037636),(1475,4612100384781706362926),(1477,7382425631),(1478,1004420928229703839),(1479,122609976574111),(1480,4169419068205819101221),(1481,68725651234869),(1482,3691388975),(1483,563012082607079492),(1484,118210990497894),(1485,15089684372816524361732),(1487,3726625152843020312601),(1488,391843407506776071),(1489,1567320846489067599),(1490,483359),(1491,53331616145440),(1492,982941922646356913473246666773),(1493,118210855485512),(1494,279253417023758361),(1496,68727060865084),(1497,9298185950420471021628),(1498,68727060865116),(1499,8187682863),(1501,401455),(1502,302086689357514680561196957728),(1503,33853465129440271045066768),(1504,33853243727977340482420752),(1507,37480832969667857997201452),(1508,240186060173064955812898922521),(1509,222855504012178968679329153063),(1510,1837530227464061004),(1511,77378373745322217581052063),(1512,1015860),(1513,100616455241779),(1514,33853944789827131569438764),(1515,968378385771577503),(1516,4132530087506586288132),(1517,98531513046213137300832328),(1518,33852284393686771224117264),(1519,2028451434957481429006789376000004),(1520,127008492937417),(1521,563012082338537545),(1522,981902929958609095),(1524,210467337800197694562903515161),(1525,252558206272996199300352745478),(1526,68725986992160),(1527,123709488029855),(1528,167681563672652),(1529,68726725288027),(1532,1044962119425335471),(1534,901253294632539205489865859109),(1535,30830486416546752706707495),(1536,2662705),(1537,56631425687559),(1538,968380033428299912),(1539,382828510462550021),(1540,59380540940324),(1541,127008022913159),(1542,118210990366855),(1543,68010194902612205722927263),(1544,18610672678221916912980718385530798089),(1545,3320765255824458498092),(1546,563005484866117705),(1547,1819488887765319724),(1549,59380540940356),(1550,55531578957860),(1551,787366741281572059507386073118),(1552,8560329699926614810760),(1553,8892371093253386739848),(1554,436895898267099168),(1555,62128917127200),(1556,563012082606932016),(1557,1080917241782345753),(1558,131954817900576),(1559,563009333559468052),(1560,70126110207819738898301060),(1562,70126110207823587592184006),(1563,7382507551),(1564,62129319714847),(1565,7674750867053080666247),(1566,923348437818286213),(1567,68727060881470),(1568,8389533799),(1569,9445746393866908999839),(1570,131957436063918),(1572,13466573575556983988228),(1573,20771459291821579207615637477575196692),(1574,56628540227631),(1575,463906499438460975),(1576,53331682910233),(1577,2089231806845254059076751080964100),(1578,56631426162767),(1579,463924644199129120),(1580,9298172445675748294686),(1581,9445746396066402181280),(1582,88255311515560969450618884),(1584,563017030878896181),(1585,360328106927661061),(1586,33853944789819433645621292),(1587,100612898086999),(1588,53331213426705),(1589,53331213099025),(1590,623996742056098352915289735328),(1593,563012083211083824),(1594,69823399119555766512722052),(1595,490917101146767368),(1596,626470506219336877185846263984),(1597,1002760449472315026431040233493),(1598,9445872482560639352992),(1599,1139543209829392544),(1600,968374535937269908),(1601,69521167628600769326006420),(1602,8486515702033475092617),(1603,122060220588185),(1604,815239503753126021),(1605,968374535467376775),(1606,7584145459),(1607,309521886228226357071651987509),(1608,1035946125218201734),(1609,7416311780993062330500),(1611,4095641102957586735129),(1612,454914145604149268),(1613,87971199090823),(1614,436871705521192977),(1615,100616857968790),(1616,824227458198462537),(1618,2072628),(1620,8188207183),(1621,1842020078028251140),(1622,27204041026120539168776196),(1623,495443793135919174),(1624,118210788761747),(1625,161084493905996),(1626,175654130839355399),(1627,508946894630887441),(1628,67077793103919),(1631,9445818456959444656288),(1632,391858252256043033),(1633,35737819299862),(1636,436884899660742676),(1637,292764215570333727),(1638,9445818456959444811977),(1639,62126769299473),(1641,77380587498685011130130452),(1642,139104932995273),(1643,14647165178680061501444),(1644,14430101654),(1645,1013416029299327124),(1646,7416307274094698725521),(1648,136904768757953),(1649,30240126787609),(1650,123709756727431),(1651,436884901674221599),(1652,29140346839060),(1654,10805321820),(1655,53332488216601),(1656,968380035039068307),(1657,35738154688537),(1658,1031445275242733716),(1659,4612122917074501034037),(1660,1139534415481462938),(1661,35738154885168),(1662,7674750867053080682629),(1663,9445746397715199697049),(1664,35737819324438),(1665,391848905400557593),(1666,508967236401635369),(1668,1080991469421576390),(1669,8892375602350102446216),(1671,905324141154082951),(1672,130299711848496),(1673,382836208453361669),(1674,9335137994716412084412),(1675,1463717709329129476),(1676,1008928926910234782),(1677,3136275284443231625238),(1678,123160269267102),(1680,4612122903329531928601),(1681,47832447107094),(1682,131957436039345),(1684,88859848212345678522023942),(1685,4612235519709502054470),(1686,2072696),(1687,711647912471830561),(1688,1842018980395655174),(1689,454893802491289620),(1690,123709689569481),(1691,47832917008409),(1692,53331213148177),(1693,47834258989081),(1694,9445602263833748168857),(1696,1764713253186938012756388855562244),(1697,563000534513369133),(1699,508960089106014233),(1700,47833118138390),(1701,2069028632356399463574783756935207),(1702,1013410532143865992),(1703,14832083004),(1704,292756517445337105),(1705,7382687766),(1706,19647295310230786880356356),(1708,968374535937269895),(1709,391835709717291015),(1711,9445746381771072995481),(1712,9961593115210722435078),(1714,328785314934104084),(1715,391851652703002645),(1718,131957302001805),(1719,14905478154053499658272),(1720,123709488201863),(1721,67625804152854),(1722,53332153065504),(1723,14026547232),(1724,563012082606809141),(1725,8389533775),(1726,1040449724912705683),(1727,9445818460808271995045),(1728,9335137996365679403184),(1729,1837521980522930254),(1730,633901768398830479986183807017),(1731,463926290647785513),(1732,4612194960922965811241),(1733,7382458423),(1734,328789163828887559),(1735,454892702778163205),(1736,463893304023654407),(1737,47834460512281),(1738,3210062261837581459476),(1739,463918595274121235),(1740,14905230449475850674213),(1741,2271751207637107473949635981131780),(1742,33539064520742),(1743,50033617788953),(1744,495452590638293065),(1745,391843405828882440),(1746,10846928735012546469897),(1747,5838675987),(1748,116560313360519),(1749,584377824689800799288105926788),(1750,328780366661976081),(1751,508962288800735305),(1752,88520954478622),(1753,328798508603834385),(1754,391858250309730311),(1755,508967235126427693),(1756,968373436425642131),(1757,47832447107097),(1758,1013416029299310728),(1759,2064446),(1760,54431664300057),(1761,58336611337101117540180023),(1762,86871083065377),(1763,238718270792957957),(1764,53332421533776),(1765,62127776063527),(1766,7583981647),(1767,37480242588286357860892692),(1768,1157564208629153856),(1769,688320656035437137980463185938),(1770,122060220211335),(1772,1040455223679312073),(1773,60478978252825),(1774,8523301091694068703368),(1775,123709689569425),(1776,6510190624),(1777,37782510860102123085201440),(1778,34088887427092),(1779,30829305680793252013326340),(1780,1071983720276877513),(1781,83569393803297),(1782,716156463458975889),(1783,47834258989063),(1785,27203967239144242988359686),(1786,72846340956972236735357093),(1787,483383),(1788,21762140573662811898560516),(1789,30224768984008543076139012),(1790,17531416839961858464342022),(1791,508967237542551600),(1792,1080950780377038903),(1793,56628540252207),(1794,122060220588179),(1795,454892702778335252),(1797,563003284903239712),(1798,116551789518869),(1800,3542193746401240399948),(1801,3542193743102302847003),(1803,633897844408075202315341512864),(1804,37782363340203725060235317),(1805,47834259382345),(1807,2069055869756940962659333069717544),(1809,508967237945114662),(1810,217714912608302),(1811,990909029500002437),(1812,8117526773515532419205),(1814,391847256133115929),(1815,3726656680787848798228),(1816,963883583378350217),(1817,81917307691044),(1818,454892702644117512),(1819,1842034374364053553),(1820,118209782268057),(1821,87971199082632),(1822,463904850171043881),(1823,77378373619193386508279909),(1824,328779816906178577),(1825,382835107062530056),(1826,1044962112981942327),(1827,463918594066292761),(1828,8301994206003068993669),(1829,959354691828908165),(1830,120410952949910),(1831,508929300431577105),(1832,3800421132487614603289),(1834,14647264289761727758386),(1835,5838921747),(1836,968374535937269896),(1837,35737349382169),(1838,97311141625911),(1839,4161200166),(1841,855784545655709849),(1842,3394583752918373408805),(1843,55531914371117),(1844,7932820615056929751176),(1845,1842007985816510510),(1846,240188478282967622498522669102),(1847,56630687899710),(1848,277329702366310821784260517913),(1849,31131795439656287464644612),(1850,4612122914324849532953),(1851,3800484189480675614761),(1852,436884902143983641),(1853,122105234316143551899140102),(1854,68726725238869),(1855,328789163828871193),(1856,1035941177416278183),(1857,19647000139804861551255560),(1859,4612194981816908029993),(1861,7382507575),(1862,463906499438485545),(1863,162179173105668),(1865,60480052453449),(1866,62128917282889),(1867,382843355748802585),(1868,56630687899699),(1869,34156176249234388490338350),(1870,9445746397715535339721),(1871,508966136688746544),(1872,720660063086321799),(1873,117107921231941),(1874,454910297112125460),(1875,2089231806845364757556692634509333),(1876,17531453733450004876681220),(1877,6678284360168126455881),(1879,123314603001751481291939888),(1880,8188125263),(1881,802210535703367721661031981077),(1882,30226244885681618611650564),(1883,3726625148993857298457),(1884,56630956449865),(1886,123705863905344),(1887,436889300794343433),(1888,382819713698390024),(1889,1745016),(1890,454917444138770437),(1891,563017030409134125),(1892,436891499951816712),(1893,983124),(1895,7382507579),(1896,7583809583),(1897,562996686625349657),(1898,14942295080455551303696),(1899,563017030409297997),(1900,62127776325680),(1901,360328106927792153),(1902,283753167957860360),(1903,17531453724441157293981700),(1904,508942496182009897),(1905,16980279383),(1906,68726724976693),(1908,1787976885721096196),(1909,508942496182009901),(1910,62129789599789),(1911,29139474259987),(1912,1013410532143866004),(1913,30830818381368988665061396),(1915,222105711403052),(1916,77380144655275139320242321),(1917,30527775292244086690578438),(1918,508946893221715985),(1919,1787958190802116614),(1921,127008694264015),(1922,67627347927078),(1923,62129319632937),(1924,2089231806845254059076751081005060),(1925,4575080794195117850668),(1926,97926681115946059326627910),(1927,56631426015279),(1928,959377231817392261),(1930,508950742452011053),(1931,436884901674164241),(1932,123709756727446),(1934,9482765964655509372982),(1935,391835709247488007),(1936,319781964573900807),(1937,12281438231),(1938,139101643374664),(1939,1026880092225478676),(1940,59927746158624),(1941,37479061866044756433608726),(1942,123616465476733266517180420),(1943,106113677860960),(1944,8389255239),(1945,727939572700690847966047551493),(1946,441403896880578610),(1947,508966136890007593),(1948,2072660),(1949,8388993063),(1950,68725315878991),(1951,2072663),(1952,4612176961917619044372),(1953,127558852591655),(1954,1744996),(1955,106113677393950),(1956,106115154305177),(1957,959295861043830804),(1958,62127776047141),(1959,3800421122591875735577),(1960,106113677860894),(1961,8560302672830822645896),(1963,10847149433936289382440),(1964,30527590793274302167826436),(1965,4169419072054378020868),(1967,2028401911310838193864330094723078),(1968,1819489987679658030),(1970,8264952076524132671509),(1971,1026937271394009175),(1972,106115154362527),(1973,8855247886883912065045),(1975,88521357598736),(1976,88520953937936),(1979,32989308690452),(1980,144128933447737351),(1981,3763527634443584086020),(1982,8560329629548675391510),(1983,37782658352987170354176022),(1984,6107619350),(1985,47832447205383),(1986,123705863905296),(1987,436884902144081945),(1988,391853301903335431),(1989,10847144917140509089798),(1990,382846105198592005),(1991,117110202990646),(1992,88512363937800),(1993,2951807851951936446485),(1995,3099161103420054618116),(1996,30240126918697),(1997,97926681115942210632744964),(1999,454896551404675113),(2000,118210788794515),(2001,250089278182088114108220383238),(2002,463901001544704022),(2003,14646962521644095184919),(2005,436889300727111688),(2007,6715078761425551040537),(2011,56630687899703),(2012,86867928686625),(2013,1744948),(2015,67626878033993),(2016,62129319895113),(2017,15089828488004130512916),(2018,238713322386694149),(2019,1648384541343924302),(2020,1648379043114541134),(2021,15052980062794308763721),(2022,716156463190515844),(2023,7382360095),(2024,981902929958609046),(2025,824242854381551748),(2026,1842001386330562566),(2027,2398355985746165424149),(2029,3800421132488487018521),(2030,508967238280781841),(2031,7379517341246689820694),(2032,959354691829022854),(2033,508966138433347621),(2034,56630687506439),(2035,62129319895062),(2037,79171347292193),(2038,1040449724912951449),(2039,83014805782536),(2040,8560226109437932355718),(2041,414377898989232148),(2043,1117010369560707136),(2044,8302021238599640670361),(2045,2029371555881054167044),(2046,283760315320401964),(2051,1787969185918369801),(2053,119989577323913041765015622),(2054,56629010030633),(2055,499943544405434436),(2056,549492486155345988),(2057,98531217821736868141146180),(2058,53332488609865),(2060,436884902009823257),(2061,563003285909700633),(2062,118209782268051),(2063,247727118711201797),(2064,1787946096174227460),(2065,1751935993403244575),(2066,86865780940825),(2067,16980295892),(2069,14363033721),(2070,8264852992934283845665),(2071,8892375591354986168456),(2072,8892375595753301155976),(2073,88859811125191751070040070),(2074,68723168157741),(2075,562985691106377760),(2077,1745020),(2078,1015892),(2079,56629546967087),(2080,3726625153942532038681),(2081,463918595140018198),(2083,15089675365617135403014),(2084,20605244964928205628136988629046468628),(2085,8560302679977648242821),(2086,309518863286488021993932832784),(2087,14647097623035779424273),(2088,1080991469421650118),(2089,1010196855121254340687550840876),(2091,68727664812109),(2092,563012081197359145),(2093,27808430148949908442521620),(2094,1139536058171293783),(2095,436884902009765913),(2096,4169369530259655286828),(2098,4612194980715181809705),(2099,127008022667399),(2100,136902150586440),(2102,139104327958615),(2103,33853944789817235360546820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208a13bc1571255 0xc7408e4115822a 0x4360868822823b 0x208a088c1111045) (w 0xc7410e452f8d36 0x87e18e821e843b 0xe1234dcadb1045 0x2d44114385863a)) (q (w 0x1ec64838822816b 0x208a483cdb91045 0x28ac41149bb9912 0x272618e8da89387) (w 0x3d924e7ceab1045 0xc747b549d5863a 0xdfe1bf882293e3 0x37a08bc31d022d))) (q (q (w 0xc7424040df863a 0x103e2078822863b 0x12061fb89831b1d 0x5428e8687145d) (w 0xc42344823802e 0x7ac27c86df129e 0x39f425587e88063 0x125435186051952)) (q (w 0x27fe647851e9307 0x28062528f3108a5 0x1d4a504cb2d02f5 0x1c940a2839b0742) (w 0xcaa003c0070dee 0x16da1cdc1051446 0x19842298221067e 0x9741f281f30c06)))) (q (q (q (w 0x2b2c2798afb09b6 0x195434f82e700f2 0xcaa19fc24f0886 0x3e6475443a183ea) (w 0x23d2279c3110676 0x123c2db4725873a 0x371a247c61f0cf6 0xe74279461f81fe)) (q (w 0x13ce0fd81f5138a 0x19ee34a80b31089 0x23d62198cfd18e9 0x19d42998261068d) (w 0x17e431b846b08c2 0x11ec41d86c50802 0x26a41cc86030b26 0x986351836f11c6))) (q (q (w 0x20e44198c410041 0x110c6588433106e 0x14ce347894b0d2a 0x24b46ee86391065) (w 0x181407b80230172 0x3c20488310a4a 0x20dc41c84430042 0x1a3c60686991f76)) (q (w 0x2a3469a40b98056 0x14cc0b5483b9c52 0x98442740b98172 0x149c312884d1882) (w 0x2c042ba820f17de 0x2144679881c84c3 0x209c08787c504c2 0x10cc27786951296))))) (q (q (q (q (w 0x3eec7028a8f02d6 0x5ae05c8bef0d32 0x127c2ca86690dc5 0x8c014826108d6) (w 0x3eec34786950d32 0x2e4413903b0802 0x5ac00784ef1296 0x38a42ff4261981a)) (q (w 0x984277816b0866 0x36433786e284c3 0x16542cb846b03de 0x13ec0f78c6c81b3) (w 0x9f405f80d909f2 0x153c01180290336 0x1a5423d85250aea 0x2fbc3478e270812))) (q (q (w 0x5ac05c820f181a 0x5ac606800f04c2 0x2fe5cc8a8c8173 0x226442681e514c9) (w 0x3664808d01074a 0x48429c857b0889 0x13bc05c888701b2 0x3667dd869511b6)) (q (w 0x2fe10780bf08f5 0x1bf423140d981b2 0x24ac219883b01de 0x13bc200894b01b2) (w 0x30ec29d40bf817e 0xa5c25440d9886a 0x17f424f862f04f2 0x1a64077800f0052)))) (q (q (q (w 0x1a5405f85b90172 0x100406c868f1296 0x380446e416b89de 0x15ec20a82d51112) (w 0x2e40b585390a76 0x20e20b5c695017e 0x26820cdc8250cee 0x19a424f41ef9c4e)) (q (w 0x45c011802908d6 0x66c2bd8e9d0a72 0x5ac7dd86950172 0x13bc20080d903de) (w 0x153c23d40d99296 0x3641078539035e 0x66e78c8fd082d7 0x36405c8d7102d2))) (q (q (w 0x364077819a8173 0x13e416a883481df 0x14d420a816b0b2e 0x2fc07780b90af6) (w 0x3c0ab893a8173 0x2e406c8e27021e 0x35c43e185248173 0x153a05cc0d90172)) (q (w 0x11ec2ba853901e6 0x2e606c820f0172 0x2e42b7856b1421 0x13e436f8c428173) (w 0x348c7be8530817f 0x3be77188b081b3 0xdcc12c82871351 0x37843cc40f383ea)))))) (q (q (q (q (q (w 0x5a607f816f0de2 0x123427281cf1e15 0x185428e84510ac6 0x363c00f80150032) (w 0x2a8c3d287b9203e 0x2514144875318a6 0x190431c8311133e 0x1aa4351867f0c86)) (q (w 0x1394246416b8d56 0x32e7cd80cb07fa 0x399c142828f0522 0xa2c14680ca835f) (w 0x6bc4df82030506 0x1e643bf80b10ac6 0x314c38887a30f6a 0x5c40b786f10dd6))) (q (q (w 0x5ac08180ff0932 0xc4435186a90d56 0x1b2432186410c72 0x240411885c10b7a) (w 0xd82058cbad138a 0x1a5442980cb8056 0x22320b5c52710e2 0x233c42888c717de)) (q (w 0x32c34a887e835f 0x20e2065c1af105e 0x20e20b5c0cb02d6 0x219c63e41ef8166) (w 0xd1212cc02b0dae 0x22fc424888302ca 0x11ea12cc1ef04b2 0x9863db8ab104f6)))) (q (q (q (w 0x9660b582591071 0x21ec35e8bef1129 0x144c41c82591082 0xe5c1d383a302d6) (w 0x37a20b5c3870546 0x283c62542598c9e 0x9ee351855b0a3e 0x9f650e8b5d1895)) (q (w 0x1462145d02b106d 0x4ec19d428f83fa 0x7d463b413b844e 0xddc3b887ce86c3) (w 0x1b5421743fd8c32 0x11162448616886b 0x11ae1b786bb18c2 0x2aca24fc06504bd))) (q (q (w 0x10be36a842f095e 0x12a671d89030319 0x2712257c6db0e25 0x1112272c2af0566) (w 0x9cc4aa8ee503fa 0x14ce58f9040888b 0x20ba1bfc1e506fd 0x16c02e45358172)) (q (w 0x279c8218f7a80b7 0x3fc02ec1331b76 0x3f0c6ad8fd48a9f 0x3c2a2bacb330ad7) (w 0x39cc194459595ea 0x15543b2459784a6 0x14b409983a88b7b 0x24645e6850b0ef6))))) (q (q (q (q (w 0x185601e86fa8bfb 0x155414382571779 0x74c18d83cd0aba 0x1a8c1b7890918c2) (w 0x1bd41f8897c850f 0x185c80a87c717aa 0x11c6fe43f18d6a 0x18be1b38f768c2f)) (q (w 0x415c1a6829107e1 0x238c536855b13a2 0x2b4c1bc43f18d46 0x40c6d9437992ae) (w 0x19be1cb8ed08cd3 0x1bf64d4860d06f1 0xa7a388c283137d 0x2012389c1031e82))) (q (q (w 0x1e34809477b8206 0x2a34672843e8f6f 0x25946e58f04887f 0x1e345ed48058c72) (w 0x2ce4363874d0cfa 0x2edc1528f049077 0x24ee3698ccc9207 0x10fe0258479087d)) (q (w 0x82428383e71965 0xa7c28d851f003e 0x10c48043e78206 0x10545014479938a) (w 0x1ede3b287b69297 0x1e6250ac4d71571 0x4142404a19a022 0x16d614885b48903)))) (q (q (q (w 0x404a28cce650a31 0x16bc3c6867d10f2 0x15645e3876502c2 0x186456c87ca90f3) (w 0x19f422685af0836 0x156443c90110986 0x3cc4252844c90f3 0x17b4250847a943b)) (q (w 0x287e2a885730ada 0x9862bd86d704c1 0x1b5c4c386930ff1 0x267c5aa8b069447) (w 0x288c1b2837d0706 0x25aa511c02b0dae 0x3cac193496b8ae6 0x4ae188812b128a))) (q (q (w 0x28a60cf80551001 0x118c02f83db1949 0x2e451484331056 0x2ac40e0849709de) (w 0x5dc29d4a2b8dae 0x118c02f8ca51c1a 0x13bc24b80b91452 0x5de36b8ab10382)) (q (w 0x28a416a8b4d1099 0x28ac311883510ba 0x60436b8177082a 0xd9421b838082ef) (w 0x83c05685730d82 0x28a436b80b902ee 0x40aa056c695204e 0x21cc5a8417780aa))))))) (q (q (q (q (q (q (w 0x251442a82050b5e 0x606081884b07da 0x81428c8af10a65 0x379a107c3ed10aa) (w 0x18fc058825107de 0x198c4e28b63196e 0x180c1c387f90cba 0x234c70b84c109da)) (q (w 0x1544168859b0d82 0xd94439820f20b6 0x1b5c2c38327128a 0x15e408184750622) (w 0x28a4349818103ca 0x34b479c85690942 0x1abc79c81030256 0x2b44148a290776))) (q (q (w 0x38340ff880e8163 0x1b041b2899f0303 0x83e36b85730c46 0x203c4318ce31089) (w 0x21542d7425188f6 0x4ac421884b07da 0x1b0468a860305a3 0x2b436b83bb0d5e)) (q (w 0x2dcc47883650206 0x19b45e743818162 0x2dcc4b786c10b36 0xd941c081e50af6) (w 0x200405886d711e2 0x1b5c10782510ad2 0x34b40bb8d2d0162 0x14404941778d2a)))) (q (q (q (w 0x6cc0da853d01aa 0x66417c8d6d1c2e 0x18a44184051832e 0x154436086030b5e) (w 0x23c41b286d70a3e 0x24e081851d0d06 0x4ac65b8a231095 0x24c25f862b11a6)) (q (w 0x1a0c36086030b5e 0x1abc28f851d0aa2 0xd940bb86d70776 0x24e400810311e2) (w 0x4ac42581e507c5 0x1b0425f862b052e 0xeec357847b0ada 0x40c0bb80b10dae))) (q (q (w 0x35640088f106ca 0x189442581e50b35 0x1b04314849319c6 0x149c36b80d50ae6) (w 0x35640088f106ca 0x65e2b9820d0d81 0x1b042cd80510a01 0x65c23d856d19f2)) (q (w 0x14636b81e50af6 0x6662d2810305a1 0x16b409580931085 0x381c41080510332) (w 0x23c41b280d50b4a 0xeec3578103142e 0x2b40bb80b10622 0xd9421b40519002))))) (q (q (q (q (w 0x21140f2857b032e 0x2004028825119c6 0x14634a80b10dae 0x1a5402880ef11f2) (w 0x14402a819e80a3 0x2d3440f4051994a 0x2b655b847a8127 0x2712058c4791bcd)) (q (w 0x101206ac3a30e5a 0x2082077cfc50dee 0x2efc8054087810e 0x1904657412b8f32) (w 0x3b1c77b4197894a 0x6ce03e880e8333 0x2d1a0dac6391c45 0x4c30a420d8bc2))) (q (q (w 0x1bb2107c455089a 0xec8194251824a 0x1d041288a491c86 0x305a14bc1430e6e) (w 0x20e2168c3a3206a 0x1f4440438194ee 0xc4414b443790fe 0x11d60228b58889b)) (q (w 0xf82249cd9101dd 0x220217cc2f903c6 0x2021f0c0510056 0x211a24bc1470006) (w 0x9bc41044a1936e 0x207c472882484df 0x320441c8631097f 0x44441781eb194a)))) (q (q (q (w 0x241c00744ed905a 0x20b4276882f03d6 0x37542bd84be89db 0x15441c818b1ab2) (w 0x13b40ab882f03d6 0x29dc0ad44ed905a 0x56e27683bb1f76 0xd12276c1a5107d)) (q (w 0x39a2277c1591576 0x56c5e8450183be 0x14664f9883682b7 0x229c02581b91151) (w 0x310446841b9915a 0x15a60f38ea08a67 0x1d8a2b6cabb07b1 0x149c14545739882))) (q (q (w 0x56e4f9815b1f76 0x2322145c6991165 0x77c046459b8d32 0x22e0458820811b) (w 0x18561888fa51041 0x20943468ac31061 0x188e02588331052 0x18a64198e3f1061)) (q (w 0x188c22185ef20d2 0x111a311cf2f0096 0x12c31444478096 0x110c83485ef8bde) (w 0x188c2ad8ced088e 0x111c36d85ce888f 0xdec83444478096 0x20d21bdc4470ae6)))))) (q (q (q (q (q (w 0xdec6e1804b0c52 0x17c41aa86dd088e 0xd561bd882f19c2 0x24122f8c37b105d) (w 0x336c07b88e11262 0x20cc30a81210272 0xd5457585f10096 0xd560ad8505088e)) (q (w 0x370c41486dd0bdd 0x41a42f8844706f6 0x6e4452435586aa 0x199c289869f0322) (w 0x41a41aa83bb0d1a 0x20cc74388308323 0x56c0c888210d1a 0x20ca0c8d0690096))) (q (q (w 0x20840ad804b1cee 0x1a344188191095e 0x20ac51e8573106a 0x34e443e41918d1e) (w 0x2564441883f0fda 0x15a40f5853b14c6 0x2aa400781570316 0x9ac41041b9980a)) (q (w 0x1fec69c88a884d7 0x37dc7854355909a 0xc441dd8c4d06f7 0x267c4a2828902b6) (w 0x419c33b835502b6 0x3dc2b481b9180a 0x62a1aac1570312 0x2712223c1571e5e)))) (q (q (q (w 0xd5422344af8442 0x20d44cc882086ab 0x259c80684478442 0x20cc7a883a51cbe) (w 0x419c1aa81570316 0x35f400741578372 0x15a63ec89c486ab 0x399a2f7c34d1671)) (q (w 0x290478583290d0a 0xe3416c87548be3 0xb3c73583c7079a 0xa8618282a08c2b) (w 0x97a182c16b1971 0x6c7cb42398472 0x2002314c4790c47 0x37ac417462ba04a))) (q (q (w 0x3c04887e48ccf 0x6340a5881f0392 0x6360e081871936 0x1ec408c8059068d) (w 0x1660e0818d022a 0x1fd43fe807d0fe5 0x5440278346822b 0x13e02c8d4d00b2)) (q (w 0x16402787b11de1 0x166697902c809f 0x5540a5800f1376 0x46602781c102a2) (w 0x60c0488feb105d 0x46402781c10222 0x13e027882e8223 0x4347dc8fcd1fd5))))) (q (q (q (q (w 0x70408c81870222 0x3eec815404f809e 0x13c315834502ca 0xe1c6528dbe809f) (w 0x25aa027c519009e 0x1a54429410d8da6 0x1d7452d8c128223 0x5865a881608233)) (q (w 0x201a0c6c5f91041 0x56c413451987da 0x18ae0f7903c8bf3 0x7ba044c1e30111) (w 0x2d0c0f7466d97da 0x1b7605c8c788cef 0x363a117c643045d 0xaa448146ed820a))) (q (q (w 0x1c6e31f871a8553 0xff222ec36f08b9 0x156c82643fd8522 0xc6e351831a8e5b) (w 0x35020cbc423032d 0x404411442383f6 0x1f660818ace8f63 0x164a393c5a10e4d)) (q (w 0x17dc41044ff89fe 0xbfe17f88208bef 0x2082180c3011041 0xc244104307860e) (w 0x17ce2f988208613 0x20822f1c5e31041 0xc2c41045e98bd2 0xbde17b88208617)))) (q (q (q (w 0x208204ec09d1041 0x28c41040a18142 0x25e04b88208147 0x2082047c08f1041) (w 0x8f4410423b8476 0x90e1218820847b 0x2082120c2411041 0x85c41042118422)) (q (w 0x26e04d8820842f 0x208211fc23f1041 0x994410426784ce 0x9b6136882084cb) (w 0x92a134c2691041 0x93c10e424b849e 0x18061278600843b 0x16ca052c24f0149))) (q (q (w 0x1e04365867d1472 0xe4c1f6893d11d6 0xdcc1b089a8849f 0x1fd6184826c8b67) (w 0x17523fdc123200d 0x28c23347fd8482 0x20863218b52900f 0x208e43d823f001d)) (q (w 0x1eb2429c5f705bd 0x294c71a89550086 0x1eb603d81fd14b2 0x21761d882410681) (w 0xcac34286b50b61 0x5bc7bf48638652 0x1a1c6da48ad9a66 0x7c247cc3251f46)))))))) (q (q (q (q (q (q (q (w 0x4c447f49038576 0x3ba482c3270176 0x129c2fe49079ab6 0x24b44f390571bee) (w 0x1a8c49f88e315aa 0xb747e3493d9326 0x148c7c581f71cfe 0x34dc588867f083a)) (q (w 0x14b40a08d230a62 0x1d943e987990e8a 0xca24b5c1331f02 0x25be07f817b002a) (w 0x266612085e304d1 0x10ea012c0250875 0x1a1c5ef443b812e 0x288e24283fa9377))) (q (q (w 0x28c1354a298a3a 0x28c627c8c209457 0x28de5a5803b1c85 0x3caa51cc7b11f19) (w 0x2b9c37b4a5f84a2 0x190448b4a6381f6 0xc0417b827e922f 0x1cdc001820885ef)) (q (w 0xdb437c86f5028a 0xc9c1948f6106ce 0xcdc3bd83390462 0x2415b41458622) (w 0x22c42bd8844856f 0xd6c02d843c866f 0x1314786435b8ffa 0x401c37d87990f12)))) (q (q (q (w 0x2922538c07100ce 0x1a0c0998cc10b7e 0xbac3058e9e8b7f 0x1bd43dd87570ac2) (w 0x43c0c34a738eaa 0x29ee04b8e4894eb 0x3a53ac14b14e9 0x20a2026c95d009a)) (q (w 0x1340088a819dd2 0x238c5d283870e9e 0x3cca545c1eb14ea 0x25b2546c00101d2) (w 0xdac00080ff0fa2 0x1eac28586889523 0x24143058c7b1c22 0x3b944848a911762))) (q (q (w 0x238c0f8836b0626 0x241635189f915aa 0x27e46568a9112ad 0x1dc5394a938d46) (w 0x1adc7728c6100f6 0x2a4c3059057131a 0x2b5435189f9152a 0x195c00f845494e7)) (q (w 0xdbc63080ff0656 0x1d3c0f890070de2 0x195c3794a9393f2 0x2a4c3c08ee5120a) (w 0x11bc7c0896b0262 0x2b544718da714e6 0x1a8c54a8fc1125a 0x19ec40188511086))))) (q (q (q (q (w 0x25bc540490580fa 0x2b543a7812d11fe 0x25ae5d286a313f2 0x2a34539c2410685) (w 0x202440688171dd2 0xe1c3a7874512d6 0x238c6208ad513f2 0x2e943f0807d0d46)) (q (w 0x1762406c62b120a 0x3a2ecc2411582 0x29ec53a895d0116 0x97420f8a88902f) (w 0xb9430583eb01d2 0x318418d8d89071a 0x2104351836f11c6 0x972074c67b10a2))) (q (q (w 0xdb454486f700e6 0x3b8409b813d1ec2 0xe646a4866f05ca 0x1d145468ee8826f) (w 0x1a8c56a89f90e9e 0x2e9409b8861113e 0x3cca074c52701d2 0x1d14774800100e6)) (q (w 0x1c1431f8e2480e7 0x183c59d8f810242 0x207c1978ba500e6 0x2a5419785d901d2) (w 0x207c3f0882481d3 0x2292074c07d01d2 0x21f43ca90571516 0x18f4580888f1326)))) (q (q (q (w 0x2e9456a8753125a 0x1a5445786a313f2 0x14aa09bc07d1142 0x4dc2858def0856) (w 0x2b543a7863d0f1e 0x1a8c4fc8ba5125a 0x1f44508695115e 0x20cc40680e91086)) (q (w 0x4de79288ae81d3 0x1f431c892d1f82 0x6c10440e981d2 0xc4c4aa8327027b) (w 0xfae39c874d06d6 0x55a33dc21704cd 0xdb477547398116 0x21860828de6901b))) (q (q (w 0x193c25981a11fe1 0x6862198de90bb6 0x4840ac86b11105 0x176e7468e708967) (w 0xc54739804312e9 0x7f4703896302f6 0x5ea327ca5900f6 0x164a01ec03d008a)) (q (w 0x22c48e459386de 0x2476051891c920b 0x55e0048c8b02ad 0x6fa259c4b31091) (w 0x1ce20dfc53700ae 0x37d410e40098012 0x9ac17f821e843b 0x268c0c442ff84da)))))) (q (q (q (q (q (w 0xadc3fa8997047e 0x17ac817423f831a 0x35f40d044038806 0x25ae09a8d548e73) (w 0x1a824aece4b12b9 0x90421d46a18bee 0xd1415f824a8877 0x268a125c15f203a)) (q (w 0x61c0c582bf8116 0x84c53f893892eb 0x15a47af4a7f883a 0x11e41e28b61189e) (w 0x15a61c7831106d2 0x2a0612085e304d9 0xb4c63982af1399 0x7c00e8944855f))) (q (q (w 0x267c1b584229517 0xdac7bb4423928a 0x25548238472951b 0xffa380c7010c16) (w 0x1646654a938f06 0x17742ea40599092 0x190c49c45d58482 0x2a8c4964a9d872e)) (q (w 0x2a9e1f78dfa953f 0x361214cc299043d 0x762492c1fd124a 0x21f20ecc5e3047a) (w 0x21fa554c0510056 0x2ac644880510056 0xf8a106c6490419 0xe1c257464983d6)))) (q (q (q (w 0x22345ab8850895f 0x239c2754ab391b6 0x2b2275c1eb19fe 0x2b60f28ab50aee) (w 0x32b240bc1eb102d 0x237c343850b0c3e 0x3062bb80c0956b 0x205c13389851abd)) (q (w 0x3042f183090c92 0x15de0f584eb11ce 0x278406084bb0b09 0x2563bc859d012a) (w 0x22e0458097001d 0x1fc425dc6f71add 0x167671b84728b0b 0xfb42408a3502c1))) (q (q (w 0xc4462781450b42 0x145c10741618ef6 0xa1478a420f81fa 0x141c50a845491cf) (w 0x251428f851d002a 0x12ea082c1051516 0x297c39b44bb96c6 0x1cec3e541438286)) (q (w 0x1ecc78447cb8412 0x27862a08f34930b 0x5e417080710fe1 0x7141e383cd02fe) (w 0x1fc4803817c85c3 0x262c07c80ff0e9e 0x714170838b072a 0xe2e3e5846a85c3))))) (q (q (q (q (w 0x285c47883110285 0x1b60368aca8287 0x36aa1cacad307cd 0x251c59043e78c42) (w 0x350c13e446b9516 0x3e9c0bc427d8622 0x251e69a8a648f97 0x28565468c6508b9)) (q (w 0x15c251ac75705dd 0x28ec43a801b0622 0x1c9c2148d288ae3 0xdcc49148758b42) (w 0x28ee4cf8945151a 0x28c0f5854b0061 0xa143df4031831a 0x339c15283c708f2))) (q (q (w 0xa9653481cd0722 0xd522a5c2411c71 0x10cc2f488070816 0x1d2a3dfc9290486) (w 0x3c23a5c46b09ae 0x2a2c14b40f187da 0x40c617851f0c0a 0x231440883110ab6)) (q (w 0x1d0c2208a26852f 0x36bc58f86ef098a 0x235c28e8d8f0a12 0x11064578311161e) (w 0x11042d281050285 0x37c46e88af10e6 0x107c03140df903a 0x1d1400286f0883f)))) (q (q (q (w 0x71417083c68883 0x8ac6c642e186de 0x24a66018b58903b 0x114a513cad90175) (w 0x106e26280690836 0x29b252fc2531289 0x1d3a353c36b0d4e 0x2ade57c86f11726)) (q (w 0x284c68d81251dbd 0x284c09285e69573 0x25ac1b445e79a36 0x29a41c882231202) (w 0xf2a09dc3110276 0x1ecc0bc8c070fe2 0x24321c8c2e5038a 0x179e68d85e7165a))) (q (q (w 0x2dba26fc75109bd 0xa445ad861b1892 0x19846ff865f098e 0x2dfc4de8bc88c37) (w 0xcfc5064751838e 0x96a3f8c87d159a 0x18041fa496b80d2 0xcfc50989e30cc2)) (q (w 0xb9e34f82e709b6 0x1a220eec15303b9 0x341218cc3190a12 0x1ec2628453094e) (w 0x1bec5228798867f 0x5e403280f90de2 0x296c4de8fc502fa 0x129e2ae8b2487eb))))))) (q (q (q (q (q (q (w 0x26f452d845707e9 0xfd60e384a71f8a 0x1fa222bc3e511e9 0x1fa615786051372) (w 0x1e12026cac50099 0x3fec24386a50a1a 0x1c1c5c289cb0446 0x3b6c82c8c290cc6)) (q (w 0x365403d835d1426 0x121e0998f8109ae 0x2022352c3fb0a39 0x9f2383c87b02b6) (w 0xe4003810300f6 0xc4427b8af91a26 0x13dc76f8a4904ba 0x344c18886a715f2))) (q (q (w 0x1b3c61740078ab6 0xc4427b46cf8ab6 0x1aec14886b68f0b 0x225c0ad88149013) (w 0x26e6504874e902b 0xe3c1c4836f0a05 0xe3e0fe88f88713 0xc4462789851991)) (q (w 0x1dc60848f983a6 0x1bdc7b080ba930b 0x5fc094812300e2 0x1612504c7b302f2) (w 0x1c43d981790246 0x48e0bc817f0252 0x407c4cf836711f1 0x85c137458583a6)))) (q (q (q (w 0x1d2a47cc09b0be6 0x28365b189c508f2 0x29167088d4312ad 0x992534d00708a1) (w 0x2cb45244abb80be 0x9cc5ea8ee4957f 0xe261c485149583 0x145603d8e831ac9)) (q (w 0x5a238ec71d0f11 0x5fc0be80f90252 0x28c8184ac3838e 0x45c22f4ac9831a) (w 0x119c230809b0922 0x45e20084331256 0x130c200c44b16f5 0x5640c1444b8b1e))) (q (q (w 0x3bdc5dd83ca88bf 0x2a5a230c7951826 0x1a043428fc70842 0x34c428b8283064a) (w 0x11841b687b3079a 0x1e543ed84730b1a 0x30945b8858f0986 0x2514520899e88c3)) (q (w 0x1bc4071886a88cf 0x10be0ef842e8923 0x37421a82c507c5 0x27418581e70daa) (w 0x20043f288271072 0x130426c84c30e5a 0x19542c7858d08c2 0x309422540dd985a))))) (q (q (q (q (w 0x38340bf807100ce 0x376414882b01ba 0xd941e18d110d81 0x1674359895e83cf) (w 0x267a0f3c79503ce 0x1dec0b084e517d6 0x26bc1c980430d96 0x1e041888cc310be)) (q (w 0x2514144837682c3 0xb163b8820f133e 0x10d61d184e50d95 0x2184233444b88ce) (w 0x190472f8479026a 0x2e2c1d288fd09ca 0x11e46f944619bee 0x6941d2846712fa))) (q (q (w 0x147c54586ee8b3b 0x11e46e9877b0e42 0x23ba359caf90622 0xfb40a1472195ea) (w 0x3cac0b9845507de 0xc440e985890ab6 0x2a9a0a1ca1711e2 0x1cb657c851f1932)) (q (w 0x156c225cdf70895 0x217e406891e8fb7 0xc5c47b80e70e95 0x10c1c986ab06ce) (w 0x39e1888cc3135e 0x1e443d485ab2025 0x1d1c3a486890652 0x1d2c11b80eb01c6)))) (q (q (q (w 0xc443558d8b0c72 0x18e450647499b96 0xd5a3a5cd8b073a 0x20d40f382f30c7a) (w 0xeec2c3869f0dd2 0x286c36541e78f02 0xa0464f43578d8a 0x20cc1858a8090c3)) (q (w 0x154c2ac8aa303ce 0x27ec41c85510b12 0x161c3338feb013a 0x23aa0f3c3570f02) (w 0x3fcc28d88f7877e 0x117c07b886103ce 0x3fac4128153013a 0x7042c38fb90cce))) (q (q (w 0x82c2a5883283cf 0x209c0ac8c7f106a 0x23aa430c3811002 0x117c07b851b12b6) (w 0x200422fc159013a 0x1fba4adc1c11b8a 0x256c26c8b6908be 0x20940e088610b16)) (q (w 0x20a440080dd03ce 0x117e5b4881e83cf 0x79e06e8a3303cd 0x7340e981611051) (w 0x5860f380dd0a4e 0x118402f8501103d 0x3dc28b8d8308aa 0x209c6fb87db058a)))))) (q (q (q (q (q (w 0x20a42c48a771002 0x73606e81e702c2 0xf5c41a842f1071 0x20d42ce8309103e) (w 0x20a426b84c3099a 0x7046fb84350b16 0x79c0b081cd104e 0x1cb20b0c80101ba)) (q (w 0x20a40a188730512 0x58470688f1145e 0x20ac06e81e70622 0xa8401685b681bb) (w 0x27c2016c6210422 0x222442781671a7a 0x27ec80a8be31136 0x156c4848365034a))) (q (q (w 0x5862f78f0a8287 0x41220b3c41b144d 0x360c2a98559041e 0x360a0e6c63d1d2a) (w 0x1d543a7839b02ce 0x2e942c588651e16 0x734682416789ae 0x50c2d284d71e6e)) (q (w 0x161c34f86e9104e 0x59c7a4881e839b 0x50a0b3c2810776 0x161c34f86af0dc2) (w 0x5640b387048287 0xc9c0fa8f0a82cf 0xc5477788650e42 0x3b6c01e83ef16b2)))) (q (q (q (w 0x20046a38d1b13ca 0x7341dd816703fe 0x149c26b8143104a 0x59c37441cd81ba) (w 0x18b44188801124a 0x20940a18839039a 0x20d406e85870d3e 0x7d41bb41679052)) (q (w 0x2a8c7e78956839b 0xc9c0e6832883cf 0x21e42da87bc839b 0x154c2ad83ed10ee) (w 0x149c06e838109ce 0x20e2107c1670caa 0x83c14789fb09ce 0x31fc413421181ba))) (q (q (w 0x20e2150c58d0382 0x209432a82a107e2 0x59c1078211051e 0x403a0b3c82901ba) (w 0x119c2ce85170986 0x15642ad8b8b174a 0x1bec113896a841f 0x154c2918d8303ea)) (q (w 0x2b6439842118ab2 0x2e9c22a81d700d2 0x145c57482110986 0x1f6c08180fd0ef6) (w 0x1a67cc8d13041e 0x2e942c584cd0b39 0x13642c540fda02a 0xda423c8d54841f))))) (q (q (q (q (w 0x139a108cf990726 0x29dc0348553049e 0x3740b385270702 0x40d45ee800680d3) (w 0xe7410786931072 0x84474a828f1062 0x1e7cc8d1315f2 0x1c23c877b0bd9)) (q (w 0x84480a8f9901fa 0x149c0348d1315f2 0x1e41480dd02ce 0x1a627b8b1518c9) (w 0x3f631f82d31bfd 0x59e1938a610651 0x2f543c383ff2021 0x255458a87cd03f6))) (q (q (w 0xc4c772836b088a 0x15542ae86a304e6 0x20dc3478380841f 0x1d8c41b424f9a5a) (w 0x1b6414d843e851f 0xa864f085648537 0x36025800d0495 0x207a162c3ef0715)) (q (w 0x2094679836997de 0x28f4400836f0bbe 0xe2e12789ed105e 0x167c0e087e31b61) (w 0x1a2c23d87c509ea 0x154447986d90536 0x36c4026429b905e 0x5641c38399001a)))) (q (q (q (w 0x20e441a8a85187e 0x12c419829b0d16 0x1a2c2e78838801b 0xe2c417800d10a6) (w 0x2992006c24f0096 0x3441b424f89f2 0x22542ad889e801b 0xe2e36d86a08537)) (q (w 0x20ba14dc29b1121 0x25cc40743d78702 0xe861b983a087e3 0xf5e345868f07ad) (w 0xcb620c84210659 0xffa1ebc3d7106d 0x3fc194441b803e 0x19ea217c3ff0836))) (q (q (w 0x174421c800f1a4a 0x9043fe8247203a 0x40741208c84887f 0xfbe1f78c6288c3) (w 0xee221fc5dd087d 0x14441243b98c7e 0x338c41244c38056 0x20dc26185e489eb)) (q (w 0xf5e006882707ae 0x110c400862d1d95 0x1a3432a838b20d2 0x34413883707ae) (w 0x9b414a821e87af 0x2453d89a0843f 0x64400688268987 0x209a006c3d7106e))))))))) (q (q (q (q (q (q (q (q (w 0x372c15a41918322 0xb2215ac3a31292 0xf5e59682c986d6 0xe4c680812f0975) (w 0x12ee5ee825c825f 0x41ba280ce4d08f5 0x147c35b86870c3e 0x40c4fa81030a36)) (q (w 0x154e02384528a2f 0x21e043815f08c1 0x23e42db821b0c65 0x2f9436e415f8be6) (w 0x86e3698a6b1b02 0x54c1d982bf0c61 0x115e26084568767 0x194c31383010ce9))) (q (q (w 0x63471c823b193e 0x87211dc16302a6 0x17ac201876d0132 0x2d8c1b18c52843b) (w 0xaa412e44038622 0x8ac2e44461844a 0x92634682488457 0x20e218ec31d10fd)) (q (w 0x20dc696800d0492 0x26ac41c4249906a 0x207a2cec68b0acb 0x173e41985b796ae) (w 0x20aa2f2c1530415 0x19548348801040e 0x202c10388908bd7 0x20c434785eb111e)))) (q (q (q (w 0x20dc124868d147a 0xe2c16f8894840f 0x20dc12485f7040e 0x23445be88b6840f) (w 0xb0e161883085bf 0x32621c5c65520d2 0x20c41c5880f03fe 0x81c006868f0d1a)) (q (w 0x20dc124865520d2 0x342b241ff904e 0x21320ffc1ff1a5a 0x81e465888717de) (w 0xe2e45b8e7511b5 0x19542219069104d 0x7fe0ff88370492 0x7fa124c9f71165))) (q (q (w 0x7fe41b800d0b3a 0x236a2b2c93f1049 0x16740c8410b8216 0x42e08588868b3b) (w 0x3441b859d03fd 0x9e4326835a801b 0x177412080830ba2 0x15542ae852083ff)) (q (w 0xebc04142798d46 0x2c8a1adc2410bd2 0xea21d7c42b00ca 0x1a444cf8a8d025a) (w 0x2b544718cad01fe 0x7c2290c7670eee 0x16766cf88e315aa 0x17ae12085dd0ba1))))) (q (q (q (q (w 0x2522f6c6bf18a5 0x25636f84f90d32 0x35922fbc1d11ef1 0x3ae426684731faa) (w 0x74c5d38f890b1e 0x24244ca86b88c43 0xa3416246278d46 0x11745948eb70656)) (q (w 0x246449642c586de 0xed612083b48c5b 0x5e465580170a39 0x11cc282810307b6) (w 0x3c2a00bc9f70abe 0x9041a343db91ce 0x19364828fe08c67 0x78477882bf12b9))) (q (q (w 0x52e0a5808a857f 0x102c10b8f5302bd 0x123c1f3415f8be6 0xc636f8030842f) (w 0x61c02989810099 0x20da026c1510762 0x2744ae40538c6a 0xac41241e983d2)) (q (w 0x102e354879487cf 0x2e4a1d5c3ab0b19 0x3e040e5448f8aaa 0xc4409989e712de) (w 0x23c00745f39b4e 0x15ac7e5408f8136 0x20b204dc58f14b6 0xe2c465456b801a)))) (q (q (q (w 0x354c64b8d228717 0x20dc35080528c6b 0x9a417e824c8ca7 0x20dc5128652849b) (w 0x340c2b542fd80a6 0x194a33dc82505fa 0x1a8641b80530f4e 0xe2a162c1030589)) (q (w 0x14c235bc04b0d1e 0x332407f80f90396 0x3c8c2c6855d14b6 0x1b3436c867b0d6e) (w 0x348441b80530ca6 0x72e2b582fd0d42 0x9242ab8197002d 0x1adc0e5868f1166))) (q (q (w 0x194c36c86cd05fa 0x1a842b58053106e 0x1b6417e816d0cce 0x72e41b80530ca6) (w 0x12c2b58faf1065 0x21ea124c1cb106e 0x92483488991e9e 0x14c32a88370096)) (q (w 0x22a217ec1cb0ad6 0x20dc025810b19aa 0x3bbc249410b80a6 0x1a6444281fd0927) (w 0x74c4d9866d10fe 0xbf4124810b0ad6 0x176c2cd46538396 0x21f22edc6551106)))))) (q (q (q (q (q (w 0x176c05ec0bd1a06 0xbf412486530216 0x20dc029856b0396 0x220c2ef88b28217) (w 0x194c51e810b017a 0x14c41b82fd0492 0x3ac404d40bd8ad6 0xd041d888510d46)) (q (w 0x8844f5817d0242 0x207a04dc07b15fe 0x7040e887e51df2 0x1b6c34688310136) (w 0x27ac05e8053106e 0x189a04dc56b0396 0xc6c3e840bd9d72 0x9264d888de8217))) (q (q (w 0x20dc025868d05bd 0xa6c51f42df8396 0xb7c345809b1122 0x161c761856b106e) (w 0x18841e7838a8137 0x20dc025800d0136 0x161c76181cb0ad6 0x224432581ee8137)) (q (w 0x41a42b58ec3001a 0x20dc02986550136 0x74c336882a8137 0x26e761856b0136) (w 0x2ce0598ab10969 0x15ac16f87231055 0x11644cd429b9d86 0x2244081868d112e)))) (q (q (q (w 0x14c32a829b20d2 0x2cc41c88370396 0x3b0c006856b0136 0x3b2c391828e8167) (w 0x1b644a741cb8ad6 0x5c41481c1105e 0x72c04d8053106e 0xdbc52b85570aa2)) (q (w 0x2cc14788e10206 0x15ac765850503de 0x64441b40179002 0x2c0441f4017802e) (w 0x1634270858a8137 0x20b44fd81ee8167 0x20bc00b8ecb001a 0x25040e58828801b))) (q (q (w 0x20dc029800d0db2 0x5e1d18922801b 0x401c37885530675 0x28341d1874f165a) (w 0x14e188874b09ae 0x3e44df801b106a 0x28620c8c311064e 0x155438c85ad0f36)) (q (w 0x24244d486a30aba 0x6420e5c9bf0622 0x20bc7a289bf0406 0x1d2c00b41919002) (w 0x14a00bca0d08d6 0x3e407f84d711ce 0xca2147c83500a7 0x135c02988e7002e))))) (q (q (q (q (w 0xa6e2a78ef2802f 0x234a16fc0471f35 0x20bc1888699002e 0x9d411b8d9c802f) (w 0x1da437783770e86 0xa247958251024a 0xbf648f8abe84a3 0x1a8c1b580d50592)) (q (w 0xca46c7828904a2 0xa3c19dc31110e6 0xbf43a74017802e 0x5e00b882e851f) (w 0xad618884e50569 0x15742aa8ca90f29 0x1a8c1b58bb50ea6 0x64400b880085fb))) (q (q (w 0x22c400d805c802f 0xc4447889bf064e 0xa5c15a816680bb 0x22c426b8a0d00a6) (w 0x374188829b118a 0x37402e800d0886 0x14e00b800d0886 0x1474267850720c1)) (q (w 0xa242268a8b07de 0x27544788a2f0676 0xc4402988cd1166 0x1c4084053802e) (w 0x14c409880f00fa 0x5e221800d002e 0x2e54029c479123d 0x74c1c989af129a)))) (q (q (q (w 0x74c4ce836d06ce 0x6467eb832680bb 0x6441b38435123d 0x330c4d78479101a) (w 0xc4402e88cd0726 0xad423c885e80bb 0x135c1c980e7135e 0x5c02e88191026)) (q (w 0x18e47768c52802f 0x6c62684d70e96 0xc4419380f9137e 0x1d2c1ed405d906a) (w 0xc446268c4109ae 0x406202ec05d106a 0x3e44eb86f71ec2 0x313c073c1d301fe))) (q (q (w 0x176188805d0b0a 0x3e4629828d1fc5 0xc444df83270036 0xc446268466851b) (w 0x3bfc62086391b16 0x2b8c1888c4d0e9e 0x36da14bc6391b16 0x174417438b850a)) (q (w 0x3aba00bc801002e 0x2c840e8805d85d6 0x379407c90071d92 0x1d5c4be82f30f2a) (w 0x1d4c3aa86f503e2 0x198a25acd470e9e 0x2d642d688fb05d6 0x1e343ac84d72026))))))) (q (q (q (q (q (q (w 0x176446d44e18dde 0x101a272cf3f111a 0x3e4192801b09c2 0x3724288454f864e) (w 0x82439b85a30d12 0xbac6e48bf08a23 0x16b42d586630d12 0x114c02288fb07d2)) (q (w 0x351c2a780671642 0xc9c00d80f90a22 0x1aac18988ef064a 0x1482022c4d7096a) (w 0x3a5427286f30aba 0x12d43558ca9008a 0x11626b886509ae 0x20cc41885eb1049))) (q (q (w 0x148430485b08a43 0x18dc7a683250d0a 0x11626b80451dda 0x153e038801f1641) (w 0x1d6c0e8805d2025 0x1cfc39d8c270f16 0x18fc26b82090e6e 0x176194854f0c7a)) (q (w 0x5ec59080eb16ed 0xbac5c890128aa7 0x1e543cc875f0f1e 0x154c0b980ed1b5e) (w 0x135c2708c2703a2 0x153c31e863f1a8e 0xf422940ed8652 0x3b402e44e180ce)))) (q (q (q (w 0xd341a7835112fa 0x239c2728f0b0d56 0x18fc26b84e1008a 0x1741b5824480bb) (w 0x1144738d470c7e 0x2194785405d89ae 0x3b62f784d711ce 0x1a8c49c896503e1)) (q (w 0x174076c5ef01da 0x135c02288e71a8e 0x135c473859480bb 0x255a1a6c63f008a) (w 0x7c4803897d131a 0xd34351836b0592 0x239c6a3863f0c7a 0x17407c84d7008a))) (q (q (w 0x351c02288e701da 0x59442e404589ae 0x7cc55d817e80bb 0x11441a40ed8652) (w 0x10fc0ff4045802e 0x116615804483ff 0xd36210806708a5 0x201425a86ab150d)) (q (w 0xd3e26b86391dda 0x17bc78581f1187d 0x351c4028eed069e 0x30ac41a84d70c72) (w 0x5f200bc017008a 0x1d3c022d0072042 0xd9c16b80ff01f2 0x1f8c4db8123101a))))) (q (q (q (q (w 0x5c41742d78732 0xeb417c40179002 0xbe64c3837d0706 0x119c1a7c6951c19) (w 0x5c41c80fd1bee 0xdf66fb850286a3 0xdac16485e71525 0x1a8c4c688ad06fa)) (q (w 0x2c842358c2706a2 0x209400b80fd00f6 0xe0e003882a86a3 0x314422f443f801a) (w 0x20e479f882d09ae 0x2a4417d445f86a2 0x238c2aa81f10fd2 0x3f46288b211d2a))) (q (q (w 0x1ec4c684d720b2 0x50c4f28f310d46 0x5c1a8832f08be 0x3f641a8827001a) (w 0x3f40e98a5d0a29 0x40843074017802e 0x2e9431e86a90c3e 0x69c36586c912fe)) (q (w 0x5e00b882e81fb 0x1e1c37b82df04b5 0x2e4c35d87530646 0xb4c76e8cb88287) (w 0xcfc1b786fc85bf 0x3f43a6872f03b6 0x27e40818d1b151a 0x1ec35182df131a)))) (q (q (q (w 0x5e00b8800867f 0x2e4a1a8c3cf11b5 0x278a1e7ca8d158e 0x148a20bc417098a) (w 0x18ec28589f91a56 0x38b42df8cc11ae6 0x4ba22fc41d0266 0x1a540d7412fa03e)) (q (w 0x13963c0891e896b 0x40c226833b11e1 0x22f228acab10a07 0x140e80f85150a06) (w 0xf7c36087a10639 0x2d6441f83650a12 0x19c0bc844308b6 0xc76081817f00e2))) (q (q (w 0x148e4738f4d0655 0x148c39088650e9d 0xc1c18e90210206 0x1b5c01587ed03da) (w 0x5fc0388dad02f2 0x133c200431d8206 0x287c18e8401898a 0x40c0bf806700e2)) (q (w 0x3b218ec0171562 0x14743ff8687060e 0x7fc0818b0f1b5a 0x236c44688bd0482) (w 0x110c2818827063a 0xa82076d03b002e 0x1cdc39e85a30f72 0x147475284850412)))))) (q (q (q (q (q (w 0xc54777850915f2 0x40c1f784e116b2 0x19c03884008543 0x5fc09187b30542) (w 0x4bc415810302f2 0x40ec00b858701da 0x2ac4082851481db 0x338c62c80de820b)) (q (w 0x5c2218105117a 0x4161f3883881bf 0x5c06f8123904e 0x3a5c47b851c81bf) (w 0xfb4273412f8206 0x37c41c882b025e 0x37e416903b01da 0x110c0288693029d))) (q (q (w 0x20fc17c87ec81db 0xac36b80fd0fe2 0x346c6b280ed104e 0x5c34a8ab10206) (w 0x224a076c443001a 0x3b406f412f87c2 0x53e20a853a81db 0x10c55c866f1511)) (q (w 0x284c4158d1b06c6 0xb9473f81fb03ea 0x340409282108087 0x3b434a80428423) (w 0xa3a021c83901be 0x275c80f80d512da 0x148206fc6a313f2 0x2edc1e486510c0a)))) (q (q (q (w 0x2092076c6a30546 0xc7606f82a186d2 0x5fc0bc87fb0e9d 0x14fc5224369951a) (w 0xc8c654847b183a 0x2ed4206836b063e 0x4074418800f1762 0x209412081ff1816)) (q (w 0x3dc35185130b0e 0xda4419831f9e06 0x1a8c06f894313f2 0xa8218ec31d0886) (w 0x209c1b7899d05c2 0x1b40ed42e1863a 0x1d4c14787331516 0x35481a8a8d10e6))) (q (q (w 0x18c76a406d8d46 0xce46f382d1008e 0x3fc07c816f1492 0xc4435180d500da) (w 0x254a036c58700c7 0x2ec41f283eb196e 0x3b4122836b079e 0x81c78186a313f2)) (q (w 0x1b62c382e100da 0x267c4398373051d 0x2ed40f9886281db 0xc1c043883104ca) (w 0x20943f2824103fe 0x20cc3518943063e 0x209c03681c319c6 0xa82036c2e10886))))) (q (q (q (q (w 0xb8403681c5127e 0x40dc32c892c80db 0x20b2043c6a318c2 0x338c031406d80da) (w 0x17440f4063927e 0xb2202ec833104a 0x21fc0ff8bb3008a 0x40c07f80f9116e)) (q (w 0x209c02e894306d2 0x1b4357844301be 0x10c35189f9002e 0x2ada022c043010e) (w 0x25942708f3115a6 0x27e426d8a8307de 0x37e0818a8d0d46 0xe52132c06300b9))) (q (q (w 0x40c0788a8d1af6 0x15b2078c6a313f2 0xc1c5d982e186ca 0x22dc43f87f303fe) (w 0x9940e1894301e2 0x7043578443104e 0x161c022806d00c6 0x3c602186a3002e)) (q (w 0x1fcc29f8ddf0b31 0x35ec1bc8627066e 0x2c4c371831b071a 0xdbc0e281cf11c6) (w 0x1a8c4fc80f10776 0x1b435785870d3e 0x70400680170086 0x5c036902b008a)))) (q (q (q (w 0x2812022c043001a 0x1b629283e5029e 0x1b42b784e91065 0x484706806d9e32) (w 0x1ec6b2817d01ee 0x53e54689b881e3 0xce40dd82270e49 0x53c07c816f1492)) (q (w 0x41420ddc3110c3e 0x281430088d1082a 0x154429283e50d32 0x5ec07b80f90286) (w 0x34221869f0d22 0xa82132c51300f6 0x27e40dd826501fa 0x3c403d86a305be))) (q (q (w 0x10c022801700fe 0x20ac06f833e84cb 0x278206fc0170b0e 0x11c2b0825b0642) (w 0x1e7c37887b91f36 0x1ec3a787530f06 0x26344fc814301f2 0x37a183c0f900f6)) (q (w 0x10c00b80f104ca 0x1242021c82d008a 0x401c11983151532 0x3c2c39d87450f96) (w 0x19c03885ef0e9e 0x18e40bf817908b6 0x6bc5578296808b 0x12d206fc5870d2a)))))))) (q (q (q (q (q (q (q (w 0x37c139838b051a 0x259a06fc6390b0e 0xe2c02240f182d6 0x37c415810308b6) (w 0x11631c858701e2 0x5fc03380710175 0x33a44c4832a81bf 0x1124196817e8467)) (q (w 0x133c33e86a90b86 0x99631c88051286 0x20ac0b0810301bd 0x99416b86392076) (w 0x40ec706823284cb 0x11413282738716 0x11602180170c72 0xcaa132cab11179))) (q (q (w 0x1b1a146c8ef1246 0xc9c340831303e2 0xb5e31c829702c2 0xc762e186170b89) (w 0x3c431c835705ad 0x12d413242d78b0e 0x6ba14bc587052e 0xa5c680831f9e72)) (q (w 0x161c16b810302de 0x10c00b863904e6 0xc4c18e4273808a 0xa5e0b083270d0a) (w 0x1aa419387950be9 0x250c26284cf0d02 0x18e414b8275100a 0x4bc46342d799c6)))) (q (q (q (w 0x8ce1c58232825f 0x99216bc63905ae 0xb5c0818321a076 0x5c0228273038a) (w 0x1160218c410086 0x40f2115c4210455 0x1f42139cd650206 0x18e411942d782c2)) (q (w 0x18e411582d68467 0xcfe119858701e2 0x341455684cf17f9 0x51c777833f05ca) (w 0x1d4c3aa86f90f9e 0x5ec11987d10bde 0x18e4115822900f6 0x99219fc58701e2))) (q (q (w 0x366473f43798d2a 0x1bdc1bc82e51d9e 0x40c07f80f9035e 0x8a42c380f1067e) (w 0xc82078c6390456 0x3c40e280fd1a36 0x114021801704e6 0x18ac021c0431882)) (q (w 0x1d1479986f0808b 0x9047b4882681e3 0x3f67798833104a 0x110c07e80e90019) (w 0x401c32b845481fb 0x1d3c20d85611676 0xa4c18d87870f72 0x1834006836f00fa))))) (q (q (q (q (w 0xcac18a860b0c0a 0xdbc22e8921064e 0x3f6546858701fa 0x24340ed8efd1425) (w 0x21ba115c7310e9e 0x24341158a130556 0x49c09680f10e9e 0xe846ca8f1f02f6)) (q (w 0x161c07e807b1aca 0x40fc0f840f1951a 0x3f65468c3f0576 0x49e078845f083a) (w 0xdbc19386850a85 0x1140788961024e 0x312078c043002e 0x2bdc228406380c6))) (q (q (w 0x25b2062c2fb0f32 0x27e47c0859d0262 0x263406241278d46 0x12aa062c00d00fa) (w 0x25b43cc874f0c16 0x1a8c4fc8067200e 0x263437380c48457 0x1f403181270456)) (q (w 0x18e0068a950d46 0x31ec18987ab13c1 0x1f40a180c5060e 0x27e454a80f901fe) (w 0x1a8c03d898d05be 0x1eb47ad422b801a 0x3e407f80630456 0x2c4c63d890880c7)))) (q (q (q (w 0x18c1b78293010e 0x11400b85870d46 0x31200bc04301e2 0x2aac75c81ad14e2) (w 0x107403e86a3152a 0x345c7cd4063801a 0x1140318016810f 0x10c07880ff01f2)) (q (w 0x10e0b88086802f 0x20d2022c67f1d49 0x1a5445c4017802e 0x3e640dd40638206) (w 0x3160d388e2810f 0x3f545c987cf0889 0x3c66ca835d023e 0x11142448c7b0f99))) (q (q (w 0x1cc3a7411f9dca 0x1ec0a1811f048a 0x1a8c07c80ff01e2 0x1eb45ec414395aa) (w 0x3fc03d85b30286 0x3140bd414381f2 0xaa4504417182fe 0x255c81f8938834f)) (q (w 0x3ae40d682bb1546 0x6ee546841d032e 0x1a1c5c98d43153d 0x11cc07f8f2d1c22) (w 0x65c75c81ad0376 0x2002115cd97083a 0x14a42284017802e 0x2a2c00a86892066)))))) (q (q (q (q (q (w 0xc4451d879f0002 0x267c1648745128a 0x11e421a84e484e7 0xc444d68393101a) (w 0xee45af895685bf 0xc1e546892d0c7a 0xbe219fcc6b105d 0x1f9441c881f0daa)) (q (w 0xbe600b8ce3067e 0xbe44138353105d 0x22cc06e88b085f3 0x7440bf433f801a) (w 0xbe4412435d80ee 0x20b4056885085f3 0x252a1c5c6df02ee 0x235c134853d00be))) (q (q (w 0x271401681210442 0xf7c1c383ad0672 0x285c2bd836503e6 0x994428891311e2) (w 0xeec36f830902ee 0x178c18885870886 0x147c42a8978805b 0xe5613289d9112e)) (q (w 0xbdc18582f50fcd 0x174c133877508f6 0xe544d68db30442 0x110c369810d0d26) (w 0x338c01685e30622 0x25140f9899f06ca 0x884185826685eb 0x227c33489ad0ffe)))) (q (q (q (w 0x25140f982f5117a 0x338c01685e30622 0x20b481d88330302 0xb641282f9002e) (w 0x1fd413382470049 0x9612085e30612 0x11d42284247904e 0x37441742f582fa)) (q (w 0x20b400684432076 0x20ac28c883085f3 0x174c3ba86930da6 0x20e400b85e30482) (w 0xb417c88332076 0x904521402d905a 0xb6315802c872b 0x1e0068007116d))) (q (q (w 0x296403d8fc50d39 0xb0a1d0c1fd1dde 0x20e401686950d26 0xb0e3488bd8805b) (w 0xeb6351875d1f8d 0x3fc07c85890a21 0x1a8c4cf89bf1212 0x3f221dcd0350622)) (q (w 0x3b21e7c79b08e2 0x1a241e7800301f2 0xee41b582c90f3e 0xc441f587d3075a) (w 0xee635180d5206a 0x1f4c3ea84990f95 0x72a1f0c3ad13ae 0x72e092816f0676))))) (q (q (q (q (w 0xcee22984a51f8d 0xcea1dcc5130771 0x1d5403380470fba 0x2404524839d123e) (w 0x144c1dc83e10396 0x1a8c06a893f206a 0x156c439872c8397 0x72c19f8103142e)) (q (w 0x3b20e5d0350886 0x72c41740ed92c6 0x72e00b8655005a 0x155425282b31231) (w 0x314482b892d11c6 0x1c6219dc6a319de 0x184c4d443b98f3a 0x1f547e343e786e6))) (q (q (w 0x72e0e588248803 0x91e41982471059 0x2f5c424440d850e 0x22544718399070e) (w 0x232c45f8241004a 0xb400b81cb081a 0x16cc04383e08397 0x2554122408780f6)) (q (w 0x16cc0fe8a5307c3 0x21c412440d80f6 0x72c01680170caa 0x3cec12e4087905e) (w 0x83a20dc6a3176e 0xa1c1228b930d4e 0x1ec20d85b30676 0xdac477828a8893)))) (q (q (q (w 0x16cc20682451192 0x1954224807b0836 0xcbc224882e8517 0x5c32a81cb010e) (w 0x3d1c1de4087805a 0x72e2c388270dbe 0xfbc51c84a50859 0x20ac0c0844d10e6)) (q (w 0x40d41f5878d005a 0x10b601686a301aa 0x10b46fb818101d9 0x72c01686a301aa) (w 0xb4043893f19c6 0x3b6412882d002e 0x91e0768247002d 0xc541a490071fdd))) (q (q (w 0x10b615d83270e9e 0x10547638a690e9d 0x1a641f287fd1096 0x10b407b80f90a4a) (w 0x9044718387071a 0x1a8c1038bef0bc6 0x33cc18d832f0b0e 0x81e1b789090aa2)) (q (w 0x20aa162c6a30589 0x81e32a82c5040e 0x401c77d803d08a1 0x1d3c63283150b5a) (w 0xc6c15d83270656 0x24243518c610912 0x11c4523442d86de 0x3b1c3aa87bb0ac2))))))) (q (q (w 0x238c1c686991182 0x122416282071162 0xdbc63089090636 0x5c32a80ed048e) (w 0x21c2c3802d0d46 0x187c0c0814e81db 0x3b4c12242078622 0x16cc0e5820710fe)) (q (w 0x5c41684f50836 0x3b403d8087005a 0x72c1c488248397 0x1a220e5c02d01da) (w 0x11143e385a301ca 0x9141898a8d1726 0x106c2d986a3081a 0xe580f6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10847144930335655264275),(3,69521167682665951664021557),(4,7933059324528877953064),(6,983093),(11,131951596478517),(16,8301904128510815764552),(18,8892371093252379959336),(19,990909026278645893),(21,139103321989303),(22,5608368700841490030617),(23,120960574595205),(24,8892344063958034096168),(26,170161456459304728462840461282468753145876),(30,39034340671495),(33,2028456387322138450370251194540036),(34,553998285208625172),(37,2040039),(38,62266800977612557794877584),(39,100609676443681),(40,139103321989175),(41,2068959301668795535373010177687591),(42,1139534415212847257),(43,126457260597391),(44,67705675718117653263867952),(45,109414159147143),(46,7932969202501906923550),(49,9335133426783810166805),(52,20771459333908819869865572055300554793),(54,4564074539419353143196279424491545),(57,982955222011054372602490724383),(62,8120885333),(63,7858875987482875699241),(65,1080991469421314214),(67,67705454168032087378403353),(68,8892235973166648926343),(69,84122438541352),(70,905329638645112967),(71,110510717607976),(73,10603651097),(74,5111763977345156036496301869244576),(75,84121834528808),(77,819742001989165110),(78,84122371432488),(80,110510650499112),(81,110511187370024),(82,7379346223155702169641),(83,7858979576872180686908),(86,77380144799407923139190943),(88,2068959300762027352157247196250116),(89,831929559901807478700528697409),(90,1153027618150424628),(91,67103020796430335752716433),(92,123709488275657),(93,18135842856281024290144260),(94,309516143203366866930568339516),(95,8892344071655152689311),(96,77379554494589265062920351),(98,68721691582487),(101,37480242570271408387440670),(104,8301958181607116439685),(106,67073900716079),(107,515045321926098099812703469702),(108,1044962112981884950),(110,64987585124560023427915816),(111,180757381578521801160367742996),(112,9334921796638550655048),(114,170159794721428947878393060096567259938841),(115,240182432915896197014760923157),(116,7379409264752982679605),(118,45942944668496649072738329),(119,19647000108274715887550470),(120,309518862954356540180059725849),(121,562979093499682854),(125,1824004580007124998),(126,2535581006037759986442620721414164),(130,123708011151414),(131,4021678473083544305710),(133,309504657079761810266274299910),(134,1139543211977056444),(136,139102583701558),(137,1013427027905290373),(138,1117010369560313872),(139,4706091021332959424652918833717288),(140,309521885637853974523158036512),(141,60480052248614),(142,954845044417790005),(143,20771459301727517779307730661254832149),(145,123703380148278),(147,2535581002411609716897239322132505),(149,18611220419660878860834362446597111824),(151,1013427572224737344),(155,109959484964936),(156,1787976884513071108),(157,2398324456701556940804),(158,10773348923201055662101),(159,47833118335007),(160,47833655205895),(161,1393949038358148799784198895129860303652855829),(162,1148624504962020587629576353270351408063037464),(165,824242854582886440),(167,2535437389880744603344391999913988),(171,7933059324530891366535),(173,12953264180),(174,123709487833235),(175,623994323798630742484820467752),(176,4575287961427445661740),(177,968387732828315801),(179,37479061875050856176795668),(180,1967616584337292349532083813761030),(181,68176163889199),(184,562966997529427976),(187,9335137992515239993397),(192,116558433525781),(198,132506789158952),(200,19647332235247982129389591),(201,463926292661289037),(202,968376734893375635),(203,68726389661775),(204,14905532228587726839871),(205,1013428127350202518),(206,37783027504065619404734508),(207,2072790),(208,8855477612803018793106),(210,68725986992159),(211,2089268948068857863490215463821332),(212,722987208043732520057752944644),(214,68724644716614),(215,9297717512285737893918),(217,954846692007141400),(218,62129319690278),(220,64987621986540568259362870),(221,4612149937022662254612),(222,8191075032088595030158),(223,569519521387264314457717989526),(229,55011733062078481043988505),(230,782415583890212866594286411796),(234,436884902009708561),(236,132506654728232),(238,7932816108158431928453),(243,31133160620332525237403679),(244,8301994200505510928424),(247,8322211925),(248,19345137664825822487609374),(255,72544072604074083079348264),(261,100615381196903),(262,1085494518219399369),(263,2535578528345141326569956111196201),(264,2398324456701556891652),(265,37783027504060120504393772),(266,563017027187785773),(267,42540184500305185039403686236934930564),(268,7121267437711665987636),(269,76473450466227646342176944),(270,596756620619713267872695754793),(271,574473093125196682601888653352),(276,463901001746030617),(277,309516143203366866930232631321),(278,30240126918663),(279,56631627276335),(281,508963386298834964),(284,88859811120687052333850660),(285,40047658859606519154828568844452438056),(286,127005338427432),(287,40047658857132150085922345194024402984),(288,127005875298344),(289,127004801294376),(290,37781293307437064820981790),(292,3800421132487950245908),(293,8486470648441458442281),(294,22016455611834095944715567465403527484908139233320),(295,72846082657524706085961887),(296,168797002947956995498287926625187227811844),(298,123627312153226566145671193),(299,68723839295520),(300,8855477612803018834121),(304,76472860093842898354962591),(305,255033179546553311831286497284),(306,1013426472713093184),(307,1044931881714614312),(308,8560081975006121230376),(309,1044926384022028328),(310,1044931881714384936),(311,1044931881580167208),(313,170161456256458345575906595051218632245268),(315,1040449724912705671),(316,37783101264018116448829484),(317,2535578528344846124611685222547476),(318,309518863138878033458666840084),(323,563003284097769497),(325,328069422631220418712865083163335186432025),(326,16617074100696583481937785751116873732),(327,16948833462204113462208488191410880516),(329,1819522976518250549),(331,20605265254757590612144890360604459028),(332,1026924629963341877),(333,3763527634444456624153),(334,14228070487),(335,414377898519330841),(336,123709486972958),(338,30831187361287559513964575),(340,6912614447),(342,454899300049461268),(343,4612194980714175127593),(346,508950742049398831),(347,70126184003809830262341765),(348,77379554458557169306640404),(349,68723033874452),(350,4612172460519162552345),(351,8301994200505913647144),(352,113260906135695),(353,33853686476853956952924182),(354,309518862880569569382779650073),(355,864777998262861879),(356,1783494176009527342),(357,8892344059559316553780),(359,35737282355232),(360,1819522973162725429),(362,7584145478),(363,2515291157006218592125591841046534),(365,1157557610485874752),(367,4169423563558169780264),(368,869291495844192317),(369,292768063391260689),(371,4868350293625306349178532969783313),(377,7583948862),(378,14290681738965079227760131378832801796),(379,132503634845736),(380,8264699838659572441128),(381,30226466282644251840389124),(382,309519165702428367590812663852),(383,574473094121325366181831811112),(384,132503030833192),(386,558513431587323951),(387,309519165112037977241415942164),(388,132504104607784),(389,132503030603816),(390,60479314239508),(391,8855301951524280041616),(395,32989308706842),(396,549493036313665555),(397,68723839303727),(398,272377942098461814094416937000),(399,4575224923128833949726),(400,123703380312128),(406,255042851727963566798520131605),(408,4612122915424830742553),(411,8302039252440206442526),(413,4612190477667256229913),(414,309519165370229344977742381060),(415,67707668218673696745103400),(422,463914746983424007),(423,139091777888277),(424,126458199507046),(425,53330676473881),(426,8523364146484884848772),(427,495431696695697428),(429,8855477597408379461672),(430,436889297707237393),(431,860291444891828382),(432,490921499461754888),(433,382841706414252057),(436,2535481955722158877038137397420052),(440,37782252628212985899696158),(442,563005485335814217),(444,1139534409105047616),(445,4575080794194916524076),(446,37781145719973126506618905),(447,1085491218207727668),(448,138552692973661),(449,7933054824775393484853),(450,138551150108725),(453,4888617851880151889480084091215902),(455,250090185171618751255503347753),(456,279800140950478195901725876244),(458,1044962119424598056),(461,46733271146501),(464,252570296084630703747365077017),(469,4575229428927484772384),(470,13503579673488310149152),(471,807167736100484485985459273753),(473,7933059324529280753704),(474,8523220015354293174312),(475,1040432130981879958),(476,1393944954803531409248957000023845023508635666),(478,9445818456958974992544),(484,62129655119919),(487,983035012037616763796959420434),(488,562985690569449504),(489,139103255052384),(491,309503447969474755998441988100),(493,37480869732537321430401070),(496,309504354626945978824179089438),(499,68726255165485),(501,118781573913544846685339688),(503,382849953690755077),(504,9298113859840010592280),(506,37783101263996123733024793),(510,37480832969660160476160058),(512,1783492530165039182),(513,17115534611498047742306578086584590340),(514,1819489987142688800),(515,247606143699950350403966803974),(517,222659359653964),(519,4612194980716322824244),(520,8117526771316441645188),(521,88514981249040),(523,4169356017261548478489),(525,68722631188488),(527,508954591547760647),(529,309511305987302251089151295506),(534,309518862437811678968440627220),(535,802215371701812099755593318425),(538,3691421743),(539,963886880704634934),(541,69823399006939383589814312),(543,968390481539768373),(544,119989651124386389173518340),(546,110016861775403971802210345),(547,7416460387133629464615),(548,2535578529856446125490790591701017),(549,558481541857452052),(550,252569994295902161458660843524),(555,8523364146484884414533),(556,105561505374261),(558,563009331411722260),(560,56628003282952),(563,37479061852533957752897556),(565,4169401049958079438853),(569,224306412503116),(571,143617669242685874627529613333),(572,34088551882759),(576,55531041890309),(579,1393950399487636765947656400258181032044732441),(583,563003285842649141),(585,31132238170519606145581081),(586,68726255427661),(587,378437858284409979196753579760189488308230),(588,1769943792292634630),(589,8892371093253386739845),(590,68726255534125),(591,216195324518277127),(592,7895918079572175093792),(593,968384433085481113),(594,8389271631),(595,563012082338471968),(596,959354691828908166),(599,105014568083509),(601,67707778710023792789028917),(604,6510092319),(605,2271788349465137299205109686861832),(606,563005483926495240),(607,12215107709),(609,68010010412647419955290152),(623,6815169433920379027678899676250128),(627,2072676),(629,77380144799411771429888153),(630,6715326480297388318774),(631,118209782161533),(633,2029380561430840123417),(635,562979093835259945),(639,7858875984734096629801),(640,968387183273828502),(648,11145087458782325215402816682407229950603907186692),(651,20771459311630735788407439703673217049),(656,1071912793118523432),(663,1876020),(665,1035953267010314340),(666,118211795820640),(676,12885925943),(677,1040449723704746024),(689,1567320846489067604),(690,12214837313),(691,12839492372788973043793),(692,3210026235790281318447),(696,309511307057267455508441448472),(697,16711131249),(698,309519165554809374606010613785),(699,5192893615457531258773836353708072),(702,563003285440184340),(712,309514329667076999896604573728),(713,7858875980883390013481),(714,558481542260047916),(715,255031667983396377978766172164),(717,123159597318240),(718,309512516093763032629580759065),(721,213861857525859),(723,508960090381033489),(724,1472739207469973580),(729,562979093499682824),(730,55529901105197),(731,711625369664790569),(734,14499703845221684592716),(735,3800475183379724541977),(743,1035914779405230121),(745,8892375605649576943782),(746,1040457421293019176),(747,8781695141207319584934),(748,127005874642984),(750,128108608659496),(753,132506789404712),(754,7932924197848358985831),(756,128108608430120),(757,1071983720276615208),(758,1360485669730347099899032106072221965416079364),(759,7382474811),(760,307039657481177570463130697748),(761,3800421134136882143257),(763,436862909226819591),(764,10268180532),(765,62129319632927),(766,1248992833438049501638591117003432317711269913),(767,1040449723704688772),(778,1842007985279541280),(781,20605326119328444036092139734431039492),(782,15053106167432971141196),(783,238718270792998917),(785,3099219650765100589062),(786,8412728730129971986462),(787,4612118413475276505148),(788,207992666979528472166138044437),(789,1015895),(790,37783064393046317899284526),(791,35738087759892),(792,968380033428299924),(793,127005875159080),(794,463918594066161686),(802,463924641380319239),(804,9445746381770938777753),(806,527410819413735861554096963614),(807,250085952824341857444951171092),(813,22542538678277),(818,247613700187344257582085865478),(821,711647910324084761),(822,53332153114656),(823,7583834159),(824,77380587593335931865243849),(825,14363033724),(827,508962289740341333),(840,328791911534084101),(843,16911966263),(845,103363288014900),(850,802215371738732613350342164484),(854,1393962651314624340517837726606550369967652908),(856,30240126787606),(857,227806962269857431056342564888),(862,1139528367697559616),(871,4612140935321770827796),(872,37782252628212985899614238),(878,626470506219336878835113705648),(885,213856219611140),(886,454910295165779973),(887,216055242866692),(888,218254266122244),(890,213858904293420),(891,222652312633348),(892,3318039),(896,20771479616322655425964912011175411718),(897,3318025),(898,106115154411670),(899,819690320177823768),(900,9445746381770133381279),(901,4501496501875354517541),(902,3318029),(903,3186959),(904,270246217769164845),(905,4612176957519572533273),(906,3318031),(907,26297235877333742808776708),(909,4612194986215491715130),(910,2662677),(911,7933005262641651941521),(912,46733204037657),(915,463926289104052231),(916,508962287391113247),(917,3318043),(921,3318049),(922,3350817),(924,8855477612803018793113),(925,3252517),(927,3350821),(928,3186983),(930,3252519),(932,10322937016862058678005275367776053763666482487302),(934,216057927548972),(935,217707194990636),(936,4169401056554209501209),(937,222105241501740),(938,224854020571180),(944,3350833),(946,216060075294796),(952,3350845),(954,139103322218702),(956,8892344070555909496992),(957,25995041347460474903707669),(958,486444288650321940),(960,532539),(962,562980193548214313),(963,3318085),(965,3187015),(967,3252551),(968,3318087),(970,222657145061452),(971,14942268070955837972498),(972,217709342736460),(973,14647120165776485146642),(975,218259904036963),(978,3318097),(980,224307217989731),(981,222108194734179),(983,37936372719621),(984,382835107062423557),(985,292763115857379348),(987,252566972018359216770139103300),(988,3318109),(991,8523427204579470811176),(992,8892371098750474723463),(993,959377234770149510),(994,138542827675701),(996,563017029805056045),(997,14646962521644095184916),(1000,18135842856281025699545094),(1003,8892362091551219982469),(1004,212951378718396210411173224454),(1007,62129655259183),(1008,47832447229983),(1009,35738154696735),(1013,968374535534575763),(1018,8892375584755567099944),(1022,1044962120432017448),(1026,62129319837743),(1027,8560194582591139160104),(1028,68727664771117),(1034,1026875694917255192),(1035,8301994206005082398760),(1038,463910897015136263),(1040,67077122310191),(1041,58034601211620937035071528),(1053,272377941655830038214613516332),(1054,83017289097269),(1067,963886881375723584),(1068,64080448001949290688151607),(1069,594281345077177175467853406214),(1075,7121262956101197283358),(1076,37480722248663321169739820),(1077,722987208486467894123423760388),(1078,508967237811183693),(1080,139103254085719),(1082,443777057683087131073410541561476171431961),(1083,3726625148993387438100),(1137,1024062),(1138,8389058591),(1140,1744497695367796120408100035559442),(1141,679998),(1142,905307647540011142),(1143,382838957635182617),(1144,382838957366747161),(1146,8523364150336397279385),(1149,436889297707253777),(1150,3691241494),(1151,5838888982),(1152,34088551882774),(1153,2535459675824209056135073331658772),(1155,26296534892061089178263570),(1156,8389361724),(1157,87421443301508),(1159,1013428127551529110),(1160,47833453682713),(1161,9297884160865784561694),(1162,1013397337601654920),(1163,56631627472966),(1164,33854018585810625662386222),(1165,869283249036984350),(1166,60754167814914396110782494),(1167,30829748429675369062522886),(1168,563000535318700052),(1171,77380144830927622167199917),(1172,255045269948452086596138844164),(1173,127008023060630),(1174,1024110),(1175,8389255183),(1176,1783494178157273166),(1177,123709487833241),(1178,222852783929048800919285923860),(1179,563017029201076269),(1180,8389509182),(1181,9335137992517187502281),(1182,37783064393050166793789465),(1183,8389140535),(1185,67077792981023),(1186,30240126828564),(1187,68010194902618253036880031),(1189,896271856888782856),(1192,901171),(1194,68723436593188),(1195,3320765255823988736044),(1196,968384434159108228),(1198,959367336682528904),(1203,7584145470),(1204,1044947826982305928),(1207,238718269719232517),(1208,56630687809575),(1210,959354691829022760),(1211,7822144650911939199040),(1213,1013428126947205273),(1214,745534),(1217,563012082606972981),(1218,2271810629665761341916591599796233),(1221,562985691106353184),(1222,4612235519709502054408),(1223,1044962120431878206),(1224,67623522172948),(1225,5838921759),(1227,100615582834820),(1228,72846303851798961427906600),(1231,32989040254996),(1233,117108257235078),(1234,7416311777694326096017),(1235,905329638242435217),(1236,8389492796),(1238,35737819299878),(1239,35737819324454),(1242,292763115857453076),(1243,35737349390367),(1245,247613700187312731283102154756),(1246,62128917176352),(1247,32989040255012),(1248,30226466255621554296102916),(1249,4612140932572992053300),(1250,34088551882790),(1251,463926291520200745),(1252,116558232870965),(1253,436896997912944648),(1254,454892702644117542),(1255,4612140935321771122740),(1256,8389492828),(1257,54431530385428),(1259,328793011515498503),(1261,9445602264932790042685),(1262,8855464076159572877366),(1263,633898146676441616215547707565),(1264,53882311630898),(1265,360328107062009881),(1267,47833453879321),(1268,563017031214440493),(1271,62128916733969),(1273,2039860),(1276,563017031214342189),(1277,563003285440045109),(1278,2089338270595290063989420543066116),(1279,2535603291981335092664600063549460),(1280,68724778934280),(1281,454910296508121096),(1282,328801260268757017),(1283,56630687965263),(1285,8486470657789723353222),(1287,68727664648261),(1288,1013429777355866313),(1289,328789163828887577),(1290,2535578529251208416403032958664724),(1291,382836208453320729),(1294,68724778934340),(1296,8523296573793340145704),(1297,11953940570858649591812),(1300,802215372033894032627111985156),(1301,8560194564996805632040),(1302,382843355278901268),(1303,382835108740366361),(1304,72846340961486832418758792),(1306,117269936793993214347771920),(1307,31133566480214698580189191),(1309,309515234996215998633901981700),(1312,4575080794195117850661),(1314,20771134768315858466097421907279626286),(1316,30240126844950),(1317,1080950779504222263),(1318,328785314934104086),(1319,563017031214735452),(1320,238708374114467845),(1322,4612140932571314167849),(1324,3726571094801937383449),(1325,68725987041312),(1327,2029380561430907093001),(1329,14942277077601376845828),(1331,67625669918740),(1332,14647043595785652609042),(1333,1153060607929049303),(1334,563017030140862524),(1335,33854018585804027250196524),(1337,127006345191464),(1338,959367336682528915),(1339,116556621946973),(1340,8187813919),(1341,8301994206003068969000),(1342,56630687899670),(1343,4612149937022662271020),(1344,8892371075659052679208),(1349,37936842579973),(1350,68723436593172),(1351,118210789040275),(1356,60480052568102),(1357,13356163207),(1358,68726389481519),(1359,4612149938672131063852),(1360,131957435981998),(1361,4095641104608263618604),(1362,56630687899686),(1364,1139534414206214216),(1366,62129655570480),(1367,62129319714871),(1368,1139534415010627648),(1369,76170812957737546322190377),(1370,255041945107399344019871178777),(1371,309512818251381413798393987076),(1374,563012082606833700),(1376,309518863434048459936100737077),(1377,29319771890897935279529992),(1378,87971199107205),(1380,8892290022962065776680),(1381,508946894630821896),(1385,37782363340203724858834988),(1386,1024047),(1387,109412614987874),(1390,1080990368634101844),(1391,463918595878494230),(1402,499771),(1404,50583239565331),(1406,56631627399206),(1408,8389140511),(1409,15089995133836673368108),(1410,8892371098750475092104),(1411,9445746381770133438623),(1413,67077591801911),(1414,8892371098750474584199),(1418,454896551270432809),(1421,4612194980714644938793),(1422,37782916774043436552929324),(1423,3136320334185749331972),(1424,508960089106317320),(1428,382843355748802580),(1429,31131979875570177766735876),(1430,1787959290313760772),(1432,1837530776884428881),(1434,85232664893616318113366034),(1435,499953440211329074),(1436,7382483003),(1437,901211),(1438,1837530777756901457),(1440,2515258979331090100191407926362156),(1443,1071984270166909129),(1446,3691241497),(1447,118210453299254),(1452,25993897505195122300600324),(1453,37480722248671019093557292),(1456,47832917008403),(1457,34088551653395),(1458,507963),(1460,118210453495967),(1461,279807697290302658488111005712),(1463,53332421550148),(1464,53332421550112),(1466,4161134631),(1468,14647097623035846582297),(1473,122060220391556),(1475,4612100384781706362926),(1478,1004420928229703839),(1479,122609976574111),(1481,68725651234869),(1483,563012082607079492),(1485,15089684372816524361732),(1487,3726625152843020312601),(1488,391843407506776071),(1489,1567320846489067599),(1490,483359),(1492,982941922646356913473246666773),(1493,118210855485512),(1496,68727060865084),(1498,68727060865116),(1499,8187682863),(1503,33853465129440271045066768),(1504,33853243727977340482420752),(1509,222855504012178968679329153063),(1513,100616455241779),(1518,33852284393686771224117264),(1520,127008492937417),(1524,210467337800197694562903515161),(1526,68725986992160),(1529,68726725288027),(1532,1044962119425335471),(1535,30830486416546752706707495),(1536,2662705),(1537,56631425687559),(1538,968380033428299912),(1540,59380540940324),(1541,127008022913159),(1542,118210990366855),(1543,68010194902612205722927263),(1546,563005484866117705),(1549,59380540940356),(1550,55531578957860),(1551,787366741281572059507386073118),(1552,8560329699926614810760),(1553,8892371093253386739848),(1560,70126110207819738898301060),(1562,70126110207823587592184006),(1563,7382507551),(1564,62129319714847),(1566,923348437818286213),(1568,8389533799),(1570,131957436063918),(1574,56628540227631),(1575,463906499438460975),(1576,53331682910233),(1577,2089231806845254059076751080964100),(1578,56631426162767),(1579,463924644199129120),(1581,9445746396066402181280),(1582,88255311515560969450618884),(1584,563017030878896181),(1586,33853944789819433645621292),(1587,100612898086999),(1588,53331213426705),(1597,1002760449472315026431040233493),(1601,69521167628600769326006420),(1602,8486515702033475092617),(1603,122060220588185),(1606,7584145459),(1608,1035946125218201734),(1609,7416311780993062330500),(1614,436871705521192977),(1616,824227458198462537),(1618,2072628),(1620,8188207183),(1626,175654130839355399),(1628,67077793103919),(1631,9445818456959444656288),(1633,35737819299862),(1639,62126769299473),(1641,77380587498685011130130452),(1643,14647165178680061501444),(1644,14430101654),(1646,7416307274094698725521),(1649,30240126787609),(1652,29140346839060),(1654,10805321820),(1655,53332488216601),(1656,968380035039068307),(1657,35738154688537),(1658,1031445275242733716),(1659,4612122917074501034037),(1661,35738154885168),(1664,35737819324438),(1665,391848905400557593),(1668,1080991469421576390),(1669,8892375602350102446216),(1671,905324141154082951),(1673,382836208453361669),(1676,1008928926910234782),(1678,123160269267102),(1682,131957436039345),(1684,88859848212345678522023942),(1689,454893802491289620),(1690,123709689569481),(1693,47834258989081),(1700,47833118138390),(1701,2069028632356399463574783756935207),(1703,14832083004),(1704,292756517445337105),(1706,19647295310230786880356356),(1708,968374535937269895),(1711,9445746381771072995481),(1712,9961593115210722435078),(1714,328785314934104084),(1715,391851652703002645),(1722,53332153065504),(1723,14026547232),(1724,563012082606809141),(1725,8389533775),(1726,1040449724912705683),(1727,9445818460808271995045),(1728,9335137996365679403184),(1731,463926290647785513),(1733,7382458423),(1735,454892702778163205),(1736,463893304023654407),(1737,47834460512281),(1738,3210062261837581459476),(1739,463918595274121235),(1741,2271751207637107473949635981131780),(1743,50033617788953),(1744,495452590638293065),(1745,391843405828882440),(1746,10846928735012546469897),(1747,5838675987),(1752,88520954478622),(1753,328798508603834385),(1757,47832447107097),(1758,1013416029299310728),(1760,54431664300057),(1764,53332421533776),(1766,7583981647),(1767,37480242588286357860892692),(1768,1157564208629153856),(1772,1040455223679312073),(1773,60478978252825),(1775,123709689569425),(1776,6510190624),(1777,37782510860102123085201440),(1780,1071983720276877513),(1782,716156463458975889),(1787,483383),(1788,21762140573662811898560516),(1790,17531416839961858464342022),(1792,1080950780377038903),(1793,56628540252207),(1795,454892702778335252),(1797,563003284903239712),(1798,116551789518869),(1801,3542193743102302847003),(1804,37782363340203725060235317),(1805,47834259382345),(1807,2069055869756940962659333069717544),(1811,990909029500002437),(1814,391847256133115929),(1815,3726656680787848798228),(1816,963883583378350217),(1817,81917307691044),(1818,454892702644117512),(1822,463904850171043881),(1824,328779816906178577),(1826,1044962112981942327),(1827,463918594066292761),(1830,120410952949910),(1831,508929300431577105),(1832,3800421132487614603289),(1834,14647264289761727758386),(1835,5838921747),(1836,968374535937269896),(1837,35737349382169),(1838,97311141625911),(1839,4161200166),(1841,855784545655709849),(1843,55531914371117),(1846,240188478282967622498522669102),(1847,56630687899710),(1852,436884902143983641),(1853,122105234316143551899140102),(1854,68726725238869),(1855,328789163828871193),(1856,1035941177416278183),(1861,7382507575),(1862,463906499438485545),(1863,162179173105668),(1865,60480052453449),(1867,382843355748802585),(1868,56630687899699),(1869,34156176249234388490338350),(1873,117107921231941),(1875,2089231806845364757556692634509333),(1880,8188125263),(1881,802210535703367721661031981077),(1882,30226244885681618611650564),(1884,56630956449865),(1886,123705863905344),(1887,436889300794343433),(1888,382819713698390024),(1890,454917444138770437),(1891,563017030409134125),(1892,436891499951816712),(1895,7382507579),(1896,7583809583),(1899,563017030409297997),(1900,62127776325680),(1906,68726724976693),(1911,29139474259987),(1913,30830818381368988665061396),(1915,222105711403052),(1921,127008694264015),(1922,67627347927078),(1923,62129319632937),(1924,2089231806845254059076751081005060),(1925,4575080794195117850668),(1927,56631426015279),(1928,959377231817392261),(1931,436884901674164241),(1932,123709756727446),(1934,9482765964655509372982),(1935,391835709247488007),(1936,319781964573900807),(1938,139101643374664),(1939,1026880092225478676),(1940,59927746158624),(1944,8389255239),(1948,2072660),(1949,8388993063),(1950,68725315878991),(1951,2072663),(1953,127558852591655),(1954,1744996),(1955,106113677393950),(1957,959295861043830804),(1958,62127776047141),(1960,106113677860894),(1963,10847149433936289382440),(1964,30527590793274302167826436),(1968,1819489987679658030),(1971,1026937271394009175),(1972,106115154362527),(1975,88521357598736),(1976,88520953937936),(1981,3763527634443584086020),(1983,37782658352987170354176022),(1984,6107619350),(1985,47832447205383),(1986,123705863905296),(1987,436884902144081945),(1991,117110202990646),(1992,88512363937800),(1993,2951807851951936446485),(1996,30240126918697),(1997,97926681115942210632744964),(1999,454896551404675113),(2000,118210788794515),(2005,436889300727111688),(2011,56630687899703),(2013,1744948),(2015,67626878033993),(2018,238713322386694149),(2019,1648384541343924302),(2025,824242854381551748),(2026,1842001386330562566),(2029,3800421132488487018521),(2030,508967238280781841),(2031,7379517341246689820694),(2034,56630687506439),(2035,62129319895062),(2037,79171347292193),(2038,1040449724912951449),(2041,414377898989232148),(2043,1117010369560707136),(2044,8302021238599640670361),(2046,283760315320401964),(2051,1787969185918369801),(2061,563003285909700633),(2062,118209782268051),(2063,247727118711201797),(2064,1787946096174227460),(2065,1751935993403244575),(2069,14363033721),(2074,68723168157741),(2075,562985691106377760),(2077,1745020),(2079,56629546967087),(2085,8560302679977648242821),(2087,14647097623035779424273),(2089,1010196855121254340687550840876),(2091,68727664812109),(2092,563012081197359145),(2094,1139536058171293783),(2095,436884902009765913),(2096,4169369530259655286828),(2098,4612194980715181809705),(2099,127008022667399),(2102,139104327958615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7c0908f910779 0x60403d882700da 0x20b4072817101ee 0x21c01680170caa) (w 0x72c19780ed00f6 0x38d41e083a080db 0x2424244838d18ca 0x1b41b78c6111c6)) (q (w 0x16cc20d81cb065e 0x5c32a80ed00f6 0xb0a036c02d0d46 0x5c32a88250266) (w 0x4b4161408780da 0x3b6546824481cb 0x176441941cb8576 0x21e043806d040f))) (q (q (w 0x195407280f10515 0x3940a181ca848f 0x3c403d841b00fa 0x21c1238587001a) (w 0x5c32a806d005a 0x396546842c810f 0x22cc77b8ec70b35 0x1224471828718f6)) (q (w 0x1a8c630836f1212 0x3c632a82c501ca 0x1a1c7c08e1b0c4d 0x3bdc4c5821502de) (w 0x238c1c6842d18f6 0x31841b789090912 0x3c42c381438d46 0x50a078c655058a)))) (q (q (q (w 0x340c078844900fa 0x5c32a806d010e 0x119a016c02d001a 0xd941f1406d9bee) (w 0xe2c48988bd11e2 0xb6c2c38ce302ee 0xbe400b81050612 0xc447534087904e)) (q (w 0x1a242878a9e81e3 0x98c51d85a106ea 0x40d435180f10d22 0x2742082c311189a) (w 0x1154266858918ca 0x2cb40b98a8b1b1e 0x1d3c07887cb020a 0x37dc81a8311189a))) (q (q (w 0x24b42dd89e08287 0x13443ca8c6513a2 0x363c22884550832 0x2cb40b981db1516) (w 0x1d3c08287330f96 0xc446268a8d0ea6 0x384a082cce3206a 0x362c18b84890c82)) (q (w 0x3c41b58ee51726 0x40d40a181050206 0xf620a1c311189a 0x1a141c3832706ca) (w 0x72c32188211272 0x50c18486a30826 0xb41ae80170caa 0x382c0f34173810e))))) (q (q (q (q (w 0x1a8c75881c714b6 0xaec546817302ef 0x3e4a0b9c087005a 0x91e2668e0b141e) (w 0x2b02131c6431259 0x3b945c985550772 0x29a2145c31312aa 0x1554196879905f6)) (q (w 0x40c75883e70f92 0x1a8c12380f901fe 0xb0c0bb82448587 0x40c75882630516) (w 0x5cc351824701f2 0x195401680870286 0xb8405d4143802e 0x5c403880670576))) (q (q (w 0x190c1d3893882e7 0x5cc0e0836882ef 0x138a0b9c1770576 0xd3472081ad094a) (w 0x1e9437b90210842 0x91e0bb87530e9e 0x314a0a1c143105d 0x41407f80f91bee)) (q (w 0x19541888c4d206a 0x3d1c4ed41058b0e 0xe1c7878685064e 0x161c12286431272) (w 0xa2e15d8a8d0dbe 0xc24145830902e5 0x4843824173820a 0x1f941238e410502)))) (q (q (q (w 0x3d1c0f68825174a 0x3fc07c882b077a 0x1b7c08281730206 0x19540a18587105a) (w 0x209c043802d002e 0x4162e08356810f 0x1f2c8038a8b08a2 0xa241b3874f18a6)) (q (w 0x25144cf89af16c6 0x50e1888c4d0726 0x168454c8b371cf1 0x1cec3ac886b05de) (w 0x5ce3a7874d1bfa 0x7b615483971cf1 0xd9c18a80eb02e5 0x36cc25c80df16b2))) (q (q (w 0x19c3d981790286 0x7b40e9817f00e2 0x37e0b586ca80e3 0x69c72d41738c86) (w 0xa8441741a7838a 0x50c0d38247905a 0x1954016808700e2 0x7b40734071802e)) (q (w 0x27f43c383fe81cf 0xe3477b8ec905ea 0x40c82f8f87130a 0x7b40e980f901fe) (w 0x3e6a0a1c0e70972 0x1bdc80384210e4e 0x3d840d3c74f0f0e 0x3fc081814306ce)))))) (q (q (q (q (q (w 0x50e0f681d301f2 0x12643a18ebf1a51 0x24a40be406780ce 0xa0c192868500ce) (w 0x39c0a1836d20be 0x74c07c80ff0972 0x11e46aa819080cf 0xc4462683931986)) (q (w 0x3e6a073c0f901fe 0x1e1c37b81438842 0x3bdc4c289fd0503 0xf1c1e6816b071a) (w 0x1d643c0874c8517 0x138a161c3c505de 0x11447cd83e9122e 0x1e9437b8421069a))) (q (q (w 0xaa416142c58f0e 0x5d41628ef7078a 0x3fc081828b039e 0x69c3a942c381f2) (w 0xaa40b583ca834f 0x190c36542db834e 0x5d41df82c51ec2 0xb0c1b382db039e)) (q (w 0x19c07c80ff0206 0xb161b382da8587 0xb0c1b68cf3048d 0x21c038806701ce) (w 0x19e00b8655005a 0x33cc14380e7048d 0x21c03380e506de 0x19e00b8655005a)))) (q (q (q (w 0x1c61888c4f1e11 0x39bc34382ab02cd 0x10740dd852b154a 0xc8443888ce810f) (w 0x29f4320816881cb 0x3ae46cb8fe51d26 0x39c11580e481cf 0x21e006807d010e)) (q (w 0x18aa072c1111119 0xb1414541118376 0x1a1c0218ade82d3 0xf3414183251812) (w 0x365c0b4836d1e52 0x1f4073822b01fe 0x29f2021c00d083a 0x21c088804302de))) (q (q (w 0xb400b80670caa 0x19e6748f0a8087 0x1a14043caf5064d 0x39e40e8c0317ba) (w 0x39c088c5950fa1 0x7d46748e7e81cf 0x74c07680e682d3 0x5ec6b2835d038e)) (q (w 0x1ec230822902d2 0x5a4210811081cf 0x284a076c07b08c2 0x1f4407683c3020a) (w 0x11840b48d650842 0x1a1460140ed80f6 0x1654082c7d1064e 0x1ec0bd816908c2))))) (q (q (q (q (w 0x138c5d18af88223 0x20743d786f11f36 0x1d3c3c387a50f72 0x36cc3178f610786) (w 0x278c502847f0222 0x39c3278d6501da 0x5a41148461020a 0x912073c07b02f6)) (q (w 0x39c1b7836b02e2 0x5ec1148461020a 0x5c32a816900f6 0xbc2073c043005a) (w 0x2074393842f1802 0x163c5ac82f509b2 0x69c7648313174a 0x8a403d8461149a))) (q (q (w 0x41659584ba81db 0x974088c5c10d89 0x108424c875905e2 0x3e423081050d56) (w 0x20720b4c07b01fe 0x1e24375876105e2 0x2bd458a8f9b0efe 0x744082831302d2)) (q (w 0x3e407f810301da 0xa02076c07b08c2 0x1ec595875314b2 0x41607c80ff0206) (w 0x3b40818ba50195 0x118411481050caa 0x1e1c0a140cb80f6 0x11143e387cd0dd6)))) (q (q (q (w 0x32c1b58b93162a 0x40c32a81050626 0x1ec23080f901fe 0x1a040888f9a8197) (w 0xa147ea83250f12 0x39fc6c8825b1812 0x40c06581f506c2 0x39fa065c07b01fe)) (q (w 0x1e0408281f505b2 0x39c03d84610196 0x5e021802d002e 0x281c7ed847f1569) (w 0x10c00b841d13c6 0x3f1a00bc801005a 0xb63518fab1e62 0x10e4cf82891289))) (q (q (w 0x32e1b6871119f5 0x8143a781410881 0x3544a28a8d04e6 0x4c22740e78d46) (w 0x4e479884a51516 0x37dc06c8fc70e9e 0x1ab2009c6a301aa 0x18a419c40ed8d46)) (q (w 0x416188839d12aa 0x852088c64120a5 0x14aa09cc3111f7e 0x2f20a0c6a3126e) (w 0xdbc006807d032e 0x75c03c802c817b 0x1d3439787d3075a 0x7f44aa8f9911ca))))))) (q (q (q (q (q (q (w 0x2edc79d89cc805b 0x83c5c941438d46 0x1e406281d682d3 0x3cc44e5872f0a62) (w 0x5a46f18a6f0e9a 0x3403e8ad5125a 0xe3424480ec818b 0x238c4d489090636)) (q (w 0x2b540b4875281db 0x255a0b4c00d00fa 0x4ac560807908c2 0x255454f4079835a) (w 0x1e540b4807903fa 0x1f475c8197035a 0x10740a0841d001a 0x26fc09e899e80f3))) (q (q (w 0x148409ecf0b0257 0x27bc175865f0c6e 0x1cec3a6875910d2 0x18dc29041698e9e) (w 0x4ac0f886cb034f 0x5a42698c511e16 0x122095c74f0e76 0x1634024c17502de)) (q (w 0x2bc11a842713c2 0x1d043c585a31662 0x1cdc39f84dd0e1e 0x6c07c82090a22) (w 0x23bc1928327080e 0x1aac6548ba50626 0x2bc0d38160815f 0x198a057c12b1bee)))) (q (q (q (w 0x4f2095c86909be 0x235a09ec74f0e76 0x307a0b4c8c90056 0x5f44ab90210d52) (w 0x32406384cb14a2 0x21a432e865f05d6 0x1d343b987590e9e 0x20cc1ad81fe818f)) (q (w 0x4f432a882502d2 0x10cc2ea40c9815e 0x229445f88c91106 0xe7c0d783791066) (w 0x18dc2f78b3911de 0x2bc0648df70a42 0x20942ea8830815f 0x10d441985211542))) (q (q (w 0x2be05782a30caa 0x363c0b3847904a1 0x3261888945133e 0x198a058c0b11389) (w 0x198a09ece9b1662 0x151a0b4cdc90e16 0x195c2c485af0d06 0x4f423783f902d2)) (q (w 0x18f436189ef05d6 0x1d343ac87550f12 0x17dc59e8b6a82d3 0x292401d817d02d2) (w 0x1cac59689bf031e 0x1d4c3a7828f1e16 0x3e4058839d0eaa 0x338c064810301fe))))) (q (q (q (q (w 0x12142d341698622 0x3a6c09e85af05d6 0x1d343ac875512ae 0x71c0948178834f) (w 0x2ec0d3897d0752 0xc9c1958685040a 0x69e3a68f0b0ee6 0x21f444085e9168d)) (q (w 0x69c1898086835f 0x21e31e80af02d2 0x17dc245803f0199 0xbac0e885a700c2) (w 0x1d544ab8b31027a 0x6aa01fc74d0eb2 0x4a40be8545006e 0x25f41d481c719de))) (q (q (w 0x1d3437b8773007e 0x17a409b40378ea6 0x20cc0d782410ba2 0x5a431b80870206) (w 0x69a01fc017015e 0xc9c34083131952 0xdc35586c4810f 0x58404380f901fe)) (q (w 0x27bc1ac8b6a806f 0xdc26382f31952 0x5c0578169007e 0x30c2d5848c806f) (w 0x1e5c26a86630d12 0xfe3a989571d36 0x21e32b8659019d 0x2a41fc86830b5e)))) (q (q (q (w 0x1b0c01f846f0a8e 0x1c343aa87890c7a 0x3a6c7ee403f8ea6 0x12b2054cb3b12ae) (w 0xfc02380a90996 0x10401d817d03b6 0x26fc2b1818f1492 0x1eec3958733165a)) (q (w 0x1d4c3a7828f1e16 0x3e4058839d0eaa 0x338c064810301fe 0xe40bf403f8622) (w 0x11e38583288083 0x175a020c04102f1 0x229445f80a98bd2 0x209412088390056))) (q (q (w 0x2bc01f88330c6e 0x229201fc037002e 0x22fa061c8af06f2 0x254419340c9825e) (w 0x99445940cd82c2 0x40c06185350253 0xdc064803f019a 0xddc1934037802e)) (q (w 0x25f43ca86810ede 0xfe13a82f31972 0x1aa41938b031661 0xa9c33086c50d02) (w 0x18fc4368275007e 0x109c02483aa8187 0x11cc3cc8fd50f1e 0x19842638b3b0206)))))) (q (q (q (q (q (w 0x3b4415582b1054e 0x37c31f886d0186 0x5c05780370c7e 0x10424b4037904e) (w 0x2cc2024c17902fe 0x90441240af8d52 0x20b405488288187 0x18dc054c8330186)) (q (w 0x1b14057858e8187 0xd4c0618ecf0eaa 0x14c4d740af83a6 0x34d461040538726) (w 0x11c265840a819b 0x197c330886b0c0e 0xba4035831501d6 0x1be43818049028e))) (q (q (w 0x11e020817f02f2 0x408436380151321 0x5e40bf80470732 0x14c06183570e76) (w 0x11e31787530e9e 0x2a4061c3930161 0x2a602380ff01f2 0x2a431b8c37063d)) (q (w 0x40c07f80f90186 0xdc33780af008e 0x8144184037802e 0x1a4c036822d04a2) (w 0x6041888945133e 0x22c4448802510fe 0xdc41988350d2a 0x40c22540479072)))) (q (q (q (w 0x2094070882680db 0x2be03680a9801a 0x231c44f80251119 0x20cc023806d015e) (w 0x9601b8017106a 0x11e2f484330ff9 0x22ac46c88c51112 0xf946bb846480db)) (q (w 0x1ec45ac80eb0a3a 0x5fc0bc804100be 0x178c34a882b0206 0x249c5c640af8866) (w 0xed42e9853d0602 0x2234428824102ca 0x20a421980af0dca 0x178c2c3800d0d3e))) (q (q (w 0x12e40368833105a 0x1b61dd81d306a6 0x23c0bf815d0cd5 0x34d4610805f0142) (w 0x23342f480631bb2 0x18e45588dd118a 0x6441b3843500a5 0x2be18883931a02)) (q (w 0x7cc1da83011331 0x2d645188eef1106 0x104090805f0f62 0x40c2f1817902fe) (w 0x3e62bd8cbe8187 0x7043fe88831e3a 0x30e21985e30186 0x21245188a8f011d))))) (q (q (q (q (w 0x1a5441580c3107e 0x20ba061c4330bc6 0x30c72d82cd0436 0x18c41488390bc6) (w 0x1b441980af105a 0x960128037002e 0x147428f855920c1 0x40c2268a8b16de)) (q (w 0x18e2ea887e806f 0x1b644880e110fd 0x16042bf811708f5 0x18c45a40af97c2) (w 0x30e54781a080c7 0xe4c4d78221131d 0x963158024822f 0x207a097c0171051))) (q (q (w 0x338c0c085e9015e 0x4bc01288330086 0x17602e8826804b 0xae417802b104d) (w 0x10cc2f487fd1049 0x67c012812f1066 0x187c10840259072 0xdec19341378622)) (q (w 0x1a540c083111f32 0x4de0128137004a 0x4dc02186950301 0x2de2c080b68087) (w 0x40c71786931109 0xc4c6548b40826f 0x38bc09ec32b0d02 0x96441881fd1c0e)))) (q (q (q (w 0x5941d881e3016e 0x20ac3f28751103e 0x3840c08c9d0caa 0x2094413800d002e) (w 0x1a4c6698884816f 0x220c09b86d70aa2 0x4a4015810310f6 0x159a015c695016e)) (q (w 0x163c6f0858d0d4a 0x381c3d486890d52 0xe4077831501d6 0x18547e2817902fe) (w 0x74c20287b90f0e 0xac34a80170302 0x10c419812f004a 0x30f40b2819a816f))) (q (q (w 0x2a3c1c885ff103e 0x34c2cf40ef8866 0x1b4c58287750dba 0x3bc41a820d0bc2) (w 0x10cc41787e509f6 0x7141678be881a7 0x3544069882a81df 0x2dc7068695104a)) (q (w 0x20cc097802b0d2a 0x3a3a015c043004a 0x97c11c849f00de 0x2de0fa827105ba) (w 0x34e44280e1112d 0x1a4c19582910efa 0x1a5405b806d0206 0x2de0fa800d1dde)))))))) (q (q (q (q (q (q (q (w 0x5c05b834f1369 0x20e40158043004a 0x4f414f4025833e 0x20e2015c1030652) (w 0x297c6d14025804a 0x241a021c1331492 0x210205bc1d31b4e 0x2d92097c83f01c2)) (q (w 0x31340c0846702ce 0x4de34a80250622 0x4f631c8233052d 0x16a481f803d0851) (w 0x201426984c7007e 0x5c0c08233027a 0x1a4c069403f804a 0x2a20b3c00d01a7))) (q (q (w 0x4dc34a8017007e 0x134c30d403f9e7e 0x18e40b082d3100a 0x2a464683268153) (w 0x8cc01581fd03f6 0x9401f8f390206 0xfcc18983fc8057 0x271c703877d0656)) (q (w 0x1b4081816703fa 0x1a54114800d0056 0xae00b8025007e 0x32c1e3836700e1) (w 0x74c80f83931a02 0x168462b8874807f 0x51c035831510d6 0x1e4439d87450092)))) (q (q (q (w 0x1d4c3a787030df2 0x1ecc0bc817f0082 0x7b40c081d30c5e 0xfc34a84b90a4e) (w 0xfe00b80250056 0x12645181ef1141 0x139a01fc03f033d 0x940e9849303fa)) (q (w 0x2292015c03f0056 0x14d401fc88f1552 0x31346fb8a4080db 0x4a418888f1142e) (w 0x6a4517407180da 0x20fa054c1031376 0x4de43d888304c2 0x8cc063847f16d5))) (q (q (w 0x2252063c1030c72 0x3840978dd101f2 0x3e601f8137106a 0x1aa462a847f16b5) (w 0xc1440283c90cfa 0x40c11980c70552 0x298c0758a28818f 0x1cdc39e86eb0f0e)) (q (w 0x2902054c1030152 0x27843558aa301be 0xc9c0c986890406 0xc540758eef15f2) (w 0xc32097c5a10206 0x1e3443a86411746 0x1bc437787470f6a 0x1ec4054812f0dee))))) (q (q (q (q (w 0x40c0bc817f0082 0x18e406f813c8153 0x299a06fc00d01f2 0x4f413a8305018e) (w 0x2bf2063c10302ce 0x4be081803d146e 0x86c33c84fd0fed 0x17c431b834b05ee)) (q (w 0x6347ac8e6702c2 0xfc09e88351ba2 0x120409781730b42 0x70406f81c3018e) (w 0x40c29380710152 0xde201fc06d0252 0x1c61e980c900fa 0xfea01fc00d007e))) (q (q (w 0x7c43c3883b08da 0x3c1418240a98ea6 0x1c840e640c7844a 0xfec3c487710193) (w 0x3ac57c851d090a 0x37e08189bb16b2 0x37c5bc876b0191 0x5e40208fc51376)) (q (w 0xb5a020c2290206 0x18e4000806f08c2 0x2a474b40c98466 0x18e406340a982c2) (w 0x58447780a8818f 0x18e411980c9018e 0x704114810301f2 0xfc03681290082)))) (q (q (q (w 0x10600680710a4e 0x118412f831300cd 0x1bc0fd861f0736 0x1e1c51140678206) (w 0x3c2c3a98ff31d2e 0x26ec51740a98206 0x46a063c1031b22 0x326321822502d6)) (q (w 0xe7c363863901a5 0x31c0fa80a90d56 0x8a403380c90082 0x34038806d0252) (w 0xc4c2f84041807e 0x1040fe8e070656 0x1c403681290206 0xfe006803f0192))) (q (q (w 0xe6472d81b505dd 0x5e40bf814700d6 0x10a2020c0010006 0x19e18e8d290c82) (w 0x7140a3896f0d0a 0xc0008dfd0082 0x1d0c3a987910df2 0x106317874d0eb2)) (q (w 0xf46018cb50b8d 0x1a1418a86f7007b 0x1bd439b804110d6 0x5ea020c62f0ea6) (w 0x80401e8b591bf2 0xc9c1958685062a 0x1ecc1b68e5b039e 0x19a01ec04119d2)))))) (q (q (q (q (q (w 0x1d343a187530f22 0x190c1cb86ca8083 0x7c475851c80cf 0xe4c0658a170806) (w 0x10200fc10300ce 0x4bc2d0862f055a 0x40c00f8067007a 0xfc0068f3900fa)) (q (w 0x7e00b80250056 0x3c9401ec0b91055 0x120c0954041905e 0xb9431c8aad0cc2) (w 0x24ec349862480cf 0x20d436982b90eea 0x1e94293882900ce 0x26d4077882f0ea6))) (q (q (w 0x1040818d5106c6 0x1bda033c03f0192 0x1684762812f1dde 0x26d43a9806703fa) (w 0x324020810306c6 0xac00f819f007e 0x7e41c8017004a 0x190c1128f050d89)) (q (w 0xae2f480ae804b 0x274201fc833105a 0x15546e4892d0cae 0x1e7c00186890f36) (w 0xb2417e873b0412 0x267c4a283110576 0x2922020c6a301aa 0xa3c0a78b2d0076)))) (q (q (q (w 0x19e4cf82c9151a 0xc6c783cf1ca9 0x1d3402087d300ce 0xc4415d8a8d0592) (w 0x10635180d5133e 0xaec02082fd006d 0x9ec35180d5133e 0x7c00b82bb0082)) (q (w 0x7c431f892c806f 0xaec546804191c6 0x17602e882c80d7 0xfc40f4037806e) (w 0xdc0c080171052 0x129c52d8956806f 0x2e944de894313f2 0x1a8c01b833b038e))) (q (q (w 0x2a344814037803e 0x2ec466b8954807f 0x49c36881f10f32 0x1a8c82b89f91952) (w 0x2b54471803f01fe 0x3cc46b38d7480db 0x246424785fc80e3 0x415c01f806d00e2)) (q (w 0xa6c56a892d11c6 0x1a8c00b80370662 0xde00f8287003e 0x363c3228081029d) (w 0x40d41888c4d0b42 0x22427e824c80db 0x21143f983090142 0x1b441886991122))))) (q (q (q (q (w 0x74441a827b031a 0x1f2c62081f30382 0x1bd43a789450dfe 0x239419785b901e2) (w 0x37dc81a8311189a 0x1847ea406d9052 0x2b0c2398bc10576 0x296c2ae8c4103ce)) (q (w 0x71c6778c51174a 0x206036806a80c3 0x16841a08ad70a75 0x209c41881650762) (w 0x1a644168825103e 0x5c00f803700da 0x180c184867480db 0xdcc1f389a9112e))) (q (q (w 0x18dc0c6869903ce 0x310449684c1106a 0x31445d28a5b0aba 0x3ac403681c719de) (w 0x7c01b88290d46 0x1b3c01a406d802e 0x29dc2be82bd0e26 0x60415d80811056)) (q (w 0x7c3518eb1002e 0x3ac4030803700da 0x5c00f80370d46 0x242201ac01f050e) (w 0x1bc423982c90aaa 0x17cc01f80ff1faa 0xcc46d388e320ae 0x3f947588ad5050e)))) (q (q (q (w 0x157430e40618d46 0x20647f896e80db 0x5c01b80610069 0x3540334035803e) (w 0x17201bc2bb0d46 0xdc02e4067a03e 0x2e0a033c01f00ce 0x21c4e84089a096)) (q (w 0x11c42a0892d1ac2 0x1a240ed89c50f36 0x1c543998745046e 0x400a80190f52) (w 0x1d543a9874f0006 0x251406a80371b1e 0x2a3415d86a30622 0x267c01b8a8b13fe))) (q (q (w 0xd400f805d0d46 0x24bc067408780ce 0xf3c13e8e19094a 0x1d5c34481db05da) (w 0x643ee87a90e66 0x1d3c37a8003002a 0xdc6c787550ea6 0xc444cf894501aa)) (q (w 0x17454682bb0d46 0xd400f8067010e 0x5740d04003802e 0xde1ad88808033) (w 0x17644880bf1089 0x212445f802b1165 0x224422402b9196 0x2e46ec8433066e))))))) (q (q (q (q (q (q (w 0xac41985e9105a 0x40c01a80171052 0x2e402e40038006 0xf7a015c82f1052) (w 0x210202ec3090dbe 0x20bc02e888f049e 0x1f2c47181c1070e 0x9f43a783650aa2)) (q (w 0xaec1888c4d11e2 0x20d4416802b151a 0x98c122405d9882 0x17615d8a8d00ba) (w 0x7a033c6df0159 0x20b2043c0031882 0x40c04388350056 0x7c00b800300ba))) (q (q (w 0x3da443e4003806a 0x22a444780e91442 0x8443e402b801a 0x2b540e5405d911e) (w 0x252044cef3010f 0x2092050c02110ce 0xac413883306b6 0xc04480ff1ef6)) (q (w 0xae32a8017003e 0x20a40c68095104d 0xec0be81c1105e 0xe8c4158a49123e) (w 0x38b40999035073a 0x22408185270d5e 0x20d405088268077 0x1740c6882b00ba)))) (q (q (q (w 0xec41a8095905e 0x224081802b106a 0xd400f86af002e 0xae00680030a4e) (w 0x40d41ce896f0bd9 0x38b409985bf1c06 0x10da01dc6a30622 0x306a044c8910042)) (q (w 0x225c054ca0f0c22 0x22434c80a1153e 0x20bc03e805d031a 0x1abc15d8a8d0b3a) (w 0xec351800d0a4e 0x252044cc41106a 0x310441a80890206 0x149c357800d0076))) (q (q (w 0x22602e88a48077 0x5c001803b0055 0x220a001c035003e 0x232c45288bf008e) (w 0xde01b88c28057 0x17fa01dc0b91059 0x3764219904b151e 0xdc41288330bd2)) (q (w 0xac41488270caa 0x5c001803519c6 0x220405c887e806f 0x2560108824808f) (w 0xdc671802b104e 0xc01a800d002e 0x34671805c8057 0x224c05c8890806f))))) (q (q (q (q (w 0x822050c0470042 0xf9420a8a2d15fa 0x1ec46d28d0b08d2 0x40c27c818d00be) (w 0x1d3c39d874502e2 0x40c15d8177151a 0x20bc01b8ce30142 0x5c0158c41106a)) (q (w 0xc01a801f001a 0x81c7c784368057 0x10945078fc7172e 0x3cc43ee86f712ae) (w 0x20410a87550ea6 0x14341cf83a71222 0x238c4c986870d06 0x4b429386a31a76))) (q (q (w 0xc015800d1b3e 0x4c42154003803e 0x11c42858f810a56 0x40c1cd828c8057) (w 0x1e443dc802b0ac2 0x26a414989f90c16 0x1a8c18d89091762 0x66201bcc4106de)) (q (w 0x33d441888e318f6 0x26a424485510d46 0x2be07b836f1212 0x20a4006807d1056) (w 0x1eec0158560818f 0x18bc15d87550f26 0x122418d807d018e 0x341b789091352)))) (q (q (q (w 0x5c00f80350006 0x5bc4c58ef6818f 0x189c63d8f8111c6 0x24244d48489032e) (w 0x326006807d06de 0x31941028fe50175 0x2a7431782bb0656 0xdbc48489a90912)) (q (w 0x5c06380370192 0xde00f8003006a 0x40c05dc03b1055 0x20bc00b8829006e) (w 0xc6c14640c7806a 0x1174594832b0b5a 0x3261b7839b0576 0xdc06480bb1051))) (q (q (w 0x7c00180c7002e 0x20a2001c035105e 0x2b4a01ac0170076 0xc6c0fe8a151af6) (w 0x157c15d862f0656 0xde1b781031242 0x10cc061403b9056 0x30e5d482c88177)) (q (w 0x238c032841b03e1 0xcac19381fd0cca 0x31e0818a8d0576 0x2094006802108b1) (w 0x20ca064c01f002e 0x14dc20a843301fa 0x2132067c57b02ca 0x1954067884b0176)))))) (q (q (q (q (q (w 0x221400c8886819f 0x260c62080cf107e 0x40ac06380c90caa 0xd441581030076) (w 0x3400b801f0006 0x53c12984f28033 0x354064ca17018f 0x40c15d80191a26)) (q (w 0xc01a86a31056 0x3acc3be4019803e 0x2ed43bf8abd183a 0x22d437a81fd0c0a) (w 0x2ec4fc8ba51286 0x11c32a8c41116e 0xec81586a30142 0x1722023cce3001a))) (q (q (w 0x2adc5698f310c82 0x308c44c81770b2e 0x5c402f806f00ca 0x13e40818a8d0576) (w 0x346718835012a 0x1942af8a62812b 0x5c43a9830700de 0x2a3404a80659286)) (q (w 0x6402381030576 0xc00b803b2056 0xd400f86a3001a 0xaec02080888033) (w 0x32201dc00d151a 0x40c15d8d131f32 0x224032803a8083 0xdc15d8a8d0082)))) (q (q (q (w 0xd400c88a10206 0xc00680170b0e 0x20ba00cc01f0d46 0xf9c1f04035850e) (w 0xee0fe80378286 0x20c40fe814307c1 0x1041f388308083 0xbf201ac0350d32)) (q (w 0x1a8c4fc8b1b055e 0x3dfc1eb8f9e8083 0x30a023c3110c3e 0x20c2032c37d1bee) (w 0x11e34c8f99008e 0x40d47cc80c71289 0x3e6403283110c3e 0xd601a8065a06a))) (q (q (w 0x15545e080751585 0x31442528cef0aba 0xd4417806f87ea 0x7f4389877c806b) (w 0xaec28b40898206 0xec41581030ab6 0x6040354095850e 0xd44178287012a)) (q (w 0x6400f80170006 0x2a8c6f488ca80d7 0x155c2af892d0c6e 0x141c6e689c0812b) (w 0x147c28b860b03f6 0x2544e8829f0a36 0x22415d8a8d1192 0xd445f88b30206))))) (q (q (q (q (w 0x5c032806b00de 0x20a400f80190006 0x164c01b4019802e 0xdbc085403583fa) (w 0x22140108896806f 0xaec50a40218d32 0x318418d8489015e 0xd4010836f1212)) (q (w 0x8600685870d46 0x8401ac07f1e89 0x40d41ce84768043 0x8471680431f32) (w 0xebc19189a88043 0x109478f8fc70e36 0x3cc43c886f70fba 0x244427b87530eaa))) (q (q (w 0x23fc286839f074e 0x238c6cf8ddb0102 0x1a8c010812d1a76 0x3c7c15d80368043) (w 0x3e0479e8626806f 0x1014034816f0d0e 0x1ae14e800c80d3 0x1aa040cdcd1e79)) (q (w 0x31ec03440218042 0x318418d811f0912 0x1a6351836f1212 0xc00c80211051) (w 0x21a010c017003e 0x232201bc043006e 0x1a445986990076 0x1e3c015403b8206)))) (q (q (q (w 0x1c482b84011232 0x1a8c56a892d00c2 0x22cc023803a8057 0xae01b81030056) (w 0x29bc50789c71191 0x13dc7988a450d32 0x14141cf83a71166 0x367c6ed88ff0a62)) (q (w 0x4b469d88e300de 0x3c82015c6a30056 0x3e0429887010cb2 0x369c0b781751dca) (w 0x194471803f048a 0x15d456a892d016e 0x20435189f9105e 0xfd441740378056))) (q (q (w 0x64010802b006e 0xe001801f002e 0x7f452a8c1d071d 0xe0018800802f) (w 0x23c6858b0d0f85 0x3dc22e4019831a 0x7e1b78605014e 0x265c0aa87d70879)) (q (w 0x20bc46280218c66 0x17ac2ea854b096e 0x3494136402b8006 0xd7c32440378146) (w 0x24cc18486df1abe 0xc0ec85490077 0x10e3498838807f 0x216c2e886371b15))))))))) (q (q (q (q (q (q (q (q (w 0x32c4d784790442 0xa642bb40478726 0xc2436f8a7b0c92 0xe64499883e80c3) (w 0xc2a5893f11c6 0xc2a5882480cb 0x36041b28e5c80d3 0x3c6423d8839021a)) (q (w 0x340408b81210872 0x1ae2f1806500d2 0x1b7c01d83850c91 0xee001854b0612) (w 0x21ec0018933058d 0xc2a586af0076 0x223402a887a80df 0x21e01d889e80e3))) (q (q (w 0xc0438055104d 0x332035c06b00de 0x20d2037c0a30bd2 0x20bc419882d00d6) (w 0x21e2a5800280d7 0x20ca037cdd900dd 0x1ac16f882d00d2 0xc49984be80d7)) (q (w 0x252c1324089810e 0x17c04584c31f42 0x2404090818b030e 0x235c4998851074a) (w 0x209c02a81eb115e 0x1bc035808900e2 0x20cc41680870006 0x54c259406b905e)))) (q (q (q (w 0xfc43d406f8006 0x3804444403f9136 0x19401f803b1266 0xc01580430d5e) (w 0xae419882d00d6 0xe641208e63108d 0x24fc4718881070e 0x1a201dc8c30006)) (q (w 0x20b441385dd008e 0xae035802b0caa 0xac01fc0551071 0x20cc001882d0112) (w 0x265c319402b905e 0x3fe404d40438006 0x10c4005847b0086 0x13e45828ac90032))) (q (q (w 0x3b2005c0030146 0x29cc442887d07ce 0xdbc00588e3070e 0x2142005c02b105e) (w 0x18cc15f81211a92 0xc417800b111a 0x213a005c02b0d2a 0x222446e82bf1602)) (q (w 0xc41786950016 0x4540e483ca8017 0x2a041cc82cd0616 0x265c0a88097108a) (w 0x2c45c84370c66 0xc03e85270d3e 0x353a005c00d0056 0x25c135802f08b2))))) (q (q (q (q (w 0x18cc40b8997113e 0xc41786950482 0x18443d402f8bc6 0xbe001882f005e) (w 0xbc44488171135 0x1fd2017c003105e 0x178c12086330296 0xbc45c84371fee)) (q (w 0x1f4293869f0016 0x2e006802b0006 0x78400c8149030d 0x1f142b440198006) (w 0xe4c49f88d71c3e 0x2102017c02b0d2a 0x1f0401889a30032 0x30427540198006))) (q (q (w 0x10e0f586df0ef2 0x3543a687d30025 0x41481a80e70d46 0x1f40b6888f01ce) (w 0x2c01590350006 0x1840014013801a 0x239400c8012808f 0x178c0178047113e)) (q (w 0x20d434a800b105e 0x6649f862a8027 0x12bc133402f8056 0x1b7c42287091abe) (w 0x4a47fb88e50612 0x4c45c85e3005e 0x1f4293869f0016 0x340158003105e)))) (q (q (q (w 0xe6415f884a8017 0x26a4471860513ba 0x1954001882f06de 0x1ffc66788508027) (w 0x4c44681e9057e 0x4e001882f0d2a 0x24fc46b866f1c3d 0xac34a80130726)) (q (w 0x205c15f88408027 0x242c326402f8006 0x20fc0f5804794f6 0xbe001802f10f6) (w 0x9b414a830f0685 0x90440b81e91456 0xbfa030c5e90146 0x29ec6de89a30486))) (q (q (w 0x28c2f4806110f6 0x3401781a301d2 0xbe32a8003105e 0x209a030cc931239) (w 0xc41781e1008e 0xbc3f0881f0026 0x40ac005802b0026 0x2e006802b0a4e)) (q (w 0x149c072801f1109 0x7e34c800a8027 0x12dc7188bf904d9 0x9042f585d50106) (w 0x25d4001402f8bba 0x12dc0108002808f 0xdc01740218bd6 0x9042f584b70042)))))) (q (q (q (q (q (w 0x1694001843700c6 0x64010c00d0bba 0x3403e800b003e 0x660158527105e) (w 0x28c018815f00c1 0x85c04b826e805f 0xc2436f8709160e 0x107c5458eb48063)) (q (w 0x2744c681151596 0x149c001869f00be 0xde006807d0d46 0xdc0c1812101b1) (w 0xc445c827301ee 0x3541f58743000a 0x211401788a1206a 0x25dc7fb86a311ca))) (q (q (w 0x8400c8ab10252 0x2c2d285dd003e 0x20bc03e85270d3e 0x20cc006802b0006) (w 0xb340a884a0800b 0x257413683470382 0x17a405188810482 0x10241aa400b8006)) (q (w 0x17a42198277100e 0x622005c0030016 0x1fb200cc1590876 0x20fc0a98c691bda) (w 0x268c00c887d0972 0x2c001882d20ce 0x302c4d180188017 0x16e40058004803f)))) (q (q (q (w 0x861ca88248017 0x3b2017c00b0bba 0x3941b783e71af2 0xbc2ec888510fa) (w 0xbe00585b90a4e 0x82018d0231469 0x2e005802f0bd2 0x4fc001816d0ae1)) (q (w 0xbe15280048043 0x5b41928623064d 0x2dd402940378006 0x11e401b836700c3) (w 0x16e448080cb135a 0x2c1c983110a26 0x5b47c187168017 0xc9c192801b0006))) (q (q (w 0xc24370401b8622 0xe1c1b283d907ba 0x1a7c471801b1ea2 0xc00689930b0e) (w 0x14289903b00c7 0x16e400588270d2a 0x1a604684a880cb 0x19603285d91049)) (q (w 0x207a035c00b104d 0x194472882d0766 0x1ae81d800300d6 0x21ea034c1df00d1) (w 0x20b200fc893003e 0x64412408380ca 0x7c04180091346 0xc005806500d6))))) (q (q (q (q (w 0x6649f88588017 0x1400c803b1125 0x230200cc00b0b72 0x14c34980d5008a) (w 0x11e419f87d90c5e 0xe4c25c80cb1c8a 0x6441c80490d7a 0x16e400285870bc6)) (q (w 0x19bc058401f8016 0x148368b6108d6 0xad44ab403b8726 0x135c17987490ab2) (w 0xec19f88c50d66 0x34044d6847912fa 0x12425c83930196 0x7c42b80191072))) (q (q (w 0x161c188800302da 0x3400585b9000a 0x3449f88568033 0x1dec3178060803f) (w 0x32c4d68e451162 0x20e435e802f0726 0x16e400c85e9003e 0x210200cc3110016)) (q (w 0x4840a9811711fa 0x17a400184331256 0x14005801901ba 0x18a00cc00d0b72) (w 0x342dc800500fa 0x19cc41686af0032 0x31145a3401f8016 0x9ac137823d0612)))) (q (q (q (w 0x30d44038c310066 0x28c2f4843312d2 0x6400f80dd0f7e 0x2c2dc80050006) (w 0x176421b4019801a 0x20b4005800d0032 0x54c0b18500803f 0x3747f68824805f)) (q (w 0x140058019003e 0x2e001800d0b72 0xc0b686230671 0x664df8311064e) (w 0x2c46d80211131 0x25740a58046803f 0x2c41940218006 0x3e6c38e81088067))) (q (q (w 0x607180010072 0x9240008e99006d 0xc0b6841d14fa 0x24d407b8fd28003) (w 0x16442a8855d1c4e 0x3dc201bc36f0006 0x163c26384c90062 0xf1c4c582a7006e)) (q (w 0xdbc0518a5b206e 0x8600180210382 0x21ec44790350425 0x255a018c92d1132) (w 0x40cb86131d72 0xcc630878110fa 0x415c018893f06de 0x1a8c289800b15aa))))))) (q (q (q (q (q (q (w 0xc609c8a7e8003 0x24fc01bc87b111e 0x2f443e4039800a 0x400280370072) (w 0x8c43e280188003 0x39444f8393138a 0x144c005800106a2 0x3ae43b240018d2a)) (q (w 0x19040d68f570e86 0x221c43e892d083a 0x210a00cc00b00c6 0x242c7ef88e50062) (w 0x7ac53d80470242 0x144c00c8005105e 0x600180010d2a 0xd440728fb7115d))) (q (q (w 0x634a800b0002 0x674368872b1669 0x6c6fb82d11d62 0x7c47290351cae) (w 0x6635186c9125a 0x1e041f3819d1211 0x221c43d8f8f06de 0x2c49690570032)) (q (w 0x6635186950a26 0x20fc0f08ff9181d 0x2b2427c85511602 0x4c1b788891212) (w 0x64417854910f6 0x4e00180010d32 0x28c0098069097d 0x681d80030002)))) (q (q (q (w 0x4e0198ca11051 0x8441340198002 0x208c10f8a2a8037 0xadc4cb8189021e) (w 0xcbc620889b031a 0x6c00280a30d32 0x400180190016 0x14580881e800b)) (q (w 0x6400d882f057e 0x20d2002c0030002 0x28c4198c67047e 0x400580050026) (w 0x6416903b0006 0x32002c9711cbd 0x209a000c0012056 0x6681d80138aca))) (q (q (w 0x1dec3598e6d133d 0x313474586411056 0x149c188800302da 0x12e441980010726) (w 0x209c412800b0032 0x29ac338847a8037 0x7e41a86d3031a 0x9a4166830b00b1)) (q (w 0x7a010c8cd031a 0x23a40f98021121e 0x2abc31b88391056 0xc0b680a31d16) (w 0xac1888c4d0032 0x88409085270036 0x340409a81a3135e 0x1704585401f8002))))) (q (q (q (q (w 0x5428e84510cfe 0x3d8419186f71516 0xf140e48d9a802b 0x11e4065839b0fc6) (w 0x8668081350726 0x26bc01080151051 0x5b4474839308f2 0x313468081350006)) (q (w 0x4293802b0622 0x6400f882b1872 0x4293801b0056 0x1acc5d18dce802b) (w 0x1ee428483190d52 0x16843768e7b0dee 0x54415877b028a 0xc441c98c4d08f2))) (q (q (w 0xac00c800302da 0x209400085270036 0x2712009c013104e 0x28c1d285fb088e) (w 0x301440f40158006 0x5400080030146 0x6e0058833002b 0xe9419c81211921)) (q (w 0x37400483110016 0x207c001800d0002 0x400d80dd0766 0x6e00680030026) (w 0x429380150055 0x7e01f882e802b 0xae00080218006 0x15c01181bd0239)))) (q (q (q (w 0xecc0a9857b122a 0x207c417897b0c62 0xc48d80010016 0x6c00a802b11ca) (w 0x209a009c8250026 0x13c411d40158972 0x20cc2f2802f106a 0x4c001800b103e)) (q (w 0x20d200dc0150002 0x1f8c1748365021a 0x20e47c2819b136e 0x7040ac882f104e) (w 0x4c00d80a31cb2 0x209a011c0030002 0x70401184590fc6 0xc00980a31cb2))) (q (q (w 0x396400d8db10002 0x400180130146 0x282c54d853a8037 0xc00981590016) (w 0x2c64240238002 0x4001801302b2 0x6e00d80228057 0x1c141a283d51afd)) (q (w 0x3964184818d04de 0x20ca011c1590146 0x8c41a80318416 0x2c000801302b2) (w 0x282a011c01b0006 0x3401180dd0012 0x4c000800b0006 0xaa004c82f0036)))))) (q (q (q (q (q (w 0xc0f58e590146 0x2400d80130002 0x209c74688328003 0x24ac004c001104a) (w 0x340425c883e8017 0x118c2588d188027 0x10cc5f084091c4e 0x8e35888408037)) (q (w 0x4840a9801310f6 0x232a005c0030016 0x2254746806f1256 0x2e000800b1106) (w 0x442a680f5001d 0x3dc47b7813b0b06 0x400189a31e2e 0x31a425c8f708057))) (q (q (w 0x33640c3802b10fa 0xc83389a30a72 0x4840a980128057 0x1142009c0030056) (w 0x17c0e0858d1d46 0x14ec0c48187082a 0xae00190671346 0xac09081530045)) (q (w 0xc009887b111e 0x341c1800b0012 0x2562004c82f0016 0x34642a68e270fd6) (w 0x1ffa005cc870b06 0x1f140ea87f90b26 0x268c00586950e3e 0x14ec0008699181a)))) (q (q (q (w 0x2e001815919b2 0x16a009c4b9103d 0x14ec6438c830362 0x3d2a011c1591922) (w 0x2f4c009802301ee 0x336429d80011d02 0x4e005800302b2 0x7043e287e3103d)) (q (w 0x10440138695030a 0x8e0018d1d1a32 0xae0d18f710005 0xb3417289df11a5) (w 0x173412d825d03fa 0x6dc1a482210b96 0x40ca87eb04fe 0xce0018159076e))) (q (q (w 0xcc00781dd0fc9 0x754015818500be 0x1a5434c86e50f8a 0x302c4d180231c9a) (w 0x434f800b0026 0x336429d8c87001a 0x209c004800302b2 0x4e00a881e8017)) (q (w 0x163c3ca84c90fc9 0x3fac202882b16e2 0x11f4000815919ba 0x3c9a00ac003005e) (w 0x20d43e7821d0c32 0x20cc01282d50eaa 0x14ec20a882b13f6 0x18bc23e800302b2))))) (q (q (q (q (w 0x5407b8001136a 0x240018013005e 0x3fb400140138016 0x10fc41380090026) (w 0x29e2004c82f0016 0x20e2005c3270d02 0x61a009c81f1602 0x4ec7c281fb1c66)) (q (w 0xc1cc882505c6 0x20f441240158002 0x5640f8399002a 0x2a3c20a8a0309cd) (w 0x2440428829001e 0x6144d2882b00be 0x8e00181590d2a 0x20d41aa89671065))) (q (q (w 0x272406b810d0052 0x377c05c890f0336 0x2722012c0031e32 0x21dc27340298d2a) (w 0xa4015c9a31056 0x3dc0ac80251052 0xb8c7c287e50046 0x9600080030732)) (q (w 0x27c042802b1051 0xa607b80030002 0xa401283650015 0x3e143f2802301ee) (w 0x4c000839905c6 0x207c0048003002a 0x209c00180091266 0x3c6be824a8013)))) (q (q (q (w 0x2e00080030132 0x2009c09906a9 0x200ac8250b6e 0x5441940239e0e) (w 0x4847a18a48802b 0x9621985e10a76 0x23f4014c1211255 0xf6c22b85b48057)) (q (w 0x1043bd839d1e16 0x212c4228f9f1a66 0x3e641dd85270056 0xc39c8009106a) (w 0xe94394402b8002 0xac464884903fa 0x401288350e72 0x4c6be800f0036))) (q (q (w 0x54412800304ee 0x20d401188328027 0x425f8ab2802b 0x24001801300aa) (w 0x1f0424d800e8037 0x376469a80031afa 0xa60148900804b 0xe94425906510a1)) (q (w 0x1ce447a83e50052 0x1540008025106a 0x376469a80090006 0x1c200dc0130036) (w 0x241dd801b097e 0x20aa009c0130006 0x6e41c882f034a 0x55c788800b0371)))))))) (q (q (q (q (q (w 0xc0ac8009065e 0x6e00d881e8017 0x110c00d803101c1 0x2c00181590012) (w 0x128a005c00d0026 0x2c004800303d6 0xc0098fed0026 0x236c6c388d68017)) (q (w 0x361c41840138002 0xba00dc8330002 0xc0058001043a 0x209200dc8250036) (w 0x24aa00ac01b002a 0x54001800b02a6 0x544d3804c802b 0x2c0a981df02c6))) (q (q (w 0x4a005c0090006 0x10fa009c6950d32 0xc00f80158016 0x2009c0090026) (w 0x11f4632401b8b9e 0x15fc036847b13a2 0xe740df87550b02 0x38f46c38eb1070e)) (q (w 0x47cc87850016 0xc0ef81530d46 0x96419801f8012 0xe1c0df857b0b35) (w 0x40058e3d1b0e 0x2400181df02a6 0x19c4654029804a 0x195400480250052)))) (q (q (q (w 0x2c00f8006804b 0x22cc23e8110800f 0x1d542bd8b8f125a 0x361c1c3839d037e) (w 0x3e643c2800b1c7a 0xc0ef81530002 0x1c419802b8012 0x4c00d8655004a)) (q (w 0x38f40118a4a800f 0x1e00388330002 0x8c00f80290055 0x209400980071066) (w 0x4e03f802c800f 0x239442186991096 0x241dd800102da 0x1c00185b90016))) (q (q (w 0x6e000903b0f0a 0x5b441880131755 0xc00483bb0002 0x6c0a9853b0d32) (w 0x16e4000903b0f0a 0x22009c003000e 0x213a00dc0130042 0x11ec425877900fe)) (q (w 0x246c4248f190d32 0x240008cd911ca 0x7e00d80130006 0x1fc62d86df109d) (w 0x1a64089884b08f6 0x3c0f58f03074a 0x4840a6806f1202 0x419c0008009003e))))) (q (w 0x6c0098003000e 0x1c499882e800f 0x1e00a80030026 0x4e25f80090042) (w 0x4c4998007105d 0x3c8250006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,1245237),(2,56630687809591),(3,14429896757),(4,14429978677),(5,14430052405),(6,983093),(11,309515538408402148892049055785),(12,14295761078),(19,990909026278645893),(26,959335447690387497),(30,123709488177236),(32,4612194980717127966761),(33,8892344070555103912089),(37,2040039),(39,100609676443681),(40,139103321989175),(46,68009456595949507293216822),(57,982955222011054372602490724383),(60,37783064397548267923480617),(62,8120885333),(64,68727060750415),(73,10603651097),(82,7379346223155702169641),(84,563017030543646797),(86,77380144799407923139190943),(89,831929559901807478700528697409),(90,1153027618150424628),(95,8892344071655152689311),(98,170159794721456186790829793543140399194136),(104,8301958181607116439685),(121,562979093499682854),(125,1824004580007124998),(130,37782031181704163055829013),(131,4021678473083544305710),(140,309521885637853974523158036512),(145,123703380148278),(160,562997786875174957),(171,7933059324530891366535),(173,12953264180),(184,562966997529427976),(206,37783027504065619404734508),(210,68725986992159),(217,954846692007141400),(247,8322211925),(268,7121267437711665987636),(279,56631627276335),(293,8486470648441458442281),(298,123627312153226566145671193),(299,68723839295520),(316,37783101264018116448829484),(336,123709486972958),(352,113260906135695),(357,8892344059559316553780),(371,4868350293625306349178532969783313),(381,30226466282644251840389124),(414,309519165370229344977742381060),(440,37782252628212985899696158),(447,1085491218207727668),(448,138552692973661),(449,7933054824775393484853),(488,562985690569449504),(503,382849953690755077),(504,9298113859840010592280),(519,4612194980716322824244),(520,8117526771316441645188),(523,4169356017261548478489),(529,309511305987302251089151295506),(539,963886880704634934),(569,224306412503116),(579,1393950399487636765947656400258181032044732441),(586,68726255427661),(590,68726255534125),(606,563005483926495240),(630,6715326480297388318774),(631,118209782161533),(635,562979093835259945),(639,7858875984734096629801),(663,1876020),(665,1035953267010314340),(676,12885925943),(697,16711131249),(713,7858875980883390013481),(734,14499703845221684592716),(748,127005874642984),(753,132506789404712),(756,128108608430120),(764,10268180532),(767,1040449723704688772),(786,8412728730129971986462),(789,1015895),(790,37783064393046317899284526),(794,463918594066161686),(813,22542538678277),(822,53332153114656),(827,508962289740341333),(843,16911966263),(845,103363288014900),(862,1139528367697559616),(888,218254266122244),(899,819690320177823768),(921,3318049),(922,3350817),(925,3252517),(935,217707194990636),(937,222105241501740),(946,216060075294796),(962,562980193548214313),(972,217709342736460),(978,3318097),(981,222108194734179),(987,252566972018359216770139103300),(996,563017029805056045),(1007,62129655259183),(1008,47832447229983),(1028,68727664771117),(1034,1026875694917255192),(1067,963886881375723584),(1137,1024062),(1138,8389058591),(1142,905307647540011142),(1149,436889297707253777),(1156,8389361724),(1174,1024110),(1176,1783494178157273166),(1182,37783064393050166793789465),(1183,8389140535),(1187,68010194902618253036880031),(1195,3320765255823988736044),(1198,959367336682528904),(1233,117108257235078),(1236,8389492796),(1249,4612140932572992053300),(1255,4612140935321771122740),(1256,8389492828),(1257,54431530385428),(1259,328793011515498503),(1267,47833453879321),(1268,563017031214440493),(1273,2039860),(1280,68724778934280),(1288,1013429777355866313),(1289,328789163828887577),(1294,68724778934340),(1319,563017031214735452),(1334,563017030140862524),(1338,959367336682528915),(1350,68723436593172),(1351,118210789040275),(1359,4612149938672131063852),(1361,4095641104608263618604),(1378,87971199107205),(1385,37782363340203724858834988),(1386,1024047),(1390,1080990368634101844),(1402,499771),(1408,8389140511),(1422,37782916774043436552929324),(1423,3136320334185749331972),(1424,508960089106317320),(1446,3691241497),(1447,118210453299254),(1460,118210453495967),(1473,122060220391556),(1475,4612100384781706362926),(1485,15089684372816524361732),(1487,3726625152843020312601),(1488,391843407506776071),(1496,68727060865084),(1498,68727060865116),(1503,33853465129440271045066768),(1509,222855504012178968679329153063),(1520,127008492937417),(1526,68725986992160),(1529,68726725288027),(1535,30830486416546752706707495),(1546,563005484866117705),(1568,8389533799),(1582,88255311515560969450618884),(1603,122060220588185),(1616,824227458198462537),(1618,2072628),(1620,8188207183),(1644,14430101654),(1654,10805321820),(1655,53332488216601),(1656,968380035039068307),(1659,4612122917074501034037),(1668,1080991469421576390),(1671,905324141154082951),(1676,1008928926910234782),(1678,123160269267102),(1701,2069028632356399463574783756935207),(1708,968374535937269895),(1714,328785314934104084),(1737,47834460512281),(1738,3210062261837581459476),(1744,495452590638293065),(1757,47832447107097),(1760,54431664300057),(1772,1040455223679312073),(1775,123709689569425),(1805,47834259382345),(1824,328779816906178577),(1826,1044962112981942327),(1827,463918594066292761),(1831,508929300431577105),(1832,3800421132487614603289),(1835,5838921747),(1854,68726725238869),(1855,328789163828871193),(1884,56630956449865),(1886,123705863905344),(1888,382819713698390024),(1890,454917444138770437),(1899,563017030409297997),(1900,62127776325680),(1915,222105711403052),(1923,62129319632937),(1932,123709756727446),(1944,8389255239),(1954,1744996),(1955,106113677393950),(1958,62127776047141),(1971,1026937271394009175),(1984,6107619350),(1996,30240126918697),(2013,1744948),(2035,62129319895062),(2046,283760315320401964),(2061,563003285909700633),(2062,118209782268051),(2064,1787946096174227460),(2069,14363033721),(2077,1745020),(2087,14647097623035779424273),(2091,68727664812109),(2092,563012081197359145),(2094,1139536058171293783),(2102,139104327958615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x268c20880270311 0x55c66c8d1d1a32 0x161c1c18159190e 0x2c004800d0006) (w 0x36a009c82f000e 0xc0c160847b0156 0x92c678901d0872 0x2940078ddf151e)) (q (w 0x3c64562818b1ab2 0x2c000801303d6 0xc00381590012 0x2c5b480088017) (w 0x264168007800e 0xc0b681051519 0x14c47988cf68017 0x1bc432d83351f02))) (q (q (w 0x2c72b874f0846 0x2e843c28f9911c6 0x144c00480010622 0x20d4021881e8017) (w 0x1f84005882f0006 0xd4000400b8012 0x2e00c903b0016 0x3cc3e485551795)) (q (w 0x5b403c80c50282 0x2b5435180010006 0x13dc3438e1a801f 0x1cc3ea874f0c8e) (w 0xe7c4968ad500f2 0x2092009c00111c6 0x1c006902b0016 0x42c98f44800f)))) (q (q (q (w 0x415c007400ba076 0x24003832f0d46 0x560208000801f 0x29d44ae8d0f11d9) (w 0x13fc35a8ced0033 0x20a434c8831002e 0x20bc000807d000e 0x3481d80090006)) (q (w 0x20c400a800e802f 0x20bc81d80170d32 0x4c40f400f8016 0x2419788350086) (w 0x209c00c88292076 0x1c005800f1d7a 0x481d80350006 0x368475c8aa28003))) (q (q (w 0x1f4000882a8007 0x3eec000c00d0012 0x26000852e800f 0x20dc005c00113e5) (w 0x3e0008ca4801b 0x4e000815b1001 0x5609986351279 0x238c4f38bff1b75)) (q (w 0x5e09980811fce 0x352a00cc0012035 0x1a8c4f38dbb20ae 0x15443058b1c8037) (w 0x7429282d305f6 0x2c8482c848707ca 0x4cc2898f8109ae 0x3dc20b8e5100f6))))) (q (q (q (q (w 0x17e200ec0011b2a 0x1f443f401f8002 0x8e000869a8043 0x273a012c0011385) (w 0x416540278002 0xae0008ffc8053 0x3172016c001020d 0x45c3402f8002)) (q (w 0xce00082188063 0x103a01ac0010169 0x41bf40378002 0xee000815a8073) (w 0x205201fc001009d 0x438340418002 0x10e01c88268003 0x11642880511081))) (q (q (w 0x11e2a88f470b3d 0xc42af85570c59 0x1362628ed88093 0x76c6b289d701f5) (w 0xb4c3a9404f8e66 0xccc0be405185ba 0x1cc435481db0d12 0x133c3788b1f0f32)) (q (w 0x88c3a98f4d03ee 0x13473f8a13044e 0x2d34027807b00a2 0x1460928ec0809b) (w 0xe7402787ab0099 0x13603d805111c6 0x1632027c1a51071 0x1c41540538702)))) (q (q (q (w 0x15e004883080ab 0x238c02cc00f1071 0x17e412805b8726 0x3c0294061904e) (w 0x18401f80550a26 0x238a029c827105e 0x29b4030c8090056 0x3c41c86a30ab6)) (q (w 0x3c027406380aa 0xeec0008b691006 0x13b444640018076 0x2ed4428404f8066) (w 0x13c0048cef1096 0x13e00085130702 0x24425802710a1 0x144c027838119de))) (q (q (w 0x18c5a7800f0002 0x6417805300aa 0x3e35180611211 0x1d472780511735) (w 0x1e6439a825503b6 0x274c762404f88e6 0x4416405187ee 0x1a5a000c00b106e)) (q (w 0x2446a889720ba 0x1af41c9800480a7 0x20e434a80010a4e 0x12740ce8030800b) (w 0x238c496822f073a 0x14c002893f0b42 0x178c72240058002 0x149c35e88b70726)))))) (q (q (q (q (q (w 0x20e400286950002 0x20e4836800103de 0x2002c5490002 0x1e9405940318c56) (w 0x415c77b819d0006 0x24b41c68641093a 0x20c435185a111c6 0x19b445b40038012)) (q (w 0x1c010803f0bb2 0x1c42b40038006 0x22ea001c0030a4e 0x222c01f80070cda) (w 0x40188003113a 0x462001c00b000a 0x1a8c82b8ad507a2 0x1401f8824800b))) (q (q (w 0xc40018827127e 0x110c01988248007 0xec0d9881a800b 0x1860048f668043) (w 0x18401385d9116d 0x12f42de40279942 0xacc32380190fa6 0x1f44968a01116a)) (q (w 0x3284013807b11c6 0x2429384370066 0xc40108015106e 0x2c0018001000e) (w 0xdc46e0849c8007 0x2fcc57a905712ae 0x238c49682b31762 0x5630286a31952)))) (q (q (q (w 0x24fc448402180ae 0x9c33b8052804f 0x247b388d4804f 0x24b42ec8adc8067) (w 0x1954293807d086e 0x222c01f8bec80a7 0x14c030c89d1176 0x9e45274053804e)) (q (w 0x14c01f83d1071a 0x32a442b843711c6 0x1c013803300c2 0x429380310d46) (w 0x1f92013c00b0006 0x5c04988fb006a 0x195435786e10266 0xc013903b0026))) (q (q (w 0x18f400d40178002 0x7400c892d0aaa 0x127413c40199c8e 0x14b44e88ca90d06) (w 0xe7400c86050d46 0xeec099801711c6 0xc013903b0026 0x400980210002)) (q (w 0x15cc81d80270006 0x2ed2009c0032076 0xec1dd804107e2 0x22d200bc0090d5e) (w 0x20aa00cc0091b26 0xca00cc0190cee 0xc400b8019002a 0x400180270026))))) (q (q (q (q (w 0x5e0048532802b 0x5c33b8c41116d 0x4c01880150096 0x641780010006) (w 0x2092001c1012041 0x20b402c805b09de 0x4e400801f1002 0x200ac03d0001)) (q (w 0x16c02c8b010542 0x6605f8826802f 0x5c0098b4d008a 0x11c007401b8002) (w 0x13e42c388410dbe 0x2007cb4d0002 0x4c00d800f0032 0x10c022400f802e))) (q (q (w 0x5c0098001169a 0x238c1ce8a9e8033 0x168424e86a30152 0x1b7c056882a8037) (w 0x64472881f104e 0x210a00ec001002e 0x122010c88f0072 0x30541d18a1d0036)) (q (w 0x401088e307da 0x6400e805711ca 0x2007c017001e 0x6600780170246) (w 0xfbc3db85a1005d 0x7600b88268037 0x8600e800f0009 0x207c720800302e1)))) (q (q (q (w 0x1e8c00d84e300ee 0x287449887650e76 0x1741f68c15004a 0x42c380390042) (w 0x6424a800f002e 0x15400e80570026 0x3d1c01488248007 0x28743cc8bbf209e)) (q (w 0x1741f68c15173e 0x125400e8003000a 0x42c380550032 0x3c00b80570026) (w 0x2c41b8835105a 0x1603e80548007 0x2002001c8370006 0x2c001400f803e))) (q (q (w 0x1f7c569882a8007 0x15c3028bb51952 0xc003825713d2 0x164351805f007e) (w 0x5e62080028027 0x17fc01180d11421 0x46ec8433151e 0x5e00b80588033)) (q (w 0x10cc5f085791a11 0x400186550bd2 0xdc414401b9066 0x15c001801b00aa) (w 0xa00bc059002e 0xe8c016401b9e0e 0x154448489d1067a 0x2e0c09089470022))))))) (q (q (q (w 0x1894425853703ca 0xc6ec843311ca 0x4009889700b2 0x46004801b11a2) (w 0x1e00480071169 0xb9c0038b4d0099 0x6c4688011114e 0x42c38041110a)) (q (w 0x16400980030caa 0x3a003c009002e 0x40402840098026 0x3b5c5a68e7d009e) (w 0x32a400980010b0e 0xc02c86a30c0a 0x7e416e825e8003 0x20a403d88e30056))) (q (w 0x245d88001002a 0xc02c8017000e 0x20a2000c00d104a 0x15401b88330032) (w 0x26a449683650c72 0xc02c80570c0a 0x20dc002882d0002 0x16))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3918 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,Z900,Z1749,Z2699⟩,⟨⟨Z164,Z4055,Z164,Z164⟩,Z1076,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨Z474,Z1221,Z2060,Z3352⟩,⟨Z593,Z1539,Z2426,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3943 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,Z1775,Z2792⟩,⟨⟨Z186,Z4103,Z186,Z186⟩,Z1128,Z1958,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨Z512,Z1296,(R u122 Z2160 122),Z3424⟩,⟨(R (R Z669 u69 69) u78 78),Z1570,(R u57 Z2490 57),Z3689⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3966,(R u1 Z100 1),(R u1 Z100 1)⟩,Z971,(R Z1817 u97 97),(R u63 Z2823 63)⟩,⟨⟨Z363,Z4125,Z363,Z363⟩,(R u85 Z1167 85),Z2011,(R Z3208 u125 125)⟩,⟨Z532,(R (R Z1388 u89 89) u92 92),(R u37 Z2281 37),Z3498⟩,⟨Z777,Z1614,Z2613,Z3769⟩⟩,⟨⟨⟨Z146,Z4026,Z146,Z146⟩,Z1021,(R Z1865 u108 108),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z406,Z1197,Z2034,(R Z3311 u127 127)⟩,⟨Z555,(R u85 Z1481 85),(R Z2351 u14 14),Z3551⟩,⟨Z810,(R Z1657 u92 92),Z2679,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z906 u17 17),Z1753,Z2766⟩,⟨⟨Z174,Z4061,Z174,Z174⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z481 u14 14),Z1226,(R u57 Z2074 57),Z3375⟩,⟨(R (R Z615 u92 92) u108 108),Z1554,Z2450,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3949 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,(R Z1787 u33 33),Z2796⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4107,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1133 21),(R u37 Z1971 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z517,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2185,Z3430⟩,⟨Z736,Z1574,Z2548,Z3697⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3972,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z983 u81 81),Z1825,Z2838⟩,⟨⟨Z373,Z4133,Z373,Z373⟩,(R u85 Z1171 85),Z2020,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z539,(R (R Z1393 u89 89) u123 123),(R u101 Z2304 101),Z3506⟩,⟨Z785,(R (R Z1630 u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨Z151,Z4034,Z151,Z151⟩,Z1038,(R Z1869 u108 108),Z2896⟩,⟨(R u1 Z420 1),Z1202,Z2043,(R Z3315 u127 127)⟩,⟨Z559,Z1504,(R Z2355 u14 14),Z3598⟩,⟨Z821,Z1724,Z2683,Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z922,(R Z1761 u97 97),Z2770⟩,⟨⟨Z178,Z4068,Z178,Z178⟩,(R u21 Z1085 21),(R u101 Z1933 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z499,(R u57 Z1239 57),(R Z2086 u33 33),Z3384⟩,⟨(R (R Z642 u5 5) u14 14),Z1559,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3953 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,Z1797,(R Z2802 u117 117)⟩,⟨⟨(R Z326 u5 5),Z4114,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1143 21),(R u101 Z1986 101),Z3166⟩,⟨Z521,Z1353,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3471⟩,⟨Z760,Z1585,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R Z377 u136 136),Z4141,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1188,Z2024,Z3303⟩,⟨Z544,(R u21 Z1455 21),Z2329,Z3522⟩,⟨Z795,Z1635,(R (R Z2642 u113 113) u123 123),Z3818⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,(R u21 Z1044 21),(R u37 Z1879 37),Z2906⟩,⟨(R u65 Z437 65),Z1206,Z2049,Z3321⟩,⟨Z567,Z1515,Z2367,Z3604⟩,⟨(R Z825 u78 78),Z1728,Z2688,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3936,(R u1 Z41 1),(R u1 Z41 1)⟩,Z926,Z1771,(R Z2777 u53 53)⟩,⟨⟨Z182,Z4072,Z182,Z182⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R Z507 u78 78),(R u57 Z1251 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3415⟩,⟨Z660,(R u63 Z1563 63),(R Z2484 u108 108),Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3959 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u17 17),Z1808,(R u63 Z2811 63)⟩,⟨⟨(R Z347 u69 69),Z4120,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z528,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3489⟩,⟨Z770,(R Z1605 u127 127),Z2594,Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1847,Z2863⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,Z1193,Z2029,Z3307⟩,⟨Z548,(R u21 Z1462 21),Z2340,Z3546⟩,⟨(R Z800 u14 14),(R Z1653 u92 92),(R (R Z2646 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨Z160,Z4048,Z160,Z160⟩,(R u85 Z1060 85),(R u101 Z1895 101),Z2910⟩,⟨Z462,Z1216,Z2054,Z3326⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1525 u14 14),Z2413,Z3611⟩,⟨Z896,(R Z1734 u33 33),Z2692,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3919,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,Z1750,Z2753⟩,⟨⟨Z165,Z4056,Z165,Z165⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨Z475,Z1222,Z2061,Z3357⟩,⟨(R Z612 u92 92),Z1541,(R Z2432 u127 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3944 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,Z941,Z1782,Z2793⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,Z1129,(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z513,Z1305,Z2161,Z3425⟩,⟨Z724,(R u63 Z1571 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3690⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3969,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,Z1818,(R u63 Z2824 63)⟩,⟨⟨Z367,Z4126,Z367,Z367⟩,(R u85 Z1168 85),Z2016,(R u63 Z3226 63)⟩,⟨Z533,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2284 37),Z3500⟩,⟨Z782,Z1620,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨Z148,Z4027,Z148,Z148⟩,Z1025,(R Z1866 u108 108),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z408 1),Z1199,Z2035,(R Z3312 u127 127)⟩,⟨Z556,(R (R Z1496 u89 89) u125 125),(R Z2352 u14 14),Z3555⟩,⟨Z811,(R Z1658 u92 92),Z2680,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z908 u17 17),Z1754,Z2767⟩,⟨⟨Z175,Z4062,Z175,Z175⟩,(R u21 Z1082 21),(R u37 Z1914 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R Z484 u14 14),Z1227,(R u57 Z2076 57),Z3376⟩,⟨(R (R Z616 u92 92) u108 108),Z1556,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3950 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,Z946,(R Z1788 u33 33),Z2797⟩,⟨⟨Z289,Z4110,Z289,Z289⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z518,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3447⟩,⟨(R (R Z746 u47 47) u143 143),Z1580,Z2551,Z3701⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z985 u81 81),Z1831,Z2839⟩,⟨⟨(R Z374 u136 136),Z4134,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1180,Z2021,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z541,Z1447,(R u101 Z2311 101),Z3517⟩,⟨Z786,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2630,Z3813⟩⟩,⟨⟨⟨Z152,Z4035,Z152,Z152⟩,(R Z1039 u92 92),(R Z1870 u108 108),Z2897⟩,⟨(R u1 Z421 1),Z1203,Z2045,Z3317⟩,⟨Z560,Z1507,Z2356,Z3601⟩,⟨Z822,Z1725,Z2685,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3931,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,(R Z1763 u97 97),Z2771⟩,⟨⟨Z179,Z4069,Z179,Z179⟩,(R Z1102 u150 150),(R u101 Z1934 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z500,(R u57 Z1242 57),Z2117,Z3385⟩,⟨(R (R Z643 u5 5) u14 14),(R u63 Z1560 63),Z2465,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3954 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z957 u17 17),Z1799,(R Z2803 u117 117)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z3167⟩,⟨Z522,Z1355,Z2214,Z3473⟩,⟨Z762,Z1587,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3743⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4017,(R u65 Z125 65),(R u65 Z125 65)⟩,Z992,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z396,Z4144,Z396,Z396⟩,Z1189,Z2025,Z3304⟩,⟨Z545,(R u21 Z1456 21),Z2330,Z3524⟩,⟨Z796,Z1640,(R Z2643 u113 113),Z3820⟩⟩,⟨⟨⟨Z157,Z4041,Z157,Z157⟩,(R u21 Z1046 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2907⟩,⟨(R u65 Z443 65),Z1213,Z2050,Z3322⟩,⟨Z570,Z1518,Z2369,Z3608⟩,⟨Z883,Z1729,Z2689,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,Z928,Z1772,(R Z2778 u53 53)⟩,⟨⟨Z183,Z4075,Z183,Z183⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R Z508 u78 78),(R Z1256 u17 17),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417⟩,⟨(R (R Z665 u69 69) u78 78),Z1565,Z2485,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3963,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1811,Z2812⟩,⟨⟨(R Z348 u69 69),Z4121,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1998 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z529,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3491⟩,⟨Z771,Z1606,Z2606,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1851,Z2869⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,Z1194,Z2030,Z3308⟩,⟨Z550,(R u21 Z1464 21),Z2341,Z3547⟩,⟨(R Z801 u14 14),(R Z1654 u92 92),Z2676,Z3824⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,(R u85 Z1062 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2911⟩,⟨Z463,Z1217,Z2055,Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1527,Z2415,Z3612⟩,⟨Z897,(R Z1735 u33 33),Z2693,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,Z903,Z1751,Z2764⟩,⟨⟨Z172,Z4057,Z172,Z172⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨Z479,Z1223,(R u57 Z2067 57),Z3359⟩,⟨(R Z613 u108 108),(R Z1551 u78 78),(R Z2434 u127 127),Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3945 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1785,Z2794⟩,⟨⟨Z190,Z4105,Z190,Z190⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u57 Z3111 57)⟩,⟨Z515,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2165 u105 105) u108 108),Z3427⟩,⟨Z727,(R u63 Z1572 63),Z2541,Z3694⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3970,(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,Z1819,(R u63 Z2826 63)⟩,⟨⟨Z370,Z4129,Z370,Z370⟩,(R u85 Z1169 85),Z2017,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z534,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2285 37),Z3501⟩,⟨Z783,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨Z149,Z4030,Z149,Z149⟩,(R Z1036 u92 92),Z1867,Z2888⟩,⟨(R u1 Z415 1),Z1200,Z2036,(R Z3313 u127 127)⟩,⟨Z557,Z1500,(R Z2353 u14 14),Z3557⟩,⟨Z813,Z1712,Z2681,(R (R Z3896 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,Z1756,Z2768⟩,⟨⟨Z176,Z4063,Z176,Z176⟩,(R u21 Z1083 21),(R Z1931 u166 166),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z488,Z1228,(R u57 Z2080 57),Z3378⟩,⟨(R (R Z617 u92 92) u108 108),(R u63 Z1557 63),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3951 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,Z953,(R Z1791 u33 33),Z2799⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4111,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1141 21),(R (R Z1983 u47 47) u167 167),(R u57 Z3124 57)⟩,⟨Z519,(R (R Z1335 u89 89) u92 92),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3449⟩,⟨(R (R Z748 u47 47) u143 143),Z1582,Z2560,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z988 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2851⟩,⟨⟨(R Z375 u136 136),Z4137,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1182,Z2022,Z3301⟩,⟨Z542,(R u21 Z1449 21),(R u101 Z2317 101),Z3519⟩,⟨Z787,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,Z3816⟩⟩,⟨⟨⟨Z154,Z4038,Z154,Z154⟩,(R Z1040 u92 92),(R u37 Z1873 37),Z2901⟩,⟨(R Z429 u137 137),Z1204,Z2046,Z3318⟩,⟨Z565,Z1511,Z2358,Z3602⟩,⟨Z823,Z1726,Z2686,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,Z1765,(R Z2775 u53 53)⟩,⟨⟨Z180,Z4070,Z180,Z180⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z501,(R u57 Z1245 57),Z2124,Z3388⟩,⟨Z656,Z1561,(R Z2482 u108 108),Z3661⟩⟩,⟨⟨⟨Z87,(R (R Z3957 u14 14) u78 78),Z87,Z87⟩,(R Z958 u17 17),Z1800,(R Z2804 u117 117)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,(R Z1154 u151 151),(R u101 Z1995 101),Z3178⟩,⟨Z524,Z1358,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3475⟩,⟨Z764,Z1591,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2859⟩,⟨⟨Z400,Z4145,Z400,Z400⟩,Z1190,Z2027,Z3305⟩,⟨Z546,(R u21 Z1458 21),Z2332,Z3525⟩,⟨Z797,Z1642,(R (R Z2644 u113 113) u123 123),Z3821⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,(R u21 Z1050 21),(R u101 Z1889 101),Z2908⟩,⟨(R (R Z455 u89 89) u105 105),Z1214,Z2051,Z3323⟩,⟨Z576,(R Z1521 u14 14),Z2409,Z3609⟩,⟨Z894,Z1730,Z2690,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u81 81),Z1773,Z2790⟩,⟨⟨Z184,Z4076,Z184,Z184⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z510 u78 78),Z1288,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3420⟩,⟨(R (R Z666 u69 69) u78 78),(R u63 Z1566 63),(R Z2486 u108 108),Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R Z1813 u97 97),(R u63 Z2814 63)⟩,⟨⟨(R Z349 u69 69),Z4122,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z530,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2222 u105 105) u123 123),Z3495⟩,⟨Z772,Z1608,Z2607,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1854,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z404,Z4163,Z404,Z404⟩,Z1195,Z2031,Z3309⟩,⟨Z551,(R Z1470 u157 157),Z2343,Z3548⟩,⟨Z808,(R Z1655 u92 92),Z2677,Z3825⟩⟩,⟨⟨⟨Z162,Z4053,Z162,Z162⟩,(R u85 Z1066 85),Z1905,(R u57 Z2923 57)⟩,⟨Z469,Z1218,Z2056,Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1530,Z2417,Z3613⟩,⟨Z898,(R Z1736 u33 33),Z2695,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z904 u17 17),Z1752,Z2765⟩,⟨⟨Z173,Z4058,Z173,Z173⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨(R Z480 u14 14),Z1225,(R u57 Z2070 57),Z3372⟩,⟨(R (R Z614 u92 92) u108 108),Z1553,Z2435,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3946 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,(R Z1786 u33 33),Z2795⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4106,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨Z516,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2170,Z3428⟩,⟨Z730,(R u63 Z1573 63),Z2547,Z3696⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3971,(R u1 Z104 1),(R u1 Z104 1)⟩,Z982,Z1822,(R Z2829 u53 53)⟩,⟨⟨Z372,Z4131,Z372,Z372⟩,(R u85 Z1170 85),Z2019,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z538,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2299 u47 47) u173 173),Z3505⟩,⟨Z784,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨Z150,Z4032,Z150,Z150⟩,(R Z1037 u92 92),(R Z1868 u108 108),Z2893⟩,⟨(R u1 Z417 1),Z1201,Z2042,(R Z3314 u127 127)⟩,⟨Z558,Z1501,(R Z2354 u14 14),Z3560⟩,⟨Z820,Z1723,Z2682,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3929,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z921,(R Z1760 u97 97),Z2769⟩,⟨⟨Z177,Z4067,Z177,Z177⟩,(R u21 Z1084 21),(R u101 Z1932 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z489,Z1232,(R u57 Z2083 57),Z3382⟩,⟨(R (R Z639 u5 5) u14 14),Z1558,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3952 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,Z1796,(R Z2801 u117 117)⟩,⟨⟨(R Z324 u5 5),Z4112,(R Z324 u5 5),(R Z324 u5 5)⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z3158⟩,⟨Z520,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3470⟩,⟨Z751,Z1584,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3977,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,(R (R Z1840 u44 44) u164 164),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R Z376 u136 136),Z4139,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1187,Z2023,Z3302⟩,⟨Z543,(R u21 Z1452 21),(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨Z794,Z1634,(R (R Z2641 u113 113) u123 123),Z3817⟩⟩,⟨⟨⟨Z155,Z4039,Z155,Z155⟩,(R Z1041 u92 92),(R u37 Z1875 37),Z2903⟩,⟨(R u65 Z434 65),Z1205,Z2048,Z3319⟩,⟨Z566,Z1513,Z2366,Z3603⟩,⟨(R Z824 u78 78),Z1727,Z2687,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,Z925,Z1770,(R Z2776 u53 53)⟩,⟨⟨Z181,Z4071,Z181,Z181⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R Z506 u78 78),(R u57 Z1248 57),Z2135,Z3412⟩,⟨Z657,(R u63 Z1562 63),(R Z2483 u108 108),Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3958 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z959 u17 17),Z1801,Z2806⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z525,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2218 u105 105) u108 108),Z3488⟩,⟨Z766,Z1596,(R Z2590 u113 113),Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4019,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,Z1845,Z2862⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,Z1191,Z2028,Z3306⟩,⟨Z547,(R u21 Z1461 21),Z2335,Z3545⟩,⟨(R Z798 u14 14),Z1646,(R Z2645 u123 123),Z3822⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1891 101),Z2909⟩,⟨Z459,Z1215,Z2052,Z3325⟩,⟨(R (R Z587 u44 44) u140 140),(R Z1524 u14 14),Z2412,Z3610⟩,⟨Z895,Z1732,Z2691,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3940 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z934 u81 81),Z1774,Z2791⟩,⟨⟨Z185,Z4077,Z185,Z185⟩,(R u85 Z1112 85),Z1957,Z3052⟩,⟨(R Z511 u78 78),Z1294,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3422⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 Z1569 63),(R Z2487 u108 108),Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3965,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,(R Z1814 u97 97),(R u63 Z2815 63)⟩,⟨⟨(R Z352 u69 69),Z4124,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),Z2009,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z531,Z1384,Z2276,Z3496⟩,⟨Z775,Z1609,Z2610,Z3765⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1857,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z405,Z1196,Z2033,Z3310⟩,⟨Z554,(R u85 Z1475 85),Z2346,Z3550⟩,⟨Z809,Z1656,Z2678,Z3854⟩⟩,⟨⟨⟨Z163,Z4054,Z163,Z163⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨Z473,Z1219,Z2057,Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1537,Z2421,Z3632⟩,⟨Z899,(R Z1737 u33 33),Z2698,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
